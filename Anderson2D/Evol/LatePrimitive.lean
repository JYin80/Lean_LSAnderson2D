module

public import Anderson2D.Evol.LateBarrier

/-!
# The primitive tests of §13.9

The martingale primitive of a matrix function along the native grid path, the three primitive
tests of §13.9, the test for one predictable coefficient, and the tests on the grid.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Warm Anderson2D.Free
open Anderson2D.Fourier

noncomputable section

namespace Anderson2D.Evol

variable {l : ℕ} [NeZero l]

/-! ### The Hermitian dilation `[[0, A], [A*, 0]]` -/

section Dilation

variable {d : Type*}

/-- The dilation `[[0, A], [A*, 0]]` is Hermitian. -/
private theorem lp_dil_herm (A : Matrix d d ℂ) :
    (fromBlocks 0 A Aᴴ 0 : Matrix (d ⊕ d) (d ⊕ d) ℂ).IsHermitian :=
  IsHermitian.fromBlocks isHermitian_zero rfl isHermitian_zero

/-- The dilation of a measurable matrix-valued map is measurable. -/
private theorem lp_dil_meas {Ω : Type*} {m : MeasurableSpace Ω} {f : Ω → Matrix d d ℂ}
    (hf : Measurable f) :
    Measurable fun ω => (fromBlocks 0 (f ω) (f ω)ᴴ 0 : Matrix (d ⊕ d) (d ⊕ d) ℂ) := by
  refine Matrix.measurable_iff.2 ?_
  rintro (i | i) (j | j)
  · exact measurable_const
  · exact hf.eval_matrix
  · exact Complex.continuous_conj.measurable.comp hf.eval_matrix
  · exact measurable_const

/-- The squared norm of the dilation applied to `u = (a, b)` is `‖A b‖² + ‖A* a‖²`. -/
private theorem lp_dil_normSq [Fintype d] (A : Matrix d d ℂ) (u : d ⊕ d → ℂ) :
    ∑ p, ‖((fromBlocks 0 A Aᴴ 0 : Matrix (d ⊕ d) (d ⊕ d) ℂ) *ᵥ u) p‖ ^ 2 =
      (∑ p, ‖(A *ᵥ (u ∘ Sum.inr)) p‖ ^ 2) + ∑ p, ‖(Aᴴ *ᵥ (u ∘ Sum.inl)) p‖ ^ 2 := by
  rw [fromBlocks_mulVec, Fintype.sum_sum_type]
  simp

/-- A sum with real coefficients of dilations is the dilation of the sum. -/
private theorem lp_dil_sum {κ : Type*} (s : Finset κ) (a : κ → ℝ) (A : κ → Matrix d d ℂ) :
    ∑ i ∈ s, ((a i : ℝ) : ℂ) • (fromBlocks 0 (A i) (A i)ᴴ 0 : Matrix (d ⊕ d) (d ⊕ d) ℂ) =
      fromBlocks 0 (∑ i ∈ s, ((a i : ℝ) : ℂ) • A i) (∑ i ∈ s, ((a i : ℝ) : ℂ) • A i)ᴴ 0 := by
  ext (i | i) (j | j) <;> simp [Matrix.sum_apply, Complex.conj_ofReal]

/-- The quadratic form of the dilation at `u = (a, b)` is `a* A b + b* A* a`. -/
private theorem lp_dil_quad [Fintype d] (A : Matrix d d ℂ) (a b : d → ℂ) :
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
private theorem lp_star_dot_self [Fintype d] (v : d → ℂ) :
    star v ⬝ᵥ v = ((∑ p, ‖v p‖ ^ 2 : ℝ) : ℂ) := by
  simp [dotProduct, Complex.conj_mul']

/-- `∑_p |(c v)_p|² = c² ∑_p |v_p|²` for a real scalar `c`. -/
private theorem lp_normSq_smul [Fintype d] (c : ℝ) (v : d → ℂ) :
    ∑ p, ‖(((c : ℝ) : ℂ) • v) p‖ ^ 2 = c ^ 2 * ∑ p, ‖v p‖ ^ 2 := by
  simp [mul_pow, Finset.mul_sum]

/-- For a unit vector `w` with `t ≤ ‖Aw‖` and `Aw ≠ 0`, the unit vector
`u = (Aw/‖Aw‖, w)/√2` has dilation quadratic form `‖Aw‖ ≥ t`. -/
private theorem lp_dil_witness [Fintype d] (A : Matrix d d ℂ) (w : d → ℂ)
    (hw : ∑ p, ‖w p‖ ^ 2 = 1) {t : ℝ} (hs0 : 0 < ∑ p, ‖(A *ᵥ w) p‖ ^ 2)
    (htw : t ≤ Real.sqrt (∑ p, ‖(A *ᵥ w) p‖ ^ 2)) :
    ∃ u : d ⊕ d → ℂ, ∑ p, ‖u p‖ ^ 2 = 1 ∧
      t ≤ (star u ⬝ᵥ ((fromBlocks 0 A Aᴴ 0 : Matrix (d ⊕ d) (d ⊕ d) ℂ) *ᵥ u)).re := by
  set s : ℝ := ∑ p, ‖(A *ᵥ w) p‖ ^ 2 with hs
  set r : ℝ := Real.sqrt s with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hs0
  have hrs : r ^ 2 = s := Real.sq_sqrt hs0.le
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2p : 0 < Real.sqrt 2 := by positivity
  set α : ℝ := 1 / (Real.sqrt 2 * r) with hα
  set β : ℝ := 1 / Real.sqrt 2 with hβ
  refine ⟨Sum.elim (((α : ℝ) : ℂ) • (A *ᵥ w)) (((β : ℝ) : ℂ) • w), ?_, ?_⟩
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [lp_normSq_smul, lp_normSq_smul, hw, ← hs, ← hrs, hα, hβ]
    field_simp
    rw [h2]
    ring
  · rw [lp_dil_quad, mulVec_smul, star_smul, star_smul, smul_dotProduct, dotProduct_smul,
      smul_dotProduct, dotProduct_smul, lp_star_dot_self, ← hs]
    simp only [Complex.star_def, Complex.conj_ofReal, smul_eq_mul]
    have hval : (((α : ℝ) : ℂ) * (((β : ℝ) : ℂ) * ((s : ℝ) : ℂ)) +
        ((β : ℝ) : ℂ) * (((α : ℝ) : ℂ) * ((s : ℝ) : ℂ))) = ((r : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        ← Complex.ofReal_mul, ← Complex.ofReal_add]
      congr 1
      rw [hα, hβ, ← hrs]
      field_simp
      rw [h2]
      ring
    rw [hval, Complex.ofReal_re]
    exact htw

end Dilation

/-- The `ℓ²` norm of a vector is the Euclidean norm. -/
private theorem lp_l2 {d : Type*} [Fintype d] (v : d → ℂ) :
    Real.sqrt (∑ p, ‖v p‖ ^ 2) = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ d)‖ := by
  rw [EuclideanSpace.norm_eq]

/-- A sum over `j < n` of terms vanishing for `j ≥ τ` is the sum over `j < min(τ, n)`. -/
private theorem lp_sum_stop (f : ℕ → ℝ) (t n : ℕ) :
    ∑ j ∈ Finset.range n, (if j < t then f j else 0) = ∑ j ∈ Finset.range (min t n), f j := by
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff]
  tauto

section Primitive

variable {n : ℕ} {Ωs : Fin (n + 1) → Type*} [∀ k, MeasurableSpace (Ωs k)]

/-- The martingale primitive `∑_{k₁ ≤ i < k₂} √v_i ∑_y g_{i,y} ∂_{Z_y}F_i` of a matrix function of
the potential along the native grid path. -/
def gridPrimitive (g : GridNodes n) (γ : ℝ) (F : ℕ → (Site l → ℝ) → Matrix (Site l) (Site l) ℂ)
    (ω : GridSpace (Site l) n Ωs) (k₁ k₂ : ℕ) : Matrix (Site l) (Site l) ℂ :=
  ∑ i ∈ Finset.Ico k₁ k₂, ((Real.sqrt (g.stepVarN γ i) : ℝ) : ℂ) •
    ∑ y, ((drawAt ω i y : ℝ) : ℂ) •
      of fun a b => fderiv ℝ (fun Z => F i Z a b) (gridX g γ i ω) (Pi.single y 1)

/-- The three primitive tests of §13.9 on the nodes `k₁ ≤ i < k₂` of the grid path `ω` at
tolerance `t`: the field noise `u` (through the diagonal `ν/Im ν_i` of the continued solution),
`Q` and `𝒫^♮`. -/
def LatePrimTests (E γ ρ t : ℝ) (m : ℂ) (g : GridNodes n) (ω : GridSpace (Site l) n Ωs)
    (k₁ k₂ : ℕ) : Prop :=
  let ν : ℕ → Site l → ℂ := fun k => (rootPath E γ ρ m g ω k).getD 0
  let F : ℕ → (Site l → ℝ) → Site l → ℂ := fun i Z => localRoot E γ ρ (gridTime g i) (ν i) Z
  let Gf : ℕ → (Site l → ℝ) → Matrix (Site l) (Site l) ℂ :=
    fun i Z => (fieldPencil (respHam Z) E (remVar γ (gridTime g i)) (F i Z))⁻¹
  opNorm (gridPrimitive g γ (fun i Z => diagonal fun a => F i Z a / ((ν i a).im : ℂ))
      ω k₁ k₂) ≤ t ∧
    opNorm (gridPrimitive g γ (fun i Z => analyticQ (Gf i Z) (remVar γ (gridTime g i)))
      ω k₁ k₂) ≤ t ∧
    opNorm (gridPrimitive g γ
      (fun i Z => of fun a b => ((remVar γ (gridTime g i) * ‖Gf i Z a b‖ ^ 2 : ℝ) : ℂ))
      ω k₁ k₂) ≤ t

/-- The primitive test of §13.9 for one predictable matrix coefficient: if `B_{j,y}` is
measurable for the past at `j`, `τ` is a stopping index from node `0`, and both brackets of `B`
before `τ` are at most `σ²`, then every window `k₁ ≤ k₂ ≤ min(τ, n)` of the primitive
`∑_{k₁≤i<k₂} √v_i ∑_y g_{i,y}B_{i,y}` has operator norm below `r` outside probability
`2|Site l| exp(−r²/(8σ²))`. -/
theorem latePrim_test (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) {γ σ r : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) (hr : 0 ≤ r)
    (B : ℕ → Site l → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ)
    (hB : ∀ j y, Measurable[gridPast j] (B j y)) (τ : GridSpace (Site l) n Ωs → ℕ)
    (hτ : IsStopIdx 0 τ)
    (hcap : ∀ ω (w : Site l → ℂ), ∑ j ∈ Finset.range (min (τ ω) n), g.stepVarN γ j *
      ∑ y, ∑ p, ‖(B j y ω *ᵥ w) p‖ ^ 2 ≤ σ ^ 2 * ∑ p, ‖w p‖ ^ 2)
    (hcap' : ∀ ω (w : Site l → ℂ), ∑ j ∈ Finset.range (min (τ ω) n), g.stepVarN γ j *
      ∑ y, ∑ p, ‖((B j y ω)ᴴ *ᵥ w) p‖ ^ 2 ≤ σ ^ 2 * ∑ p, ‖w p‖ ^ 2) :
    (gridMeasure P).real {ω | ∃ k₁ k₂ : ℕ, k₁ ≤ k₂ ∧ k₂ ≤ min (τ ω) n ∧
      r ≤ opNorm (∑ i ∈ Finset.Ico k₁ k₂, ((Real.sqrt (g.stepVarN γ i) : ℝ) : ℂ) •
        ∑ y, ((drawAt ω i y : ℝ) : ℂ) • B i y ω)} ≤
      2 * Fintype.card (Site l) * Real.exp (-r ^ 2 / (8 * σ ^ 2)) := by
  classical
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  set A := {ω : GridSpace (Site l) n Ωs | ∃ k₁ k₂ : ℕ, k₁ ≤ k₂ ∧ k₂ ≤ min (τ ω) n ∧
      r ≤ opNorm (∑ i ∈ Finset.Ico k₁ k₂, ((Real.sqrt (g.stepVarN γ i) : ℝ) : ℂ) •
        ∑ y, ((drawAt ω i y : ℝ) : ℂ) • B i y ω)} with hA
  -- the coefficient stopped at `τ`
  set B' : ℕ → Site l → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ :=
    fun j y ω => if j < τ ω then B j y ω else 0 with hB'
  have hB'm : ∀ j y, Measurable[gridPast j] (B' j y) := by
    intro j y
    have hs : MeasurableSet[gridPast j] {ω : GridSpace (Site l) n Ωs | j < τ ω} := by
      have h := (show MeasurableSet[gridPast (0 + j)] {ω : GridSpace (Site l) n Ωs | τ ω ≤ j}
        from hτ j)
      rw [Nat.zero_add] at h
      have e : {ω : GridSpace (Site l) n Ωs | j < τ ω} = {ω | τ ω ≤ j}ᶜ := by
        ext ω
        simp
      rw [e]
      exact h.compl
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast j
    exact Measurable.ite hs (hB j y) measurable_const
  set H : ℕ → Site l → GridSpace (Site l) n Ωs → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ :=
    fun j y ω => fromBlocks 0 (B' j y ω) (B' j y ω)ᴴ 0 with hH
  have hHm : ∀ j y, Measurable[gridPast j] (H j y) := fun j y =>
    @lp_dil_meas _ _ (gridPast j) _ (hB'm j y)
  have hstop : ∀ ω (u : Site l → ℂ) (C : Matrix (Site l) (Site l) ℂ → Matrix (Site l) (Site l) ℂ),
      C 0 = 0 → ∑ j ∈ Finset.range n, g.stepVarN γ j * ∑ y, ∑ p, ‖(C (B' j y ω) *ᵥ u) p‖ ^ 2 =
        ∑ j ∈ Finset.range (min (τ ω) n), g.stepVarN γ j *
          ∑ y, ∑ p, ‖(C (B j y ω) *ᵥ u) p‖ ^ 2 := by
    intro ω u C hC
    rw [← lp_sum_stop]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : j < τ ω
    · simp [hB', h]
    · simp [hB', h, hC]
  have hcapH : ∀ ω (u : Site l ⊕ Site l → ℂ), ∑ j ∈ Finset.range n, g.stepVarN γ j *
      ∑ c, ∑ p, ‖(H j c ω *ᵥ u) p‖ ^ 2 ≤ σ ^ 2 * ∑ p, ‖u p‖ ^ 2 := by
    intro ω u
    have h1 := hcap ω (u ∘ Sum.inr)
    have h2 := hcap' ω (u ∘ Sum.inl)
    have e1 := hstop ω (u ∘ Sum.inr) id rfl
    have e2 := hstop ω (u ∘ Sum.inl) conjTranspose conjTranspose_zero
    simp only [id] at e1 e2
    simp only [hH, lp_dil_normSq, Finset.sum_add_distrib, mul_add]
    rw [Fintype.sum_sum_type]
    simp only [Function.comp_apply] at h1 h2 e1 e2 ⊢
    linarith
  -- the primitive with the stopped coefficient
  set M : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ := fun k ω =>
    ∑ j ∈ Finset.range k, ((Real.sqrt (g.stepVarN γ j) : ℝ) : ℂ) •
      ∑ y, ((drawAt ω j y : ℝ) : ℂ) • B' j y ω with hM
  have hMB : ∀ ω k, k ≤ τ ω → M k ω = ∑ j ∈ Finset.range k,
      ((Real.sqrt (g.stepVarN γ j) : ℝ) : ℂ) • ∑ y, ((drawAt ω j y : ℝ) : ℂ) • B j y ω := by
    intro ω k hk
    refine Finset.sum_congr rfl fun j hj => ?_
    have : j < τ ω := lt_of_lt_of_le (Finset.mem_range.1 hj) hk
    simp [hB', this]
  have hXM : ∀ k ω, (∑ j ∈ Finset.range k,
      (((fun (_ : ℕ) (_ : GridSpace (Site l) n Ωs) (_ : Site l → ℝ) => (1 : ℝ)) j ω
        (drawAt ω j) * Real.sqrt (g.stepVarN γ j) : ℝ) : ℂ) •
        ∑ c, ((drawAt ω j c : ℝ) : ℂ) • H j c ω) = fromBlocks 0 (M k ω) (M k ω)ᴴ 0 := by
    intro k ω
    simp only [hH, lp_dil_sum, one_mul, hM]
  -- the bound at every level `r' < r`
  have key : ∀ r' : ℝ, 0 ≤ r' → r' < r → (gridMeasure P).real A ≤
      2 * Fintype.card (Site l) * Real.exp (-r' ^ 2 / (8 * σ ^ 2)) := by
    intro r' hr' hrr
    have hr2 : 0 ≤ r' / 2 := by linarith
    have hmax := grid_matrix_maximal P g hγ H hHm (fun j y ω => lp_dil_herm _)
      (fun _ _ _ => (1 : ℝ)) (fun _ => measurable_const) (fun _ _ _ => Or.inr rfl)
      (fun _ _ _ => rfl) hσ hr2 hcapH
    have hc : (0 : ℝ) ≤ 2 * Fintype.card (Site l) * Real.exp (-r' ^ 2 / (8 * σ ^ 2)) := by
      positivity
    have he : (Fintype.card (Site l ⊕ Site l) : ℝ) * Real.exp (-(r' / 2) ^ 2 / (2 * σ ^ 2)) =
        2 * Fintype.card (Site l) * Real.exp (-r' ^ 2 / (8 * σ ^ 2)) := by
      rw [Fintype.card_sum, Nat.cast_add, ← two_mul]
      congr 2
      field_simp
      ring
    rw [he] at hmax
    refine ENNReal.toReal_le_of_le_ofReal hc ((measure_mono ?_).trans hmax)
    rintro ω ⟨k₁, k₂, hk12, hk2, hrS⟩
    have hk2τ : k₂ ≤ τ ω := hk2.trans (min_le_left _ _)
    have hk2n : k₂ ≤ n := hk2.trans (min_le_right _ _)
    have hS : (∑ i ∈ Finset.Ico k₁ k₂, ((Real.sqrt (g.stepVarN γ i) : ℝ) : ℂ) •
        ∑ y, ((drawAt ω i y : ℝ) : ℂ) • B i y ω) = M k₂ ω - M k₁ ω := by
      rw [Finset.sum_Ico_eq_sub _ hk12, hMB ω k₂ hk2τ, hMB ω k₁ (hk12.trans hk2τ)]
    rw [hS] at hrS
    set S := M k₂ ω - M k₁ ω with hSdef
    -- a unit vector on which `S` exceeds `r'`
    have hnot : ¬ OpNormLe S r' := by
      intro h
      have : opNorm S ≤ r' := csInf_le ⟨0, fun t ht => ht.1⟩ ⟨hr', h⟩
      linarith
    simp only [OpNormLe, not_forall, not_le] at hnot
    obtain ⟨x, hx⟩ := hnot
    have hx0 : 0 < ∑ a, ‖x a‖ ^ 2 := by
      rcases (Finset.sum_nonneg fun a _ => sq_nonneg ‖x a‖ :
        (0 : ℝ) ≤ ∑ a, ‖x a‖ ^ 2).eq_or_lt with h0 | h0
      · have hle := opNormLe_opNorm S x
        rw [← h0, mul_zero] at hle hx
        linarith
      · exact h0
    set N := Real.sqrt (∑ a, ‖x a‖ ^ 2) with hN
    have hN0 : 0 < N := Real.sqrt_pos.2 hx0
    have hNN : N ^ 2 = ∑ a, ‖x a‖ ^ 2 := Real.sq_sqrt hx0.le
    set w : Site l → ℂ := (((1 / N : ℝ) : ℂ)) • x with hw
    have hw1 : ∑ p, ‖w p‖ ^ 2 = 1 := by
      rw [hw, lp_normSq_smul, ← hNN]
      field_simp
    have hSw : r' < Real.sqrt (∑ p, ‖(S *ᵥ w) p‖ ^ 2) := by
      rw [hw, mulVec_smul, lp_normSq_smul]
      rw [show (1 / N) ^ 2 * ∑ p, ‖(S *ᵥ x) p‖ ^ 2 = (∑ p, ‖(S *ᵥ x) p‖ ^ 2) / N ^ 2 by
        field_simp]
      rw [Real.lt_sqrt hr', lt_div_iff₀ (by positivity), hNN]
      exact hx
    -- one of the two endpoints exceeds `r'/2`
    have htri : Real.sqrt (∑ p, ‖(S *ᵥ w) p‖ ^ 2) ≤
        Real.sqrt (∑ p, ‖(M k₂ ω *ᵥ w) p‖ ^ 2) + Real.sqrt (∑ p, ‖(M k₁ ω *ᵥ w) p‖ ^ 2) := by
      rw [lp_l2, lp_l2, lp_l2, hSdef, sub_mulVec, WithLp.toLp_sub]
      exact norm_sub_le _ _
    have hend : ∃ k, k ≤ n ∧ r' / 2 < Real.sqrt (∑ p, ‖(M k ω *ᵥ w) p‖ ^ 2) := by
      by_contra hno
      push Not at hno
      have h1 := hno k₂ hk2n
      have h2 := hno k₁ (hk12.trans hk2n)
      linarith
    obtain ⟨k, hkn, hk⟩ := hend
    have hpos : 0 < ∑ p, ‖(M k ω *ᵥ w) p‖ ^ 2 := by
      by_contra h0
      push Not at h0
      have : ∑ p, ‖(M k ω *ᵥ w) p‖ ^ 2 = 0 :=
        le_antisymm h0 (Finset.sum_nonneg fun p _ => sq_nonneg _)
      rw [this, Real.sqrt_zero] at hk
      linarith
    obtain ⟨u, hu, hqu⟩ := lp_dil_witness (M k ω) w hw1 hpos hk.le
    refine ⟨k, hkn, u, hu, ?_⟩
    rw [hXM k ω]
    exact hqu
  -- passing to the limit `r' → r`
  rcases hr.eq_or_lt with h0 | hpos
  · subst h0
    have h1 : (gridMeasure P).real A ≤ 1 := measureReal_le_one
    have hcard : (1 : ℝ) ≤ Fintype.card (Site l) := by exact_mod_cast Fintype.card_pos
    have : (0 : ℝ) ^ 2 = 0 := by norm_num
    rw [this, neg_zero, zero_div, Real.exp_zero, mul_one]
    linarith
  · have hcont : Continuous fun x : ℝ =>
        2 * (Fintype.card (Site l) : ℝ) * Real.exp (-x ^ 2 / (8 * σ ^ 2)) := by fun_prop
    refine ge_of_tendsto (x := nhdsWithin r (Set.Iio r))
      ((hcont.tendsto r).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [Ioo_mem_nhdsLT hpos] with x hx
    exact key x hx.1.le hx.2

end Primitive

/-! ### Brackets and the grid clock -/

/-- `c ∑_y ‖B_y w‖² ≤ t ‖w‖²` when `‖c ∑_y B_y* B_y‖ ≤ t` with `c, t ≥ 0`. -/
private theorem lp_bracket {B : Site l → Matrix (Site l) (Site l) ℂ} {c t : ℝ} (ht : 0 ≤ t)
    (h : OpNormLe (((c : ℝ) : ℂ) • ∑ y, (B y)ᴴ * B y) t) (w : Site l → ℂ) :
    c * ∑ y, ∑ p, ‖(B y *ᵥ w) p‖ ^ 2 ≤ t * ∑ p, ‖w p‖ ^ 2 := by
  set M := ((c : ℝ) : ℂ) • ∑ y, (B y)ᴴ * B y with hM
  have hy : ∀ y, star w ⬝ᵥ (((B y)ᴴ * B y) *ᵥ w) = ((∑ p, ‖(B y *ᵥ w) p‖ ^ 2 : ℝ) : ℂ) := by
    intro y
    rw [← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, lp_star_dot_self]
  have hq : star w ⬝ᵥ (M *ᵥ w) = ((c * ∑ y, ∑ p, ‖(B y *ᵥ w) p‖ ^ 2 : ℝ) : ℂ) := by
    rw [hM, smul_mulVec, sum_mulVec, dotProduct_smul, dotProduct_sum]
    simp only [hy, smul_eq_mul]
    push_cast
    ring
  have hcs : ‖star w ⬝ᵥ (M *ᵥ w)‖ ≤
      Real.sqrt (∑ p, ‖w p‖ ^ 2) * Real.sqrt (∑ p, ‖(M *ᵥ w) p‖ ^ 2) := by
    simp only [dotProduct]
    refine (norm_sum_le _ _).trans ?_
    simp only [Pi.star_apply, norm_mul, norm_star]
    exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have hMw : Real.sqrt (∑ p, ‖(M *ᵥ w) p‖ ^ 2) ≤ t * Real.sqrt (∑ p, ‖w p‖ ^ 2) := by
    calc _ ≤ Real.sqrt (t ^ 2 * ∑ p, ‖w p‖ ^ 2) := Real.sqrt_le_sqrt (h w)
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]
  have hW := Real.sq_sqrt (Finset.sum_nonneg fun p _ => sq_nonneg ‖w p‖ :
    (0 : ℝ) ≤ ∑ p, ‖w p‖ ^ 2)
  rw [hq, Complex.norm_real, Real.norm_eq_abs] at hcs
  have h1 := le_abs_self (c * ∑ y, ∑ p, ‖(B y *ᵥ w) p‖ ^ 2)
  have h2 := mul_le_mul_of_nonneg_left hMw (Real.sqrt_nonneg (∑ p, ‖w p‖ ^ 2))
  have h3 : Real.sqrt (∑ p, ‖w p‖ ^ 2) * (t * Real.sqrt (∑ p, ‖w p‖ ^ 2)) =
      t * ∑ p, ‖w p‖ ^ 2 := by
    rw [show Real.sqrt (∑ p, ‖w p‖ ^ 2) * (t * Real.sqrt (∑ p, ‖w p‖ ^ 2)) =
      t * Real.sqrt (∑ p, ‖w p‖ ^ 2) ^ 2 by ring, hW]
  linarith

section Clock

variable {n : ℕ}

/-- The node times along `ℕ` increase. -/
private theorem lp_time_mono (g : GridNodes n) {a b : ℕ} (h : a ≤ b) :
    gridTime g a ≤ gridTime g b :=
  g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n h))

/-- The node `0` is at time `0`. -/
private theorem lp_time_zero (g : GridNodes n) : gridTime g 0 = 0 := by
  simp only [gridTime]
  rw [← g.time_zero]
  congr 1

/-- The node times are nonnegative. -/
private theorem lp_time_nonneg (g : GridNodes n) (k : ℕ) : 0 ≤ gridTime g k := by
  rw [← lp_time_zero g]
  exact lp_time_mono g (Nat.zero_le k)

/-- The steps of the grid sum to its final time. -/
private theorem lp_time_sum (g : GridNodes n) :
    ∑ j ∈ Finset.range n, (gridTime g (j + 1) - gridTime g j) = g.time (Fin.last n) := by
  rw [Finset.sum_range_sub (fun j => gridTime g j), lp_time_zero, sub_zero]
  simp only [gridTime]
  congr 1
  ext
  simp

/-- `0 ≤ v_j ≤ β_{s_j}(s_{j+1} − s_j)`. -/
private theorem lp_stepVar (g : GridNodes n) {γ : ℝ} (hγ : 0 ≤ γ) (j : ℕ) :
    0 ≤ g.stepVarN γ j ∧
      g.stepVarN γ j ≤ remVar γ (gridTime g j) * (gridTime g (j + 1) - gridTime g j) := by
  have hΔ : 0 ≤ gridTime g (j + 1) - gridTime g j := sub_nonneg.2 (lp_time_mono g (Nat.le_succ j))
  have hβ : 0 ≤ remVar γ (gridTime g j) := mul_nonneg hγ (Real.exp_pos _).le
  unfold GridNodes.stepVarN
  split_ifs with hj
  · have e1 : gridTime g j = g.time (⟨j, hj⟩ : Fin n).castSucc := by
      simp only [gridTime]
      congr 1
      ext
      simp [min_eq_left hj.le]
    have e2 : gridTime g (j + 1) = g.time (⟨j, hj⟩ : Fin n).succ := by
      simp only [gridTime]
      congr 1
      ext
      simp [min_eq_left (Nat.succ_le_of_lt hj)]
    simp only [GridNodes.stepVar]
    rw [← e1, ← e2]
    set a := gridTime g j
    set b := gridTime g (j + 1)
    simp only [remVar]
    have hb : Real.exp (-b) = Real.exp (-a) * Real.exp (-(b - a)) := by
      rw [← Real.exp_add]
      ring_nf
    have h1 : 1 - (b - a) ≤ Real.exp (-(b - a)) := by
      have := Real.add_one_le_exp (-(b - a))
      linarith
    have h2 : Real.exp (-(b - a)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hc : 0 ≤ γ * Real.exp (-a) := mul_nonneg hγ (Real.exp_pos _).le
    rw [hb]
    constructor
    · have := mul_nonneg hc (sub_nonneg.2 h2)
      linarith
    · have := mul_le_mul_of_nonneg_left (show 1 - Real.exp (-(b - a)) ≤ b - a by linarith) hc
      linarith
  · exact ⟨le_rfl, mul_nonneg hβ hΔ⟩

/-- A sum over the nodes before `min(t, n)` of terms at most `K Δs_j` is at most `K T` when the
final time is at most `T`. -/
private theorem lp_cap_sum (g : GridNodes n) (f : ℕ → ℝ) (t : ℕ) {K T : ℝ} (hK : 0 ≤ K)
    (hT : g.time (Fin.last n) ≤ T)
    (hf : ∀ j, j < min t n → f j ≤ K * (gridTime g (j + 1) - gridTime g j)) :
    ∑ j ∈ Finset.range (min t n), f j ≤ K * T := by
  calc ∑ j ∈ Finset.range (min t n), f j ≤
        ∑ j ∈ Finset.range (min t n), K * (gridTime g (j + 1) - gridTime g j) :=
        Finset.sum_le_sum fun j hj => hf j (Finset.mem_range.1 hj)
    _ ≤ ∑ j ∈ Finset.range n, K * (gridTime g (j + 1) - gridTime g j) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset_range.2 (min_le_right _ _)) fun j _ _ =>
          mul_nonneg hK (sub_nonneg.2 (lp_time_mono g (Nat.le_succ j)))
    _ = K * g.time (Fin.last n) := by rw [← Finset.mul_sum, lp_time_sum]
    _ ≤ K * T := mul_le_mul_of_nonneg_left hT hK

end Clock

/-! ### The node conditions give the margin -/

/-- Scaling a nonnegative form. -/
private theorem lp_smul_mono {A : Matrix (Site l) (Site l) ℝ} (hA : LoewnerLe 0 A) {s t : ℝ}
    (hst : s ≤ t) : LoewnerLe (s • A) (t • A) := by
  intro f
  have h := hA f
  rw [Matrix.zero_mulVec, dotProduct_zero] at h
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_right hst h

/-- The reference form `𝓛̄_s` of (13.1) is nonnegative. -/
private theorem lp_refL_nonneg {𝔪 : ℝ} (h𝔪 : 0 < 𝔪) {E : ℝ} {m : ℂ} {cg Cg : ℝ}
    (hcg : 0 < cg) (hm : FreeRoot l E (1 / 𝔪) m) (hgap : FreeGapHyp l 𝔪 E m cg Cg) {s : ℝ}
    (hs : 0 ≤ s) :
    LoewnerLe 0 (refL (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).Lap
      ((clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).β /
        (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).m) s) := by
  obtain ⟨h1, h2, h3, h4⟩ := refU_facts 𝔪 h𝔪 l E m cg Cg hcg hm hgap s hs
  obtain ⟨S, W, -, hWT, -, hWW, -⟩ := offConst_sqrt h1 h2 h3 h4
  intro f
  rw [refL, ← hWW, Matrix.zero_mulVec, dotProduct_zero, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hWT]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

/-- The margin of a node follows from (13.3) with error at most `min(1, c_g)/8`. -/
private theorem lp_margin {𝔪 : ℝ} (h𝔪 : 0 < 𝔪) {E : ℝ} {m : ℂ} {cg Cg : ℝ} (hcg : 0 < cg)
    (hm : FreeRoot l E (1 / 𝔪) m) (hgap : FreeGapHyp l 𝔪 E m cg Cg) {p : (Site l → ℝ) × ℝ}
    (hp : 0 ≤ p.2) {ν : Site l → ℂ} (hr : IsPositiveRoot (respHam p.1) E (remVar (1 / 𝔪) p.2) ν)
    {η : ℝ} (hη : η ≤ min 1 cg / 8)
    (h1 : supNorm (fun x => (clData E (1 / 𝔪) m.im p ν).ν x - m / (m.im : ℂ)) +
      opNorm (analyticQ (clData E (1 / 𝔪) m.im p ν).G (clData E (1 / 𝔪) m.im p ν).β -
        refQ (analyticQ (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).G
          (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).β) p.2) ≤ η)
    (h2 : LoewnerLe ((1 - η) • refL (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0)
      (fun _ => m)).Lap ((clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).β /
        (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).m) p.2)
      (clData E (1 / 𝔪) m.im p ν).Lap)
    (h3 : LoewnerLe (clData E (1 / 𝔪) m.im p ν).Lap ((1 + η) • refL (clData E (1 / 𝔪) m.im
      ((0 : Site l → ℝ), 0) (fun _ => m)).Lap ((clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0)
        (fun _ => m)).β / (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).m) p.2)) :
    comparisonNode_margin E 𝔪 cg m p ν := by
  have hc1 : min 1 cg ≤ 1 := min_le_left _ _
  have hR := lp_refL_nonneg h𝔪 hcg hm hgap hp
  have hsup : 0 ≤ supNorm (fun x => (clData E (1 / 𝔪) m.im p ν).ν x - m / (m.im : ℂ)) :=
    Real.iSup_nonneg fun _ => norm_nonneg _
  have hop : 0 ≤ opNorm (analyticQ (clData E (1 / 𝔪) m.im p ν).G (clData E (1 / 𝔪) m.im p ν).β -
      refQ (analyticQ (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).G
        (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).β) p.2) :=
    Real.sInf_nonneg fun t ht => ht.1
  refine ⟨hr, by linarith, fun x => ?_, fun f => ?_, fun f => ?_⟩
  · refine (opNormLe_opNorm _ x).trans (mul_le_mul_of_nonneg_right ?_
      (Finset.sum_nonneg fun a _ => sq_nonneg _))
    exact pow_le_pow_left₀ hop (by linarith) 2
  · exact (lp_smul_mono hR (by linarith : (7 / 8 : ℝ) ≤ 1 - η) f).trans (h2 f)
  · exact (h3 f).trans (lp_smul_mono hR (by linarith : 1 + η ≤ 9 / 8) f)

section Path

variable {n : ℕ} {Ωs : Fin (n + 1) → Type*} [∀ k, MeasurableSpace (Ωs k)]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The continued positive solution at a node is a positive root of (4.2) at that node. -/
private theorem lp_pathRoot (E γ ρ : ℝ) (m : ℂ) (g : GridNodes n) (ω : GridSpace (Site l) n Ωs)
    (k : ℕ) {ν : Site l → ℂ} (h : rootPath E γ ρ m g ω k = some ν) :
    IsPositiveRoot (respHam (gridX g γ k ω)) E (remVar γ (gridTime g k)) ν := by
  cases k with
  | zero => exact (contStep_spec h).1
  | succ k =>
    simp only [rootPath] at h
    obtain ⟨ν', -, h2⟩ := Option.bind_eq_some_iff.1 h
    exact (contStep_spec h2).1

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- At a node where the node conditions of §13.9 hold with error `Δ ≤ min(1, c_g)/8`, the node is
good (the margin of the comparison claim holds) and `Im ν_j ≥ 7Y/8`. -/
private theorem lp_node {𝔪 : ℝ} (h𝔪 : 0 < 𝔪) {E : ℝ} {m : ℂ} {cg Cg : ℝ} (hcg : 0 < cg)
    (hm : FreeRoot l E (1 / 𝔪) m) (hgap : FreeGapHyp l 𝔪 E m cg Cg) {ρ Δ Bs : ℝ}
    (hΔ : Δ ≤ min 1 cg / 8) (g : GridNodes n) (ω : GridSpace (Site l) n Ωs) (j : ℕ)
    (h : LateNode E 𝔪 ρ Δ Bs m g ω j) :
    comparisonStep_good E 𝔪 cg ρ m g ω j ∧
      ∀ a, 7 / 8 * m.im ≤ ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0 a).im := by
  obtain ⟨hs, h1, h2, h3, -⟩ := h
  obtain ⟨ν, hν⟩ := Option.isSome_iff_exists.1 hs
  have hr := lp_pathRoot E (1 / 𝔪) ρ m g ω j hν
  have hY : 0 < m.im := by
    have h := hm.1
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      zero_mul, add_zero, zero_add] at h
    exact pos_of_mul_pos_right h (one_div_pos.2 h𝔪).le
  rw [hν, Option.getD_some] at h1 h2 h3
  refine ⟨⟨hs, ?_⟩, fun a => ?_⟩
  · rw [hν, Option.getD_some]
    exact lp_margin h𝔪 hcg hm hgap (lp_time_nonneg g j) hr hΔ h1 h2 h3
  · rw [hν, Option.getD_some]
    have hop : 0 ≤ opNorm (analyticQ (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
        ν).G (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j) ν).β -
        refQ (analyticQ (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).G
          (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).β) (gridTime g j)) :=
      Real.sInf_nonneg fun t ht => ht.1
    have ha : ‖(clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j) ν).ν a -
        m / (m.im : ℂ)‖ ≤ supNorm (fun x =>
          (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j) ν).ν x - m / (m.im : ℂ)) :=
      le_ciSup (f := fun x => ‖(clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j) ν).ν x -
        m / (m.im : ℂ)‖) (Finite.bddAbove_range _) a
    have him := Complex.abs_im_le_norm ((clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω,
      gridTime g j) ν).ν a - m / (m.im : ℂ))
    have e : ((clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j) ν).ν a -
        m / (m.im : ℂ)).im = (ν a).im / m.im - 1 := by
      simp only [clData, Complex.sub_im, Complex.div_ofReal_im]
      rw [div_self hY.ne']
    rw [e] at him
    have hc1 : min 1 cg ≤ 1 := min_le_left _ _
    have hsN := le_trans (le_add_of_nonneg_right hop) h1
    have h7 : 7 / 8 ≤ (ν a).im / m.im := by
      have := abs_le.1 (him.trans (ha.trans hsN))
      linarith
    rw [le_div_iff₀ hY] at h7
    linarith

end Path

/-! ### Measurability of the coefficient of `𝒫^♮` -/

/-- Complex matrix inversion is Borel. -/
private theorem lp_meas_inv {α : Type*} [MeasurableSpace α]
    {M : α → Matrix (Site l) (Site l) ℂ} (h : Measurable M) : Measurable fun a => (M a)⁻¹ := by
  have e : (fun A : Matrix (Site l) (Site l) ℂ => A⁻¹) =
      fun A => Ring.inverse A.det • A.adjugate := by
    funext A
    rw [Matrix.inv_def]
  have hi : Measurable (fun A : Matrix (Site l) (Site l) ℂ => A⁻¹) := by
    rw [e]
    simp only [Ring.inverse_eq_inv']
    exact ((continuous_id.matrix_det).measurable.inv).smul
      (continuous_id.matrix_adjugate).measurable
  exact hi.comp h

/-- The entries of `𝒫^♮` of the data of §13 are Borel functions of the state and the field. -/
private theorem lp_pNat_borel (E γ Y : ℝ) (a b : Site l) :
    Measurable fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) => pNat (clData E γ Y q.1 q.2) a b := by
  have hP : Continuous fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
      fieldPencil (respHam q.1.1) E (remVar γ q.1.2) q.2 := by
    simp only [fieldPencil, respHam, remVar]
    fun_prop
  have hG := (lp_meas_inv hP.measurable).eval_matrix (i := a) (j := b)
  have hβ : Measurable fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) => remVar γ q.1.2 :=
    measurable_const.mul (Real.measurable_exp.comp (measurable_snd.comp measurable_fst).neg)
  have hm : Measurable fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
      ((((Y ^ 2 * remVar γ q.1.2) * ‖((Y⁻¹ : ℝ) : ℂ) •
        (fieldPencil (respHam q.1.1) E (remVar γ q.1.2) q.2)⁻¹ a b‖ ^ 2) : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp
      ((measurable_const.mul hβ).mul
        (((measurable_const (a := ((Y⁻¹ : ℝ) : ℂ))).smul hG).norm.pow_const 2))
  exact hm

section Limits

variable {α : Type*} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

open Filter Topology

/-- A directional derivative, taken where the function is differentiable and `0` elsewhere,
is measurable when every translate along the direction is. -/
private theorem lp_meas_fderiv {mα : MeasurableSpace α} {f : α → E' → ℂ} {x : α → E'}
    {S : Set α} (hS : MeasurableSet S) (u : E')
    (hf : ∀ t : ℝ, Measurable fun ω => f ω (x ω + t • u))
    (hd : ∀ ω ∈ S, DifferentiableAt ℝ (f ω) (x ω)) :
    Measurable (S.indicator fun ω => fderiv ℝ (f ω) (x ω) u) := by
  have h0 : Measurable fun ω => f ω (x ω) := by simpa using hf 0
  refine measurable_of_tendsto_metrizable (f := fun N : ℕ => S.indicator fun ω =>
    ((N : ℝ) + 1) • (f ω (x ω + ((N : ℝ) + 1)⁻¹ • u) - f ω (x ω))) (fun N => ?_) ?_
  · exact (((hf _).sub h0).const_smul ((N : ℝ) + 1)).indicator hS
  · rw [tendsto_pi_nhds]
    intro ω
    by_cases hω : ω ∈ S
    · simp only [Set.indicator_of_mem hω]
      exact ((hd ω hω).hasFDerivAt.lim_real u).comp
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    · simp only [Set.indicator_of_notMem hω]
      exact tendsto_const_nhds

end Limits

section Smooth

open scoped Matrix.Norms.L2Operator

attribute [local instance 2000] rootBranch_matModule

/-- The entries of `(H − E − β[ν])⁻¹` as functions of the state are `C³` at a state where `ν` is
`C³` and the pencil is invertible. -/
private theorem lp_G_contDiff {E γ : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {q : (Site l → ℝ) × ℝ} (hν : ContDiffAt ℝ 3 ν q)
    (hr : IsUnit (fieldPencil (respHam q.1) E (remVar γ q.2) (ν q)).det) (a b : Site l) :
    ContDiffAt ℝ 3 (fun q' => (fieldPencil (respHam q'.1) E (remVar γ q'.2) (ν q'))⁻¹ a b) q := by
  have hU : IsUnit (fieldPencil (respHam q.1) E (remVar γ q.2) (ν q)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr hr
  have hb : ContDiff ℝ 3 (fun q' : (Site l → ℝ) × ℝ => remVar γ q'.2) :=
    contDiff_const.mul (Real.contDiff_exp.comp contDiff_snd.neg)
  have e : (fun q' => fieldPencil (respHam q'.1) E (remVar γ q'.2) (ν q')) = fun q' =>
      (hopping l - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) +
        rootBranch_dg ((rootBranch_incl.comp (ContinuousLinearMap.fst ℝ (Site l → ℝ) ℝ)) q' -
          remVar γ q'.2 • ν q') := by
    have hdg : ∀ v : Site l → ℂ, rootBranch_dg (l := l) v = diagonal v := fun _ => rfl
    have hincl : ∀ (k : Site l → ℝ) (z : Site l), rootBranch_incl (l := l) k z = (k z : ℂ) :=
      fun _ _ => rfl
    funext q'
    rw [hdg]
    ext i k
    simp only [fieldPencil, respHam, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      diagonal_apply]
    split_ifs with hik
    · subst hik
      simp [hincl, Complex.real_smul]
      ring
    · simp
  have hP : ContDiffAt ℝ 3 (fun q' => fieldPencil (respHam q'.1) E (remVar γ q'.2) (ν q')) q := by
    rw [e]
    have h1 : ContDiffAt ℝ 3 (fun q' : (Site l → ℝ) × ℝ =>
        (rootBranch_incl.comp (ContinuousLinearMap.fst ℝ (Site l → ℝ) ℝ)) q') q :=
      (ContinuousLinearMap.contDiff _).contDiffAt
    have h2 : ContDiffAt ℝ 3 (fun q' : (Site l → ℝ) × ℝ => remVar γ q'.2 • ν q') q :=
      hb.contDiffAt.smul hν
    have h3 := ((rootBranch_dg (l := l)).contDiff (n := 3)).contDiffAt.comp q (h1.sub h2)
    exact contDiffAt_const.add h3
  have hinv : ContDiffAt ℝ 3 (fun q' => Ring.inverse
      (fieldPencil (respHam q'.1) E (remVar γ q'.2) (ν q'))) q := by
    have h4 := contDiffAt_ringInverse ℝ (n := 3) hU.unit
    rw [IsUnit.unit_spec] at h4
    exact h4.comp q hP
  refine ((rootBranch_entry a b).contDiff.contDiffAt.comp q hinv).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q' => ?_)
  exact congrArg (fun M : Matrix (Site l) (Site l) ℂ => M a b)
    (Matrix.nonsing_inv_eq_ringInverse (fieldPencil (respHam q'.1) E (remVar γ q'.2) (ν q')))

end Smooth

/-- The entries of `𝒫^♮` of the data of §13 along a branch are differentiable in the potential
at a state where the branch is `C³` and the pencil is invertible. -/
private theorem lp_pNat_diff {E γ Y : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {q : (Site l → ℝ) × ℝ} (hν : ContDiffAt ℝ 3 ν q)
    (hr : IsUnit (fieldPencil (respHam q.1) E (remVar γ q.2) (ν q)).det) (a b : Site l) :
    DifferentiableAt ℝ (fun Z => pNat (clData E γ Y (Z, q.2) (ν (Z, q.2))) a b) q.1 := by
  have hG := lp_G_contDiff hν hr a b
  have hb : ContDiff ℝ 3 (fun q' : (Site l → ℝ) × ℝ => remVar γ q'.2) :=
    contDiff_const.mul (Real.contDiff_exp.comp contDiff_snd.neg)
  have hF : ContDiffAt ℝ 3 (fun q' : (Site l → ℝ) × ℝ =>
      (((Y ^ 2 * remVar γ q'.2) * ‖((Y⁻¹ : ℝ) : ℂ) *
        (fieldPencil (respHam q'.1) E (remVar γ q'.2) (ν q'))⁻¹ a b‖ ^ 2 : ℝ) : ℂ)) q := by
    have h1 := (contDiffAt_const (c := ((Y⁻¹ : ℝ) : ℂ)).mul hG).norm_sq ℝ
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp q
      ((contDiffAt_const.mul hb.contDiffAt).mul h1)
  have hpair : DifferentiableAt ℝ (fun Z : Site l → ℝ => (Z, q.2)) q.1 :=
    differentiableAt_id.prodMk (differentiableAt_const _)
  have hd := (hF.differentiableAt (by norm_num)).comp q.1 hpair
  refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun Z => ?_)
  simp only [Function.comp, pNat, clData, of_apply, Matrix.smul_apply, smul_eq_mul]

section Proc

variable {n : ℕ} {Ωs : Fin (n + 1) → Type*} [∀ k, MeasurableSpace (Ωs k)]

omit [NeZero l] in
/-- The native diagonal at a node `j ≤ k` is measurable for the past at `k`. -/
private theorem lp_gridX_meas (g : GridNodes n) (γ : ℝ) {j k : ℕ} (hjk : j ≤ k) :
    Measurable[gridPast k]
      (fun (ω : GridSpace (Site l) n Ωs) (x : Site l) => gridX g γ j ω x) := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k
  refine Measurable.of_eval fun x => ?_
  unfold gridX
  refine Finset.measurable_sum _ fun i _ => ?_
  split_ifs with h
  · have hi : Measurable (fun ω : GridSpace (Site l) n Ωs => ω.2.1 i) :=
      Measurable.of_comap_le
        (le_sup_of_le_right (le_iSup₂_of_le i (lt_of_lt_of_le h hjk) le_rfl))
    exact ((measurable_pi_apply x).comp hi).const_mul _
  · exact measurable_const

/-- The stopped first-order coefficient of `𝒫^♮` at node `j` is measurable for the past at `j`
when the good set is and `𝒫^♮` is differentiable in the potential at every good node. -/
private theorem lp_pNat_meas (E 𝔪 cg ρ : ℝ) (m : ℂ) (g : GridNodes n) (j : ℕ) (y : Site l)
    (hS : MeasurableSet[gridPast j]
      {ω : GridSpace (Site l) n Ωs | comparisonStep_good E 𝔪 cg ρ m g ω j})
    (hd : ∀ ω : GridSpace (Site l) n Ωs, comparisonStep_good E 𝔪 cg ρ m g ω j → ∀ a b,
      DifferentiableAt ℝ (fun Z => comparisonNode_fn E (1 / 𝔪) m.im ρ pNat
        ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) (Z, gridTime g j) a b)
        (gridX g (1 / 𝔪) j ω)) :
    Measurable[gridPast j] (comparisonStep_linProc (Ωs := Ωs) E 𝔪 cg ρ m g pNat j y) := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast j
  set S := {ω : GridSpace (Site l) n Ωs | comparisonStep_good E 𝔪 cg ρ m g ω j} with hSdef
  have hZ : Measurable (fun ω : GridSpace (Site l) n Ωs => gridX g (1 / 𝔪) j ω) :=
    lp_gridX_meas g _ le_rfl
  have hν := (rootPath_measurable (l := l) (Ωs := Ωs) E (1 / 𝔪) ρ m g j).2
  have hfm : ∀ a b, ∀ z : GridSpace (Site l) n Ωs → Site l → ℝ, Measurable z →
      Measurable (fun ω => comparisonNode_fn E (1 / 𝔪) m.im ρ pNat
        ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) (z ω, gridTime g j) a b) := by
    intro a b z hz
    have h1 : Measurable fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
        comparisonNode_fn E (1 / 𝔪) m.im ρ pNat q.2 q.1 a b :=
      (lp_pNat_borel E (1 / 𝔪) m.im a b).comp
        (measurable_fst.prodMk (contStep_measurable E (1 / 𝔪) ρ).2)
    exact h1.comp ((hz.prodMk measurable_const).prodMk hν)
  refine Measurable.of_eval_matrix _ fun a b => ?_
  have e : (fun ω => comparisonStep_linProc E 𝔪 cg ρ m g pNat j y ω a b) =
      S.indicator (fun ω => fderiv ℝ (fun Z => comparisonNode_fn E (1 / 𝔪) m.im ρ pNat
        ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) (Z, gridTime g j) a b)
        (gridX g (1 / 𝔪) j ω) (Pi.single y 1)) := by
    funext ω
    by_cases h : comparisonStep_good E 𝔪 cg ρ m g ω j
    · rw [Set.indicator_of_mem (show ω ∈ S from h)]
      simp only [comparisonStep_linProc, h, ↓reduceIte]
      rfl
    · rw [Set.indicator_of_notMem (show ω ∉ S from h)]
      simp only [comparisonStep_linProc, h, ↓reduceIte]
      rfl
  rw [e]
  exact lp_meas_fderiv hS _ (fun t => hfm a b _ (hZ.add measurable_const)) fun ω hω => hd ω hω a b

end Proc

/-! ### The test matrices are the tracked quantities -/

/-- The diagonal `ν/Im ν₀` of the continuation from `ν₀` is the scaled field `ν/Y` of the data
of §13, entry by entry. -/
private theorem lp_eqF (E γ Y ρ s : ℝ) (hY : Y ≠ 0) (ν₀ : Site l → ℂ) (a b : Site l) :
    (fun Z => (diagonal fun x => localRoot E γ ρ s ν₀ Z x / ((ν₀ x).im : ℂ)) a b) =
      (((Y / (ν₀ b).im : ℝ) : ℂ)) • fun Z =>
        comparisonNode_fn E γ Y ρ (fun d => diagonal d.ν) ν₀ (Z, s) a b := by
  funext Z
  simp only [Pi.smul_apply, smul_eq_mul, comparisonNode_fn, clData, localRoot]
  by_cases hab : a = b
  · subst hab
    simp only [diagonal_apply_eq]
    push_cast
    have hY' : (Y : ℂ) ≠ 0 := by exact_mod_cast hY
    rw [div_mul_div_comm, mul_comm (Y : ℂ), mul_div_mul_right _ _ hY']
  · simp [diagonal_apply_ne _ hab]

/-- `Q = βG∘G` of the continuation from `ν₀` is `Q` of the data of §13. -/
private theorem lp_eqQ (E γ Y ρ s : ℝ) (hY : Y ≠ 0) (ν₀ : Site l → ℂ) (a b : Site l) :
    (fun Z => analyticQ (fieldPencil (respHam Z) E (remVar γ s) (localRoot E γ ρ s ν₀ Z))⁻¹
      (remVar γ s) a b) =
      fun Z => comparisonNode_fn E γ Y ρ (fun d => analyticQ d.G d.β) ν₀ (Z, s) a b := by
  funext Z
  simp only [analyticQ, of_apply, comparisonNode_fn, clData, localRoot, Matrix.smul_apply,
    smul_eq_mul]
  have hY' : (Y : ℂ) ≠ 0 := by exact_mod_cast hY
  push_cast
  field_simp

/-- `β|G|^{∘2}` of the continuation from `ν₀` is `𝒫^♮` of the data of §13. -/
private theorem lp_eqP (E γ Y ρ s : ℝ) (hY : Y ≠ 0) (ν₀ : Site l → ℂ) (a b : Site l) :
    (fun Z => ((remVar γ s * ‖(fieldPencil (respHam Z) E (remVar γ s)
      (localRoot E γ ρ s ν₀ Z))⁻¹ a b‖ ^ 2 : ℝ) : ℂ)) =
      fun Z => comparisonNode_fn E γ Y ρ pNat ν₀ (Z, s) a b := by
  funext Z
  simp only [pNat, of_apply, comparisonNode_fn, clData, localRoot, Matrix.smul_apply,
    smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  congr 1
  field_simp

/-- For a diagonal matrix `A`, `‖A* w‖ = ‖A w‖`. -/
private theorem lp_diag_adj {A : Matrix (Site l) (Site l) ℂ} (hA : ∀ a b, a ≠ b → A a b = 0)
    (w : Site l → ℂ) : ∑ p, ‖(Aᴴ *ᵥ w) p‖ ^ 2 = ∑ p, ‖(A *ᵥ w) p‖ ^ 2 := by
  refine Finset.sum_congr rfl fun p _ => ?_
  have h1 : (Aᴴ *ᵥ w) p = star (A p p) * w p := by
    simp only [mulVec, dotProduct, conjTranspose_apply]
    rw [Finset.sum_eq_single p (fun q _ hq => by rw [hA q p hq, star_zero, zero_mul])
      (by simp)]
  have h2 : (A *ᵥ w) p = A p p * w p := by
    simp only [mulVec, dotProduct]
    rw [Finset.sum_eq_single p (fun q _ hq => by rw [hA p q (Ne.symm hq), zero_mul])
      (by simp)]
  rw [h1, h2, norm_mul, norm_mul, norm_star]

/-- `‖diag(c) w‖² ≤ K² ‖w‖²` when `|c_p| ≤ K`. -/
private theorem lp_diag_scale {c : Site l → ℝ} {K : ℝ} (hc : ∀ p, |c p| ≤ K) (w : Site l → ℂ) :
    ∑ p, ‖(diagonal (fun q => ((c q : ℝ) : ℂ)) *ᵥ w) p‖ ^ 2 ≤ K ^ 2 * ∑ p, ‖w p‖ ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [mulVec_diagonal, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hc p) 2) (sq_nonneg _)

/-- `ε = J₀/K ≥ 0` for the data of §13. -/
private theorem lp_eps_nonneg {E γ Y : ℝ} (hγ : 0 ≤ γ) (hY : 0 ≤ Y) (p : (Site l → ℝ) × ℝ)
    (ν : Site l → ℂ) : 0 ≤ (clData E γ Y p ν).J 0 / (clData E γ Y p ν).m := by
  set d := clData E γ Y p ν with hd
  have hm : 0 ≤ d.m := by
    change 0 ≤ 1 / (γ * Y)
    positivity
  have hβ : 0 ≤ d.β := by
    change 0 ≤ Y ^ 2 * remVar γ p.2
    exact mul_nonneg (sq_nonneg Y) (mul_nonneg hγ (Real.exp_pos _).le)
  refine div_nonneg (Real.iSup_nonneg fun a => Finset.sum_nonneg fun b _ => ?_) hm
  have hmass : 0 ≤ d.mass b := mul_nonneg (div_nonneg hβ hm) (sq_nonneg _)
  have hrho : 0 ≤ d.rho a b := mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  exact mul_nonneg (mul_nonneg hmass (pow_nonneg hrho _)) (sq_nonneg _)

/-- Both brackets of `cA_y` for a real `c` are `c²` times those of `A_y`. -/
private theorem lp_noise_sq (c : ℝ) (A : Site l → Matrix (Site l) (Site l) ℂ) :
    ∑ y, (((c : ℝ) : ℂ) • A y)ᴴ * (((c : ℝ) : ℂ) • A y) =
        (((c ^ 2 : ℝ)) : ℂ) • ∑ y, (A y)ᴴ * A y ∧
      ∑ y, (((c : ℝ) : ℂ) • A y) * (((c : ℝ) : ℂ) • A y)ᴴ =
        (((c ^ 2 : ℝ)) : ℂ) • ∑ y, ((A y)ᴴ)ᴴ * (A y)ᴴ := by
  constructor
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul]
    push_cast
    ring_nf
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, conjTranspose_conjTranspose]
    push_cast
    ring_nf

/-- The derivative of `ν/Im ν₀` of the continuation from `ν₀` is the derivative of the field
`ν/Y` of the data of §13 times `diag(Y/Im ν₀)`. -/
private theorem lp_coefF (E γ Y ρ s : ℝ) (hY : Y ≠ 0) (ν₀ : Site l → ℂ) (X : Site l → ℝ)
    (y : Site l) :
    (of fun a b => fderiv ℝ (fun Z => (diagonal fun x =>
      localRoot E γ ρ s ν₀ Z x / ((ν₀ x).im : ℂ)) a b) X (Pi.single y 1)) =
      comparisonStep_lin (comparisonNode_fn E γ Y ρ (fun d => diagonal d.ν) ν₀) (X, s) y *
        diagonal fun b => (((Y / (ν₀ b).im : ℝ)) : ℂ) := by
  ext a b
  rw [mul_diagonal]
  simp only [of_apply, comparisonStep_lin]
  rw [lp_eqF E γ Y ρ s hY ν₀ a b]
  by_cases hc : (((Y / (ν₀ b).im : ℝ)) : ℂ) = 0
  · rw [hc, zero_smul, mul_zero]
    simp
  · let _ := invertibleOfNonzero hc
    rw [fderiv_const_smul_of_invertible, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      mul_comm]

/-- The derivative of `Q` of the continuation from `ν₀` is the derivative of `Q` of the data
of §13. -/
private theorem lp_coefQ (E γ Y ρ s : ℝ) (hY : Y ≠ 0) (ν₀ : Site l → ℂ) (X : Site l → ℝ)
    (y : Site l) :
    (of fun a b => fderiv ℝ (fun Z => analyticQ (fieldPencil (respHam Z) E (remVar γ s)
      (localRoot E γ ρ s ν₀ Z))⁻¹ (remVar γ s) a b) X (Pi.single y 1)) =
      comparisonStep_lin (comparisonNode_fn E γ Y ρ (fun d => analyticQ d.G d.β) ν₀) (X, s) y := by
  ext a b
  simp only [of_apply, comparisonStep_lin]
  rw [lp_eqQ E γ Y ρ s hY ν₀ a b]

/-- The derivative of `β|G|^{∘2}` of the continuation from `ν₀` is the derivative of `𝒫^♮` of
the data of §13. -/
private theorem lp_coefP (E γ Y ρ s : ℝ) (hY : Y ≠ 0) (ν₀ : Site l → ℂ) (X : Site l → ℝ)
    (y : Site l) :
    (of fun a b => fderiv ℝ (fun Z => (of fun a b => ((remVar γ s * ‖(fieldPencil (respHam Z) E
      (remVar γ s) (localRoot E γ ρ s ν₀ Z))⁻¹ a b‖ ^ 2 : ℝ) : ℂ)) a b) X (Pi.single y 1)) =
      comparisonStep_lin (comparisonNode_fn E γ Y ρ pNat ν₀) (X, s) y := by
  ext a b
  simp only [of_apply, comparisonStep_lin]
  rw [lp_eqP E γ Y ρ s hY ν₀ a b]

/-- The error `ε ≤ b₊(s)` of (13.4) at `s ≥ d₀ log 𝔟/2` with `d₀ = 10⁻¹⁰` is at most
`𝔟^{−d₀/20}` once `3 log Y ≤ d₀ log 𝔟/4`, `B_* log 𝔪 ≤ 𝔪^{1/2}` and `5 ≤ 𝔟^{d₀/80}`. -/
private theorem lp_eps_small {ε Bs Y 𝔪 𝔟 s : ℝ} (hBs : 0 < Bs) (hY1 : 1 ≤ Y)
    (hY𝔪 : Y ≤ Real.log 𝔪) (h𝔪 : 2 ≤ 𝔪) (h𝔟 : 1 ≤ 𝔟) (h𝔟𝔪 : 𝔟 ≤ 2 * 𝔪)
    (hs : (1e-10 : ℝ) * Real.log 𝔟 / 2 ≤ s) (hlog : 3 * Real.log Y ≤ (1e-10 : ℝ) * Real.log 𝔟 / 4)
    (hBsm : Bs * Real.log 𝔪 ≤ 𝔪 ^ (1 / 2 : ℝ)) (h5 : 5 ≤ 𝔟 ^ ((1e-10 : ℝ) / 80))
    (hε : ε ≤ envPlus Bs (1 / (1 / 𝔪 * Y)) Y (3 * Real.log Y) s) :
    ε ≤ 𝔟 ^ (-((1e-10 : ℝ) / 20)) := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔟0 : 0 < 𝔟 := by linarith
  have hY0 : 0 < Y := by linarith
  set w := 𝔟 ^ (-((1e-10 : ℝ) / 16)) with hw
  -- the first term
  have h1 : Bs / (1 / (1 / 𝔪 * Y)) ≤ w := by
    have e : Bs / (1 / (1 / 𝔪 * Y)) = Bs * Y / 𝔪 := by field_simp
    rw [e, div_le_iff₀ h𝔪0]
    have hm2 : 𝔪 ^ (-((1e-10 : ℝ) / 8)) ≤ w := by
      have h2m : 𝔟 ≤ 𝔪 ^ (2 : ℝ) := by
        rw [Real.rpow_two]
        nlinarith
      have := Real.rpow_le_rpow_of_nonpos h𝔟0 h2m (by norm_num : -((1e-10 : ℝ) / 16) ≤ 0)
      rw [← Real.rpow_mul h𝔪0.le] at this
      convert this using 2
      norm_num
    have hm3 : 𝔪 ^ (1 / 2 : ℝ) ≤ 𝔪 ^ (-((1e-10 : ℝ) / 8)) * 𝔪 := by
      have e2 : 𝔪 ^ (-((1e-10 : ℝ) / 8)) * 𝔪 = 𝔪 ^ (1 - (1e-10 : ℝ) / 8) := by
        rw [Real.rpow_sub h𝔪0, Real.rpow_one, Real.rpow_neg h𝔪0.le]
        field_simp
      rw [e2]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hBY : Bs * Y ≤ Bs * Real.log 𝔪 := mul_le_mul_of_nonneg_left hY𝔪 hBs.le
    nlinarith
  -- the second term
  have h2 : 4 * Y ^ (-4 : ℝ) * Real.exp (-(s - 3 * Real.log Y) / 4) ≤ 4 * w := by
    have hY4 : Y ^ (-4 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hY1 (by norm_num)
    have hY4' : 0 ≤ Y ^ (-4 : ℝ) := Real.rpow_nonneg hY0.le _
    have he : Real.exp (-(s - 3 * Real.log Y) / 4) ≤ w := by
      rw [hw, Real.rpow_def_of_pos h𝔟0]
      exact Real.exp_le_exp.2 (by linarith)
    have he0 := Real.exp_pos (-(s - 3 * Real.log Y) / 4)
    nlinarith
  have hε5 : ε ≤ 5 * w := by
    have := hε
    simp only [envPlus] at this
    linarith
  have e3 : w = 𝔟 ^ (-((1e-10 : ℝ) / 80)) * 𝔟 ^ (-((1e-10 : ℝ) / 20)) := by
    rw [hw, ← Real.rpow_add h𝔟0]
    norm_num
  have h80 : 5 * 𝔟 ^ (-((1e-10 : ℝ) / 80)) ≤ 1 := by
    rw [Real.rpow_neg h𝔟0.le, ← div_eq_mul_inv, div_le_one (by positivity)]
    exact h5
  have hp : 0 ≤ 𝔟 ^ (-((1e-10 : ℝ) / 20)) := Real.rpow_nonneg h𝔟0.le _
  rw [e3] at hε5
  nlinarith

/-- `ε ≤ 𝔟^{−d₀/20}` gives `ε ≤ ε^{2/3} + ε ≤ 2𝔟^{−d₀/30}`. -/
private theorem lp_b2 {ε 𝔟 : ℝ} (hε0 : 0 ≤ ε) (h𝔟 : 1 ≤ 𝔟) (hε : ε ≤ 𝔟 ^ (-((1e-10 : ℝ) / 20))) :
    ε ≤ ε ^ (2 / 3 : ℝ) + ε ∧ ε ^ (2 / 3 : ℝ) + ε ≤ 2 * 𝔟 ^ (-((1e-10 : ℝ) / 30)) := by
  have h𝔟0 : 0 < 𝔟 := by linarith
  refine ⟨le_add_of_nonneg_left (Real.rpow_nonneg hε0 _), ?_⟩
  have h1 : ε ^ (2 / 3 : ℝ) ≤ 𝔟 ^ (-((1e-10 : ℝ) / 30)) := by
    calc ε ^ (2 / 3 : ℝ) ≤ (𝔟 ^ (-((1e-10 : ℝ) / 20))) ^ (2 / 3 : ℝ) :=
          Real.rpow_le_rpow hε0 hε (by norm_num)
      _ = 𝔟 ^ (-((1e-10 : ℝ) / 30)) := by
          rw [← Real.rpow_mul h𝔟0.le]
          norm_num
  have h2 : 𝔟 ^ (-((1e-10 : ℝ) / 20)) ≤ 𝔟 ^ (-((1e-10 : ℝ) / 30)) :=
    Real.rpow_le_rpow_of_exponent_le h𝔟 (by norm_num)
  linarith

/-- `3 log Y ≤ d₀ log 𝔟/4` when `1 ≤ Y ≤ A_b log 𝔟` and `C(1 + log u)² ≤ u` at `u = log 𝔟 ≥ 1`
with `C = 12(1 + |log A_b|)/d₀`. -/
private theorem lp_loglog {Y u Ab : ℝ} (hAb : 0 < Ab) (hY1 : 1 ≤ Y) (hYu : Y ≤ Ab * u)
    (hu : 1 ≤ u) (h : 12 * (1 + |Real.log Ab|) / (1e-10 : ℝ) * (1 + Real.log u) ^ 2 ≤ u ^ (1 : ℝ)) :
    3 * Real.log Y ≤ (1e-10 : ℝ) * u / 4 := by
  rw [Real.rpow_one] at h
  have hu0 : 0 < u := by linarith
  have hlY : Real.log Y ≤ Real.log Ab + Real.log u := by
    rw [← Real.log_mul hAb.ne' hu0.ne']
    exact Real.log_le_log (by linarith) hYu
  have hlu : 0 ≤ Real.log u := Real.log_nonneg hu
  have hA : Real.log Ab ≤ |Real.log Ab| := le_abs_self _
  have hA0 : 0 ≤ |Real.log Ab| := abs_nonneg _
  have h1 : Real.log Ab + Real.log u ≤ (1 + |Real.log Ab|) * (1 + Real.log u) ^ 2 := by
    have hsq : 1 + Real.log u ≤ (1 + Real.log u) ^ 2 := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left hsq (by linarith : (0 : ℝ) ≤ 1 + |Real.log Ab|)
    have h4 : 0 ≤ |Real.log Ab| * Real.log u := mul_nonneg hA0 hlu
    nlinarith
  have h2 : 12 * (1 + |Real.log Ab|) / (1e-10 : ℝ) * (1 + Real.log u) ^ 2 =
      (12 / (1e-10 : ℝ)) * ((1 + |Real.log Ab|) * (1 + Real.log u) ^ 2) := by ring
  rw [h2] at h
  nlinarith

/-- If `N_y = cA_y` with `c` real and both brackets of `N` are at most `t`, then
`c² ∑_y ‖A_y w‖² ≤ t‖w‖²` and `c² ∑_y ‖A_y* w‖² ≤ t‖w‖²`. -/
private theorem lp_noise_bracket {c t : ℝ} (A N : Site l → Matrix (Site l) (Site l) ℂ)
    (hN : ∀ y, N y = ((c : ℝ) : ℂ) • A y) (ht : 0 ≤ t)
    (h1 : OpNormLe (∑ y, (N y)ᴴ * N y) t) (h2 : OpNormLe (∑ y, N y * (N y)ᴴ) t)
    (w : Site l → ℂ) :
    c ^ 2 * ∑ y, ∑ p, ‖(A y *ᵥ w) p‖ ^ 2 ≤ t * ∑ p, ‖w p‖ ^ 2 ∧
      c ^ 2 * ∑ y, ∑ p, ‖((A y)ᴴ *ᵥ w) p‖ ^ 2 ≤ t * ∑ p, ‖w p‖ ^ 2 := by
  simp only [hN] at h1 h2
  rw [(lp_noise_sq c A).1] at h1
  rw [(lp_noise_sq c A).2] at h2
  exact ⟨lp_bracket ht h1 w, lp_bracket (B := fun y => (A y)ᴴ) ht h2 w⟩

/-- The node times are at most the final time. -/
private theorem lp_time_le {n : ℕ} (g : GridNodes n) (j : ℕ) :
    gridTime g j ≤ g.time (Fin.last n) :=
  g.strictMono.monotone (Fin.le_last _)

/-! ### Thresholds -/

/-- For `a > 0`, `C(1 + log x)² ≤ x^a` for all large `x`. -/
private theorem lp_ev (a C : ℝ) (ha : 0 < a) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → C * (1 + Real.log x) ^ 2 ≤ x ^ a := by
  have h1 : (fun x : ℝ => Real.log x ^ (2 : ℝ)) =o[Filter.atTop] fun x => x ^ a :=
    isLittleO_log_rpow_rpow_atTop 2 ha
  have h2 : Real.log =o[Filter.atTop] fun x => x ^ a := isLittleO_log_rpow_atTop ha
  have h3 : (fun _ : ℝ => (1 : ℝ)) =o[Filter.atTop] fun x => x ^ a :=
    (Asymptotics.isLittleO_one_left_iff ℝ).2
      (tendsto_norm_atTop_atTop.comp (tendsto_rpow_atTop ha))
  have h := (h3.add (h2.const_mul_left 2)).add h1
  have hc : (0 : ℝ) < 1 / (|C| + 1) := by positivity
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.1
    ((h.bound hc).and (Filter.eventually_ge_atTop (0 : ℝ)))
  refine ⟨x₀, fun x hx => ?_⟩
  obtain ⟨hb, hx0⟩ := hx₀ x hx
  have e : (1 : ℝ) + 2 * Real.log x + Real.log x ^ (2 : ℝ) = (1 + Real.log x) ^ 2 := by
    rw [Real.rpow_two]
    ring
  rw [e, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hx0 a)] at hb
  have hxa := Real.rpow_nonneg hx0 a
  have hC : C * (1 + Real.log x) ^ 2 ≤ |C| * (1 + Real.log x) ^ 2 :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg _)
  have hC1 : |C| * (1 / (|C| + 1)) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]
    linarith
  calc C * (1 + Real.log x) ^ 2 ≤ |C| * (1 + Real.log x) ^ 2 := hC
    _ ≤ |C| * (1 / (|C| + 1) * x ^ a) := mul_le_mul_of_nonneg_left hb (abs_nonneg C)
    _ = (|C| * (1 / (|C| + 1))) * x ^ a := by ring
    _ ≤ 1 * x ^ a := mul_le_mul_of_nonneg_right hC1 hxa
    _ = x ^ a := one_mul _

/-- The union bound of the three tests at tolerance `r = 𝔟^{−d₀/100}` with
`σ² = C_t T φ`, `T = d₀ log 𝔟`, `φ = 2𝔟^{−d₀/30}`, `d₀ = 10⁻¹⁰`: `r²/(8σ²) = 𝔟^{d₀/75}/(16C_tT)`,
and `3 · 2c e^{−r²/(8σ²)} ≤ 𝔪^{−D_*}` once `c ≤ 𝔪^{2C_L}` and `𝔟^{d₀/75}` dominates. -/
private theorem lp_final {𝔪 𝔟 Ct DS CL Ab c : ℝ} (h𝔪 : 0 < 𝔪) (h𝔟 : 0 < 𝔟)
    (hlog𝔟 : 1 ≤ Real.log 𝔟) (hCt : 0 < Ct) (hK : 0 ≤ DS + 2 * CL) (hAb : 0 ≤ Ab)
    (hlogA : Real.log 𝔪 ≤ Ab * Real.log 𝔟) (hc : c ≤ 𝔪 ^ (2 * CL))
    (h3 : 16 * Ct * 1e-10 * (Real.log 6 + (DS + 2 * CL) * Ab) * (1 + Real.log 𝔟) ^ 2 ≤
      𝔟 ^ ((1e-10 : ℝ) / 75)) :
    3 * (2 * c * Real.exp (-(𝔟 ^ (-((1e-10 : ℝ) / 100))) ^ 2 /
      (8 * (Ct * ((1e-10 : ℝ) * Real.log 𝔟) * (2 * 𝔟 ^ (-((1e-10 : ℝ) / 30))))))) ≤
      𝔪 ^ (-DS) := by
  rw [neg_div]
  set u := Real.log 𝔟 with hu
  set X := (𝔟 ^ (-((1e-10 : ℝ) / 100))) ^ 2 /
    (8 * (Ct * ((1e-10 : ℝ) * u) * (2 * 𝔟 ^ (-((1e-10 : ℝ) / 30))))) with hXdef
  have hu0 : 0 < u := by linarith
  have hX : X = 𝔟 ^ ((1e-10 : ℝ) / 75) / (16 * Ct * 1e-10 * u) := by
    have e1 : (𝔟 ^ (-((1e-10 : ℝ) / 100))) ^ 2 = 𝔟 ^ (-((1e-10 : ℝ) / 50)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔟.le]
      norm_num
    have e2 : 𝔟 ^ ((1e-10 : ℝ) / 75) * 𝔟 ^ (-((1e-10 : ℝ) / 30)) =
        𝔟 ^ (-((1e-10 : ℝ) / 50)) := by
      rw [← Real.rpow_add h𝔟]
      norm_num
    have hp : 0 < 𝔟 ^ (-((1e-10 : ℝ) / 30)) := Real.rpow_pos_of_pos h𝔟 _
    rw [hXdef, e1, ← e2]
    field_simp
    ring
  have hlog6 : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
  have hKA : 0 ≤ (DS + 2 * CL) * Ab := mul_nonneg hK hAb
  have hXlow : Real.log 6 + (DS + 2 * CL) * Real.log 𝔪 ≤ X := by
    rw [hX, le_div_iff₀ (by positivity)]
    have h1 : Real.log 6 + (DS + 2 * CL) * Real.log 𝔪 ≤
        Real.log 6 + (DS + 2 * CL) * Ab * u := by
      have := mul_le_mul_of_nonneg_left hlogA hK
      linarith
    have h2 : u * (Real.log 6 + (DS + 2 * CL) * Ab * u) ≤
        (Real.log 6 + (DS + 2 * CL) * Ab) * (1 + u) ^ 2 := by
      have a1 : Real.log 6 * u ≤ Real.log 6 * (1 + u) ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) hlog6
      have a2 : (DS + 2 * CL) * Ab * u ^ 2 ≤ (DS + 2 * CL) * Ab * (1 + u) ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) hKA
      nlinarith
    have h4 : 0 ≤ 16 * Ct * 1e-10 := by positivity
    calc (Real.log 6 + (DS + 2 * CL) * Real.log 𝔪) * (16 * Ct * 1e-10 * u) ≤
          (Real.log 6 + (DS + 2 * CL) * Ab * u) * (16 * Ct * 1e-10 * u) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 16 * Ct * 1e-10 * (u * (Real.log 6 + (DS + 2 * CL) * Ab * u)) := by ring
      _ ≤ 16 * Ct * 1e-10 * ((Real.log 6 + (DS + 2 * CL) * Ab) * (1 + u) ^ 2) :=
          mul_le_mul_of_nonneg_left h2 h4
      _ = _ := by ring
      _ ≤ _ := h3
  have hE : Real.exp (-X) ≤ (1 / 6) * 𝔪 ^ (-(DS + 2 * CL)) := by
    calc Real.exp (-X) ≤ Real.exp (-(Real.log 6 + (DS + 2 * CL) * Real.log 𝔪)) :=
          Real.exp_le_exp.2 (by linarith)
      _ = (1 / 6) * 𝔪 ^ (-(DS + 2 * CL)) := by
        have e : -(Real.log 6 + (DS + 2 * CL) * Real.log 𝔪) =
            -Real.log 6 + Real.log 𝔪 * (-(DS + 2 * CL)) := by ring
        rw [e, Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num),
          ← Real.rpow_def_of_pos h𝔪]
        ring
  have hpow : 𝔪 ^ (2 * CL) * 𝔪 ^ (-(DS + 2 * CL)) = 𝔪 ^ (-DS) := by
    rw [← Real.rpow_add h𝔪]
    ring_nf
  have hexp := Real.exp_pos (-X)
  have hm1 : 0 ≤ 𝔪 ^ (2 * CL) := Real.rpow_nonneg h𝔪.le _
  calc 3 * (2 * c * Real.exp (-X)) ≤ 3 * (2 * 𝔪 ^ (2 * CL) * Real.exp (-X)) := by
        have := mul_le_mul_of_nonneg_right hc hexp.le
        linarith
    _ ≤ 3 * (2 * 𝔪 ^ (2 * CL) * ((1 / 6) * 𝔪 ^ (-(DS + 2 * CL)))) := by
        have := mul_le_mul_of_nonneg_left hE hm1
        linarith
    _ = 𝔪 ^ (-DS) := by
        rw [← hpow]
        ring

/-- The primitive tests of §13.9 on the grid at tolerance `𝔟^{−d₀/100}`: for every `C_* > 0`,
`B_* > 0`, `C_L ≥ 4`, `D_* > 0`, `A_b ≥ 1` and `a_ρ ≥ 19` there are `A_g`, `𝔪₀` such that, in the
window with a base `0 < 𝔟 ≤ 2𝔪`, `𝔪 ≤ 𝔟^{A_b}`, on every grid with final time at most
`d₀ log 𝔟` and mesh `≤ V^{−A_g}`, and for every stopping index `τ` from node `0`, one of the
three tests fails on a window `k₁ ≤ k₂ ≤ n` with `s_{k₁} ≥ d₀ log 𝔟 / 2` that ends before `τ` and
before the first failure of the node conditions of §13.9 at `Δ = C_*Y^{−.15}` with probability
at most `𝔪^{−D_*}`. -/
theorem cl_latePrimitive (aE cg Cg : ℝ) (haE : 0 < aE) (hcg : 0 < cg) (hCg : 0 < Cg) :
    ∀ Cs Bs CL DS Ab aρ : ℝ, 0 < Cs → 0 < Bs → 4 ≤ CL → 0 < DS → 1 ≤ Ab → 19 ≤ aρ →
    ∃ Ag 𝔪₀ : ℝ, ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ (1e-10 : ℝ) * Real.log 𝔟 → g.MeshCond ((l : ℝ) ^ 2) Ag →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    ∀ τ : GridSpace (Site l) n Ωs → ℕ, IsStopIdx 0 τ →
    (gridMeasure P).real {ω | ∃ k₁ k₂ : ℕ, k₁ ≤ k₂ ∧ k₂ ≤ n ∧
      k₂ ≤ min (τ ω) (lateNodeStop E 𝔪 ρ (Cs * m.im ^ (-(0.15 : ℝ))) Bs m g ω) ∧
      (1e-10 : ℝ) * Real.log 𝔟 / 2 ≤ gridTime g k₁ ∧
      ¬ LatePrimTests E (1 / 𝔪) ρ (𝔟 ^ (-((1e-10 : ℝ) / 100))) m g ω k₁ k₂} ≤ 𝔪 ^ (-DS) := by
  classical
  intro Cs Bs CL DS Ab aρ hCs hBs hCL hDS hAb haρ
  obtain ⟨C₁, A₁, C₂, 𝔪₁, -, -, hC₂, hPc⟩ :=
    comparisonStep_procCaps aE cg Cg CL 1 aρ haE hcg hCL (by norm_num) haρ
  obtain ⟨𝔪₂, hMs⟩ := comparisonStep_measurable aE cg Cg CL 1 aρ haE hcg hCL (by norm_num) haρ
  obtain ⟨𝔪₃, -, hBr⟩ := comparisonNode_branch aE cg Cg CL 1 aρ haE hcg hCL (by norm_num) haρ
  have hmc : 0 < min 1 cg := lt_min one_pos hcg
  have hmc1 : min 1 cg ≤ 1 := min_le_left _ _
  have hCa : 1 ≤ 4 / min 1 cg := by
    rw [le_div_iff₀ hmc]
    linarith
  obtain ⟨Can, hCan, hAn⟩ := cl_analytic (4 / min 1 cg) (2 * CL + 10) hCa (by linarith)
  obtain ⟨𝔪₄, hSc⟩ := late_scales aE haE
  set Ct : ℝ := 2 * C₂ + Can with hCt
  have hCt0 : 0 < Ct := by positivity
  obtain ⟨b₁, hb₁⟩ := lp_ev ((1e-10 : ℝ) / 75)
    (16 * Ct * 1e-10 * (Real.log 6 + (DS + 2 * CL) * Ab)) (by norm_num)
  obtain ⟨b₂, hb₂⟩ := lp_ev ((1e-10 : ℝ) / 80) 5 (by norm_num)
  obtain ⟨u₀, hu₀⟩ := lp_ev 1 (12 * (1 + |Real.log Ab|) / (1e-10 : ℝ)) one_pos
  obtain ⟨x₁, hx₁⟩ := lp_ev (1 / 2) Bs (by norm_num)
  set B₀ : ℝ := max (max b₁ b₂) (max (Real.exp (max 1 u₀)) 1) with hB₀
  set c₀ : ℝ := min aE 1 / (4 * Real.pi) with hc₀
  have hc₀0 : 0 < c₀ := by
    have : 0 < min aE 1 := lt_min haE one_pos
    positivity
  set L : ℝ := max 1 ((8 * Cs / min 1 cg) ^ (1 / (0.15 : ℝ))) with hL
  refine ⟨1, max (max (max 𝔪₁ 𝔪₂) (max 𝔪₃ 𝔪₄))
    (max (max (B₀ ^ Ab) (Real.exp (L / c₀))) (max x₁ (Real.exp 1))), ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟 h𝔟𝔪 h𝔪𝔟 l _ hl hlC E hE m hm hgap n Ωs _ P _ g hT _ ρ τ hτ
  obtain ⟨⟨⟨h𝔪1, h𝔪2⟩, h𝔪3, h𝔪4⟩, ⟨h𝔪B, h𝔪L⟩, h𝔪x, h𝔪e⟩ := by
    simp only [max_le_iff] at h𝔪
    exact h𝔪
  -- scales
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp 1
    linarith
  have h𝔪2' : 2 ≤ 𝔪 := le_trans hexp1 h𝔪e
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hlog𝔪 : 1 ≤ Real.log 𝔪 := (Real.le_log_iff_exp_le h𝔪0).2 h𝔪e
  obtain ⟨hYlo, hYhi⟩ := hSc 𝔪 h𝔪4 l hl E hE m hm
  have hLc : L ≤ c₀ * Real.log 𝔪 := by
    have h1 : L / c₀ ≤ Real.log 𝔪 := (Real.le_log_iff_exp_le h𝔪0).2 h𝔪L
    rw [div_le_iff₀ hc₀0] at h1
    linarith
  have hYL : L ≤ m.im := hLc.trans hYlo
  have hY1 : 1 ≤ m.im := (le_max_left _ _).trans hYL
  have hY0 : 0 < m.im := by linarith
  have hΔle : Cs * m.im ^ (-(0.15 : ℝ)) ≤ min 1 cg / 8 := by
    have hK : (8 * Cs / min 1 cg) ^ (1 / (0.15 : ℝ)) ≤ m.im := (le_max_right _ _).trans hYL
    have h1 : 8 * Cs / min 1 cg ≤ m.im ^ (0.15 : ℝ) := by
      have := Real.rpow_le_rpow (by positivity) hK (by norm_num : (0 : ℝ) ≤ 0.15)
      rwa [← Real.rpow_mul (by positivity), show (1 / (0.15 : ℝ)) * 0.15 = 1 by norm_num,
        Real.rpow_one] at this
    rw [Real.rpow_neg hY0.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hmc] at h1
    linarith
  -- the base is large
  have hB1 : 1 ≤ B₀ := le_trans (le_max_right _ _) (le_max_right _ _)
  have hB0𝔟 : B₀ ≤ 𝔟 :=
    (Real.rpow_le_rpow_iff (by linarith) h𝔟.le (by linarith)).1 (h𝔪B.trans h𝔪𝔟)
  have h𝔟1 : 1 ≤ 𝔟 := hB1.trans hB0𝔟
  have hu : max 1 u₀ ≤ Real.log 𝔟 :=
    (Real.le_log_iff_exp_le h𝔟).2 ((le_trans (le_max_left _ _) (le_max_right _ _)).trans hB0𝔟)
  have hlog𝔟 : 1 ≤ Real.log 𝔟 := (le_max_left _ _).trans hu
  have hlogA : Real.log 𝔪 ≤ Ab * Real.log 𝔟 := by
    have := Real.log_le_log h𝔪0 h𝔪𝔟
    rwa [Real.log_rpow h𝔟] at this
  have hlog𝔟𝔪 : Real.log 𝔟 ≤ 2 * Real.log 𝔪 := by
    have h1 := Real.log_le_log h𝔟 h𝔟𝔪
    rw [Real.log_mul (by norm_num) h𝔪0.ne'] at h1
    have := Real.log_two_lt_d9
    linarith
  have hTm : g.time (Fin.last n) ≤ 1 * Real.log 𝔪 := by linarith
  have hsT : ∀ j, gridTime g j ≤ 1 * Real.log 𝔪 := fun j => (lp_time_le g j).trans hTm
  have hloglog : 3 * Real.log m.im ≤ (1e-10 : ℝ) * Real.log 𝔟 / 4 :=
    lp_loglog (by linarith) hY1 (hYhi.trans hlogA) hlog𝔟 (hu₀ _ ((le_max_right _ _).trans hu))
  have hBsm : Bs * Real.log 𝔪 ≤ 𝔪 ^ (1 / 2 : ℝ) := by
    have h := hx₁ 𝔪 h𝔪x
    have h' : Real.log 𝔪 ≤ (1 + Real.log 𝔪) ^ 2 := by
      have := sq_nonneg (Real.log 𝔪)
      have e : (1 + Real.log 𝔪) ^ 2 = 1 + 2 * Real.log 𝔪 + Real.log 𝔪 ^ 2 := by ring
      linarith
    linarith [mul_le_mul_of_nonneg_left h' hBs.le]
  have h5 : 5 ≤ 𝔟 ^ ((1e-10 : ℝ) / 80) := by
    have h := hb₂ 𝔟 ((le_trans (le_max_right _ _) (le_max_left _ _)).trans hB0𝔟)
    have h' : 1 ≤ (1 + Real.log 𝔟) ^ 2 := by
      have := sq_nonneg (Real.log 𝔟)
      have e : (1 + Real.log 𝔟) ^ 2 = 1 + 2 * Real.log 𝔟 + Real.log 𝔟 ^ 2 := by ring
      linarith
    linarith [mul_le_mul_of_nonneg_left h' (by norm_num : (0 : ℝ) ≤ 5)]
  have h3 := hb₁ 𝔟 ((le_trans (le_max_left _ _) (le_max_left _ _)).trans hB0𝔟)
  have hcard : (Fintype.card (Site l) : ℝ) ≤ 𝔪 ^ (2 * CL) := by
    have e : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
      simp [Fintype.card_prod, ZMod.card, sq]
    rw [e, mul_comm, Real.rpow_mul h𝔪0.le, Real.rpow_two]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hlC 2
  -- the stopping index and the coefficients
  set Δ : ℝ := Cs * m.im ^ (-(0.15 : ℝ)) with hΔ
  obtain ⟨hstop, hstopN⟩ := lateNodeStop_isStopIdx (l := l) (Ωs := Ωs) E 𝔪 ρ Δ Bs m g
  set τ' : GridSpace (Site l) n Ωs → ℕ := fun ω => min (τ ω) (lateNodeStop E 𝔪 ρ Δ Bs m g ω)
    with hτ'
  have hτ'S : IsStopIdx 0 τ' := by
    intro j
    have e : {ω : GridSpace (Site l) n Ωs | τ' ω ≤ j} =
        {ω | τ ω ≤ j} ∪ {ω | lateNodeStop E 𝔪 ρ Δ Bs m g ω ≤ j} := by
      ext ω
      simp [hτ', min_le_iff]
    rw [e]
    exact (hτ j).union (hstop j)
  have hLate : ∀ ω j, j < min (τ' ω) n → LateNode E 𝔪 ρ Δ Bs m g ω j := fun ω j hj =>
    (hstopN ω).1 j (lt_of_lt_of_le hj ((min_le_left _ _).trans (min_le_right _ _)))
  set s₀ : ℝ := (1e-10 : ℝ) * Real.log 𝔟 / 2 with hs₀
  set BF : ℕ → Site l → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ := fun j y ω =>
    if s₀ ≤ gridTime g j then
      comparisonStep_linProc E 𝔪 cg ρ m g (fun d => diagonal d.ν) j y ω *
        diagonal (fun b => (((m.im / ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0 b).im : ℝ)) : ℂ))
    else 0 with hBF
  set BQ : ℕ → Site l → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ := fun j y ω =>
    if s₀ ≤ gridTime g j then
      comparisonStep_linProc E 𝔪 cg ρ m g (fun d => analyticQ d.G d.β) j y ω
    else 0 with hBQ
  set BP : ℕ → Site l → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ := fun j y ω =>
    if s₀ ≤ gridTime g j then comparisonStep_linProc E 𝔪 cg ρ m g pNat j y ω else 0 with hBP
  -- measurability
  have hMj := fun j => hMs 𝔪 h𝔪2 l hl hlC E hE m hm hgap n Ωs g hTm j
  have hobsF : (fun d : RespData l => diagonal d.ν) ∈ comparisonNode_obs (l := l) := by
    simp [comparisonNode_obs]
  have hobsQ : (fun d : RespData l => analyticQ d.G d.β) ∈ comparisonNode_obs (l := l) := by
    simp [comparisonNode_obs]
  -- the branch at a good node
  have hbranch : ∀ (ω : GridSpace (Site l) n Ωs) j, comparisonStep_good E 𝔪 cg ρ m g ω j →
      BranchState E (1 / 𝔪) m.im (2 * CL + 10) (4 / min 1 cg) 𝔪
        (fun q => (contStep E (1 / 𝔪) ρ q ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0)).getD 0)
        {q | ‖q.1 - gridX g (1 / 𝔪) j ω‖ + |q.2 - gridTime g j| <
          1 / (1000 * (4 / min 1 cg)) * ((l : ℝ) ^ 2) ^ (-18 : ℝ) * ρ}
        (gridX g (1 / 𝔪) j ω, gridTime g j) ∧
      (contStep E (1 / 𝔪) ρ (gridX g (1 / 𝔪) j ω, gridTime g j)
        ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0)).getD 0 = (rootPath E (1 / 𝔪) ρ m g ω j).getD 0 :=
    fun ω j hgood => by
      obtain ⟨h1, h2, -⟩ := hBr 𝔪 h𝔪3 l hl hlC E hE m hm hgap
        (gridX g (1 / 𝔪) j ω, gridTime g j) ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0)
        (lp_time_nonneg g j) (hsT j) hgood.2
      exact ⟨h1, h2⟩
  have hBFm : ∀ j y, Measurable[gridPast j] (BF j y) := by
    intro j y
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast j
    by_cases hc : s₀ ≤ gridTime g j
    · have hlin := ((hMj j).2 _ hobsF).1 y
      have hν := (rootPath_measurable (l := l) (Ωs := Ωs) E (1 / 𝔪) ρ m g j).2
      refine Measurable.of_eval_matrix _ fun a b => ?_
      simp only [hBF, hc, ↓reduceIte, mul_diagonal]
      exact hlin.eval_matrix.mul (Complex.measurable_ofReal.comp (measurable_const.div
        (Complex.measurable_im.comp ((measurable_pi_apply b).comp hν))))
    · simp only [hBF, hc, ↓reduceIte]
      exact measurable_const
  have hBQm : ∀ j y, Measurable[gridPast j] (BQ j y) := by
    intro j y
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast j
    by_cases hc : s₀ ≤ gridTime g j
    · simp only [hBQ, hc, ↓reduceIte]
      exact ((hMj j).2 _ hobsQ).1 y
    · simp only [hBQ, hc, ↓reduceIte]
      exact measurable_const
  have hBPm : ∀ j y, Measurable[gridPast j] (BP j y) := by
    intro j y
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast j
    by_cases hc : s₀ ≤ gridTime g j
    · simp only [hBP, hc, ↓reduceIte]
      refine lp_pNat_meas E 𝔪 cg ρ m g j y (hMj j).1 fun ω hgood a b => ?_
      obtain ⟨⟨-, -, -, ⟨hUo, hcd, hroot⟩, hpU, -⟩, -⟩ := hbranch ω j hgood
      exact lp_pNat_diff (Y := m.im) (hcd.contDiffAt (hUo.mem_nhds hpU)) (hroot _ hpU).1 a b
    · simp only [hBP, hc, ↓reduceIte]
      exact measurable_const
  -- the brackets at a node
  have hφ0 : 0 ≤ 2 * 𝔟 ^ (-((1e-10 : ℝ) / 30)) := by positivity
  have hγ0 : (0 : ℝ) < 1 / 𝔪 := by positivity
  have hnode : ∀ (ω : GridSpace (Site l) n Ωs) j, j < min (τ' ω) n → s₀ ≤ gridTime g j →
      ∀ w : Site l → ℂ,
      (g.stepVarN (1 / 𝔪) j * ∑ y, ∑ p, ‖(BF j y ω *ᵥ w) p‖ ^ 2 ≤
        Ct * (2 * 𝔟 ^ (-((1e-10 : ℝ) / 30))) * (∑ p, ‖w p‖ ^ 2) *
          (gridTime g (j + 1) - gridTime g j) ∧
      g.stepVarN (1 / 𝔪) j * ∑ y, ∑ p, ‖((BF j y ω)ᴴ *ᵥ w) p‖ ^ 2 ≤
        Ct * (2 * 𝔟 ^ (-((1e-10 : ℝ) / 30))) * (∑ p, ‖w p‖ ^ 2) *
          (gridTime g (j + 1) - gridTime g j)) ∧
      (g.stepVarN (1 / 𝔪) j * ∑ y, ∑ p, ‖(BQ j y ω *ᵥ w) p‖ ^ 2 ≤
        Ct * (2 * 𝔟 ^ (-((1e-10 : ℝ) / 30))) * (∑ p, ‖w p‖ ^ 2) *
          (gridTime g (j + 1) - gridTime g j) ∧
      g.stepVarN (1 / 𝔪) j * ∑ y, ∑ p, ‖((BQ j y ω)ᴴ *ᵥ w) p‖ ^ 2 ≤
        Ct * (2 * 𝔟 ^ (-((1e-10 : ℝ) / 30))) * (∑ p, ‖w p‖ ^ 2) *
          (gridTime g (j + 1) - gridTime g j)) ∧
      (g.stepVarN (1 / 𝔪) j * ∑ y, ∑ p, ‖(BP j y ω *ᵥ w) p‖ ^ 2 ≤
        Ct * (2 * 𝔟 ^ (-((1e-10 : ℝ) / 30))) * (∑ p, ‖w p‖ ^ 2) *
          (gridTime g (j + 1) - gridTime g j) ∧
      g.stepVarN (1 / 𝔪) j * ∑ y, ∑ p, ‖((BP j y ω)ᴴ *ᵥ w) p‖ ^ 2 ≤
        Ct * (2 * 𝔟 ^ (-((1e-10 : ℝ) / 30))) * (∑ p, ‖w p‖ ^ 2) *
          (gridTime g (j + 1) - gridTime g j)) := by
    intro ω j hj hc w
    obtain ⟨hgood, hIm⟩ := lp_node h𝔪0 hcg hm hgap hΔle g ω j (hLate ω j hj)
    have hεb := (hLate ω j hj).2.2.2.2
    have hs3 : 3 * Real.log m.im ≤ gridTime g j := by
      have : 0 ≤ (1e-10 : ℝ) * Real.log 𝔟 := by positivity
      linarith
    have hεs := lp_eps_small hBs hY1 hYhi h𝔪2' h𝔟1 h𝔟𝔪 hc hloglog hBsm h5 (hεb hs3)
    have hε0 := lp_eps_nonneg (E := E) (hγ0.le) hY0.le
      (gridX g (1 / 𝔪) j ω, gridTime g j) ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0)
    obtain ⟨hεb₂, hb₂φ⟩ := lp_b2 hε0 h𝔟1 hεs
    obtain ⟨-, hF, hQ1, hQ2, -⟩ := hPc 𝔪 h𝔪1 l hl hlC E hE m hm hgap n Ωs g hTm ω j
    obtain ⟨hv0, hvle⟩ := lp_stepVar g hγ0.le j
    have hΔs : 0 ≤ gridTime g (j + 1) - gridTime g j :=
      sub_nonneg.2 (lp_time_mono g (Nat.le_succ j))
    have hW0 : 0 ≤ ∑ p, ‖w p‖ ^ 2 := Finset.sum_nonneg fun p _ => sq_nonneg _
    obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
        ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0)).J 0 / (clData E (1 / 𝔪) m.im
          (gridX g (1 / 𝔪) j ω, gridTime g j) ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0)).m :=
      ⟨_, rfl⟩
    obtain ⟨Δs, hΔsdef⟩ : ∃ Δs : ℝ, Δs = gridTime g (j + 1) - gridTime g j := ⟨_, rfl⟩
    rw [← hΔsdef] at hΔs hvle ⊢
    have hε0' : 0 ≤ ε := by rw [hεdef]; exact hε0
    have hεs' : ε ≤ 𝔟 ^ (-((1e-10 : ℝ) / 20)) := by rw [hεdef]; exact hεs
    obtain ⟨hεb₂', hb₂φ'⟩ := lp_b2 hε0' h𝔟1 hεs'
    have hb0 : 0 ≤ ε ^ (2 / 3 : ℝ) + ε := add_nonneg (Real.rpow_nonneg hε0' _) hε0'
    set v := g.stepVarN (1 / 𝔪) j with hv
    set W := ∑ p, ‖w p‖ ^ 2 with hW
    have hgen : ∀ k e : ℝ, 0 ≤ k → k ≤ Ct → 0 ≤ e → e ≤ 2 * 𝔟 ^ (-((1e-10 : ℝ) / 30)) →
        k * e * W * Δs ≤ Ct * (2 * 𝔟 ^ (-((1e-10 : ℝ) / 30))) * W * Δs := by
      intro k e hk hkC he heφ
      have h1 : k * e ≤ Ct * (2 * 𝔟 ^ (-((1e-10 : ℝ) / 30))) :=
        mul_le_mul hkC heφ he (by linarith)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hW0) hΔs
    have hC2Ct : 2 * C₂ ≤ Ct := by linarith
    -- the field
    set M : Site l → Matrix (Site l) (Site l) ℂ := fun y =>
      comparisonStep_linProc E 𝔪 cg ρ m g (fun d => diagonal d.ν) j y ω with hMdef
    have hF' : OpNormLe (((v : ℝ) : ℂ) • ∑ y, (M y)ᴴ * M y) (C₂ * Δs * ε) := by
      rw [hεdef, hΔsdef]
      exact hF
    have hD : ∀ p, |m.im / (((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) p).im| ≤ 8 / 7 := by
      intro p
      have h7 := hIm p
      have hpos : 0 < (((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) p).im := by linarith
      rw [abs_of_nonneg (div_nonneg hY0.le hpos.le), div_le_iff₀ hpos]
      linarith
    have hMdiag : ∀ y a b, a ≠ b → (M y * diagonal (fun b => (((m.im /
        ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0 b).im : ℝ)) : ℂ))) a b = 0 := by
      intro y a b hab
      rw [mul_diagonal]
      simp only [hMdef, comparisonStep_linProc, hgood, ↓reduceIte, comparisonStep_lin,
        comparisonNode_fn, of_apply, diagonal_apply_ne _ hab]
      simp
    have hBFe : ∀ y, BF j y ω = M y * diagonal (fun b => (((m.im /
        ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0 b).im : ℝ)) : ℂ)) := fun y => by
      simp only [hBF, hc, ↓reduceIte, hMdef]
    have hF1 : v * ∑ y, ∑ p, ‖(BF j y ω *ᵥ w) p‖ ^ 2 ≤ Ct * (2 * 𝔟 ^ (-((1e-10 : ℝ) / 30))) *
        W * Δs := by
      simp only [hBFe, ← mulVec_mulVec]
      have h1 := lp_bracket (mul_nonneg (mul_nonneg hC₂.le hΔs) hε0') hF' (diagonal (fun b =>
        (((m.im / ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0 b).im : ℝ)) : ℂ)) *ᵥ w)
      have h2 := lp_diag_scale hD w
      have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (mul_nonneg hC₂.le hΔs) hε0')
      have h4 := hgen (2 * C₂) ε (by linarith) hC2Ct hε0' (hεb₂'.trans hb₂φ')
      have h5 : 0 ≤ C₂ * Δs * ε * W := mul_nonneg (mul_nonneg (mul_nonneg hC₂.le hΔs) hε0') hW0
      rw [← hW] at h3
      linarith
    have hF2 : v * ∑ y, ∑ p, ‖((BF j y ω)ᴴ *ᵥ w) p‖ ^ 2 ≤ Ct * (2 * 𝔟 ^ (-((1e-10 : ℝ) / 30))) *
        W * Δs := by
      have e : ∀ y, ∑ p, ‖((BF j y ω)ᴴ *ᵥ w) p‖ ^ 2 = ∑ p, ‖(BF j y ω *ᵥ w) p‖ ^ 2 :=
        fun y => lp_diag_adj (by rw [hBFe y]; exact hMdiag y) w
      simp only [e]
      exact hF1
    -- `Q`
    set MQ : Site l → Matrix (Site l) (Site l) ℂ := fun y =>
      comparisonStep_linProc E 𝔪 cg ρ m g (fun d => analyticQ d.G d.β) j y ω with hMQdef
    have hQ1' : OpNormLe (((v : ℝ) : ℂ) • ∑ y, (MQ y)ᴴ * MQ y)
        (C₂ * Δs * (ε ^ (2 / 3 : ℝ) + ε)) := by
      rw [hεdef, hΔsdef]
      exact hQ1
    have hQ2' : OpNormLe (((v : ℝ) : ℂ) • ∑ y, ((MQ y)ᴴ)ᴴ * (MQ y)ᴴ)
        (C₂ * Δs * (ε ^ (2 / 3 : ℝ) + ε)) := by
      simp only [conjTranspose_conjTranspose]
      rw [hεdef, hΔsdef]
      exact hQ2
    have hBQe : ∀ y, BQ j y ω = MQ y := fun y => by simp only [hBQ, hc, ↓reduceIte, hMQdef]
    have hq0 : 0 ≤ C₂ * Δs * (ε ^ (2 / 3 : ℝ) + ε) := mul_nonneg (mul_nonneg hC₂.le hΔs) hb0
    have hq4 := hgen C₂ (ε ^ (2 / 3 : ℝ) + ε) hC₂.le (by linarith) hb0 hb₂φ'
    have hQa : v * ∑ y, ∑ p, ‖(BQ j y ω *ᵥ w) p‖ ^ 2 ≤ Ct * (2 * 𝔟 ^ (-((1e-10 : ℝ) / 30))) *
        W * Δs := by
      simp only [hBQe]
      have h1 := lp_bracket hq0 hQ1' w
      rw [← hW] at h1
      linarith
    have hQb : v * ∑ y, ∑ p, ‖((BQ j y ω)ᴴ *ᵥ w) p‖ ^ 2 ≤ Ct * (2 * 𝔟 ^ (-((1e-10 : ℝ) / 30))) *
        W * Δs := by
      simp only [hBQe]
      have h1 := lp_bracket (B := fun y => (MQ y)ᴴ) hq0 hQ2' w
      beta_reduce at h1
      rw [← hW] at h1
      linarith
    -- `𝒫^♮`
    obtain ⟨hst, hνp⟩ := hbranch ω j hgood
    obtain ⟨-, hN1, hN2⟩ := hAn l E (1 / 𝔪) m.im 𝔪
      (fun q => (contStep E (1 / 𝔪) ρ q ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0)).getD 0) _ _ hst
      (fun p' => pNat (branchCl E (1 / 𝔪) m.im
        (fun q => (contStep E (1 / 𝔪) ρ q ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0)).getD 0) p'))
      (Or.inr rfl)
    have e : branchCl E (1 / 𝔪) m.im
        (fun q => (contStep E (1 / 𝔪) ρ q ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0)).getD 0)
        (gridX g (1 / 𝔪) j ω, gridTime g j) = clData E (1 / 𝔪) m.im
          (gridX g (1 / 𝔪) j ω, gridTime g j) ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) := by
      simp only [branchCl]
      rw [hνp]
    rw [e, ← hεdef] at hN1 hN2
    have hβ : 0 < remVar (1 / 𝔪) (gridTime g j) := mul_pos hγ0 (Real.exp_pos _)
    have hP := lp_noise_bracket (c := Real.sqrt (remVar (1 / 𝔪) (gridTime g j)))
      (fun y => comparisonStep_linProc E 𝔪 cg ρ m g pNat j y ω)
      (fun y => noiseM (1 / 𝔪) (fun p' => pNat (branchCl E (1 / 𝔪) m.im
        (fun q => (contStep E (1 / 𝔪) ρ q ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0)).getD 0) p'))
        (gridX g (1 / 𝔪) j ω, gridTime g j) y)
      (fun y => by
        ext a b
        simp only [noiseM, noiseCoef, comparisonStep_linProc, hgood, ↓reduceIte,
          comparisonStep_lin, of_apply, Matrix.smul_apply, smul_eq_mul]
        rfl)
      (mul_nonneg hCan.le hb0) hN1 hN2 w
    beta_reduce at hP
    rw [Real.sq_sqrt hβ.le, ← hW] at hP
    have hBPe : ∀ y, BP j y ω = comparisonStep_linProc E 𝔪 cg ρ m g pNat j y ω := fun y => by
      simp only [hBP, hc, ↓reduceIte]
    have hp4 := hgen Can (ε ^ (2 / 3 : ℝ) + ε) hCan.le (by linarith) hb0 hb₂φ'
    have hPa : v * ∑ y, ∑ p, ‖(BP j y ω *ᵥ w) p‖ ^ 2 ≤ Ct * (2 * 𝔟 ^ (-((1e-10 : ℝ) / 30))) *
        W * Δs := by
      simp only [hBPe]
      have hS : 0 ≤ ∑ y, ∑ p, ‖(comparisonStep_linProc E 𝔪 cg ρ m g pNat j y ω *ᵥ w) p‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h1 := mul_le_mul_of_nonneg_right hvle hS
      have h2 := mul_le_mul_of_nonneg_left hP.1 hΔs
      linarith
    have hPb : v * ∑ y, ∑ p, ‖((BP j y ω)ᴴ *ᵥ w) p‖ ^ 2 ≤ Ct * (2 * 𝔟 ^ (-((1e-10 : ℝ) / 30))) *
        W * Δs := by
      simp only [hBPe]
      have hS : 0 ≤ ∑ y, ∑ p,
          ‖((comparisonStep_linProc E 𝔪 cg ρ m g pNat j y ω)ᴴ *ᵥ w) p‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h1 := mul_le_mul_of_nonneg_right hvle hS
      have h2 := mul_le_mul_of_nonneg_left hP.2 hΔs
      linarith
    exact ⟨⟨hF1, hF2⟩, ⟨hQa, hQb⟩, ⟨hPa, hPb⟩⟩
  -- the brackets before `τ'`
  have hσ0 : 0 < Ct * ((1e-10 : ℝ) * Real.log 𝔟) * (2 * 𝔟 ^ (-((1e-10 : ℝ) / 30))) := by
    have : 0 < 𝔟 ^ (-((1e-10 : ℝ) / 30)) := Real.rpow_pos_of_pos h𝔟 _
    have : 0 < Real.log 𝔟 := by linarith
    positivity
  set σ := Real.sqrt (Ct * ((1e-10 : ℝ) * Real.log 𝔟) * (2 * 𝔟 ^ (-((1e-10 : ℝ) / 30))))
    with hσdef
  have hσ : 0 < σ := Real.sqrt_pos.2 hσ0
  have hσ2 : σ ^ 2 = Ct * ((1e-10 : ℝ) * Real.log 𝔟) * (2 * 𝔟 ^ (-((1e-10 : ℝ) / 30))) :=
    Real.sq_sqrt hσ0.le
  have hcap : ∀ (B : ℕ → Site l → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ),
      (∀ j y ω, ¬ s₀ ≤ gridTime g j → B j y ω = 0) →
      (∀ ω j, j < min (τ' ω) n → s₀ ≤ gridTime g j → ∀ w : Site l → ℂ,
        g.stepVarN (1 / 𝔪) j * ∑ y, ∑ p, ‖(B j y ω *ᵥ w) p‖ ^ 2 ≤
          Ct * (2 * 𝔟 ^ (-((1e-10 : ℝ) / 30))) * (∑ p, ‖w p‖ ^ 2) *
            (gridTime g (j + 1) - gridTime g j)) →
      ∀ ω (w : Site l → ℂ), ∑ j ∈ Finset.range (min (τ' ω) n), g.stepVarN (1 / 𝔪) j *
        ∑ y, ∑ p, ‖(B j y ω *ᵥ w) p‖ ^ 2 ≤ σ ^ 2 * ∑ p, ‖w p‖ ^ 2 := by
    intro B hB0 hB ω w
    have hW0 : 0 ≤ ∑ p, ‖w p‖ ^ 2 := Finset.sum_nonneg fun p _ => sq_nonneg _
    have hK : 0 ≤ Ct * (2 * 𝔟 ^ (-((1e-10 : ℝ) / 30))) * (∑ p, ‖w p‖ ^ 2) := by positivity
    have h := lp_cap_sum g (fun j => g.stepVarN (1 / 𝔪) j * ∑ y, ∑ p, ‖(B j y ω *ᵥ w) p‖ ^ 2)
      (τ' ω) hK hT fun j hj => by
        by_cases hc : s₀ ≤ gridTime g j
        · exact hB ω j hj hc w
        · simp only [hB0 j _ ω hc, Matrix.zero_mulVec, Pi.zero_apply, norm_zero, ne_eq,
            OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, mul_zero]
          exact mul_nonneg hK (sub_nonneg.2 (lp_time_mono g (Nat.le_succ j)))
    rw [hσ2]
    linarith
  have hadj : ∀ (B : ℕ → Site l → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ),
      (∀ j y ω, ¬ s₀ ≤ gridTime g j → B j y ω = 0) →
      ∀ j y ω, ¬ s₀ ≤ gridTime g j → (B j y ω)ᴴ = 0 := fun B hB j y ω hc => by
    rw [hB j y ω hc, conjTranspose_zero]
  have hF0 : ∀ j y ω, ¬ s₀ ≤ gridTime g j → BF j y ω = 0 := fun j y ω hc => by
    simp only [hBF, hc, ↓reduceIte]
  have hQ0 : ∀ j y ω, ¬ s₀ ≤ gridTime g j → BQ j y ω = 0 := fun j y ω hc => by
    simp only [hBQ, hc, ↓reduceIte]
  have hP0 : ∀ j y ω, ¬ s₀ ≤ gridTime g j → BP j y ω = 0 := fun j y ω hc => by
    simp only [hBP, hc, ↓reduceIte]
  have hr0 : (0 : ℝ) ≤ 𝔟 ^ (-((1e-10 : ℝ) / 100)) := Real.rpow_nonneg h𝔟.le _
  have tF := latePrim_test P g hγ0 hσ hr0 BF hBFm τ' hτ'S
    (hcap BF hF0 fun ω j hj hc w => (hnode ω j hj hc w).1.1)
    (hcap (fun j y ω => (BF j y ω)ᴴ) (hadj BF hF0) fun ω j hj hc w => (hnode ω j hj hc w).1.2)
  have tQ := latePrim_test P g hγ0 hσ hr0 BQ hBQm τ' hτ'S
    (hcap BQ hQ0 fun ω j hj hc w => (hnode ω j hj hc w).2.1.1)
    (hcap (fun j y ω => (BQ j y ω)ᴴ) (hadj BQ hQ0) fun ω j hj hc w =>
      (hnode ω j hj hc w).2.1.2)
  have tP := latePrim_test P g hγ0 hσ hr0 BP hBPm τ' hτ'S
    (hcap BP hP0 fun ω j hj hc w => (hnode ω j hj hc w).2.2.1)
    (hcap (fun j y ω => (BP j y ω)ᴴ) (hadj BP hP0) fun ω j hj hc w =>
      (hnode ω j hj hc w).2.2.2)
  rw [hσ2] at tF tQ tP
  -- the failure event lies in the union of the three test events
  have hgi : ∀ (ω : GridSpace (Site l) n Ωs) (k₁ k₂ : ℕ), k₂ ≤ min (τ' ω) n →
      s₀ ≤ gridTime g k₁ → ∀ i ∈ Finset.Ico k₁ k₂,
        comparisonStep_good E 𝔪 cg ρ m g ω i ∧ s₀ ≤ gridTime g i := by
    intro ω k₁ k₂ hk2' hs i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
    exact ⟨(lp_node h𝔪0 hcg hm hgap hΔle g ω i (hLate ω i (lt_of_lt_of_le hi2 hk2'))).1,
      hs.trans (lp_time_mono g hi1)⟩
  have hsub : {ω : GridSpace (Site l) n Ωs | ∃ k₁ k₂ : ℕ, k₁ ≤ k₂ ∧ k₂ ≤ n ∧
      k₂ ≤ min (τ ω) (lateNodeStop E 𝔪 ρ Δ Bs m g ω) ∧ s₀ ≤ gridTime g k₁ ∧
      ¬ LatePrimTests E (1 / 𝔪) ρ (𝔟 ^ (-((1e-10 : ℝ) / 100))) m g ω k₁ k₂} ⊆
      {ω | ∃ k₁ k₂ : ℕ, k₁ ≤ k₂ ∧ k₂ ≤ min (τ' ω) n ∧ 𝔟 ^ (-((1e-10 : ℝ) / 100)) ≤
        opNorm (∑ i ∈ Finset.Ico k₁ k₂, ((Real.sqrt (g.stepVarN (1 / 𝔪) i) : ℝ) : ℂ) •
          ∑ y, ((drawAt ω i y : ℝ) : ℂ) • BF i y ω)} ∪
      {ω | ∃ k₁ k₂ : ℕ, k₁ ≤ k₂ ∧ k₂ ≤ min (τ' ω) n ∧ 𝔟 ^ (-((1e-10 : ℝ) / 100)) ≤
        opNorm (∑ i ∈ Finset.Ico k₁ k₂, ((Real.sqrt (g.stepVarN (1 / 𝔪) i) : ℝ) : ℂ) •
          ∑ y, ((drawAt ω i y : ℝ) : ℂ) • BQ i y ω)} ∪
      {ω | ∃ k₁ k₂ : ℕ, k₁ ≤ k₂ ∧ k₂ ≤ min (τ' ω) n ∧ 𝔟 ^ (-((1e-10 : ℝ) / 100)) ≤
        opNorm (∑ i ∈ Finset.Ico k₁ k₂, ((Real.sqrt (g.stepVarN (1 / 𝔪) i) : ℝ) : ℂ) •
          ∑ y, ((drawAt ω i y : ℝ) : ℂ) • BP i y ω)} := by
    rintro ω ⟨k₁, k₂, hk12, hk2n, hk2, hs, hnt⟩
    have hk2' : k₂ ≤ min (τ' ω) n := le_min hk2 hk2n
    have hg := hgi ω k₁ k₂ hk2' hs
    simp only [LatePrimTests, not_and_or, not_le] at hnt
    rcases hnt with h | h | h
    · refine Or.inl (Or.inl ⟨k₁, k₂, hk12, hk2', h.le.trans_eq (congrArg opNorm ?_)⟩)
      unfold gridPrimitive
      refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨hgood, hci⟩ := hg i hi
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      congr 1
      simp only [hBF, hci, ↓reduceIte, comparisonStep_linProc, hgood]
      exact lp_coefF E (1 / 𝔪) m.im ρ (gridTime g i) hY0.ne' _ _ y
    · refine Or.inl (Or.inr ⟨k₁, k₂, hk12, hk2', h.le.trans_eq (congrArg opNorm ?_)⟩)
      unfold gridPrimitive
      refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨hgood, hci⟩ := hg i hi
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      congr 1
      simp only [hBQ, hci, ↓reduceIte, comparisonStep_linProc, hgood]
      exact lp_coefQ E (1 / 𝔪) m.im ρ (gridTime g i) hY0.ne' _ _ y
    · refine Or.inr ⟨k₁, k₂, hk12, hk2', h.le.trans_eq (congrArg opNorm ?_)⟩
      unfold gridPrimitive
      refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨hgood, hci⟩ := hg i hi
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      congr 1
      simp only [hBP, hci, ↓reduceIte, comparisonStep_linProc, hgood]
      exact lp_coefP E (1 / 𝔪) m.im ρ (gridTime g i) hY0.ne' _ _ y
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  refine (measureReal_mono hsub).trans ?_
  refine (measureReal_union_le _ _).trans ?_
  have hu2 := measureReal_union_le (μ := gridMeasure P)
    {ω : GridSpace (Site l) n Ωs | ∃ k₁ k₂ : ℕ, k₁ ≤ k₂ ∧ k₂ ≤ min (τ' ω) n ∧
      𝔟 ^ (-((1e-10 : ℝ) / 100)) ≤
        opNorm (∑ i ∈ Finset.Ico k₁ k₂, ((Real.sqrt (g.stepVarN (1 / 𝔪) i) : ℝ) : ℂ) •
          ∑ y, ((drawAt ω i y : ℝ) : ℂ) • BF i y ω)}
    {ω | ∃ k₁ k₂ : ℕ, k₁ ≤ k₂ ∧ k₂ ≤ min (τ' ω) n ∧ 𝔟 ^ (-((1e-10 : ℝ) / 100)) ≤
        opNorm (∑ i ∈ Finset.Ico k₁ k₂, ((Real.sqrt (g.stepVarN (1 / 𝔪) i) : ℝ) : ℂ) •
          ∑ y, ((drawAt ω i y : ℝ) : ℂ) • BQ i y ω)}
  have hfin := lp_final h𝔪0 h𝔟 hlog𝔟 hCt0 (by linarith) (by linarith) hlogA hcard h3
  linarith

end Anderson2D.Evol
