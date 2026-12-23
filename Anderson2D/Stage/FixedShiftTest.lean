module

public import Anderson2D.Stage.FixedShiftRun

/-!
# The tests of the fixed shifts

The stage tests of §14.3 of Proposition 8 [wa:prop]: scalar martingales of the shifted resolvents
against averages of dyadic atoms, their causality, measurability and failure bound.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

section Scalar

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- A sum of nonnegative terms, cut when the running sum passes `S`, is at most `S`. -/
private theorem fs_cut {q : ℕ → ℝ} (hq : ∀ i, 0 ≤ q i) {S : ℝ} (hS : 0 ≤ S) (a : ℕ) :
    ∀ b, ∑ i ∈ Finset.Ico a b, (if ∑ i' ∈ Finset.Ico a (i + 1), q i' ≤ S then q i else 0) ≤ S := by
  intro b
  induction b with
  | zero => simpa using hS
  | succ b ih =>
    rcases Nat.lt_or_ge b a with hab | hab
    · rw [Finset.Ico_eq_empty_of_le hab, Finset.sum_empty]; exact hS
    rw [Finset.sum_Ico_succ_top hab]
    by_cases h : ∑ i' ∈ Finset.Ico a (b + 1), q i' ≤ S
    · rw [ite_eq_left h]
      refine le_trans ?_ h
      rw [Finset.sum_Ico_succ_top hab]
      gcongr with i _
      split_ifs
      · exact le_rfl
      · exact hq i
    · rw [ite_eq_right h, add_zero]; exact ih

/-- The failure bound of one scalar martingale with adapted complex coefficients `q`, on the event
that its bracket is at most `σ²`. -/
theorem fixed_scalar_fail (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) {γ σ t x : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) (ht : 0 ≤ t) {a b : ℕ} (hab : a ≤ b)
    (q : ℕ → Site l → GridSpace (Site l) n Ωs → ℂ)
    (hq : ∀ i, a ≤ i → ∀ y, Measurable[gridPast i] (q i y)) :
    Return.JointFailureBound (gridMeasure (ι := Site l) P) (gridPast a)
      {ω | (∀ i, a ≤ i → i < b → (∀ y, q i y ω = 0) ∨ ∀ y, |drawAt ω i y| ≤ x) ∧
        ∃ k₂, a ≤ k₂ ∧ k₂ ≤ b ∧
          ∑ i ∈ Finset.Ico a k₂, g.stepVarN γ i * ∑ y, ‖q i y ω‖ ^ 2 ≤ σ ^ 2 ∧
          2 * t ≤ ‖∑ i ∈ Finset.Ico a k₂, ((Real.sqrt (g.stepVarN γ i) : ℝ) : ℂ) *
            ∑ y, ((drawAt ω i y : ℝ) : ℂ) * q i y ω‖}
      (4 * Real.exp (-t ^ 2 / (2 * σ ^ 2))) := by
  classical
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  have hv0 : ∀ i, 0 ≤ g.stepVarN γ i := fun i => (stb_stepVar g hγ.le i).1
  -- the running bracket and the cut coefficients
  let Q : ℕ → GridSpace (Site l) n Ωs → ℝ := fun i ω => g.stepVarN γ i * ∑ y, ‖q i y ω‖ ^ 2
  have hQ0 : ∀ i ω, 0 ≤ Q i ω := fun i ω =>
    mul_nonneg (hv0 i) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  let c : ℕ → GridSpace (Site l) n Ωs → Prop := fun i ω =>
    a ≤ i ∧ ∑ i' ∈ Finset.Ico a (i + 1), Q i' ω ≤ σ ^ 2
  let α : (ℂ → ℝ) → ℕ → GridSpace (Site l) n Ωs → Site l → ℝ := fun φ i ω y =>
    if c i ω then φ (q i y ω) else 0
  have hQm : ∀ i i', a ≤ i' → i' ≤ i → Measurable[gridPast i] (Q i') := fun i i' h1 h2 => by
    have hm : ∀ y, Measurable[gridPast i] (q i' y) := fun y => (hq i' h1 y).mono (gridPast_mono h2)
      le_rfl
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast i
    exact measurable_const.mul (Finset.measurable_sum _ fun y _ => (hm y).norm.pow_const 2)
  have hαm : ∀ φ : ℂ → ℝ, Measurable φ → ∀ i y, Measurable[gridPast i] fun ω => α φ i ω y := by
    intro φ hφ i y
    by_cases hi : a ≤ i
    · have hS : Measurable[gridPast i] fun ω => ∑ i' ∈ Finset.Ico a (i + 1), Q i' ω := by
        have hm : ∀ i' ∈ Finset.Ico a (i + 1), Measurable[gridPast i] (Q i') := fun i' hi' =>
          hQm i i' (Finset.mem_Ico.1 hi').1 (by have := (Finset.mem_Ico.1 hi').2; omega)
        let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast i
        exact Finset.measurable_fun_sum _ hm
      have hy := hq i hi y
      let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast i
      have hset : MeasurableSet {ω | c i ω} := by
        simp only [c, hi, true_and]
        exact measurableSet_le hS measurable_const
      exact Measurable.ite hset (hφ.comp hy) measurable_const
    · have e : (fun ω => α φ i ω y) = fun _ => 0 := by
        funext ω
        simp only [α, c, hi, false_and, ↓reduceIte]
      rw [e]
      exact measurable_const
  -- the bound of one part
  have hpart : ∀ φ : ℂ → ℝ, Measurable φ → (∀ z, |φ z| ≤ ‖z‖) → φ 0 = 0 →
      Return.JointFailureBound (gridMeasure (ι := Site l) P) (gridPast a)
        {ω | ∃ k₂, a ≤ k₂ ∧ k₂ ≤ b ∧ t ≤ |∑ i ∈ Finset.Ico a k₂, boxInd x (drawAt ω i) *
          Real.sqrt (g.stepVarN γ i) * ∑ y, α φ i ω y * drawAt ω i y|}
        (2 * Real.exp (-t ^ 2 / (2 * σ ^ 2))) := by
    intro φ hφ hφ1 hφ0 A hA
    have hmono : Monotone fun j : ℕ => if j = 0 then a else b := by
      intro i j hij
      by_cases hj : j = 0
      · have hi : i = 0 := by omega
        simp [hi, hj]
      · by_cases hi : i = 0 <;> simp [hi, hj, hab]
    have h := grid_condUnitMax (Site l) n Ωs P g γ x σ t 1 (fun j => if j = 0 then a else b)
      (α φ) A hγ hσ ht hmono (hαm φ hφ) (fun i hi ω => by
        have hi0 : i = 0 := by omega
        subst hi0
        simp only [↓reduceIte, zero_add, one_ne_zero]
        refine le_trans (Finset.sum_le_sum fun i hi => ?_) (fs_cut (q := fun i => Q i ω)
          (fun i => hQ0 i ω) (sq_nonneg σ) a b)
        have hai : a ≤ i := (Finset.mem_Ico.1 hi).1
        by_cases hc : ∑ i' ∈ Finset.Ico a (i + 1), Q i' ω ≤ σ ^ 2
        · simp only [α, c, hai, hc, and_self, ↓reduceIte, Q]
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (hv0 i)
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hφ1 _) 2
        · simp [α, c, hc]) (by simpa using hA)
    simp only [Nat.cast_one, mul_one] at h
    have hsub : A ∩ {ω | ∃ k₂, a ≤ k₂ ∧ k₂ ≤ b ∧ t ≤ |∑ i ∈ Finset.Ico a k₂,
        boxInd x (drawAt ω i) * Real.sqrt (g.stepVarN γ i) *
          ∑ y, α φ i ω y * drawAt ω i y|} ⊆ A ∩ {ω | ∃ i : ℕ, i < 1 ∧ ∃ k,
        (if i = 0 then a else b) ≤ k ∧ k ≤ (if i + 1 = 0 then a else b) ∧
        t ≤ |∑ j ∈ Finset.Ico (if i = 0 then a else b) k, boxInd x (drawAt ω j) *
          Real.sqrt (g.stepVarN γ j) * ∑ y, α φ j ω y * drawAt ω j y|} := by
      rintro ω ⟨h1, k₂, h2, h3, h4⟩
      exact ⟨h1, 0, one_pos, k₂, by simpa using h2, by simpa using h3, by simpa using h4⟩
    refine (measure_mono hsub).trans ?_
    rw [← ENNReal.ofReal_toReal (measure_ne_top (gridMeasure (ι := Site l) P) (A ∩ _)),
      ← ENNReal.ofReal_toReal (measure_ne_top (gridMeasure (ι := Site l) P) A),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal h
  have hre := hpart Complex.re Complex.measurable_re Complex.abs_re_le_norm rfl
  have him := hpart Complex.im Complex.measurable_im Complex.abs_im_le_norm rfl
  refine stb_jfb_le (le_of_eq (by ring)) (stb_jfb_mono ?_
    (stb_jfb_union (by positivity) (by positivity) hre him))
  rintro ω ⟨hdr, k₂, h1, h2, h3, h4⟩
  -- before `k₂` nothing is cut
  have hcut : ∀ φ : ℂ →ₗ[ℝ] ℝ, ∑ i ∈ Finset.Ico a k₂, boxInd x (drawAt ω i) *
      Real.sqrt (g.stepVarN γ i) * ∑ y, α φ i ω y * drawAt ω i y =
      φ (∑ i ∈ Finset.Ico a k₂, ((Real.sqrt (g.stepVarN γ i) : ℝ) : ℂ) *
        ∑ y, ((drawAt ω i y : ℝ) : ℂ) * q i y ω) := by
    intro φ
    rw [map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
    have hc : c i ω := ⟨hi1, le_trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Ico_subset_Ico_right hi2) fun i' _ _ => hQ0 i' ω) h3⟩
    rw [← Complex.real_smul, map_smul, map_sum, smul_eq_mul]
    simp only [α, hc, ↓reduceIte]
    have e : ∀ y, φ (((drawAt ω i y : ℝ) : ℂ) * q i y ω) = φ (q i y ω) * drawAt ω i y :=
      fun y => by rw [← Complex.real_smul, map_smul, smul_eq_mul, mul_comm]
    simp only [e]
    rcases hdr i hi1 (hi2.trans_le h2) with h | h
    · simp [h]
    · rw [boxInd, ite_eq_left h, one_mul]
  by_contra hnot
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_le] at hnot
  have r1 := hnot.1 k₂ h1 h2
  have r2 := hnot.2 k₂ h1 h2
  have e1 := hcut Complex.reLm
  have e2 := hcut Complex.imLm
  simp only [Complex.reLm_coe, Complex.imLm_coe] at e1 e2
  rw [e1] at r1
  rw [e2] at r2
  have := Complex.norm_le_abs_re_add_abs_im (∑ i ∈ Finset.Ico a k₂,
    ((Real.sqrt (g.stepVarN γ i) : ℝ) : ℂ) * ∑ y, ((drawAt ω i y : ℝ) : ℂ) * q i y ω)
  linarith

end Scalar

/-! ### The tests of a stage -/

section Tests

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
variable (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) (k : ℕ → ℕ)

/-- The node condition of the stop of the tests: the root exists and the state is good. -/
def fixed_OK {κ : Type} (c : StageCorr l (GridSpace (Site l) n Ωs) κ)
    (ω : GridSpace (Site l) n Ωs) (i : ℕ) : Prop :=
  (stageRoot E 𝔪 𝔟 ρ m g c k ω i).isSome ∧ fixed_Good m (stageData E 𝔪 𝔟 ρ m g c k ω i)

/-- The shifts of the tests: `0` and the dyadic numbers `2^e`, `|e| ≤ l²`. -/
def fixed_vs (l : ℕ) : List ℝ :=
  0 :: ((Finset.Icc (-((l : ℤ) ^ 2)) ((l : ℤ) ^ 2)).toList.map fun e => (2 : ℝ) ^ e)

/-- The coefficient of the scalar test of stage `r` for the shift `v` and the vectors `x, x'`: the
stopped derivative `⟨x, ∂_yG^v x'⟩`. -/
def fixed_q {κ : Type} (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (r : ℕ) (v : ℝ)
    (x x' : Site l → ℝ) (i : ℕ) (y : Site l) (ω : GridSpace (Site l) n Ωs) : ℂ :=
  (fun a => (x a : ℂ)) ⬝ᵥ (stepTestBound_B E 𝔪 𝔟 ρ m g c k (fixed_OK E 𝔪 𝔟 ρ m g k c) r
    (fixed_X v) i y ω *ᵥ fun a => (x' a : ℂ))

/-- The scalar tests of stage `r`: for each shift, each dyadic level `τ` and each pair of averages
of atoms, the martingale of the pair is below `τ/128` while its bracket is at most
`4Θ^{10}βτ⁴`. -/
def fixed_ST {κ : Type} (Θ : ℝ) (R : ℕ) (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (r : ℕ)
    (ω : GridSpace (Site l) n Ωs) (v : ℝ) (e : ℤ) : Prop :=
  let β := m.im ^ 2 * remVar (1 / 𝔪) (gridTime g (k r))
  let τ : ℝ := 2 ^ e
  Θ ^ 1000 * (β * τ ^ 2) ≤ 1 →
  ∀ u u' : Fin (fixed_m Θ β τ) → fixed_Lab R (Site l), ∀ k₂, k r ≤ k₂ → k₂ ≤ k (r + 1) →
    let q := fixed_q E 𝔪 𝔟 ρ m g k c r v (fixed_avg u) (fixed_avg u')
    ∑ i ∈ Finset.Ico (k r) k₂, g.stepVarN (1 / 𝔪) i * ∑ y, ‖q i y ω‖ ^ 2 ≤
      4 * (Θ ^ 10 * (β * τ ^ 4)) →
    ‖∑ i ∈ Finset.Ico (k r) k₂, ((Real.sqrt (g.stepVarN (1 / 𝔪) i) : ℝ) : ℂ) *
      ∑ y, ((drawAt ω i y : ℝ) : ℂ) * q i y ω‖ < τ / 128

/-- The tests of the fixed shifts at stage `r`: bounded draws, small second-order sums, and the
scalar tests. -/
def fixed_T (Θ : ℝ) (R : ℕ) (tolχ : ℝ)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (r : ℕ) :
    Set (GridSpace (Site l) n Ωs) :=
  {ω | StageTestOK E 𝔪 𝔟 ρ m g (oneCell ℰ) k (fixed_OK E 𝔪 𝔟 ρ m g k (oneCell ℰ)) []
      ((fixed_vs l).map fixed_X) 1 tolχ ω r ∧
    ∀ v ∈ fixed_vs l, ∀ e ∈ Finset.Icc (-((l : ℤ) ^ 2)) ((l : ℤ) ^ 2),
      fixed_ST E 𝔪 𝔟 ρ m g k Θ R (oneCell ℰ) r ω v e}

/-- The tests read the corrections only at the joins up to their stage. -/
theorem fixed_causal (hk : StrictMono k) (Θ : ℝ) (R : ℕ) (tolχ : ℝ) :
    TestCausalE (fixed_T (l := l) (Ωs := Ωs) E 𝔪 𝔟 ρ m g k Θ R tolχ) := by
  intro ℰ ℰ' j ω h
  have h' : ∀ j' ≤ j, (oneCell ℰ).V j' ω = (oneCell ℰ').V j' ω ∧
      (oneCell ℰ).Φ j' ω = (oneCell ℰ').Φ j' ω := fun j' hj' =>
    ⟨rfl, by funext _; exact h j' hj'⟩
  obtain ⟨-, hN⟩ := stepTestProb_node_causal E 𝔪 𝔟 ρ m g (oneCell ℰ) (oneCell ℰ') rfl k hk ω j h'
  have hF := fun i hi hi' => (stepTestProb_local_causal E 𝔪 𝔟 ρ m g (oneCell ℰ) (oneCell ℰ') rfl
    k hk ω j h' i hi hi').2
  have hOK : ∀ r, r < k (j + 1) - k j → (fixed_OK E 𝔪 𝔟 ρ m g k (oneCell ℰ) ω (k j + r) ↔
      fixed_OK E 𝔪 𝔟 ρ m g k (oneCell ℰ') ω (k j + r)) := fun r hr => by
    obtain ⟨h1, h2⟩ := hN (k j + r) (by omega) (by omega)
    simp only [fixed_OK, h1, h2]
  have hST := stepTestProb_stageTestOK_congr E 𝔪 𝔟 ρ m g (oneCell ℰ) (oneCell ℰ') k hk _ _ []
    ((fixed_vs l).map fixed_X) 1 tolχ ω j hOK hF
  have hstop := stepTestProb_stop_congr k j hOK
  have hB : ∀ v i y, i < k (j + 1) →
      stepTestBound_B E 𝔪 𝔟 ρ m g (oneCell ℰ) k (fixed_OK E 𝔪 𝔟 ρ m g k (oneCell ℰ)) j
        (fixed_X v) i y ω =
      stepTestBound_B E 𝔪 𝔟 ρ m g (oneCell ℰ') k (fixed_OK E 𝔪 𝔟 ρ m g k (oneCell ℰ')) j
        (fixed_X v) i y ω := by
    intro v i y hi
    unfold stepTestBound_B
    rw [hstop]
    by_cases hc : k j ≤ i
    · rw [hF i hc hi]
    · simp only [hc, false_and, ↓reduceIte]
  have hq : ∀ v x x' i y, i < k (j + 1) →
      fixed_q E 𝔪 𝔟 ρ m g k (oneCell ℰ) j v x x' i y ω =
        fixed_q E 𝔪 𝔟 ρ m g k (oneCell ℰ') j v x x' i y ω := fun v x x' i y hi => by
    simp only [fixed_q, hB v i y hi]
  have key : ∀ v e, fixed_ST E 𝔪 𝔟 ρ m g k Θ R (oneCell ℰ) j ω v e ↔
      fixed_ST E 𝔪 𝔟 ρ m g k Θ R (oneCell ℰ') j ω v e := by
    intro v e
    unfold fixed_ST
    refine forall_congr' fun _ => forall_congr' fun u => forall_congr' fun u' =>
      forall_congr' fun k₂ => forall_congr' fun _ => forall_congr' fun h2 => ?_
    have e1 : ∀ i ∈ Finset.Ico (k j) k₂, i < k (j + 1) := fun i hi =>
      (Finset.mem_Ico.1 hi).2.trans_le h2
    have e2 : ∑ i ∈ Finset.Ico (k j) k₂, g.stepVarN (1 / 𝔪) i * ∑ y, ‖fixed_q E 𝔪 𝔟 ρ m g k
        (oneCell ℰ) j v (fixed_avg u) (fixed_avg u') i y ω‖ ^ 2 =
        ∑ i ∈ Finset.Ico (k j) k₂, g.stepVarN (1 / 𝔪) i * ∑ y, ‖fixed_q E 𝔪 𝔟 ρ m g k
        (oneCell ℰ') j v (fixed_avg u) (fixed_avg u') i y ω‖ ^ 2 :=
      Finset.sum_congr rfl fun i hi => by simp only [hq _ _ _ i _ (e1 i hi)]
    have e3 : ∑ i ∈ Finset.Ico (k j) k₂, ((Real.sqrt (g.stepVarN (1 / 𝔪) i) : ℝ) : ℂ) *
        ∑ y, ((drawAt ω i y : ℝ) : ℂ) * fixed_q E 𝔪 𝔟 ρ m g k
        (oneCell ℰ) j v (fixed_avg u) (fixed_avg u') i y ω =
        ∑ i ∈ Finset.Ico (k j) k₂, ((Real.sqrt (g.stepVarN (1 / 𝔪) i) : ℝ) : ℂ) *
        ∑ y, ((drawAt ω i y : ℝ) : ℂ) * fixed_q E 𝔪 𝔟 ρ m g k
        (oneCell ℰ') j v (fixed_avg u) (fixed_avg u') i y ω :=
      Finset.sum_congr rfl fun i hi => by simp only [hq _ _ _ i _ (e1 i hi)]
    simp only
    rw [e2, e3]
  simp only [fixed_T, Set.mem_ofPred_eq, hST, key]

omit [∀ k, MeasurableSpace (Ωs k)] in
private theorem fs_measInv {α : Type*} [MeasurableSpace α]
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

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The shifted resolvent is a Borel observable. -/
theorem fixed_borel (v : ℝ) : stepTestProb_ObsBorel (fixed_X (l := l) v) := by
  intro m₁ β₁ m₂ β₂
  have h1 : Measurable fun q : (Matrix (Site l) (Site l) ℂ × (Site l → ℂ)) ×
      (Matrix (Site l) (Site l) ℂ × (Site l → ℂ)) => q.2.1⁻¹ :=
    fs_measInv (measurable_fst.comp measurable_snd)
  refine fs_measInv (stp_meas_matrix.2 fun a b => ?_)
  exact (stp_meas_matrix.1 h1 a b).sub_const _

/-- The node condition of the tests is measurable for the past at its node. -/
theorem fixed_OK_meas {κ : Type} (c : StageCorr l (GridSpace (Site l) n Ωs) κ)
    (hk : Monotone k) (hΦ : ∀ j i, Measurable[gridPast (k j)] fun ω => c.Φ j ω i)
    (hV : ∀ j i, Measurable[gridPast (k j)] fun ω => c.V j ω i) (i : ℕ) :
    MeasurableSet[gridPast i] {ω | fixed_OK E 𝔪 𝔟 ρ m g k c ω i} := by
  obtain ⟨hS, hG, hν⟩ := stageData_measurable E 𝔪 𝔟 ρ m g c k hk hΦ hV i
  set β := m.im ^ 2 * remVar (1 / 𝔪) (gridTime g i) with hβ
  have hβe : ∀ ω, (stageData E 𝔪 𝔟 ρ m g c k ω i).β = β := fun ω => by
    simp only [stageData]
    split_ifs <;> rfl
  have hcl : IsClosed {q : Matrix (Site l) (Site l) ℂ × (Site l → ℂ) |
      OpNormLe (analyticQ q.1 β) (1 / 4) ∧ ∀ x, ‖q.2 x - m / (m.im : ℂ)‖ ≤ 1 / 2} := by
    have hQc : Continuous fun q : Matrix (Site l) (Site l) ℂ × (Site l → ℂ) => analyticQ q.1 β := by
      refine continuous_matrix fun a b => ?_
      simp only [analyticQ, of_apply]
      exact continuous_const.mul ((continuous_fst.matrix_elem a b).pow 2)
    refine IsClosed.and ?_ ?_
    · have e : {q : Matrix (Site l) (Site l) ℂ × (Site l → ℂ) |
          OpNormLe (analyticQ q.1 β) (1 / 4)} =
          ⋂ x : Site l → ℂ, {q | ∑ a, ‖(analyticQ q.1 β *ᵥ x) a‖ ^ 2 ≤
            (1 / 4) ^ 2 * ∑ a, ‖x a‖ ^ 2} := by
        ext q; simp [OpNormLe]
      change IsClosed {q : Matrix (Site l) (Site l) ℂ × (Site l → ℂ) |
        OpNormLe (analyticQ q.1 β) (1 / 4)}
      rw [e]
      refine isClosed_iInter fun x => isClosed_le ?_ continuous_const
      have h1 : Continuous fun q : Matrix (Site l) (Site l) ℂ × (Site l → ℂ) =>
        analyticQ q.1 β *ᵥ x := Continuous.matrix_mulVec hQc continuous_const
      fun_prop
    · have e : {q : Matrix (Site l) (Site l) ℂ × (Site l → ℂ) |
          ∀ x, ‖q.2 x - m / (m.im : ℂ)‖ ≤ 1 / 2} = ⋂ x, {q | ‖q.2 x - m / (m.im : ℂ)‖ ≤ 1 / 2} := by
        ext q; simp
      change IsClosed {q : Matrix (Site l) (Site l) ℂ × (Site l → ℂ) |
          ∀ x, ‖q.2 x - m / (m.im : ℂ)‖ ≤ 1 / 2}
      rw [e]
      exact isClosed_iInter fun x => isClosed_le (by fun_prop) continuous_const
  have e : {ω : GridSpace (Site l) n Ωs | fixed_OK E 𝔪 𝔟 ρ m g k c ω i} =
      {ω | (stageRoot E 𝔪 𝔟 ρ m g c k ω i).isSome = true} ∩
        (fun ω => ((stageData E 𝔪 𝔟 ρ m g c k ω i).G, (stageData E 𝔪 𝔟 ρ m g c k ω i).ν)) ⁻¹'
          {q | OpNormLe (analyticQ q.1 β) (1 / 4) ∧ ∀ x, ‖q.2 x - m / (m.im : ℂ)‖ ≤ 1 / 2} := by
    ext ω
    simp only [fixed_OK, fixed_Good, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Set.mem_preimage, hβe]
  rw [e]
  exact (hS (measurableSet_singleton true)).inter ((hG.prodMk hν) hcl.measurableSet)

variable {E 𝔪 𝔟 ρ m g k}

/-- The coefficients of the scalar tests are adapted. -/
private theorem fs_q_meas {κ : Type} {c : StageCorr l (GridSpace (Site l) n Ωs) κ}
    (hk : Monotone k) (hΦ : ∀ j i, Measurable[gridPast (k j)] fun ω => c.Φ j ω i)
    (hV : ∀ j i, Measurable[gridPast (k j)] fun ω => c.V j ω i) (hY : m.im ≠ 0) (r : ℕ) (v : ℝ)
    (x x' : Site l → ℝ) (i : ℕ) (y : Site l) :
    Measurable[gridPast i] (fixed_q E 𝔪 𝔟 ρ m g k c r v x x' i y) := by
  have hB := stb_B_meas E 𝔪 𝔟 ρ m g c k (fixed_OK E 𝔪 𝔟 ρ m g k c) r hk hΦ hV hY
    (fun i => fixed_OK_meas E 𝔪 𝔟 ρ m g k c hk hΦ hV i) (fixed_borel v) i y
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast i
  unfold fixed_q
  simp only [dotProduct, mulVec]
  exact Finset.measurable_sum _ fun a _ => measurable_const.mul
    (Finset.measurable_sum _ fun b _ => (stp_meas_matrix.1 hB a b).mul_const _)

/-- The tests of stage `r` are measurable for the past at the end of the stage. -/
theorem fixed_T_meas (hk : StrictMono k) (hY : m.im ≠ 0) {Θ : ℝ} {R : ℕ} {tolχ : ℝ}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
    (hℰ : ∀ j, Measurable[gridPast (k j)] (ℰ j)) (r : ℕ)
    (hreg : ∀ X ∈ (fixed_vs l).map fixed_X, ∀ ω i, k r ≤ i →
      i < k r + stageStop (fixed_OK E 𝔪 𝔟 ρ m g k (oneCell ℰ) ω) k r → ∀ a b : Site l,
      ContDiffAt ℝ 2 (fun Z => stageObsFn E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω r X i Z a b)
        (gridX g (1 / 𝔪) i ω)) :
    MeasurableSet[gridPast (k (r + 1))] (fixed_T E 𝔪 𝔟 ρ m g k Θ R tolχ ℰ r) := by
  have hΦ : ∀ j i, Measurable[gridPast (k j)] fun ω => (oneCell ℰ).Φ j ω i := fun j _ => hℰ j
  have hV : ∀ j i, Measurable[gridPast (k j)] fun ω => (oneCell ℰ).V j ω i := fun _ _ =>
    measurable_const
  have hOK := fun i => fixed_OK_meas E 𝔪 𝔟 ρ m g k (oneCell ℰ) hk.monotone hΦ hV i
  have h1 := stepTestProb_stageTestOK_measurable E 𝔪 𝔟 ρ m g (oneCell ℰ) k hk hΦ hV hY
    (fixed_OK E 𝔪 𝔟 ρ m g k (oneCell ℰ)) [] ((fixed_vs l).map fixed_X) 1 tolχ r
    (fun i hi => gridPast_mono hi.le _ (hOK i)) (by simp)
    (fun X hX => by
      obtain ⟨v, -, rfl⟩ := List.mem_map.1 hX
      exact fixed_borel v) (by simp) hreg
  have hqm := fun v x x' i (hi : i < k (r + 1)) y =>
    (fs_q_meas (E := E) (𝔪 := 𝔪) (𝔟 := 𝔟) (ρ := ρ) (g := g) hk.monotone hΦ hV hY r v x x' i y).mono
      (gridPast_mono hi.le) le_rfl
  have hdm := fun i (hi : i < k (r + 1)) (y : Site l) => stp_drawAt_meas (Ωs := Ωs) hi y
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k (r + 1))
  have hset : ∀ L : List ℝ, {ω : GridSpace (Site l) n Ωs | ∀ v ∈ L,
      ∀ e ∈ Finset.Icc (-((l : ℤ) ^ 2)) ((l : ℤ) ^ 2),
        fixed_ST E 𝔪 𝔟 ρ m g k Θ R (oneCell ℰ) r ω v e} = ⋂ v ∈ {v | v ∈ L},
      {ω | ∀ e ∈ Finset.Icc (-((l : ℤ) ^ 2)) ((l : ℤ) ^ 2),
        fixed_ST E 𝔪 𝔟 ρ m g k Θ R (oneCell ℰ) r ω v e} := fun L => by
    ext ω; simp
  have hT := h1.inter (s₂ := {ω : GridSpace (Site l) n Ωs | ∀ v ∈ fixed_vs l,
      ∀ e ∈ Finset.Icc (-((l : ℤ) ^ 2)) ((l : ℤ) ^ 2),
        fixed_ST E 𝔪 𝔟 ρ m g k Θ R (oneCell ℰ) r ω v e}) ?_
  · exact hT
  rw [hset]
  refine MeasurableSet.biInter (List.finite_toSet _).countable fun v _ => ?_
  refine measurableSet_setOfPred.2
    (Measurable.forall fun e => Measurable.imp measurable_const ?_)
  unfold fixed_ST
  refine Measurable.imp measurable_const (Measurable.forall fun u => Measurable.forall fun u' =>
    Measurable.forall fun k₂ => ?_)
  by_cases h2 : k₂ ≤ k (r + 1)
  · have e1 : ∀ i ∈ Finset.Ico (k r) k₂, i < k (r + 1) := fun i hi =>
      (Finset.mem_Ico.1 hi).2.trans_le h2
    refine Measurable.imp measurable_const (Measurable.imp measurable_const (Measurable.imp
      (measurableSet_setOfPred.1 (measurableSet_le ?_ measurable_const))
      (measurableSet_setOfPred.1 (measurableSet_lt ?_ measurable_const))))
    · exact Finset.measurable_sum _ fun i hi => measurable_const.mul
        (Finset.measurable_sum _ fun y _ => (hqm _ _ _ i (e1 i hi) y).norm.pow_const 2)
    · exact (Finset.measurable_sum _ fun i hi => measurable_const.mul
        (Finset.measurable_sum _ fun y _ => (Complex.measurable_ofReal.comp
          (hdm i (e1 i hi) y)).mul (hqm _ _ _ i (e1 i hi) y))).norm
  · simp only [h2, false_implies, implies_true]
    exact measurable_const

/-- The failure bound of the tests of stage `r`. -/
theorem fixed_T_fail (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (hk : StrictMono k) (hY : 0 < m.im) (h𝔪 : 0 < 𝔪) {Θ : ℝ} (hΘ : 0 < Θ) {R : ℕ} {tolχ : ℝ}
    (hχ : 0 < tolχ) {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
    (hℰ : ∀ j, Measurable[gridPast (k j)] (ℰ j)) (r : ℕ) {K M κ₀ : ℝ}
    (hM : ∀ i, g.stepVarN (1 / 𝔪) i ≤ M) (hκ₀ : 0 ≤ κ₀)
    (hβ : 0 < m.im ^ 2 * remVar (1 / 𝔪) (gridTime g (k r)))
    (hreg : ∀ X ∈ (fixed_vs l).map fixed_X, ∀ ω i, k r ≤ i →
      i < k r + stageStop (fixed_OK E 𝔪 𝔟 ρ m g k (oneCell ℰ) ω) k r → ∀ a b : Site l,
      ContDiffAt ℝ 2 (fun Z => stageObsFn E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω r X i Z a b)
        (gridX g (1 / 𝔪) i ω))
    (hhess : ∀ X ∈ (fixed_vs l).map fixed_X, ∀ ω i, k r ≤ i →
      i < k r + stageStop (fixed_OK E 𝔪 𝔟 ρ m g k (oneCell ℰ) ω) k r → ∀ a b y y' : Site l,
      ‖stageHess (stageObsFn E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω r X i) (gridX g (1 / 𝔪) i ω) a b y y'‖ ≤
        K)
    (hunion : let β := m.im ^ 2 * remVar (1 / 𝔪) (gridTime g (k r))
      ∀ e : ℤ, Θ ^ 1000 * (β * ((2 : ℝ) ^ e) ^ 2) ≤ 1 →
        (Fintype.card (fixed_Lab R (Site l)) : ℝ) ^ (2 * fixed_m Θ β (2 ^ e)) *
          (4 * Real.exp (-(1 / (524288 * (Θ ^ 10 * (β * ((2 : ℝ) ^ e) ^ 2)))))) ≤ κ₀) :
    Return.JointFailureBound (gridMeasure (ι := Site l) P) (gridPast (k r))
      (fixed_T E 𝔪 𝔟 ρ m g k Θ R tolχ ℰ r)ᶜ
      (2 * Fintype.card (Site l) * (∑ i ∈ Finset.Ico (k r) (min (k (r + 1)) n),
          Real.exp (-(g.stepVarN (1 / 𝔪) i ^ (-(1 / 6 : ℝ))) / 2)) +
        (2 * (l : ℝ) ^ 2 + 2) * (Fintype.card (Site l) ^ 2 *
          (8 * (M * (1 / 𝔪) * Fintype.card (Site l) ^ 2 * K ^ 2) / tolχ ^ 2)) +
        (2 * (l : ℝ) ^ 2 + 2) * ((2 * (l : ℝ) ^ 2 + 1) * κ₀)) := by
  classical
  have hγ : (0 : ℝ) < 1 / 𝔪 := by positivity
  have hΦ : ∀ j i, Measurable[gridPast (k j)] fun ω => (oneCell ℰ).Φ j ω i := fun j _ => hℰ j
  have hV : ∀ j i, Measurable[gridPast (k j)] fun ω => (oneCell ℰ).V j ω i := fun _ _ =>
    measurable_const
  have hOK := fun i => fixed_OK_meas E 𝔪 𝔟 ρ m g k (oneCell ℰ) hk.monotone hΦ hV i
  set OK := fixed_OK E 𝔪 𝔟 ρ m g k (oneCell ℰ) with hOKd
  set β := m.im ^ 2 * remVar (1 / 𝔪) (gridTime g (k r)) with hβd
  set I := Finset.Icc (-((l : ℤ) ^ 2)) ((l : ℤ) ^ 2) with hI
  have hIc : I.card = 2 * l ^ 2 + 1 := by
    rw [hI, Int.card_Icc]
    have e : (l : ℤ) ^ 2 + 1 - -(l : ℤ) ^ 2 = ((2 * l ^ 2 + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e, Int.toNat_natCast]
  have hlen : (fixed_vs l).length = 2 * l ^ 2 + 2 := by
    simp only [fixed_vs, List.length_cons, List.length_map, Finset.length_toList]
    rw [← hI, hIc]
  -- draws and second-order sums
  have h1 := stb_stageFail P E 𝔪 𝔟 ρ m g (oneCell ℰ) k hk hΦ hV hY.ne' h𝔪 OK hOK []
    ((fixed_vs l).map fixed_X) (by simp)
    (fun X hX => by
      obtain ⟨v, -, rfl⟩ := List.mem_map.1 hX
      exact fixed_borel v) (tol := 1) (tolχ := tolχ) (θ := 1)
    (T := |gridTime g (k (r + 1)) - gridTime g (k r)| + 1) (K := K) (M := M) r one_pos hχ one_pos
    (by positivity) (by linarith [le_abs_self (gridTime g (k (r + 1)) - gridTime g (k r))]) hM
    (by simp) hreg (by simp) hhess
  simp only [List.length_nil, Nat.cast_zero, zero_mul, add_zero, List.length_map, hlen] at h1
  -- one scalar test
  set x := ∑ i ∈ Finset.range n, g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ)) with hx
  let S : ℝ → ℤ → Set (GridSpace (Site l) n Ωs) := fun v e =>
    {ω | StageTestOK E 𝔪 𝔟 ρ m g (oneCell ℰ) k OK [] ((fixed_vs l).map fixed_X) 1 tolχ
      ω r ∧ ¬ fixed_ST E 𝔪 𝔟 ρ m g k Θ R (oneCell ℰ) r ω v e}
  have h2 : ∀ v e, Return.JointFailureBound (gridMeasure (ι := Site l) P) (gridPast (k r))
      (S v e) κ₀ := by
    intro v e
    set τ : ℝ := 2 ^ e with hτd
    have hτ : 0 < τ := by positivity
    by_cases hcond : Θ ^ 1000 * (β * τ ^ 2) ≤ 1
    swap
    · refine stb_jfb_mono (A := S v e) (B := ∅) ?_ ?_
      · rintro ω ⟨-, h⟩
        exact absurd (fun h' => absurd h' hcond) h
      · intro A _
        simp
    set N := fixed_m Θ β τ with hN
    set σ := Real.sqrt (4 * (Θ ^ 10 * (β * τ ^ 4))) with hσd
    have hσ2 : σ ^ 2 = 4 * (Θ ^ 10 * (β * τ ^ 4)) := Real.sq_sqrt (by positivity)
    have hσ : 0 < σ := Real.sqrt_pos.2 (by positivity)
    have hone : ∀ uu : (Fin N → fixed_Lab R (Site l)) × (Fin N → fixed_Lab R (Site l)),
        Return.JointFailureBound (gridMeasure (ι := Site l) P) (gridPast (k r)) _ _ := fun uu =>
      fixed_scalar_fail P g (γ := 1 / 𝔪) (σ := σ) (t := τ / 256) (x := x) hγ hσ
        (by positivity) (hk.monotone (Nat.le_succ r))
        (fun i y ω => fixed_q E 𝔪 𝔟 ρ m g k (oneCell ℰ) r v (fixed_avg uu.1)
          (fixed_avg uu.2) i y ω)
        (fun i _ y => fs_q_meas hk.monotone hΦ hV hY.ne' r v _ _ i y)
    have hU := stb_jfb_iUnion (fun _ => by positivity) hone
    refine stb_jfb_le ?_ (stb_jfb_mono ?_ hU)
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul]
      refine le_trans (le_of_eq ?_) (hunion e hcond)
      rw [Fintype.card_fun, Fintype.card_fin, hσ2, two_mul (fixed_m _ _ _), pow_add]
      push_cast
      have e1 : -(τ / 256) ^ 2 / (2 * (4 * (Θ ^ 10 * (β * τ ^ 4)))) =
          -(1 / (524288 * (Θ ^ 10 * (β * τ ^ 2)))) := by
        field_simp
        norm_num
      rw [e1]
    · rintro ω ⟨hst, h⟩
      unfold fixed_ST at h
      simp only at h
      push Not at h
      obtain ⟨-, u, u', k₂, hk1, hk2, hbr, hbig⟩ := h
      refine Set.mem_iUnion.2 ⟨(u, u'), ?_⟩
      refine ⟨fun i hi1 hi2 => ?_, k₂, hk1, hk2, ?_, ?_⟩
      · by_cases his : i < k r + stageStop (OK ω) k r
        · right
          intro y
          have hin : ∀ i ∈ Finset.range n, 0 ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ)) :=
            fun i _ => Real.rpow_nonneg (stb_stepVar g hγ.le i).1 _
          rcases Nat.lt_or_ge i n with hn | hn
          · exact (hst.1 i hi1 his hn y).trans
              (Finset.single_le_sum hin (Finset.mem_range.2 hn))
          · have : drawAt ω i y = 0 := by
              unfold drawAt
              simp [Nat.not_lt.2 hn]
            rw [this, abs_zero]
            exact Finset.sum_nonneg hin
        · left
          intro y
          have : ¬ (k r ≤ i ∧ i < k r + stageStop (OK ω) k r) := fun h => his h.2
          simp only [fixed_q, stepTestBound_B, ← hOKd, this, ↓reduceIte, zero_mulVec,
            dotProduct_zero]
      · rw [hσ2]; exact hbr
      · refine le_trans (le_of_eq ?_) hbig
        ring
  -- the union over the shifts and the levels
  have hU := stb_jfb_iUnion (ι := Fin (fixed_vs l).length × I)
    (A := fun z => S ((fixed_vs l).get z.1) z.2) (fun _ => hκ₀) (fun z => h2 _ _)
  have hcard : ∑ _z : Fin (fixed_vs l).length × I, κ₀ =
      (2 * (l : ℝ) ^ 2 + 2) * ((2 * (l : ℝ) ^ 2 + 1) * κ₀) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hlen,
      Fintype.card_coe, hIc, nsmul_eq_mul]
    push_cast
    ring
  rw [hcard] at hU
  have hK0 : 0 ≤ M := (stb_stepVar g hγ.le 0).1.trans (hM 0)
  refine stb_jfb_le (le_of_eq ?_) (stb_jfb_mono ?_ (stb_jfb_union ?_ (by positivity) h1 hU))
  · push_cast
    ring
  · intro ω hω
    by_cases hst : StageTestOK E 𝔪 𝔟 ρ m g (oneCell ℰ) k OK []
        ((fixed_vs l).map fixed_X) 1 tolχ ω r
    · right
      have h : ¬ ∀ v ∈ fixed_vs l, ∀ e ∈ I,
          fixed_ST E 𝔪 𝔟 ρ m g k Θ R (oneCell ℰ) r ω v e := fun h => hω ⟨hst, h⟩
      push Not at h
      obtain ⟨v, hv, e, he, hn⟩ := h
      obtain ⟨z, hz⟩ := List.get_of_mem hv
      refine Set.mem_iUnion.2 ⟨(z, ⟨e, he⟩), hst, ?_⟩
      rw [hz]
      exact hn
    · exact Or.inl hst
  · have : 0 ≤ ∑ i ∈ Finset.Ico (k r) (min (k (r + 1)) n),
        Real.exp (-(g.stepVarN (1 / 𝔪) i ^ (-(1 / 6 : ℝ))) / 2) :=
      Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
    positivity

end Tests

end Anderson2D.Stage
