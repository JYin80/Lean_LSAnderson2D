module

public import Anderson2D.Clock.Space
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
public import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Martingale part of the contact-clock observable

The Doob decomposition of the observable along the clock grid, the isometry of square-integrable
martingales and its clock form, and the `L²` maximal inequality with constant `2`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal Classical

noncomputable section

namespace Anderson2D.Clock

open Anderson2D.Grid

variable {m n : ℕ} {ι : Type*} [Fintype ι]

/-! ### Measurability with respect to the past of a node -/

omit [Fintype ι] in
/-- The seed of a node `k ≤ j` is measurable with respect to the past of node `j`. -/
private theorem martingale_seed_measurable {j k : ℕ} (h : k ≤ j) :
    Measurable[clockPast ι n m j] fun ω : ClockSpace ι n m => clockSeedAt ω k := by
  unfold clockSeedAt
  by_cases hk : k < n + 1
  · simp only [dite_eq_left hk]
    exact measurable_iff_comap_le.2
      (le_sup_of_le_left (le_iSup₂_of_le (⟨k, hk⟩ : Fin (n + 1)) h le_rfl))
  · simp only [dite_eq_right hk]
    exact measurable_const

omit [Fintype ι] in
/-- The coin of a step before node `j` is measurable with respect to the past of node `j`. -/
private theorem martingale_coin_measurable {i j : ℕ} (h : i < j) (a : Fin m) :
    Measurable[clockPast ι n m j] fun ω : ClockSpace ι n m => clockCoin ω i a :=
  (measurable_pi_apply a).comp
    (measurable_fst.comp (martingale_seed_measurable (Nat.succ_le_of_lt h)))

omit [Fintype ι] in
/-- The event `{a ∈ A_i}` with `i ≤ j` belongs to the past of node `j`. -/
private theorem martingale_mem_rung_measurable {i j : ℕ} (h : i ≤ j) (a : Fin m) :
    MeasurableSet[clockPast ι n m j] {ω : ClockSpace ι n m | a ∈ clockRung ω i} := by
  have hunion : {ω : ClockSpace ι n m | a ∈ clockRung ω i} =
      ⋃ k, ⋃ (_ : k < i), (fun ω : ClockSpace ι n m => clockCoin ω k a) ⁻¹' {true} := by
    ext ω
    simp [clockRung]
  rw [hunion]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun hk =>
    martingale_coin_measurable (hk.trans_le h) a (measurableSet_singleton true)

omit [Fintype ι] in
/-- The shift `y_j(a)` is the sum over the steps `i < j` of the fresh shift of the node `i + 1`
on the event that copy `a` first closes on step `i`. -/
private theorem martingale_shift_eq_sum (ω : ClockSpace ι n m) (j : ℕ) (a : Fin m) :
    clockY ω j a = ∑ i ∈ range j,
      if clockCoin ω i a = true ∧ a ∉ clockRung ω i then (clockSeedAt ω (i + 1)).2 a else 0 := by
  induction j with
  | zero => simp [clockY, clockRung]
  | succ j ih =>
    rw [sum_range_succ, ← ih]
    have hsucc : a ∈ clockRung ω (j + 1) ↔ a ∈ clockRung ω j ∨ clockCoin ω j a = true := by
      simp only [clockRung, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, hc⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
        · exact Or.inl ⟨i, hlt, hc⟩
        · exact Or.inr hc
      · rintro (⟨i, hi, hc⟩ | hc)
        · exact ⟨i, Nat.lt_succ_of_lt hi, hc⟩
        · exact ⟨j, Nat.lt_succ_self j, hc⟩
    by_cases h : a ∈ clockRung ω j
    · rw [ite_eq_right fun hc => hc.2 h, add_zero]
      unfold clockY
      rw [ite_eq_left h, ite_eq_left (hsucc.2 (Or.inl h))]
    · have hzero : clockY ω j a = 0 := ite_eq_right h
      rw [hzero, zero_add]
      unfold clockY
      by_cases hc : clockCoin ω j a = true
      · rw [ite_eq_left (show _ ∧ _ from ⟨hc, h⟩), ite_eq_left (hsucc.2 (Or.inr hc))]
        have hex : ∃ i, clockCoin ω i a = true := ⟨j, hc⟩
        have hfind : Nat.find hex = j := by
          refine (Nat.find_eq_iff hex).2 ⟨hc, fun i hi hci => h ?_⟩
          exact mem_filter.2 ⟨mem_univ _, i, hi, hci⟩
        unfold clockShift
        rw [dite_eq_left hex, hfind]
      · have hterm : ¬(clockCoin ω j a = true ∧ a ∉ clockRung ω j) := fun h' => hc h'.1
        have hmem : a ∉ clockRung ω (j + 1) := fun h' => (hsucc.1 h').elim h hc
        rw [ite_eq_right hterm, ite_eq_right hmem]

omit [Fintype ι] in
/-- The shift `y_j(a)` is measurable with respect to the past of node `j`. -/
private theorem martingale_shift_measurable (j : ℕ) (a : Fin m) :
    Measurable[clockPast ι n m j] fun ω : ClockSpace ι n m => clockY ω j a := by
  rw [funext fun ω : ClockSpace ι n m => martingale_shift_eq_sum ω j a]
  refine Finset.measurable_sum _ fun i hi => ?_
  have hij : i < j := mem_range.1 hi
  refine Measurable.ite ?_ ((measurable_pi_apply a).comp
    (measurable_snd.comp (martingale_seed_measurable (Nat.succ_le_of_lt hij)))) measurable_const
  exact (martingale_coin_measurable hij a (measurableSet_singleton true)).inter
    (martingale_mem_rung_measurable hij.le a).compl

omit [Fintype ι] in
/-- An observable of the state `(A_j, y_j)` at a fixed time is measurable with respect to the past
of node `j`. -/
private theorem martingale_state_measurable {F : Finset (Fin m) → (Fin m → ℝ) → ℝ → ℝ}
    (hFm : ∀ A s, Measurable fun y => F A y s) (j : ℕ) (s : ℝ) :
    Measurable[clockPast ι n m j] fun ω : ClockSpace ι n m =>
      F (clockRung ω j) (clockY ω j) s := by
  have hsum : (fun ω : ClockSpace ι n m => F (clockRung ω j) (clockY ω j) s) =
      fun ω => ∑ A : Finset (Fin m), if clockRung ω j = A then F A (clockY ω j) s else 0 := by
    funext ω
    rw [Finset.sum_ite_eq univ (clockRung ω j) fun A => F A (clockY ω j) s,
      ite_eq_left (mem_univ _)]
  rw [hsum]
  have hY : Measurable[clockPast ι n m j] fun ω : ClockSpace ι n m => clockY ω j := by
    let := clockPast ι n m j
    exact Measurable.of_eval fun a => martingale_shift_measurable j a
  refine Finset.measurable_sum _ fun A _ => ?_
  refine Measurable.ite ?_ ((hFm A s).comp hY) measurable_const
  have hinter : {ω : ClockSpace ι n m | clockRung ω j = A} =
      ⋂ a, {ω : ClockSpace ι n m | a ∈ clockRung ω j ↔ a ∈ A} := by
    ext ω
    simp [Finset.ext_iff]
  rw [hinter]
  refine MeasurableSet.iInter fun a => ?_
  by_cases ha : a ∈ A
  · simpa only [ha, iff_true] using martingale_mem_rung_measurable le_rfl a
  · simpa only [ha, iff_false, Set.compl_ofPred] using
      (martingale_mem_rung_measurable le_rfl a).compl

/-- A bounded observable of the state `(A_j, y_j)` at a fixed time is square integrable. -/
private theorem martingale_state_memLp (g : GridNodes n) (ν : Fin m → Measure ℝ)
    [∀ a, IsProbabilityMeasure (ν a)] {F : Finset (Fin m) → (Fin m → ℝ) → ℝ → ℝ} {Fb : ℝ}
    (hFm : ∀ A s, Measurable fun y => F A y s) (hFb : ∀ A y s, |F A y s| ≤ Fb) (j : ℕ) (s : ℝ) :
    MemLp (fun ω : ClockSpace ι n m => F (clockRung ω j) (clockY ω j) s) 2
      (clockMeasure g ν) :=
  MemLp.of_bound
    ((martingale_state_measurable hFm j s).mono (gridPast_le j) le_rfl).aestronglyMeasurable
    Fb (Filter.Eventually.of_forall fun _ => (Real.norm_eq_abs _).le.trans (hFb _ _ _))

/-! ### Doob decomposition, isometry and maximal inequality -/

/-- The martingale part of `X_j = F(A_j, y_j, s_j)` is `X_0` plus the compensated jump
parts. -/
theorem clock_doob (g : GridNodes n) (ν : Fin m → Measure ℝ)
    [∀ a, IsProbabilityMeasure (ν a)] {F : Finset (Fin m) → (Fin m → ℝ) → ℝ → ℝ} {Fb : ℝ}
    (hFm : ∀ A s, Measurable fun y => F A y s) (hFb : ∀ A y s, |F A y s| ≤ Fb) (N : ℕ) :
    ∀ᵐ ω ∂(clockMeasure (ι := ι) g ν),
      martingalePart (fun j => clockObs g F j) (clockFilt ι n m) (clockMeasure g ν) N ω =
        clockObs g F 0 ω + ∑ j ∈ range N, (clockJump g F j ω -
          (clockMeasure (ι := ι) g ν)[clockJump g F j | clockPast ι n m j] ω) := by
  set μ := clockMeasure (ι := ι) g ν with hμ
  have hstate : ∀ (j : ℕ) (s : ℝ),
      MemLp (fun ω : ClockSpace ι n m => F (clockRung ω j) (clockY ω j) s) 2 μ :=
    fun j s => martingale_state_memLp g ν hFm hFb j s
  have hstep : ∀ j, μ[clockObs g F (j + 1) - clockObs g F j | clockPast ι n m j] =ᵐ[μ]
      clockDrift g F j + μ[clockJump g F j | clockPast ι n m j] := by
    intro j
    have hdint : Integrable (clockDrift (ι := ι) g F j) μ :=
      ((hstate j _).sub (hstate j _)).integrable one_le_two
    have hjint : Integrable (clockJump (ι := ι) g F j) μ :=
      ((hstate (j + 1) _).sub (hstate j _)).integrable one_le_two
    have hsplit : clockObs (ι := ι) g F (j + 1) - clockObs g F j =
        clockDrift g F j + clockJump g F j := by
      funext ω
      simp only [Pi.sub_apply, Pi.add_apply, clockObs, clockDrift, clockJump]
      ring
    have hdm : StronglyMeasurable[clockPast ι n m j] (clockDrift (ι := ι) g F j) :=
      ((martingale_state_measurable hFm j _).sub
        (martingale_state_measurable hFm j _)).stronglyMeasurable
    rw [hsplit]
    refine (condExp_add hdint hjint _).trans ?_
    rw [condExp_of_stronglyMeasurable (gridPast_le j) hdm hdint]
  filter_upwards [ae_all_iff.2 hstep] with ω hω
  rw [martingalePart_eq_sum]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.sub_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  change clockObs g F (j + 1) ω - clockObs g F j ω -
    μ[clockObs g F (j + 1) - clockObs g F j | clockPast ι n m j] ω = _
  rw [hω j, Pi.add_apply]
  simp only [clockObs, clockDrift, clockJump]
  ring

/-- A square-integrable martingale has orthogonal increments. -/
theorem clock_isometry {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ)
    (h2 : ∀ j, MemLp (M j) 2 μ) (N : ℕ) :
    ∫ ω, (M N ω - M 0 ω) ^ 2 ∂μ = ∑ j ∈ range N, ∫ ω, (M (j + 1) ω - M j ω) ^ 2 ∂μ := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ← ih]
    have hS : MemLp (M N - M 0) 2 μ := (h2 N).sub (h2 0)
    have hD : MemLp (M (N + 1) - M N) 2 μ := (h2 (N + 1)).sub (h2 N)
    have hSm : StronglyMeasurable[ℱ N] (M N - M 0) :=
      (hM.stronglyMeasurable N).sub ((hM.stronglyMeasurable 0).mono (ℱ.mono (Nat.zero_le N)))
    have hcond : μ[M (N + 1) - M N | ℱ N] =ᵐ[μ] 0 := by
      refine (condExp_sub ((h2 _).integrable one_le_two) ((h2 _).integrable one_le_two) _).trans ?_
      filter_upwards [hM.condExp_ae_eq N.le_succ, hM.condExp_ae_eq (le_refl N)] with ω h1 h3
      rw [Pi.sub_apply, h1, h3, sub_self, Pi.zero_apply]
    have hint : Integrable ((M N - M 0) * (M (N + 1) - M N)) μ := hS.integrable_mul hD
    have hcross : ∫ ω, ((M N - M 0) * (M (N + 1) - M N)) ω ∂μ = 0 := by
      rw [← integral_condExp (ℱ.le N)]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [condExp_mul_of_stronglyMeasurable_left hSm hint (hD.integrable one_le_two),
        hcond] with ω h1 h3
      rw [h1, Pi.mul_apply, h3, Pi.zero_apply, mul_zero]
    have hexp : ∀ ω, (M (N + 1) ω - M 0 ω) ^ 2 = (M N ω - M 0 ω) ^ 2 +
        2 * ((M N - M 0) * (M (N + 1) - M N)) ω + (M (N + 1) ω - M N ω) ^ 2 := fun ω => by
      simp only [Pi.mul_apply, Pi.sub_apply]
      ring
    have i1 : Integrable (fun ω => (M N ω - M 0 ω) ^ 2) μ := hS.integrable_sq
    have i2 : Integrable (fun ω => 2 * ((M N - M 0) * (M (N + 1) - M N)) ω) μ := hint.const_mul 2
    have i3 : Integrable (fun ω => (M (N + 1) ω - M N ω) ^ 2) μ := hD.integrable_sq
    have i12 : Integrable (fun ω => (M N ω - M 0 ω) ^ 2 +
        2 * ((M N - M 0) * (M (N + 1) - M N)) ω) μ := i1.add i2
    rw [integral_congr_ae (Filter.Eventually.of_forall hexp), integral_add i12 i3,
      integral_add i1 i2, integral_const_mul, hcross, mul_zero, add_zero]

/-- Subtracting a conditional expectation does not increase the second moment. -/
private theorem martingale_integral_sq_sub_condExp_le {Ω : Type*} {mF m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] (hm : mF ≤ m0) {D : Ω → ℝ} (hD : MemLp D 2 μ) :
    ∫ ω, (D ω - μ[D | mF] ω) ^ 2 ∂μ ≤ ∫ ω, D ω ^ 2 ∂μ := by
  have hE : MemLp (μ[D | mF]) 2 μ := hD.condExp one_le_two
  have hint : Integrable (μ[D | mF] * D) μ := hE.integrable_mul hD
  have hcross : ∫ ω, (μ[D | mF] * D) ω ∂μ = ∫ ω, μ[D | mF] ω ^ 2 ∂μ := by
    rw [← integral_condExp hm]
    refine integral_congr_ae ?_
    filter_upwards [condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp hint
      (hD.integrable one_le_two)] with ω h
    rw [h, Pi.mul_apply, sq]
  have hexp : ∀ ω, (D ω - μ[D | mF] ω) ^ 2 =
      D ω ^ 2 - 2 * (μ[D | mF] * D) ω + μ[D | mF] ω ^ 2 := fun ω => by
    simp only [Pi.mul_apply]
    ring
  have i1 : Integrable (fun ω => D ω ^ 2) μ := hD.integrable_sq
  have i2 : Integrable (fun ω => 2 * (μ[D | mF] * D) ω) μ := hint.const_mul 2
  have i3 : Integrable (fun ω => μ[D | mF] ω ^ 2) μ := hE.integrable_sq
  have i12 : Integrable (fun ω => D ω ^ 2 - 2 * (μ[D | mF] * D) ω) μ := i1.sub i2
  have h0 : 0 ≤ ∫ ω, μ[D | mF] ω ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  rw [integral_congr_ae (Filter.Eventually.of_forall hexp), integral_add i12 i3,
    integral_sub i1 i2, integral_const_mul, hcross]
  linarith

/-- `𝖤(M_N − M_0)² ≤ ∑_{j<N} 𝖤D_j²`. -/
theorem clock_isometry_jump (g : GridNodes n) (ν : Fin m → Measure ℝ)
    [∀ a, IsProbabilityMeasure (ν a)] {F : Finset (Fin m) → (Fin m → ℝ) → ℝ → ℝ} {Fb : ℝ}
    (hFm : ∀ A s, Measurable fun y => F A y s) (hFb : ∀ A y s, |F A y s| ≤ Fb) (N : ℕ) :
    ∫ ω, (martingalePart (fun j => clockObs g F j) (clockFilt ι n m) (clockMeasure g ν) N ω -
        clockObs g F 0 ω) ^ 2 ∂(clockMeasure (ι := ι) g ν) ≤
      ∑ j ∈ range N, ∫ ω, clockJump g F j ω ^ 2 ∂(clockMeasure (ι := ι) g ν) := by
  set μ := clockMeasure (ι := ι) g ν with hμ
  set M := martingalePart (fun j => clockObs g F j) (clockFilt ι n m) μ with hMdef
  have hstate : ∀ (j : ℕ) (s : ℝ),
      MemLp (fun ω : ClockSpace ι n m => F (clockRung ω j) (clockY ω j) s) 2 μ :=
    fun j s => martingale_state_memLp g ν hFm hFb j s
  have hobs : ∀ j, MemLp (clockObs (ι := ι) g F j) 2 μ := fun j => hstate j _
  have hjump : ∀ j, MemLp (clockJump (ι := ι) g F j) 2 μ := fun j =>
    (hstate (j + 1) _).sub (hstate j _)
  have hadp : StronglyAdapted (clockFilt ι n m) (fun j => clockObs (ι := ι) g F j) :=
    fun j => (martingale_state_measurable hFm j _).stronglyMeasurable
  have hM : Martingale M (clockFilt ι n m) μ :=
    martingale_martingalePart hadp fun j => (hobs j).integrable one_le_two
  have hsum : ∀ k, M k =ᵐ[μ] clockObs g F 0 + ∑ j ∈ range k,
      (clockJump g F j - μ[clockJump g F j | clockPast ι n m j]) := by
    intro k
    filter_upwards [clock_doob (ι := ι) g ν hFm hFb k] with ω hω
    rw [Pi.add_apply, Finset.sum_apply]
    exact hω
  have h2 : ∀ k, MemLp (M k) 2 μ := fun k =>
    ((hobs 0).add (memLp_finsetSum' _ fun j _ =>
      (hjump j).sub ((hjump j).condExp one_le_two))).ae_eq (hsum k).symm
  have h0 : M 0 = clockObs g F 0 := martingalePart_zero
  have hiso := clock_isometry hM h2 N
  rw [h0] at hiso
  rw [hiso]
  refine Finset.sum_le_sum fun j _ => ?_
  refine le_of_eq_of_le (integral_congr_ae ?_)
    (martingale_integral_sq_sub_condExp_le (gridPast_le j) (hjump j))
  filter_upwards [hsum (j + 1), hsum j] with ω h1 h3
  rw [h1, h3]
  simp only [Pi.add_apply, sum_range_succ, Pi.sub_apply]
  ring

end Anderson2D.Clock
