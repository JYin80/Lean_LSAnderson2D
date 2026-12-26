module

public import AndersonEdge.Common.DirRate
public import AndersonEdge.Common.GramRun
public import AndersonEdge.Common.Span

/-!
# One unit of time for the retained span

§25.4 [sub:common-path-4]: on a unit interval without a return `D_a` changes by the factor `1 ± α`
and `B_a ≤ HD_a/2` improves to `B_a < .4HD_a`, on the sphere of the retained span.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.RLists

noncomputable section

namespace AndersonEdge

/-! ### Maximal bounds and draws -/

/-- A one-sided maximal inequality for increments that are centred on the past and bounded, on an
event of the initial past. -/
private theorem dirU_tail {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (𝓕 : Filtration ℕ mΩ) (Δ : ℕ → Ω → ℝ) (σ : ℕ → ℝ) (B t x : ℝ)
    (K : ℕ) (hΔ : ∀ j, Measurable[𝓕 (j + 1)] (Δ j)) (hB : ∀ j ω, |Δ j ω| ≤ B) (ht : 0 ≤ t)
    (htB : t * B ≤ 1) (hσ : ∀ j, 0 ≤ σ j) (h0 : ∀ j, P[Δ j | 𝓕 j] =ᵐ[P] 0)
    (h2 : ∀ j, P[fun ω => Δ j ω ^ 2 | 𝓕 j] ≤ᵐ[P] fun _ => σ j)
    {A : Set Ω} (hA : MeasurableSet[𝓕 0] A) :
    P.real (A ∩ {ω | ∃ J ≤ K, x ≤ ∑ i ∈ Finset.range J, Δ i ω}) ≤
      Real.exp (-(t * x) + t ^ 2 * ∑ i ∈ Finset.range K, σ i) * P.real A := by
  set Z : ℕ → Ω → ℝ := fun j ω => A.indicator (fun _ => (1 : ℝ)) ω *
    Real.exp (t * (∑ i ∈ Finset.range j, Δ i ω) - t ^ 2 * ∑ i ∈ Finset.range j, σ i) with hZ
  have hAm : MeasurableSet A := 𝓕.le 0 _ hA
  have hΔm : ∀ j, Measurable (Δ j) := fun j => (hΔ j).mono (𝓕.le _) le_rfl
  have hZm : ∀ j, Measurable[𝓕 j] (Z j) := by
    intro j
    have h1 : Measurable[𝓕 j] (fun ω => ∑ i ∈ Finset.range j, Δ i ω) :=
      Finset.measurable_sum _ fun i hi =>
        (hΔ i).mono (𝓕.mono (Finset.mem_range.1 hi)) le_rfl
    have h3 : MeasurableSet[𝓕 j] A := 𝓕.mono (Nat.zero_le j) _ hA
    exact (measurable_const.indicator h3).mul
      (Real.measurable_exp.comp ((h1.const_mul t).sub measurable_const))
  have hnn : ∀ j ω, 0 ≤ Z j ω := fun j ω =>
    mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) ω) (Real.exp_pos _).le
  have hZb : ∀ j ω, ‖Z j ω‖ ≤ Real.exp (t * (j * B)) := by
    intro j ω
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn j ω)]
    have h1 : ∑ i ∈ Finset.range j, Δ i ω ≤ j * B :=
      (Finset.sum_le_sum (g := fun _ => B) fun i _ => (le_abs_self _).trans (hB i ω)).trans_eq
        (by simp)
    have h3 : 0 ≤ t ^ 2 * ∑ i ∈ Finset.range j, σ i :=
      mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => hσ i)
    have h4 : A.indicator (fun _ => (1 : ℝ)) ω ≤ 1 :=
      Set.indicator_le_self' (fun _ _ => zero_le_one) ω
    exact (mul_le_of_le_one_left (Real.exp_pos _).le h4).trans
      (Real.exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_left h1 ht]))
  have hZi : ∀ j, Integrable (Z j) P := fun j =>
    Integrable.of_bound ((hZm j).mono (𝓕.le j) le_rfl).aestronglyMeasurable _
      (ae_of_all _ (hZb j))
  have hstep : ∀ j, P[Z (j + 1) | 𝓕 j] ≤ᵐ[P] Z j := by
    intro j
    set f : Ω → ℝ := fun ω => Z j ω * Real.exp (-(t ^ 2 * σ j)) with hf
    set G : Ω → ℝ := fun ω => Real.exp (t * Δ j ω) with hG
    have hfg : Z (j + 1) = f * G := by
      funext ω
      simp only [hZ, hf, hG, Pi.mul_apply, Finset.sum_range_succ]
      rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
      congr 2
      ring
    have htΔ : ∀ ω, |t * Δ j ω| ≤ 1 := fun ω => by
      rw [abs_mul, abs_of_nonneg ht]
      exact (mul_le_mul_of_nonneg_left (hB j ω) ht).trans htB
    have hGi : Integrable G P := by
      refine Integrable.of_bound ((hΔm j).const_mul t).exp.aestronglyMeasurable (Real.exp 1)
        (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.2 ((le_abs_self _).trans (htΔ ω))
    have hΔi : Integrable (Δ j) P :=
      Integrable.of_bound (hΔm j).aestronglyMeasurable B (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs]
        exact hB j ω)
    have hΔ2 : Integrable (fun ω => Δ j ω ^ 2) P :=
      Integrable.of_bound ((hΔm j).pow_const 2).aestronglyMeasurable (B ^ 2)
        (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hB j ω) 2)
    have hfm : StronglyMeasurable[𝓕 j] f := ((hZm j).mul_const _).stronglyMeasurable
    have h1 := condExp_mul_of_stronglyMeasurable_left (μ := P) hfm (hfg ▸ hZi (j + 1)) hGi
    have hquad : P[G | 𝓕 j] ≤ᵐ[P] fun _ => Real.exp (t ^ 2 * σ j) := by
      set L : Ω → ℝ := (fun _ => (1 : ℝ)) + (t • Δ j + t ^ 2 • fun ω => Δ j ω ^ 2) with hL
      have hLi : Integrable L P := (integrable_const _).add ((hΔi.smul t).add (hΔ2.smul _))
      have h3 : G ≤ᵐ[P] L := ae_of_all _ fun ω => by
        have h4 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (htΔ ω))).2
        simp only [hG, hL, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [mul_pow] at h4
        linarith
      have h5 := condExp_mono (m := 𝓕 j) hGi hLi h3
      have h6 := condExp_add (μ := P) (integrable_const (1 : ℝ))
        ((hΔi.smul t).add (hΔ2.smul (t ^ 2))) (𝓕 j)
      have h7 := condExp_add (μ := P) (hΔi.smul t) (hΔ2.smul (t ^ 2)) (𝓕 j)
      have h8 := condExp_smul (μ := P) t (Δ j) (𝓕 j)
      have h9 := condExp_smul (μ := P) (t ^ 2) (fun ω => Δ j ω ^ 2) (𝓕 j)
      filter_upwards [h5, h6, h7, h8, h9, h0 j, h2 j] with ω e5 e6 e7 e8 e9 e0 e2
      rw [condExp_const (𝓕.le j)] at e6
      refine e5.trans ?_
      rw [hL, e6, Pi.add_apply, e7, Pi.add_apply, e8, e9, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul, e0, Pi.zero_apply, mul_zero, zero_add]
      refine le_trans ?_ (Real.add_one_le_exp _)
      linarith [mul_le_mul_of_nonneg_left e2 (sq_nonneg t)]
    rw [hfg]
    filter_upwards [h1, hquad] with ω e1 e2
    rw [e1, Pi.mul_apply]
    refine (mul_le_mul_of_nonneg_left e2
      (mul_nonneg (hnn j ω) (Real.exp_pos _).le)).trans_eq ?_
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hsuper : Supermartingale Z 𝓕 P :=
    supermartingale_nat (fun j => (hZm j).stronglyMeasurable) hZi hstep
  set y : ℝ := Real.exp (t * x - t ^ 2 * ∑ i ∈ Finset.range K, σ i) with hy
  have hv := Anderson2D.Grid.ville_supermartingale 𝓕 Z hsuper hnn K y (Real.exp_pos _)
  have hZ0 : ∫ ω, Z 0 ω ∂P = P.real A := by
    have h1 : Z 0 = A.indicator 1 := by
      funext ω
      simp only [hZ, Finset.range_zero, Finset.sum_empty, mul_zero, sub_zero, Real.exp_zero,
        mul_one]
      rfl
    rw [h1, integral_indicator_one hAm]
  have hsub : A ∩ {ω | ∃ J ≤ K, x ≤ ∑ i ∈ Finset.range J, Δ i ω} ⊆ {ω | ∃ j ≤ K, y ≤ Z j ω} := by
    rintro ω ⟨hω, J, hJ, hx⟩
    refine ⟨J, hJ, ?_⟩
    simp only [hZ, hy, Set.indicator_of_mem hω, one_mul]
    have h1 : ∑ i ∈ Finset.range J, σ i ≤ ∑ i ∈ Finset.range K, σ i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hJ) fun i _ _ => hσ i
    exact Real.exp_le_exp.2
      (by linarith [mul_le_mul_of_nonneg_left hx ht,
        mul_le_mul_of_nonneg_left h1 (sq_nonneg t)])
  refine (measureReal_mono hsub).trans (hv.trans_eq ?_)
  rw [hZ0, hy, div_eq_mul_inv, ← Real.exp_neg, mul_comm]
  congr 2
  ring

/-- The two-sided maximal inequality with the parameter `t = x/(2S)`, where `S` bounds the sum of
the conditional variances. -/
private theorem dirU_tail2 {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (𝓕 : Filtration ℕ mΩ) (Δ : ℕ → Ω → ℝ) (σ : ℕ → ℝ) (B x S : ℝ)
    (K : ℕ) (hΔ : ∀ j, Measurable[𝓕 (j + 1)] (Δ j)) (hB : ∀ j ω, |Δ j ω| ≤ B) (hσ : ∀ j, 0 ≤ σ j)
    (h0 : ∀ j, P[Δ j | 𝓕 j] =ᵐ[P] 0)
    (h2 : ∀ j, P[fun ω => Δ j ω ^ 2 | 𝓕 j] ≤ᵐ[P] fun _ => σ j)
    (hS : ∑ i ∈ Finset.range K, σ i ≤ S) (hS0 : 0 < S) (hx : 0 ≤ x) (hxB : x * B ≤ 2 * S)
    {A : Set Ω} (hA : MeasurableSet[𝓕 0] A) :
    P.real (A ∩ {ω | ∃ J ≤ K, x ≤ |∑ i ∈ Finset.range J, Δ i ω|}) ≤
      2 * Real.exp (-(x ^ 2 / (4 * S))) * P.real A := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = x / (2 * S) := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := ht ▸ div_nonneg hx (by positivity)
  have htB : t * B ≤ 1 := by
    rw [ht, div_mul_eq_mul_div, div_le_one (by positivity)]
    exact hxB
  have hexp : Real.exp (-(t * x) + t ^ 2 * ∑ i ∈ Finset.range K, σ i) ≤
      Real.exp (-(x ^ 2 / (4 * S))) := by
    refine Real.exp_le_exp.2 ?_
    have h1 := mul_le_mul_of_nonneg_left hS (sq_nonneg t)
    have h3 : -(t * x) + t ^ 2 * S = -(x ^ 2 / (4 * S)) := by
      rw [ht]
      field_simp
      ring
    linarith
  have h1 := dirU_tail 𝓕 Δ σ B t x K hΔ hB ht0 htB hσ h0 h2 hA
  have h3 := dirU_tail 𝓕 (fun j ω => -Δ j ω) σ B t x K (fun j => (hΔ j).neg)
    (fun j ω => by rw [abs_neg]; exact hB j ω) ht0 htB hσ (fun j => by
      filter_upwards [condExp_neg (μ := P) (Δ j) (𝓕 j), h0 j] with ω e1 e2
      change P[-Δ j | 𝓕 j] ω = 0
      rw [e1, Pi.neg_apply, e2, Pi.zero_apply, neg_zero])
    (fun j => by simpa only [neg_sq] using h2 j) hA
  have hsub : A ∩ {ω | ∃ J ≤ K, x ≤ |∑ i ∈ Finset.range J, Δ i ω|} ⊆
      (A ∩ {ω | ∃ J ≤ K, x ≤ ∑ i ∈ Finset.range J, Δ i ω}) ∪
        (A ∩ {ω | ∃ J ≤ K, x ≤ ∑ i ∈ Finset.range J, -Δ i ω}) := by
    rintro ω ⟨hω, J, hJ, hJx⟩
    rcases le_abs.1 hJx with h | h
    · exact Or.inl ⟨hω, J, hJ, h⟩
    · refine Or.inr ⟨hω, J, hJ, ?_⟩
      rwa [Finset.sum_neg_distrib]
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  have h4 := mul_le_mul_of_nonneg_right hexp (measureReal_nonneg (μ := P) (s := A))
  linarith [h1.trans h4, h3.trans h4]

/-- The draw leaves the box of side `x` with probability at most `2|ι|e^{−x²/2}`. -/
private theorem dirU_gtail {ι : Type*} [Fintype ι] {x : ℝ} (hx : 0 ≤ x) :
    (stdGauss ι).real (gaussFreezeSet (ι := ι) x)ᶜ ≤
      Fintype.card ι * (2 * Real.exp (-x ^ 2 / 2)) := by
  have hP : IsProbabilityMeasure (stdGauss ι) := by
    unfold stdGauss
    infer_instance
  have h1d : (ProbabilityTheory.gaussianReal 0 1).real {t : ℝ | x < |t|} ≤
      2 * Real.exp (-x ^ 2 / 2) := by
    have hmgf : ∀ t : ℝ, ProbabilityTheory.mgf (fun s : ℝ => s)
        (ProbabilityTheory.gaussianReal 0 1) t = Real.exp (t ^ 2 / 2) := fun t => by
      simp [ProbabilityTheory.mgf_gaussianReal (p := ProbabilityTheory.gaussianReal 0 1)
        (X := fun s : ℝ => s) (μ := 0) (v := 1) ProbabilityTheory.HasLaw.id]
    have hup : (ProbabilityTheory.gaussianReal 0 1).real {t : ℝ | x ≤ id t} ≤
        Real.exp (-x ^ 2 / 2) := by
      refine (ProbabilityTheory.measure_ge_le_exp_mul_mgf x hx
        (ProbabilityTheory.integrable_exp_mul_gaussianReal x)).trans_eq ?_
      rw [hmgf, ← Real.exp_add]
      ring_nf
    have hlo : (ProbabilityTheory.gaussianReal 0 1).real {t : ℝ | id t ≤ -x} ≤
        Real.exp (-x ^ 2 / 2) := by
      refine (ProbabilityTheory.measure_le_le_exp_mul_mgf (-x) (neg_nonpos.2 hx)
        (ProbabilityTheory.integrable_exp_mul_gaussianReal (-x))).trans_eq ?_
      rw [hmgf, ← Real.exp_add]
      ring_nf
    have hsub : {t : ℝ | x < |t|} ⊆ {t : ℝ | x ≤ id t} ∪ {t : ℝ | id t ≤ -x} := by
      intro t (ht : x < |t|)
      rcases lt_abs.1 ht with h | h
      · exact Or.inl h.le
      · exact Or.inr (show t ≤ -x by linarith)
    refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
    linarith
  have hunion : (gaussFreezeSet (ι := ι) x)ᶜ = ⋃ y : ι, {w : ι → ℝ | x < |w y|} := by
    ext w
    simp [gaussFreezeSet]
  have h2 : ∀ y : ι, (stdGauss ι).real {w : ι → ℝ | x < |w y|} ≤ 2 * Real.exp (-x ^ 2 / 2) := by
    intro y
    have hsite : MeasurePreserving (fun w : ι → ℝ => w y) (stdGauss ι)
        (ProbabilityTheory.gaussianReal 0 1) :=
      measurePreserving_eval (fun _ : ι => ProbabilityTheory.gaussianReal 0 1) y
    have hS : MeasurableSet {t : ℝ | x < |t|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    refine le_trans (le_of_eq ?_) h1d
    exact congrArg ENNReal.toReal (hsite.measure_preimage hS.nullMeasurableSet)
  rw [hunion]
  refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun y _ => h2 y).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- A draw of a later step is independent of an event of the past. -/
private theorem dirU_indep {ι : Type*} [Fintype ι] {n : ℕ} {Ωs : Fin (n + 1) → Type*}
    [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (k : Fin n) {A : Set (GridSpace ι n Ωs)} (hA : MeasurableSet[gridPast k] A)
    {S : Set (ι → ℝ)} (hS : MeasurableSet S) :
    (gridMeasure P).real (A ∩ {ω | ω.2.1 k ∈ S}) =
      (stdGauss ι).real S * (gridMeasure P).real A := by
  have hγ : IsProbabilityMeasure (stdGauss ι) := by
    unfold stdGauss
    infer_instance
  have hμ : IsProbabilityMeasure (gridMeasure (ι := ι) P) := by
    unfold gridMeasure
    infer_instance
  have hAm : MeasurableSet A := gridPast_le _ _ hA
  set Y : GridSpace ι n Ωs → ℝ := A.indicator fun _ => 1 with hY
  set f : ℝ → (ι → ℝ) → ℝ := fun a w => a * S.indicator (fun _ => (1 : ℝ)) w with hf
  have hYm : Measurable[gridPast k] Y := by
    let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast k
    exact measurable_const.indicator hA
  have hfm : Measurable (Function.uncurry f) :=
    measurable_fst.mul ((measurable_const.indicator hS).comp measurable_snd)
  have hdraw : Measurable fun ω : GridSpace ι n Ωs => ω.2.1 k :=
    (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)
  have hind : (fun ω => f (Y ω) (ω.2.1 k)) =
      (A ∩ {ω | ω.2.1 k ∈ S}).indicator fun _ => (1 : ℝ) := by
    funext ω
    by_cases h1 : ω ∈ A <;> by_cases h2 : ω.2.1 k ∈ S <;> simp [hf, hY, h1, h2]
  have hm2 : MeasurableSet (A ∩ {ω | ω.2.1 k ∈ S}) := hAm.inter (hdraw hS)
  have hint : Integrable (fun ω => f (Y ω) (ω.2.1 k)) (gridMeasure P) := by
    rw [hind]
    exact (integrable_const _).indicator hm2
  have h := grid_freeze P k Y hYm f hfm hint
  have h1 := integral_congr_ae h
  rw [integral_condExp (gridPast_le _), hind] at h1
  have h2 : ∀ ω, ∫ w, f (Y ω) w ∂stdGauss ι = (stdGauss ι).real S * Y ω := fun ω => by
    simp only [hf]
    rw [integral_const_mul, mul_comm]
    congr 1
    exact integral_indicator_one hS
  simp only [h2] at h1
  rw [integral_const_mul, hY] at h1
  rw [integral_indicator (hm2), integral_indicator hAm] at h1
  simpa using h1

/-- The Gaussian tail at the cut `v^{−1/12}` is small against the step variance `v`. -/
private theorem dirU_boxexp {v V : ℝ} (hv : 0 < v) (hV : 10 ≤ V) (hvV : v ≤ V ^ (-(96 : ℝ))) :
    Real.exp (-(v ^ (-(1 / 12) : ℝ)) ^ 2 / 2) ≤ v * Real.exp (-(V ^ 16 / 4)) := by
  have hV0 : 0 < V := by linarith
  set y : ℝ := v ^ (-(1 / 6) : ℝ) with hy
  have hy0 : 0 < y := Real.rpow_pos_of_pos hv _
  have h1 : (v ^ (-(1 / 12) : ℝ)) ^ 2 = y := by
    rw [hy, ← Real.rpow_mul_natCast hv.le]
    norm_num
  have h2 : V ^ 16 ≤ y := by
    have h3 := Real.rpow_le_rpow_of_nonpos hv hvV (show (-(1 / 6) : ℝ) ≤ 0 by norm_num)
    rw [← Real.rpow_mul hV0.le] at h3
    rw [← Real.rpow_natCast V 16]
    refine le_of_eq_of_le ?_ h3
    norm_num
  have hy2304 : 2304 ≤ y := by
    refine le_trans ?_ h2
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hV 16)
  have h4 : Real.log y ≤ 2 * Real.sqrt y := by
    have h5 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hy0)
    rw [Real.log_sqrt hy0.le] at h5
    linarith
  have h6 : 48 ≤ Real.sqrt y := by
    refine Real.le_sqrt_of_sq_le ?_
    linarith
  have h7 : 6 * Real.log y ≤ y / 4 := by
    have h8 := Real.mul_self_sqrt hy0.le
    have h9 := mul_le_mul_of_nonneg_right h6 (Real.sqrt_nonneg y)
    linarith
  have hvy : Real.log v = -(6 * Real.log y) := by
    rw [hy, Real.log_rpow hv]
    ring
  have h10 : Real.exp (-(6 * Real.log y)) = v := by
    rw [← hvy, Real.exp_log hv]
  rw [h1]
  conv_rhs => rw [← h10, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith)

/-! ### Nodes of the grid and states -/

/-- The native potential at the next node is the one at the node plus the draw of the step. -/
private theorem dirU_native_succ {l n : ℕ} [NeZero l] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n) (γ : ℝ) (n₀ : ℕ) {k : ℕ} (hk : k < n)
    (ω : GridSpace (Site l) n Ωs) :
    nativeX g γ n₀ (k + 1) ω =
      nativeX g γ n₀ k ω + Real.sqrt (g.stepVarN γ k) • drawAt ω k := by
  funext x
  have h : gridX g γ (k + 1) ω x =
      gridX g γ k ω x + Real.sqrt (g.stepVar γ ⟨k, hk⟩) * ω.2.1 ⟨k, hk⟩ x := by
    unfold gridX
    rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro j _ hj
      have hjk : (j : ℕ) ≠ k := fun h => hj (Fin.ext h)
      by_cases h : (j : ℕ) < k
      · rw [ite_eq_left (by omega), ite_eq_left h, sub_self]
      · rw [ite_eq_right (by omega), ite_eq_right h, sub_self]
    · simp
  have h1 : g.stepVarN γ k = g.stepVar γ ⟨k, hk⟩ := dite_eq_left hk
  have h2 : drawAt ω k = ω.2.1 ⟨k, hk⟩ := dite_eq_left hk
  simp only [nativeX, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h, h1, h2]
  ring

/-- The point of a node is known at the node. -/
private theorem dirU_ptm {l n : ℕ} [NeZero l] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n) (u : ℝ) {n₀ k : ℕ} (hn : n₀ ≤ k) :
    Measurable[gridPast k] fun ω : GridSpace (Site l) n Ωs => nativeX g (1 / u) n₀ k ω := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k
  refine Measurable.of_eval fun x => ?_
  exact ((measurable_pi_apply x).comp (Stage.stp_gridX_measurable g (1 / u) (le_refl k))).sub
    ((measurable_pi_apply x).comp (Stage.stp_gridX_measurable g (1 / u) hn))

/-- The draw of the step `k` is known at the node `k + 1`. -/
private theorem dirU_drawm {l n : ℕ} [NeZero l] {Ωs : Fin (n + 1) → Type*}
    [∀ k, MeasurableSpace (Ωs k)] {k : ℕ} (hk : k < n) :
    Measurable[gridPast (k + 1)] fun ω : GridSpace (Site l) n Ωs => drawAt ω k := by
  have e : (fun ω : GridSpace (Site l) n Ωs => drawAt ω k) = fun ω => ω.2.1 ⟨k, hk⟩ :=
    funext fun ω => dite_eq_left hk
  rw [e]
  refine measurable_iff_comap_le.2 (le_sup_of_le_right ?_)
  exact le_iSup₂_of_le (⟨k, hk⟩ : Fin n) (Nat.lt_succ_self k) le_rfl

/-- A step of the clock `s` has a positive variance, at most its length. -/
private theorem dirU_var {u s s' : ℝ} (hu : 1 ≤ u) (hs : 0 ≤ s) (hss : s < s') :
    0 < remVar (1 / u) s - remVar (1 / u) s' ∧
      remVar (1 / u) s - remVar (1 / u) s' ≤ s' - s := by
  have hu0 : 0 < u := by linarith
  have hγ : 0 < 1 / u := one_div_pos.2 hu0
  have h6 : 1 / u ≤ 1 := by
    rw [div_le_one hu0]
    exact hu
  have h4 : remVar (1 / u) s ≤ 1 :=
    (mul_le_mul h6 (Real.exp_le_one_iff.2 (by linarith)) (Real.exp_pos _).le
      zero_le_one).trans_eq (one_mul 1)
  refine ⟨?_, ?_⟩
  · have h1 : Real.exp (-s') < Real.exp (-s) := Real.exp_lt_exp.2 (by linarith)
    exact sub_pos.2 (mul_lt_mul_of_pos_left h1 hγ)
  · have h1 : remVar (1 / u) s - remVar (1 / u) s' =
        remVar (1 / u) s * (1 - Real.exp (-(s' - s))) := by
      have h2 : Real.exp (-s') = Real.exp (-s) * Real.exp (-(s' - s)) := by
        rw [← Real.exp_add]
        ring_nf
      unfold remVar
      rw [h2]
      ring
    have h3 : 1 - Real.exp (-(s' - s)) ≤ s' - s := by
      linarith [Real.add_one_le_exp (-(s' - s))]
    have h5 : 0 ≤ 1 - Real.exp (-(s' - s)) := by
      have := Real.exp_le_one_iff.2 (show -(s' - s) ≤ 0 by linarith)
      linarith
    rw [h1]
    exact (mul_le_of_le_one_left h5 h4).trans h3

/-- The state at a point of the root domain solves the equation. -/
private theorem dirU_src {l : ℕ} [NeZero l] {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E γ) :
    Stage.SrcRoot (stateData' H0 E γ p) := by
  obtain ⟨ν, q, hg⟩ := hp
  have hrf : rootField' H0 E γ p = ν := (rootField_eq' hH hg hγ).2
  have hroot := hg.1
  have hβ : 0 < remVar γ p.2 := mul_pos hγ (Real.exp_pos _)
  have hsym : RealSym (respHam' H0 p.1) := by
    refine ⟨hH.1.add (isHermitian_diagonal_of_self_adjoint _
      (funext fun x => Complex.conj_ofReal (p.1 x))), fun x z => ?_⟩
    rw [respHam', Matrix.add_apply, Complex.add_im, hH.2 x z, zero_add]
    by_cases h : x = z
    · subst h
      simp
    · simp [diagonal_apply_ne _ h]
  have hRS : Stage.RootState (stateData' H0 E γ p) := by
    refine ⟨hβ, one_div_pos.2 hγ, respHam' H0 p.1, E, hsym, ?_, ?_⟩
    · simp only [stateData']
      rw [hrf]
      exact hroot
    · simp only [stateData', stateG']
  obtain ⟨hL, hC⟩ := Stage.conjPassiveCol_lap _ hRS
  obtain ⟨hβ', hm, H, E', -, hν, hG⟩ := hRS
  refine ⟨hm, hβ', fun x => hν.2.2 x, fun x => ?_, hL, ?_⟩
  · rw [hG]
    exact hν.2.1 x
  · rw [hC, Complex.ofReal_one, mul_one]

/-- The mass scale of the state is `u`. -/
private theorem dirU_m {l : ℕ} [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E u : ℝ)
    (p : (Site l → ℝ) × ℝ) : (stateData' H0 E (1 / u) p).m = u := by
  simp only [stateData', one_div_one_div]

/-- The ratio `h = β/𝔪` of the state. -/
private theorem dirU_h {l : ℕ} [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E u : ℝ)
    (p : (Site l → ℝ) × ℝ) :
    (stateData' H0 E (1 / u) p).h = remVar (1 / u) p.2 / u := by
  simp only [RespData.h, stateData', one_div_one_div]

/-- The scale `ℓ` of the state is at least `1/4`. -/
private theorem dirU_ell {l : ℕ} [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E : ℝ) {u : ℝ}
    (hu : 1 ≤ u) {p : (Site l → ℝ) × ℝ} (hp : 0 ≤ p.2) :
    1 / 4 ≤ ellOf (stateData' H0 E (1 / u) p) := by
  have hu0 : 0 < u := by linarith
  have h1 : remVar (1 / u) p.2 ≤ 1 := by
    have h2 : 1 / u ≤ 1 := by
      rw [div_le_one hu0]
      exact hu
    exact (mul_le_mul h2 (Real.exp_le_one_iff.2 (by linarith)) (Real.exp_pos _).le
      zero_le_one).trans_eq (one_mul 1)
  have h3 : 0 < remVar (1 / u) p.2 := mul_pos (one_div_pos.2 hu0) (Real.exp_pos _)
  have h4 : 0 < remVar (1 / u) p.2 / u := div_pos h3 hu0
  have h5 : remVar (1 / u) p.2 / u ≤ 1 := by
    rw [div_le_one hu0]
    linarith
  unfold ellOf
  rw [dirU_h]
  have h6 : √(remVar (1 / u) p.2 / u) ≤ 1 := Real.sqrt_le_one.2 h5
  have h7 := Real.sqrt_pos.2 h4
  rw [le_div_iff₀ h7]
  linarith

/-- The entries of `√(βy)Gv`. -/
private theorem dirU_vec {l : ℕ} [NeZero l] (d : RespData l) (ξ : Site l → ℂ) (x : Site l) :
    ((Rmat d * d.G) *ᵥ ξ) x = ((√(d.β * d.y x) : ℝ) : ℂ) * ∑ y, d.G x y * ξ y := by
  rw [← mulVec_mulVec, Rmat, mulVec_diagonal]
  rfl

/-- `D_a` and `B_a²` are homogeneous of degrees two and four in the direction. -/
private theorem dirU_smul {l : ℕ} [NeZero l] (d : RespData l) (c : ℝ) (v : Site l → ℝ) :
    Rq d (realVec (c • v)) = c ^ 2 * Rq d (realVec v) ∧
      Fq d (realVec (c • v)) = c ^ 4 * Fq d (realVec v) := by
  have e : realVec (c • v) = (c : ℂ) • realVec v := by
    funext x
    simp [realVec]
  have hc4 : c ^ 4 = |c| ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
  constructor
  · unfold Rq l2sq
    rw [e, mulVec_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
  · unfold Fq fourthC
    rw [e, mulVec_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      hc4, mul_div_assoc]

/-- `D_a ≥ 0`. -/
private theorem dirU_Rq_nonneg {l : ℕ} [NeZero l] (d : RespData l) (ξ : Site l → ℂ) :
    0 ≤ Rq d ξ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- `B_a² ≥ 0` for the states of the flow. -/
private theorem dirU_Fq_nonneg {l : ℕ} [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E : ℝ)
    {u : ℝ} (hu : 0 < u) (p : (Site l → ℝ) × ℝ) (ξ : Site l → ℂ) :
    0 ≤ Fq (stateData' H0 E (1 / u) p) ξ := by
  refine Finset.sum_nonneg fun x _ => div_nonneg (by positivity) ?_
  unfold RespData.mass
  rw [dirU_h]
  exact mul_nonneg (div_nonneg (mul_pos (one_div_pos.2 hu) (Real.exp_pos _)).le hu.le)
    (sq_nonneg _)

/-- The width, the resolvent and the field of a state of the flow. -/
private theorem dirU_fields {l : ℕ} [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ)
    (p : (Site l → ℝ) × ℝ) :
    (stateData' H0 E γ p).β = remVar γ p.2 ∧ (stateData' H0 E γ p).G = stateG' H0 E γ p ∧
      (∀ x, (stateData' H0 E γ p).y x = (rootField' H0 E γ p x).im) ∧
      ∀ x, (stateData' H0 E γ p).mass x =
        remVar γ p.2 / (1 / γ) * (rootField' H0 E γ p x).im ^ 2 := by
  refine ⟨?_, ?_, fun x => ?_, fun x => ?_⟩ <;>
    simp only [stateData', RespData.y, RespData.mass, RespData.h]

/-- `D_a` and `B_a²` of the states of the flow are measurable in the base matrix, the point and the
direction. -/
private theorem dirU_meas {α : Type*} [MeasurableSpace α] {l : ℕ} [NeZero l] {E γ : ℝ} (hγ : 0 < γ)
    {H : α → Matrix (Site l) (Site l) ℂ} (hH : Measurable H) (hr : ∀ a, RealSym (H a))
    {p : α → (Site l → ℝ) × ℝ} (hp : Measurable p) {v : α → Site l → ℝ} (hv : Measurable v) :
    (Measurable fun a => Rq (stateData' (H a) E γ (p a)) (realVec (v a))) ∧
      Measurable fun a => Fq (stateData' (H a) E γ (p a)) (realVec (v a)) := by
  have hq : Measurable fun a =>
      ((⟨H a, hr a⟩ : {M : Matrix (Site l) (Site l) ℂ // RealSym M}), p a) :=
    hH.subtype_mk.prodMk hp
  obtain ⟨-, h1, h2⟩ := rootField_smooth' (l := l) E γ hγ
  have hν := h1.comp hq
  have hG := h2.comp hq
  simp only [Function.comp_def] at hν hG
  have hGe : ∀ x y, Measurable fun a => stateG' (H a) E γ (p a) x y := fun x y =>
    (measurable_pi_apply y).comp ((measurable_pi_apply x).comp hG)
  have hy : ∀ x, Measurable fun a => (rootField' (H a) E γ (p a) x).im := fun x =>
    Complex.measurable_im.comp ((measurable_pi_apply x).comp hν)
  have hβ : Measurable fun a => remVar γ (p a).2 := by
    unfold remVar
    exact (Real.measurable_exp.comp (measurable_snd.comp hp).neg).const_mul γ
  have hve : ∀ x, Measurable fun a => ((v a x : ℝ) : ℂ) := fun x =>
    Complex.measurable_ofReal.comp ((measurable_pi_apply x).comp hv)
  have hw : ∀ x, Measurable fun a => ((Rmat (stateData' (H a) E γ (p a)) *
      (stateData' (H a) E γ (p a)).G) *ᵥ realVec (v a)) x := by
    intro x
    have e : (fun a => ((Rmat (stateData' (H a) E γ (p a)) *
          (stateData' (H a) E γ (p a)).G) *ᵥ realVec (v a)) x) =
        fun a => ((√(remVar γ (p a).2 * (rootField' (H a) E γ (p a) x).im) : ℝ) : ℂ) *
          ∑ y, stateG' (H a) E γ (p a) x y * ((v a y : ℝ) : ℂ) := by
      funext a
      rw [dirU_vec, (dirU_fields _ _ _ _).1, (dirU_fields _ _ _ _).2.1,
        (dirU_fields _ _ _ _).2.2.1]
      simp only [realVec]
    rw [e]
    exact (Complex.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp
      (hβ.mul (hy x)))).mul (Finset.measurable_sum _ fun y _ => (hGe x y).mul (hve y))
  constructor
  · unfold Rq l2sq
    exact Finset.measurable_sum _ fun x _ => (hw x).norm.pow_const 2
  · unfold Fq fourthC
    refine Finset.measurable_sum _ fun x _ => ((hw x).norm.pow_const 4).div ?_
    have e : (fun a => (stateData' (H a) E γ (p a)).mass x) =
        fun a => remVar γ (p a).2 / (1 / γ) * (rootField' (H a) E γ (p a) x).im ^ 2 :=
      funext fun a => (dirU_fields _ _ _ _).2.2.2 x
    rw [e]
    exact (hβ.div_const _).mul ((hy x).pow_const 2)

/-- The cut of a draw is a measurable set. -/
private theorem dirU_box {ι : Type*} [Finite ι] (x : ℝ) :
    MeasurableSet (gaussFreezeSet (ι := ι) x) := by
  simp only [gaussFreezeSet, Set.ofPred_forall]
  exact MeasurableSet.iInter fun y =>
    measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply y)) measurable_const

/-! ### Freezing one draw -/

/-- A function of the past and of the draw of the next step, less its integral over the draw, is
centred on the past, bounded, and its conditional square is at most the integral of the square. -/
private theorem dirU_freeze {l n : ℕ} [NeZero l] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    {k : ℕ} (hk : k < n) {β : Type*} [MeasurableSpace β] {Y : GridSpace (Site l) n Ωs → β}
    (hY : Measurable[gridPast k] Y) {f : β → (Site l → ℝ) → ℝ}
    (hf : Measurable (Function.uncurry f)) {B c : ℝ} (hB : ∀ ω w, |f (Y ω) w| ≤ B)
    (hc : ∀ ω, ∫ w, f (Y ω) w ^ 2 ∂stdGauss (Site l) ≤ c) {Δ : GridSpace (Site l) n Ωs → ℝ}
    (hΔ : Δ = fun ω => f (Y ω) (drawAt ω k) - ∫ w, f (Y ω) w ∂stdGauss (Site l)) :
    Measurable[gridPast (k + 1)] Δ ∧ (∀ ω, |Δ ω| ≤ 2 * B) ∧
      (gridMeasure P)[Δ | gridPast k] =ᵐ[gridMeasure P] 0 ∧
      (gridMeasure P)[fun ω => Δ ω ^ 2 | gridPast k] ≤ᵐ[gridMeasure P] fun _ => c := by
  have hγ : IsProbabilityMeasure (stdGauss (Site l)) := by
    unfold stdGauss
    infer_instance
  have hμ : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure
    infer_instance
  obtain ⟨M, hM⟩ : ∃ M : β → ℝ, M = fun y => ∫ w, f y w ∂stdGauss (Site l) := ⟨_, rfl⟩
  have hMm : Measurable M := by
    rw [hM]
    exact (hf.stronglyMeasurable.integral_prod_right' (ν := stdGauss (Site l))).measurable
  have hmm : Measurable[gridPast k] fun ω => M (Y ω) := hMm.comp hY
  have hfy : ∀ y, Measurable (f y) := fun y => hf.comp measurable_prodMk_left
  have hMB : ∀ ω, |M (Y ω)| ≤ B := fun ω => by
    have h1 := norm_integral_le_of_norm_le_const (μ := stdGauss (Site l)) (C := B)
      (f := f (Y ω)) (ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact hB ω w)
    rw [probReal_univ, mul_one, Real.norm_eq_abs] at h1
    rw [hM]
    exact h1
  have hdraw : ∀ ω : GridSpace (Site l) n Ωs, drawAt ω k = ω.2.1 ⟨k, hk⟩ := fun ω =>
    dite_eq_left hk
  have hξm : Measurable[gridPast (k + 1)] fun ω => f (Y ω) (drawAt ω k) := by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k + 1)
    exact hf.comp ((hY.mono (gridPast_mono (Nat.le_succ k)) le_rfl).prodMk (dirU_drawm hk))
  have hΔM : Δ = (fun ω => f (Y ω) (drawAt ω k)) - fun ω => M (Y ω) := by
    rw [hΔ, hM]
    rfl
  have hΔm : Measurable[gridPast (k + 1)] Δ := by
    rw [hΔM]
    exact hξm.sub (hmm.mono (gridPast_mono (Nat.le_succ k)) le_rfl)
  have hΔb : ∀ ω, |Δ ω| ≤ 2 * B := fun ω => by
    rw [hΔM, Pi.sub_apply]
    refine (abs_sub _ _).trans ?_
    linarith [hB ω (drawAt ω k), hMB ω]
  have hξi : Integrable (fun ω => f (Y ω) (drawAt ω k)) (gridMeasure P) :=
    Integrable.of_bound (hξm.mono (gridPast_le _) le_rfl).aestronglyMeasurable B
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hB _ _)
  have hmi : Integrable (fun ω => M (Y ω)) (gridMeasure P) :=
    Integrable.of_bound (hmm.mono (gridPast_le _) le_rfl).aestronglyMeasurable B
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hMB _)
  have hfreeze : (gridMeasure P)[fun ω => f (Y ω) (drawAt ω k) | gridPast k] =ᵐ[gridMeasure P]
      fun ω => M (Y ω) := by
    have h := grid_freeze (ι := Site l) P ⟨k, hk⟩ Y hY f hf
      (by simpa only [hdraw] using hξi)
    simp only [hdraw, hM]
    exact h
  have h0 : (gridMeasure P)[Δ | gridPast k] =ᵐ[gridMeasure P] 0 := by
    have h1 := condExp_sub hξi hmi (gridPast k)
    have h2 : (gridMeasure P)[fun ω => M (Y ω) | gridPast k] = fun ω => M (Y ω) :=
      condExp_of_stronglyMeasurable (gridPast_le _) hmm.stronglyMeasurable hmi
    rw [hΔM]
    filter_upwards [h1, hfreeze] with ω e1 e2
    rw [e1, Pi.sub_apply, h2, e2, sub_self, Pi.zero_apply]
  refine ⟨hΔm, hΔb, h0, ?_⟩
  obtain ⟨G, hG⟩ : ∃ G : β → (Site l → ℝ) → ℝ, G = fun y w => (f y w - M y) ^ 2 := ⟨_, rfl⟩
  have hGm : Measurable (Function.uncurry G) := by
    rw [hG]
    exact (hf.sub (hMm.comp measurable_fst)).pow_const 2
  have hGe : (fun ω => Δ ω ^ 2) = fun ω => G (Y ω) (ω.2.1 ⟨k, hk⟩) := by
    funext ω
    rw [hG, hΔM, ← hdraw]
    rfl
  have hGi : Integrable (fun ω => G (Y ω) (ω.2.1 ⟨k, hk⟩)) (gridMeasure P) := by
    rw [← hGe]
    refine Integrable.of_bound
      ((hΔm.mono (gridPast_le _) le_rfl).pow_const 2).aestronglyMeasurable ((2 * B) ^ 2)
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hΔb ω) 2
  have h := grid_freeze (ι := Site l) P ⟨k, hk⟩ Y hY G hGm hGi
  rw [hGe]
  filter_upwards [h] with ω e
  rw [e]
  have hfi : Integrable (f (Y ω)) (stdGauss (Site l)) :=
    Integrable.of_bound (hfy _).aestronglyMeasurable B
      (ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact hB _ _)
  have hf2 : Integrable (fun w => f (Y ω) w ^ 2) (stdGauss (Site l)) :=
    Integrable.of_bound ((hfy _).pow_const 2).aestronglyMeasurable (B ^ 2)
      (ae_of_all _ fun w => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hB _ _) 2)
  have hMy : ∫ w, f (Y ω) w ∂stdGauss (Site l) = M (Y ω) := by rw [hM]
  have hexp : ∫ w, G (Y ω) w ∂stdGauss (Site l) =
      (∫ w, f (Y ω) w ^ 2 ∂stdGauss (Site l)) - M (Y ω) ^ 2 := by
    have e1 : (fun w => G (Y ω) w) =
        fun w => (f (Y ω) w ^ 2 - 2 * M (Y ω) * f (Y ω) w) + M (Y ω) ^ 2 := by
      funext w
      rw [hG]
      ring
    have i1 : Integrable (fun w => f (Y ω) w ^ 2 - 2 * M (Y ω) * f (Y ω) w)
        (stdGauss (Site l)) := hf2.sub (hfi.const_mul _)
    rw [e1, integral_add i1 (integrable_const _), integral_sub hf2 (hfi.const_mul _),
      integral_const_mul, hMy, integral_const, probReal_univ, one_smul]
    ring
  rw [hexp]
  linarith [hc ω, sq_nonneg (M (Y ω))]

/-! ### The increments of one step -/

/-- Concavity of `√(F + 1)` and the bound of its change. -/
private theorem dirU_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    √(a + 1) - √(b + 1) ≤ (a - b) / (2 * √(b + 1)) ∧
      |√(a + 1) - √(b + 1)| * √(b + 1) ≤ |a - b| := by
  have hq : 0 < √(b + 1) := Real.sqrt_pos.2 (by linarith)
  have hp : 0 ≤ √(a + 1) := Real.sqrt_nonneg _
  have hp2 := Real.sq_sqrt (show 0 ≤ a + 1 by linarith)
  have hq2 := Real.sq_sqrt (show 0 ≤ b + 1 by linarith)
  constructor
  · rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (√(a + 1) - √(b + 1))]
  · have e : a - b = (√(a + 1) - √(b + 1)) * (√(a + 1) + √(b + 1)) := by
      linear_combination hq2 - hp2
    rw [e, abs_mul, abs_of_nonneg (show 0 ≤ √(a + 1) + √(b + 1) by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)

/-- A function cut to a set on which it is bounded is integrable. -/
private theorem dirU_int {Ω : Type*} [MeasurableSpace Ω] {γ : Measure Ω} [IsFiniteMeasure γ]
    {box : Set Ω} (hbox : MeasurableSet box) {g : Ω → ℝ} (hg : Measurable g) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ w ∈ box, |g w| ≤ M) : Integrable (box.indicator g) γ := by
  refine Integrable.of_bound (hg.indicator hbox).aestronglyMeasurable M (ae_of_all _ fun w => ?_)
  rw [Real.norm_eq_abs]
  by_cases hw : w ∈ box
  · rw [Set.indicator_of_mem hw]
    exact h w hw
  · rw [Set.indicator_of_notMem hw, abs_zero]
    exact hM

/-- The increments of `D = N²D_a` and of `√(F + 1)`, `F = N⁴B_a²`, over one step, §25.4
[sub:common-path-4]: sizes on the cut, means and second moments, from the moments of the step
(`r_A, b_A, r_F, b_F` are the rates). -/
private theorem dirU_step {Ω : Type*} [MeasurableSpace Ω] {γ : Measure Ω} [IsProbabilityMeasure γ]
    {box : Set Ω} (hbox : MeasurableSet box) {R F : Ω → ℝ}
    (hFm : Measurable F) (hFn : ∀ w, 0 ≤ F w) {R₀ F₀ rA bA rF bF δ V u N Cr α H : ℝ}
    (hF₀ : 0 ≤ F₀) (hR₀ : 0 ≤ R₀)
    (h1 : ∀ w ∈ box, |R w - R₀| ≤ V⁻¹ ∧ |F w - F₀| ≤ V⁻¹)
    (h2 : |(∫ w, box.indicator (fun w => R w - R₀) w ∂γ) - δ * rA| ≤ δ * V⁻¹)
    (h3 : |(∫ w, box.indicator (fun w => (R w - R₀) ^ 2) w ∂γ) - δ * bA| ≤ δ * V⁻¹)
    (h4 : |(∫ w, box.indicator (fun w => F w - F₀) w ∂γ) - δ * rF| ≤ δ * V⁻¹)
    (h5 : |(∫ w, box.indicator (fun w => (F w - F₀) ^ 2) w ∂γ) - δ * bF| ≤ δ * V⁻¹)
    (hA : |rA| ≤ Cr / √u * R₀) (hbA : bA ≤ Cr / u * F₀)
    (hrF : rF ≤ -(2 / 3 * F₀) + Cr * √F₀ * R₀) (hbF : bF ≤ Cr / u * F₀ ^ 2)
    (hδ : 0 ≤ δ) (hV : 0 < V) (hN : 1 ≤ N) (hNV : N ^ 8 * V⁻¹ ≤ 1 / u) (hu : 1 ≤ u)
    (hCr : 0 < Cr) (hα : 0 < α ∧ α ≤ 1 / 100) (hsm : Cr * (1 + α / 3) / √u + 1 / u ≤ α / 6)
    (hH : 1 ≤ H) (hD : |N ^ 2 * R₀ - 1| ≤ α / 3) (hG : √(N ^ 4 * F₀) ≤ H) :
    (∀ w ∈ box, |N ^ 2 * R w - N ^ 2 * R₀| ≤ 1 / u) ∧
    |∫ w, box.indicator (fun w => N ^ 2 * R w - N ^ 2 * R₀) w ∂γ| ≤ δ * (α / 6) ∧
    (∫ w, box.indicator (fun w => N ^ 2 * R w - N ^ 2 * R₀) w ^ 2 ∂γ) ≤
      δ * ((Cr + 1) * H ^ 2 / u) ∧
    ∀ c : ℝ, 0 ≤ c → c ^ 2 ≤ 2 →
      (∀ w ∈ box, |c * (√(N ^ 4 * F w + 1) - √(N ^ 4 * F₀ + 1))| ≤ 2 / u) ∧
      (∫ w, box.indicator (fun w => c * (√(N ^ 4 * F w + 1) - √(N ^ 4 * F₀ + 1))) w ∂γ) ≤
        c * (δ * (-(√(N ^ 4 * F₀ + 1) / 3) + (Cr + 2))) ∧
      (∫ w, box.indicator (fun w => c * (√(N ^ 4 * F w + 1) - √(N ^ 4 * F₀ + 1))) w ^ 2 ∂γ) ≤
        δ * (2 * (Cr + 1) * H ^ 2 / u) := by
  have hu0 : 0 < u := by linarith
  have hu1 : 1 / u ≤ 1 := by
    rw [div_le_one hu0]
    exact hu
  have hVi : 0 ≤ V⁻¹ := inv_nonneg.2 hV.le
  have hN0 : 0 ≤ N := zero_le_one.trans hN
  have hpow : ∀ k, k ≤ 8 → N ^ k * V⁻¹ ≤ 1 / u := fun k hk =>
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hN hk) hVi).trans hNV
  have hN2 : 0 ≤ N ^ 2 := by positivity
  have hN4 : 0 ≤ N ^ 4 := by positivity
  have hN8 : 0 ≤ N ^ 8 := by positivity
  have hGn : 0 ≤ N ^ 4 * F₀ := mul_nonneg hN4 hF₀
  have hGH : N ^ 4 * F₀ ≤ H ^ 2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hG 2
    rwa [Real.sq_sqrt hGn] at h
  have hH2 : 1 ≤ H ^ 2 := one_le_pow₀ hH
  have hD2 : N ^ 2 * R₀ ≤ 1 + α / 3 := by linarith [(abs_le.1 hD).2]
  have hDn : 0 ≤ N ^ 2 * R₀ := mul_nonneg hN2 hR₀
  have eR : ∀ w, N ^ 2 * R w - N ^ 2 * R₀ = N ^ 2 * (R w - R₀) := fun w => by ring
  have eF : ∀ w, N ^ 4 * F w - N ^ 4 * F₀ = N ^ 4 * (F w - F₀) := fun w => by ring
  have hΔR : ∀ w ∈ box, |N ^ 2 * R w - N ^ 2 * R₀| ≤ 1 / u := fun w hw => by
    rw [eR, abs_mul, abs_of_nonneg hN2]
    exact (mul_le_mul_of_nonneg_left (h1 w hw).1 hN2).trans (hpow 2 (by norm_num))
  have hΔF : ∀ w ∈ box, |N ^ 4 * F w - N ^ 4 * F₀| ≤ 1 / u := fun w hw => by
    rw [eF, abs_mul, abs_of_nonneg hN4]
    exact (mul_le_mul_of_nonneg_left (h1 w hw).2 hN4).trans (hpow 4 (by norm_num))
  -- the mean of `D`
  have iD : (∫ w, box.indicator (fun w => N ^ 2 * R w - N ^ 2 * R₀) w ∂γ) =
      N ^ 2 * ∫ w, box.indicator (fun w => R w - R₀) w ∂γ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    by_cases hw : w ∈ box <;> simp [hw, eR]
  have hmeanD : |∫ w, box.indicator (fun w => N ^ 2 * R w - N ^ 2 * R₀) w ∂γ| ≤ δ * (α / 6) := by
    rw [iD, abs_mul, abs_of_nonneg hN2]
    have k1 : |∫ w, box.indicator (fun w => R w - R₀) w ∂γ| ≤ δ * V⁻¹ + δ * |rA| := by
      have := abs_sub_abs_le_abs_sub (∫ w, box.indicator (fun w => R w - R₀) w ∂γ) (δ * rA)
      rw [abs_mul δ rA, abs_of_nonneg hδ] at this
      linarith
    have k2 : N ^ 2 * |rA| ≤ Cr * (1 + α / 3) / √u := by
      refine (mul_le_mul_of_nonneg_left hA hN2).trans ?_
      have e : N ^ 2 * (Cr / √u * R₀) = Cr * (N ^ 2 * R₀) / √u := by ring
      rw [e]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hD2 hCr.le) (Real.sqrt_nonneg _)
    have k3 := hpow 2 (by norm_num)
    refine (mul_le_mul_of_nonneg_left k1 hN2).trans ?_
    have e : N ^ 2 * (δ * V⁻¹ + δ * |rA|) = δ * (N ^ 2 * V⁻¹ + N ^ 2 * |rA|) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) hδ
  -- the second moment of `D`
  have iD2 : (∫ w, box.indicator (fun w => N ^ 2 * R w - N ^ 2 * R₀) w ^ 2 ∂γ) =
      N ^ 4 * ∫ w, box.indicator (fun w => (R w - R₀) ^ 2) w ∂γ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    by_cases hw : w ∈ box
    · simp only [Set.indicator_of_mem hw, eR]
      ring
    · simp [hw]
  have hsqD : (∫ w, box.indicator (fun w => N ^ 2 * R w - N ^ 2 * R₀) w ^ 2 ∂γ) ≤
      δ * ((Cr + 1) * H ^ 2 / u) := by
    rw [iD2]
    have k1 : (∫ w, box.indicator (fun w => (R w - R₀) ^ 2) w ∂γ) ≤
        δ * (Cr / u * F₀) + δ * V⁻¹ := by
      have := (abs_le.1 h3).2
      have := mul_le_mul_of_nonneg_left hbA hδ
      linarith
    refine (mul_le_mul_of_nonneg_left k1 hN4).trans ?_
    have e : N ^ 4 * (δ * (Cr / u * F₀) + δ * V⁻¹) =
        δ * (Cr * (N ^ 4 * F₀) / u + N ^ 4 * V⁻¹) := by ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ hδ
    have k2 : Cr * (N ^ 4 * F₀) / u ≤ Cr * H ^ 2 / u :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hGH hCr.le) hu0.le
    have k3 : N ^ 4 * V⁻¹ ≤ H ^ 2 / u :=
      (hpow 4 (by norm_num)).trans (div_le_div_of_nonneg_right hH2 hu0.le)
    have e' : (Cr + 1) * H ^ 2 / u = Cr * H ^ 2 / u + H ^ 2 / u := by ring
    linarith
  refine ⟨hΔR, hmeanD, hsqD, fun c hc hc2 => ?_⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = √(N ^ 4 * F₀ + 1) := ⟨_, rfl⟩
  have hq1 : 1 ≤ q := by
    rw [hq]
    exact Real.one_le_sqrt.2 (by linarith)
  have hq0 : 0 < q := by linarith
  have hq2 : q ^ 2 = N ^ 4 * F₀ + 1 := by
    rw [hq]
    exact Real.sq_sqrt (by linarith)
  have hc2' : c ≤ 2 := by nlinarith
  have hs : ∀ w, √(N ^ 4 * F w + 1) - q ≤ (N ^ 4 * F w - N ^ 4 * F₀) / (2 * q) ∧
      |√(N ^ 4 * F w + 1) - q| * q ≤ |N ^ 4 * F w - N ^ 4 * F₀| := fun w => by
    rw [hq]
    exact dirU_sqrt (mul_nonneg hN4 (hFn w)) hGn
  rw [← hq]
  have hbd : ∀ w ∈ box, |c * (√(N ^ 4 * F w + 1) - q)| ≤ 2 / u := fun w hw => by
    rw [abs_mul, abs_of_nonneg hc]
    have k1 : |√(N ^ 4 * F w + 1) - q| ≤ 1 / u :=
      (le_mul_of_one_le_right (abs_nonneg _) hq1).trans ((hs w).2.trans (hΔF w hw))
    have e : (2 : ℝ) / u = 2 * (1 / u) := by ring
    rw [e]
    exact mul_le_mul hc2' k1 (abs_nonneg _) (by norm_num)
  have hgm : Measurable fun w => c * (√(N ^ 4 * F w + 1) - q) :=
    ((Real.continuous_sqrt.measurable.comp ((hFm.const_mul _).add_const _)).sub_const _).const_mul _
  refine ⟨hbd, ?_, ?_⟩
  · have hi1 : Integrable (box.indicator fun w => c * (√(N ^ 4 * F w + 1) - q)) γ :=
      dirU_int hbox hgm (by positivity) hbd
    have hi2 : Integrable (box.indicator fun w => F w - F₀) γ :=
      dirU_int hbox (hFm.sub_const _) hVi fun w hw => (h1 w hw).2
    have hle : (∫ w, box.indicator (fun w => c * (√(N ^ 4 * F w + 1) - q)) w ∂γ) ≤
        c / (2 * q) * N ^ 4 * ∫ w, box.indicator (fun w => F w - F₀) w ∂γ := by
      rw [← integral_const_mul]
      refine integral_mono hi1 (hi2.const_mul _) fun w => ?_
      by_cases hw : w ∈ box
      · simp only [Set.indicator_of_mem hw]
        refine (mul_le_mul_of_nonneg_left (hs w).1 hc).trans_eq ?_
        rw [eF]
        ring
      · simp [hw]
    have k1 : (∫ w, box.indicator (fun w => F w - F₀) w ∂γ) ≤
        δ * (-(2 / 3 * F₀) + Cr * √F₀ * R₀) + δ * V⁻¹ := by
      have := (abs_le.1 h4).2
      have := mul_le_mul_of_nonneg_left hrF hδ
      linarith
    have hsqrt : √(N ^ 4 * F₀) = N ^ 2 * √F₀ := by
      rw [Real.sqrt_mul hN4, show N ^ 4 = (N ^ 2) ^ 2 by ring, Real.sqrt_sq hN2]
    have e : N ^ 4 * (δ * (-(2 / 3 * F₀) + Cr * √F₀ * R₀) + δ * V⁻¹) =
        δ * (-(2 / 3 * (N ^ 4 * F₀)) + Cr * √(N ^ 4 * F₀) * (N ^ 2 * R₀) + N ^ 4 * V⁻¹) := by
      rw [hsqrt]
      ring
    have k2 := mul_le_mul_of_nonneg_left k1 hN4
    rw [e] at k2
    have k3 : √(N ^ 4 * F₀) ≤ q := by
      rw [hq]
      exact Real.sqrt_le_sqrt (by linarith)
    have k4 : Cr * √(N ^ 4 * F₀) * (N ^ 2 * R₀) ≤ Cr * q * 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left k3 hCr.le) (by linarith [hα.2]) hDn
        (mul_nonneg hCr.le hq0.le)
    have k5 : -(2 / 3 * (N ^ 4 * F₀)) + Cr * √(N ^ 4 * F₀) * (N ^ 2 * R₀) + N ^ 4 * V⁻¹ ≤
        2 * q * (-(q / 3) + (Cr + 2)) := by
      have k6 := (hpow 4 (by norm_num)).trans hu1
      have e' : 2 * q * (-(q / 3) + (Cr + 2)) = -(2 / 3 * q ^ 2) + 2 * (Cr * q) + 4 * q := by ring
      rw [e', hq2]
      linarith
    refine hle.trans ?_
    have k7 : N ^ 4 * (∫ w, box.indicator (fun w => F w - F₀) w ∂γ) ≤
        δ * (2 * q * (-(q / 3) + (Cr + 2))) :=
      k2.trans (mul_le_mul_of_nonneg_left k5 hδ)
    have k8 := mul_le_mul_of_nonneg_left k7 (show 0 ≤ c / (2 * q) by positivity)
    have e1 : c / (2 * q) * (δ * (2 * q * (-(q / 3) + (Cr + 2)))) =
        c * (δ * (-(q / 3) + (Cr + 2))) := by
      field_simp
    have e2 : c / (2 * q) * N ^ 4 * ∫ w, box.indicator (fun w => F w - F₀) w ∂γ =
        c / (2 * q) * (N ^ 4 * ∫ w, box.indicator (fun w => F w - F₀) w ∂γ) := by ring
    rw [e2]
    exact k8.trans_eq e1
  · have hi1 : Integrable (fun w => box.indicator
        (fun w => c * (√(N ^ 4 * F w + 1) - q)) w ^ 2) γ := by
      have e : (fun w => box.indicator (fun w => c * (√(N ^ 4 * F w + 1) - q)) w ^ 2) =
          box.indicator fun w => (c * (√(N ^ 4 * F w + 1) - q)) ^ 2 := by
        funext w
        by_cases hw : w ∈ box <;> simp [hw]
      rw [e]
      exact dirU_int hbox (hgm.pow_const 2) (sq_nonneg (2 / u)) fun w hw => by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hbd w hw) 2
    have hi2 : Integrable (box.indicator fun w => (F w - F₀) ^ 2) γ :=
      dirU_int hbox ((hFm.sub_const _).pow_const 2) (sq_nonneg V⁻¹) fun w hw => by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (h1 w hw).2 2
    have hle : (∫ w, box.indicator (fun w => c * (√(N ^ 4 * F w + 1) - q)) w ^ 2 ∂γ) ≤
        c ^ 2 / q ^ 2 * N ^ 8 * ∫ w, box.indicator (fun w => (F w - F₀) ^ 2) w ∂γ := by
      rw [← integral_const_mul]
      refine integral_mono hi1 (hi2.const_mul _) fun w => ?_
      by_cases hw : w ∈ box
      · simp only [Set.indicator_of_mem hw]
        have k1 := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) hq0.le) (hs w).2 2
        rw [mul_pow, sq_abs, sq_abs, eF] at k1
        have k2 : (√(N ^ 4 * F w + 1) - q) ^ 2 ≤ (N ^ 4 * (F w - F₀)) ^ 2 / q ^ 2 := by
          rw [le_div_iff₀ (by positivity)]
          exact k1
        rw [mul_pow]
        refine (mul_le_mul_of_nonneg_left k2 (sq_nonneg c)).trans_eq ?_
        ring
      · simp [hw]
    have k1 : (∫ w, box.indicator (fun w => (F w - F₀) ^ 2) w ∂γ) ≤
        δ * (Cr / u * F₀ ^ 2) + δ * V⁻¹ := by
      have := (abs_le.1 h5).2
      have := mul_le_mul_of_nonneg_left hbF hδ
      linarith
    have e : N ^ 8 * (δ * (Cr / u * F₀ ^ 2) + δ * V⁻¹) =
        δ * (Cr * (N ^ 4 * F₀) ^ 2 / u + N ^ 8 * V⁻¹) := by ring
    have k2 := mul_le_mul_of_nonneg_left k1 hN8
    rw [e] at k2
    refine hle.trans ?_
    have e2 : c ^ 2 / q ^ 2 * N ^ 8 * ∫ w, box.indicator (fun w => (F w - F₀) ^ 2) w ∂γ =
        c ^ 2 / q ^ 2 * (N ^ 8 * ∫ w, box.indicator (fun w => (F w - F₀) ^ 2) w ∂γ) := by ring
    rw [e2]
    refine (mul_le_mul_of_nonneg_left k2 (by positivity)).trans ?_
    have k3 : (Cr * (N ^ 4 * F₀) ^ 2 / u + N ^ 8 * V⁻¹) / q ^ 2 ≤ (Cr + 1) * H ^ 2 / u := by
      rw [div_le_iff₀ (by positivity), hq2]
      have k4 : Cr * (N ^ 4 * F₀) ^ 2 / u ≤ Cr * H ^ 2 / u * (N ^ 4 * F₀ + 1) := by
        have k5 : (N ^ 4 * F₀) ^ 2 ≤ H ^ 2 * (N ^ 4 * F₀ + 1) := by
          rw [sq]
          exact mul_le_mul hGH (by linarith) hGn (sq_nonneg H)
        have e' : Cr * H ^ 2 / u * (N ^ 4 * F₀ + 1) = Cr * (H ^ 2 * (N ^ 4 * F₀ + 1)) / u := by
          ring
        rw [e']
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left k5 hCr.le) hu0.le
      have k6 : N ^ 8 * V⁻¹ ≤ H ^ 2 / u * (N ^ 4 * F₀ + 1) := by
        refine hNV.trans ((div_le_div_of_nonneg_right hH2 hu0.le).trans ?_)
        exact le_mul_of_one_le_right (by positivity) (by linarith)
      have e' : (Cr + 1) * H ^ 2 / u * (N ^ 4 * F₀ + 1) =
          Cr * H ^ 2 / u * (N ^ 4 * F₀ + 1) + H ^ 2 / u * (N ^ 4 * F₀ + 1) := by ring
      linarith
    have e3 : c ^ 2 / q ^ 2 * (δ * (Cr * (N ^ 4 * F₀) ^ 2 / u + N ^ 8 * V⁻¹)) =
        c ^ 2 * (δ * ((Cr * (N ^ 4 * F₀) ^ 2 / u + N ^ 8 * V⁻¹) / q ^ 2)) := by ring
    have e4 : δ * (2 * (Cr + 1) * H ^ 2 / u) = 2 * (δ * ((Cr + 1) * H ^ 2 / u)) := by ring
    rw [e3, e4]
    refine mul_le_mul hc2 (mul_le_mul_of_nonneg_left k3 hδ) (mul_nonneg hδ ?_) (by norm_num)
    exact div_nonneg (add_nonneg (div_nonneg (mul_nonneg hCr.le (sq_nonneg _)) hu0.le)
      (mul_nonneg hN8 hVi)) (sq_nonneg _)

/-! ### The path on one unit -/

/-- The path of one direction on a unit of time, §25.4 [sub:common-path-4]: `D` stays within `α/3`
of `1`, and `√F ≤ H` at all nodes and `√F ≤ .37H` at the end, by the variation of constants for
`√(F + 1)`. The terms `ζ, ζ'` are the martingale increments and `μ, μ'` the drifts. -/
private theorem dirU_path {K : ℕ} {s D F ζ μ ζ' μ' : ℕ → ℝ} {α H κ m : ℝ}
    (hs1 : s K - s 0 = 1) (hmono : ∀ j < K, s j < s (j + 1) ∧ s (j + 1) - s j ≤ m)
    (hm : m ≤ 1 / 10) (hD0 : D 0 = 1) (hF : ∀ j, 0 ≤ F j) (hF0 : √(F 0) ≤ 0.51 * H)
    (hα : 0 < α ∧ α ≤ 1 / 100) (hκ : 0 ≤ κ) (hH : 2 * κ + 1 ≤ 0.003 * H)
    (hstep : ∀ j < K, |D j - 1| ≤ α / 3 → √(F j) ≤ H →
      D (j + 1) - D j = ζ j + μ j ∧ |μ j| ≤ (s (j + 1) - s j) * (α / 6) ∧
      Real.exp ((s (j + 1) - s 0) / 3) * (√(F (j + 1) + 1) - √(F j + 1)) = ζ' j + μ' j ∧
      μ' j ≤ Real.exp ((s (j + 1) - s 0) / 3) *
        ((s (j + 1) - s j) * (-(√(F j + 1) / 3) + κ)))
    (hM : ∀ J ≤ K, |∑ i ∈ Finset.range J, ζ i| ≤ α / 6)
    (hM' : ∀ J ≤ K, |∑ i ∈ Finset.range J, ζ' i| ≤ H / 500) :
    (∀ J ≤ K, |D J - 1| ≤ α / 3 ∧ √(F J) ≤ H) ∧ √(F K) ≤ 0.37 * H := by
  have hH0 : 0 ≤ H := by linarith
  have hle : ∀ a b, a ≤ b → b ≤ K → s a ≤ s b := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ b _ ih =>
      exact fun hbK => (ih (by omega)).trans (hmono b (by omega)).1.le
  have ht : ∀ J ≤ K, 0 ≤ s J - s 0 ∧ s J - s 0 ≤ 1 := fun J hJ =>
    ⟨sub_nonneg.2 (hle 0 J (Nat.zero_le _) hJ), by linarith [hle J K hJ le_rfl]⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ → ℝ, B = fun j => √(F j + 1) := ⟨_, rfl⟩
  have hBn : ∀ j, 0 ≤ B j := fun j => by
    rw [hB]
    exact Real.sqrt_nonneg _
  have hFB : ∀ j, √(F j) ≤ B j := fun j => by
    rw [hB]
    exact Real.sqrt_le_sqrt (by linarith)
  have hB0 : B 0 ≤ 0.51 * H + 1 := by
    have h1 : B 0 ≤ √(F 0) + 1 := by
      rw [hB]
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      nlinarith [Real.sq_sqrt (hF 0), Real.sqrt_nonneg (F 0)]
    linarith
  -- the variation of constants up to a node whose predecessors are good
  have hvar : ∀ J ≤ K, (∀ i < J, |D i - 1| ≤ α / 3 ∧ √(F i) ≤ H) →
      B J ≤ Real.exp (-((s J - s 0) / 3)) * (B 0 + H / 500) +
        6 * κ * (1 - Real.exp (-((s J - s 0) / 3))) := by
    intro J hJ hgood
    obtain ⟨U, hU⟩ : ∃ U : ℕ → ℝ, U = fun j => Real.exp ((s j - s 0) / 3) * B j := ⟨_, rfl⟩
    obtain ⟨W, hW⟩ : ∃ W : ℕ → ℝ, W = fun j => Real.exp ((s j - s 0) / 3) := ⟨_, rfl⟩
    have h1 : ∀ i ∈ Finset.range J, U (i + 1) - U i ≤ 6 * κ * (W (i + 1) - W i) + ζ' i := by
      intro i hi
      have hiJ := Finset.mem_range.1 hi
      have hiK : i < K := lt_of_lt_of_le hiJ hJ
      obtain ⟨-, -, e1, e2⟩ := hstep i hiK (hgood i hiJ).1 (hgood i hiJ).2
      obtain ⟨hlt, hδm⟩ := hmono i hiK
      obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = s (i + 1) - s i := ⟨_, rfl⟩
      have hδ0 : 0 < δ := by rw [hδ]; linarith
      have hδ1 : δ ≤ 1 / 10 := by rw [hδ]; linarith
      have eW : W (i + 1) = W i * Real.exp (δ / 3) := by
        rw [hW, hδ]
        simp only
        rw [← Real.exp_add]
        ring_nf
      have hWp : 0 < W i := by rw [hW]; exact Real.exp_pos _
      have hWs : 0 < W (i + 1) := by rw [hW]; exact Real.exp_pos _
      have k1 : W (i + 1) * (1 - δ / 3) ≤ W i := by
        have k2 : 1 - δ / 3 ≤ Real.exp (-(δ / 3)) := by
          linarith [Real.add_one_le_exp (-(δ / 3))]
        refine (mul_le_mul_of_nonneg_left k2 hWs.le).trans_eq ?_
        rw [eW, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      have k3 : W (i + 1) * δ ≤ 6 * (W (i + 1) - W i) := by
        have k4 : Real.exp (δ / 3) ≤ 2 := by
          have : δ / 3 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
          exact (Real.exp_le_exp.2 this).trans_eq (Real.exp_log two_pos)
        have k5 := Real.add_one_le_exp (δ / 3)
        have k6 : W (i + 1) * δ ≤ W i * (2 * δ) := by
          rw [eW, mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right k4 hδ0.le) hWp.le
        have k7 : W i * (2 * δ) ≤ 6 * (W i * (Real.exp (δ / 3) - 1)) := by
          have := mul_le_mul_of_nonneg_left (show δ / 3 ≤ Real.exp (δ / 3) - 1 by linarith) hWp.le
          linarith
        have e3 : 6 * (W (i + 1) - W i) = 6 * (W i * (Real.exp (δ / 3) - 1)) := by
          rw [eW]
          ring
        linarith
      have e1' : W (i + 1) * (B (i + 1) - B i) = ζ' i + μ' i := by
        rw [hW, hB]
        exact e1
      have e2' : μ' i ≤ W (i + 1) * (δ * (-(B i / 3) + κ)) := by
        rw [hW, hB, hδ]
        exact e2
      have eU1 : U (i + 1) = W (i + 1) * B (i + 1) := by rw [hU, hW]
      have eU0 : U i = W i * B i := by rw [hU, hW]
      have k8 := mul_le_mul_of_nonneg_right k1 (hBn i)
      have k9 := mul_le_mul_of_nonneg_left k3 hκ
      have e4 : W (i + 1) * (δ * (-(B i / 3) + κ)) =
          W (i + 1) * (1 - δ / 3) * B i - W (i + 1) * B i + κ * (W (i + 1) * δ) := by ring
      have e5 : 6 * κ * (W (i + 1) - W i) = κ * (6 * (W (i + 1) - W i)) := by ring
      rw [eU1, eU0, e5]
      rw [e4] at e2'
      linarith
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_range_sub U, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_range_sub W] at h2
    have eU : U J = Real.exp ((s J - s 0) / 3) * B J := by rw [hU]
    have eU0 : U 0 = B 0 := by
      rw [hU]
      simp only [sub_self, zero_div, Real.exp_zero, one_mul]
    have eWJ : W J = Real.exp ((s J - s 0) / 3) := by rw [hW]
    have eW0 : W 0 = 1 := by
      rw [hW]
      simp only [sub_self, zero_div, Real.exp_zero]
    rw [eU, eU0, eWJ, eW0] at h2
    have h3 := (abs_le.1 (hM' J hJ)).2
    obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (s J - s 0) / 3 := ⟨_, rfl⟩
    rw [← ha] at h2 ⊢
    have h4 : Real.exp a * B J ≤ Real.exp a * (Real.exp (-a) * (B 0 + H / 500) +
        6 * κ * (1 - Real.exp (-a))) := by
      have e6 : Real.exp a * Real.exp (-a) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have e7 : Real.exp a * (Real.exp (-a) * (B 0 + H / 500) + 6 * κ * (1 - Real.exp (-a))) =
          Real.exp a * Real.exp (-a) * (B 0 + H / 500) +
            6 * κ * (Real.exp a - Real.exp a * Real.exp (-a)) := by ring
      rw [e7, e6, one_mul]
      linarith
    exact le_of_mul_le_mul_left h4 (Real.exp_pos a)
  -- the nodes are good
  have hall : ∀ J ≤ K, |D J - 1| ≤ α / 3 ∧ √(F J) ≤ H := by
    intro J
    induction J using Nat.strong_induction_on with
    | _ J ih =>
    intro hJ
    have hgood : ∀ i < J, |D i - 1| ≤ α / 3 ∧ √(F i) ≤ H := fun i hi => ih i hi (by omega)
    constructor
    · have h1 : ∀ i ∈ Finset.range J, D (i + 1) - D i = ζ i + μ i := fun i hi =>
        (hstep i (lt_of_lt_of_le (Finset.mem_range.1 hi) hJ) (hgood i (Finset.mem_range.1 hi)).1
          (hgood i (Finset.mem_range.1 hi)).2).1
      have h2 := Finset.sum_congr rfl h1
      rw [Finset.sum_range_sub D, Finset.sum_add_distrib, hD0] at h2
      have h3 : |∑ i ∈ Finset.range J, μ i| ≤ α / 6 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have h4 : ∀ i ∈ Finset.range J, |μ i| ≤ (s (i + 1) - s i) * (α / 6) := fun i hi =>
          (hstep i (lt_of_lt_of_le (Finset.mem_range.1 hi) hJ) (hgood i (Finset.mem_range.1 hi)).1
            (hgood i (Finset.mem_range.1 hi)).2).2.1
        refine (Finset.sum_le_sum h4).trans ?_
        rw [← Finset.sum_mul, Finset.sum_range_sub s]
        exact mul_le_of_le_one_left (by linarith [hα.1]) (ht J hJ).2
      rw [h2]
      refine (abs_add_le _ _).trans ?_
      linarith [hM J hJ]
    · have h1 := hvar J hJ hgood
      have h2 : Real.exp (-((s J - s 0) / 3)) ≤ 1 :=
        Real.exp_le_one_iff.2 (by linarith [(ht J hJ).1])
      have h3 : 1 - Real.exp (-((s J - s 0) / 3)) ≤ 1 / 3 := by
        linarith [Real.add_one_le_exp (-((s J - s 0) / 3)), (ht J hJ).2]
      have h4 := mul_le_of_le_one_left (show 0 ≤ B 0 + H / 500 by linarith [hBn 0]) h2
      have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 6 * κ by linarith)
      linarith [hFB J]
  refine ⟨hall, ?_⟩
  have h1 := hvar K le_rfl fun i hi => hall i hi.le
  rw [hs1] at h1
  have h2 : Real.exp (-(1 / 3)) ≤ 0.7166 := by
    have h3 := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 / 3 by norm_num) 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h3
    norm_num at h3
    rw [Real.exp_neg]
    refine (inv_anti₀ (by norm_num) h3).trans ?_
    norm_num
  have h3 : 1 - Real.exp (-(1 / 3)) ≤ 1 / 3 := by
    linarith [Real.add_one_le_exp (-(1 / 3 : ℝ))]
  have h4 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ B 0 + H / 500 by linarith [hBn 0])
  have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 6 * κ by linarith)
  linarith [hFB K]

/-! ### Thresholds -/

/-- The thresholds on `u`. -/
private theorem dirU_thresh (u₀ c₁ P a b : ℝ) (hc₁ : 0 < c₁) (hb : 0 < b) :
    ∃ U : ℝ, ∀ u, U ≤ u → u₀ ≤ u ∧ 100 ≤ u ∧ 2 ≤ Real.log u ∧ 3 ≤ c₁ * (1 + Real.log u) ∧
      (1 + Real.log u) ^ P ≤ u ∧ a / √u + 1 / u ≤ b := by
  have h1 : Filter.Tendsto (fun y : ℝ => P * (Real.log y / y) + 1 / y) Filter.atTop (nhds 0) := by
    have h2 : Filter.Tendsto (fun y : ℝ => Real.log y / y) Filter.atTop (nhds 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have h3 : Filter.Tendsto (fun y : ℝ => 1 / y) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Filter.tendsto_id
    simpa using (h2.const_mul P).add h3
  have h4 : Filter.Tendsto (fun x : ℝ => 1 + Real.log x) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_left _ 1 Real.tendsto_log_atTop
  have h5 := h4.eventually ((h1.eventually (eventually_le_nhds one_pos)).and
    (Filter.eventually_ge_atTop (max 3 (3 / c₁))))
  have h6 : Filter.Tendsto (fun x : ℝ => a / √x + 1 / x) Filter.atTop (nhds 0) := by
    have h7 : Filter.Tendsto (fun x : ℝ => a / √x) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
    have h8 : Filter.Tendsto (fun x : ℝ => 1 / x) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Filter.tendsto_id
    simpa using h7.add h8
  have hall := h5.and ((h6.eventually (eventually_le_nhds hb)).and
    ((Filter.eventually_ge_atTop u₀).and (Filter.eventually_ge_atTop (100 : ℝ))))
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.1 hall
  refine ⟨U, fun u hu => ?_⟩
  obtain ⟨⟨e1, e2⟩, e3, e4, e5⟩ := hU u hu
  have hu0 : 0 < u := by linarith
  have hy3 : 3 ≤ 1 + Real.log u := (le_max_left _ _).trans e2
  have hyc : 3 / c₁ ≤ 1 + Real.log u := (le_max_right _ _).trans e2
  have hy0 : 0 < 1 + Real.log u := by linarith
  refine ⟨e4, e5, by linarith, ?_, ?_, e3⟩
  · rw [div_le_iff₀ hc₁] at hyc
    linarith
  · have h9 : P * Real.log (1 + Real.log u) + 1 ≤ 1 + Real.log u := by
      have h10 := mul_le_mul_of_nonneg_right e1 hy0.le
      have e6 : (P * (Real.log (1 + Real.log u) / (1 + Real.log u)) + 1 / (1 + Real.log u)) *
          (1 + Real.log u) = P * Real.log (1 + Real.log u) + 1 := by
        field_simp
      rw [e6, one_mul] at h10
      exact h10
    rw [Real.rpow_def_of_pos hy0]
    conv_rhs => rw [← Real.exp_log hu0]
    exact Real.exp_le_exp.2 (by linarith)

/-- The sum of the failure probabilities. -/
private theorem dirU_expo {u L c₁ C₁ : ℝ} (hu0 : 0 < u) (hL : 2 ≤ L) (hC₁ : 0 < C₁)
    (hc : 3 ≤ c₁ * (1 + L)) (hz : (1 + L) ^ (2 * C₁ + 1) ≤ u) :
    Real.exp (-u) + 4 * Real.exp (-(c₁ * u / (1 + L) ^ (2 * C₁))) ≤
      Real.exp (-(u / (1 + L) ^ (2 * C₁ + 1))) := by
  have hy : 0 < 1 + L := by linarith
  have hQ : 0 < (1 + L) ^ (2 * C₁) := Real.rpow_pos_of_pos hy _
  have hP : (1 + L) ^ (2 * C₁ + 1) = (1 + L) ^ (2 * C₁) * (1 + L) := by
    rw [Real.rpow_add hy, Real.rpow_one]
  have hP0 : 0 < (1 + L) ^ (2 * C₁ + 1) := Real.rpow_pos_of_pos hy _
  have hP3 : 3 ≤ (1 + L) ^ (2 * C₁ + 1) := by
    have h1 := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 1 + L by linarith)
      (show (1 : ℝ) ≤ 2 * C₁ + 1 by linarith)
    rw [Real.rpow_one] at h1
    linarith
  obtain ⟨z, hzd⟩ : ∃ z : ℝ, z = u / (1 + L) ^ (2 * C₁ + 1) := ⟨_, rfl⟩
  have hz1 : 1 ≤ z := by
    rw [hzd, one_le_div hP0]
    exact hz
  have huz : u = (1 + L) ^ (2 * C₁ + 1) * z := by
    rw [hzd]
    field_simp
  have h3 : 3 * z ≤ u := by
    have := mul_le_mul_of_nonneg_right hP3 (show 0 ≤ z by linarith)
    linarith
  have h4 : 3 * z ≤ c₁ * u / (1 + L) ^ (2 * C₁) := by
    have e : c₁ * u / (1 + L) ^ (2 * C₁) = c₁ * (1 + L) * z := by
      rw [huz, hP]
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right hc (by linarith)
  have h5 : Real.exp (-u) ≤ Real.exp (-(3 * z)) := Real.exp_le_exp.2 (by linarith)
  have h6 : Real.exp (-(c₁ * u / (1 + L) ^ (2 * C₁))) ≤ Real.exp (-(3 * z)) :=
    Real.exp_le_exp.2 (by linarith)
  have h7 : 5 * Real.exp (-(2 * z)) ≤ 1 := by
    have h8 : Real.exp (-(2 * z)) ≤ Real.exp (-2) := Real.exp_le_exp.2 (by linarith)
    have h9 : Real.exp (-2) ≤ 1 / 5 := by
      have h10 : (5 : ℝ) ≤ Real.exp 2 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith [Real.exp_one_gt_d9]
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) h10
    linarith
  have h11 : Real.exp (-(3 * z)) = Real.exp (-(2 * z)) * Real.exp (-z) := by
    rw [← Real.exp_add]
    ring_nf
  have h12 := mul_le_mul_of_nonneg_right h7 (Real.exp_pos (-z)).le
  rw [← hzd]
  linarith

/-! ### One unit of time -/

/-- One direction on a unit interval, §25.4 [sub:common-path-4], with `D_a = 1` at the start: if
`B_a ≤ .51H` at the start, then `|D_a − 1| ≤ α/3` and `B_a ≤ H` at all nodes and `B_a ≤ .37H` at the
end, except for a joint failure `exp(−u/(1 + log u)^C)`. The direction may depend on the past. -/
theorem dir_unit (p : GoodPar) (hp : 0 ∈ p.low) (hq : 0 ≤ p.q ∧ p.q < 1) (hk : 5 ≤ p.k)
    (κ C₁ α : ℝ) (hC₁ : 0 < C₁)
    (hα : 0 < α ∧ α ≤ 1 / 100) : ∃ C Ag ε H₀ : ℝ, 0 < C ∧ 0 < ε ∧ 1 ≤ H₀ ∧
    ∀ (l n : ℕ) [NeZero l] (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (u h E T e b H : ℝ) (m₀ : ℂ)
      (g : GridNodes n) (n₀ k₀ k₁ : ℕ)
      (H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ)
      (v : GridSpace (Site l) n Ωs → Site l → ℝ),
      NatScale ε l u h E T → g.MeshCond ((l : ℝ) ^ 2) Ag → n₀ ≤ k₀ → k₀ ≤ k₁ → k₁ ≤ n →
      physTime g h k₁ ≤ T → 0 ≤ physTime g h k₀ →
      physTime g h k₁ - physTime g h k₀ = 1 → StartOp κ k₀ H0 →
      Measurable[gridPast k₀] v → b ≤ T → H₀ ≤ H → H ≤ (1 + Real.log u) ^ C₁ →
      let d := fun ω j => nodeSt g u E n₀ (H0 ω) j ω
      JointFailureBound (gridMeasure P) (gridPast k₀)
        {ω | Rq (d ω k₀) (realVec (v ω)) = 1 ∧ ∑ x, v ω x ^ 2 ≤ u * Real.exp T ∧
          Real.sqrt (Fq (d ω k₀) (realVec (v ω))) ≤ 0.51 * H ∧
          GoodOn p m₀ e b g u E n₀ (H0 ω) k₀ k₁ ω ∧
          ¬ ((∀ j, k₀ ≤ j → j ≤ k₁ → |Rq (d ω j) (realVec (v ω)) - 1| ≤ α / 3 ∧
              Real.sqrt (Fq (d ω j) (realVec (v ω))) ≤ H) ∧
            Real.sqrt (Fq (d ω k₁) (realVec (v ω))) ≤ 0.37 * H)}
        (Real.exp (-(u / (1 + Real.log u) ^ C))) := by
  obtain ⟨Cr, u₀, hCr, hR⟩ := dirRate_good p hp hq hk
  obtain ⟨Am, εm, hεm, hM⟩ := dirMove_good p hp hq hk κ
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ,
      c₁ = min (α ^ 2 / (144 * (Cr + 1))) (1 / (2000000 * (Cr + 1))) := ⟨_, rfl⟩
  have hc₁0 : 0 < c₁ := by
    have := hα.1
    rw [hc₁]
    exact lt_min (by positivity) (by positivity)
  obtain ⟨U, hU⟩ := dirU_thresh u₀ c₁ (2 * C₁ + 1) (Cr * (1 + α / 3)) (α / 6) hc₁0
    (by linarith [hα.1])
  have hU1 : 0 < max U 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hε0 : 0 < min (min εm (1 / 8)) (max U 1)⁻¹ :=
    lt_min (lt_min hεm (by norm_num)) (inv_pos.2 hU1)
  refine ⟨2 * C₁ + 1, max Am 100, min (min εm (1 / 8)) (max U 1)⁻¹, 2000 * (1 + Cr),
    by linarith, hε0, by linarith, ?_⟩
  intro l n _ Ωs _ P _ u h E T e b H m₀ g n₀ k₀ k₁ H0 v hN hmesh hn hk01 hk1n hT hk0 hlen
    hstart hv hbT hHH hHL d Ev hEv
  have hεm' : min (min εm (1 / 8)) (max U 1)⁻¹ ≤ εm := (min_le_left _ _).trans (min_le_left _ _)
  have hε8 : min (min εm (1 / 8)) (max U 1)⁻¹ ≤ 1 / 8 :=
    (min_le_left _ _).trans (min_le_right _ _)
  have huU : max U 1 ≤ u := by
    refine le_trans ?_ hN.large
    rw [one_div, le_inv_comm₀ hU1 hε0]
    exact min_le_right _ _
  obtain ⟨hu₀, hu100, hlog2, hc3, hpow, hsm⟩ := hU u ((le_max_left _ _).trans huU)
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hγ : 0 < 1 / u := one_div_pos.2 hu0
  have hlog0 : 0 ≤ Real.log u := by linarith
  have hT0 : 0 ≤ T := (mul_nonneg_iff_of_pos_left hε0).1 (hlog0.trans hN.log_small)
  have hlogT : 8 * Real.log u ≤ T := by
    have h1 := hN.log_small.trans (mul_le_mul_of_nonneg_right hε8 hT0)
    linarith
  have huT : u ≤ Real.exp (T / 8) := (Real.log_le_iff_le_exp hu0).1 (by linarith)
  have hN' : NatScale εm l u h E T := hN.mono hε0 hεm' hT0
  have hh0 : 0 < h := hN.base.mesh.1
  have hh1 : h ≤ 1 := hN.base.mesh.2
  have hlogh : Real.log h ≤ 0 := Real.log_nonpos hh0.le hh1
  obtain ⟨V, hVd⟩ : ∃ V : ℝ, V = (l : ℝ) ^ 2 := ⟨_, rfl⟩
  have h8V : Real.exp (8 * T) ≤ V := by
    have h2 : Real.exp (4 * T) ≤ (l : ℝ) :=
      hN.side.1.trans (mul_le_of_le_one_left l.cast_nonneg hh1)
    have h3 := pow_le_pow_left₀ (Real.exp_pos _).le h2 2
    rw [← Real.exp_natCast_mul, ← hVd] at h3
    refine le_of_eq_of_le ?_ h3
    congr 1
    push_cast
    ring
  have huV : u ≤ V := huT.trans ((Real.exp_le_exp.2 (by linarith)).trans h8V)
  have hV100 : 100 ≤ V := hu100.trans huV
  have hV0 : 0 < V := by linarith
  have hV1 : 1 ≤ V := by linarith
  -- the normalized direction
  obtain ⟨N, hNd⟩ : ∃ N : ℝ, N = √(u * Real.exp T) := ⟨_, rfl⟩
  have huE : 1 ≤ u * Real.exp T := one_le_mul_of_one_le_of_one_le hu1 (Real.one_le_exp hT0)
  have hN1 : 1 ≤ N := by
    rw [hNd]
    exact Real.one_le_sqrt.2 huE
  have hN0 : 0 < N := by linarith
  have hN2 : N ^ 2 = u * Real.exp T := by
    rw [hNd]
    exact Real.sq_sqrt (by linarith)
  have hNV : N ^ 8 * V⁻¹ ≤ 1 / u := by
    have h1 : N ^ 8 ≤ Real.exp (9 / 2 * T) := by
      have h2 : u ^ 4 ≤ Real.exp (T / 2) := by
        refine (pow_le_pow_left₀ hu0.le huT 4).trans_eq ?_
        rw [← Real.exp_natCast_mul]
        congr 1
        push_cast
        ring
      have e : N ^ 8 = u ^ 4 * Real.exp (4 * T) := by
        rw [show N ^ 8 = (N ^ 2) ^ 4 by ring, hN2, mul_pow, ← Real.exp_natCast_mul]
        norm_num
      rw [e, show 9 / 2 * T = T / 2 + 4 * T by ring, Real.exp_add]
      exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    have h3 : V⁻¹ ≤ Real.exp (-(8 * T)) := by
      rw [Real.exp_neg]
      exact inv_anti₀ (Real.exp_pos _) h8V
    refine (mul_le_mul h1 h3 (inv_nonneg.2 hV0.le) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, one_div, ← Real.exp_log hu0, ← Real.exp_neg]
    exact Real.exp_le_exp.2 (by linarith)
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : GridSpace (Site l) n Ωs → Site l → ℝ,
      v₀ = fun ω => if ∑ x, v ω x ^ 2 ≤ u * Real.exp T then N⁻¹ • v ω else 0 := ⟨_, rfl⟩
  have hv₀m : Measurable[gridPast k₀] v₀ := by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k₀
    rw [hv₀]
    have h1 : Measurable fun ω => N⁻¹ • v ω := by exact hv.const_smul (N⁻¹ : ℝ)
    refine Measurable.ite ?_ h1 measurable_const
    exact measurableSet_le (Finset.measurable_sum _ fun x _ =>
      ((measurable_pi_apply x).comp hv).pow_const 2) measurable_const
  have hv₀1 : ∀ ω, ∑ x, v₀ ω x ^ 2 ≤ 1 := by
    intro ω
    simp only [hv₀]
    split_ifs with hc
    · have e : ∑ x, (N⁻¹ • v ω) x ^ 2 = (N ^ 2)⁻¹ * ∑ x, v ω x ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow]
      rw [e, inv_mul_le_iff₀ (by positivity), mul_one, hN2]
      exact hc
    · simp
  -- the nodes
  have hstart1 : Measurable[gridPast k₀] H0 := hstart.1
  have hreal : ∀ ω, RealSym (H0 ω) := fun ω => (hstart.2 ω).1
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = k₁ - k₀ := ⟨_, rfl⟩
  have hKk : k₀ + K = k₁ := by omega
  obtain ⟨s, hs⟩ : ∃ s : ℕ → ℝ, s = fun j => gridTime g (k₀ + j) := ⟨_, rfl⟩
  have htm : Monotone fun k => gridTime g k := fun a b hab =>
    g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n hab))
  have hs0 : -(2 * Real.log h) ≤ s 0 := by
    have : 0 ≤ gridTime g k₀ + 2 * Real.log h := hk0
    simp only [hs, Nat.add_zero]
    linarith
  have hsnn : ∀ j, 0 ≤ s j := fun j => by
    have h1 : s 0 ≤ s j := by
      simp only [hs]
      exact htm (by omega)
    linarith
  have hsK : s K - s 0 = 1 := by
    simp only [hs, hKk, Nat.add_zero]
    unfold physTime at hlen
    linarith
  have hsT : ∀ j < K, s (j + 1) ≤ T - 2 * Real.log h := fun j hj => by
    have h1 : gridTime g (k₀ + (j + 1)) ≤ gridTime g k₁ := htm (by omega)
    have h2 : gridTime g k₁ + 2 * Real.log h ≤ T := hT
    simp only [hs]
    linarith
  have hsucc : ∀ j < K, s j < s (j + 1) ∧ s (j + 1) - s j ≤ g.mesh := by
    intro j hj
    have hjn : k₀ + j < n := by omega
    have e1 : s j = g.time (Fin.castSucc ⟨k₀ + j, hjn⟩) := by
      simp only [hs, gridTime]
      congr 1
      exact Fin.ext (min_eq_left hjn.le)
    have e2 : s (j + 1) = g.time (Fin.succ ⟨k₀ + j, hjn⟩) := by
      simp only [hs, gridTime]
      congr 1
      exact Fin.ext (min_eq_left (show k₀ + (j + 1) ≤ n by omega))
    rw [e1, e2]
    exact ⟨g.strictMono Fin.castSucc_lt_succ,
      le_ciSup (Set.finite_range fun k : Fin n => g.time k.succ - g.time k.castSucc).bddAbove
        (⟨k₀ + j, hjn⟩ : Fin n)⟩
  have hmeshV : ∀ a : ℝ, a ≤ max Am 100 → g.mesh ≤ V ^ (-a) := fun a ha => by
    refine le_trans hmesh ?_
    rw [← hVd]
    exact Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
  have hmesh10 : g.mesh ≤ 1 / 10 := by
    refine (hmeshV 100 (le_max_right _ _)).trans ?_
    have h1 : V ^ (-(100 : ℝ)) ≤ V ^ (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hV1 (by norm_num)
    rw [Real.rpow_neg_one] at h1
    refine h1.trans ?_
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by linarith)
  -- the step variances and the cuts
  obtain ⟨vv, hvv⟩ : ∃ vv : ℕ → ℝ,
      vv = fun j => remVar (1 / u) (s j) - remVar (1 / u) (s (j + 1)) := ⟨_, rfl⟩
  have hvvb : ∀ j < K, 0 < vv j ∧ vv j ≤ s (j + 1) - s j := fun j hj => by
    rw [hvv]
    exact dirU_var hu1 (hsnn j) (hsucc j hj).1
  obtain ⟨box, hbox⟩ : ∃ box : ℕ → Set (Site l → ℝ),
      box = fun j => gaussFreezeSet (vv j ^ (-(1 / 12) : ℝ)) := ⟨_, rfl⟩
  have hboxm : ∀ j, MeasurableSet (box j) := fun j => by
    rw [hbox]
    exact dirU_box _
  -- the values at the nodes
  obtain ⟨Z, hZ⟩ : ∃ Z : ℕ → GridSpace (Site l) n Ωs → Site l → ℝ,
      Z = fun j ω => nativeX g (1 / u) n₀ (k₀ + j) ω := ⟨_, rfl⟩
  have hZm : ∀ j, Measurable[gridPast (k₀ + j)] (Z j) := fun j => by
    rw [hZ]
    exact dirU_ptm g u (by omega)
  obtain ⟨st, hst⟩ : ∃ st : ℕ → GridSpace (Site l) n Ωs → RespData l,
      st = fun j ω => stateData' (H0 ω) E (1 / u) (Z j ω, s j) := ⟨_, rfl⟩
  have hstd : ∀ j ω, d ω (k₀ + j) = st j ω := fun j ω => by
    rw [hst, hZ, hs]
    rfl
  obtain ⟨D, hD⟩ : ∃ D : ℕ → GridSpace (Site l) n Ωs → ℝ,
      D = fun j ω => N ^ 2 * Rq (st j ω) (realVec (v₀ ω)) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℕ → GridSpace (Site l) n Ωs → ℝ,
      F = fun j ω => N ^ 4 * Fq (st j ω) (realVec (v₀ ω)) := ⟨_, rfl⟩
  have hDFm : ∀ j, (Measurable[gridPast (k₀ + j)] (D j)) ∧
      Measurable[gridPast (k₀ + j)] (F j) := by
    intro j
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k₀ + j)
    have h1 := dirU_meas (E := E) hγ (H := H0)
      (hstart1.mono (gridPast_mono (Nat.le_add_right _ _)) le_rfl) hreal
      (p := fun ω => (Z j ω, s j)) ((hZm j).prodMk measurable_const) (v := v₀)
      (hv₀m.mono (gridPast_mono (Nat.le_add_right _ _)) le_rfl)
    rw [hD, hF, hst]
    exact ⟨h1.1.const_mul _, h1.2.const_mul _⟩
  obtain ⟨G, hG⟩ : ∃ G : ℕ → Set (GridSpace (Site l) n Ωs), G = fun j =>
      {ω | (nodePt g u n₀ (k₀ + j) ω ∈ rootDomain' (H0 ω) E (1 / u) ∧
          StateGood p m₀ e b (nodeSt g u E n₀ (H0 ω) (k₀ + j) ω)) ∧
        |D j ω - 1| ≤ α / 3 ∧ √(F j ω) ≤ H} := ⟨_, rfl⟩
  have hGm : ∀ j, MeasurableSet[gridPast (k₀ + j)] (G j) := by
    intro j
    have h1 := stateGood_meas g hu0 E e b p m₀ (n₀ := n₀) (k₀ := k₀) (k := k₀ + j) (H := H0)
      (by omega) (Nat.le_add_right _ _) hstart1 hreal
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k₀ + j)
    have h2 : MeasurableSet {ω | |D j ω - 1| ≤ α / 3} :=
      measurableSet_le (continuous_abs.measurable.comp ((hDFm j).1.sub_const 1)) measurable_const
    have h3 : MeasurableSet {ω | √(F j ω) ≤ H} :=
      measurableSet_le (Real.continuous_sqrt.measurable.comp (hDFm j).2) measurable_const
    rw [hG]
    exact h1.inter (h2.inter h3)
  -- the frozen data and the increments
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → GridSpace (Site l) n Ωs →
      {M : Matrix (Site l) (Site l) ℂ // RealSym M} × ((Site l → ℝ) × (Site l → ℝ)) × ℝ,
      Y = fun j ω => (⟨H0 ω, hreal ω⟩, (Z j ω, v₀ ω), (G j).indicator (fun _ => (1 : ℝ)) ω) :=
    ⟨_, rfl⟩
  have hYm : ∀ j, Measurable[gridPast (k₀ + j)] (Y j) := by
    intro j
    have h1 := hGm j
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k₀ + j)
    rw [hY]
    exact ((hstart1.mono (gridPast_mono (Nat.le_add_right _ _)) le_rfl).subtype_mk).prodMk
      (((hZm j).prodMk (hv₀m.mono (gridPast_mono (Nat.le_add_right _ _)) le_rfl)).prodMk
        (measurable_const.indicator h1))
  obtain ⟨R1, hR1⟩ : ∃ R1 : ℕ → {M : Matrix (Site l) (Site l) ℂ // RealSym M} ×
      ((Site l → ℝ) × (Site l → ℝ)) × ℝ → (Site l → ℝ) → ℝ,
      R1 = fun j y w => Rq (stateData' y.1.val E (1 / u) (y.2.1.1 + √(vv j) • w, s (j + 1)))
        (realVec y.2.1.2) := ⟨_, rfl⟩
  obtain ⟨F1, hF1⟩ : ∃ F1 : ℕ → {M : Matrix (Site l) (Site l) ℂ // RealSym M} ×
      ((Site l → ℝ) × (Site l → ℝ)) × ℝ → (Site l → ℝ) → ℝ,
      F1 = fun j y w => Fq (stateData' y.1.val E (1 / u) (y.2.1.1 + √(vv j) • w, s (j + 1)))
        (realVec y.2.1.2) := ⟨_, rfl⟩
  obtain ⟨R0, hR0⟩ : ∃ R0 : ℕ → {M : Matrix (Site l) (Site l) ℂ // RealSym M} ×
      ((Site l → ℝ) × (Site l → ℝ)) × ℝ → ℝ,
      R0 = fun j y => Rq (stateData' y.1.val E (1 / u) (y.2.1.1, s j)) (realVec y.2.1.2) :=
    ⟨_, rfl⟩
  obtain ⟨F0, hF0⟩ : ∃ F0 : ℕ → {M : Matrix (Site l) (Site l) ℂ // RealSym M} ×
      ((Site l → ℝ) × (Site l → ℝ)) × ℝ → ℝ,
      F0 = fun j y => Fq (stateData' y.1.val E (1 / u) (y.2.1.1, s j)) (realVec y.2.1.2) :=
    ⟨_, rfl⟩
  have hHm : Measurable fun q : ({M : Matrix (Site l) (Site l) ℂ // RealSym M} ×
      ((Site l → ℝ) × (Site l → ℝ)) × ℝ) × (Site l → ℝ) => q.1.1.val :=
    measurable_subtypeVal.comp (measurable_fst.comp measurable_fst)
  have hξm : Measurable fun q : ({M : Matrix (Site l) (Site l) ℂ // RealSym M} ×
      ((Site l → ℝ) × (Site l → ℝ)) × ℝ) × (Site l → ℝ) => q.1.2.1.2 :=
    measurable_snd.comp (measurable_fst.comp (measurable_snd.comp measurable_fst))
  have hzm : Measurable fun q : ({M : Matrix (Site l) (Site l) ℂ // RealSym M} ×
      ((Site l → ℝ) × (Site l → ℝ)) × ℝ) × (Site l → ℝ) => q.1.2.1.1 :=
    measurable_fst.comp (measurable_fst.comp (measurable_snd.comp measurable_fst))
  have hm1 : ∀ j, (Measurable (Function.uncurry (R1 j))) ∧
      Measurable (Function.uncurry (F1 j)) := by
    intro j
    have h2 : Measurable fun q : ({M : Matrix (Site l) (Site l) ℂ // RealSym M} ×
        ((Site l → ℝ) × (Site l → ℝ)) × ℝ) × (Site l → ℝ) => √(vv j) • q.2 := by
      exact measurable_snd.const_smul (√(vv j) : ℝ)
    have h1 := dirU_meas (E := E) hγ hHm (fun q => q.1.1.property)
      (p := fun q => (q.1.2.1.1 + √(vv j) • q.2, s (j + 1)))
      ((hzm.add h2).prodMk measurable_const) hξm
    rw [hR1, hF1]
    exact h1
  have hm0 : ∀ j, (Measurable fun q : ({M : Matrix (Site l) (Site l) ℂ // RealSym M} ×
        ((Site l → ℝ) × (Site l → ℝ)) × ℝ) × (Site l → ℝ) => R0 j q.1) ∧
      Measurable fun q : ({M : Matrix (Site l) (Site l) ℂ // RealSym M} ×
        ((Site l → ℝ) × (Site l → ℝ)) × ℝ) × (Site l → ℝ) => F0 j q.1 := by
    intro j
    have h1 := dirU_meas (E := E) hγ hHm (fun q => q.1.1.property)
      (p := fun q => (q.1.2.1.1, s j)) (hzm.prodMk measurable_const) hξm
    rw [hR0, hF0]
    exact h1
  have hind : Measurable fun q : ({M : Matrix (Site l) (Site l) ℂ // RealSym M} ×
      ((Site l → ℝ) × (Site l → ℝ)) × ℝ) × (Site l → ℝ) => q.1.2.2 :=
    measurable_snd.comp (measurable_snd.comp measurable_fst)
  obtain ⟨fD, hfD⟩ : ∃ fD : ℕ → {M : Matrix (Site l) (Site l) ℂ // RealSym M} ×
      ((Site l → ℝ) × (Site l → ℝ)) × ℝ → (Site l → ℝ) → ℝ,
      fD = fun j y w => y.2.2 * (box j).indicator
        (fun w => N ^ 2 * R1 j y w - N ^ 2 * R0 j y) w := ⟨_, rfl⟩
  obtain ⟨fB, hfB⟩ : ∃ fB : ℕ → {M : Matrix (Site l) (Site l) ℂ // RealSym M} ×
      ((Site l → ℝ) × (Site l → ℝ)) × ℝ → (Site l → ℝ) → ℝ,
      fB = fun j y w => y.2.2 * (box j).indicator
        (fun w => Real.exp ((s (j + 1) - s 0) / 3) *
          (√(N ^ 4 * F1 j y w + 1) - √(N ^ 4 * F0 j y + 1))) w := ⟨_, rfl⟩
  have hfDm : ∀ j, Measurable (Function.uncurry (fD j)) := by
    intro j
    have h1 : Measurable fun q : ({M : Matrix (Site l) (Site l) ℂ // RealSym M} ×
        ((Site l → ℝ) × (Site l → ℝ)) × ℝ) × (Site l → ℝ) =>
        N ^ 2 * R1 j q.1 q.2 - N ^ 2 * R0 j q.1 :=
      ((hm1 j).1.const_mul _).sub ((hm0 j).1.const_mul _)
    have e : Function.uncurry (fD j) = fun q => q.1.2.2 *
        (Prod.snd ⁻¹' box j).indicator (fun q => N ^ 2 * R1 j q.1 q.2 - N ^ 2 * R0 j q.1) q := by
      funext q
      rw [hfD]
      rfl
    rw [e]
    exact hind.mul (h1.indicator (measurable_snd (hboxm j)))
  have hfBm : ∀ j, Measurable (Function.uncurry (fB j)) := by
    intro j
    have h1 : Measurable fun q : ({M : Matrix (Site l) (Site l) ℂ // RealSym M} ×
        ((Site l → ℝ) × (Site l → ℝ)) × ℝ) × (Site l → ℝ) =>
        Real.exp ((s (j + 1) - s 0) / 3) *
          (√(N ^ 4 * F1 j q.1 q.2 + 1) - √(N ^ 4 * F0 j q.1 + 1)) :=
      ((Real.continuous_sqrt.measurable.comp (((hm1 j).2.const_mul _).add_const _)).sub
        (Real.continuous_sqrt.measurable.comp (((hm0 j).2.const_mul _).add_const _))).const_mul _
    have e : Function.uncurry (fB j) = fun q => q.1.2.2 *
        (Prod.snd ⁻¹' box j).indicator (fun q => Real.exp ((s (j + 1) - s 0) / 3) *
          (√(N ^ 4 * F1 j q.1 q.2 + 1) - √(N ^ 4 * F0 j q.1 + 1))) q := by
      funext q
      rw [hfB]
      rfl
    rw [e]
    exact hind.mul (h1.indicator (measurable_snd (hboxm j)))
  have hexp2 : ∀ j < K, Real.exp ((s (j + 1) - s 0) / 3) ^ 2 ≤ 2 := by
    intro j hj
    have h1 : s (j + 1) - s 0 ≤ 1 := by
      have : s (j + 1) ≤ s K := by
        simp only [hs]
        exact htm (by omega)
      linarith
    rw [← Real.exp_natCast_mul]
    have h2 : ((2 : ℕ) : ℝ) * ((s (j + 1) - s 0) / 3) ≤ Real.log 2 := by
      push_cast
      linarith [Real.log_two_gt_d9]
    exact (Real.exp_le_exp.2 h2).trans_eq (Real.exp_log two_pos)
  have hHC : 2000 ≤ H := by linarith
  -- one step from a good node
  have hstep : ∀ j < K, ∀ ω ∈ G j,
      (∀ w ∈ box j, |N ^ 2 * R1 j (Y j ω) w - N ^ 2 * R0 j (Y j ω)| ≤ 1 / u) ∧
      |∫ w, (box j).indicator (fun w => N ^ 2 * R1 j (Y j ω) w - N ^ 2 * R0 j (Y j ω)) w
          ∂stdGauss (Site l)| ≤ (s (j + 1) - s j) * (α / 6) ∧
      (∫ w, (box j).indicator (fun w => N ^ 2 * R1 j (Y j ω) w - N ^ 2 * R0 j (Y j ω)) w ^ 2
          ∂stdGauss (Site l)) ≤ (s (j + 1) - s j) * ((Cr + 1) * H ^ 2 / u) ∧
      ∀ c : ℝ, 0 ≤ c → c ^ 2 ≤ 2 →
        (∀ w ∈ box j,
          |c * (√(N ^ 4 * F1 j (Y j ω) w + 1) - √(N ^ 4 * F0 j (Y j ω) + 1))| ≤ 2 / u) ∧
        (∫ w, (box j).indicator (fun w => c * (√(N ^ 4 * F1 j (Y j ω) w + 1) -
            √(N ^ 4 * F0 j (Y j ω) + 1))) w ∂stdGauss (Site l)) ≤
          c * ((s (j + 1) - s j) * (-(√(N ^ 4 * F0 j (Y j ω) + 1) / 3) + (Cr + 2))) ∧
        (∫ w, (box j).indicator (fun w => c * (√(N ^ 4 * F1 j (Y j ω) w + 1) -
            √(N ^ 4 * F0 j (Y j ω) + 1))) w ^ 2 ∂stdGauss (Site l)) ≤
          (s (j + 1) - s j) * (2 * (Cr + 1) * H ^ 2 / u) := by
    intro j hj ω hω
    have hγP : IsProbabilityMeasure (stdGauss (Site l)) := by
      unfold stdGauss
      infer_instance
    rw [hG] at hω
    obtain ⟨⟨hdom, hgood⟩, hDα, hFH⟩ := hω
    have hdom' : (Z j ω, s j) ∈ rootDomain' (H0 ω) E (1 / u) := by
      rw [hZ, hs]
      exact hdom
    have hgood' : StateGood p m₀ e b (stateData' (H0 ω) E (1 / u) (Z j ω, s j)) := by
      have e1 : stateData' (H0 ω) E (1 / u) (Z j ω, s j) = st j ω := by rw [hst]
      rw [e1, ← hstd]
      exact hgood
    have hsm' : s (j + 1) - s j ≤ ((l : ℝ) ^ 2) ^ (-Am) := by
      rw [← hVd]
      exact (hsucc j hj).2.trans (hmeshV Am (le_max_left _ _))
    have hsj : -(2 * Real.log h) ≤ s j := by
      have : s 0 ≤ s j := by
        simp only [hs]
        exact htm (by omega)
      linarith
    have hmove := hM l u h E T e b m₀ (H0 ω) (Z j ω) (v₀ ω) (s j) (s (j + 1)) hN' (hstart.2 ω)
      hsj (hsucc j hj).1 (hsT j hj) hsm' hdom' hgood' hbT (hv₀1 ω)
    obtain ⟨m1, m2, m3, m4, m5⟩ := hmove
    have hsrc := dirU_src (hreal ω) hγ hdom'
    have hrate := hR l (stateData' (H0 ω) E (1 / u) (Z j ω, s j)) m₀ e b (v₀ ω) hsrc
      (by rw [dirU_m]; exact hu₀) (dirU_ell (H0 ω) E hu1 (hsnn j)) hgood'
    obtain ⟨r1, r2, r3, r4⟩ := hrate
    rw [dirU_m] at r1 r2 r4
    have hrm : ((l : ℝ) ^ 2) ^ (-(1 : ℝ)) = V⁻¹ := by rw [Real.rpow_neg_one, hVd]
    have evv : remVar (1 / u) (s j) - remVar (1 / u) (s (j + 1)) = vv j := by rw [hvv]
    simp only [evv, hrm] at m1 m2 m3 m4 m5
    have eb : gaussFreezeSet (vv j ^ (-(1 / 12) : ℝ)) = box j := by rw [hbox]
    rw [eb] at m1 m2 m3 m4 m5
    have eR1 : R1 j (Y j ω) = fun w => Rq (stateData' (H0 ω) E (1 / u)
        (Z j ω + √(vv j) • w, s (j + 1))) (realVec (v₀ ω)) := by
      rw [hR1, hY]
    have eF1 : F1 j (Y j ω) = fun w => Fq (stateData' (H0 ω) E (1 / u)
        (Z j ω + √(vv j) • w, s (j + 1))) (realVec (v₀ ω)) := by
      rw [hF1, hY]
    have eR0 : R0 j (Y j ω) = Rq (stateData' (H0 ω) E (1 / u) (Z j ω, s j)) (realVec (v₀ ω)) := by
      rw [hR0, hY]
    have eF0 : F0 j (Y j ω) = Fq (stateData' (H0 ω) E (1 / u) (Z j ω, s j)) (realVec (v₀ ω)) := by
      rw [hF0, hY]
    have hFm : Measurable (F1 j (Y j ω)) := (hm1 j).2.comp measurable_prodMk_left
    rw [eR1]
    rw [eF1] at hFm ⊢
    rw [eR0, eF0]
    have hDα' : |N ^ 2 * Rq (stateData' (H0 ω) E (1 / u) (Z j ω, s j)) (realVec (v₀ ω)) - 1| ≤
        α / 3 := by
      rw [hD, hst] at hDα
      exact hDα
    have hFH' : √(N ^ 4 * Fq (stateData' (H0 ω) E (1 / u) (Z j ω, s j)) (realVec (v₀ ω))) ≤ H := by
      rw [hF, hst] at hFH
      exact hFH
    exact dirU_step (hboxm j) hFm (fun w => dirU_Fq_nonneg _ _ hu0 _ _)
      (dirU_Fq_nonneg _ _ hu0 _ _) (dirU_Rq_nonneg _ _)
      (fun w hw => (m1 w hw).2) m2 m3 m4 m5 r1 r2 r3 r4
      (sub_nonneg.2 (hsucc j hj).1.le) hV0 hN1 hNV hu1 hCr hα hsm (by linarith) hDα' hFH'
  -- the increments
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℕ → GridSpace (Site l) n Ωs → ℝ, ζ = fun j ω => if j < K then
      fD j (Y j ω) (drawAt ω (k₀ + j)) - ∫ w, fD j (Y j ω) w ∂stdGauss (Site l) else 0 :=
    ⟨_, rfl⟩
  obtain ⟨ζ', hζ'⟩ : ∃ ζ' : ℕ → GridSpace (Site l) n Ωs → ℝ, ζ' = fun j ω => if j < K then
      fB j (Y j ω) (drawAt ω (k₀ + j)) - ∫ w, fB j (Y j ω) w ∂stdGauss (Site l) else 0 :=
    ⟨_, rfl⟩
  have hPμ : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure stdGauss
    infer_instance
  have hGind : ∀ j ω, (Y j ω).2.2 = (G j).indicator (fun _ => (1 : ℝ)) ω := fun j ω => by
    rw [hY]
  have hH1 : 1 ≤ H := by linarith
  have hSD : 0 < (Cr + 1) * H ^ 2 / u := by positivity
  have hSB : 0 < 2 * (Cr + 1) * H ^ 2 / u := by positivity
  have hDinc : ∀ j, Measurable[gridPast (k₀ + (j + 1))] (ζ j) ∧ (∀ ω, |ζ j ω| ≤ 2 * (1 / u)) ∧
      (gridMeasure P)[ζ j | gridPast (k₀ + j)] =ᵐ[gridMeasure P] 0 ∧
      (gridMeasure P)[fun ω => ζ j ω ^ 2 | gridPast (k₀ + j)] ≤ᵐ[gridMeasure P] fun _ =>
        if j < K then (s (j + 1) - s j) * ((Cr + 1) * H ^ 2 / u) else 0 := by
    intro j
    by_cases hj : j < K
    · have hb : ∀ ω w, |fD j (Y j ω) w| ≤ 1 / u := by
        intro ω w
        rw [hfD]
        simp only [hGind]
        by_cases hω : ω ∈ G j
        · rw [Set.indicator_of_mem hω, one_mul]
          by_cases hw : w ∈ box j
          · rw [Set.indicator_of_mem hw]
            exact (hstep j hj ω hω).1 w hw
          · rw [Set.indicator_of_notMem hw, abs_zero]
            positivity
        · rw [Set.indicator_of_notMem hω, zero_mul, abs_zero]
          positivity
      have hc : ∀ ω, (∫ w, fD j (Y j ω) w ^ 2 ∂stdGauss (Site l)) ≤
          (s (j + 1) - s j) * ((Cr + 1) * H ^ 2 / u) := by
        intro ω
        rw [hfD]
        simp only [hGind]
        by_cases hω : ω ∈ G j
        · simp only [Set.indicator_of_mem hω, one_mul]
          exact (hstep j hj ω hω).2.2.1
        · simp only [Set.indicator_of_notMem hω, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow, integral_zero]
          exact mul_nonneg (sub_nonneg.2 (hsucc j hj).1.le) hSD.le
      have e : ζ j = fun ω => fD j (Y j ω) (drawAt ω (k₀ + j)) -
          ∫ w, fD j (Y j ω) w ∂stdGauss (Site l) := by
        funext ω
        rw [hζ]
        simp only [ite_eq_left hj]
      have h1 := dirU_freeze P (k := k₀ + j) (by omega) (hYm j) (hfDm j) hb hc e
      simp only [ite_eq_left hj]
      exact h1
    · have e : ζ j = fun _ => 0 := by
        funext ω
        rw [hζ]
        simp only [ite_eq_right hj]
      rw [e]
      refine ⟨measurable_const, fun _ => by rw [abs_zero]; positivity, ?_, ?_⟩
      · exact Filter.EventuallyEq.of_eq (condExp_zero (μ := gridMeasure (ι := Site l) P)
          (m := gridPast (k₀ + j)))
      · refine Filter.Eventually.of_forall fun ω => ?_
        have e2 : (fun _ : GridSpace (Site l) n Ωs => (0 : ℝ) ^ 2) = 0 := by
          funext _
          simp
        rw [e2, condExp_zero, ite_eq_right hj]
        exact le_rfl
  have hBinc : ∀ j, Measurable[gridPast (k₀ + (j + 1))] (ζ' j) ∧ (∀ ω, |ζ' j ω| ≤ 2 * (2 / u)) ∧
      (gridMeasure P)[ζ' j | gridPast (k₀ + j)] =ᵐ[gridMeasure P] 0 ∧
      (gridMeasure P)[fun ω => ζ' j ω ^ 2 | gridPast (k₀ + j)] ≤ᵐ[gridMeasure P] fun _ =>
        if j < K then (s (j + 1) - s j) * (2 * (Cr + 1) * H ^ 2 / u) else 0 := by
    intro j
    by_cases hj : j < K
    · have hb : ∀ ω w, |fB j (Y j ω) w| ≤ 2 / u := by
        intro ω w
        rw [hfB]
        simp only [hGind]
        by_cases hω : ω ∈ G j
        · rw [Set.indicator_of_mem hω, one_mul]
          by_cases hw : w ∈ box j
          · rw [Set.indicator_of_mem hw]
            exact ((hstep j hj ω hω).2.2.2 _ (Real.exp_pos _).le (hexp2 j hj)).1 w hw
          · rw [Set.indicator_of_notMem hw, abs_zero]
            positivity
        · rw [Set.indicator_of_notMem hω, zero_mul, abs_zero]
          positivity
      have hc : ∀ ω, (∫ w, fB j (Y j ω) w ^ 2 ∂stdGauss (Site l)) ≤
          (s (j + 1) - s j) * (2 * (Cr + 1) * H ^ 2 / u) := by
        intro ω
        rw [hfB]
        simp only [hGind]
        by_cases hω : ω ∈ G j
        · simp only [Set.indicator_of_mem hω, one_mul]
          exact ((hstep j hj ω hω).2.2.2 _ (Real.exp_pos _).le (hexp2 j hj)).2.2
        · simp only [Set.indicator_of_notMem hω, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow, integral_zero]
          exact mul_nonneg (sub_nonneg.2 (hsucc j hj).1.le) hSB.le
      have e : ζ' j = fun ω => fB j (Y j ω) (drawAt ω (k₀ + j)) -
          ∫ w, fB j (Y j ω) w ∂stdGauss (Site l) := by
        funext ω
        rw [hζ']
        simp only [ite_eq_left hj]
      have h1 := dirU_freeze P (k := k₀ + j) (by omega) (hYm j) (hfBm j) hb hc e
      simp only [ite_eq_left hj]
      exact h1
    · have e : ζ' j = fun _ => 0 := by
        funext ω
        rw [hζ']
        simp only [ite_eq_right hj]
      rw [e]
      refine ⟨measurable_const, fun _ => by rw [abs_zero]; positivity, ?_, ?_⟩
      · exact Filter.EventuallyEq.of_eq (condExp_zero (μ := gridMeasure (ι := Site l) P)
          (m := gridPast (k₀ + j)))
      · refine Filter.Eventually.of_forall fun ω => ?_
        have e2 : (fun _ : GridSpace (Site l) n Ωs => (0 : ℝ) ^ 2) = 0 := by
          funext _
          simp
        rw [e2, condExp_zero, ite_eq_right hj]
        exact le_rfl
  -- the maximal inequalities
  obtain ⟨𝓕, h𝓕⟩ : ∃ 𝓕 : Filtration ℕ
      (inferInstance : MeasurableSpace (GridSpace (Site l) n Ωs)),
      ∀ j, 𝓕 j = gridPast (k₀ + j) :=
    ⟨⟨fun j => gridPast (k₀ + j), fun a b hab => gridPast_mono (Nat.add_le_add_left hab _),
      fun j => gridPast_le _⟩, fun _ => rfl⟩
  have hEv0 : MeasurableSet[𝓕 0] Ev := by
    rw [h𝓕, Nat.add_zero]
    exact hEv
  have hsum : ∀ S : ℝ, ∑ j ∈ Finset.range K, (if j < K then (s (j + 1) - s j) * S else 0) = S := by
    intro S
    have h1 : ∀ j ∈ Finset.range K, (if j < K then (s (j + 1) - s j) * S else 0) =
        (s (j + 1) - s j) * S := fun j hj => ite_eq_left (Finset.mem_range.1 hj)
    rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, Finset.sum_range_sub s, hsK, one_mul]
  have hσ : ∀ (j : ℕ) (S : ℝ), 0 ≤ S → 0 ≤ (if j < K then (s (j + 1) - s j) * S else 0) := by
    intro j S hS
    split_ifs with hj
    · exact mul_nonneg (sub_nonneg.2 (hsucc j hj).1.le) hS
    · exact le_rfl
  have tD := dirU_tail2 (P := gridMeasure P) 𝓕 ζ
    (fun j => if j < K then (s (j + 1) - s j) * ((Cr + 1) * H ^ 2 / u) else 0) (2 * (1 / u))
    (α / 6) ((Cr + 1) * H ^ 2 / u) K (fun j => by rw [h𝓕]; exact (hDinc j).1)
    (fun j => (hDinc j).2.1) (fun j => hσ j _ hSD.le)
    (fun j => by rw [h𝓕]; exact (hDinc j).2.2.1) (fun j => by rw [h𝓕]; exact (hDinc j).2.2.2)
    (hsum _).le hSD (by linarith [hα.1]) (by
      have h1 : α / 6 * (2 * (1 / u)) = α / 3 / u := by ring
      have h2 : 2 * ((Cr + 1) * H ^ 2 / u) = 2 * (Cr + 1) * H ^ 2 / u := by ring
      rw [h1, h2]
      refine div_le_div_of_nonneg_right ?_ hu0.le
      have h3 : 1 ≤ H ^ 2 := one_le_pow₀ hH1
      have h4 : 1 ≤ (Cr + 1) * H ^ 2 := one_le_mul_of_one_le_of_one_le (by linarith) h3
      linarith [hα.2]) hEv0
  have tB := dirU_tail2 (P := gridMeasure P) 𝓕 ζ'
    (fun j => if j < K then (s (j + 1) - s j) * (2 * (Cr + 1) * H ^ 2 / u) else 0) (2 * (2 / u))
    (H / 500) (2 * (Cr + 1) * H ^ 2 / u) K (fun j => by rw [h𝓕]; exact (hBinc j).1)
    (fun j => (hBinc j).2.1) (fun j => hσ j _ hSB.le)
    (fun j => by rw [h𝓕]; exact (hBinc j).2.2.1) (fun j => by rw [h𝓕]; exact (hBinc j).2.2.2)
    (hsum _).le hSB (by positivity) (by
      have h1 : H / 500 * (2 * (2 / u)) = H / 125 / u := by ring
      have h2 : 2 * (2 * (Cr + 1) * H ^ 2 / u) = 4 * (Cr + 1) * H ^ 2 / u := by ring
      rw [h1, h2]
      refine div_le_div_of_nonneg_right ?_ hu0.le
      have h3 : H ≤ H ^ 2 := le_self_pow₀ hH1 two_ne_zero
      have h4 : H ^ 2 ≤ (Cr + 1) * H ^ 2 := le_mul_of_one_le_left (sq_nonneg _) (by linarith)
      linarith) hEv0
  -- the cut of the draws
  have hcut : (gridMeasure P).real (Ev ∩ ⋃ j ∈ Finset.range K,
        {ω : GridSpace (Site l) n Ωs | drawAt ω (k₀ + j) ∉ box j}) ≤
      Real.exp (-u) * (gridMeasure P).real Ev := by
    have h1 : ∀ j ∈ Finset.range K, (gridMeasure P).real
          (Ev ∩ {ω : GridSpace (Site l) n Ωs | drawAt ω (k₀ + j) ∉ box j}) ≤
        (s (j + 1) - s j) * (2 * V * Real.exp (-(V ^ 16 / 4))) * (gridMeasure P).real Ev := by
      intro j hj
      have hj' := Finset.mem_range.1 hj
      have hjn : k₀ + j < n := by omega
      have e : Ev ∩ {ω : GridSpace (Site l) n Ωs | drawAt ω (k₀ + j) ∉ box j} =
          Ev ∩ {ω | ω.2.1 ⟨k₀ + j, hjn⟩ ∈ (box j)ᶜ} := by
        ext ω
        have : drawAt ω (k₀ + j) = ω.2.1 ⟨k₀ + j, hjn⟩ := dite_eq_left hjn
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_compl_iff, this]
      rw [e, dirU_indep P ⟨k₀ + j, hjn⟩ (gridPast_mono (Nat.le_add_right _ _) _ hEv)
        (hboxm j).compl]
      refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
      have hv0 := (hvvb j hj').1
      have h2 : (stdGauss (Site l)).real (box j)ᶜ ≤
          (Fintype.card (Site l) : ℝ) * (2 * Real.exp (-(vv j ^ (-(1 / 12) : ℝ)) ^ 2 / 2)) := by
        rw [hbox]
        exact dirU_gtail (Real.rpow_nonneg hv0.le _)
      have h3 : (Fintype.card (Site l) : ℝ) = V := by
        rw [hVd, Fintype.card_prod, ZMod.card, Nat.cast_mul, sq]
      have h4 : vv j ≤ V ^ (-(96 : ℝ)) :=
        (hvvb j hj').2.trans ((hsucc j hj').2.trans (hmeshV 96 (le_trans (by norm_num)
          (le_max_right _ _))))
      have h5 := dirU_boxexp hv0 (by linarith : (10 : ℝ) ≤ V) h4
      rw [h3] at h2
      refine h2.trans ?_
      have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 2 * V by positivity)
      have h7 := mul_le_mul_of_nonneg_right (hvvb j hj').2
        (show 0 ≤ 2 * V * Real.exp (-(V ^ 16 / 4)) by positivity)
      linarith
    have e : Ev ∩ (⋃ j ∈ Finset.range K,
          {ω : GridSpace (Site l) n Ωs | drawAt ω (k₀ + j) ∉ box j}) =
        ⋃ j ∈ Finset.range K,
          (Ev ∩ {ω : GridSpace (Site l) n Ωs | drawAt ω (k₀ + j) ∉ box j}) :=
      Set.inter_iUnion₂ _ _
    rw [e]
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum h1).trans ?_)
    rw [← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_range_sub s, hsK, one_mul]
    refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
    have h2 : 2 * V ≤ Real.exp (2 * V) := by linarith [Real.add_one_le_exp (2 * V)]
    have h3 : 3 * V ≤ V ^ 16 / 4 := by
      have h4 : (12 : ℝ) ≤ V ^ 15 := le_trans (by linarith) (le_self_pow₀ hV1 (by norm_num))
      have h5 := mul_le_mul_of_nonneg_left h4 hV0.le
      have e1 : V * V ^ 15 = V ^ 16 := by ring
      linarith
    refine (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  -- the bad event
  obtain ⟨Bad, hBad⟩ : ∃ Bad : Set (GridSpace (Site l) n Ωs), Bad =
      {ω | Rq (d ω k₀) (realVec (v ω)) = 1 ∧ ∑ x, v ω x ^ 2 ≤ u * Real.exp T ∧
          Real.sqrt (Fq (d ω k₀) (realVec (v ω))) ≤ 0.51 * H ∧
          GoodOn p m₀ e b g u E n₀ (H0 ω) k₀ k₁ ω ∧
          ¬ ((∀ j, k₀ ≤ j → j ≤ k₁ → |Rq (d ω j) (realVec (v ω)) - 1| ≤ α / 3 ∧
              Real.sqrt (Fq (d ω j) (realVec (v ω))) ≤ H) ∧
            Real.sqrt (Fq (d ω k₁) (realVec (v ω))) ≤ 0.37 * H)} := ⟨_, rfl⟩
  have hsub : Ev ∩ Bad ⊆ (Ev ∩ ⋃ j ∈ Finset.range K,
        {ω : GridSpace (Site l) n Ωs | drawAt ω (k₀ + j) ∉ box j}) ∪
      ((Ev ∩ {ω | ∃ J ≤ K, α / 6 ≤ |∑ i ∈ Finset.range J, ζ i ω|}) ∪
        (Ev ∩ {ω | ∃ J ≤ K, H / 500 ≤ |∑ i ∈ Finset.range J, ζ' i ω|})) := by
    rintro ω ⟨hωE, hωB⟩
    rw [hBad] at hωB
    obtain ⟨h1, h2, h3, h4, h5⟩ := hωB
    by_contra hcon
    simp only [Set.mem_union, Set.mem_inter_iff, hωE, true_and, Set.mem_iUnion, Finset.mem_range,
      Set.mem_ofPred_eq, not_or, not_exists, not_and, not_not, not_le] at hcon
    obtain ⟨hin, hMD, hMB⟩ := hcon
    refine h5 ?_
    have ev : v₀ ω = N⁻¹ • v ω := by
      rw [hv₀]
      simp only [ite_eq_left h2]
    have eD : ∀ j, D j ω = Rq (d ω (k₀ + j)) (realVec (v ω)) := fun j => by
      rw [hD]
      simp only
      rw [ev, (dirU_smul _ _ _).1, hstd, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hN0.ne',
        one_pow, one_mul]
    have eF : ∀ j, F j ω = Fq (d ω (k₀ + j)) (realVec (v ω)) := fun j => by
      rw [hF]
      simp only
      rw [ev, (dirU_smul _ _ _).2, hstd, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hN0.ne',
        one_pow, one_mul]
    have hpath := dirU_path (K := K) (s := s) (D := fun j => D j ω) (F := fun j => F j ω)
      (ζ := fun j => ζ j ω) (μ := fun j => ∫ w, fD j (Y j ω) w ∂stdGauss (Site l))
      (ζ' := fun j => ζ' j ω) (μ' := fun j => ∫ w, fB j (Y j ω) w ∂stdGauss (Site l))
      (α := α) (H := H) (κ := Cr + 2) (m := g.mesh) hsK hsucc hmesh10
      (by simp only [eD, Nat.add_zero]; exact h1)
      (fun j => by
        simp only [hF, hst]
        exact mul_nonneg (by positivity) (dirU_Fq_nonneg _ _ hu0 _ _))
      (by simp only [eF, Nat.add_zero]; exact h3) hα (by linarith) (by linarith)
      (fun j hj hDj hFj => by
        have hjn : k₀ + j < n := by omega
        have hGj : ω ∈ G j := by
          rw [hG]
          exact ⟨h4 (k₀ + j) (Nat.le_add_right _ _) (by omega), hDj, hFj⟩
        have hw : drawAt ω (k₀ + j) ∈ box j := hin j hj
        have hstp := hstep j hj ω hGj
        have hnext : Z (j + 1) ω = Z j ω + √(vv j) • drawAt ω (k₀ + j) := by
          have h6 := dirU_native_succ (l := l) g (1 / u) n₀ hjn ω
          have h7 : g.stepVarN (1 / u) (k₀ + j) = vv j := by
            have h8 : g.stepVarN (1 / u) (k₀ + j) = g.stepVar (1 / u) ⟨k₀ + j, hjn⟩ :=
              dite_eq_left hjn
            have h9 : s j = g.time (Fin.castSucc ⟨k₀ + j, hjn⟩) := by
              simp only [hs, gridTime]
              congr 1
              exact Fin.ext (min_eq_left hjn.le)
            have h10 : s (j + 1) = g.time (Fin.succ ⟨k₀ + j, hjn⟩) := by
              simp only [hs, gridTime]
              congr 1
              exact Fin.ext (min_eq_left (show k₀ + (j + 1) ≤ n by omega))
            rw [h8, hvv]
            simp only [GridNodes.stepVar, h9, h10]
          rw [h7] at h6
          rw [hZ]
          exact h6
        have eR1 : N ^ 2 * R1 j (Y j ω) (drawAt ω (k₀ + j)) = D (j + 1) ω := by
          rw [hR1, hY, hD, hst]
          simp only
          rw [hnext]
        have eF1 : N ^ 4 * F1 j (Y j ω) (drawAt ω (k₀ + j)) = F (j + 1) ω := by
          rw [hF1, hY, hF, hst]
          simp only
          rw [hnext]
        have eR0 : N ^ 2 * R0 j (Y j ω) = D j ω := by rw [hR0, hY, hD, hst]
        have eF0 : N ^ 4 * F0 j (Y j ω) = F j ω := by rw [hF0, hY, hF, hst]
        have eind : (Y j ω).2.2 = 1 := by rw [hGind, Set.indicator_of_mem hGj]
        have efD : fD j (Y j ω) = (box j).indicator
            (fun w => N ^ 2 * R1 j (Y j ω) w - N ^ 2 * R0 j (Y j ω)) := by
          funext w
          rw [hfD]
          simp only [eind, one_mul]
        have efB : fB j (Y j ω) = (box j).indicator
            (fun w => Real.exp ((s (j + 1) - s 0) / 3) *
              (√(N ^ 4 * F1 j (Y j ω) w + 1) - √(N ^ 4 * F0 j (Y j ω) + 1))) := by
          funext w
          rw [hfB]
          simp only [eind, one_mul]
        have eζ : ζ j ω = fD j (Y j ω) (drawAt ω (k₀ + j)) -
            ∫ w, fD j (Y j ω) w ∂stdGauss (Site l) := by
          rw [hζ]
          simp only [ite_eq_left hj]
        have eζ' : ζ' j ω = fB j (Y j ω) (drawAt ω (k₀ + j)) -
            ∫ w, fB j (Y j ω) w ∂stdGauss (Site l) := by
          rw [hζ']
          simp only [ite_eq_left hj]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [eζ, sub_add_cancel, efD, Set.indicator_of_mem hw, eR1, eR0]
        · rw [efD]
          exact hstp.2.1
        · rw [eζ', sub_add_cancel, efB, Set.indicator_of_mem hw, eF1, eF0]
        · rw [efB, ← eF0]
          exact (hstp.2.2.2 _ (Real.exp_pos _).le (hexp2 j hj)).2.1)
      (fun J hJ => (hMD J hJ).le) (fun J hJ => (hMB J hJ).le)
    refine ⟨fun j hj0 hj1 => ?_, ?_⟩
    · obtain ⟨J, rfl⟩ : ∃ J, j = k₀ + J := ⟨j - k₀, by omega⟩
      have h6 := hpath.1 J (by omega)
      simp only [eD, eF] at h6
      exact h6
    · have h6 := hpath.2
      simp only [eF, hKk] at h6
      exact h6
  -- the sum
  have hreal' : (gridMeasure P).real (Ev ∩ Bad) ≤
      Real.exp (-(u / (1 + Real.log u) ^ (2 * C₁ + 1))) * (gridMeasure P).real Ev := by
    refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
    refine (add_le_add hcut ((measureReal_union_le _ _).trans (add_le_add tD tB))).trans ?_
    have hy : 0 < 1 + Real.log u := by linarith
    have hQ : 0 < (1 + Real.log u) ^ (2 * C₁) := Real.rpow_pos_of_pos hy _
    have hQ1 : 1 ≤ (1 + Real.log u) ^ (2 * C₁) :=
      Real.one_le_rpow (by linarith) (by linarith)
    have hHQ : H ^ 2 ≤ (1 + Real.log u) ^ (2 * C₁) := by
      have h1 := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ H) hHL 2
      rw [← Real.rpow_mul_natCast hy.le] at h1
      refine h1.trans_eq ?_
      congr 1
      push_cast
      ring
    have e1 : Real.exp (-((α / 6) ^ 2 / (4 * ((Cr + 1) * H ^ 2 / u)))) ≤
        Real.exp (-(c₁ * u / (1 + Real.log u) ^ (2 * C₁))) := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      have h1 : (α / 6) ^ 2 / (4 * ((Cr + 1) * H ^ 2 / u)) =
          α ^ 2 / (144 * (Cr + 1)) * u / H ^ 2 := by
        field_simp
        ring
      rw [h1]
      have h2 : c₁ ≤ α ^ 2 / (144 * (Cr + 1)) := hc₁ ▸ min_le_left _ _
      exact div_le_div₀ (mul_nonneg (by positivity) hu0.le)
        (mul_le_mul_of_nonneg_right h2 hu0.le) (by positivity) hHQ
    have e2 : Real.exp (-((H / 500) ^ 2 / (4 * (2 * (Cr + 1) * H ^ 2 / u)))) ≤
        Real.exp (-(c₁ * u / (1 + Real.log u) ^ (2 * C₁))) := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      have h1 : (H / 500) ^ 2 / (4 * (2 * (Cr + 1) * H ^ 2 / u)) =
          1 / (2000000 * (Cr + 1)) * u := by
        have : H ≠ 0 := by linarith
        field_simp
        ring
      rw [h1]
      have h2 : c₁ ≤ 1 / (2000000 * (Cr + 1)) := hc₁ ▸ min_le_right _ _
      refine (div_le_self (mul_nonneg hc₁0.le hu0.le) hQ1).trans ?_
      exact mul_le_mul_of_nonneg_right h2 hu0.le
    have h1 := dirU_expo hu0 hlog2 hC₁ hc3 hpow
    have h2 := mul_le_mul_of_nonneg_right h1 (measureReal_nonneg (μ := gridMeasure P) (s := Ev))
    have h3 := mul_le_mul_of_nonneg_right e1 (measureReal_nonneg (μ := gridMeasure P) (s := Ev))
    have h4 := mul_le_mul_of_nonneg_right e2 (measureReal_nonneg (μ := gridMeasure P) (s := Ev))
    linarith
  rw [← hBad, ← ofReal_measureReal (μ := gridMeasure P) (s := Ev ∩ Bad),
    ← ofReal_measureReal (μ := gridMeasure P) (s := Ev), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal hreal'

/-! ### From a net to the sphere -/

/-- A net of the unit sphere of `ℝ^r` of radius `η`, inside the sphere, with at most `(6/η)^r`
points. -/
private theorem dirU_net (r : ℕ) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ N : Finset (EuclideanSpace ℝ (Fin r)), (N.card : ℝ) ≤ (6 / η) ^ r ∧ (∀ y ∈ N, ‖y‖ = 1) ∧
      ∀ x : EuclideanSpace ℝ (Fin r), ‖x‖ = 1 → ∃ y ∈ N, ‖x - y‖ ≤ η := by
  classical
  obtain ⟨M, hc, hM⟩ := TwoGauss.exists_ball_net (E := EuclideanSpace ℝ (Fin r)) 1 (η / 2)
    (by positivity) (by linarith)
  rw [finrank_euclideanSpace_fin] at hc
  obtain ⟨φ, hφ⟩ : ∃ φ : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r), ∀ z,
      (∃ x, ‖x‖ = 1 ∧ ‖x - z‖ ≤ η / 2) → ‖φ z‖ = 1 ∧ ‖φ z - z‖ ≤ η / 2 := by
    refine ⟨fun z => if h : ∃ x, ‖x‖ = 1 ∧ ‖x - z‖ ≤ η / 2 then h.choose else z, fun z h => ?_⟩
    simp only [dite_eq_left h]
    exact h.choose_spec
  refine ⟨(M.filter fun z => ∃ x, ‖x‖ = 1 ∧ ‖x - z‖ ≤ η / 2).image φ, ?_, fun y hy => ?_,
    fun x hx => ?_⟩
  · have h1 := (Finset.card_image_le (s := M.filter fun z => ∃ x, ‖x‖ = 1 ∧ ‖x - z‖ ≤ η / 2)
      (f := φ)).trans (Finset.card_filter_le _ _)
    refine (Nat.cast_le.2 h1).trans (hc.trans_eq ?_)
    have e : (3 : ℝ) * 1 / (η / 2) = 6 / η := by
      field_simp
      norm_num
    rw [e]
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
    exact (hφ z (Finset.mem_filter.1 hz).2).1
  · obtain ⟨z, hz, hxz⟩ := hM x hx.le
    have hzx : ∃ x, ‖x‖ = 1 ∧ ‖x - z‖ ≤ η / 2 := ⟨x, hx, hxz⟩
    refine ⟨φ z, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hz, hzx⟩), ?_⟩
    have h1 := (hφ z hzx).2
    have h2 := norm_sub_le_norm_sub_add_norm_sub x z (φ z)
    rw [norm_sub_rev z] at h2
    linarith

/-- From a net to the sphere, §25.4 [sub:common-path-4]: polarization for `D_a` and the triangle
inequality for `√B_a`. The coefficients are normalized by the Gram matrix at the start `d₀`; the net
depends on the dimension only. -/
theorem span_net (α : ℝ) (hα : 0 < α ∧ α ≤ 1 / 100) : ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ,
    ∃ N : Finset (Fin r → ℝ), (N.card : ℝ) ≤ Real.exp (C * r) ∧ (∀ y ∈ N, ∑ j, y j ^ 2 = 1) ∧
      ∀ (l : ℕ) [NeZero l] (d₀ d : RespData l) (V : Matrix (Site l) (Fin r) ℝ) (H : ℝ),
        (∀ x, 0 < d.mass x) → 0 ≤ H → (∀ v, Rq d₀ (colVec V v) = ∑ j, v j ^ 2) →
        (∀ y ∈ N, |Rq d (colVec V y) - 1| ≤ α / 3 ∧ Real.sqrt (Fq d (colVec V y)) ≤ 0.37 * H) →
        ∀ v, |Rq d (colVec V v) - ∑ j, v j ^ 2| ≤ α * ∑ j, v j ^ 2 ∧
          Real.sqrt (Fq d (colVec V v)) ≤ 0.38 * H * ∑ j, v j ^ 2 := by
  obtain ⟨hα0, hα1⟩ := hα
  have hη : (0 : ℝ) < α / 100 := by linarith
  refine ⟨Real.log (6 / (α / 100)), Real.log_pos (by rw [lt_div_iff₀ hη]; linarith), fun r => ?_⟩
  obtain ⟨M, hMc, hM1, hM⟩ := dirU_net r hη (by linarith)
  classical
  refine ⟨M.image fun x => WithLp.ofLp x, ?_, ?_, ?_⟩
  · refine (Nat.cast_le.2 Finset.card_image_le).trans (hMc.trans_eq ?_)
    rw [mul_comm, Real.exp_natCast_mul, Real.exp_log (div_pos (by norm_num) hη)]
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    rw [← EuclideanSpace.real_norm_sq_eq, hM1 x hx, one_pow]
  intro l _ d₀ d V H hm hH _ hnet v
  have : Fact ((1 : ENNReal) ≤ 4) := ⟨by norm_num⟩
  have hadd : ∀ x y : Fin r → ℝ, colVec V (x + y) = colVec V x + colVec V y := fun x y => by
    funext a
    simp [colVec, mulVec_add]
  have hsmul : ∀ (c : ℝ) (x : Fin r → ℝ), colVec V (c • x) = (c : ℂ) • colVec V x := fun c x => by
    funext a
    simp [colVec, mulVec_smul]
  obtain ⟨w, hw⟩ : ∃ w : EuclideanSpace ℝ (Fin r) → Site l → ℂ,
      w = fun x => (Rmat d * d.G) *ᵥ colVec V (WithLp.ofLp x) := ⟨_, rfl⟩
  have hwa : ∀ x y, w (x + y) = w x + w y := fun x y => by
    simp only [hw, WithLp.ofLp_add, hadd, mulVec_add]
  have hws : ∀ (c : ℝ) x, w (c • x) = (c : ℂ) • w x := fun c x => by
    simp only [hw, WithLp.ofLp_smul, hsmul, mulVec_smul]
  obtain ⟨A, hA⟩ : ∃ A : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℂ (Site l),
      ∀ x, A x = WithLp.toLp 2 (w x) := by
    refine ⟨LinearMap.toContinuousLinearMap
      { toFun := fun x => WithLp.toLp 2 (w x)
        map_add' := fun x y => by rw [hwa, WithLp.toLp_add]
        map_smul' := fun c x => by
          rw [hws, Complex.coe_smul, WithLp.toLp_smul, RingHom.id_apply] }, fun _ => rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : EuclideanSpace ℝ (Fin r) →L[ℝ] PiLp 4 (fun _ : Site l => ℂ),
      ∀ x, B x = WithLp.toLp 4 fun a => w x a / ((d.mass a ^ (1 / 4 : ℝ) : ℝ) : ℂ) := by
    refine ⟨LinearMap.toContinuousLinearMap
      { toFun := fun x => WithLp.toLp 4 fun a => w x a / ((d.mass a ^ (1 / 4 : ℝ) : ℝ) : ℂ)
        map_add' := fun x y => by
          refine PiLp.ext fun a => ?_
          change w (x + y) a / ((d.mass a ^ (1 / 4 : ℝ) : ℝ) : ℂ) =
            w x a / ((d.mass a ^ (1 / 4 : ℝ) : ℝ) : ℂ) +
              w y a / ((d.mass a ^ (1 / 4 : ℝ) : ℝ) : ℂ)
          rw [hwa, Pi.add_apply, add_div]
        map_smul' := fun c x => by
          refine PiLp.ext fun a => ?_
          change w (c • x) a / ((d.mass a ^ (1 / 4 : ℝ) : ℝ) : ℂ) =
            c • (w x a / ((d.mass a ^ (1 / 4 : ℝ) : ℝ) : ℂ))
          rw [hws, Pi.smul_apply, smul_eq_mul, Complex.real_smul, mul_div_assoc] },
      fun _ => rfl⟩
  have hRq : ∀ x, ‖A x‖ ^ 2 = Rq d (colVec V (WithLp.ofLp x)) := fun x => by
    rw [EuclideanSpace.norm_sq_eq, hA, hw]
    rfl
  have hFq : ∀ x, ‖B x‖ ^ 4 = Fq d (colVec V (WithLp.ofLp x)) := fun x => by
    have h1 : ‖B x‖ ^ 4 = ∑ a, ‖w x a / ((d.mass a ^ (1 / 4 : ℝ) : ℝ) : ℂ)‖ ^ 4 := by
      rw [PiLp.norm_eq_of_nat 4 (by norm_num), one_div,
        Real.rpow_inv_natCast_pow (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num),
        hB]
    rw [h1, hw]
    unfold Fq fourthC
    refine Finset.sum_congr rfl fun a _ => ?_
    have h2 : (d.mass a ^ (1 / 4 : ℝ)) ^ 4 = d.mass a := by
      rw [← Real.rpow_mul_natCast (hm a).le]
      norm_num
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (hm a).le _), div_pow,
      h2]
  -- on the net
  have hon : ∀ y ∈ M, ‖A y‖ ≤ √(1 + α / 3) ∧ 1 - α / 3 ≤ ‖A y‖ ∧ ‖B y‖ ≤ √(0.37 * H) := by
    intro y hy
    obtain ⟨h1, h2⟩ := hnet _ (Finset.mem_image_of_mem _ hy)
    rw [← hRq] at h1
    rw [← hFq, show ‖B y‖ ^ 4 = (‖B y‖ ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)] at h2
    obtain ⟨h3, h4⟩ := abs_le.1 h1
    refine ⟨Real.le_sqrt_of_sq_le (by linarith), ?_, Real.le_sqrt_of_sq_le h2⟩
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    nlinarith
  -- the operator norms
  have hAn : ‖A‖ ≤ √(1 + α / 3) + ‖A‖ * (α / 100) := by
    refine A.opNorm_le_of_unit_norm (by positivity) fun x hx => ?_
    obtain ⟨y, hy, hxy⟩ := hM x hx
    have h1 : A x = A y + A (x - y) := by rw [← map_add, add_sub_cancel]
    rw [h1]
    exact (norm_add_le _ _).trans (add_le_add (hon y hy).1
      ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_left hxy (norm_nonneg _))))
  have hBn : ‖B‖ ≤ √(0.37 * H) + ‖B‖ * (α / 100) := by
    refine B.opNorm_le_of_unit_norm (by positivity) fun x hx => ?_
    obtain ⟨y, hy, hxy⟩ := hM x hx
    have h1 : B x = B y + B (x - y) := by rw [← map_add, add_sub_cancel]
    rw [h1]
    exact (norm_add_le _ _).trans (add_le_add (hon y hy).2.2
      ((B.le_opNorm _).trans (mul_le_mul_of_nonneg_left hxy (norm_nonneg _))))
  have h1η : (0 : ℝ) < 1 - α / 100 := by linarith
  have hAn' : ‖A‖ ≤ √(1 + α / 3) / (1 - α / 100) := by
    rw [le_div_iff₀ h1η]
    linarith
  have hBn' : ‖B‖ ≤ √(0.37 * H) / (1 - α / 100) := by
    rw [le_div_iff₀ h1η]
    linarith
  have hA2 : ‖A‖ ≤ 2 := by
    refine hAn'.trans ?_
    rw [div_le_iff₀ h1η]
    have h1 : √(1 + α / 3) ≤ 3 / 2 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by norm_num, by linarith⟩
    linarith
  have hsph : ∀ x : EuclideanSpace ℝ (Fin r), ‖x‖ = 1 →
      1 - α ≤ ‖A x‖ ^ 2 ∧ ‖A x‖ ^ 2 ≤ 1 + α ∧ ‖B x‖ ^ 2 ≤ 0.38 * H := by
    intro x hx
    have k1 : ‖A x‖ ≤ ‖A‖ := (A.le_opNorm x).trans_eq (by rw [hx, mul_one])
    have k2 : ‖B x‖ ≤ ‖B‖ := (B.le_opNorm x).trans_eq (by rw [hx, mul_one])
    obtain ⟨y, hy, hxy⟩ := hM x hx
    have k3 : 1 - α / 2 ≤ ‖A x‖ := by
      have h1 : A y = A x + A (y - x) := by rw [← map_add, add_sub_cancel]
      have h2 := norm_add_le (A x) (A (y - x))
      rw [← h1] at h2
      have h3 : ‖A (y - x)‖ ≤ 2 * (α / 100) := by
        refine (A.le_opNorm _).trans (mul_le_mul hA2 ?_ (norm_nonneg _) (by norm_num))
        rwa [norm_sub_rev]
      linarith [(hon y hy).2.1]
    refine ⟨?_, ?_, ?_⟩
    · have := pow_le_pow_left₀ (show 0 ≤ 1 - α / 2 by linarith) k3 2
      nlinarith
    · have h1 := pow_le_pow_left₀ (norm_nonneg _) (k1.trans hAn') 2
      rw [div_pow, Real.sq_sqrt (by linarith)] at h1
      refine h1.trans ?_
      rw [div_le_iff₀ (pow_pos h1η 2)]
      have h2 : 1 - α / 50 ≤ (1 - α / 100) ^ 2 := by nlinarith
      have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 + α by linarith)
      nlinarith
    · have h1 := pow_le_pow_left₀ (norm_nonneg _) (k2.trans hBn') 2
      rw [div_pow, Real.sq_sqrt (by positivity)] at h1
      refine h1.trans ?_
      rw [div_le_iff₀ (pow_pos h1η 2)]
      have h2 : (0.98 : ℝ) ≤ (1 - α / 100) ^ 2 := by nlinarith
      have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 0.38 * H by positivity)
      linarith
  -- homogeneity
  obtain ⟨x, hx⟩ : ∃ x : EuclideanSpace ℝ (Fin r), x = WithLp.toLp 2 v := ⟨_, rfl⟩
  have hv : ∑ j, v j ^ 2 = ‖x‖ ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq, hx]
  have e1 : Rq d (colVec V v) = ‖A x‖ ^ 2 := by rw [hRq, hx]
  have e2 : Fq d (colVec V v) = ‖B x‖ ^ 4 := by rw [hFq, hx]
  rw [e1, e2, hv, show ‖B x‖ ^ 4 = (‖B x‖ ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
  by_cases h0 : x = 0
  · simp [h0]
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 h0
  obtain ⟨z, hz⟩ : ∃ z : EuclideanSpace ℝ (Fin r), z = ‖x‖⁻¹ • x := ⟨_, rfl⟩
  have hz1 : ‖z‖ = 1 := by rw [hz, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  have eA : ‖A x‖ = ‖x‖ * ‖A z‖ := by
    have h1 : A x = ‖x‖ • A z := by
      rw [hz, map_smul, smul_smul, mul_inv_cancel₀ hn, one_smul]
    rw [h1, norm_smul, norm_norm]
  have eB : ‖B x‖ = ‖x‖ * ‖B z‖ := by
    have h1 : B x = ‖x‖ • B z := by
      rw [hz, map_smul, smul_smul, mul_inv_cancel₀ hn, one_smul]
    rw [h1, norm_smul, norm_norm]
  obtain ⟨s1, s2, s3⟩ := hsph z hz1
  have hx2 : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
  have t1 := mul_le_mul_of_nonneg_left s1 hx2
  have t2 := mul_le_mul_of_nonneg_left s2 hx2
  have t3 := mul_le_mul_of_nonneg_left s3 hx2
  rw [eA, eB, mul_pow, mul_pow]
  refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩

/-! ### The retained span on one unit -/

/-- The Ward identity `‖RGw‖² = wᵀ(Im G)w` of §4 for a real `w` at a positive solution. -/
private theorem dirU_ward {l : ℕ} [NeZero l] {d : RespData l} (hd : Stage.SrcRoot d)
    (w : Site l → ℝ) : Rq d (realVec w) = w ⬝ᵥ (d.G.map Complex.im *ᵥ w) := by
  obtain ⟨-, hβ, hy, hν, hL, hC⟩ := hd
  have hu : IsUnit d.C.det := by
    by_contra hn
    rw [nonsing_inv_apply_not_isUnit d.C hn] at hC
    obtain ⟨x⟩ := (inferInstance : Nonempty (Site l))
    have := congrArg (fun M => (M x x).im) hC
    simp at this
  set s : Site l → ℂ := fun x => ((Real.sqrt (d.y x) : ℝ) : ℂ) with hs
  set L : Matrix (Site l) (Site l) ℂ := (Stage.realL d).map Complex.ofReal with hLc
  have hs0 : ∀ x, s x ≠ 0 := fun x => Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hy x)).ne'
  have hCs : d.C = (d.β : ℂ) • (diagonal s * d.G * diagonal s) := by
    ext a b
    simp only [RespData.C, of_apply, Matrix.smul_apply, mul_diagonal, diagonal_mul, smul_eq_mul, hs]
    ring
  set P : Matrix (Site l) (Site l) ℂ := (d.β : ℂ) • (diagonal s * d.C⁻¹ * diagonal s) with hP
  have h1 : P * d.G * diagonal s = diagonal s :=
    calc P * d.G * diagonal s
        = diagonal s * d.C⁻¹ * ((d.β : ℂ) • (diagonal s * d.G * diagonal s)) := by
          simp only [hP, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
      _ = diagonal s := by rw [← hCs, Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.mul_one]
  have hD : diagonal s * diagonal (fun x => (s x)⁻¹) = (1 : Matrix (Site l) (Site l) ℂ) := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun x => mul_inv_cancel₀ (hs0 x))
  have hPG : P * d.G = 1 := by
    have h2 := congrArg (fun M => M * diagonal (fun x => (s x)⁻¹)) h1
    simpa only [Matrix.mul_assoc (P * d.G), hD, Matrix.mul_one] using h2
  set H : Matrix (Site l) (Site l) ℂ := (d.β : ℂ) • (diagonal s * L * diagonal s) +
    diagonal (fun x => ((d.β * (d.ν x).re : ℝ) : ℂ)) with hH
  have hLH : L.IsHermitian := Matrix.IsHermitian.ext fun a b => by
    simp [hLc, hL.apply a b]
  have hsH : (diagonal s)ᴴ = diagonal s := by
    rw [diagonal_conjTranspose]
    exact congrArg diagonal (funext fun x => Complex.conj_ofReal _)
  have hHH : H.IsHermitian := by
    have h2 := isHermitian_mul_mul_conjTranspose (diagonal s) hLH
    rw [hsH] at h2
    exact (h2.smul (show IsSelfAdjoint (d.β : ℂ) from Complex.conj_ofReal _)).add
      (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal _))
  have hpen : fieldPencil H 0 d.β d.ν = P := by
    unfold fieldPencil
    rw [hP, hC]
    ext a b
    simp only [hH, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, mul_diagonal,
      diagonal_mul, smul_eq_mul, Complex.ofReal_zero, zero_mul, sub_zero]
    by_cases h : a = b
    · subst h
      have h2 : s a * s a = ((d.y a : ℝ) : ℂ) := by
        simp only [hs]
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy a).le]
      have h3 : d.ν a = ((d.ν a).re : ℂ) + ((d.y a : ℝ) : ℂ) * Complex.I :=
        (Complex.re_add_im (d.ν a)).symm
      simp only [diagonal_apply_eq, Matrix.one_apply_eq, Complex.ofReal_mul]
      linear_combination (-(d.β : ℂ)) * h3 + (d.β : ℂ) * Complex.I * h2
    · simp [h]
  have hinv : P⁻¹ = d.G := inv_eq_right_inv hPG
  have hroot : IsPositiveRoot H 0 d.β d.ν :=
    ⟨by rw [hpen]; exact isUnit_det_of_right_inverse hPG,
      fun x => by rw [hpen, hinv]; exact hν x, hy⟩
  rw [Unif.dynGenR_ward_data hHH d hβ hroot (by rw [hpen, hinv]) (realVec w)]
  simp [dotProduct, mulVec, realVec, Complex.im_sum]

/-- A measurable normalization of the coefficients by a measurable symmetric form `A`: a matrix `M`
with `MᵀAM = 1` wherever `A ≥ lo`, by the Gram–Schmidt recursion. -/
private theorem dirU_frame {α : Type*} [MeasurableSpace α] {r : ℕ}
    {A : α → Matrix (Fin r) (Fin r) ℝ} (hA : ∀ i j, Measurable fun a => A a i j)
    (hs : ∀ a, (A a)ᵀ = A a) {lo : ℝ} (hlo : 0 < lo) :
    ∃ M : α → Matrix (Fin r) (Fin r) ℝ, (∀ i j, Measurable fun a => M a i j) ∧
      ∀ a, (∀ c : Fin r → ℝ, lo * ∑ j, c j ^ 2 ≤ c ⬝ᵥ (A a *ᵥ c)) →
        (M a)ᵀ * A a * M a = 1 := by
  have hqf : ∀ x y : α → Fin r → ℝ, (∀ i, Measurable fun a => x a i) →
      (∀ i, Measurable fun a => y a i) → Measurable fun a => x a ⬝ᵥ (A a *ᵥ y a) := by
    intro x y hx hy
    simp only [dotProduct, mulVec]
    exact Finset.measurable_sum _ fun i _ =>
      (hx i).mul (Finset.measurable_sum _ fun j _ => (hA i j).mul (hy j))
  have key : ∀ n ≤ r, ∃ e : α → Fin n → Fin r → ℝ, (∀ i k, Measurable fun a => e a i k) ∧
      ∀ a, (∀ c : Fin r → ℝ, lo * ∑ j, c j ^ 2 ≤ c ⬝ᵥ (A a *ᵥ c)) →
        (∀ i j, e a i ⬝ᵥ (A a *ᵥ e a j) = if i = j then 1 else 0) ∧
          ∀ i (k : Fin r), n ≤ (k : ℕ) → e a i k = 0 := by
    intro n
    induction n with
    | zero =>
      exact fun _ => ⟨fun _ i => i.elim0, fun i => i.elim0,
        fun _ _ => ⟨fun i => i.elim0, fun i => i.elim0⟩⟩
    | succ n ih =>
      intro hn
      obtain ⟨e, hem, he⟩ := ih (by omega)
      obtain ⟨k, hk⟩ : ∃ k : Fin r, (k : ℕ) = n := ⟨⟨n, by omega⟩, rfl⟩
      obtain ⟨c, hc⟩ : ∃ c : α → Fin r → ℝ, c = fun a =>
          Pi.single k 1 - ∑ j, (Pi.single k 1 ⬝ᵥ (A a *ᵥ e a j)) • e a j := ⟨_, rfl⟩
      obtain ⟨w, hw⟩ : ∃ w : α → Fin r → ℝ,
          w = fun a => (√(c a ⬝ᵥ (A a *ᵥ c a)))⁻¹ • c a := ⟨_, rfl⟩
      have hcm : ∀ i, Measurable fun a => c a i := by
        intro i
        simp only [hc, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact measurable_const.sub (Finset.measurable_sum _ fun j _ =>
          (hqf (fun _ => Pi.single k 1) (fun a => e a j) (fun _ => measurable_const)
            (hem j)).mul (hem j i))
      have hwm : ∀ i, Measurable fun a => w a i := by
        intro i
        simp only [hw, Pi.smul_apply, smul_eq_mul]
        exact ((Real.continuous_sqrt.measurable.comp (hqf c c hcm hcm)).inv).mul (hcm i)
      refine ⟨fun a => Fin.snoc (e a) (w a), fun i => ?_, fun a ha => ?_⟩
      · refine Fin.lastCases (fun k' => ?_) (fun j k' => ?_) i
        · simp only [Fin.snoc_last]
          exact hwm k'
        · simp only [Fin.snoc_castSucc]
          exact hem j k'
      obtain ⟨ho, hz⟩ := he a ha
      have hsym : ∀ x y : Fin r → ℝ, x ⬝ᵥ (A a *ᵥ y) = y ⬝ᵥ (A a *ᵥ x) := fun x y => by
        rw [dotProduct_mulVec, ← mulVec_transpose, hs, dotProduct_comm]
      have hsum : ∀ k' : Fin r, n ≤ (k' : ℕ) →
          (∑ j, (Pi.single k 1 ⬝ᵥ (A a *ᵥ e a j)) • e a j) k' = 0 := fun k' hk' => by
        rw [Finset.sum_apply]
        exact Finset.sum_eq_zero fun j _ => by rw [Pi.smul_apply, hz j k' hk', smul_zero]
      have hck : c a k = 1 := by
        simp only [hc, Pi.sub_apply, Pi.single_eq_same, hsum k hk.ge, sub_zero]
      have hc2 : 1 ≤ ∑ j, c a j ^ 2 := by
        have := Finset.single_le_sum (f := fun j => c a j ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ k)
        rw [hck, one_pow] at this
        exact this
      have hq : 0 < c a ⬝ᵥ (A a *ᵥ c a) :=
        lt_of_lt_of_le (mul_pos hlo (by linarith)) (ha _)
      have hce : ∀ i, c a ⬝ᵥ (A a *ᵥ e a i) = 0 := fun i => by
        simp only [hc]
        rw [sub_dotProduct, sum_dotProduct]
        simp only [smul_dotProduct, ho, smul_eq_mul, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_self]
      have hww : w a ⬝ᵥ (A a *ᵥ w a) = 1 := by
        simp only [hw]
        rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
          ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hq.le, inv_mul_cancel₀ hq.ne']
      have hwe : ∀ i, w a ⬝ᵥ (A a *ᵥ e a i) = 0 := fun i => by
        simp only [hw]
        rw [smul_dotProduct, hce, smul_zero]
      refine ⟨fun i j => ?_, fun i k' hk' => ?_⟩
      · refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j <;>
          simp only [Fin.snoc_last, Fin.snoc_castSucc]
        · rw [hww]
          simp
        · rw [hwe]
          simp [(Fin.castSucc_lt_last j').ne']
        · rw [hsym, hwe]
          simp [(Fin.castSucc_lt_last i').ne]
        · rw [ho]
          simp [Fin.castSucc_inj]
      · refine Fin.lastCases ?_ (fun i' => ?_) i
        · have h1 : c a k' = 0 := by
            have h2 : k' ≠ k := fun h => by
              rw [h] at hk'
              omega
            simp only [hc, Pi.sub_apply, Pi.single_eq_of_ne h2, hsum k' (by omega), sub_self]
          simp only [Fin.snoc_last, hw, Pi.smul_apply, h1, smul_zero]
        · simp only [Fin.snoc_castSucc]
          exact hz i' k' (by omega)
  obtain ⟨e, hem, he⟩ := key r le_rfl
  refine ⟨fun a => Matrix.of fun k j => e a j k, fun i j => hem j i, fun a ha => ?_⟩
  ext i j
  rw [Matrix.mul_assoc]
  change e a i ⬝ᵥ (A a *ᵥ e a j) = (1 : Matrix (Fin r) (Fin r) ℝ) i j
  rw [(he a ha).1, Matrix.one_apply]

/-- A list of probability columns has `‖S₀c‖² ≤ q|c|²`. -/
private theorem dirU_list {l q : ℕ} [NeZero l] {u : ℝ} {S₀ : Matrix (Site l) (Fin q) ℝ}
    (hS : ProbList u S₀) (c : Fin q → ℝ) : ∑ x, (S₀ *ᵥ c) x ^ 2 ≤ q * ∑ i, c i ^ 2 := by
  obtain ⟨-, -, h0, h1⟩ := hS
  have h2 : ∀ x i, S₀ x i ≤ 1 := fun x i => by
    rw [← h1 i]
    exact Finset.single_le_sum (f := fun x => S₀ x i) (fun x _ => h0 x i) (Finset.mem_univ x)
  have h3 : ∀ x, ∑ i, S₀ x i ≤ q := fun x =>
    (Finset.sum_le_sum fun i _ => h2 x i).trans_eq (by simp)
  have h4 : ∀ x, (S₀ *ᵥ c) x ^ 2 ≤ q * ∑ i, S₀ x i * c i ^ 2 := fun x => by
    have h5 := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ (r := fun i => S₀ x i * c i)
      (f := fun i => S₀ x i) (g := fun i => S₀ x i * c i ^ 2) (fun i _ => h0 x i)
      (fun i _ => mul_nonneg (h0 x i) (sq_nonneg _)) (fun i _ => le_of_eq (by ring))
    exact h5.trans (mul_le_mul_of_nonneg_right (h3 x)
      (Finset.sum_nonneg fun i _ => mul_nonneg (h0 x i) (sq_nonneg _)))
  refine (Finset.sum_le_sum fun x _ => h4 x).trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, h1 i, one_mul]

/-- The thresholds on `u` of the union over the net. -/
private theorem dirU_thresh2 (a P : ℝ) (ha : 0 < a) : ∃ U : ℝ, ∀ u, U ≤ u →
    3 ≤ u ∧ 1 ≤ Real.log u ∧ a * (1 + Real.log u) ^ P ≤ u ^ (0.02 : ℝ) := by
  have h1 : Filter.Tendsto
      (fun y : ℝ => (Real.log a + 0.02) / y + P * (Real.log y / y)) Filter.atTop (nhds 0) := by
    have h2 : Filter.Tendsto (fun y : ℝ => Real.log y / y) Filter.atTop (nhds 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have h3 : Filter.Tendsto (fun y : ℝ => (Real.log a + 0.02) / y) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Filter.tendsto_id
    simpa using h3.add (h2.const_mul P)
  have h4 : Filter.Tendsto (fun x : ℝ => 1 + Real.log x) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_left _ 1 Real.tendsto_log_atTop
  have h5 := h4.eventually ((h1.eventually (eventually_le_nhds (show (0 : ℝ) < 0.02 by
    norm_num))).and (Filter.eventually_gt_atTop (0 : ℝ)))
  have hall := h5.and (Filter.eventually_ge_atTop (3 : ℝ))
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.1 hall
  refine ⟨U, fun u hu => ?_⟩
  obtain ⟨⟨e1, e2⟩, e3⟩ := hU u hu
  have hu0 : 0 < u := by linarith
  have hlog : 1 ≤ Real.log u := by
    rw [Real.le_log_iff_exp_le hu0]
    linarith [Real.exp_one_lt_d9]
  refine ⟨e3, hlog, ?_⟩
  have h6 : Real.log a + P * Real.log (1 + Real.log u) ≤ Real.log u * 0.02 := by
    have h7 := mul_le_mul_of_nonneg_right e1 e2.le
    have e4 : ((Real.log a + 0.02) / (1 + Real.log u) +
        P * (Real.log (1 + Real.log u) / (1 + Real.log u))) * (1 + Real.log u) =
          Real.log a + 0.02 + P * Real.log (1 + Real.log u) := by
      field_simp
    rw [e4] at h7
    linarith
  rw [Real.rpow_def_of_pos e2, Real.rpow_def_of_pos hu0]
  conv_lhs => rw [← Real.exp_log ha]
  rw [← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith)

/-- One unit without a return, §25.4 [sub:common-path-4], for fixed coefficients `D`: the bounds
`SpanAt` with `H/2` at the start give them at the end with `.4H`, and the lower bound loses the
factor `1 − α`, except for a joint failure `exp(−u/(1 + log u)^C)`. -/
theorem span_unit (p : GoodPar) (hp : 0 ∈ p.low) (hq : 0 ≤ p.q ∧ p.q < 1) (hk : 5 ≤ p.k)
    (κ C₁ α : ℝ) (hC₁ : 0 < C₁)
    (hα : 0 < α ∧ α ≤ 1 / 100) : ∃ C Ag ε H₀ : ℝ, 0 < C ∧ 0 < ε ∧ 1 ≤ H₀ ∧
    ∀ (l q r n : ℕ) [NeZero l] (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (u h E T e b lo H : ℝ) (m₀ : ℂ)
      (g : GridNodes n) (n₀ k₀ k₁ : ℕ)
      (H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ) (S₀ : Matrix (Site l) (Fin q) ℝ)
      (D : Matrix (Fin q) (Fin r) ℝ),
      NatScale ε l u h E T → g.MeshCond ((l : ℝ) ^ 2) Ag → n₀ ≤ k₀ → k₀ ≤ k₁ → k₁ ≤ n →
      physTime g h k₁ ≤ T → 0 ≤ physTime g h k₀ →
      physTime g h k₁ - physTime g h k₀ = 1 → StartOp κ k₀ H0 →
      ProbList u S₀ → r ≤ q → Dᵀ * D = 1 → b ≤ T → 0 < lo →
      Real.exp (-T) ≤ lo → H₀ ≤ H → H ≤ (1 + Real.log u) ^ C₁ →
      JointFailureBound (gridMeasure P) (gridPast k₀)
        {ω | SpanAt (nodeSt g u E n₀ (H0 ω) k₀ ω) S₀ D lo (H / 2) ∧
          GoodOn p m₀ e b g u E n₀ (H0 ω) k₀ k₁ ω ∧
          ¬ SpanAt (nodeSt g u E n₀ (H0 ω) k₁ ω) S₀ D ((1 - α) * lo) (0.4 * H)}
        (Real.exp (-(u / (1 + Real.log u) ^ C))) := by
  obtain ⟨Cd, Ag, εd, H₀, hCd, hεd, hH₀, hdir⟩ := dir_unit p hp hq hk κ C₁ α hC₁ hα
  obtain ⟨Cn, hCn, hnet⟩ := span_net α hα
  obtain ⟨U, hU⟩ := dirU_thresh2 (2 * Cn) Cd (by positivity)
  have hU1 : 0 < max U 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hε0 : 0 < min εd (max U 1)⁻¹ := lt_min hεd (inv_pos.2 hU1)
  refine ⟨Cd + 1, Ag, min εd (max U 1)⁻¹, H₀, by linarith, hε0, hH₀, ?_⟩
  intro l q r n _ Ωs _ P _ u h E T e b lo H m₀ g n₀ k₀ k₁ H0 S₀ D hN hmesh hn hk01 hk1n hT hk0
    hlen hstart hlist hrq hDD hbT hlo hloT hHH hHL Ev hEv
  have huU : max U 1 ≤ u := by
    refine le_trans ?_ hN.large
    rw [one_div, le_inv_comm₀ hU1 hε0]
    exact min_le_right _ _
  obtain ⟨hu3, hlog1, hpow⟩ := hU u ((le_max_left _ _).trans huU)
  have hu0 : 0 < u := by linarith
  have hγ : 0 < 1 / u := one_div_pos.2 hu0
  have hT0 : 0 ≤ T :=
    (mul_nonneg_iff_of_pos_left hε0).1 ((by linarith : (0 : ℝ) ≤ Real.log u).trans hN.log_small)
  have hN' : NatScale εd l u h E T := hN.mono hε0 (min_le_left _ _) hT0
  have hH0' : 0 ≤ H := by linarith
  obtain ⟨N, hNc, hN1, hNf⟩ := hnet r
  have hreal : ∀ ω, RealSym (H0 ω) := fun ω => (hstart.2 ω).1
  -- the Gram matrix at the start
  obtain ⟨U₀, hU₀⟩ : ∃ U₀ : Matrix (Site l) (Fin r) ℝ, U₀ = S₀ * D := ⟨_, rfl⟩
  obtain ⟨G₀, hG₀⟩ : ∃ G₀ : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ,
      G₀ = fun ω => (nodeSt g u E n₀ (H0 ω) k₀ ω).G := ⟨_, rfl⟩
  have hG₀m : Measurable[gridPast k₀] G₀ := by
    have h1 : Measurable[gridPast k₀] fun ω : GridSpace (Site l) n Ωs => nodePt g u n₀ k₀ ω := by
      have h2 := dirU_ptm (l := l) (Ωs := Ωs) g u hn
      let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k₀
      exact h2.prodMk measurable_const
    have h3 : Measurable[gridPast k₀] H0 := hstart.1
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k₀
    obtain ⟨-, -, h4⟩ := rootField_smooth' (l := l) E (1 / u) hγ
    have h5 := h4.comp ((h3.subtype_mk (h := hreal)).prodMk h1)
    simp only [Function.comp_def] at h5
    have e : G₀ = fun ω => stateG' (H0 ω) E (1 / u) (nodePt g u n₀ k₀ ω) := by
      rw [hG₀]
      funext ω
      exact (dirU_fields _ _ _ _).2.1
    rw [e]
    exact h5
  obtain ⟨B, hB⟩ : ∃ B : GridSpace (Site l) n Ωs → Matrix (Fin r) (Fin r) ℝ,
      B = fun ω => U₀ᵀ * (G₀ ω).map Complex.im * U₀ := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : GridSpace (Site l) n Ωs → Matrix (Fin r) (Fin r) ℝ,
      A = fun ω => (1 / 2 : ℝ) • (B ω + (B ω)ᵀ) := ⟨_, rfl⟩
  have hBm : ∀ i j, Measurable[gridPast k₀] fun ω => B ω i j := by
    intro i j
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k₀
    simp only [hB, Matrix.mul_apply, Matrix.map_apply]
    exact Finset.measurable_sum _ fun y _ => (Finset.measurable_sum _ fun x _ =>
      measurable_const.mul (Complex.measurable_im.comp
        ((measurable_pi_apply y).comp ((measurable_pi_apply x).comp hG₀m)))).mul measurable_const
  have hAm : ∀ i j, Measurable[gridPast k₀] fun ω => A ω i j := by
    intro i j
    have h1 := hBm i j
    have h2 := hBm j i
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k₀
    simp only [hA, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply]
    exact (h1.add h2).const_smul (1 / 2 : ℝ)
  have hAs : ∀ ω, (A ω)ᵀ = A ω := fun ω => by
    simp only [hA, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose,
      add_comm]
  have hquad : ∀ ω (c : Fin r → ℝ), c ⬝ᵥ (A ω *ᵥ c) = c ⬝ᵥ (B ω *ᵥ c) := fun ω c => by
    have h1 : c ⬝ᵥ ((B ω)ᵀ *ᵥ c) = c ⬝ᵥ (B ω *ᵥ c) := by
      rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
    simp only [hA]
    rw [smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, h1, smul_eq_mul]
    ring
  have hframe : ∃ M : GridSpace (Site l) n Ωs → Matrix (Fin r) (Fin r) ℝ,
      (∀ i j, Measurable[gridPast k₀] fun ω => M ω i j) ∧
        ∀ ω, (∀ c : Fin r → ℝ, lo * ∑ j, c j ^ 2 ≤ c ⬝ᵥ (A ω *ᵥ c)) →
          (M ω)ᵀ * A ω * M ω = 1 := by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k₀
    exact dirU_frame hAm hAs hlo
  obtain ⟨M, hMm, hM⟩ := hframe
  have hvm : ∀ y : Fin r → ℝ, Measurable[gridPast k₀] fun ω => (U₀ * M ω) *ᵥ y := by
    intro y
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k₀
    refine Measurable.of_eval fun x => ?_
    simp only [mulVec, dotProduct, Matrix.mul_apply]
    exact Finset.measurable_sum _ fun j _ => (Finset.measurable_sum _ fun i _ =>
      measurable_const.mul (hMm i j)).mul measurable_const
  -- one direction of the net
  obtain ⟨Bad, hBad⟩ : ∃ Bad : (Fin r → ℝ) → Set (GridSpace (Site l) n Ωs), Bad = fun y =>
      {ω | Rq (nodeSt g u E n₀ (H0 ω) k₀ ω) (realVec ((U₀ * M ω) *ᵥ y)) = 1 ∧
        ∑ x, ((U₀ * M ω) *ᵥ y) x ^ 2 ≤ u * Real.exp T ∧
        Real.sqrt (Fq (nodeSt g u E n₀ (H0 ω) k₀ ω) (realVec ((U₀ * M ω) *ᵥ y))) ≤ 0.51 * H ∧
        GoodOn p m₀ e b g u E n₀ (H0 ω) k₀ k₁ ω ∧
        ¬ ((∀ j, k₀ ≤ j → j ≤ k₁ →
            |Rq (nodeSt g u E n₀ (H0 ω) j ω) (realVec ((U₀ * M ω) *ᵥ y)) - 1| ≤ α / 3 ∧
            Real.sqrt (Fq (nodeSt g u E n₀ (H0 ω) j ω) (realVec ((U₀ * M ω) *ᵥ y))) ≤ H) ∧
          Real.sqrt (Fq (nodeSt g u E n₀ (H0 ω) k₁ ω) (realVec ((U₀ * M ω) *ᵥ y))) ≤
            0.37 * H)} := ⟨_, rfl⟩
  have hdirv : ∀ y ∈ N, gridMeasure P (Ev ∩ Bad y) ≤
      ENNReal.ofReal (Real.exp (-(u / (1 + Real.log u) ^ Cd))) * gridMeasure P Ev := by
    intro y _
    have h1 := hdir l n Ωs P u h E T e b H m₀ g n₀ k₀ k₁ H0 (fun ω => (U₀ * M ω) *ᵥ y) hN' hmesh
      hn hk01 hk1n hT hk0 hlen hstart (hvm y) hbT hHH hHL
    rw [hBad]
    exact h1 Ev hEv
  have hsub : Ev ∩ {ω | SpanAt (nodeSt g u E n₀ (H0 ω) k₀ ω) S₀ D lo (H / 2) ∧
        GoodOn p m₀ e b g u E n₀ (H0 ω) k₀ k₁ ω ∧
        ¬ SpanAt (nodeSt g u E n₀ (H0 ω) k₁ ω) S₀ D ((1 - α) * lo) (0.4 * H)} ⊆
      ⋃ y ∈ N, Ev ∩ Bad y := by
    rintro ω ⟨hωE, hsp, hG, hnot⟩
    by_contra hcon
    simp only [Set.mem_iUnion, Set.mem_inter_iff, hωE, true_and, not_exists] at hcon
    refine hnot ?_
    obtain ⟨d₀, hd₀⟩ : ∃ d₀ : RespData l, d₀ = nodeSt g u E n₀ (H0 ω) k₀ ω := ⟨_, rfl⟩
    obtain ⟨d₁, hd₁⟩ : ∃ d₁ : RespData l, d₁ = nodeSt g u E n₀ (H0 ω) k₁ ω := ⟨_, rfl⟩
    have hsrc0 : Stage.SrcRoot d₀ := hd₀ ▸ dirU_src (hreal ω) hγ (hG k₀ le_rfl hk01).1
    have hsrc1 : Stage.SrcRoot d₁ := hd₁ ▸ dirU_src (hreal ω) hγ (hG k₁ hk01 le_rfl).1
    have hmass : ∀ x, 0 < d₁.mass x := fun x => by
      obtain ⟨hm, hβ, hy, -⟩ := hsrc1
      exact mul_pos (div_pos hβ hm) (pow_pos (hy x) 2)
    rw [← hd₀] at hsp
    rw [← hd₁]
    have hward : ∀ c : Fin r → ℝ, Rq d₀ (colVec U₀ c) = c ⬝ᵥ (A ω *ᵥ c) := fun c => by
      have e1 : colVec U₀ c = realVec (U₀ *ᵥ c) := rfl
      have e2 : d₀.G = G₀ ω := by rw [hd₀, hG₀]
      rw [hquad, e1, dirU_ward hsrc0, e2]
      simp only [hB]
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec c U₀ᵀ, vecMul_transpose]
    have hsp' : ∀ c : Fin r → ℝ, lo * ∑ j, c j ^ 2 ≤ Rq d₀ (colVec U₀ c) ∧
        Real.sqrt (Fq d₀ (colVec U₀ c)) ≤ H / 2 * Rq d₀ (colVec U₀ c) := by
      intro c
      have h1 := hsp c
      rw [← hU₀] at h1
      exact h1
    have hMAM := hM ω fun c => by
      rw [← hward]
      exact (hsp' c).1
    have hcomp : ∀ z : Fin r → ℝ, colVec (U₀ * M ω) z = colVec U₀ (M ω *ᵥ z) := fun z => by
      funext x
      simp only [colVec, mulVec_mulVec]
    have hMz : ∀ z : Fin r → ℝ, (M ω *ᵥ z) ⬝ᵥ (A ω *ᵥ (M ω *ᵥ z)) = ∑ j, z j ^ 2 := fun z => by
      have h1 : (M ω *ᵥ z) ⬝ᵥ (A ω *ᵥ (M ω *ᵥ z)) = z ⬝ᵥ (((M ω)ᵀ * A ω * M ω) *ᵥ z) := by
        rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec z (M ω)ᵀ, vecMul_transpose]
      rw [h1, hMAM, one_mulVec]
      exact Finset.sum_congr rfl fun j _ => (sq _).symm
    have hzR : ∀ z : Fin r → ℝ, Rq d₀ (colVec (U₀ * M ω) z) = ∑ j, z j ^ 2 := fun z => by
      rw [hcomp, hward, hMz]
    have hpre : ∀ y ∈ N, |Rq d₁ (colVec (U₀ * M ω) y) - 1| ≤ α / 3 ∧
        Real.sqrt (Fq d₁ (colVec (U₀ * M ω) y)) ≤ 0.37 * H := by
      intro y hy
      have e1 : realVec ((U₀ * M ω) *ᵥ y) = colVec (U₀ * M ω) y := rfl
      have h1 : Rq d₀ (realVec ((U₀ * M ω) *ᵥ y)) = 1 := by rw [e1, hzR, hN1 y hy]
      have h2 : ∑ x, ((U₀ * M ω) *ᵥ y) x ^ 2 ≤ u * Real.exp T := by
        obtain ⟨c, hc⟩ : ∃ c : Fin q → ℝ, c = D *ᵥ (M ω *ᵥ y) := ⟨_, rfl⟩
        have e2 : (U₀ * M ω) *ᵥ y = S₀ *ᵥ c := by
          rw [hc, hU₀, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
        have e3 : ∑ i, c i ^ 2 = ∑ j, (M ω *ᵥ y) j ^ 2 := by
          have h3 : c ⬝ᵥ c = (M ω *ᵥ y) ⬝ᵥ (M ω *ᵥ y) := by
            rw [hc]
            conv_lhs => rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hDD, one_mulVec]
          simpa only [dotProduct, ← sq] using h3
        have h4 : lo * ∑ j, (M ω *ᵥ y) j ^ 2 ≤ 1 := by
          have h5 := (hsp' (M ω *ᵥ y)).1
          rwa [hward, hMz, hN1 y hy] at h5
        have h6 : ∑ j, (M ω *ᵥ y) j ^ 2 ≤ Real.exp T := by
          have h7 : ∑ j, (M ω *ᵥ y) j ^ 2 ≤ lo⁻¹ := by
            rw [inv_eq_one_div, le_div_iff₀ hlo, mul_comm]
            exact h4
          refine h7.trans ?_
          have h8 := inv_anti₀ (Real.exp_pos _) hloT
          rwa [← Real.exp_neg, neg_neg] at h8
        have h9 : (q : ℝ) ≤ u :=
          hlist.2.1.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith)
            (show (0.98 : ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one u))
        rw [e2]
        refine (dirU_list hlist c).trans ?_
        rw [e3]
        exact mul_le_mul h9 h6 (Finset.sum_nonneg fun _ _ => sq_nonneg _) hu0.le
      have h3 : Real.sqrt (Fq d₀ (realVec ((U₀ * M ω) *ᵥ y))) ≤ 0.51 * H := by
        have h4 := (hsp' (M ω *ᵥ y)).2
        rw [← hcomp, hzR, hN1 y hy, mul_one] at h4
        rw [e1]
        linarith
      have h5 := hcon y hy
      rw [hBad] at h5
      simp only [Set.mem_ofPred_eq, ← hd₀, ← hd₁] at h5
      have h6 : (∀ j, k₀ ≤ j → j ≤ k₁ →
            |Rq (nodeSt g u E n₀ (H0 ω) j ω) (realVec ((U₀ * M ω) *ᵥ y)) - 1| ≤ α / 3 ∧
            Real.sqrt (Fq (nodeSt g u E n₀ (H0 ω) j ω) (realVec ((U₀ * M ω) *ᵥ y))) ≤ H) ∧
          Real.sqrt (Fq d₁ (realVec ((U₀ * M ω) *ᵥ y))) ≤ 0.37 * H := by
        by_contra h7
        exact h5 ⟨h1, h2, h3, hG, h7⟩
      have h8 := (h6.1 k₁ hk01 le_rfl).1
      rw [← hd₁, e1] at h8
      have h9 := h6.2
      rw [e1] at h9
      exact ⟨h8, h9⟩
    have hres := hNf l d₀ d₁ (U₀ * M ω) H hmass hH0' hzR hpre
    intro c
    rw [← hU₀]
    obtain ⟨z, hz⟩ : ∃ z : Fin r → ℝ, z = ((M ω)ᵀ * A ω) *ᵥ c := ⟨_, rfl⟩
    have hMz' : M ω *ᵥ z = c := by
      rw [hz, mulVec_mulVec, mul_eq_one_comm.1 hMAM, one_mulVec]
    obtain ⟨h1, h2⟩ := hres z
    rw [hcomp, hMz'] at h1 h2
    have h3 : lo * ∑ j, c j ^ 2 ≤ ∑ j, z j ^ 2 := by
      have h4 := (hsp' c).1
      rw [hward, ← hMz', hMz, hMz'] at h4
      exact h4
    have hz0 : 0 ≤ ∑ j, z j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h5 := (abs_le.1 h1).1
    have h6 : (1 - α) * ∑ j, z j ^ 2 ≤ Rq d₁ (colVec U₀ c) := by linarith
    refine ⟨?_, ?_⟩
    · have h7 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 1 - α by linarith [hα.2])
      rw [mul_assoc]
      exact h7.trans h6
    · refine h2.trans ?_
      have h7 := mul_le_mul_of_nonneg_right (show (0.99 : ℝ) ≤ 1 - α by linarith [hα.2]) hz0
      have h8 := mul_le_mul_of_nonneg_left (h7.trans h6) (show 0 ≤ 0.4 * H by positivity)
      have h9 := mul_nonneg hH0' hz0
      linarith
  -- the union over the net
  have hcard : (N.card : ℝ) * Real.exp (-(u / (1 + Real.log u) ^ Cd)) ≤
      Real.exp (-(u / (1 + Real.log u) ^ (Cd + 1))) := by
    have hy : 0 < 1 + Real.log u := by linarith
    have hQ : 0 < (1 + Real.log u) ^ Cd := Real.rpow_pos_of_pos hy _
    have hr98 : (r : ℝ) ≤ u ^ (0.98 : ℝ) := (Nat.cast_le.2 hrq).trans hlist.2.1
    have h1 : (N.card : ℝ) ≤ Real.exp (Cn * u ^ (0.98 : ℝ)) :=
      hNc.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hr98 hCn.le))
    refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h2 : 2 * (Cn * u ^ (0.98 : ℝ)) ≤ u / (1 + Real.log u) ^ Cd := by
      rw [le_div_iff₀ hQ]
      have h3 := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hu0.le (0.98 : ℝ))
      have e : u ^ (0.98 : ℝ) * u ^ (0.02 : ℝ) = u := by
        rw [← Real.rpow_add hu0]
        norm_num
      rw [e] at h3
      linarith
    have h4 : u / (1 + Real.log u) ^ (Cd + 1) ≤ u / (1 + Real.log u) ^ Cd / 2 := by
      rw [Real.rpow_add hy, Real.rpow_one, ← div_div]
      exact div_le_div_of_nonneg_left (div_nonneg hu0.le hQ.le) two_pos (by linarith)
    linarith
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum hdirv).trans ?_))
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  refine mul_le_mul_left ?_ _
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hcard

end AndersonEdge
