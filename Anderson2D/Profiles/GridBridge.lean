module

public import Anderson2D.Profiles.GridExp

/-!
# The experiment on the clock grid: facts and the bridge to real time

The mass of the exposed law, the shift law, the strengths, the unitarity and measurability of the
aggregate state, the state at node zero, and the bridge between node expectations and real-time
means at a fixed copy count.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Variation

open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

/-! ### The shift law and the cell law -/

section ShiftLawFacts

variable {χ : ℝ → ℝ}

/-- A shift cutoff takes values in `[0, 1]`. -/
private theorem gb_chi_mem (hχ : IsShiftCutoff χ) (y : ℝ) : 0 ≤ χ y ∧ χ y ≤ 1 := by
  have hz : ∀ y, 1 < |y| → χ y = 0 := hχ.2.2.2.2
  have habs : χ |y| = χ y := by
    rcases le_or_gt 0 y with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, hχ.1]
  rw [← habs]
  have h0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 le_rfl
  have ha : |y| ∈ Set.Ici (0 : ℝ) := abs_nonneg y
  have h2 : |y| + 2 ∈ Set.Ici (0 : ℝ) := by simp only [Set.mem_Ici]; positivity
  constructor
  · have := hχ.2.2.1 ha h2 (by linarith)
    rw [hz _ (by rw [abs_of_nonneg (by simp only [Set.mem_Ici] at h2; exact h2)]; linarith
      [abs_nonneg y])] at this
    exact this
  · have := hχ.2.2.1 h0 ha (abs_nonneg y)
    rwa [hχ.2.2.2.1 0 (by norm_num)] at this

/-- The Cauchy law centred at `0` charges every interval `[-t, t]` with `t > 0`. -/
private theorem gb_cauchy_Icc_ne {t : ℝ} (ht : 0 < t) (b : ℝ≥0) :
    cauchyMeasure 0 b (Set.Icc (-t) t) ≠ 0 := by
  rcases eq_or_ne b 0 with hb | hb
  · subst hb
    rw [cauchyMeasure_zero_scale, Measure.dirac_apply' _ measurableSet_Icc,
      Set.indicator_of_mem (show (0 : ℝ) ∈ Set.Icc (-t) t from ⟨by linarith, ht.le⟩)]
    simp
  · rw [cauchyMeasure_of_scale_ne_zero 0 hb, Ne, withDensity_apply_eq_zero'
      (measurable_cauchyPDF 0 b).aemeasurable]
    have : {x : ℝ | cauchyPDF 0 b x ≠ 0} ∩ Set.Icc (-t) t = Set.Icc (-t) t := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_iff_right_iff_imp]
      intro _
      rw [cauchyPDF_def, Ne, ENNReal.ofReal_eq_zero, not_le]
      exact cauchyPDF_pos 0 hb x
    rw [this, Real.volume_Icc]
    simp [ht]

/-- The law `ν_b` of (37.3) [ph:shift] is a probability law for every cutoff. -/
private theorem gb_shiftLaw_prob (hχ : IsShiftCutoff χ) (A : ℝ) (b : ℝ≥0) :
    IsProbabilityMeasure (shiftLaw χ A b) := by
  have hne : ((cauchyMeasure 0 b).withDensity fun y => ENNReal.ofReal (χ (y / A))) Set.univ ≠
      0 := by
    intro h0
    rcases eq_or_ne A 0 with hA | hA
    · rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h0
      simp only [hA, div_zero, hχ.2.2.2.1 0 (by norm_num), ENNReal.ofReal_one,
        lintegral_const, one_mul, measure_univ] at h0
      exact one_ne_zero h0
    have hA' : 0 < |A| := abs_pos.2 hA
    have h1 := measure_mono_null (Set.subset_univ (Set.Icc (-(|A| / 2)) (|A| / 2))) h0
    rw [withDensity_apply _ measurableSet_Icc,
      setLIntegral_congr_fun measurableSet_Icc (g := fun _ => 1) (fun y hy => by
        simp only
        rw [hχ.2.2.2.1 (y / A) (by
          rw [abs_div, div_le_iff₀ hA']
          have := abs_le.2 ⟨hy.1, hy.2⟩
          linarith), ENNReal.ofReal_one])] at h1
    simp only [lintegral_const, one_mul, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter] at h1
    exact gb_cauchy_Icc_ne (by linarith) b h1
  have hnt : ((cauchyMeasure 0 b).withDensity fun y => ENNReal.ofReal (χ (y / A))) Set.univ ≠
      ⊤ := by
    rw [withDensity_apply _ MeasurableSet.univ]
    refine ne_top_of_le_ne_top (b := ∫⁻ _ in Set.univ, 1 ∂(cauchyMeasure 0 b)) (by simp) ?_
    refine lintegral_mono fun y => ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (gb_chi_mem hχ _).2
  refine ⟨?_⟩
  unfold shiftLaw
  simp only [smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hne hnt

end ShiftLawFacts

section CellMass

/-- The product of `N(0, M⁻¹)` laws has the density `φ_M` with respect to Lebesgue measure. -/
private theorem gb_pi_gauss {ι : Type*} [Fintype ι] {M : ℝ} (hM : 0 < M) :
    Measure.pi (fun _ : ι => gaussianReal 0 (Real.toNNReal M⁻¹)) =
      volume.withDensity fun y => ENNReal.ofReal (gaussDens M y) := by
  have hv : Real.toNNReal M⁻¹ ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]; positivity
  set v := Real.toNNReal M⁻¹
  refine Measure.pi_eq fun s hs => ?_
  have hpi : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  have key : (Set.univ.pi s).indicator
      (fun z : ι → ℝ => ENNReal.ofReal (∏ i, gaussianPDFReal 0 v (z i))) =
      fun z => ENNReal.ofReal (∏ i, (s i).indicator (gaussianPDFReal 0 v) (z i)) := by
    funext z
    by_cases hz : z ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hz]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (hz i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hz]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hz
      obtain ⟨i, hi⟩ := hz
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _),
        ENNReal.ofReal_zero]
  have hint : ∀ i, Integrable ((s i).indicator (gaussianPDFReal 0 v)) :=
    fun i => (integrable_gaussianPDFReal 0 v).indicator (hs i)
  have hnn : ∀ i x, 0 ≤ (s i).indicator (gaussianPDFReal 0 v) x :=
    fun i x => Set.indicator_nonneg (fun y _ => gaussianPDFReal_nonneg 0 v y) x
  simp only [gaussDens]
  rw [withDensity_apply _ hpi, ← lintegral_indicator hpi, key,
    ← ofReal_integral_eq_lintegral_ofReal
      (show Integrable _ (volume : Measure (ι → ℝ)) from Integrable.fintype_prod hint)
      (Filter.Eventually.of_forall fun z => Finset.prod_nonneg fun i _ => hnn i (z i)),
    integral_fintype_prod_volume_eq_prod,
    ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg (hnn i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [gaussianReal_apply 0 hv, ← lintegral_indicator (hs i),
    ofReal_integral_eq_lintegral_ofReal (hint i) (Filter.Eventually.of_forall (hnn i))]
  congr 1
  funext x
  by_cases hx : x ∈ s i
  · simp [Set.indicator_of_mem hx, gaussianPDF]
  · simp [Set.indicator_of_notMem hx]

variable {χ : ℝ → ℝ}

/-- The conditioned total shift of (37.3) is a probability measure once `C σ / d ≤ 1/2`, with
`C` the constant of (38.26). -/
private theorem gb_totalShift_prob (hχ : IsShiftCutoff χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (b : Fin n → ℝ≥0) (σ A d : ℝ), 0 < A → 0 < d →
      (∑ k, (b k : ℝ)) ≤ σ → σ ≤ A → C * (σ / d) ≤ 1 / 2 →
      IsProbabilityMeasure (totalShiftLaw χ A d b) := by
  obtain ⟨C, hC, H⟩ := shift_sum_tail hχ
  refine ⟨C, hC, fun n b σ A d hA hd hsum hσA hsmall => ?_⟩
  have := fun k => gb_shiftLaw_prob hχ A (b k)
  have hmeas : Measurable fun y : Fin n → ℝ => ∑ k, y k :=
    Finset.measurable_sum _ fun k _ => measurable_pi_apply k
  set ν := (Measure.pi fun k => shiftLaw χ A (b k)).map fun y => ∑ k, y k with hν
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).2 inferInstance
  obtain ⟨htail, -⟩ := H n b σ A d hA hsum hσA hd Finset.univ
  set S : Set ℝ := {x | |x| ≤ d} with hS
  have hSm : MeasurableSet S := measurableSet_le continuous_abs.measurable measurable_const
  have hhalf : 1 / 2 ≤ ν.real S := by
    have hc : ν.real Sᶜ ≤ 1 / 2 := by
      have : ν.real Sᶜ =
          (Measure.pi fun k => shiftLaw χ A (b k)).real {y | d < |∑ k ∈ Finset.univ, y k|} := by
        unfold Measure.real
        congr 1
        rw [hν, Measure.map_apply hmeas hSm.compl]
        congr 1
        ext y
        simp [hS]
      rw [this]
      exact htail.trans ((mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le).trans hsmall)
    rw [probReal_compl_eq_one_sub hSm] at hc
    linarith
  have hpos : ν S ≠ 0 := by
    intro h0
    have : ν.real S = 0 := by simp [Measure.real, h0]
    linarith
  exact cond_isProbabilityMeasure_of_finite hpos (measure_ne_top _ _)

/-- `C σ / d_* ≤ 1/2` and `σ ≤ A_*` for large `M`. -/
private theorem gb_scales {C : ℝ} (hC : 0 < C) :
    ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → 1 ≤ M ∧ markProb M ≤ shiftCut M ∧
      C * (markProb M / totalCut M) ≤ 1 / 2 := by
  obtain ⟨Ms, hMs⟩ := scales_eventually 1 one_pos (1 / 10) (by norm_num) le_rfl
  have hev : ∀ᶠ M : ℝ in Filter.atTop, 2 * C ≤ M ^ (9 / 20 : ℝ) ∧ 1 ≤ M ∧ Ms ≤ M :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 20)).eventually_ge_atTop (2 * C)).and
      ((Filter.eventually_ge_atTop (1 : ℝ)).and (Filter.eventually_ge_atTop Ms))
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.1 hev
  refine ⟨M₁, fun M hM => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hM₁ M hM
  refine ⟨h2, (hMs M h3).1, ?_⟩
  have hM0 : 0 < M := by linarith
  have hP : M ^ (1 / 2 : ℝ) ≤ transP M := by
    rw [transP_eq_rpow hM0]
    exact Real.rpow_le_rpow_of_exponent_le h2 (by norm_num)
  have hP0 : 0 < M ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hM0 _
  have h1' : markProb M ≤ (M ^ (1 / 2 : ℝ))⁻¹ := by
    unfold markProb
    rw [Real.exp_neg]
    refine inv_anti₀ hP0 ?_
    linarith [Real.add_one_le_exp (transP M)]
  have h2' : (M ^ (1 / 2 : ℝ))⁻¹ / totalCut M = (M ^ (9 / 20 : ℝ))⁻¹ := by
    unfold totalCut
    rw [Real.rpow_neg hM0.le, div_inv_eq_mul, ← Real.rpow_neg hM0.le,
      ← Real.rpow_add hM0]
    norm_num
    exact Real.rpow_neg hM0.le _
  have hcut : 0 < totalCut M := Real.rpow_pos_of_pos hM0 _
  have h9 : 0 < M ^ (9 / 20 : ℝ) := Real.rpow_pos_of_pos hM0 _
  calc C * (markProb M / totalCut M) ≤ C * ((M ^ (1 / 2 : ℝ))⁻¹ / totalCut M) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1' hcut.le) hC.le
    _ = C * (M ^ (9 / 20 : ℝ))⁻¹ := by rw [h2']
    _ ≤ 1 / 2 := by
        rw [← div_eq_mul_inv, div_le_iff₀ h9]; linarith

/-- A cell with its status has the mass of the cell law when the status law is a probability law
(Lemma 24 [ph:law]). -/
private theorem gb_cellState_mass {Lc : ℕ} (μ : Measure (Bool × CellCoord Lc))
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν] :
    cellStateLaw μ ν Set.univ = μ Set.univ := by
  have hf : MeasurableSet {p : Bool × CellCoord Lc | p.1 = false} :=
    measurableSet_eq_fun measurable_fst measurable_const
  have hd : Disjoint {p : Bool × CellCoord Lc | p.1 = true} {p | p.1 = false} :=
    Set.disjoint_left.2 fun p h1 h2 => by simp_all
  have hu : {p : Bool × CellCoord Lc | p.1 = true} ∪ {p | p.1 = false} = Set.univ := by
    ext p; cases p.1 <;> simp
  rw [cellStateLaw, add_apply, ← Set.univ_prod_univ, Measure.prod_prod,
    Measure.prod_prod]
  simp only [measure_univ, mul_one, Measure.restrict_apply_univ]
  rw [← measure_union hd hf, hu]

/-- For large `M` and every admissible cell choice the cell law has mass at most one (the completion
clause of Lemma 24 [ph:law]). -/
private theorem gb_cell_mass (hχ : IsShiftCutoff χ) (κ C₀ C c D₁ D₂ Db : ℝ)
    (hκ : 0 < κ) (hC₀ : 0 ≤ C₀) (hC : 0 < C) (hc : 0 < c) (hD₁ : C₀ + 5 < D₁)
    (hD₂ : 2 * C₀ + 5 ≤ D₂) (hDb : 4 ≤ Db) :
    ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∀ cc : CellChoice (cellSide M), CellAdmissible κ C₀ C c M cc →
      stdCellLaw χ M D₁ D₂ Db cc Set.univ ≤ 1 := by
  obtain ⟨M₂, h₂⟩ := completion_recovers hχ κ C₀ C c D₁ D₂ Db hκ hC₀ hC hc hD₁ hD₂ hDb
  obtain ⟨Ct, hCt, hT⟩ := gb_totalShift_prob hχ
  obtain ⟨M₃, h₃⟩ := gb_scales hCt
  refine ⟨max M₂ M₃, fun M hM cc hadm => ?_⟩
  obtain ⟨hM1, hσA, hσd⟩ := h₃ M ((le_max_right _ _).trans hM)
  have hM0 : 0 < M := by linarith
  have hrec := h₂ M ((le_max_left _ _).trans hM) cc hadm
  have hσ0 : 0 ≤ markProb M := (Real.exp_pos _).le
  have hG := gb_pi_gauss (ι := CellSlot (cellSide M)) hM0
  have hTp : IsProbabilityMeasure (totalShiftLaw χ (shiftCut M) (totalCut M) cc.b) :=
    hT cc.n cc.b (markProb M) (shiftCut M) (totalCut M) (Real.rpow_pos_of_pos hM0 _)
      (Real.rpow_pos_of_pos hM0 _) hadm.strengths.le hσA hσd
  have hcm : cellCompleted (cellSide M) χ M D₁ D₂ Db cc Set.univ =
      cellMarked (cellSide M) D₁ D₂ Db cc Set.univ := by
    rw [cellCompleted, Measure.map_apply (density_rootShift_meas _) MeasurableSet.univ,
      Set.preimage_univ, ← Set.univ_prod_univ, Measure.prod_prod,
      measure_univ (μ := totalShiftLaw χ (shiftCut M) (totalCut M) cc.b), mul_one]
  have h1 : volume.withDensity (fun y => ENNReal.ofReal
      (markProb M * markedDens (cellSide M) D₁ D₂ Db cc y)) Set.univ ≤
      ENNReal.ofReal (markProb M) * cellMarked (cellSide M) D₁ D₂ Db cc Set.univ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    simp only [ENNReal.ofReal_mul hσ0]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    gcongr
    exact (lintegral_mono fun y => ENNReal.ofReal_toReal_le).trans Measure.lintegral_rnDeriv_le
  have h2 := congrArg (fun m : Measure (CellCoord (cellSide M)) => m Set.univ) hrec
  simp only [add_apply, smul_apply, smul_eq_mul, hcm] at h2
  rw [← hG, Measure.pi_univ] at h2
  simp only [measure_univ, Finset.prod_const_one] at h2
  rw [stdCellLaw, cellLaw, add_apply, ← Set.univ_prod_univ, Measure.prod_prod,
    Measure.prod_prod]
  simp only [measure_univ, one_mul]
  calc _ ≤ ENNReal.ofReal (markProb M) * cellMarked (cellSide M) D₁ D₂ Db cc Set.univ +
        volume.withDensity (fun y => ENNReal.ofReal (gaussDens M y -
          markProb M * completedDens (cellSide M) χ M D₁ D₂ Db cc y)) Set.univ := by
        gcongr
    _ = 1 := h2

end CellMass

section Laws

/-- The bump laws of the boundary layer are finite measures (Lemma 24 [ph:law]). -/
private theorem gb_bumpLaw_fin (w : ℝ) : IsFiniteMeasure (bumpLaw w) := by
  obtain ⟨h1, -, -, -⟩ := bumpF_spec
  have hi : Integrable bumpF := Integrable.of_integral_ne_zero (by rw [h1]; exact one_ne_zero)
  have hi' : Integrable fun y : ℝ => bumpF (y / w) / w := by
    by_cases hw : w = 0
    · simp only [hw, div_zero]; exact integrable_zero _ _ _
    · exact (hi.comp_div hw).div_const w
  exact isFiniteMeasure_withDensity_ofReal hi'.2

/-- The cell law of Lemma 24 [ph:law] is a finite measure at every cell choice. -/
private theorem gb_cell_fin (χ : ℝ → ℝ) (M D₁ D₂ Db : ℝ) (cc : CellChoice (cellSide M)) :
    IsFiniteMeasure (stdCellLaw χ M D₁ D₂ Db cc) := by
  have hb : ∀ w, IsFiniteMeasure (bumpLaw w) := gb_bumpLaw_fin
  have hu : ∀ r, IsFiniteMeasure (unifLaw r) := fun r => by unfold unifLaw; infer_instance
  have hcm : IsFiniteMeasure (cellMarked (cellSide M) D₁ D₂ Db cc) := by
    unfold cellMarked markedLaw markedPrior boundaryLaw; infer_instance
  have hp : 0 ≤ markProb M := (Real.exp_pos _).le
  have h1 : IsFiniteMeasure (volume.withDensity fun y : CellCoord (cellSide M) =>
      ENNReal.ofReal (markProb M * markedDens (cellSide M) D₁ D₂ Db cc y)) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc ∫⁻ y, ENNReal.ofReal (markProb M * markedDens (cellSide M) D₁ D₂ Db cc y)
        ≤ ∫⁻ y, ENNReal.ofReal (markProb M) *
            (cellMarked (cellSide M) D₁ D₂ Db cc).rnDeriv volume y :=
          lintegral_mono fun y => by
            rw [ENNReal.ofReal_mul hp]
            exact mul_le_mul_right ENNReal.ofReal_toReal_le _
      _ = ENNReal.ofReal (markProb M) *
            ∫⁻ y, (cellMarked (cellSide M) D₁ D₂ Db cc).rnDeriv volume y :=
          lintegral_const_mul _ (Measure.measurable_rnDeriv _ _)
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          ((Measure.lintegral_rnDeriv_le).trans_lt (measure_lt_top _ _))
  have hgi : Integrable (gaussDens (ι := CellSlot (cellSide M)) M) :=
    show Integrable _ (volume : Measure (CellSlot (cellSide M) → ℝ)) from
      Integrable.fintype_prod fun _ => integrable_gaussianPDFReal 0 _
  have hg : IsFiniteMeasure (volume.withDensity fun y : CellCoord (cellSide M) =>
      ENNReal.ofReal (gaussDens M y)) := isFiniteMeasure_withDensity_ofReal hgi.2
  have hle : volume.withDensity (fun y : CellCoord (cellSide M) => ENNReal.ofReal
      (gaussDens M y - markProb M * completedDens (cellSide M) χ M D₁ D₂ Db cc y)) ≤
      volume.withDensity fun y => ENNReal.ofReal (gaussDens M y) :=
    withDensity_mono (ae_of_all _ fun y => ENNReal.ofReal_le_ofReal (by
      have : 0 ≤ markProb M * completedDens (cellSide M) χ M D₁ D₂ Db cc y :=
        mul_nonneg hp ENNReal.toReal_nonneg
      linarith))
  have h2 := isFiniteMeasure_of_le _ hle
  unfold stdCellLaw cellLaw
  infer_instance

/-- Almost surely under the exposed law every strength is `0` or the marking probability
(Lemma 24 [ph:law]). -/
private theorem gb_law_marks (e : Experiment) :
    ∀ᵐ w ∂e.law, ∀ x, w.2 x = 0 ∨ w.2 x = markProb e.M := by
  have := gb_cell_fin e.χ e.M e.D₁ e.D₂ e.Db e.cc
  set μ := stdCellLaw e.χ e.M e.D₁ e.D₂ e.Db e.cc with hμ
  have hs : IsFiniteMeasure (cellStateLaw μ (Measure.dirac ((1 : ℝ), (0 : ℝ)))) := by
    unfold cellStateLaw; infer_instance
  have hset : MeasurableSet {w : e.Sample | ∀ x, w.2 x = 0 ∨ w.2 x = markProb e.M} := by
    have : {w : e.Sample | ∀ x, w.2 x = 0 ∨ w.2 x = markProb e.M} =
        ⋂ x, ({w : e.Sample | w.2 x = 0} ∪ {w | w.2 x = markProb e.M}) := by ext; simp
    rw [this]
    exact MeasurableSet.iInter fun x => (measurableSet_eq_fun
      ((measurable_pi_apply x).comp measurable_snd) measurable_const).union
      (measurableSet_eq_fun ((measurable_pi_apply x).comp measurable_snd) measurable_const)
  unfold Experiment.law stdExposed exposedLaw
  rw [ae_map_iff (exposedMap_measurable _ _ _ _ _).aemeasurable hset]
  have hcell : ∀ᵐ q ∂(cellStateLaw μ (Measure.dirac ((1 : ℝ), (0 : ℝ)))),
      q.1.1 = true → q.2.1 = 1 := by
    unfold cellStateLaw
    rw [ae_add_measure_iff]
    constructor
    · have h1 : ∀ᵐ u ∂(Measure.dirac ((1 : ℝ), (0 : ℝ))), u.1 = 1 := by
        rw [ae_dirac_iff (measurableSet_eq_fun measurable_fst measurable_const)]
      filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := μ.restrict {p | p.1 = true})
        (ν := Measure.dirac ((1 : ℝ), (0 : ℝ)))).ae h1] with q hq _
      exact hq
    · have h2 : ∀ᵐ p ∂(μ.restrict {p | p.1 = false}), p.1 = false :=
        ae_restrict_mem (measurableSet_eq_fun measurable_fst measurable_const)
      filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ.restrict {p | p.1 = false})
        (ν := Measure.dirac ((0 : ℝ), (0 : ℝ)))).ae h2] with q hq h
      rw [hq] at h
      exact absurd h (by simp)
  have hpi : ∀ᵐ q ∂(Measure.pi fun _ : candSet e.N (candPeriod e.M) e.c₀ =>
      cellStateLaw μ (Measure.dirac ((1 : ℝ), (0 : ℝ)))),
      ∀ c, (q c).1.1 = true → (q c).2.1 = 1 := by
    rw [ae_all_iff]
    intro c
    rw [ae_iff] at hcell ⊢
    exact Measure.pi_eval_preimage_null
      (fun _ : candSet e.N (candPeriod e.M) e.c₀ =>
        cellStateLaw μ (Measure.dirac ((1 : ℝ), (0 : ℝ)))) (i := c) hcell
  have hprod := (Measure.quasiMeasurePreserving_fst (μ := Measure.pi fun _ : candSet e.N
      (candPeriod e.M) e.c₀ => cellStateLaw μ (Measure.dirac ((1 : ℝ), (0 : ℝ))))
      (ν := Measure.pi fun _ : Site e.N => gaussianReal 0 (Real.toNNReal e.M⁻¹))).ae hpi
  filter_upwards [hprod] with q hq x
  unfold exposedMap
  simp only
  split_ifs with h1 h2
  · right; rw [hq _ h2]; ring
  · left; rfl
  · left; rfl

end Laws

/-! ### Measurability of the state -/

section StateMeas

variable {α : Type*} [MeasurableSpace α]

/-- The determinant of a measurably parametrised complex matrix is measurable. -/
private theorem gb_meas_det {ι : Type*} [Fintype ι] [DecidableEq ι] (M : α → Matrix ι ι ℂ)
    (hM : ∀ i j, Measurable fun t => M t i j) : Measurable fun t => (M t).det := by
  simp only [Matrix.det_apply']
  refine Finset.measurable_sum _ fun σ _ => ?_
  refine Measurable.mul measurable_const ?_
  exact Finset.measurable_prod _ fun i _ => hM _ _

/-- The entries of the inverse of a measurably parametrised complex matrix are measurable. -/
private theorem gb_meas_inv {ι : Type*} [Fintype ι] [DecidableEq ι] (M : α → Matrix ι ι ℂ)
    (hM : ∀ i j, Measurable fun t => M t i j) (i j : ι) : Measurable fun t => (M t)⁻¹ i j := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  refine Measurable.mul (gb_meas_det M hM).inv ?_
  simp only [Matrix.adjugate_apply]
  refine gb_meas_det _ fun a b => ?_
  by_cases h : a = j
  · simp [Matrix.updateRow_apply, h]
  · simp only [Matrix.updateRow_apply, h, ite_false]
    exact hM a b

variable {N : ℕ} [NeZero N]

/-- The entries of the scattering matrix of §37.2.1 [step:SC1] are measurable in the parameters
of the Hamiltonian and of the strengths. -/
private theorem gb_meas_scat (H : α → Matrix (Site N) (Site N) ℝ) (a : α → Site N → ℝ)
    (E : ℝ) (hH : ∀ i j, Measurable fun t => H t i j) (ha : ∀ x, Measurable fun t => a t x)
    (i j : Site N) : Measurable fun t => scatMatrix (H t) (a t) E 0 i j := by
  have hA : ∀ i j, Measurable fun t => scatArg (H t) (a t) E 0 i j := by
    intro i j
    by_cases h : i = j
    · subst h
      simp only [scatArg, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
        Matrix.one_apply_eq, Matrix.diagonal_apply_eq, smul_eq_mul]
      have := hH i i
      have := ha i
      fun_prop
    · simp only [scatArg, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
        Matrix.one_apply_ne h, Matrix.diagonal_apply_ne _ h, smul_eq_mul]
      have := hH i j
      fun_prop
  have hG := gb_meas_inv _ hA
  simp only [scatMatrix, scatResolvent_eq, Matrix.add_apply, Matrix.smul_apply,
    Matrix.mul_diagonal, Matrix.diagonal_mul, smul_eq_mul, Matrix.one_apply]
  have hs : ∀ x, Measurable fun t => (((Real.sqrt (a t x) : ℝ)) : ℂ) := fun x =>
    Complex.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp (ha x))
  by_cases h : i = j
  · subst h
    simp only [ite_true]
    exact measurable_const.add (measurable_const.mul (((hs i).mul (hG i i)).mul (hs i)))
  · simp only [h, ite_false]
    exact measurable_const.add (measurable_const.mul (((hs i).mul (hG i j)).mul (hs j)))

end StateMeas

section ExpMeas

variable (e : Experiment)

/-- The entries of the Hamiltonian after the closures `A` are measurable in the sample and the
shifts (§37.2.1 [step:SC1]). -/
private theorem gb_ham_meas (A : Finset (Fin e.m)) (i j : Site e.N) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) =>
      physHam (torusHam e.N p.1.1) p.1.2 (e.closed A) (p.2 ∘ e.lab) i j := by
  simp only [physHam, torusHam, Matrix.add_apply, Matrix.map_apply, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst h
    simp only [ite_true]
    refine (measurable_const.add ((measurable_pi_apply i).comp
      (measurable_fst.comp measurable_fst))).add (Finset.measurable_sum _ fun k _ => ?_)
    simp only [Function.comp_apply]
    by_cases hc : (i, k) ∈ e.closed A
    · simp only [hc, ite_true]
      exact ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).mul
        ((measurable_pi_apply (e.lab (i, k))).comp measurable_snd)
    · simp only [hc, ite_false]
      exact measurable_const
  · simp only [h, ite_false]
    exact measurable_const

/-- The remaining strengths `a_x = σ_x t_x` are measurable in the sample (§37.2.1 [step:SC1]). -/
private theorem gb_abs_meas (A : Finset (Fin e.m)) (x : Site e.N) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) => physAbsorb p.1.2 e.τ (e.closed A) x := by
  simp only [physAbsorb]
  exact ((measurable_pi_apply x).comp (measurable_snd.comp measurable_fst)).mul measurable_const

/-- The entries of the aggregate state are measurable in the sample and the shifts
(§37.2.1 [step:SC1]). -/
private theorem gb_state_meas (A : Finset (Fin e.m)) (i k : Site e.N) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) => e.state p.1 A p.2 i k :=
  gb_meas_scat _ _ e.cc.E (gb_ham_meas e A) (gb_abs_meas e A) i k

end ExpMeas

section ClockMeas

variable {m n : ℕ}

/-- The seed of node `k` is measurable for the past of every node `j ≥ k`. -/
private theorem gb_seed_meas {j k : ℕ} (h : k ≤ j) :
    Measurable[clockPast (Fin 1) n m j] fun ω : ClockSpace (Fin 1) n m => clockSeedAt ω k := by
  unfold clockSeedAt
  by_cases hk : k < n + 1
  · simp only [dite_eq_left hk]
    exact measurable_iff_comap_le.2
      (le_sup_of_le_left (le_iSup₂_of_le (⟨k, hk⟩ : Fin (n + 1)) h le_rfl))
  · simp only [dite_eq_right hk]
    exact measurable_const

/-- The coin of copy `a` on step `i` is measurable for the past of every node `j > i`. -/
private theorem gb_coin_meas {i j : ℕ} (h : i < j) (a : Fin m) :
    Measurable[clockPast (Fin 1) n m j] fun ω : ClockSpace (Fin 1) n m => clockCoin ω i a :=
  (measurable_pi_apply a).comp
    (measurable_fst.comp (gb_seed_meas (Nat.succ_le_of_lt h)))

/-- Membership of copy `a` in the rung set at node `i` is an event of the past of every node
`j ≥ i`. -/
private theorem gb_mem_rung_meas {i j : ℕ} (h : i ≤ j) (a : Fin m) :
    MeasurableSet[clockPast (Fin 1) n m j]
      {ω : ClockSpace (Fin 1) n m | a ∈ clockRung ω i} := by
  have hunion : {ω : ClockSpace (Fin 1) n m | a ∈ clockRung ω i} =
      ⋃ k, ⋃ (_ : k < i), (fun ω : ClockSpace (Fin 1) n m => clockCoin ω k a) ⁻¹' {true} := by
    ext ω
    simp [clockRung]
  rw [hunion]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun hk =>
    gb_coin_meas (hk.trans_le h) a (measurableSet_singleton true)

/-- The shift of copy `a` at node `j` is the sum over the earlier steps of the shift drawn at its
closure. -/
private theorem gb_shift_eq_sum (ω : ClockSpace (Fin 1) n m) (j : ℕ) (a : Fin m) :
    clockY ω j a = ∑ i ∈ Finset.range j,
      if clockCoin ω i a = true ∧ a ∉ clockRung ω i then (clockSeedAt ω (i + 1)).2 a else 0 := by
  induction j with
  | zero => simp [clockY, clockRung]
  | succ j ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hsucc : a ∈ clockRung ω (j + 1) ↔ a ∈ clockRung ω j ∨ clockCoin ω j a = true := by
      simp only [clockRung, Finset.mem_filter, Finset.mem_univ, true_and]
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
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, i, hi, hci⟩
        unfold clockShift
        rw [dite_eq_left hex, hfind]
      · have hterm : ¬(clockCoin ω j a = true ∧ a ∉ clockRung ω j) := fun h' => hc h'.1
        have hmem : a ∉ clockRung ω (j + 1) := fun h' => (hsucc.1 h').elim h hc
        rw [ite_eq_right hterm, ite_eq_right hmem]

/-- The shifts of the rung copies at node `j` are measurable for the past of node `j`. -/
private theorem gb_y_meas (j : ℕ) :
    Measurable[clockPast (Fin 1) n m j] fun ω : ClockSpace (Fin 1) n m => clockY ω j := by
  let := clockPast (Fin 1) n m j
  refine Measurable.of_eval fun a => ?_
  rw [funext fun ω : ClockSpace (Fin 1) n m => gb_shift_eq_sum ω j a]
  refine Finset.measurable_sum _ fun i hi => ?_
  have hij : i < j := Finset.mem_range.1 hi
  refine Measurable.ite ?_ ((measurable_pi_apply a).comp
    (measurable_snd.comp (gb_seed_meas (Nat.succ_le_of_lt hij)))) measurable_const
  exact (gb_coin_meas hij a (measurableSet_singleton true)).inter
    (gb_mem_rung_meas hij.le a).compl

/-- The node times are nondecreasing in the node index. -/
private theorem gb_time_mono (g : GridNodes n) : Monotone (clockTime g) := by
  intro j j' h
  unfold clockTime
  by_cases hj' : j' ≤ n
  · rw [dite_eq_left (h.trans hj'), dite_eq_left hj']
    exact g.strictMono.monotone (Fin.mk_le_mk.2 h)
  · rw [dite_eq_right hj']
    by_cases hj : j ≤ n
    · rw [dite_eq_left hj]; exact g.strictMono.monotone (Fin.le_last _)
    · rw [dite_eq_right hj]

/-- The steps of a grid are nonnegative. -/
private theorem gb_step_nonneg (g : GridNodes n) (k : ℕ) : 0 ≤ clockStep g k :=
  sub_nonneg.2 (gb_time_mono g (Nat.le_succ k))

end ClockMeas

section GridMeas

/-- A state function that is jointly measurable in the sample and the shifts for every closed
set is measurable on the grid sample at every node. -/
private theorem gb_grid_meas (e : Experiment) {n : ℕ} {β : Type*} [AddCommMonoid β]
    [MeasurableSpace β] [MeasurableAdd₂ β]
    {G : e.Sample → Finset (Fin e.m) → (Fin e.m → ℝ) → β}
    (hG : ∀ A, Measurable fun p : e.Sample × (Fin e.m → ℝ) => G p.1 A p.2) (k : ℕ) :
    Measurable fun ω : e.GridΩ n => G ω.1 (clockRung ω.2 k) (clockY ω.2 k) := by
  have hsum : (fun ω : e.GridΩ n => G ω.1 (clockRung ω.2 k) (clockY ω.2 k)) =
      fun ω => ∑ A : Finset (Fin e.m),
        if clockRung ω.2 k = A then G ω.1 A (clockY ω.2 k) else 0 := by
    funext ω
    rw [Finset.sum_ite_eq Finset.univ (clockRung ω.2 k) fun A => G ω.1 A (clockY ω.2 k),
      ite_eq_left (Finset.mem_univ _)]
  rw [hsum]
  have hY : Measurable fun ω : ClockSpace (Fin 1) n e.m => clockY ω k :=
    (gb_y_meas k).mono (gridPast_le k) le_rfl
  refine Finset.measurable_sum _ fun A _ => ?_
  refine Measurable.ite ?_ ((hG A).comp (measurable_fst.prodMk (hY.comp measurable_snd)))
    measurable_const
  have hinter : {ω : e.GridΩ n | clockRung ω.2 k = A} =
      Prod.snd ⁻¹' ⋂ a, {ω : ClockSpace (Fin 1) n e.m | a ∈ clockRung ω k ↔ a ∈ A} := by
    ext ω
    simp [Finset.ext_iff]
  rw [hinter]
  refine measurable_snd (MeasurableSet.iInter fun a => ?_)
  have hm := gridPast_le k _ (gb_mem_rung_meas (n := n) (m := e.m) le_rfl a)
  by_cases ha : a ∈ A
  · simpa only [ha, iff_true] using hm
  · simpa only [ha, iff_false, Set.compl_ofPred] using hm.compl

end GridMeas

/-! ### The aggregate state -/

section StateFacts

variable {N : ℕ} [NeZero N]

/-- The torus Hamiltonian after closures is symmetric (§37.2.1 [step:SC1]). -/
private theorem gb_physHam_symm {ncp : ℕ} (v σ' : Site N → ℝ)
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

/-- A singular argument gives the scattering matrix `S = 1` (§37.2.1 [step:SC1]). -/
private theorem gb_scat_singular (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ)
    (E : ℝ) (h : ¬ IsUnit (scatArg H a E 0).det) : scatMatrix H a E 0 = 1 := by
  have hG : scatResolvent H a E 0 = 0 := by
    rw [scatResolvent_eq]
    exact Matrix.nonsing_inv_apply_not_isUnit _ h
  simp [scatMatrix, hG]

end StateFacts

/-! ### The law of the state at a node -/

section NodeLaw

variable (e : Experiment)

/-- The state laws of a probability shift law are probability measures. -/
private theorem gb_stateLaw_prob [IsProbabilityMeasure e.shift] (A : Finset (Fin e.m)) :
    IsProbabilityMeasure (stateLaw (fun _ : Fin e.m => e.shift) A) := by
  unfold stateLaw
  have : ∀ a : Fin e.m, IsProbabilityMeasure
      (if a ∈ A then e.shift else Measure.dirac (0 : ℝ)) :=
    fun a => by split_ifs <;> infer_instance
  infer_instance

/-- The inner integral of a jointly measurable function over the state law is measurable in the
sample. -/
private theorem gb_meas_w [IsProbabilityMeasure e.shift] {G : e.Sample → (Fin e.m → ℝ) → ℝ}
    (hm : Measurable fun p : e.Sample × (Fin e.m → ℝ) => G p.1 p.2) (A : Finset (Fin e.m)) :
    Measurable fun w => ∫ y, G w y ∂(stateLaw (fun _ : Fin e.m => e.shift) A) := by
  have := gb_stateLaw_prob e A
  exact (StronglyMeasurable.integral_prod_right (f := fun w y => G w y)
    hm.stronglyMeasurable).measurable

/-- The mean of a bounded state function at real time `s` is the mixture of the closed-set
weights with the law averages (§37.2.1 [step:SC1]). -/
private theorem gb_mean_sum [IsProbabilityMeasure e.shift] [IsFiniteMeasure e.law] (s : ℝ)
    {G : e.Sample → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ}
    (hm : ∀ A, Measurable fun p : e.Sample × (Fin e.m → ℝ) => G p.1 A p.2) {B : ℝ}
    (hb : ∀ᵐ w ∂e.law, ∀ A y, |G w A y| ≤ B) :
    e.mean G s = ∑ A, clockWeight e.m s A *
      ∫ w, ∫ y, G w A y ∂(stateLaw (fun _ : Fin e.m => e.shift) A) ∂e.law := by
  unfold Experiment.mean clockMix
  have hi : ∀ A, Integrable (fun w => ∫ y, G w A y ∂(stateLaw (fun _ : Fin e.m => e.shift) A))
      e.law := fun A => by
    refine Integrable.of_bound (gb_meas_w e (hm A) A).aestronglyMeasurable B ?_
    filter_upwards [hb] with w hw
    have := gb_stateLaw_prob e A
    have h := norm_integral_le_of_norm_le_const (μ := stateLaw (fun _ : Fin e.m => e.shift) A)
      (C := B) (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hw A y)
    rwa [probReal_univ, mul_one] at h
  rw [integral_finsetSum _ fun A _ => (hi A).const_mul _]
  exact Finset.sum_congr rfl fun A _ => integral_const_mul _ _

/-- The mean of a bounded state function is continuous in the real time. -/
private theorem gb_mean_cont [IsProbabilityMeasure e.shift] [IsFiniteMeasure e.law]
    {G : e.Sample → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ}
    (hm : ∀ A, Measurable fun p : e.Sample × (Fin e.m → ℝ) => G p.1 A p.2) {B : ℝ}
    (hb : ∀ᵐ w ∂e.law, ∀ A y, |G w A y| ≤ B) : Continuous fun s => e.mean G s := by
  simp only [gb_mean_sum e _ hm hb]
  refine continuous_finsetSum _ fun A _ => Continuous.mul ?_ continuous_const
  unfold clockWeight
  fun_prop

/-- The law of the state at node `k`: its mean is the mixture of the experiment at `s_k`. -/
private theorem gb_node_mean [hν : IsProbabilityMeasure e.shift] [IsFiniteMeasure e.law] {n : ℕ}
    (gr : GridNodes n) {G : e.Sample → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ}
    (hGm : ∀ A, Measurable fun p : e.Sample × (Fin e.m → ℝ) => G p.1 A p.2) {B : ℝ}
    (hb : ∀ᵐ w ∂e.law, ∀ A y, |G w A y| ≤ B) (k : ℕ) :
    Integrable (fun ω : e.GridΩ n => G ω.1 (clockRung ω.2 k) (clockY ω.2 k))
      (e.gridLaw hν gr) ∧
    ∫ ω, G ω.1 (clockRung ω.2 k) (clockY ω.2 k) ∂(e.gridLaw hν gr) =
      e.mean G (clockTime gr k) := by
  have hmeas : Measurable fun ω : e.GridΩ n => G ω.1 (clockRung ω.2 k) (clockY ω.2 k) :=
    gb_grid_meas e hGm k
  have hb' : ∀ᵐ w ∂e.law, ∀ ω' : ClockSpace (Fin 1) n e.m,
      ‖G w (clockRung ω' k) (clockY ω' k)‖ ≤ B := by
    filter_upwards [hb] with w hw ω'
    rw [Real.norm_eq_abs]; exact hw _ _
  have hae : ∀ᵐ ω ∂(e.law.prod (clockMeasure (ι := Fin 1) gr fun _ : Fin e.m => e.shift)),
      ‖G ω.1 (clockRung ω.2 k) (clockY ω.2 k)‖ ≤ B := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := e.law)
      (ν := clockMeasure (ι := Fin 1) gr fun _ : Fin e.m => e.shift)).ae hb'] with ω hω
    exact hω ω.2
  have hint : Integrable (fun ω : e.GridΩ n => G ω.1 (clockRung ω.2 k) (clockY ω.2 k))
      (e.law.prod (clockMeasure (ι := Fin 1) gr fun _ : Fin e.m => e.shift)) :=
    ⟨hmeas.aestronglyMeasurable, HasFiniteIntegral.of_bounded hae⟩
  refine ⟨hint, ?_⟩
  change ∫ ω, G ω.1 (clockRung ω.2 k) (clockY ω.2 k)
      ∂(e.law.prod (clockMeasure (ι := Fin 1) gr fun _ : Fin e.m => e.shift)) = _
  rw [integral_prod _ hint]
  have hw : ∀ᵐ w ∂e.law, ∫ ω, G w (clockRung ω k) (clockY ω k)
      ∂(clockMeasure (ι := Fin 1) gr fun _ : Fin e.m => e.shift) =
      clockMix (fun _ => e.shift) (G w) (clockTime gr k) := by
    filter_upwards [hb] with w hw
    exact clockMix_node (ι := Fin 1) gr (fun _ => e.shift) (G := G w) (Gb := B)
      (fun A => (hGm A).comp (measurable_const.prodMk measurable_id)) hw k
  rw [integral_congr_ae hw]
  rfl

end NodeLaw

/-! ### The real-time mean is Lipschitz in time -/

section Lipschitz

/-- `|e^{-s} - e^{-t}| ≤ |s - t|` for `s, t ≥ 0`. -/
private theorem gb_exp_neg_lip {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |Real.exp (-s) - Real.exp (-t)| ≤ |s - t| := by
  wlog hst : s ≤ t generalizing s t
  · rw [abs_sub_comm, abs_sub_comm s t]
    exact this ht hs (not_le.1 hst).le
  have h1 : Real.exp (-t) ≤ Real.exp (-s) := Real.exp_le_exp.2 (by linarith)
  rw [abs_of_nonneg (sub_nonneg.2 h1), abs_of_nonpos (by linarith)]
  have h2 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h3 : 1 - (t - s) ≤ Real.exp (-(t - s)) := by
    linarith [Real.add_one_le_exp (-(t - s))]
  have h4 : Real.exp (-t) = Real.exp (-s) * Real.exp (-(t - s)) := by
    rw [← Real.exp_add]; ring_nf
  have h5 : 0 ≤ 1 - Real.exp (-(t - s)) :=
    sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))
  have h6 := mul_le_mul_of_nonneg_right h2 h5
  rw [h4]
  nlinarith

/-- One more independent coin changes the total variation of the closed-set weights by at most
`2 |p - q|` (the step of `gb_weight_diff`). -/
private theorem gb_abs_step {p q P Q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hQ : 0 ≤ Q) :
    |(1 - p) * P - (1 - q) * Q| + |p * P - q * Q| ≤ |P - Q| + 2 * |p - q| * Q := by
  have e1 : (1 - p) * P - (1 - q) * Q = (1 - p) * (P - Q) + (q - p) * Q := by ring
  have e2 : p * P - q * Q = p * (P - Q) + (p - q) * Q := by ring
  have h1 : |(1 - p) * P - (1 - q) * Q| ≤ (1 - p) * |P - Q| + |p - q| * Q := by
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hp1), abs_of_nonneg hQ, abs_sub_comm q p]
  have h2 : |p * P - q * Q| ≤ p * |P - Q| + |p - q| * Q := by
    rw [e2]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hp0, abs_of_nonneg hQ]
  linarith

/-- The total variation of the closed-set weights of two closure probabilities `p, q` on a set
`s` of copies is at most `2 |s| |p - q|` (§37.2.1 [step:SC1]). -/
private theorem gb_weight_diff {α : Type*} {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (s : Finset α) :
    ∑ A ∈ s.powerset, |p ^ A.card * (1 - p) ^ (s.card - A.card) -
        q ^ A.card * (1 - q) ^ (s.card - A.card)| ≤ 2 * s.card * |p - q| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_powerset_insert ha]
    have hcard : (insert a s).card = s.card + 1 := Finset.card_insert_of_notMem ha
    have hq1' : 0 ≤ 1 - q := sub_nonneg.2 hq1
    have hP : ∀ A ∈ s.powerset, |p ^ A.card * (1 - p) ^ ((insert a s).card - A.card) -
          q ^ A.card * (1 - q) ^ ((insert a s).card - A.card)| +
        |p ^ (insert a A).card * (1 - p) ^ ((insert a s).card - (insert a A).card) -
          q ^ (insert a A).card * (1 - q) ^ ((insert a s).card - (insert a A).card)| ≤
        |p ^ A.card * (1 - p) ^ (s.card - A.card) - q ^ A.card * (1 - q) ^ (s.card - A.card)| +
          2 * |p - q| * (q ^ A.card * (1 - q) ^ (s.card - A.card)) := by
      intro A hA
      have hAs : A ⊆ s := Finset.mem_powerset.1 hA
      have haA : a ∉ A := fun h => ha (hAs h)
      have hle : A.card ≤ s.card := Finset.card_le_card hAs
      have c1 : (insert a s).card - A.card = (s.card - A.card) + 1 := by omega
      have c2 : (insert a A).card = A.card + 1 := Finset.card_insert_of_notMem haA
      have c3 : (insert a s).card - (insert a A).card = s.card - A.card := by omega
      rw [c1, c3, c2]
      have := gb_abs_step (p := p) (q := q) (P := p ^ A.card * (1 - p) ^ (s.card - A.card))
        (Q := q ^ A.card * (1 - q) ^ (s.card - A.card)) hp0 hp1 (by positivity)
      calc _ = |(1 - p) * (p ^ A.card * (1 - p) ^ (s.card - A.card)) -
            (1 - q) * (q ^ A.card * (1 - q) ^ (s.card - A.card))| +
          |p * (p ^ A.card * (1 - p) ^ (s.card - A.card)) -
            q * (q ^ A.card * (1 - q) ^ (s.card - A.card))| := by
            congr 2 <;> ring
        _ ≤ _ := this
    have hsumQ : ∑ A ∈ s.powerset, q ^ A.card * (1 - q) ^ (s.card - A.card) = 1 := by
      rw [Finset.sum_pow_mul_eq_add_pow]
      simp
    rw [← Finset.sum_add_distrib]
    calc _ ≤ ∑ A ∈ s.powerset, (|p ^ A.card * (1 - p) ^ (s.card - A.card) -
          q ^ A.card * (1 - q) ^ (s.card - A.card)| +
          2 * |p - q| * (q ^ A.card * (1 - q) ^ (s.card - A.card))) :=
          Finset.sum_le_sum hP
      _ = (∑ A ∈ s.powerset, |p ^ A.card * (1 - p) ^ (s.card - A.card) -
          q ^ A.card * (1 - q) ^ (s.card - A.card)|) + 2 * |p - q| := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsumQ, mul_one]
      _ ≤ 2 * s.card * |p - q| + 2 * |p - q| := by linarith
      _ = 2 * ((insert a s).card : ℝ) * |p - q| := by rw [hcard]; push_cast; ring

/-- The closed-set weights at times `s, t ≥ 0` differ in total by at most `2 m |s - t|`
(§37.2.1 [step:SC1]). -/
private theorem gb_clockWeight_lip (m : ℕ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ∑ A : Finset (Fin m), |clockWeight m s A - clockWeight m t A| ≤ 2 * m * |s - t| := by
  have hp0 : 0 ≤ 1 - Real.exp (-s) := sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))
  have hp1 : 1 - Real.exp (-s) ≤ 1 := by linarith [Real.exp_pos (-s)]
  have hq0 : 0 ≤ 1 - Real.exp (-t) := sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))
  have hq1 : 1 - Real.exp (-t) ≤ 1 := by linarith [Real.exp_pos (-t)]
  have h := gb_weight_diff hp0 hp1 hq0 hq1 (Finset.univ : Finset (Fin m))
  rw [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] at h
  simp only [sub_sub_cancel] at h
  have hlip := gb_exp_neg_lip hs ht
  have hpq : |(1 - Real.exp (-s)) - (1 - Real.exp (-t))| ≤ |s - t| := by
    rw [show (1 - Real.exp (-s)) - (1 - Real.exp (-t)) = -(Real.exp (-s) - Real.exp (-t)) by ring,
      abs_neg]
    exact hlip
  unfold clockWeight
  refine h.trans ?_
  have : (0 : ℝ) ≤ 2 * m := by positivity
  nlinarith

end Lipschitz

section MeanLip

variable (e : Experiment)

/-- The real-time mean of a bounded state function under a law of mass at most one is Lipschitz
in `s ≥ 0` with constant `2 m G_b` (§37.2.1 [step:SC1]). -/
private theorem gb_mean_lip [IsProbabilityMeasure e.shift] (hmass : e.law Set.univ ≤ 1)
    {G : e.Sample → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ} {Gb : ℝ}
    (hGm : ∀ A, Measurable fun p : e.Sample × (Fin e.m → ℝ) => G p.1 A p.2)
    (hGb : ∀ᵐ w ∂e.law, ∀ A y, |G w A y| ≤ Gb) (hGb0 : 0 ≤ Gb) {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) : |e.mean G s - e.mean G t| ≤ 2 * e.m * Gb * |s - t| := by
  have hfin : IsFiniteMeasure e.law := ⟨lt_of_le_of_lt hmass ENNReal.one_lt_top⟩
  have hreal : e.law.real Set.univ ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top hmass
    simpa [Measure.real] using this
  have hΨ : ∀ A : Finset (Fin e.m),
      |∫ w, ∫ y, G w A y ∂(stateLaw (fun _ : Fin e.m => e.shift) A) ∂e.law| ≤ Gb := by
    intro A
    have hin : ∀ᵐ w ∂e.law,
        ‖∫ y, G w A y ∂(stateLaw (fun _ : Fin e.m => e.shift) A)‖ ≤ Gb := by
      filter_upwards [hGb] with w hw
      have := gb_stateLaw_prob e A
      have h := norm_integral_le_of_norm_le_const (μ := stateLaw (fun _ : Fin e.m => e.shift) A)
        (C := Gb) (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hw A y)
      rwa [probReal_univ, mul_one] at h
    have h := norm_integral_le_of_norm_le_const (μ := e.law) hin
    rw [Real.norm_eq_abs] at h
    exact h.trans (by nlinarith)
  rw [gb_mean_sum e s hGm hGb, gb_mean_sum e t hGm hGb, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ A : Finset (Fin e.m), |clockWeight e.m s A *
          (∫ w, ∫ y, G w A y ∂(stateLaw (fun _ : Fin e.m => e.shift) A) ∂e.law) -
        clockWeight e.m t A *
          (∫ w, ∫ y, G w A y ∂(stateLaw (fun _ : Fin e.m => e.shift) A) ∂e.law)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ A : Finset (Fin e.m), |clockWeight e.m s A - clockWeight e.m t A| * Gb :=
        Finset.sum_le_sum fun A _ => by
          rw [← sub_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left (hΨ A) (abs_nonneg _)
    _ = (∑ A : Finset (Fin e.m), |clockWeight e.m s A - clockWeight e.m t A|) * Gb :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ (2 * e.m * |s - t|) * Gb :=
        mul_le_mul_of_nonneg_right (gb_clockWeight_lip e.m hs ht) hGb0
    _ = _ := by ring

end MeanLip


/-- The completion clause of Lemma 24 for the experiment: for large `M` and every
admissible cell choice the exposed law has mass at most one. -/
theorem law_mass_le_one {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (κ C₀ C c D₁ D₂ Db : ℝ)
    (hκ : 0 < κ) (hC₀ : 0 ≤ C₀) (hC : 0 < C) (hc : 0 < c) (hD₁ : C₀ + 5 < D₁)
    (hD₂ : 2 * C₀ + 5 ≤ D₂) (hDb : 4 ≤ Db) :
    ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∀ cc : CellChoice (cellSide M), CellAdmissible κ C₀ C c M cc →
      ∀ (N : ℕ) [NeZero N] (c₀ : Site N) (ncp : ℕ) (τ : ℝ),
      (Experiment.mk χ M D₁ D₂ Db cc N c₀ ncp τ).law Set.univ ≤ 1 := by
  obtain ⟨M₀, h⟩ := gb_cell_mass hχ κ C₀ C c D₁ D₂ Db hκ hC₀ hC hc hD₁ hD₂ hDb
  refine ⟨M₀, fun M hM cc hadm N _ c₀ ncp τ => ?_⟩
  have hcell := h M hM cc hadm
  have : SigmaFinite (stdCellLaw χ M D₁ D₂ Db cc) := by
    unfold stdCellLaw cellLaw; infer_instance
  have : SigmaFinite (cellStateLaw (stdCellLaw χ M D₁ D₂ Db cc)
      (Measure.dirac ((1 : ℝ), (0 : ℝ)))) := by
    unfold cellStateLaw; infer_instance
  change stdExposed χ M D₁ D₂ Db cc N c₀ (fun _ => Measure.dirac (1, 0)) Set.univ ≤ 1
  rw [stdExposed, exposedLaw, Measure.map_apply (exposedMap_measurable _ _ _ _ _)
    MeasurableSet.univ, Set.preimage_univ, ← Set.univ_prod_univ, Measure.prod_prod,
    measure_univ (μ := Measure.pi fun _ : Site N => gaussianReal 0 (Real.toNNReal M⁻¹)),
    mul_one, Measure.pi_univ]
  refine Finset.prod_le_one fun c _ => ?_
  rw [gb_cellState_mass]
  exact hcell

/-- The shift law (37.3) of the experiment is a probability law. -/
theorem Experiment.shift_isProb (e : Experiment) (hχ : IsShiftCutoff e.χ) :
    IsProbabilityMeasure e.shift :=
  gb_shiftLaw_prob hχ _ _

/-- Every strength of an exposed sample is `0` or `σ`. -/
theorem Experiment.law_marks (e : Experiment) :
    ∀ᵐ w ∂e.law, ∀ x, w.2 x = 0 ∨ w.2 x = markProb e.M :=
  gb_law_marks e

/-- The aggregate state at nonnegative strengths is a symmetric unitary (§37.2.1). -/
theorem Experiment.state_unitary (e : Experiment) (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1)
    {w : e.Sample} (hw : ∀ x, 0 ≤ w.2 x) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) :
    e.state w A y ∈ unitaryGroup (Site e.N) ℂ ∧ (e.state w A y)ᵀ = e.state w A y := by
  have hH := gb_physHam_symm (ncp := e.ncp) w.1 w.2 (e.closed A) (y ∘ e.lab)
  have hT : ∀ x, 0 ≤ copyT e.τ (e.closed A) x := fun x => by
    unfold copyT copyBeta
    have : 0 ≤ (1 - e.τ) / (e.ncp : ℝ) * openCount (e.closed A) x :=
      mul_nonneg (div_nonneg (by linarith) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    linarith
  have hnn : ∀ x, 0 ≤ e.absorb w A x := fun x => mul_nonneg (hw x) (hT x)
  have hS : e.state w A y = scatMatrix (physHam (torusHam e.N w.1) w.2 (e.closed A) (y ∘ e.lab))
      (e.absorb w A) e.cc.E 0 := rfl
  by_cases hinv : IsUnit (scatArg (physHam (torusHam e.N w.1) w.2 (e.closed A) (y ∘ e.lab))
      (e.absorb w A) e.cc.E 0).det
  · rw [hS]
    exact ⟨scatMatrix_mem_unitaryGroup hH hnn _ hinv, scatMatrix_transpose hH _ _ _⟩
  · rw [hS, gb_scat_singular _ _ _ hinv]
    exact ⟨one_mem _, Matrix.transpose_one⟩

/-- The entries of the aggregate state are jointly measurable in the sample and the shifts. -/
theorem Experiment.state_measurable (e : Experiment) (A : Finset (Fin e.m)) (i k : Site e.N) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) => e.state p.1 A p.2 i k :=
  gb_state_meas e A i k

/-- At node `0` no copy is closed and the state is `S(0)`. -/
theorem Experiment.nodeS_zero (e : Experiment) (hncp : 0 < e.ncp) {n : ℕ} (ω : e.GridΩ n) :
    e.nodeS ω 0 = e.initial ω.1 := by
  have hrung : clockRung ω.2 0 = ∅ := by simp [clockRung]
  have hy : clockY ω.2 0 = 0 := by
    funext a
    simp [clockY, hrung]
  have hc : e.closed ∅ = ∅ := by simp [Experiment.closed]
  have hn : (e.ncp : ℝ) ≠ 0 := by exact_mod_cast hncp.ne'
  unfold Experiment.nodeS Experiment.state Experiment.initial physCopyState
  rw [hrung, hy, hc]
  have h1 : physHam (torusHam e.N ω.1.1) ω.1.2 (∅ : Finset (Site e.N × Fin e.ncp))
      ((0 : Fin e.m → ℝ) ∘ e.lab) = torusHam e.N ω.1.1 := by
    simp [physHam]
  have h2 : physAbsorb ω.1.2 e.τ (∅ : Finset (Site e.N × Fin e.ncp)) = ω.1.2 := by
    funext x
    simp only [physAbsorb, copyT, copyBeta, openCount]
    simp
    field_simp
    ring
  rw [h1, h2]

/-- The node law: the grid expectation of a bounded state function at node `j` is the
real-time mean at `s_j`. -/
theorem Experiment.node_mean (e : Experiment) (hmass : e.law Set.univ ≤ 1)
    (hν : IsProbabilityMeasure e.shift) {n : ℕ} (gr : GridNodes n)
    {G : e.Sample → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ} {Gb : ℝ}
    (hGm : ∀ A, Measurable fun p : e.Sample × (Fin e.m → ℝ) => G p.1 A p.2)
    (hGb : ∀ᵐ w ∂e.law, ∀ A y, |G w A y| ≤ Gb) (j : ℕ) :
    ∫ ω, G ω.1 (clockRung ω.2 j) (clockY ω.2 j) ∂e.gridLaw hν gr = e.mean G (clockTime gr j) := by
  have : IsFiniteMeasure e.law := ⟨lt_of_le_of_lt hmass ENNReal.one_lt_top⟩
  have := hν
  exact (gb_node_mean e gr hGm hGb j).2

/-- The grid-to-real-time bridge at fixed `n_cp`: the left Riemann sum of the real-time mean on
the nodes up to `s_j` is within `2 m G_b s_j h₀` of its integral. -/
theorem Experiment.riemann_mean (e : Experiment) (hmass : e.law Set.univ ≤ 1)
    [IsProbabilityMeasure e.shift] {n : ℕ} (gr : GridNodes n)
    {G : e.Sample → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ} {Gb : ℝ}
    (hGm : ∀ A, Measurable fun p : e.Sample × (Fin e.m → ℝ) => G p.1 A p.2)
    (hGb : ∀ᵐ w ∂e.law, ∀ A y, |G w A y| ≤ Gb) (hGb0 : 0 ≤ Gb) {h₀ : ℝ} (j : ℕ)
    (hj : j ≤ n)
    (hh : ∀ k < j, clockStep gr k ≤ h₀) :
    |(∑ k ∈ Finset.range j, clockStep gr k * e.mean G (clockTime gr k)) -
        ∫ s in (0 : ℝ)..clockTime gr j, e.mean G s| ≤
      2 * e.m * Gb * clockTime gr j * h₀ := by
  have _ := hj
  have hfin : IsFiniteMeasure e.law := ⟨lt_of_le_of_lt hmass ENNReal.one_lt_top⟩
  have hcont : Continuous fun s => e.mean G s := gb_mean_cont e hGm hGb
  have ht0 : clockTime gr 0 = 0 := by
    simpa [clockTime] using gr.time_zero
  have hnn : ∀ k, 0 ≤ clockTime gr k := fun k => ht0 ▸ gb_time_mono gr (Nat.zero_le k)
  have hL0 : 0 ≤ 2 * (e.m : ℝ) * Gb := by positivity
  have hsplit : ∫ s in (0 : ℝ)..clockTime gr j, e.mean G s =
      ∑ k ∈ Finset.range j, ∫ s in clockTime gr k..clockTime gr (k + 1), e.mean G s := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun k => clockTime gr k)
      (fun k _ => hcont.intervalIntegrable _ _), ht0]
  have hterm : ∀ k ∈ Finset.range j, |clockStep gr k * e.mean G (clockTime gr k) -
      ∫ s in clockTime gr k..clockTime gr (k + 1), e.mean G s| ≤
      2 * (e.m : ℝ) * Gb * clockStep gr k * clockStep gr k := by
    intro k _
    have hk0 := gb_step_nonneg gr k
    have hconst : clockStep gr k * e.mean G (clockTime gr k) =
        ∫ s in clockTime gr k..clockTime gr (k + 1), e.mean G (clockTime gr k) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      rfl
    rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const
      (hcont.intervalIntegrable _ _)]
    have hab : clockTime gr k ≤ clockTime gr (k + 1) := gb_time_mono gr (Nat.le_succ k)
    have := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := clockTime gr k) (b := clockTime gr (k + 1))
      (f := fun s => e.mean G (clockTime gr k) - e.mean G s)
      (C := 2 * (e.m : ℝ) * Gb * clockStep gr k) (by
        intro s hs
        rw [Set.uIoc_of_le hab] at hs
        rw [Real.norm_eq_abs]
        refine (gb_mean_lip e hmass hGm hGb hGb0 (hnn k) ((hnn k).trans hs.1.le)).trans ?_
        have hd : |clockTime gr k - s| ≤ clockStep gr k := by
          rw [abs_sub_comm, abs_of_nonneg (by linarith [hs.1])]
          unfold clockStep
          linarith [hs.2]
        exact mul_le_mul_of_nonneg_left hd hL0)
    rw [Real.norm_eq_abs] at this
    have hstep : |clockTime gr (k + 1) - clockTime gr k| = clockStep gr k :=
      abs_of_nonneg hk0
    rw [hstep] at this
    exact this
  have hsumstep : ∑ k ∈ Finset.range j, clockStep gr k = clockTime gr j := by
    have := Finset.sum_range_sub (clockTime gr) j
    rw [ht0, sub_zero] at this
    exact this
  rw [hsplit, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ k ∈ Finset.range j, |clockStep gr k * e.mean G (clockTime gr k) -
        ∫ s in clockTime gr k..clockTime gr (k + 1), e.mean G s| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range j, 2 * (e.m : ℝ) * Gb * clockStep gr k * clockStep gr k :=
        Finset.sum_le_sum hterm
    _ ≤ ∑ k ∈ Finset.range j, 2 * (e.m : ℝ) * Gb * clockStep gr k * h₀ :=
        Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
          (hh k (Finset.mem_range.1 hk)) (mul_nonneg hL0 (gb_step_nonneg gr k))
    _ = 2 * (e.m : ℝ) * Gb * (∑ k ∈ Finset.range j, clockStep gr k) * h₀ := by
        rw [Finset.mul_sum, Finset.sum_mul]
    _ = 2 * e.m * Gb * clockTime gr j * h₀ := by rw [hsumstep]

/-- Every finite set of times in `[0, T]` lies on a grid of mesh at most `h₀` ending at `T`. -/
theorem exists_gridFits {T h₀ : ℝ} (hT : 0 < T) (hh₀ : 0 < h₀) (F : Finset ℝ)
    (hF : ∀ t ∈ F, t ∈ Set.Icc 0 T) :
    ∃ (n : ℕ) (gr : GridNodes n), GridFits gr h₀ T ∧ ∀ t ∈ F, ∃ j ≤ n, clockTime gr j = t := by
  obtain ⟨q, hq1, hTq⟩ : ∃ q : ℕ, 1 ≤ q ∧ T / q ≤ h₀ := by
    refine ⟨⌈T / h₀⌉₊, Nat.ceil_pos.2 (div_pos hT hh₀), ?_⟩
    have hqR : (0 : ℝ) < ⌈T / h₀⌉₊ := by exact_mod_cast Nat.ceil_pos.2 (div_pos hT hh₀)
    have := Nat.le_ceil (T / h₀)
    rw [div_le_iff₀ hh₀] at this
    rw [div_le_iff₀ hqR]
    linarith
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq1
  set S : Finset ℝ := F ∪ (Finset.range (q + 1)).image (fun k : ℕ => (k : ℝ) * T / q) with hS
  have hgrid : ∀ k ≤ q, (k : ℝ) * T / q ∈ S := fun k hk =>
    Finset.mem_union_right _ (Finset.mem_image.2 ⟨k, Finset.mem_range.2 (by omega), rfl⟩)
  have hSsub : ∀ x ∈ S, 0 ≤ x ∧ x ≤ T := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · exact hF x hx
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
      have hk' : (k : ℝ) ≤ q := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hqR]
      nlinarith
  have h0S : (0 : ℝ) ∈ S := by simpa using hgrid 0 (Nat.zero_le _)
  have hTS : T ∈ S := by
    have := hgrid q le_rfl
    rwa [mul_div_right_comm, div_self hqR.ne', one_mul] at this
  have hpos : 0 < S.card := Finset.card_pos.2 ⟨0, h0S⟩
  obtain ⟨n, hn⟩ : ∃ n, S.card = n + 1 := ⟨S.card - 1, by omega⟩
  set emb := S.orderEmbOfFin hn with hemb
  have hmin : emb 0 = 0 := by
    have h := Finset.orderEmbOfFin_zero hn (Nat.succ_pos n)
    have h2 : S.min' (Finset.card_pos.mp (hn.symm ▸ Nat.succ_pos n)) = 0 :=
      le_antisymm (Finset.min'_le S 0 h0S) (Finset.le_min' _ _ _ fun x hx => (hSsub x hx).1)
    exact h.trans h2
  have hmax : emb (Fin.last n) = T := by
    have h := Finset.orderEmbOfFin_last hn (Nat.succ_pos n)
    have h2 : S.max' (Finset.card_pos.mp (hn.symm ▸ Nat.succ_pos n)) = T :=
      le_antisymm (Finset.max'_le _ _ _ fun x hx => (hSsub x hx).2) (Finset.le_max' S T hTS)
    exact h.trans h2
  have hnode : ∀ (gr : GridNodes n), (∀ i, gr.time i = emb i) → ∀ j (hj : j ≤ n),
      clockTime gr j = emb ⟨j, Nat.lt_succ_of_le hj⟩ := fun gr hgr j hj => by
    simp [clockTime, hj, hgr]
  refine ⟨n, ⟨fun i => emb i, hmin, emb.strictMono⟩, ⟨fun k hk => ?_, ?_⟩, fun t ht => ?_⟩
  · set gr : GridNodes n := ⟨fun i => emb i, hmin, emb.strictMono⟩ with hgrdef
    have hgr : ∀ i, gr.time i = emb i := fun _ => rfl
    unfold clockStep
    rw [hnode gr hgr (k + 1) (by omega), hnode gr hgr k (by omega)]
    have hkn : k < n + 1 := by omega
    have hk1n : k + 1 < n + 1 := by omega
    have hab : emb ⟨k, hkn⟩ < emb ⟨k + 1, hk1n⟩ := emb.strictMono (by simp [Fin.lt_def])
    have ha0 : 0 ≤ emb ⟨k, hkn⟩ := (hSsub _ (Finset.orderEmbOfFin_mem S hn _)).1
    have hbT : emb ⟨k + 1, hk1n⟩ ≤ T := (hSsub _ (Finset.orderEmbOfFin_mem S hn _)).2
    set a := emb ⟨k, hkn⟩ with ha
    set b := emb ⟨k + 1, hk1n⟩ with hb
    have hk₀ : ⌊a * q / T⌋₊ < q := by
      rw [Nat.floor_lt (by positivity), div_lt_iff₀ hT]
      nlinarith
    have hu := hgrid (⌊a * q / T⌋₊ + 1) hk₀
    have hau : a < ((⌊a * q / T⌋₊ + 1 : ℕ) : ℝ) * T / q := by
      have := Nat.lt_floor_add_one (a * q / T)
      rw [div_lt_iff₀ hT] at this
      rw [lt_div_iff₀ hqR]
      push_cast
      linarith
    have hule : ((⌊a * q / T⌋₊ + 1 : ℕ) : ℝ) * T / q ≤ a + T / q := by
      have h1 := Nat.floor_le (show 0 ≤ a * q / T by positivity)
      rw [le_div_iff₀ hT] at h1
      push_cast
      rw [show ((⌊a * q / T⌋₊ : ℝ) + 1) * T / q = (⌊a * q / T⌋₊ : ℝ) * T / q + T / q by ring]
      have : (⌊a * q / T⌋₊ : ℝ) * T / q ≤ a := by
        rw [div_le_iff₀ hqR]; linarith
      linarith
    have hmem : ((⌊a * q / T⌋₊ + 1 : ℕ) : ℝ) * T / q ∈ Set.range emb := by
      rw [hemb, Finset.range_orderEmbOfFin]
      exact hu
    obtain ⟨i, hi⟩ := hmem
    have hbu : b ≤ ((⌊a * q / T⌋₊ + 1 : ℕ) : ℝ) * T / q := by
      rw [← hi]
      have hki : k < i.val := by
        by_contra h'
        have : emb i ≤ emb ⟨k, hkn⟩ :=
          emb.monotone (Fin.le_def.2 (by dsimp only; omega))
        rw [hi] at this
        linarith
      exact emb.monotone (Fin.le_def.2 (by dsimp only; omega))
    linarith
  · rw [hnode ⟨fun i => emb i, hmin, emb.strictMono⟩ (fun _ => rfl) n le_rfl]
    exact hmax
  · have hmem : t ∈ Set.range emb := by
      rw [hemb, Finset.range_orderEmbOfFin]
      exact Finset.mem_union_left _ ht
    obtain ⟨i, hi⟩ := hmem
    refine ⟨i, Nat.lt_succ_iff.1 i.isLt, ?_⟩
    rw [hnode ⟨fun i => emb i, hmin, emb.strictMono⟩ (fun _ => rfl) i
      (Nat.lt_succ_iff.1 i.isLt)]
    exact hi

/-- The grid condition is monotone in the mesh bound. -/
theorem gridFits_mono {n : ℕ} {gr : GridNodes n} {h₀ h₁ T : ℝ} (h : GridFits gr h₀ T)
    (hle : h₀ ≤ h₁) : GridFits gr h₁ T :=
  ⟨fun k hk => (h.1 k hk).trans hle, h.2⟩

/-! ### Checks -/

section Checks

variable (M : ℝ) (cc : CellChoice (cellSide M))

/-- The experiment on the torus of side `4` with one copy per contact and `τ = e⁻⁶`. -/
local notation "eEx" => (Experiment.mk angular_exChi M 17 27 4 cc 4 0 1 (Real.exp (-6)))

end Checks

end Anderson2D.Variation
