module

public import Anderson2D.Comparison.Iteration

/-!
# The total variation of the completion, (38.29)

The completed statuses of the comparison and the statuses with the total shift conditioned on
`|d| ≤ d_*` differ, for observables in `[0, 1]`, by at most `N²` times the tail (38.29), which
is at most `N^{-101}` at the reference side.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter
open scoped ENNReal NNReal

noncomputable section

set_option synthInstance.maxSize 256

namespace Anderson2D.Comparison

open Anderson2D.Transmission Anderson2D.Transmission.Resonant Anderson2D.Boundary
  Anderson2D.Sampling

/-! ### Total variation of products -/

section TV

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- A bounded measurable function is integrable for a finite measure. -/
private theorem ctv_int_of_bdd {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ}
    (hf : Measurable f) (C : ℝ) (hC : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]; exact hC x)

/-- The measure of a set under a product, integrated over the second factor. -/
private theorem ctv_prod_real_left (μ : Measure α) (ρ : Measure β) [IsFiniteMeasure μ]
    [IsFiniteMeasure ρ] {E : Set (α × β)} (hE : MeasurableSet E) :
    (μ.prod ρ).real E = ∫ y, μ.real ((fun x => (x, y)) ⁻¹' E) ∂ρ := by
  rw [measureReal_def, Measure.prod_apply_symm hE, ← integral_toReal
    (measurable_measure_prodMk_right hE).aemeasurable (ae_of_all _ fun y => measure_lt_top _ _)]
  rfl

/-- The measure of a set under a product, integrated over the first factor. -/
private theorem ctv_prod_real_right (μ : Measure α) (ρ : Measure β)
    [IsFiniteMeasure ρ] {E : Set (α × β)} (hE : MeasurableSet E) :
    (μ.prod ρ).real E = ∫ x, ρ.real (Prod.mk x ⁻¹' E) ∂μ := by
  rw [measureReal_def, Measure.prod_apply hE, ← integral_toReal
    (measurable_measure_prodMk_left hE).aemeasurable (ae_of_all _ fun y => measure_lt_top _ _)]
  rfl

/-- Changing the first factor of a product changes the measure of a set by at most the
total-variation bound of the factors. -/
private theorem ctv_tv_left {μ μ' : Measure α} (ρ : Measure β) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure μ'] [IsProbabilityMeasure ρ] {ε : ℝ}
    (h : ∀ A, MeasurableSet A → |μ.real A - μ'.real A| ≤ ε) {E : Set (α × β)}
    (hE : MeasurableSet E) : |(μ.prod ρ).real E - (μ'.prod ρ).real E| ≤ ε := by
  have hi : ∀ (m : Measure α) [IsProbabilityMeasure m],
      Integrable (fun y => m.real ((fun x => (x, y)) ⁻¹' E)) ρ := fun m _ =>
    ctv_int_of_bdd (measurable_measure_prodMk_right hE).ennreal_toReal 1 fun y => by
      rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one
  rw [ctv_prod_real_left μ ρ hE, ctv_prod_real_left μ' ρ hE, ← integral_sub (hi μ) (hi μ'),
    ← Real.norm_eq_abs]
  refine le_trans (norm_integral_le_of_norm_le_const (C := ε) (ae_of_all _ fun y => ?_)) ?_
  · rw [Real.norm_eq_abs]
    exact h _ (measurable_prodMk_right hE)
  · simp

/-- Changing the second factor of a product with a finite first factor `μ` changes the measure
of a set by at most `μ(univ)` times the total-variation bound of the factors. -/
private theorem ctv_tv_right (μ : Measure α) {ρ ρ' : Measure β} [IsFiniteMeasure μ]
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ'] {ε : ℝ}
    (h : ∀ B, MeasurableSet B → |ρ.real B - ρ'.real B| ≤ ε) {E : Set (α × β)}
    (hE : MeasurableSet E) :
    |(μ.prod ρ).real E - (μ.prod ρ').real E| ≤ ε * μ.real Set.univ := by
  have hi : ∀ (m : Measure β) [IsProbabilityMeasure m],
      Integrable (fun x => m.real (Prod.mk x ⁻¹' E)) μ := fun m _ =>
    ctv_int_of_bdd (measurable_measure_prodMk_left hE).ennreal_toReal 1 fun y => by
      rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one
  rw [ctv_prod_real_right μ ρ hE, ctv_prod_real_right μ ρ' hE,
    ← integral_sub (hi ρ) (hi ρ'), ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]; exact h _ (measurable_prodMk_left hE))

/-- Total variation of finite products indexed by `Fin n`: at most `n` times the bound of
the factors. -/
private theorem ctv_tv_pi_fin (ε : ℝ) :
    ∀ (n : ℕ) (μ ν : Fin n → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
      [∀ i, IsProbabilityMeasure (ν i)],
      (∀ i A, MeasurableSet A → |(μ i).real A - (ν i).real A| ≤ ε) →
      ∀ A, MeasurableSet A → |(Measure.pi μ).real A - (Measure.pi ν).real A| ≤ n * ε
  | 0, μ, ν, _, _, _, A, _ => by
    rw [Measure.pi_of_empty μ, Measure.pi_of_empty ν]; simp
  | n + 1, μ, ν, _, _, h, A, hA => by
    have e := (measurePreserving_piFinSuccAbove μ 0).symm
    have e' := (measurePreserving_piFinSuccAbove ν 0).symm
    have hA' : MeasurableSet ((MeasurableEquiv.piFinSuccAbove (fun _ => α) 0).symm ⁻¹' A) :=
      (MeasurableEquiv.measurable _) hA
    rw [measureReal_def, measureReal_def, ← e.measure_preimage_equiv A,
      ← e'.measure_preimage_equiv A, ← measureReal_def, ← measureReal_def]
    have ih := ctv_tv_pi_fin ε n (fun j => μ (Fin.succAbove 0 j))
      (fun j => ν (Fin.succAbove 0 j)) (fun j => h _)
    have h1 := ctv_tv_left (Measure.pi fun j => μ (Fin.succAbove 0 j)) (h 0) hA'
    have h2 := ctv_tv_right (ν 0) ih hA'
    rw [probReal_univ, mul_one] at h2
    push_cast
    calc _ ≤ |((μ 0).prod (Measure.pi fun j => μ (Fin.succAbove 0 j))).real _ -
          ((ν 0).prod (Measure.pi fun j => μ (Fin.succAbove 0 j))).real _| +
        |((ν 0).prod (Measure.pi fun j => μ (Fin.succAbove 0 j))).real _ -
          ((ν 0).prod (Measure.pi fun j => ν (Fin.succAbove 0 j))).real _| := abs_sub_le _ _ _
      _ ≤ ε + n * ε := add_le_add h1 h2
      _ = (n + 1) * ε := by ring

/-- Total variation of finite products: at most the number of factors times the bound of the
factors. -/
private theorem ctv_tv_pi {ι : Type*} [Fintype ι] (μ ν : ι → Measure α)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] (ε : ℝ)
    (h : ∀ i A, MeasurableSet A → |(μ i).real A - (ν i).real A| ≤ ε) {A : Set (ι → α)}
    (hA : MeasurableSet A) :
    |(Measure.pi μ).real A - (Measure.pi ν).real A| ≤ Fintype.card ι * ε := by
  set f := (Fintype.equivFin ι).symm
  have e := measurePreserving_piCongrLeft μ f
  have e' := measurePreserving_piCongrLeft ν f
  rw [measureReal_def, measureReal_def, ← e.measure_preimage_equiv A,
    ← e'.measure_preimage_equiv A, ← measureReal_def, ← measureReal_def]
  exact ctv_tv_pi_fin ε _ (fun i => μ (f i)) (fun i => ν (f i)) (fun i => h _)
    _ ((MeasurableEquiv.measurable _) hA)

end TV

/-! ### Cells, exposed laws and observables in `[0, 1]` -/

/-- A cell with its status is a probability law when the cell law and the status law are. -/
private theorem ctv_cellState_prob {Lc : ℕ} (μ : Measure (Bool × CellCoord Lc))
    [IsProbabilityMeasure μ] (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (cellStateLaw μ ν) := by
  have hf : MeasurableSet {p : Bool × CellCoord Lc | p.1 = false} :=
    measurableSet_eq_fun measurable_fst measurable_const
  have hd : Disjoint {p : Bool × CellCoord Lc | p.1 = true} {p | p.1 = false} :=
    Set.disjoint_left.2 fun p h1 h2 => by simp_all
  have hu : {p : Bool × CellCoord Lc | p.1 = true} ∪ {p | p.1 = false} = Set.univ := by
    ext p; cases p.1 <;> simp
  refine ⟨?_⟩
  rw [cellStateLaw, add_apply, ← Set.univ_prod_univ, Measure.prod_prod, Measure.prod_prod]
  simp only [measure_univ, mul_one, Measure.restrict_apply_univ]
  rw [← measure_union hd hf, hu, measure_univ]

/-- Changing the status law of a cell changes the law of the cell with its status by at most
the total-variation bound of the status laws: only the marked branch carries the status. -/
private theorem ctv_cellState_tv {Lc : ℕ} (μ : Measure (Bool × CellCoord Lc))
    [IsProbabilityMeasure μ] {ν ν' : Measure (ℝ × ℝ)} [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ν'] {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ B, MeasurableSet B → |ν.real B - ν'.real B| ≤ ε)
    {E : Set ((Bool × CellCoord Lc) × (ℝ × ℝ))} (hE : MeasurableSet E) :
    |(cellStateLaw μ ν).real E - (cellStateLaw μ ν').real E| ≤ ε := by
  unfold cellStateLaw
  rw [measureReal_add_apply, measureReal_add_apply]
  have h1 := ctv_tv_right (μ.restrict {p | p.1 = true}) h hE
  rw [measureReal_restrict_apply_univ] at h1
  have h2 : μ.real {p : Bool × CellCoord Lc | p.1 = true} ≤ 1 := measureReal_le_one
  calc _ = |((μ.restrict {p | p.1 = true}).prod ν).real E -
        ((μ.restrict {p | p.1 = true}).prod ν').real E| := by ring_nf
    _ ≤ ε * μ.real {p : Bool × CellCoord Lc | p.1 = true} := h1
    _ ≤ ε * 1 := mul_le_mul_of_nonneg_left h2 hε
    _ = ε := mul_one ε

/-- Changing the status laws of the candidates changes the exposed law by at most `L²` times
the total-variation bound of the status laws, on a torus of side `L`. -/
private theorem ctv_exposed_tv (L Lc P : ℕ) [NeZero L] (c₀ : Site L) (M σ : ℝ)
    (μ : Measure (Bool × CellCoord Lc)) [IsProbabilityMeasure μ]
    (st st' : Site L → Measure (ℝ × ℝ)) (hst : ∀ c, IsProbabilityMeasure (st c))
    (hst' : ∀ c, IsProbabilityMeasure (st' c)) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ c B, MeasurableSet B → |(st c).real B - (st' c).real B| ≤ ε)
    {B : Set ((Site L → ℝ) × (Site L → ℝ))} (hB : MeasurableSet B) :
    |(exposedLaw L Lc P c₀ M σ μ st).real B - (exposedLaw L Lc P c₀ M σ μ st').real B| ≤
      (L : ℝ) ^ 2 * ε := by
  have := fun c => ctv_cellState_prob μ (st c)
  have := fun c => ctv_cellState_prob μ (st' c)
  unfold exposedLaw
  rw [map_measureReal_apply (exposedMap_measurable L Lc P c₀ σ) hB,
    map_measureReal_apply (exposedMap_measurable L Lc P c₀ σ) hB]
  have hE := exposedMap_measurable L Lc P c₀ σ hB
  have hpi : ∀ A, MeasurableSet A →
      |(Measure.pi fun c : candSet L P c₀ => cellStateLaw μ (st c)).real A -
        (Measure.pi fun c : candSet L P c₀ => cellStateLaw μ (st' c)).real A| ≤
          Fintype.card (candSet L P c₀) * ε := fun A hA =>
    ctv_tv_pi (fun c : candSet L P c₀ => cellStateLaw μ (st c))
      (fun c => cellStateLaw μ (st' c)) ε (fun c _ hA' => ctv_cellState_tv μ hε (h c) hA') hA
  refine (ctv_tv_left _ hpi hE).trans ?_
  have hcard : (Fintype.card (candSet L P c₀) : ℝ) ≤ (L : ℝ) ^ 2 := by
    rw [Fintype.card_coe]
    have : (candSet L P c₀).card ≤ L ^ 2 := by
      calc (candSet L P c₀).card ≤ (Finset.univ : Finset (Site L)).card := Finset.card_le_univ _
        _ = L ^ 2 := by simp [Finset.card_univ, ZMod.card, sq]
    exact_mod_cast this
  exact mul_le_mul_of_nonneg_right hcard hε

/-- Layer cake: if `μ(B) ≤ ν(B) + δ` for every measurable `B`, then
`∫ g dμ ≤ ∫ g dν + δ` for every measurable `g` with values in `[0, 1]`. -/
private theorem ctv_lintegral_le {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ B, MeasurableSet B → μ.real B ≤ ν.real B + δ) {g : X → ℝ≥0∞} (hg : Measurable g)
    (hg1 : ∀ x, g x ≤ 1) : ∫⁻ x, g x ∂μ ≤ ∫⁻ x, g x ∂ν + ENNReal.ofReal δ := by
  have hgt : ∀ x, g x ≠ ⊤ := fun x => ne_top_of_le_ne_top ENNReal.one_ne_top (hg1 x)
  set f : X → ℝ := fun x => (g x).toReal with hf
  have hfm : Measurable f := hg.ennreal_toReal
  have hf1 : ∀ x, f x ≤ 1 := fun x => by
    have := ENNReal.toReal_mono ENNReal.one_ne_top (hg1 x); simpa using this
  have e : ∀ m : Measure X, ∫⁻ x, g x ∂m = ∫⁻ x, ENNReal.ofReal (f x) ∂m := fun m =>
    lintegral_congr fun x => (ENNReal.ofReal_toReal (hgt x)).symm
  rw [e μ, e ν,
    lintegral_eq_lintegral_meas_lt μ (ae_of_all _ fun x => ENNReal.toReal_nonneg)
      hfm.aemeasurable,
    lintegral_eq_lintegral_meas_lt ν (ae_of_all _ fun x => ENNReal.toReal_nonneg)
      hfm.aemeasurable]
  have hpt : ∀ t : ℝ, μ {a | t < f a} ≤
      ν {a | t < f a} + (Set.Iio (1 : ℝ)).indicator (fun _ => ENNReal.ofReal δ) t := by
    intro t
    have hm : MeasurableSet {a | t < f a} := measurableSet_lt measurable_const hfm
    by_cases ht : t < 1
    · rw [Set.indicator_of_mem ht, ← ofReal_measureReal (μ := μ), ← ofReal_measureReal (μ := ν),
        ← ENNReal.ofReal_add measureReal_nonneg hδ]
      exact ENNReal.ofReal_le_ofReal (h _ hm)
    · have : {a | t < f a} = ∅ := by
        ext a
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        exact (hf1 a).trans (not_lt.1 ht)
      rw [this, measure_empty]
      exact bot_le
  calc ∫⁻ t in Set.Ioi 0, μ {a | t < f a}
      ≤ ∫⁻ t in Set.Ioi 0, (ν {a | t < f a} +
          (Set.Iio (1 : ℝ)).indicator (fun _ => ENNReal.ofReal δ) t) := lintegral_mono hpt
    _ = (∫⁻ t in Set.Ioi 0, ν {a | t < f a}) +
          ∫⁻ t in Set.Ioi 0, (Set.Iio (1 : ℝ)).indicator (fun _ => ENNReal.ofReal δ) t :=
        lintegral_add_right _ (measurable_const.indicator measurableSet_Iio)
    _ = (∫⁻ t in Set.Ioi 0, ν {a | t < f a}) + ENNReal.ofReal δ := by
        rw [lintegral_indicator_const measurableSet_Iio, Measure.restrict_apply measurableSet_Iio,
          Set.Iio_inter_Ioi, Real.volume_Ioo]
        simp

/-! ### Conditioning on a central interval -/

/-- Conditioning a probability law `ν` on a measurable set `S` of positive mass moves the mass
of every set by at most `ν(Sᶜ)`. -/
private theorem ctv_cond_tv (ν : Measure ℝ) [IsProbabilityMeasure ν] {S : Set ℝ}
    (hS : MeasurableSet S) (hpos : ν S ≠ 0) (B : Set ℝ) :
    |ν.real B - (ProbabilityTheory.cond ν S).real B| ≤ ν.real Sᶜ := by
  have hc : (ProbabilityTheory.cond ν S).real B = ν.real (S ∩ B) / ν.real S := by
    rw [measureReal_def, cond_apply hS, ENNReal.toReal_mul, ENNReal.toReal_inv, measureReal_def,
      measureReal_def]
    ring
  have hs : 0 < ν.real S := by
    rw [measureReal_def]; exact ENNReal.toReal_pos hpos (measure_ne_top _ _)
  have hs1 : ν.real S ≤ 1 := measureReal_le_one
  have hsplit : ν.real (B ∩ S) + ν.real (B \ S) = ν.real B := measureReal_inter_add_sdiff hS
  have ha : ν.real (S ∩ B) ≤ ν.real S := measureReal_mono Set.inter_subset_left
  have hcS : ν.real (B \ S) ≤ ν.real Sᶜ := measureReal_mono fun x hx => hx.2
  have hcompl : ν.real Sᶜ = 1 - ν.real S := probReal_compl_eq_one_sub hS
  rw [hc, ← hsplit, Set.inter_comm B S]
  have ha0 : 0 ≤ ν.real (S ∩ B) := measureReal_nonneg
  have hc0 : 0 ≤ ν.real (B \ S) := measureReal_nonneg
  have hle : ν.real (S ∩ B) ≤ ν.real (S ∩ B) / ν.real S := le_div_self ha0 hs hs1
  have hq1 : ν.real (S ∩ B) / ν.real S ≤ 1 := (div_le_one hs).2 ha
  have hqs : ν.real (S ∩ B) / ν.real S * ν.real S = ν.real (S ∩ B) := div_mul_cancel₀ _ hs.ne'
  rw [abs_le]
  constructor
  · nlinarith
  · linarith

/-! ### The truncated Cauchy shifts -/

section ShiftLaw

variable {χ : ℝ → ℝ}

/-- A shift cutoff of (37.3) [ph:shift] takes values in `[0, 1]`. -/
private theorem ctv_chi_mem (hχ : IsShiftCutoff χ) (y : ℝ) : 0 ≤ χ y ∧ χ y ≤ 1 := by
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

/-- A shift cutoff is measurable. -/
private theorem ctv_chi_meas (hχ : IsShiftCutoff χ) : Measurable χ := by
  obtain ⟨K, hK⟩ := hχ.2.1
  exact hK.continuous.measurable

/-- The Cauchy law centred at `0` charges every interval `[-t, t]` with `t > 0`. -/
private theorem ctv_cauchy_Icc_ne {t : ℝ} (ht : 0 < t) (b : ℝ≥0) :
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

/-- The law `ν_b` of (37.3) [ph:shift] with cutoff `A > 0` is a probability measure. -/
private theorem ctv_shiftLaw_prob (hχ : IsShiftCutoff χ) {A : ℝ} (hA : 0 < A) (b : ℝ≥0) :
    IsProbabilityMeasure (shiftLaw χ A b) := by
  have hne : ((cauchyMeasure 0 b).withDensity fun y => ENNReal.ofReal (χ (y / A))) Set.univ ≠
      0 := by
    intro h0
    have h1 := measure_mono_null (Set.subset_univ (Set.Icc (-(A / 2)) (A / 2))) h0
    rw [withDensity_apply _ measurableSet_Icc,
      setLIntegral_congr_fun measurableSet_Icc (g := fun _ => 1) (fun y hy => by
        simp only
        rw [hχ.2.2.2.1 (y / A) (by
          rw [abs_div, abs_of_pos hA, div_le_iff₀ hA]
          have := abs_le.2 ⟨hy.1, hy.2⟩
          linarith), ENNReal.ofReal_one])] at h1
    simp only [lintegral_const, one_mul, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter] at h1
    exact ctv_cauchy_Icc_ne (by linarith) b h1
  have hnt : ((cauchyMeasure 0 b).withDensity fun y => ENNReal.ofReal (χ (y / A))) Set.univ ≠
      ⊤ := by
    rw [withDensity_apply _ MeasurableSet.univ]
    refine ne_top_of_le_ne_top (b := ∫⁻ _ in Set.univ, 1 ∂(cauchyMeasure 0 b)) (by simp) ?_
    refine lintegral_mono fun y => ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (ctv_chi_mem hχ _).2
  refine ⟨?_⟩
  unfold shiftLaw
  simp only [smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hne hnt

/-- The law (37.3) [ph:shift] gives no mass to `|y| > A`. -/
private theorem ctv_shiftLaw_support (hχ : IsShiftCutoff χ) {A : ℝ} (hA : 0 < A) (b : ℝ≥0) :
    shiftLaw χ A b {y | A < |y|} = 0 := by
  have hs : MeasurableSet {y : ℝ | A < |y|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  unfold shiftLaw
  simp only
  rw [smul_apply, withDensity_apply _ hs, smul_eq_mul]
  have h0 : ∫⁻ y in {y | A < |y|}, ENNReal.ofReal (χ (y / A)) ∂cauchyMeasure 0 b = 0 := by
    rw [setLIntegral_congr_fun hs (g := fun _ => 0)
      (fun y hy => by
        simp only
        rw [hχ.2.2.2.2 (y / A) (by
          rw [abs_div, abs_of_pos hA, lt_div_iff₀ hA]; simpa using hy), ENNReal.ofReal_zero])]
    simp
  rw [h0, mul_zero]

/-- The image of a measure with density under a measurable equivalence. -/
private theorem ctv_map_withDensity_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (e : α ≃ᵐ β) {f : α → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity f).map e = (μ.map e).withDensity (f ∘ e.symm) := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs, setLIntegral_map hs (hf.comp e.symm.measurable) e.measurable]
  simp

/-- The Cauchy law centred at `0` is symmetric. -/
private theorem ctv_cauchy_symm (b : ℝ≥0) : (cauchyMeasure 0 b).map Neg.neg =
    cauchyMeasure 0 b := by
  rcases eq_or_ne b 0 with hb | hb
  · subst hb
    rw [cauchyMeasure_zero_scale, Measure.map_dirac' measurable_neg, neg_zero]
  · rw [cauchyMeasure_of_scale_ne_zero 0 hb]
    have h := ctv_map_withDensity_equiv (volume : Measure ℝ) (MeasurableEquiv.neg ℝ)
      (measurable_cauchyPDF 0 b)
    have e : (⇑(MeasurableEquiv.neg ℝ) : ℝ → ℝ) = Neg.neg := rfl
    rw [e] at h
    rw [h]
    have h2 : (volume : Measure ℝ).map Neg.neg = volume := Measure.map_neg_eq_self _
    rw [h2]
    congr 1
    funext x
    simp only [Function.comp, MeasurableEquiv.symm_neg, cauchyPDF_def, cauchyPDFReal_def]
    have e' : (⇑(MeasurableEquiv.neg ℝ) : ℝ → ℝ) x = -x := rfl
    rw [e']
    congr 1
    simp

/-- The law (37.3) [ph:shift] is symmetric. -/
private theorem ctv_shiftLaw_symm (hχ : IsShiftCutoff χ) (A : ℝ) (b : ℝ≥0) :
    (shiftLaw χ A b).map Neg.neg = shiftLaw χ A b := by
  unfold shiftLaw
  simp only
  have hm : Measurable fun y : ℝ => ENNReal.ofReal (χ (y / A)) :=
    ((ctv_chi_meas hχ).comp (measurable_id.div_const A)).ennreal_ofReal
  rw [Measure.map_smul _ measurable_neg.aemeasurable]
  have h := ctv_map_withDensity_equiv (cauchyMeasure 0 b) (MeasurableEquiv.neg ℝ) hm
  have e : (⇑(MeasurableEquiv.neg ℝ) : ℝ → ℝ) = Neg.neg := rfl
  rw [e] at h
  have hmap : ((cauchyMeasure 0 b).withDensity fun y => ENNReal.ofReal (χ (y / A))).map
      Neg.neg = (cauchyMeasure 0 b).withDensity fun y => ENNReal.ofReal (χ (y / A)) := by
    rw [h, ctv_cauchy_symm b]
    congr 1
    funext y
    have e' : (⇑(MeasurableEquiv.neg ℝ) : ℝ → ℝ) y = -y := rfl
    simp only [Function.comp, MeasurableEquiv.symm_neg, e']
    rw [neg_div, hχ.1]
  rw [hmap]

end ShiftLaw

/-! ### The tail (38.29) [ph:total] with clamped coordinates -/

/-- Integrating a function of one coordinate against a product of probability laws. -/
private theorem ctv_integral_eval {m : ℕ} (μ : Fin m → Measure ℝ)
    [∀ k, IsProbabilityMeasure (μ k)] (k : Fin m) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ y, f (y k) ∂Measure.pi μ = ∫ x, f x ∂μ k := by
  rw [← (measurePreserving_eval μ k).map_eq,
    integral_map (measurable_pi_apply k).aemeasurable hf.aestronglyMeasurable]

/-- (38.29) [ph:total] for independent symmetric laws supported in `[-A, A]`: the coordinates are
clamped to `[-A, A]`, which keeps them independent and symmetric and changes them only on a
null set. -/
private theorem ctv_clamp_tail {m : ℕ} (μ : Fin m → Measure ℝ) [∀ k, IsProbabilityMeasure (μ k)]
    (hsymm : ∀ k, (μ k).map Neg.neg = μ k) {A σ Cν : ℝ} (hσ : 0 < σ) (hσA : σ < A)
    (hsupp : ∀ k, μ k {x | A < |x|} = 0) (hvar : ∑ k, ∫ x, x ^ 2 ∂μ k ≤ Cν * σ * A)
    (hsmall : Cν * Real.sqrt (σ / A) * Real.log (A / σ) ^ 2 / 4 ≤ Real.log (3 / 2))
    (d : ℝ) (hd : 0 < d) :
    (Measure.pi μ).real {y | d < |∑ k, y k|} ≤
      3 * Real.exp (-(d / (2 * A) * Real.log (A / σ))) := by
  have hA : 0 < A := hσ.trans hσA
  set c : ℝ → ℝ := fun x => max (-A) (min A x) with hc
  have hcm : Measurable c := by
    rw [hc]; exact (continuous_const.max (continuous_const.min continuous_id)).measurable
  have hcx : ∀ x, |x| ≤ A → c x = x := fun x hx => by
    simp only [hc]
    rw [min_eq_right (abs_le.1 hx).2, max_eq_right (abs_le.1 hx).1]
  have hcneg : ∀ x, -c x = c (-x) := by
    intro x
    simp only [hc]
    rcases le_total x (-A) with h | h
    · rw [min_eq_right (by linarith : x ≤ A), max_eq_left h, min_eq_left (by linarith : A ≤ -x),
        max_eq_right (by linarith : -A ≤ A)]
      ring
    · rcases le_total x A with h' | h'
      · rw [min_eq_right h', max_eq_right h, min_eq_right (by linarith : -x ≤ A),
          max_eq_right (by linarith : -A ≤ -x)]
      · rw [min_eq_left h', max_eq_right (by linarith : -A ≤ A),
          min_eq_right (by linarith : -x ≤ A), max_eq_left (by linarith : -x ≤ -A)]
  have hbd : ∀ (k : Fin m) (ω : Fin m → ℝ), |c (ω k)| ≤ A := fun k ω =>
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hae : ∀ᵐ y ∂Measure.pi μ, ∀ k, |y k| ≤ A := by
    rw [ae_all_iff]
    intro k
    have hs : MeasurableSet {x : ℝ | A < |x|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    have h0 : (Measure.pi μ) (Function.eval k ⁻¹' {x : ℝ | A < |x|}) = 0 :=
      ((measurePreserving_eval μ k).measure_preimage hs.nullMeasurableSet).trans (hsupp k)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with y hy
    simpa using hy
  have hmap : ∀ (k : Fin m) (f : ℝ → ℝ), Measurable f →
      (Measure.pi μ).map (fun ω => f (ω k)) = (μ k).map f := by
    intro k f hf
    rw [show (fun ω : Fin m → ℝ => f (ω k)) = f ∘ Function.eval k from rfl,
      ← Measure.map_map hf (measurable_pi_apply k), (measurePreserving_eval μ k).map_eq]
  have hmeas : ∀ k, Measurable fun ω : Fin m → ℝ => c (ω k) := fun k =>
    hcm.comp (measurable_pi_apply k)
  have hind : iIndepFun (fun k (ω : Fin m → ℝ) => c (ω k)) (Measure.pi μ) :=
    iIndepFun_pi (X := fun _ => c) fun _ => hcm.aemeasurable
  have hsymm' : ∀ k, (Measure.pi μ).map (fun ω => c (ω k)) =
      (Measure.pi μ).map (fun ω => -c (ω k)) := by
    intro k
    rw [hmap k c hcm, hmap k (fun x => -c x) hcm.neg,
      show (fun x => -c x) = c ∘ Neg.neg from funext fun x => hcneg x,
      ← Measure.map_map hcm measurable_neg, hsymm k]
  have hvar' : ∑ k, ∫ ω, c (ω k) ^ 2 ∂Measure.pi μ ≤ Cν * σ * A := by
    refine le_of_eq_of_le (Finset.sum_congr rfl fun k _ => ?_) hvar
    rw [ctv_integral_eval μ k (f := fun x => c x ^ 2) (hcm.pow_const 2)]
    refine integral_congr_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hsupp k)] with x hx
    rw [hcx x (by simpa using hx)]
  have htail := total_tail (Measure.pi μ) (fun k ω => c (ω k)) hmeas hind hsymm' hσ hσA hbd
    hvar' hsmall d hd
  refine le_of_eq_of_le (measureReal_congr ?_) htail
  filter_upwards [hae] with y hy
  have : ∑ k, c (y k) = ∑ k, y k := Finset.sum_congr rfl fun k _ => hcx _ (hy k)
  change (d < |∑ k, y k|) ↔ (d < |∑ k, c (y k)|)
  rw [this]

/-- The completed status is the image of the unconditioned total shift of the cell choice
under `d ↦ (0, d)`, when the root strengths are the `n` ordinary copies and the residual
piece. -/
private theorem ctv_completeStatus_eq {L : ℕ} (χ : ℝ → ℝ) (A σ τ : ℝ) (n : ℕ)
    (cc : CellChoice L) (h : CopySplit σ τ n cc) :
    completeStatus χ A σ τ n =
      ((Measure.pi fun k => shiftLaw χ A (cc.b k)).map fun y => ∑ k, y k).map
        fun d => ((0 : ℝ), d) := by
  obtain ⟨fr, v₀, E, m, b⟩ := cc
  obtain ⟨hn, hb⟩ := h
  simp only at hn hb ⊢
  subst hn
  have hmeas : Measurable fun y : Fin (n + 1) → ℝ => ∑ k, y k :=
    Finset.measurable_sum _ fun k _ => measurable_pi_apply k
  rw [Measure.map_map (by fun_prop) hmeas]
  unfold completeStatus
  congr 2
  funext k
  simp only [copyLaw]
  rw [← hb k, Real.toNNReal_coe]

/-! ### The scales -/

/-- The rows of the scales for large `M`: `M ≥ 210`, `log(A_*/σ) ≥ K` and
`d_*/(2A_*) ≥ M³/2`. -/
private theorem ctv_rows (K : ℝ) : ∀ᶠ M in atTop, 210 ≤ M ∧
    K ≤ Real.log (shiftCut M / markProb M) ∧ M ^ 3 / 2 ≤ totalCut M / (2 * shiftCut M) := by
  have hr : (0 : ℝ) < 1 - 5 / 10 ^ 9 - 1 / 2 := by norm_num
  filter_upwards [eventually_ge_atTop 210,
    (tendsto_rpow_atTop hr).eventually_ge_atTop (1240 + |K| + 1)] with M hM hv
  have hM0 : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  refine ⟨hM, ?_, ?_⟩
  · have hlog : Real.log (shiftCut M / markProb M) = transP M - 620 * Real.log M := by
      rw [shiftCut, markProb, Real.log_div (Real.rpow_pos_of_pos hM0 _).ne' (Real.exp_pos _).ne',
        Real.log_rpow hM0, Real.log_exp]
      ring
    rw [hlog, transP_eq_rpow hM0]
    have hl : Real.log M ≤ M ^ (1 / 2 : ℝ) / (1 / 2) := Real.log_le_rpow_div hM0.le (by norm_num)
    have hsplit : M ^ (1 - 5 / 10 ^ 9 : ℝ) =
        M ^ (1 / 2 : ℝ) * M ^ (1 - 5 / 10 ^ 9 - 1 / 2 : ℝ) := by
      rw [← Real.rpow_add hM0]; norm_num
    have hu : 1 ≤ M ^ (1 / 2 : ℝ) := Real.one_le_rpow hM1 (by norm_num)
    rw [hsplit]
    set u := M ^ (1 / 2 : ℝ)
    set v := M ^ (1 - 5 / 10 ^ 9 - 1 / 2 : ℝ)
    have h1 : u * (v - 1240) ≤ u * v - 620 * Real.log M := by nlinarith
    have h2 : v - 1240 ≤ u * (v - 1240) := by nlinarith [abs_nonneg K]
    linarith [le_abs_self K]
  · have e : totalCut M / (2 * shiftCut M) = M ^ (-(1 / 20 : ℝ) - -(620 : ℝ)) / 2 := by
      rw [totalCut, shiftCut, Real.rpow_sub hM0]; ring
    rw [e]
    have h3 : M ^ (3 : ℝ) ≤ M ^ (-(1 / 20 : ℝ) - -(620 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h3
    linarith

/-- The smallness hypothesis of (38.29) once `log(A/σ) ≥ 36 C + 1`: then `σ < A` and
`C (σ/A)^{1/2} log²(A/σ)/4 ≤ log(3/2)`. -/
private theorem ctv_small {C A σ : ℝ} (hC : 0 < C) (hσ : 0 < σ) (hA : 0 < A)
    (hQ : 36 * C + 1 ≤ Real.log (A / σ)) :
    σ < A ∧ C * Real.sqrt (σ / A) * Real.log (A / σ) ^ 2 / 4 ≤ Real.log (3 / 2) := by
  set Q := Real.log (A / σ) with hQdef
  have hQ0 : 0 < Q := by linarith
  have hAσ : A / σ = Real.exp Q := (Real.exp_log (div_pos hA hσ)).symm
  refine ⟨?_, ?_⟩
  · have : 1 < A / σ := by rw [hAσ]; exact Real.one_lt_exp_iff.2 hQ0
    exact (one_lt_div hσ).1 this
  · have hσA : σ / A = Real.exp (-Q) := by rw [Real.exp_neg, ← hAσ, inv_div]
    have hsq : Real.sqrt (σ / A) = (Real.exp (Q / 2))⁻¹ := by
      rw [hσA, ← Real.exp_half, ← Real.exp_neg]; ring_nf
    rw [hsq]
    have h3 : (Q / 2) ^ 3 / 6 ≤ Real.exp (Q / 2) := by
      have := Real.pow_div_factorial_le_exp (Q / 2) (by linarith) 3
      simpa [Nat.factorial] using this
    have hlog : (1 : ℝ) / 3 ≤ Real.log (3 / 2) := by
      have := Real.one_sub_inv_le_log_of_pos (x := 3 / 2) (by norm_num)
      norm_num at this ⊢
      linarith
    have hpos : 0 < (Q / 2) ^ 3 / 6 := by positivity
    calc C * (Real.exp (Q / 2))⁻¹ * Q ^ 2 / 4 ≤ C * ((Q / 2) ^ 3 / 6)⁻¹ * Q ^ 2 / 4 := by
          gcongr
      _ = 12 * C / Q := by field_simp; ring
      _ ≤ 1 / 3 := by rw [div_le_iff₀ hQ0]; linarith
      _ ≤ Real.log (3 / 2) := hlog

/-! ### The two bounds -/

/-- The total variation step of §46.2: for observables in `[0, 1]`, the completed
statuses and the conditioned ones differ by at most `N²` times the tail (38.29). -/
theorem complete_tv {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (κ C₀ C c D₁ D₂ Db : ℝ)
    (hκ : 0 < κ) (hC₀ : 0 ≤ C₀) (hC : 0 < C) (hc : 0 < c) (hD₁ : C₀ + 5 < D₁)
    (hD₂ : 2 * C₀ + 5 ≤ D₂) (hDb : 4 ≤ Db) :
    ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∀ cc : CellChoice (cellSide M), CellAdmissible κ C₀ C c M cc →
      ∀ (τ : ℝ) (n : ℕ), CopySplit (markProb M) τ n cc →
      ∀ (N : ℕ) [NeZero N] (c₀ : Site N) (T : ℝ) (g : Sample N → ℝ≥0∞), Measurable g →
        (∀ w, g w ≤ 1) →
        ∫⁻ w, g w ∂stdExposed χ M D₁ D₂ Db cc N c₀ (fun _ =>
          (totalShiftLaw χ (shiftCut M) (totalCut M) cc.b).map fun d => ((0 : ℝ), d)) ≤
            ∫⁻ w, g w ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n ∅ +
              ENNReal.ofReal ((N : ℝ) ^ 2 * (3 * Real.exp
                (-(totalCut M / (2 * shiftCut M) * Real.log (shiftCut M / markProb M))))) ∧
        ∫⁻ w, g w ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n ∅ ≤
            ∫⁻ w, g w ∂stdExposed χ M D₁ D₂ Db cc N c₀ (fun _ =>
          (totalShiftLaw χ (shiftCut M) (totalCut M) cc.b).map fun d => ((0 : ℝ), d)) +
              ENNReal.ofReal ((N : ℝ) ^ 2 * (3 * Real.exp
                (-(totalCut M / (2 * shiftCut M) * Real.log (shiftCut M / markProb M))))) := by
  obtain ⟨Cs, hCs, hCt⟩ := shift_sum_tail hχ
  obtain ⟨M₁, hM₁⟩ := stdCellLaw_isProb hχ κ C₀ C c D₁ D₂ Db hκ hC₀ hC hc hD₁ hD₂ hDb
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.1 (ctv_rows (36 * Cs + 1))
  refine ⟨max M₁ M₂, fun M hM cc hadm τ n hsplit N _ c₀ T g hg hg1 => ?_⟩
  obtain ⟨hM210, hQ, hE⟩ := hM₂ M (le_trans (le_max_right _ _) hM)
  have hM0 : 0 < M := by linarith
  have hμ := hM₁ M (le_trans (le_max_left _ _) hM) cc hadm
  set A := shiftCut M with hAdef
  set σ := markProb M with hσdef
  set d := totalCut M with hddef
  have hA : 0 < A := Real.rpow_pos_of_pos hM0 _
  have hσ : 0 < σ := Real.exp_pos _
  have hd : 0 < d := Real.rpow_pos_of_pos hM0 _
  obtain ⟨hσA, hsmall⟩ := ctv_small hCs hσ hA hQ
  have := fun k => ctv_shiftLaw_prob hχ hA (cc.b k)
  set ρ : Measure ℝ := (Measure.pi fun k => shiftLaw χ A (cc.b k)).map fun y => ∑ k, y k
    with hρ
  have hsum_meas : Measurable fun y : Fin cc.n → ℝ => ∑ k, y k :=
    Finset.measurable_sum _ fun k _ => measurable_pi_apply k
  set S : Set ℝ := {x | |x| ≤ d} with hS
  have hSm : MeasurableSet S := measurableSet_le continuous_abs.measurable measurable_const
  set tail := 3 * Real.exp (-(d / (2 * A) * Real.log (A / σ))) with htail
  -- the second moments of the pieces
  have hvar : ∑ k, ∫ x, x ^ 2 ∂shiftLaw χ A (cc.b k) ≤ Cs * σ * A := by
    calc ∑ k, ∫ x, x ^ 2 ∂shiftLaw χ A (cc.b k) ≤ ∑ k, Cs * (cc.b k : ℝ) * A :=
          Finset.sum_le_sum fun k _ => ?_
      _ = Cs * σ * A := by rw [← Finset.sum_mul, ← Finset.mul_sum, hadm.strengths]
    have hbk : (cc.b k : ℝ) ≤ A :=
      ((Finset.single_le_sum (fun j _ => (cc.b j).coe_nonneg) (Finset.mem_univ k)).trans
        hadm.strengths.le).trans hσA.le
    have h := (hCt 1 (fun _ => cc.b k) (cc.b k) A 1 hA (by simp) hbk one_pos Finset.univ).2
    have e := ctv_integral_eval (fun _ : Fin 1 => shiftLaw χ A (cc.b k)) 0
      (f := fun x => x ^ 2) (by fun_prop)
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at h
    rw [← e]
    exact h
  -- the tail (38.29)
  have htl : ρ.real Sᶜ ≤ tail := by
    have : ρ.real Sᶜ =
        (Measure.pi fun k => shiftLaw χ A (cc.b k)).real {y | d < |∑ k, y k|} := by
      rw [hρ, map_measureReal_apply hsum_meas hSm.compl]
      congr 1
      ext y
      simp [hS]
    rw [this]
    exact ctv_clamp_tail _ (fun k => ctv_shiftLaw_symm hχ A (cc.b k)) hσ hσA
      (fun k => ctv_shiftLaw_support hχ hA (cc.b k)) hvar hsmall d hd
  have htail1 : tail < 1 := by
    have hEp : 0 ≤ d / (2 * A) := by positivity
    have hE2 : 2 ≤ d / (2 * A) * Real.log (A / σ) := by
      have : (1 : ℝ) ≤ Real.log (A / σ) := by linarith
      have h210 : (210 : ℝ) ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ (by norm_num) hM210 3
      calc (2 : ℝ) ≤ M ^ 3 / 2 := by linarith
        _ ≤ d / (2 * A) := hE
        _ ≤ d / (2 * A) * Real.log (A / σ) := le_mul_of_one_le_right hEp this
    have h3 : 3 < Real.exp 2 := by linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
    have : Real.exp (-(d / (2 * A) * Real.log (A / σ))) ≤ (Real.exp 2)⁻¹ := by
      rw [← Real.exp_neg]; exact Real.exp_le_exp.2 (by linarith)
    rw [htail]
    have hx : 3 * (Real.exp 2)⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one (Real.exp_pos 2)]; exact h3
    linarith
  have hSpos : ρ S ≠ 0 := by
    intro h0
    have : ρ.real Sᶜ = 1 := by
      rw [probReal_compl_eq_one_sub hSm, measureReal_def, h0]; simp
    linarith
  -- the statuses
  have hcomp := ctv_completeStatus_eq χ A σ τ n cc hsplit
  have hmask : maskStatus χ M τ T n (∅ : Finset (Site N)) =
      fun _ => ρ.map fun x => ((0 : ℝ), x) := by
    funext x
    simp only [maskStatus, stageStatus, Finset.notMem_empty, ite_false]
    exact hcomp
  have hcondP : IsProbabilityMeasure (ProbabilityTheory.cond ρ S) :=
    cond_isProbabilityMeasure_of_finite hSpos (measure_ne_top _ _)
  have hT : IsProbabilityMeasure (totalShiftLaw χ A d cc.b) := hcondP
  have hpair : Measurable fun x : ℝ => ((0 : ℝ), x) := by fun_prop
  have hst : ∀ (_ : Site N) (B : Set (ℝ × ℝ)), MeasurableSet B →
      |((totalShiftLaw χ A d cc.b).map fun x => ((0 : ℝ), x)).real B -
        (ρ.map fun x => ((0 : ℝ), x)).real B| ≤ ρ.real Sᶜ := by
    intro _ B hB
    rw [map_measureReal_apply hpair hB, map_measureReal_apply hpair hB, abs_sub_comm]
    exact ctv_cond_tv ρ hSm hSpos _
  -- the exposed laws
  have hexp : ∀ B, MeasurableSet B →
      |(stdExposed χ M D₁ D₂ Db cc N c₀ fun _ =>
          (totalShiftLaw χ A d cc.b).map fun x => ((0 : ℝ), x)).real B -
        (maskLaw χ M D₁ D₂ Db cc N c₀ τ T n ∅).real B| ≤ (N : ℝ) ^ 2 * tail := by
    intro B hB
    rw [maskLaw, hmask]
    unfold stdExposed
    refine (ctv_exposed_tv N (cellSide M) (candPeriod M) c₀ M σ _ _ _
      (fun _ => inferInstance) (fun _ => inferInstance) measureReal_nonneg hst hB).trans ?_
    exact mul_le_mul_of_nonneg_left htl (by positivity)
  have hP1 : IsProbabilityMeasure (stdExposed χ M D₁ D₂ Db cc N c₀ fun _ =>
      (totalShiftLaw χ A d cc.b).map fun x => ((0 : ℝ), x)) :=
    exposedLaw_isProbability _ _ _ _ _ _ _ _ fun _ => inferInstance
  have hP2 : IsProbabilityMeasure (maskLaw χ M D₁ D₂ Db cc N c₀ τ T n ∅) := by
    rw [maskLaw, hmask]
    exact exposedLaw_isProbability _ _ _ _ _ _ _ _ fun _ => inferInstance
  have hδ : 0 ≤ (N : ℝ) ^ 2 * tail := by positivity
  refine ⟨ctv_lintegral_le _ _ hδ (fun B hB => ?_) hg hg1,
    ctv_lintegral_le _ _ hδ (fun B hB => ?_) hg hg1⟩
  · linarith [(abs_le.1 (hexp B hB)).2]
  · linarith [(abs_le.1 (hexp B hB)).1]

/-- The total variation cost of §46.2 at the reference side:
`V · 3 e^{-(d_*/2A_*) log(A_*/σ)} ≤ N^{-101}`. -/
theorem complete_tv_small {cκ Cκ CT CN : ℝ} (hcκ : 0 < cκ) (hCκ : 0 < Cκ)
    (hCT : 1 ≤ CT) (hCN : 100 * (4 + CT) ≤ CN) :
    ∀ᶠ M in atTop, ∀ Y : ℝ, cκ ≤ Y → Y ≤ Cκ * Real.log M →
      (refSide M CN (trialMass M / Y) : ℝ) ^ 2 * (3 * Real.exp
          (-(totalCut M / (2 * shiftCut M) * Real.log (shiftCut M / markProb M)))) ≤
        (refSide M CN (trialMass M / Y) : ℝ) ^ (-(101 : ℝ)) := by
  filter_upwards [comparison_scales_eventually hcκ hCκ hCT hCN, ctv_rows 1] with M hM hrow
  intro Y hY1 hY2
  obtain ⟨-, -, -, -, -, h26, hlogN, -, -⟩ := hM Y hY1 hY2
  obtain ⟨hM210, hQ, hE⟩ := hrow
  have hM0 : 0 < M := by linarith
  set N : ℝ := (refSide M CN (trialMass M / Y) : ℝ) with hNdef
  have hN : 0 < N := lt_of_lt_of_le (by norm_num) h26
  set E := totalCut M / (2 * shiftCut M) * Real.log (shiftCut M / markProb M) with hEdef
  have hEp : 0 ≤ totalCut M / (2 * shiftCut M) :=
    div_nonneg (Real.rpow_pos_of_pos hM0 _).le
      (mul_nonneg (by norm_num) (Real.rpow_pos_of_pos hM0 _).le)
  have hEge : 103 * M ^ 2 + 2 ≤ E := by
    calc 103 * M ^ 2 + 2 ≤ M ^ 3 / 2 := by nlinarith
      _ ≤ totalCut M / (2 * shiftCut M) := hE
      _ ≤ E := le_mul_of_one_le_right hEp hQ
  have hlog3 : Real.log 3 ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    linarith [Real.add_one_le_exp (2 : ℝ)]
  rw [← Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hN _),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
    Real.log_pow, Real.log_exp, Real.log_rpow hN]
  push_cast
  nlinarith

end Anderson2D.Comparison
