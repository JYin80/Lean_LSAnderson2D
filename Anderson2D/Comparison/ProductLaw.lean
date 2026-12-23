module

public import Anderson2D.Comparison.Iteration
public import Anderson2D.Sampling.AuxSampling

/-!
# The physical product law restored, (37.8)

With every candidate at the completed status whose total shift is conditioned on `|d| ≤ d_*`,
the exposed law is the physical law: potential `ω/√M` with `ω` standard Gaussian, strengths `0`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter
open scoped ENNReal NNReal

noncomputable section

set_option synthInstance.maxSize 256

namespace Anderson2D.Comparison

open Anderson2D.Transmission Anderson2D.Transmission.Resonant Anderson2D.Boundary
  Anderson2D.Sampling

/-- The physical law of §46.2: potential `ω/√M` with `ω ∼ noiseLaw N`, strengths
`0`. -/
def physLaw (N : ℕ) [NeZero N] (M : ℝ) : Measure (Sample N) :=
  (noiseLaw N).map fun ω => ((fun x => ω x / Real.sqrt M), (0 : Site N → ℝ))

/-! ### Finite mass of the marked law -/

/-- The bump law has finite mass for every width. -/
private theorem productLaw_bumpLaw_finite (w : ℝ) : IsFiniteMeasure (bumpLaw w) := by
  obtain ⟨h1, h2, -, -⟩ := bumpF_spec
  rcases lt_or_ge 0 w with hw | hw
  · have hi : Integrable bumpF := Integrable.of_integral_ne_zero (by rw [h1]; exact one_ne_zero)
    have hi' : Integrable fun y : ℝ => bumpF (y / w) / w := (hi.comp_div hw.ne').div_const w
    refine ⟨?_⟩
    rw [bumpLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hi'.2.lt_top.trans_le' (lintegral_mono fun y => by
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _))
  · have h0 : (fun y => ENNReal.ofReal (bumpF (y / w) / w)) = 0 := by
      funext y
      simp only [Pi.zero_apply]
      exact ENNReal.ofReal_eq_zero.2 (div_nonpos_of_nonneg_of_nonpos (h2 _) hw)
    rw [bumpLaw, h0, withDensity_zero]
    infer_instance

/-- The product law of the marked variables has finite mass. -/
private theorem productLaw_markedPrior_finite (L : ℕ) (D₁ D₂ Db ε : ℝ) :
    IsFiniteMeasure (markedPrior L D₁ D₂ Db ε) := by
  have : ∀ w, IsFiniteMeasure (bumpLaw w) := productLaw_bumpLaw_finite
  have : ∀ r, IsFiniteMeasure (unifLaw r) := fun r => by unfold unifLaw; infer_instance
  unfold markedPrior boundaryLaw
  infer_instance

/-- The marked law in cell coordinates has finite mass. -/
private theorem productLaw_cellMarked_finite (L : ℕ) (D₁ D₂ Db : ℝ) (cc : CellChoice L) :
    IsFiniteMeasure (cellMarked L D₁ D₂ Db cc) := by
  have := productLaw_markedPrior_finite L D₁ D₂ Db (shellResp L cc.v₀ cc.E)
  unfold cellMarked markedLaw
  infer_instance

/-! ### The Gaussian product density -/

/-- The product of `N(0, M⁻¹)` laws has the density `φ_M` with respect to Lebesgue measure. -/
private theorem productLaw_pi_gauss {ι : Type*} [Fintype ι] {M : ℝ} (hM : 0 < M) :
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

/-- The image of `N(0, 1)^{⊗ Site N}` under `ω ↦ ω/√M` is `N(0, M⁻¹)^{⊗ Site N}`. -/
private theorem productLaw_noise_scale (N : ℕ) [NeZero N] {M : ℝ} (hM : 0 < M) :
    (noiseLaw N).map (fun ω x => ω x / Real.sqrt M) =
      Measure.pi fun _ : Site N => gaussianReal 0 (Real.toNNReal M⁻¹) := by
  have hf : (fun (ω : Site N → ℝ) (x : Site N) => ω x / Real.sqrt M) =
      fun ω x => (fun _ : Site N => fun t : ℝ => (Real.sqrt M)⁻¹ * t) x (ω x) := by
    funext ω x; rw [div_eq_inv_mul]
  rw [noiseLaw, hf, Measure.pi_map_pi (fun _ => (measurable_const_mul _).aemeasurable)]
  congr 1
  funext x
  rw [gaussianReal_map_const_mul, mul_zero]
  congr 1
  ext
  simp only [NNReal.coe_mk, mul_one, inv_pow,
    Real.sq_sqrt hM.le, Real.coe_toNNReal _ (inv_nonneg.2 hM.le)]

/-! ### The cell vector at the conditioned status -/

/-- The cell vector read at a candidate from a cell with its status: the cell coordinates,
with the used root shift added at the root on the marked branch. -/
def productLaw_cellRead (L : ℕ) (q : (Bool × CellCoord L) × (ℝ × ℝ)) : CellCoord L :=
  fun s => q.1.2 s + (if s = none ∧ q.1.1 = true then q.2.2 else 0)

/-- Reading the cell vector is measurable. -/
private theorem productLaw_cellRead_meas (L : ℕ) : Measurable (productLaw_cellRead L) := by
  refine Measurable.of_eval fun s => ?_
  unfold productLaw_cellRead
  refine ((measurable_pi_apply s).comp (measurable_snd.comp measurable_fst)).add ?_
  by_cases hs : s = none
  · simp only [hs, true_and]
    exact Measurable.ite (measurableSet_eq_fun (measurable_fst.comp measurable_fst)
      measurable_const) (measurable_snd.comp measurable_snd) measurable_const
  · simp [hs]

/-- On the marked branch the cell vector read is the root shift of the cell coordinates. -/
private theorem productLaw_cellRead_true (L : ℕ) (y : CellCoord L) (t d : ℝ) :
    productLaw_cellRead L ((true, y), (t, d)) = rootShift L d y := by
  funext s
  rcases s with _ | s
  · simp [productLaw_cellRead, rootShift]
  · simp [productLaw_cellRead, rootShift]

/-- On the unmarked branch the cell vector read is the cell coordinates. -/
private theorem productLaw_cellRead_false (L : ℕ) (y : CellCoord L) (p : ℝ × ℝ) :
    productLaw_cellRead L ((false, y), p) = y := by
  funext s
  simp [productLaw_cellRead]

/-- Restricting a two-branch law to the marked branch. -/
private theorem productLaw_restrict_true {X : Type*} [MeasurableSpace X] (ν₁ ν₂ : Measure X)
    [SFinite ν₁] [SFinite ν₂] :
    ((Measure.dirac true).prod ν₁ + (Measure.dirac false).prod ν₂).restrict
      {p : Bool × X | p.1 = true} = (Measure.dirac true).prod ν₁ := by
  have hs : {p : Bool × X | p.1 = true} = {true} ×ˢ Set.univ := by ext p; simp
  rw [Measure.restrict_add, hs, ← Measure.prod_restrict, ← Measure.prod_restrict,
    Measure.restrict_univ, Measure.restrict_univ, Measure.restrict_singleton,
    Measure.restrict_singleton]
  simp

/-- Restricting a two-branch law to the unmarked branch. -/
private theorem productLaw_restrict_false {X : Type*} [MeasurableSpace X] (ν₁ ν₂ : Measure X)
    [SFinite ν₁] [SFinite ν₂] :
    ((Measure.dirac true).prod ν₁ + (Measure.dirac false).prod ν₂).restrict
      {p : Bool × X | p.1 = false} = (Measure.dirac false).prod ν₂ := by
  have hs : {p : Bool × X | p.1 = false} = {false} ×ˢ Set.univ := by ext p; simp
  rw [Measure.restrict_add, hs, ← Measure.prod_restrict, ← Measure.prod_restrict,
    Measure.restrict_univ, Measure.restrict_univ, Measure.restrict_singleton,
    Measure.restrict_singleton]
  simp

/-- The cell at the conditioned status (37.8): with the marked branch at subdensity `p f`, the
root shift drawn from the conditioned total shift law, and the unmarked branch at subdensity
`φ_M - p f_c`, the cell vector read has law `N(0, M⁻¹)` in every cell coordinate. -/
private theorem productLaw_cell_map (χ : ℝ → ℝ) {M : ℝ} (hM : 0 < M) (D₁ D₂ Db : ℝ)
    (cc : CellChoice (cellSide M))
    (hac : cellMarked (cellSide M) D₁ D₂ Db cc ≪ volume)
    (hrec : ENNReal.ofReal (markProb M) • cellCompleted (cellSide M) χ M D₁ D₂ Db cc +
          volume.withDensity (fun y => ENNReal.ofReal (gaussDens M y -
            markProb M * completedDens (cellSide M) χ M D₁ D₂ Db cc y)) =
        volume.withDensity fun y => ENNReal.ofReal (gaussDens M y)) :
    (cellStateLaw (stdCellLaw χ M D₁ D₂ Db cc)
        ((totalShiftLaw χ (shiftCut M) (totalCut M) cc.b).map fun d => ((0 : ℝ), d))).map
      (productLaw_cellRead (cellSide M)) =
      Measure.pi fun _ : CellSlot (cellSide M) => gaussianReal 0 (Real.toNNReal M⁻¹) := by
  set μm := cellMarked (cellSide M) D₁ D₂ Db cc
  set ρ := totalShiftLaw χ (shiftCut M) (totalCut M) cc.b
  set un : Measure (CellCoord (cellSide M)) := volume.withDensity (fun y =>
    ENNReal.ofReal (gaussDens M y - markProb M * completedDens (cellSide M) χ M D₁ D₂ Db cc y))
  have hρ : IsFiniteMeasure ρ := by
    simp only [ρ, totalShiftLaw]
    infer_instance
  have hfin : IsFiniteMeasure μm := productLaw_cellMarked_finite (cellSide M) D₁ D₂ Db cc
  have hσ0 : 0 ≤ markProb M := (Real.exp_pos _).le
  have hmk : volume.withDensity (fun y => ENNReal.ofReal
      (markProb M * markedDens (cellSide M) D₁ D₂ Db cc y)) =
      ENNReal.ofReal (markProb M) • μm := by
    conv_rhs => rw [← Measure.withDensity_rnDeriv_eq μm volume hac]
    rw [← withDensity_smul _ (Measure.measurable_rnDeriv _ _)]
    refine withDensity_congr_ae ?_
    filter_upwards [Measure.rnDeriv_lt_top μm volume] with y hy
    simp only [Pi.smul_apply, smul_eq_mul, markedDens]
    rw [ENNReal.ofReal_mul hσ0, ENNReal.ofReal_toReal hy.ne]
  have hstd : stdCellLaw χ M D₁ D₂ Db cc =
      (Measure.dirac true).prod (ENNReal.ofReal (markProb M) • μm) +
        (Measure.dirac false).prod un := by
    rw [stdCellLaw, cellLaw, hmk]
  have hrd := productLaw_cellRead_meas (cellSide M)
  have hg : Measurable fun d : ℝ => ((0 : ℝ), d) := measurable_const.prodMk measurable_id
  have h1 : ((((Measure.dirac true).prod (ENNReal.ofReal (markProb M) • μm)).prod
      (ρ.map fun d => ((0 : ℝ), d))).map (productLaw_cellRead (cellSide M))) =
      ENNReal.ofReal (markProb M) • cellCompleted (cellSide M) χ M D₁ D₂ Db cc := by
    rw [Measure.dirac_prod, Measure.map_prod_map _ _ measurable_prodMk_left hg,
      Measure.map_map hrd (measurable_prodMk_left.prodMap hg), Measure.prod_smul_left,
      Measure.map_smul, cellCompleted]
    · congr 2
      funext p
      exact productLaw_cellRead_true (cellSide M) p.1 0 p.2
    · exact (hrd.comp (measurable_prodMk_left.prodMap hg)).aemeasurable
  have h2 : ((((Measure.dirac false).prod un).prod (Measure.dirac ((0 : ℝ), (0 : ℝ)))).map
      (productLaw_cellRead (cellSide M))) = un := by
    rw [Measure.dirac_prod, Measure.prod_dirac, Measure.map_map measurable_prodMk_right
        measurable_prodMk_left, Measure.map_map hrd (measurable_prodMk_right.comp
        measurable_prodMk_left)]
    conv_rhs => rw [← Measure.map_id (μ := un)]
    congr 1
    funext y
    exact productLaw_cellRead_false (cellSide M) y (0, 0)
  rw [cellStateLaw, hstd, productLaw_restrict_true, productLaw_restrict_false,
    Measure.map_add _ _ hrd, h1, h2, hrec, productLaw_pi_gauss hM]

/-- At the conditioned status every relative strength vanishes almost surely. -/
private theorem productLaw_strength_ae {Lc : ℕ} (μ : Measure (Bool × CellCoord Lc))
    [SFinite μ] (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
    ∀ᵐ q ∂cellStateLaw μ (ρ.map fun d => ((0 : ℝ), d)), q.2.1 = 0 := by
  have hg : Measurable fun d : ℝ => ((0 : ℝ), d) := measurable_const.prodMk measurable_id
  have h1 : ∀ᵐ x ∂ρ.map (fun d => ((0 : ℝ), d)), x.1 = 0 :=
    (ae_map_iff hg.aemeasurable (measurableSet_eq_fun measurable_fst measurable_const)).2
      (ae_of_all _ fun _ => rfl)
  have h2 : ∀ᵐ x ∂Measure.dirac ((0 : ℝ), (0 : ℝ)), x.1 = 0 := by
    rw [ae_dirac_eq]
    exact Filter.eventually_pure.2 rfl
  rw [cellStateLaw, ae_add_measure_iff]
  exact ⟨Measure.quasiMeasurePreserving_snd.ae h1, Measure.quasiMeasurePreserving_snd.ae h2⟩

/-! ### Cells and streets on the torus -/

section Placement

/-- The plane points of the cell slots have both coordinates in `[-(10 L + 1), 10 L + 1]`. -/
private theorem productLaw_slotPlane_bound {Lc : ℕ} (hLc : 1 ≤ Lc) (s : CellSlot Lc) :
    (-(10 * (Lc : ℤ) + 1) ≤ (slotPlane Lc s).1 ∧ (slotPlane Lc s).1 ≤ 10 * Lc + 1) ∧
      (-(10 * (Lc : ℤ) + 1) ≤ (slotPlane Lc s).2 ∧ (slotPlane Lc s).2 ≤ 10 * Lc + 1) := by
  have hcell : ∀ x : Plane, x ∈ cellSet Lc →
      (-(10 * (Lc : ℤ) + 1) ≤ x.1 ∧ x.1 ≤ 10 * Lc + 1) ∧
        (-(10 * (Lc : ℤ) + 1) ≤ x.2 ∧ x.2 ≤ 10 * Lc + 1) := by
    intro x hx
    simp only [cellSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
    omega
  rcases s with _ | s | q
  · simp only [slotPlane, Prod.fst_zero, Prod.snd_zero]
    constructor <;> constructor <;> omega
  · exact hcell _ (Finset.mem_of_mem_erase s.property)
  · have hq : layerSite Lc q ∈ Set.range (layerSite Lc) := ⟨q, rfl⟩
    rw [(layerSite_spec Lc hLc).2] at hq
    obtain ⟨-, x, hx, hadj⟩ := hq
    simp only [cellSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
    simp only [planeAdj] at hadj
    change (-(10 * (Lc : ℤ) + 1) ≤ (layerSite Lc q).1 ∧ (layerSite Lc q).1 ≤ 10 * Lc + 1) ∧
      (-(10 * (Lc : ℤ) + 1) ≤ (layerSite Lc q).2 ∧ (layerSite Lc q).2 ≤ 10 * Lc + 1)
    omega

/-- The plane points of distinct cell slots are distinct. -/
private theorem productLaw_slotPlane_injective {Lc : ℕ} (hLc : 1 ≤ Lc) :
    Function.Injective (slotPlane Lc) := by
  have h0 : (0 : Plane) ∈ cellSet Lc := by
    simp only [cellSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Prod.fst_zero,
      Prod.snd_zero]
    omega
  have hlay : ∀ q, slotPlane Lc (some (Sum.inr q)) ∉ cellSet Lc := fun q => by
    have hq : slotPlane Lc (some (Sum.inr q)) ∈ Set.range (layerSite Lc) := ⟨q, rfl⟩
    rw [(layerSite_spec Lc hLc).2] at hq
    exact hq.1
  intro s s' h
  rcases s with _ | s | q <;> rcases s' with _ | s' | q'
  · rfl
  · exact absurd h.symm (Finset.ne_of_mem_erase s'.property)
  · exact absurd (h ▸ h0) (hlay q')
  · exact absurd h (Finset.ne_of_mem_erase s.property)
  · have : s = s' := Subtype.ext h
    rw [this]
  · exact absurd (h ▸ Finset.mem_of_mem_erase s.property) (hlay q')
  · exact absurd (h.symm ▸ h0) (hlay q)
  · exact absurd (h.symm ▸ Finset.mem_of_mem_erase s'.property) (hlay q)
  · have : q = q' := (layerSite_spec Lc hLc).1 h
    rw [this]

/-- The reduction of a torus site modulo a divisor `P` of the side. -/
private theorem productLaw_castHom_val {L P : ℕ} [NeZero L] (hPL : P ∣ L) (a : ZMod L) :
    ZMod.castHom hPL (ZMod P) a = (a.val : ZMod P) := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]

/-- A candidate has the same residue modulo `P` as the base candidate in each coordinate. -/
private theorem productLaw_candSet_residue {L P : ℕ} [NeZero L] (hPL : P ∣ L) {c₀ z : Site L}
    (hz : z ∈ candSet L P c₀) :
    ZMod.castHom hPL (ZMod P) z.1 = ZMod.castHom hPL (ZMod P) c₀.1 ∧
      ZMod.castHom hPL (ZMod P) z.2 = ZMod.castHom hPL (ZMod P) c₀.2 := by
  simp only [candSet, Finset.mem_filter, Finset.mem_univ, true_and] at hz
  obtain ⟨h1, h2⟩ := hz
  refine ⟨?_, ?_⟩
  · rw [← sub_eq_zero, ← map_sub, productLaw_castHom_val, ZMod.natCast_eq_zero_iff]
    exact h1
  · rw [← sub_eq_zero, ← map_sub, productLaw_castHom_val, ZMod.natCast_eq_zero_iff]
    exact h2

/-- The placement of the cells of the candidates `c₀ + (P ℤ)²` on the torus of side `L` is
injective when `P = 100 L_c` divides `L`. -/
private theorem productLaw_placement_injective {L Lc P : ℕ} [NeZero L] (hLc : 1 ≤ Lc)
    (hP : P = 100 * Lc) (hPL : P ∣ L) (c₀ : Site L) :
    Function.Injective fun p : candSet L P c₀ × CellSlot Lc =>
      cellEmb L (p.1 : Site L) (slotPlane Lc p.2) := by
  rintro ⟨⟨c, hc⟩, s⟩ ⟨⟨c', hc'⟩, s'⟩ h
  simp only [cellEmb] at h
  obtain ⟨hc1, hc2⟩ := productLaw_candSet_residue hPL hc
  obtain ⟨hc1', hc2'⟩ := productLaw_candSet_residue hPL hc'
  have hb := productLaw_slotPlane_bound hLc s
  have hb' := productLaw_slotPlane_bound hLc s'
  have key : ∀ (a b : ℤ) (u u' : ZMod L), ZMod.castHom hPL (ZMod P) u =
      ZMod.castHom hPL (ZMod P) u' → u + (a : ZMod L) = u' + (b : ZMod L) →
      -(10 * (Lc : ℤ) + 1) ≤ a → a ≤ 10 * Lc + 1 → -(10 * (Lc : ℤ) + 1) ≤ b →
      b ≤ 10 * Lc + 1 → a = b := by
    intro a b u u' hu hab ha1 ha2 hb1 hb2
    have h1 := congrArg (ZMod.castHom hPL (ZMod P)) hab
    simp only [map_add, map_intCast, hu, add_right_inj] at h1
    have h2 : ((P : ℕ) : ℤ) ∣ b - a := (ZMod.intCast_eq_intCast_iff_dvd_sub a b P).1 h1
    have h3 : b - a = 0 := Int.eq_zero_of_abs_lt_dvd h2 (by
      rw [abs_lt, hP]; push_cast; constructor <;> omega)
    omega
  have hx1 : (slotPlane Lc s).1 = (slotPlane Lc s').1 := by
    refine key _ _ c.1 c'.1 (hc1.trans hc1'.symm) ?_ hb.1.1 hb.1.2 hb'.1.1 hb'.1.2
    exact congrArg Prod.fst h
  have hx2 : (slotPlane Lc s).2 = (slotPlane Lc s').2 := by
    refine key _ _ c.2 c'.2 (hc2.trans hc2'.symm) ?_ hb.2.1 hb.2.2 hb'.2.1 hb'.2.2
    exact congrArg Prod.snd h
  have hs : slotPlane Lc s = slotPlane Lc s' := Prod.ext hx1 hx2
  rw [hs] at h
  have hcc : c = c' := add_right_cancel h
  subst hcc
  rw [productLaw_slotPlane_injective hLc hs]

end Placement

section Rebuild

variable {X N S α : Type*} {e : N → S → X}

/-- For an injective placement the chosen preimage of a cell site is its index. -/
private theorem productLaw_choose (hinj : ∀ c t c' t', e c t = e c' t' → c = c' ∧ t = t')
    (c : N) (t : S) (h : ∃ p : N × S, e p.1 p.2 = e c t) : h.choose = (c, t) := by
  obtain ⟨h1, h2⟩ := hinj _ _ _ _ h.choose_spec
  exact Prod.ext h1 h2

/-- The reassembled configuration at a cell site. -/
private theorem productLaw_rebuild_emb (hinj : ∀ c t c' t', e c t = e c' t' → c = c' ∧ t = t')
    (B : N → S → α) (o : {x : X // ¬∃ p : N × S, e p.1 p.2 = x} → α) (c : N) (t : S) :
    aux_rebuild e (B, o) (e c t) = B c t := by
  have h : ∃ p : N × S, e p.1 p.2 = e c t := ⟨(c, t), rfl⟩
  unfold aux_rebuild
  rw [dite_eq_left h, productLaw_choose hinj c t h]

/-- The reassembled configuration off the cells. -/
private theorem productLaw_rebuild_off (B : N → S → α)
    (o : {x : X // ¬∃ p : N × S, e p.1 p.2 = x} → α) (x : X)
    (h : ¬∃ p : N × S, e p.1 p.2 = x) : aux_rebuild e (B, o) x = o ⟨x, h⟩ := by
  unfold aux_rebuild
  rw [dite_eq_right h]

/-- Reassembling is measurable. -/
private theorem productLaw_rebuild_meas [MeasurableSpace α] :
    Measurable (aux_rebuild (α := α) e) := by
  classical
  refine Measurable.of_eval fun x => ?_
  unfold aux_rebuild
  by_cases h : ∃ p : N × S, e p.1 p.2 = x
  · simp only [dite_eq_left h]
    exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_fst)
  · simp only [dite_eq_right h]
    exact (measurable_pi_apply _).comp measurable_snd

/-- The product law on the torus is the image of the product laws on the cells and off the
cells under reassembling. -/
private theorem productLaw_rebuild_pi [MeasurableSpace α] [Fintype N] [Fintype S] [Fintype X]
    [DecidableEq X] (hinj : ∀ c t c' t', e c t = e c' t' → c = c' ∧ t = t') (μ : Measure α)
    [SigmaFinite μ] :
    Measure.pi (fun _ : X => μ) =
      ((Measure.pi fun _ : N => Measure.pi fun _ : S => μ).prod
        (Measure.pi fun _ : {x : X // ¬∃ p : N × S, e p.1 p.2 = x} => μ)).map
        (aux_rebuild e) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply productLaw_rebuild_meas (MeasurableSet.univ_pi hs)]
  have hpre : aux_rebuild e ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun c => Set.univ.pi fun t => s (e c t)) ×ˢ
        (Set.univ.pi fun o : {x : X // ¬∃ p : N × S, e p.1 p.2 = x} => s o.val) := by
    ext ⟨B, o⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro hx
      refine ⟨fun c t => ?_, fun o' => ?_⟩
      · have := hx (e c t); rwa [productLaw_rebuild_emb hinj] at this
      · have := hx o'.val; rwa [productLaw_rebuild_off B o o'.val o'.property] at this
    · rintro ⟨h1, h2⟩ x
      by_cases h : ∃ p : N × S, e p.1 p.2 = x
      · obtain ⟨⟨c, t⟩, rfl⟩ := h
        rw [productLaw_rebuild_emb hinj]; exact h1 c t
      · rw [productLaw_rebuild_off B o x h]; exact h2 ⟨x, h⟩
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
  simp only [Measure.pi_pi]
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun x => ∃ p : N × S, e p.1 p.2 = x)
    (fun x => μ (s x))]
  congr 1
  have hbij : Function.Bijective
      (fun p : N × S => (⟨e p.1 p.2, p, rfl⟩ : {x : X // ∃ p : N × S, e p.1 p.2 = x})) := by
    refine ⟨fun p q hpq => ?_, fun ⟨x, p, hp⟩ => ⟨p, Subtype.ext hp⟩⟩
    obtain ⟨h1, h2⟩ := hinj _ _ _ _ (congrArg Subtype.val hpq)
    exact Prod.ext h1 h2
  rw [← Fintype.prod_prod_type (fun p : N × S => μ (s (e p.1 p.2)))]
  exact Fintype.prod_equiv (Equiv.ofBijective _ hbij) _ _ fun _ => rfl

/-- Only the values off the cells matter: if `K (C, ·)` reads its second argument only off the
cells, the product law on the torus may be replaced by the product law off the cells. -/
private theorem productLaw_marg [MeasurableSpace α] [Fintype N] [Fintype S] [Fintype X]
    [DecidableEq X] [Zero α] (hinj : ∀ c t c' t', e c t = e c' t' → c = c' ∧ t = t')
    (ν : Measure α) [IsProbabilityMeasure ν] {β Y : Type*} [MeasurableSpace β]
    [MeasurableSpace Y] (P : Measure β) {K : β × (X → α) → Y} (hK : Measurable K)
    (hpt : ∀ C B o, K (C, aux_rebuild e (B, o)) = K (C, aux_rebuild e (fun _ _ => 0, o))) :
    (P.prod (Measure.pi fun _ : X => ν)).map K =
      (P.prod ((Measure.pi fun _ : {x : X // ¬∃ p : N × S, e p.1 p.2 = x} => ν).map
        fun o => aux_rebuild e (fun _ _ => 0, o))).map K := by
  have hR := productLaw_rebuild_meas (α := α) (e := e)
  have hR0 : Measurable fun o : {x : X // ¬∃ p : N × S, e p.1 p.2 = x} → α =>
      aux_rebuild e (fun _ _ => 0, o) := hR.comp (measurable_const.prodMk measurable_id)
  have hfun : K ∘ Prod.map id (aux_rebuild e) =
      K ∘ Prod.map id ((fun o => aux_rebuild e (fun _ _ => 0, o)) ∘ Prod.snd) := by
    funext ⟨C, B, o⟩; exact hpt C B o
  rw [productLaw_rebuild_pi hinj ν]
  conv_lhs => rw [← Measure.map_id (μ := P)]
  rw [Measure.map_prod_map _ _ measurable_id hR, Measure.map_map hK (measurable_id.prodMap hR),
    hfun, ← Measure.map_map hK (measurable_id.prodMap (hR0.comp measurable_snd)),
    ← Measure.map_prod_map _ _ measurable_id (hR0.comp measurable_snd), Measure.map_id,
    ← Measure.map_map hR0 measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]

end Rebuild

/-- Placement of the cells (§46.2): if the cell vector read at one candidate has law
`N(0, M⁻¹)` in every coordinate and the relative strength vanishes almost surely, the exposed
law is `N(0, M⁻¹)^{⊗ Site L}` on the potential with strengths `0`. -/
private theorem productLaw_assemble {L Lc P : ℕ} [NeZero L] (hLc : 1 ≤ Lc) (hP : P = 100 * Lc)
    (hPL : P ∣ L) (c₀ : Site L) (M σ : ℝ) (μ : Measure (Bool × CellCoord Lc))
    (st : Measure (ℝ × ℝ))
    (hcs : (cellStateLaw μ st).map (productLaw_cellRead Lc) =
      Measure.pi fun _ : CellSlot Lc => gaussianReal 0 (Real.toNNReal M⁻¹))
    (hstr : ∀ᵐ q ∂cellStateLaw μ st, q.2.1 = 0) :
    exposedLaw L Lc P c₀ M σ μ (fun _ => st) =
      (Measure.pi fun _ : Site L => gaussianReal 0 (Real.toNNReal M⁻¹)).map
        fun v => (v, (0 : Site L → ℝ)) := by
  classical
  set G := gaussianReal 0 (Real.toNNReal M⁻¹)
  set cs := cellStateLaw μ st
  have hrd := productLaw_cellRead_meas Lc
  have hcsP : IsProbabilityMeasure cs := ⟨by
    rw [← Set.preimage_univ (f := productLaw_cellRead Lc), ← Measure.map_apply hrd
      MeasurableSet.univ, hcs, measure_univ]⟩
  set e : candSet L P c₀ → CellSlot Lc → Site L := fun c t => cellEmb L (c : Site L)
    (slotPlane Lc t)
  have hinj : ∀ c t c' t', e c t = e c' t' → c = c' ∧ t = t' := fun c t c' t' h => by
    have := productLaw_placement_injective hLc hP hPL c₀ (a₁ := (c, t)) (a₂ := (c', t')) h
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  set K : (candSet L P c₀ → (Bool × CellCoord Lc) × (ℝ × ℝ)) × (Site L → ℝ) →
      (Site L → ℝ) × (Site L → ℝ) := fun w =>
    (aux_rebuild e (fun c => productLaw_cellRead Lc (w.1 c), fun o => w.2 o.val), 0)
  have hKm : Measurable K := by
    refine Measurable.prodMk (productLaw_rebuild_meas.comp (Measurable.prodMk ?_ ?_))
      measurable_const
    · exact Measurable.of_eval fun c => hrd.comp ((measurable_pi_apply c).comp measurable_fst)
    · exact Measurable.of_eval fun o => (measurable_pi_apply o.val).comp measurable_snd
  have hall : ∀ᵐ w ∂(Measure.pi fun _ : candSet L P c₀ => cs).prod
      (Measure.pi fun _ : Site L => G), ∀ c, (w.1 c).2.1 = 0 :=
    Measure.quasiMeasurePreserving_fst.ae
      (ae_all_iff.2 fun c => (Measure.tendsto_eval_ae_ae (i := c)).eventually hstr)
  have hae : exposedMap L Lc P c₀ σ =ᵐ[(Measure.pi fun _ : candSet L P c₀ => cs).prod
      (Measure.pi fun _ : Site L => G)] K := by
    filter_upwards [hall] with w hw
    refine Prod.ext ?_ ?_
    · funext z
      simp only [exposedMap, K, e, aux_rebuild, productLaw_cellRead]
      split_ifs <;> rfl
    · funext z
      simp only [exposedMap, K, Pi.zero_apply]
      by_cases hz : z ∈ candSet L P c₀
      · simp [hz, hw ⟨z, hz⟩]
      · simp [hz]
  have hpt : ∀ C (B : candSet L P c₀ → CellSlot Lc → ℝ) o,
      (fun p : (candSet L P c₀ → (Bool × CellCoord Lc) × (ℝ × ℝ)) × (Site L → ℝ) => K p)
        (C, aux_rebuild e (B, o)) = K (C, aux_rebuild e (fun _ _ => 0, o)) := by
    intro C B o
    simp only [K]
    congr 3
    funext o'
    rw [productLaw_rebuild_off B o o'.val o'.property,
      productLaw_rebuild_off _ o o'.val o'.property]
  have hR0 : Measurable fun o : {x : Site L // ¬∃ p : candSet L P c₀ × CellSlot Lc,
      e p.1 p.2 = x} → ℝ => aux_rebuild e (fun _ _ => 0, o) :=
    productLaw_rebuild_meas.comp (measurable_const.prodMk measurable_id)
  have hcell : Measurable fun (C : candSet L P c₀ → (Bool × CellCoord Lc) × (ℝ × ℝ))
      (c : candSet L P c₀) => productLaw_cellRead Lc (C c) :=
    Measurable.of_eval fun c => hrd.comp (measurable_pi_apply c)
  set K₂ : (candSet L P c₀ → CellSlot Lc → ℝ) ×
      ({x : Site L // ¬∃ p : candSet L P c₀ × CellSlot Lc, e p.1 p.2 = x} → ℝ) →
      (Site L → ℝ) × (Site L → ℝ) := fun p => (aux_rebuild e p, 0)
  have hK₂ : Measurable K₂ := productLaw_rebuild_meas.prodMk measurable_const
  have hfun : K ∘ Prod.map id (fun o => aux_rebuild e (fun _ _ => 0, o)) =
      K₂ ∘ Prod.map (fun C c => productLaw_cellRead Lc (C c)) id := by
    funext ⟨C, o⟩
    simp only [Function.comp, Prod.map, K, K₂]
    congr 3
    funext o'
    rw [productLaw_rebuild_off _ o o'.val o'.property]
    rfl
  have hpi : (Measure.pi fun _ : candSet L P c₀ => cs).map
      (fun C c => productLaw_cellRead Lc (C c)) =
      Measure.pi fun _ : candSet L P c₀ => Measure.pi fun _ : CellSlot Lc => G := by
    rw [Measure.pi_map_pi (fun _ => hrd.aemeasurable), hcs]
  rw [exposedLaw, Measure.map_congr hae, productLaw_marg hinj G _ hKm hpt]
  conv_lhs => rw [← Measure.map_id (μ := Measure.pi fun _ : candSet L P c₀ => cs)]
  rw [Measure.map_prod_map _ _ measurable_id hR0, Measure.map_map hKm (measurable_id.prodMap hR0),
    hfun, ← Measure.map_map hK₂ (hcell.prodMap measurable_id),
    ← Measure.map_prod_map _ _ hcell measurable_id, Measure.map_id, hpi,
    productLaw_rebuild_pi hinj G, Measure.map_map (show Measurable fun v : Site L → ℝ =>
      (v, (0 : Site L → ℝ)) from measurable_id.prodMk measurable_const) productLaw_rebuild_meas]
  rfl

/-- Restoring the product law (§46.2): with every candidate at the completed status
conditioned on `|d| ≤ d_*`, the exposed law of Lemma 24 is the physical law, by
(37.8). -/
theorem condComplete_product {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (κ C₀ C c D₁ D₂ Db : ℝ)
    (hκ : 0 < κ) (hC₀ : 0 ≤ C₀) (hC : 0 < C) (hc : 0 < c) (hD₁ : C₀ + 5 < D₁)
    (hD₂ : 2 * C₀ + 5 ≤ D₂) (hDb : 4 ≤ Db) :
    ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∀ cc : CellChoice (cellSide M), CellAdmissible κ C₀ C c M cc →
      ∀ (N : ℕ) [NeZero N], candPeriod M ∣ N → ∀ c₀ : Site N,
        stdExposed χ M D₁ D₂ Db cc N c₀ (fun _ =>
          (totalShiftLaw χ (shiftCut M) (totalCut M) cc.b).map fun d => ((0 : ℝ), d)) =
          physLaw N M := by
  obtain ⟨M₁, hM₁⟩ := completion_recovers hχ κ C₀ C c D₁ D₂ Db hκ hC₀ hC hc hD₁ hD₂ hDb
  obtain ⟨M₂, hM₂⟩ := density_bounds hχ κ C₀ C c D₁ D₂ Db hκ hC₀ hC hc hD₁ hD₂ hDb 1 one_pos
  refine ⟨max (max M₁ M₂) 1, fun M hM cc hadm N _ hPN c₀ => ?_⟩
  have hM0 : 0 < M := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hM)
  have hcell := productLaw_cell_map χ hM0 D₁ D₂ Db cc
    (hM₂ M ((le_max_right _ _).trans ((le_max_left _ _).trans hM)) cc hadm).1
    (hM₁ M ((le_max_left _ _).trans ((le_max_left _ _).trans hM)) cc hadm)
  have hfin : IsFiniteMeasure (totalShiftLaw χ (shiftCut M) (totalCut M) cc.b) := by
    unfold totalShiftLaw
    infer_instance
  have hLc : 1 ≤ cellSide M := Nat.one_le_iff_ne_zero.2
    (Nat.ceil_pos.2 (Real.rpow_pos_of_pos hM0 _)).ne'
  have hsf : SFinite (stdCellLaw χ M D₁ D₂ Db cc) := by
    unfold stdCellLaw cellLaw
    infer_instance
  have hphys : physLaw N M = (Measure.pi fun _ : Site N => gaussianReal 0 (Real.toNNReal M⁻¹)).map
      fun v => (v, (0 : Site N → ℝ)) := by
    rw [physLaw, ← productLaw_noise_scale N hM0, Measure.map_map (show Measurable
      fun v : Site N → ℝ => (v, (0 : Site N → ℝ)) from measurable_id.prodMk measurable_const)
      (Measurable.of_eval fun x =>
        (measurable_pi_apply x).div_const _)]
    rfl
  rw [stdExposed, hphys]
  exact productLaw_assemble hLc rfl hPN c₀ M (markProb M) _ _ hcell
    (productLaw_strength_ae _ _)

end Anderson2D.Comparison
