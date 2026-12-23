module

public import Anderson2D.Boundary.Marked
public import Anderson2D.Boundary.ShellMatrix
public import Anderson2D.Boundary.Completion
public import Anderson2D.Boundary.DeletedArc
public import Anderson2D.Sampling.OUMehler
public import Anderson2D.Sampling.Scales

/-!
# Cell coordinates and the two branch densities, §39.1.1

The coordinates of one cell, the data of one cell law, the marked and completed laws in cell
coordinates with their densities, the admitted cell choices, the density bounds (37.8), (39.4)
and the completion clause of Lemma 24.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Sampling

open Anderson2D.Transmission Anderson2D.Transmission.Resonant Anderson2D.Boundary

/-- The real coordinates of a cell: the root (`none`), the punctured clipped square and the
exterior layer. -/
abbrev CellSlot (L : ℕ) := Option (punctSet L ⊕ LayerIdx (80 * L - 12))

/-- A point of the cell coordinates. -/
abbrev CellCoord (L : ℕ) := CellSlot L → ℝ

/-- The lattice point of a cell coordinate, in local coordinates about the candidate. -/
def slotPlane (L : ℕ) : CellSlot L → Plane
  | none => 0
  | some (Sum.inl x) => x
  | some (Sum.inr q) => layerSite L q

/-- The cell coordinates of a sample of the marked law. -/
def slotCoord (L : ℕ) (p : (punctSet L → ℝ) × ℝ × (LayerIdx (80 * L - 12) → ℝ)) :
    CellCoord L := fun s =>
  match s with
  | none => p.2.1
  | some (Sum.inl x) => p.1 x
  | some (Sum.inr q) => p.2.2 q

/-- Translation of the root coordinate by `d`. -/
def rootShift (L : ℕ) (d : ℝ) (y : CellCoord L) : CellCoord L :=
  Function.update y none (y none + d)

/-- The data of one cell law below §37.4: plane bases, profile, energy and root shift
strengths (the ordinary copies and the residual). -/
structure CellChoice (L : ℕ) where
  /-- The plane bases of the corner triples. -/
  fr : LayerFrame
  /-- The profile `v⁰` on the punctured cell. -/
  v₀ : punctSet L → ℝ
  /-- The energy `E`. -/
  E : ℝ
  /-- The number of root shifts. -/
  n : ℕ
  /-- Their physical strengths `b_k`. -/
  b : Fin n → ℝ≥0

/-- The marked law `f` in cell coordinates. -/
def cellMarked (L : ℕ) (D₁ D₂ Db : ℝ) (cc : CellChoice L) : Measure (CellCoord L) :=
  (markedLaw L cc.fr cc.v₀ cc.E D₁ D₂ Db).map (slotCoord L)

/-- The law of the total root shift of (37.3), conditioned on modulus at most
`d_*` (§38.2.6). -/
def totalShiftLaw (χ : ℝ → ℝ) (Astar dstar : ℝ) {n : ℕ} (b : Fin n → ℝ≥0) : Measure ℝ :=
  ProbabilityTheory.cond ((Measure.pi fun k => shiftLaw χ Astar (b k)).map fun y => ∑ k, y k)
    {d | |d| ≤ dstar}

/-- The completed law `f_c` of Lemma 24: `f` with the conditioned total shift added
at the root. -/
def cellCompleted (L : ℕ) (χ : ℝ → ℝ) (M D₁ D₂ Db : ℝ) (cc : CellChoice L) :
    Measure (CellCoord L) :=
  ((cellMarked L D₁ D₂ Db cc).prod (totalShiftLaw χ (shiftCut M) (totalCut M) cc.b)).map
    fun p => rootShift L p.2 p.1

/-- The density `f` of the marked law. -/
def markedDens (L : ℕ) (D₁ D₂ Db : ℝ) (cc : CellChoice L) (y : CellCoord L) : ℝ :=
  ((cellMarked L D₁ D₂ Db cc).rnDeriv volume y).toReal

/-- The density `f_c` of the completed law. -/
def completedDens (L : ℕ) (χ : ℝ → ℝ) (M D₁ D₂ Db : ℝ) (cc : CellChoice L)
    (y : CellCoord L) : ℝ :=
  ((cellCompleted L χ M D₁ D₂ Db cc).rnDeriv volume y).toReal

/-- The cell choices admitted in §39: the conclusions of Lemma 25 at
`L_c = ⌈M^{1/5}⌉` and energy `|E| ≤ 4 - κ/2`, and total root strength `σ`. -/
structure CellAdmissible (κ C₀ C c M : ℝ) (cc : CellChoice (cellSide M)) : Prop where
  /-- `|E| ≤ 4 - κ/2`. -/
  energy : |cc.E| ≤ 4 - κ / 2
  /-- The conjuncts of Lemma 25 used in §38.2. -/
  data : ∃ a₀ : ℝ, CellData (cellSide M) C₀ κ cc.v₀ cc.E a₀
  /-- The cost bound of (37.11). -/
  cost : calRoot (cellSide M) cc.v₀ cc.E ^ 2 + ∑ x, cc.v₀ x ^ 2 ≤ C * M ^ (-(3 / 200) : ℝ)
  /-- `e^{-C L^{.1}} ≤ ε_c`. -/
  resp_lower : Real.exp (-(C * (cellSide M : ℝ) ^ (1 / 10 : ℝ))) ≤
    shellResp (cellSide M) cc.v₀ cc.E
  /-- `ε_c ≤ e^{-c L^{.1}}`. -/
  resp_upper : shellResp (cellSide M) cc.v₀ cc.E ≤
    Real.exp (-(c * (cellSide M : ℝ) ^ (1 / 10 : ℝ)))
  /-- The root strengths sum to `σ`. -/
  strengths : ∑ k, (cc.b k : ℝ) = markProb M


/-! ### The cell coordinates as a product -/

/-- The measurable equivalence of the cell coordinates with the product of the three groups of
coordinates. -/
def density_slotEquiv (L : ℕ) :
    ((punctSet L → ℝ) × ℝ × (LayerIdx (80 * L - 12) → ℝ)) ≃ᵐ CellCoord L :=
  (((MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodComm).trans
    MeasurableEquiv.prodAssoc.symm).trans
    ((((MeasurableEquiv.sumPiEquivProdPi
      (fun _ : punctSet L ⊕ LayerIdx (80 * L - 12) => ℝ)).symm).prodCongr
      (MeasurableEquiv.refl ℝ)).trans
      (MeasurableEquiv.piOptionEquivProd (fun _ : Option (punctSet L ⊕ LayerIdx (80 * L - 12)) =>
        ℝ)).symm)

/-- `density_slotEquiv` agrees with `slotCoord`. -/
private theorem density_slotEquiv_apply (L : ℕ)
    (p : (punctSet L → ℝ) × ℝ × (LayerIdx (80 * L - 12) → ℝ)) :
    density_slotEquiv L p = slotCoord L p := by
  funext s
  rcases s with _ | s | s
  · rfl
  · rfl
  · rfl

/-- The coordinate change of `slotCoord` preserves Lebesgue measure. -/
private theorem density_slotEquiv_mp (L : ℕ) : MeasurePreserving (density_slotEquiv L) volume volume
    := by
  have h1 : MeasurePreserving (Prod.map (id : (punctSet L → ℝ) → _)
      (Prod.swap : ℝ × (LayerIdx (80 * L - 12) → ℝ) → _)) volume volume :=
    (MeasurePreserving.id _).prod (Measure.measurePreserving_swap)
  have h2 : MeasurePreserving (MeasurableEquiv.prodAssoc.symm :
      (punctSet L → ℝ) × (LayerIdx (80 * L - 12) → ℝ) × ℝ → _) volume volume :=
    MeasurePreserving.symm _ ⟨MeasurableEquiv.prodAssoc.measurable, Measure.prodAssoc_prod⟩
  have h3 : MeasurePreserving (Prod.map
      ((MeasurableEquiv.sumPiEquivProdPi
        (fun _ : punctSet L ⊕ LayerIdx (80 * L - 12) => ℝ)).symm) (id : ℝ → ℝ)) volume volume :=
    (volume_measurePreserving_sumPiEquivProdPi_symm _).prod (MeasurePreserving.id _)
  have h4 : MeasurePreserving (MeasurableEquiv.piOptionEquivProd
      (fun _ : Option (punctSet L ⊕ LayerIdx (80 * L - 12)) => ℝ)).symm volume volume :=
    ⟨(MeasurableEquiv.piOptionEquivProd _).symm.measurable, Measure.pi_map_piOptionEquivProd
      (fun _ => volume)⟩
  exact (h4.comp (h3.comp (h2.comp h1)))

/-! ### Generic measure-theoretic facts -/

/-- The image of a measure with density under a measurable equivalence. -/
private theorem density_map_withDensity_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (e : α ≃ᵐ β) {f : α → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity f).map e = (μ.map e).withDensity (f ∘ e.symm) := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs, setLIntegral_map hs (hf.comp e.symm.measurable) e.measurable]
  simp

/-- A measure below a constant multiple of the restriction of `ν` to a set is the law with a
density bounded by that constant and vanishing off the set. -/
private theorem density_exists_density_of_le {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [SigmaFinite ν]
    (μ : Measure α) {B : ℝ} (hB : 0 ≤ B) {S : Set α} (hS : MeasurableSet S)
    (hμ : μ ≤ ENNReal.ofReal B • ν.restrict S) :
    ∃ k : α → ℝ, Measurable k ∧ (∀ x, 0 ≤ k x ∧ k x ≤ B) ∧ (∀ x, x ∉ S → k x = 0) ∧
      μ = ν.withDensity fun x => ENNReal.ofReal (k x) := by
  have hac : μ ≪ ν := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hs0 => ?_
    refine le_antisymm ((hμ s).trans ?_) bot_le
    simp [Measure.restrict_apply hs, measure_mono_null Set.inter_subset_left hs0]
  have hsf : SigmaFinite μ := by
    have h1 : SigmaFinite ((B.toNNReal : ℝ≥0) • ν.restrict S) := inferInstance
    have h2 : ((B.toNNReal : ℝ≥0) • ν.restrict S) = ENNReal.ofReal B • ν.restrict S :=
      ENNReal.smul_def _ _
    rw [h2] at h1
    exact Measure.sigmaFinite_of_le _ hμ
  have hrn : μ = ν.withDensity (μ.rnDeriv ν) := (Measure.withDensity_rnDeriv_eq _ _ hac).symm
  set r := μ.rnDeriv ν with hr
  have hrm : Measurable r := Measure.measurable_rnDeriv _ _
  have hle : r ≤ᵐ[ν] S.indicator fun _ => ENNReal.ofReal B := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hrm fun s hs _ => ?_
    rw [hr, Measure.setLIntegral_rnDeriv hac, lintegral_indicator hS, setLIntegral_const]
    refine (hμ s).trans ?_
    simp [Measure.restrict_apply hs, Measure.restrict_apply hS, Set.inter_comm]
  refine ⟨S.indicator fun x => min (r x).toReal B, ?_, ?_, ?_, ?_⟩
  · exact Measurable.indicator ((hrm.ennreal_toReal).min measurable_const) hS
  · intro x
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      exact ⟨le_min ENNReal.toReal_nonneg hB, min_le_right _ _⟩
    · rw [Set.indicator_of_notMem hx]
      exact ⟨le_rfl, hB⟩
  · intro x hx; simp [hx]
  · rw [hrn]
    refine withDensity_congr_ae ?_
    filter_upwards [hle] with x hx
    by_cases hS' : x ∈ S
    · rw [Set.indicator_of_mem hS'] at hx ⊢
      have hfin : r x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hx
      rw [min_eq_left (ENNReal.toReal_le_of_le_ofReal hB hx), ENNReal.ofReal_toReal hfin]
    · rw [Set.indicator_of_notMem hS'] at hx ⊢
      simp [le_antisymm hx bot_le]

/-- Translating a law by a parameter-dependent vector and averaging over the parameter keeps a
bound by a multiple of Lebesgue measure on a set. -/
private theorem density_mix_le {Θ ι : Type*} [MeasurableSpace Θ] [Fintype ι] (ρ : Measure Θ)
    [IsProbabilityMeasure ρ] (μ₀ : Measure (ι → ℝ)) [SFinite μ₀] (a : Θ → ι → ℝ)
    (ha : Measurable a) {B : ℝ≥0∞} {S₀ S : Set (ι → ℝ)}
    (hμ : μ₀ ≤ B • volume.restrict S₀) (hsub : ∀ᵐ θ ∂ρ, ∀ z ∈ S₀, a θ + z ∈ S) :
    (ρ.prod μ₀).map (fun p => a p.1 + p.2) ≤ B • volume.restrict S := by
  refine Measure.le_iff.2 fun A hA => ?_
  have hF : Measurable fun p : Θ × (ι → ℝ) => a p.1 + p.2 :=
    (ha.comp measurable_fst).add measurable_snd
  rw [Measure.map_apply hF hA, Measure.prod_apply (hF hA), smul_apply,
    Measure.restrict_apply hA, smul_eq_mul]
  calc ∫⁻ θ, μ₀ (Prod.mk θ ⁻¹' ((fun p : Θ × (ι → ℝ) => a p.1 + p.2) ⁻¹' A)) ∂ρ
      ≤ ∫⁻ _θ, B * volume (A ∩ S) ∂ρ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hsub] with θ hθ
        refine (hμ _).trans ?_
        rw [smul_apply, smul_eq_mul]
        refine mul_le_mul_right ?_ B
        have hsm : MeasurableSet (Prod.mk θ ⁻¹' ((fun p : Θ × (ι → ℝ) => a p.1 + p.2) ⁻¹' A)) :=
          measurable_prodMk_left (hF hA)
        rw [Measure.restrict_apply hsm]
        calc volume (Prod.mk θ ⁻¹' ((fun p : Θ × (ι → ℝ) => a p.1 + p.2) ⁻¹' A) ∩ S₀)
            ≤ volume ((fun z : ι → ℝ => a θ + z) ⁻¹' (A ∩ S)) := by
              refine measure_mono fun z hz => ?_
              exact ⟨hz.1, hθ z hz.2⟩
          _ = volume (A ∩ S) := measure_preimage_add _ _ _
    _ = B * volume (A ∩ S) := by simp

/-- A measurable map sends a measure bounded by a multiple of `ν` on `S` to one bounded by the
same multiple of the image of `ν` on any set `S'` containing the image of `S`. -/
private theorem density_map_le_of_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ ν :
    Measure X}
    (T : X → Y) (hT : Measurable T) {B : ℝ≥0∞} {S : Set X} {S' : Set Y}
    (hS' : MeasurableSet S') (hμ : μ ≤ B • ν.restrict S) (hsub : S ⊆ T ⁻¹' S') :
    μ.map T ≤ B • (ν.map T).restrict S' := by
  refine Measure.le_iff.2 fun A hA => ?_
  have hAS : MeasurableSet (A ∩ S') := hA.inter hS'
  rw [Measure.map_apply hT hA, smul_apply, Measure.restrict_apply hA, Measure.map_apply hT hAS,
    smul_eq_mul]
  refine (hμ _).trans ?_
  rw [smul_apply, smul_eq_mul]
  refine mul_le_mul_right ?_ B
  rw [Measure.restrict_apply (hT hA)]
  exact measure_mono fun x hx => ⟨hx.1, hsub hx.2⟩

/-- Products of one-dimensional laws with real densities have the product density. -/
private theorem density_pi_ofReal_withDensity {ι : Type*} [Fintype ι] (g : ι → ℝ → ℝ) (hg0 : ∀ i x,
    0 ≤ g i x)
    (hgi : ∀ i, Integrable (g i)) :
    Measure.pi (fun i => volume.withDensity fun x => ENNReal.ofReal (g i x)) =
      volume.withDensity fun z : ι → ℝ => ENNReal.ofReal (∏ i, g i (z i)) := by
  refine Measure.pi_eq fun s hs => ?_
  have hpi : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  have key : (Set.univ.pi s).indicator
      (fun z : ι → ℝ => ENNReal.ofReal (∏ i, g i (z i))) =
      fun z => ENNReal.ofReal (∏ i, (s i).indicator (g i) (z i)) := by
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
  have hint : ∀ i, Integrable ((s i).indicator (g i)) := fun i => (hgi i).indicator (hs i)
  have hnn : ∀ i x, 0 ≤ (s i).indicator (g i) x :=
    fun i x => Set.indicator_nonneg (fun y _ => hg0 i y) x
  rw [withDensity_apply _ hpi, ← lintegral_indicator hpi, key,
    ← ofReal_integral_eq_lintegral_ofReal
      (show Integrable _ (volume : Measure (ι → ℝ)) from Integrable.fintype_prod hint)
      (Filter.Eventually.of_forall fun z => Finset.prod_nonneg fun i _ => hnn i (z i)),
    integral_fintype_prod_volume_eq_prod,
    ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg (hnn i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [withDensity_apply _ (hs i), ← lintegral_indicator (hs i),
    ofReal_integral_eq_lintegral_ofReal (hint i) (Filter.Eventually.of_forall (hnn i))]
  congr 1
  funext x
  by_cases hx : x ∈ s i
  · simp [Set.indicator_of_mem hx]
  · simp [Set.indicator_of_notMem hx]

/-! ### The bump -/

/-- `F_*` has compact support. -/
private theorem density_bumpF_compact : HasCompactSupport bumpF := by
  obtain ⟨-, -, h3, -⟩ := bumpF_spec
  refine HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun y hy => h3 y ?_
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hy
  rcases hy with h | h
  · rw [abs_of_neg (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; linarith

/-- `F_*` is bounded by a constant at least one. -/
private theorem density_bumpF_sup : ∃ K : ℝ, 1 ≤ K ∧ ∀ y, bumpF y ≤ K := by
  obtain ⟨-, h2, -, h4⟩ := bumpF_spec
  obtain ⟨K, hK⟩ := (h4 0).continuous.bounded_above_of_compact_support density_bumpF_compact
  refine ⟨max K 1, le_max_right _ _, fun y => ?_⟩
  have := hK y
  rw [Real.norm_eq_abs, abs_of_nonneg (h2 y)] at this
  exact this.trans (le_max_left _ _)

/-- The second derivative of `F_*` is bounded. -/
private theorem density_bumpF_sup₂ : ∃ K : ℝ, 0 ≤ K ∧ ∀ y, |deriv (deriv bumpF) y| ≤ K := by
  obtain ⟨-, -, -, h4⟩ := bumpF_spec
  have h2 := h4 2
  have h1 : ContDiff ℝ 1 (deriv bumpF) := (contDiff_succ_iff_deriv.1 h2).2.2
  have h0 : ContDiff ℝ 0 (deriv (deriv bumpF)) := (contDiff_succ_iff_deriv.1 h1).2.2
  have hcs : HasCompactSupport (deriv (deriv bumpF)) := density_bumpF_compact.deriv.deriv
  obtain ⟨K, hK⟩ := h0.continuous.bounded_above_of_compact_support hcs
  refine ⟨max K 0, le_max_right _ _, fun y => ?_⟩
  have := hK y
  rw [Real.norm_eq_abs] at this
  exact this.trans (le_max_left _ _)

/-- A second difference of a `C²` function with second derivative bounded by `K` is at most
`K t²`. -/
private theorem density_second_diff_le {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) {K : ℝ}
    (hK : ∀ x, |deriv (deriv F) x| ≤ K) (u t : ℝ) :
    |F (u + t) + F (u - t) - 2 * F u| ≤ K * t ^ 2 := by
  have hd1 : ∀ x, DifferentiableAt ℝ F x := fun x =>
    (hF.differentiable (by norm_num)) x
  have h1 : ContDiff ℝ 1 (deriv F) := (contDiff_succ_iff_deriv.1 hF).2.2
  have hd2 : ∀ x, DifferentiableAt ℝ (deriv F) x := fun x => (h1.differentiable (by norm_num)) x
  wlog ht : 0 ≤ t generalizing t
  · have := this (-t) (by linarith)
    simpa [sub_eq_add_neg, add_comm, add_left_comm] using this
  have hlip : ∀ x y, |deriv F y - deriv F x| ≤ K * |y - x| := fun x y => by
    have := Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv F) (C := K) (s := Set.univ)
      (fun x _ => hd2 x) (fun x _ => by simpa using hK x) convex_univ (Set.mem_univ x)
      (Set.mem_univ y)
    simpa using this
  let φ : ℝ → ℝ := fun s => F (u + s) + F (u - s) - 2 * F u
  have hφ : ∀ s, HasDerivAt φ (deriv F (u + s) - deriv F (u - s)) s := fun s => by
    have h1 : HasDerivAt (fun s => F (u + s)) (deriv F (u + s)) s :=
      (hd1 (u + s)).hasDerivAt.comp_const_add u s
    have h2 : HasDerivAt (fun s => F (u - s)) (-deriv F (u - s)) s :=
      (hd1 (u - s)).hasDerivAt.comp_const_sub u s
    have := (h1.add h2).sub_const (2 * F u)
    convert this using 1
  have hB : ∀ s : ℝ, HasDerivAt (fun s => K * s ^ 2) (2 * K * s) s := fun s => by
    have := (hasDerivAt_pow 2 s).const_mul K
    convert this using 1
    simp; ring
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := φ) (f' := fun s => deriv F (u + s) - deriv F (u - s)) (a := 0) (b := t)
    (B := fun s => K * s ^ 2) (B' := fun s => 2 * K * s)
    (fun s _ => (hφ s).continuousAt.continuousWithinAt)
    (fun s _ => (hφ s).hasDerivWithinAt) (by simp [φ]; ring_nf) hB
    (fun s hs => by
      have h := hlip (u - s) (u + s)
      have hs0 : 0 ≤ s := hs.1
      rw [Real.norm_eq_abs]
      calc |deriv F (u + s) - deriv F (u - s)| ≤ K * |u + s - (u - s)| := h
        _ = 2 * K * s := by
          rw [show u + s - (u - s) = 2 * s by ring, abs_of_nonneg (by linarith)]; ring)
  have := key (x := t) ⟨ht, le_rfl⟩
  simpa [φ, Real.norm_eq_abs] using this

/-! ### The layer coordinates -/

section LayerCoords

variable {m : ℕ}

/-- `n_a` is nonzero and `|1 / n_a| = √3`. -/
private theorem density_layerNormal_ne (a : Fin 3) : layerNormal a ≠ 0 := by
  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  fin_cases a <;> simp [layerNormal]

/-- Each coordinate of the corner normal `n` has `|1 / n_a| = √3`. -/
private theorem density_layerNormal_inv_abs (a : Fin 3) : |1 / layerNormal a| = Real.sqrt 3 := by
  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  fin_cases a <;> simp [layerNormal, abs_div, abs_of_pos h3]

/-- The corner normal `n = (-1, -1, 1) / √3` has unit length. -/
private theorem density_layerNormal_dot_self : layerNormal ⬝ᵥ layerNormal = 1 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 : Real.sqrt 3 ≠ 0 := by positivity
  simp [layerNormal, dotProduct, Fin.sum_univ_three]
  field_simp
  linarith

/-- The matrix with columns the singles and, per corner, `n, r₁, r₂`. -/
def density_layerW (fr : LayerFrame) : Matrix (LayerIdx m) (LayerIdx m) ℝ :=
  Matrix.of fun p q => match p, q with
    | Sum.inl i, Sum.inl i' => if i = i' then 1 else 0
    | Sum.inr (ν, a), Sum.inr (ν', j) =>
        if ν = ν' then (![layerNormal a, fr.r ν 0 a, fr.r ν 1 a] j) else 0
    | _, _ => 0

/-- The inverse widths of the bump diagonal. -/
def density_layerD : LayerIdx m → ℝ := Sum.elim (fun _ => 1) fun c => 1 / layerNormal c.2

/-- The matrix of `β ↦ bumpDiag fr β`. -/
def density_layerT (fr : LayerFrame) : Matrix (LayerIdx m) (LayerIdx m) ℝ :=
  Matrix.diagonal density_layerD * density_layerW fr

/-- `density_layerT fr` is the matrix of the bump diagonal `β ↦ bumpDiag fr β`. -/
private theorem density_layerT_mulVec (fr : LayerFrame) (β : LayerIdx m → ℝ) :
    density_layerT fr *ᵥ β = bumpDiag fr β := by
  funext p
  rw [density_layerT, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
  rcases p with i | ⟨ν, a⟩
  · simp [density_layerD, density_layerW, Matrix.mulVec, dotProduct, bumpDiag, Fintype.sum_sum_type]
  · have hn := density_layerNormal_ne a
    simp only [density_layerD, density_layerW, Matrix.mulVec, dotProduct, bumpDiag,
        Fintype.sum_sum_type,
      Sum.elim_inr, Matrix.of_apply]
    simp [Fintype.sum_prod_type, Fin.sum_univ_three]
    field_simp

/-- The columns of `density_layerW fr` are orthonormal. -/
private theorem density_layerW_gram (fr : LayerFrame) : (density_layerW (m := m) fr)ᵀ *
    density_layerW fr = 1 := by
  ext q q'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fintype.sum_sum_type]
  rcases q with i | ⟨ν, j⟩ <;> rcases q' with i' | ⟨ν', j'⟩
  · simp [density_layerW, eq_comm]
  · simp [density_layerW]
  · simp [density_layerW]
  · by_cases hν : ν = ν'
    · subst hν
      have h00 := fr.orthonormal ν 0 0
      have h01 := fr.orthonormal ν 0 1
      have h11 := fr.orthonormal ν 1 1
      have h10 := fr.orthonormal ν 1 0
      have hp0 := fr.perp ν 0
      have hp1 := fr.perp ν 1
      have hnn := density_layerNormal_dot_self
      simp only [dotProduct, Fin.sum_univ_three] at h00 h01 h11 h10 hp0 hp1 hnn
      fin_cases j <;> fin_cases j' <;>
        simp [density_layerW, Fintype.sum_prod_type, Fin.sum_univ_three] <;>
            simp at h00 h01 h11 h10 <;>
        nlinarith
    · simp only [density_layerW, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, of_apply,
        mul_zero, Finset.sum_const_zero, mul_ite, ite_mul, zero_mul, Fintype.sum_prod_type,
        Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, zero_add,
        Sum.inr.injEq, Prod.mk.injEq, hν, false_and, ite_eq_right_iff]
      intro h
      exact absurd h.symm hν

/-- The matrix of the bump diagonal has determinant of modulus at least one. -/
private theorem density_layerT_det (fr : LayerFrame) : 1 ≤ |(density_layerT (m := m) fr).det| := by
  have hW : |(density_layerW (m := m) fr).det| = 1 := by
    have h := congrArg Matrix.det (density_layerW_gram (m := m) fr)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    have : |(density_layerW (m := m) fr).det| * |(density_layerW (m := m) fr).det| = 1 := by
      rw [← abs_mul, h]; simp
    nlinarith [abs_nonneg (density_layerW (m := m) fr).det]
  rw [density_layerT, Matrix.det_mul, Matrix.det_diagonal, abs_mul, hW, mul_one, Finset.abs_prod]
  refine Finset.one_le_prod₀ fun q _ => ?_
  rcases q with i | ⟨ν, a⟩
  · simp [density_layerD]
  · simp only [density_layerD, Sum.elim_inr]
    rw [density_layerNormal_inv_abs]
    rw [Real.one_le_sqrt]; norm_num

end LayerCoords

/-! ### Bounds for the bump laws -/

/-- A density below a constant on a set and zero off it bounds the measure. -/
private theorem density_withDensity_le_smul_restrict {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ≥0∞} {c : ℝ≥0∞} {S : Set α} (hS : MeasurableSet S)
    (h : ∀ x, f x ≤ S.indicator (fun _ => c) x) : μ.withDensity f ≤ c • μ.restrict S := by
  refine Measure.le_iff.2 fun A hA => ?_
  rw [withDensity_apply _ hA, smul_apply, Measure.restrict_apply hA, smul_eq_mul]
  calc ∫⁻ a in A, f a ∂μ ≤ ∫⁻ a in A, S.indicator (fun _ => c) a ∂μ := lintegral_mono h
    _ = c * μ (A ∩ S) := by
        rw [lintegral_indicator hS, setLIntegral_const, Measure.restrict_apply hS, Set.inter_comm]

/-- The bump law of positive half-width has the density `F_*(y / w) / w`. -/
private theorem density_bumpLaw_eq (w : ℝ) :
    bumpLaw w = volume.withDensity fun y => ENNReal.ofReal (bumpF (y / w) / w) := rfl

/-- The density of the bump law is integrable. -/
private theorem density_bumpDens_integrable {w : ℝ} (hw : 0 < w) :
    Integrable fun y : ℝ => bumpF (y / w) / w := by
  obtain ⟨h1, -, -, -⟩ := bumpF_spec
  have hi : Integrable bumpF := Integrable.of_integral_ne_zero (by rw [h1]; exact one_ne_zero)
  exact (hi.comp_div hw.ne').div_const w

/-- A product of bump laws is bounded by a multiple of Lebesgue measure on the product of the
supports. -/
private theorem density_bumpPi_le {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 < w i) {K : ℝ}
    (hK : ∀ y, bumpF y ≤ K) :
    Measure.pi (fun i => bumpLaw (w i)) ≤ ENNReal.ofReal (∏ i, K / w i) •
      volume.restrict (Set.univ.pi fun i => Set.Icc (-w i) (w i)) := by
  obtain ⟨-, h2, h3, -⟩ := bumpF_spec
  have hpi := density_pi_ofReal_withDensity (fun i y => bumpF (y / w i) / w i)
    (fun i y => div_nonneg (h2 _) (hw i).le) (fun i => density_bumpDens_integrable (hw i))
  simp only [density_bumpLaw_eq]
  rw [hpi]
  refine density_withDensity_le_smul_restrict (MeasurableSet.univ_pi fun i =>
      measurableSet_Icc) fun z => ?_
  by_cases hz : z ∈ Set.univ.pi fun i => Set.Icc (-w i) (w i)
  · rw [Set.indicator_of_mem hz]
    refine ENNReal.ofReal_le_ofReal ?_
    refine Finset.prod_le_prod₀ (fun i _ => div_nonneg (h2 _) (hw i).le) fun i _ => ?_
    exact div_le_div_of_nonneg_right (hK _) (hw i).le
  · rw [Set.indicator_of_notMem hz]
    simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall, Set.mem_Icc, not_and_or,
      not_le] at hz
    obtain ⟨i, hi⟩ := hz
    have hlt : w i < |z i| := by
      rcases hi with hi | hi
      · exact lt_abs.2 (Or.inr (by linarith))
      · exact lt_abs.2 (Or.inl hi)
    rw [Finset.prod_eq_zero (Finset.mem_univ i), ENNReal.ofReal_zero]
    rw [h3 _ (by rw [abs_div, abs_of_pos (hw i), le_div_iff₀ (hw i)]; linarith)]
    simp

/-! ### The layer law -/

section LayerLaw

variable {m : ℕ}

/-- The entries of the plane bases are at most one. -/
private theorem density_frame_abs_le (fr : LayerFrame) (ν : Fin 4) (j : Fin 2) (a : Fin 3) :
    |fr.r ν j a| ≤ 1 := by
  have h1 : ∑ a, fr.r ν j a * fr.r ν j a = 1 := by
    simpa [dotProduct] using fr.orthonormal ν j j
  have h2 := Finset.single_le_sum (f := fun a => fr.r ν j a * fr.r ν j a)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ a)
  rw [h1] at h2
  exact abs_le_one_iff_mul_self_le_one.2 h2

/-- A corner combination of three coefficients of modulus at most `h` has modulus at most `5h`. -/
private theorem density_corner_abs_le (fr : LayerFrame) {h : ℝ} (hh : 0 ≤ h) (ν : Fin 4) (a : Fin 3)
    {x₀ x₁ x₂ : ℝ} (h₀ : |x₀| ≤ h) (h₁ : |x₁| ≤ h) (h₂ : |x₂| ≤ h) :
    |x₀ + x₁ * fr.r ν 0 a / layerNormal a + x₂ * fr.r ν 1 a / layerNormal a| ≤ 5 * h := by
  have hs : Real.sqrt 3 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hn : |1 / layerNormal a| ≤ 2 := (density_layerNormal_inv_abs a).le.trans hs
  have e1 : |x₁ * fr.r ν 0 a / layerNormal a| ≤ 2 * h := by
    rw [show x₁ * fr.r ν 0 a / layerNormal a = x₁ * fr.r ν 0 a * (1 / layerNormal a) by ring,
      abs_mul, abs_mul]
    have := density_frame_abs_le fr ν 0 a
    calc |x₁| * |fr.r ν 0 a| * |1 / layerNormal a| ≤ h * 1 * 2 :=
        mul_le_mul (mul_le_mul h₁ this (abs_nonneg _) hh) hn (abs_nonneg _) (by positivity)
      _ = 2 * h := by ring
  have e2 : |x₂ * fr.r ν 1 a / layerNormal a| ≤ 2 * h := by
    rw [show x₂ * fr.r ν 1 a / layerNormal a = x₂ * fr.r ν 1 a * (1 / layerNormal a) by ring,
      abs_mul, abs_mul]
    have := density_frame_abs_le fr ν 1 a
    calc |x₂| * |fr.r ν 1 a| * |1 / layerNormal a| ≤ h * 1 * 2 :=
        mul_le_mul (mul_le_mul h₂ this (abs_nonneg _) hh) hn (abs_nonneg _) (by positivity)
      _ = 2 * h := by ring
  calc _ ≤ |x₀ + x₁ * fr.r ν 0 a / layerNormal a| + |x₂ * fr.r ν 1 a / layerNormal a| :=
        abs_add_le _ _
    _ ≤ |x₀| + |x₁ * fr.r ν 0 a / layerNormal a| + |x₂ * fr.r ν 1 a / layerNormal a| := by
        gcongr; exact abs_add_le _ _
    _ ≤ 5 * h := by linarith

/-- The side shift and the corner diagonal of the boundary uniforms. -/
def density_layerShift (fr : LayerFrame) (ω : LayerVar → ℝ) : LayerIdx m → ℝ := fun q =>
  (if q.isLeft then ω none else 0) + cornerDiag fr (fun c => ω (some c)) q

/-- The layer coordinates of a sample of the boundary law. -/
def density_layerOf (fr : LayerFrame) (ω : LayerVar → ℝ) (β : LayerIdx m → ℝ) : LayerIdx m → ℝ :=
  fun q => (if q.isLeft then ω none else 0) + cornerDiag fr (fun c => ω (some c)) q +
    bumpDiag fr β q

/-- The layer coordinates are the side shift plus the bump diagonal. -/
private theorem density_layerOf_eq (fr : LayerFrame) (ω : LayerVar → ℝ) (β : LayerIdx m → ℝ) :
    density_layerOf fr ω β = density_layerShift fr ω + bumpDiag fr β := rfl

/-- The bump diagonal of coordinates of modulus at most `h` has modulus at most `5 h`. -/
private theorem density_bumpDiag_abs_le (fr : LayerFrame) {h : ℝ} (hh : 0 ≤ h) {β : LayerIdx m → ℝ}
    (hβ : ∀ q, |β q| ≤ h) (q : LayerIdx m) : |bumpDiag fr β q| ≤ 5 * h := by
  rcases q with i | ⟨ν, a⟩
  · simp only [bumpDiag, Sum.elim_inl]
    linarith [hβ (Sum.inl i)]
  · simp only [bumpDiag, Sum.elim_inr]
    exact density_corner_abs_le fr hh ν a (hβ _) (hβ _) (hβ _)

/-- The layer shift of boundary uniforms of modulus at most `h` has modulus at most
`5 h`. -/
private theorem density_layerShift_abs_le (fr : LayerFrame) {h : ℝ} (hh : 0 ≤ h) {ω : LayerVar → ℝ}
    (hω : ∀ c, |ω c| ≤ h) (q : LayerIdx m) : |density_layerShift fr ω q| ≤ 5 * h := by
  rcases q with i | ⟨ν, a⟩
  · simp only [density_layerShift, cornerDiag, Sum.elim_inl, Sum.isLeft_inl, ite_true, add_zero]
    linarith [hω none]
  · have : (Sum.inr (ν, a) : LayerIdx m).isLeft = false := rfl
    simp only [density_layerShift, cornerDiag, Sum.elim_inr, this, Bool.false_eq_true, ite_false,
      zero_add]
    exact density_corner_abs_le fr hh ν a (hω _) (hω _) (hω _)

end LayerLaw

section LayerLaw2

variable {m : ℕ}

/-- The bump law of positive half-width is a probability measure. -/
private theorem density_bumpLaw_prob {w : ℝ} (hw : 0 < w) : IsProbabilityMeasure (bumpLaw w) := by
  obtain ⟨h1, h2, -, -⟩ := bumpF_spec
  refine ⟨?_⟩
  rw [density_bumpLaw_eq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (density_bumpDens_integrable hw)
      (Filter.Eventually.of_forall fun y => div_nonneg (h2 _) hw.le),
    integral_div, Measure.integral_comp_div, h1, smul_eq_mul, abs_of_pos hw, mul_one,
    div_self hw.ne', ENNReal.ofReal_one]

/-- `bumpDiag fr` is the linear map of the matrix `density_layerT fr`. -/
private theorem density_bumpDiag_eq_toLin (fr : LayerFrame) :
    (bumpDiag fr : (LayerIdx m → ℝ) → LayerIdx m → ℝ) = ⇑(Matrix.toLin' (density_layerT fr)) := by
  funext β
  rw [Matrix.toLin'_apply, density_layerT_mulVec]

/-- `bumpDiag fr` is continuous. -/
private theorem density_bumpDiag_cont (fr : LayerFrame) :
    Continuous (bumpDiag fr : (LayerIdx m → ℝ) → LayerIdx m → ℝ) := by
  rw [density_bumpDiag_eq_toLin]
  exact LinearMap.continuous_of_finiteDimensional _

/-- `density_layerShift fr` is continuous. -/
private theorem density_layerShift_cont (fr : LayerFrame) : Continuous (density_layerShift (m :=
    m) fr) := by
  refine continuous_pi fun q => ?_
  rcases q with i | ⟨ν, a⟩
  · simp only [density_layerShift, cornerDiag, Sum.elim_inl, Sum.isLeft_inl, ite_true, add_zero]
    fun_prop
  · have : (Sum.inr (ν, a) : LayerIdx m).isLeft = false := rfl
    simp only [density_layerShift, cornerDiag, Sum.elim_inr, this, Bool.false_eq_true, ite_false,
      zero_add]
    fun_prop

/-- The layer coordinates are a measurable function of the boundary variables. -/
private theorem density_layerOf_meas (fr : LayerFrame) :
    Measurable fun p : (LayerVar → ℝ) × (LayerIdx m → ℝ) => density_layerOf fr p.1 p.2 := by
  simp only [density_layerOf_eq]
  exact ((density_layerShift_cont fr).comp continuous_fst).add
    ((density_bumpDiag_cont fr).comp continuous_snd) |>.measurable

/-- The uniform law on `[-h, h]` with `h > 0` is a probability measure. -/
private theorem density_unifLaw_prob {h : ℝ} (hh : 0 < h) : IsProbabilityMeasure (unifLaw h) := by
  refine cond_isProbabilityMeasure_of_finite ?_ ?_ <;>
    rw [Real.volume_Icc] <;> simp [ENNReal.ofReal_eq_zero, hh]

/-- The uniform law on `[-h, h]` lives on `|x| ≤ h`. -/
private theorem density_unifLaw_ae {h : ℝ} : ∀ᵐ x ∂unifLaw h, |x| ≤ h := by
  have := ae_cond_mem (μ := (volume : Measure ℝ)) (s := Set.Icc (-h) h) measurableSet_Icc
  filter_upwards [this] with x hx
  exact abs_le.2 hx

/-- A product of uniform laws on `[-h, h]` lives on the cube `|ω_c| ≤ h`. -/
private theorem density_pi_unifLaw_ae {ι : Type*} [Fintype ι] {h : ℝ} (hh : 0 < h) :
    ∀ᵐ ω ∂(Measure.pi fun _ : ι => unifLaw h), ∀ c, |ω c| ≤ h := by
  have := density_unifLaw_prob hh
  rw [ae_all_iff]
  intro c
  exact (Measure.tendsto_eval_ae_ae (μ := fun _ : ι => unifLaw h) (i := c)).eventually
    density_unifLaw_ae

/-- The law of the layer coordinates is bounded by a multiple of Lebesgue measure on the box
of side `10 h`. -/
private theorem density_layerLaw_le (fr : LayerFrame) {h K : ℝ} (hh : 0 < h) (hK : ∀ y, bumpF y ≤
    K) :
    (boundaryLaw m h).map (fun p => density_layerOf fr p.1 p.2) ≤
      ENNReal.ofReal ((K / h) ^ Fintype.card (LayerIdx m)) •
        volume.restrict {y : LayerIdx m → ℝ | ∀ q, |y q| ≤ 10 * h} := by
  have hP := density_bumpPi_le (fun _ : LayerIdx m => h) (fun _ => hh) hK
  simp only [Finset.prod_const, Finset.card_univ] at hP
  set S5 : Set (LayerIdx m → ℝ) := {y | ∀ q, |y q| ≤ 5 * h} with hS5
  have hS5m : MeasurableSet S5 := by
    rw [hS5]
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun q =>
      measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply q)) measurable_const
  have h1 := density_map_le_of_le (bumpDiag fr) (density_bumpDiag_cont fr).measurable hS5m hP
    (fun β hβ q => by
      refine density_bumpDiag_abs_le fr hh.le (fun q => ?_) q
      have := hβ q (Set.mem_univ q)
      rw [Set.mem_Icc, ← abs_le] at this
      exact this)
  have hdet : LinearMap.det (Matrix.toLin' (density_layerT (m := m) fr)) ≠ 0 := by
    rw [LinearMap.det_toLin']
    have := density_layerT_det (m := m) fr
    intro h0
    rw [h0] at this
    norm_num at this
  have hmap : (volume : Measure (LayerIdx m → ℝ)).map (bumpDiag fr) ≤ volume := by
    rw [density_bumpDiag_eq_toLin, Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet]
    refine Measure.le_iff.2 fun A hA => ?_
    rw [smul_apply, smul_eq_mul]
    refine mul_le_of_le_one_left bot_le ?_
    rw [ENNReal.ofReal_le_one, LinearMap.det_toLin', abs_inv]
    exact inv_le_one_of_one_le₀ (density_layerT_det fr)
  have h2 : (Measure.pi fun _ : LayerIdx m => bumpLaw h).map (bumpDiag fr) ≤
      ENNReal.ofReal ((K / h) ^ Fintype.card (LayerIdx m)) • volume.restrict S5 := by
    refine h1.trans ?_
    refine Measure.le_iff.2 fun A hA => ?_
    rw [smul_apply, smul_apply, Measure.restrict_apply hA, Measure.restrict_apply hA]
    exact mul_le_mul_right (hmap _) _
  have : ∀ _ : LayerVar, IsProbabilityMeasure (unifLaw h) := fun _ => density_unifLaw_prob hh
  have : ∀ _ : LayerIdx m, IsProbabilityMeasure (bumpLaw h) := fun _ => density_bumpLaw_prob hh
  have hmix := density_mix_le (Measure.pi fun _ : LayerVar => unifLaw h)
    ((Measure.pi fun _ : LayerIdx m => bumpLaw h).map (bumpDiag fr)) (density_layerShift fr)
    (density_layerShift_cont fr).measurable (S := {y : LayerIdx m → ℝ | ∀ q, |y q| ≤ 10 * h}) h2
    (by
      filter_upwards [density_pi_unifLaw_ae (ι := LayerVar) hh] with ω hω z hz q
      have := density_layerShift_abs_le fr hh.le hω q
      have h5 := hz q
      calc |density_layerShift fr ω q + z q| ≤ |density_layerShift fr ω q| + |z q| := abs_add_le _ _
        _ ≤ 10 * h := by linarith)
  have e1 : (Measure.pi fun _ : LayerVar => unifLaw h).prod
      ((Measure.pi fun _ : LayerIdx m => bumpLaw h).map (bumpDiag fr)) =
      ((Measure.pi fun _ : LayerVar => unifLaw h).prod
        (Measure.pi fun _ : LayerIdx m => bumpLaw h)).map (Prod.map id (bumpDiag fr)) := by
    rw [← Measure.map_prod_map _ _ measurable_id (density_bumpDiag_cont fr).measurable,
        Measure.map_id]
  have e2 : (boundaryLaw m h).map (fun p => density_layerOf fr p.1 p.2) =
      (((Measure.pi fun _ : LayerVar => unifLaw h).prod
        ((Measure.pi fun _ : LayerIdx m => bumpLaw h).map (bumpDiag fr))).map
          fun p => density_layerShift fr p.1 + p.2) := by
    have hg : Measurable fun p : (LayerVar → ℝ) × (LayerIdx m → ℝ) => density_layerShift fr p.1 +
        p.2 :=
      ((density_layerShift_cont fr).measurable.comp measurable_fst).add measurable_snd
    have hF : Measurable (Prod.map (id : (LayerVar → ℝ) → _)
        (bumpDiag fr : (LayerIdx m → ℝ) → LayerIdx m → ℝ)) :=
      measurable_id.prodMap (density_bumpDiag_cont fr).measurable
    rw [e1, Measure.map_map hg hF]
    rfl
  rw [e2]
  exact hmix

end LayerLaw2

/-! ### The interior law and the root -/

section Interior

variable {α n 𝕜 : Type*} [MeasurableSpace α] [Fintype n] [DecidableEq n] [Field 𝕜]
  [MeasurableSpace 𝕜] [MeasurableAdd₂ 𝕜] [MeasurableMul₂ 𝕜] [MeasurableInv 𝕜]

omit [MeasurableInv 𝕜] in
/-- The determinant of a measurably varying matrix is measurable. -/
private theorem density_meas_det {M : α → Matrix n n 𝕜}
    (hM : ∀ i j, Measurable fun a => M a i j) : Measurable fun a => (M a).det := by
  simp_rw [Matrix.det_apply']
  exact Finset.measurable_sum _ fun σ _ =>
    (Finset.measurable_prod _ fun i _ => hM _ _).const_mul _

/-- The entries of the inverse of a measurably varying matrix are measurable. -/
private theorem density_meas_inv {M : α → Matrix n n 𝕜}
    (hM : ∀ i j, Measurable fun a => M a i j) (i j : n) : Measurable fun a => (M a)⁻¹ i j := by
  simp_rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, Ring.inverse_eq_inv',
    smul_eq_mul]
  refine (density_meas_det hM).inv.mul (density_meas_det fun k l => ?_)
  simp only [Matrix.updateRow_apply]
  by_cases h : k = j
  · simp only [h, ite_true]; exact measurable_const
  · simp only [h, ite_false]; exact hM _ _

/-- The coordinates of `A⁻¹ v` are measurable in a measurable family `A`. -/
private theorem density_meas_inv_mulVec {M : α → Matrix n n 𝕜}
    (hM : ∀ i j, Measurable fun a => M a i j) (v : n → 𝕜) (i : n) :
    Measurable fun a => ((M a)⁻¹ *ᵥ v) i := by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum _ fun j _ => (density_meas_inv hM i j).mul_const _

end Interior

/-- The calibrated root is a measurable function of the interior potential. -/
private theorem density_calRoot_meas (L : ℕ) (E : ℝ) : Measurable fun v : punctSet L → ℝ =>
    calRoot L v E := by
  unfold calRoot
  refine measurable_const.add ?_
  simp only [dotProduct]
  refine Finset.measurable_sum _ fun x _ => (density_meas_inv_mulVec
    (fun i j => ?_) (rootCol L) x).const_mul _
  simp only [cellMat, Matrix.sub_apply, Matrix.add_apply, Matrix.diagonal_apply]
  split_ifs <;> fun_prop

/-- The potential `v⁰ + υ 1_{Z⁺}` of the marked branch before the jitter. -/
def density_rimProfile (L : ℕ) (v₀ : punctSet L → ℝ) (υ : ℝ) : punctSet L → ℝ :=
  fun x => v₀ x + if (x : Plane) ∈ rimPlus L then υ else 0

/-- `branchPot` is the profile `density_rimProfile` plus the jitter. -/
private theorem density_branchPot_eq (L : ℕ) (v₀ : punctSet L → ℝ) (υ : ℝ) (ζ : punctSet L → ℝ) :
    branchPot L v₀ υ ζ = density_rimProfile L v₀ υ + ζ := rfl

/-- The profile `υ ↦ v⁰ + υ 1_{Z⁺}` is measurable. -/
private theorem density_rimProfile_meas (L : ℕ) (v₀ : punctSet L → ℝ) :
    Measurable (density_rimProfile L v₀) := by
  refine measurable_pi_iff.2 fun x => ?_
  simp only [density_rimProfile]
  split_ifs <;> fun_prop

/-- The interior potential of the marked branch is measurable in `(υ, ζ)`. -/
private theorem density_branchPot_meas (L : ℕ) (v₀ : punctSet L → ℝ) :
    Measurable fun p : ℝ × (punctSet L → ℝ) => branchPot L v₀ p.1 p.2 := by
  simp only [density_branchPot_eq]
  exact ((density_rimProfile_meas L v₀).comp measurable_fst).add measurable_snd

/-- The law of the interior potential of the marked branch is bounded by a multiple of
Lebesgue measure on the set where the potential and the calibrated root are within range. -/
private theorem density_interiorLaw_le (L : ℕ) (v₀ : punctSet L → ℝ) (E a : ℝ) (ha : 0 < a)
    (w : punctSet L → ℝ) (hw : ∀ x, 0 < w x) {K : ℝ} (hK : ∀ y, bumpF y ≤ K)
    (hc : ∀ υ ζ, |υ| ≤ a → (∀ x, |ζ x| ≤ w x) →
      |calRoot L (density_rimProfile L v₀ υ + ζ) E - calRoot L v₀ E| ≤ 2 * shellResp L v₀ E) :
    ((unifLaw a).prod (Measure.pi fun x => bumpLaw (w x))).map
        (fun p => branchPot L v₀ p.1 p.2) ≤
      ENNReal.ofReal (∏ x, K / w x) •
        volume.restrict {y : punctSet L → ℝ | (∀ x, |y x - v₀ x| ≤ a + w x) ∧
          |calRoot L y E - calRoot L v₀ E| ≤ 2 * shellResp L v₀ E} := by
  have := density_unifLaw_prob ha
  have := fun x => density_bumpLaw_prob (hw x)
  have hmix := density_mix_le (unifLaw a) (Measure.pi fun x =>
      bumpLaw (w x)) (density_rimProfile L v₀)
    (density_rimProfile_meas L v₀) (density_bumpPi_le w hw hK)
    (S := {y : punctSet L → ℝ | (∀ x, |y x - v₀ x| ≤ a + w x) ∧
          |calRoot L y E - calRoot L v₀ E| ≤ 2 * shellResp L v₀ E}) (by
      filter_upwards [density_unifLaw_ae (h := a)] with υ hυ z hz
      have hz' : ∀ x, |z x| ≤ w x := fun x => by
        have := hz x (Set.mem_univ x)
        rw [Set.mem_Icc, ← abs_le] at this
        exact this
      refine ⟨fun x => ?_, hc υ z hυ hz'⟩
      simp only [Pi.add_apply, density_rimProfile]
      calc |v₀ x + (if (x : Plane) ∈ rimPlus L then υ else 0) + z x - v₀ x|
          = |(if (x : Plane) ∈ rimPlus L then υ else 0) + z x| := by ring_nf
        _ ≤ |(if (x : Plane) ∈ rimPlus L then υ else 0)| + |z x| := abs_add_le _ _
        _ ≤ a + w x := by
          have h1 : |(if (x : Plane) ∈ rimPlus L then υ else 0)| ≤ a := by
            split_ifs
            · exact hυ
            · simpa using ha.le
          linarith [hz' x])
  exact hmix

/-! ### The marked law as a sheared product -/

/-- The shear adding the calibrated root to the root coordinate. -/
def density_rootShear (L : ℕ) (E : ℝ) :
    ((punctSet L → ℝ) × ℝ × (LayerIdx (80 * L - 12) → ℝ)) ≃ᵐ
      ((punctSet L → ℝ) × ℝ × (LayerIdx (80 * L - 12) → ℝ)) where
  toFun p := (p.1, calRoot L p.1 E + p.2.1, p.2.2)
  invFun p := (p.1, p.2.1 - calRoot L p.1 E, p.2.2)
  left_inv p := by simp
  right_inv p := by simp
  measurable_toFun := by
    have := density_calRoot_meas L E
    change Measurable fun p : (punctSet L → ℝ) × ℝ × (LayerIdx (80 * L - 12) → ℝ) =>
      (p.1, calRoot L p.1 E + p.2.1, p.2.2)
    fun_prop
  measurable_invFun := by
    have := density_calRoot_meas L E
    change Measurable fun p : (punctSet L → ℝ) × ℝ × (LayerIdx (80 * L - 12) → ℝ) =>
      (p.1, p.2.1 - calRoot L p.1 E, p.2.2)
    fun_prop

/-- The shear `density_rootShear` preserves Lebesgue measure. -/
private theorem density_rootShear_mp (L : ℕ) (E : ℝ) : MeasurePreserving (density_rootShear L E)
    volume volume := by
  have hg : Measurable (Function.uncurry fun (yJ : punctSet L → ℝ)
      (r : ℝ × (LayerIdx (80 * L - 12) → ℝ)) => (calRoot L yJ E + r.1, r.2)) := by
    have := density_calRoot_meas L E
    fun_prop
  exact MeasurePreserving.skew_product (μa := (volume : Measure (punctSet L → ℝ)))
    (μb := volume) (μc := (volume : Measure (ℝ × (LayerIdx (80 * L - 12) → ℝ)))) (μd := volume)
    (f := id) (MeasurePreserving.id _)
    (g := fun yJ r => (calRoot L yJ E + r.1, r.2)) hg
    (ae_of_all _ fun yJ => ((measurePreserving_add_left volume (calRoot L yJ E)).prod
      (MeasurePreserving.id _)).map_eq)

/-- The jitter widths are positive for positive `w` and `ε`. -/
private theorem density_jitterWidth_pos (L : ℕ) {w ε : ℝ} (hw : 0 < w) (hε : 0 <
    ε) (x : punctSet L) :
    0 < jitterWidth L w ε x := by
  unfold jitterWidth
  split_ifs
  · exact mul_pos hε hw
  · exact hw

/-- The interior law of the marked branch. -/
def density_interiorLaw (L : ℕ) (v₀ : punctSet L → ℝ) (D₁ D₂ ε : ℝ) : Measure (punctSet L → ℝ) :=
  ((unifLaw ((L : ℝ) ^ (-D₁))).prod
    (Measure.pi fun x => bumpLaw (jitterWidth L ((L : ℝ) ^ (-D₂)) ε x))).map
      (fun p => branchPot L v₀ p.1 p.2)

/-- The layer law of the marked branch. -/
def density_layerLaw (m : ℕ) (fr : LayerFrame) (h : ℝ) : Measure (LayerIdx m → ℝ) :=
  (boundaryLaw m h).map (fun p => density_layerOf fr p.1 p.2)

/-- The marked law is the shear of the product of the interior law, the scaled root bump and
the layer law. -/
private theorem density_markedLaw_eq (L : ℕ) (hL : 0 < L) (fr : LayerFrame) (v₀ : punctSet L →
    ℝ) (E D₁ D₂ Db : ℝ)
    (hε : 0 < shellResp L v₀ E) :
    markedLaw L fr v₀ E D₁ D₂ Db =
      ((density_interiorLaw L v₀ D₁ D₂ (shellResp L v₀ E)).prod
        (((bumpLaw 1).map fun b => shellResp L v₀ E ^ 2 * b).prod
          (density_layerLaw (80 * L - 12) fr ((L : ℝ) ^ (-Db))))).map (density_rootShear L E) := by
  set e := shellResp L v₀ E ^ 2 with he
  set μ1 := unifLaw ((L : ℝ) ^ (-D₁))
  set μ2 := Measure.pi fun x => bumpLaw (jitterWidth L ((L : ℝ) ^ (-D₂)) (shellResp L v₀ E) x)
  set μ3 := bumpLaw 1
  set μ4 := boundaryLaw (80 * L - 12) ((L : ℝ) ^ (-Db))
  let F : ((ℝ × (punctSet L → ℝ)) × (ℝ × ((LayerVar → ℝ) × (LayerIdx (80 * L - 12) → ℝ)))) →
      (punctSet L → ℝ) × ℝ × (LayerIdx (80 * L - 12) → ℝ) := fun q =>
    (branchPot L v₀ q.1.1 q.1.2, e * q.2.1, density_layerOf fr q.2.2.1 q.2.2.2)
  have hF : Measurable F := by
    have h1 := density_branchPot_meas L v₀
    have h2 := density_layerOf_meas (m := 80 * L - 12) fr
    fun_prop
  have hmark : markedSample L fr v₀ E =
      (density_rootShear L E) ∘ F ∘ (MeasurableEquiv.prodAssoc.symm :
        MarkedVar L → (ℝ × (punctSet L → ℝ)) × (ℝ × ((LayerVar → ℝ) ×
          (LayerIdx (80 * L - 12) → ℝ)))) := rfl
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have : IsProbabilityMeasure μ1 := density_unifLaw_prob (Real.rpow_pos_of_pos hLpos _)
  have : ∀ x,
      IsProbabilityMeasure (bumpLaw (jitterWidth L ((L : ℝ) ^ (-D₂)) (shellResp L v₀ E) x)) :=
    fun x => density_bumpLaw_prob (density_jitterWidth_pos L (Real.rpow_pos_of_pos hLpos _) hε x)
  have : IsProbabilityMeasure μ3 := density_bumpLaw_prob one_pos
  have : IsProbabilityMeasure μ4 := by
    have h0 := density_unifLaw_prob (Real.rpow_pos_of_pos hLpos (-Db))
    have h1 := density_bumpLaw_prob (Real.rpow_pos_of_pos hLpos (-Db))
    change IsProbabilityMeasure ((Measure.pi fun _ : LayerVar => unifLaw ((L : ℝ) ^ (-Db))).prod
      (Measure.pi fun _ : LayerIdx (80 * L - 12) => bumpLaw ((L : ℝ) ^ (-Db))))
    infer_instance
  have hassoc : (μ1.prod (μ2.prod (μ3.prod μ4))).map (MeasurableEquiv.prodAssoc.symm) =
      (μ1.prod μ2).prod (μ3.prod μ4) := by
    have := MeasurableEquiv.map_symm_map (μ :=
        (μ1.prod μ2).prod (μ3.prod μ4)) MeasurableEquiv.prodAssoc
    rw [Measure.prodAssoc_prod] at this
    exact this
  have hf1 : Measurable fun p : ℝ × (punctSet L → ℝ) => branchPot L v₀ p.1 p.2 :=
    density_branchPot_meas L v₀
  have hf2 : Measurable fun b : ℝ => e * b := measurable_const.mul measurable_id
  have hf3 := density_layerOf_meas (m := 80 * L - 12) fr
  have hFeq : F = Prod.map (fun p : ℝ × (punctSet L → ℝ) => branchPot L v₀ p.1 p.2)
      (Prod.map (fun b : ℝ => e * b)
        (fun p : (LayerVar → ℝ) × (LayerIdx (80 * L - 12) → ℝ) => density_layerOf fr p.1 p.2)) :=
            rfl
  unfold markedLaw markedPrior
  rw [hmark, ← Measure.map_map (density_rootShear L E).measurable (hF.comp
    MeasurableEquiv.prodAssoc.symm.measurable), ← Measure.map_map hF
    MeasurableEquiv.prodAssoc.symm.measurable, hassoc]
  congr 1
  rw [hFeq, ← Measure.map_prod_map _ _ hf1 (hf2.prodMap hf3),
    ← Measure.map_prod_map _ _ hf2 hf3]
  rfl

/-! ### The density of the marked law -/

/-- The interior coordinates of a cell coordinate. -/
def density_cellJ (L : ℕ) (y : CellCoord L) : punctSet L → ℝ := fun x => y (some (Sum.inl x))

/-- The layer coordinates of a cell coordinate. -/
def density_cellL (L : ℕ) (y : CellCoord L) : LayerIdx (80 * L - 12) → ℝ := fun q =>
    y (some (Sum.inr q))

/-- The density of the root bump of half-width `e`. -/
def density_rootDens (e s : ℝ) : ℝ := bumpF (s / e) / e

/-- The root density is measurable. -/
private theorem density_rootDens_meas (e : ℝ) : Measurable (density_rootDens e) := by
  have := (bumpF_spec.2.2.2 0).continuous
  unfold density_rootDens
  fun_prop

/-- The scaled root bump. -/
private theorem density_bumpLaw_scale {e : ℝ} (he : 0 < e) :
    (bumpLaw 1).map (fun b => e * b) =
      volume.withDensity fun s => ENNReal.ofReal (density_rootDens e s) := by
  have hmeas : Measurable fun y : ℝ => ENNReal.ofReal (bumpF (y / 1) / 1) := by
    have := (bumpF_spec.2.2.2 0).continuous
    fun_prop
  have h1 :=
      density_map_withDensity_equiv (volume : Measure ℝ) (MeasurableEquiv.mulLeft₀ e he.ne') hmeas
  have e1 : (fun b : ℝ => e * b) = ⇑(MeasurableEquiv.mulLeft₀ e he.ne') := rfl
  rw [density_bumpLaw_eq, e1, h1, MeasurableEquiv.coe_mulLeft₀, Real.map_volume_mul_left he.ne',
    withDensity_smul_measure, ← withDensity_smul _ (by
      have := (bumpF_spec.2.2.2 0).continuous
      fun_prop)]
  congr 1
  funext s
  simp only [Pi.smul_apply, Function.comp, MeasurableEquiv.symm_mulLeft₀, density_rootDens,
    smul_eq_mul, MeasurableEquiv.coe_mulLeft₀, div_one]
  rw [← ENNReal.ofReal_mul (by positivity), abs_of_pos (inv_pos.2 he)]
  congr 1
  field_simp

/-- Once the interior and layer laws have densities `k_J`, `k_L`, the marked law in cell
coordinates has the density `k_J(y_J) R(y₀ - c(y_J)) k_L(y_L)`, §39.1.1. -/
private theorem density_cellMarked_eq (L : ℕ) (hL : 0 < L) (fr : LayerFrame) (v₀ : punctSet L → ℝ)
    (E D₁ D₂ Db : ℝ) (hε : 0 < shellResp L v₀ E) (kJ : (punctSet L → ℝ) → ℝ)
    (kL : (LayerIdx (80 * L - 12) → ℝ) → ℝ) (hkJ : Measurable kJ) (hkL : Measurable kL)
    (hJ : density_interiorLaw L v₀ D₁ D₂ (shellResp L v₀ E) =
      volume.withDensity fun x => ENNReal.ofReal (kJ x))
    (hLay : density_layerLaw (80 * L - 12) fr ((L : ℝ) ^ (-Db)) =
      volume.withDensity fun x => ENNReal.ofReal (kL x)) :
    (markedLaw L fr v₀ E D₁ D₂ Db).map (slotCoord L) =
      volume.withDensity fun y : CellCoord L =>
        ENNReal.ofReal (kJ (density_cellJ L y)) *
          (ENNReal.ofReal (density_rootDens (shellResp L v₀ E ^ 2) (y none -
              calRoot L (density_cellJ L y) E)) *
            ENNReal.ofReal (kL (density_cellL L y))) := by
  set R := density_rootDens (shellResp L v₀ E ^ 2) with hR
  have hRm : Measurable fun s => ENNReal.ofReal (R s) :=
    (density_rootDens_meas _).ennreal_ofReal
  have hLm : Measurable fun x => ENNReal.ofReal (kL x) := hkL.ennreal_ofReal
  have hJm : Measurable fun x => ENNReal.ofReal (kJ x) := hkJ.ennreal_ofReal
  have hRL : Measurable fun z : ℝ × (LayerIdx (80 * L - 12) → ℝ) =>
      ENNReal.ofReal (R z.1) * ENNReal.ofReal (kL z.2) :=
    (hRm.comp measurable_fst).mul (hLm.comp measurable_snd)
  rw [density_markedLaw_eq L hL fr v₀ E D₁ D₂ Db hε, hJ, hLay, density_bumpLaw_scale (pow_pos hε 2),
    prod_withDensity hRm hLm, prod_withDensity hJm hRL]
  have hG : Measurable fun p : (punctSet L → ℝ) × ℝ × (LayerIdx (80 * L - 12) → ℝ) =>
      ENNReal.ofReal (kJ p.1) * (ENNReal.ofReal (R p.2.1) * ENNReal.ofReal (kL p.2.2)) :=
    (hJm.comp measurable_fst).mul ((hRm.comp (measurable_fst.comp measurable_snd)).mul
      (hLm.comp (measurable_snd.comp measurable_snd)))
  have hv : ((volume : Measure (punctSet L → ℝ)).prod
      ((volume : Measure ℝ).prod (volume : Measure (LayerIdx (80 * L - 12) → ℝ)))) = volume := rfl
  rw [hv, density_map_withDensity_equiv volume (density_rootShear L E) hG,
      (density_rootShear_mp L E).map_eq]
  have hG2 : Measurable ((fun p : (punctSet L → ℝ) × ℝ × (LayerIdx (80 * L - 12) → ℝ) =>
      ENNReal.ofReal (kJ p.1) * (ENNReal.ofReal (R p.2.1) * ENNReal.ofReal (kL p.2.2))) ∘
        (density_rootShear L E).symm) := hG.comp (density_rootShear L E).symm.measurable
  have hc : slotCoord L = ⇑(density_slotEquiv L) := funext fun p =>
      (density_slotEquiv_apply L p).symm
  rw [hc, density_map_withDensity_equiv volume (density_slotEquiv L) hG2,
      (density_slotEquiv_mp L).map_eq]
  congr 1

/-- The set of interior potentials within range of the profile, with the calibrated root close
to that of the profile. -/
def density_interiorBox (L : ℕ) (v₀ : punctSet L → ℝ) (E a : ℝ) (w : punctSet L → ℝ) :
    Set (punctSet L → ℝ) :=
  {y | (∀ x, |y x - v₀ x| ≤ a + w x) ∧
    |calRoot L y E - calRoot L v₀ E| ≤ 2 * shellResp L v₀ E}

/-- The set of layer coordinates of modulus at most `10 h`. -/
def density_layerBox (m : ℕ) (h : ℝ) : Set (LayerIdx m → ℝ) := {y | ∀ q, |y q| ≤ 10 * h}

/-- `density_interiorBox` is measurable. -/
private theorem density_interiorBox_meas (L : ℕ) (v₀ : punctSet L → ℝ) (E a : ℝ) (w : punctSet L →
    ℝ) :
    MeasurableSet (density_interiorBox L v₀ E a w) := by
  have := density_calRoot_meas L E
  change MeasurableSet ({y : punctSet L → ℝ | ∀ x, |y x - v₀ x| ≤ a + w x} ∩
    {y | |calRoot L y E - calRoot L v₀ E| ≤ 2 * shellResp L v₀ E})
  refine MeasurableSet.inter ?_ ?_
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun x =>
      measurableSet_le (continuous_abs.measurable.comp ((measurable_pi_apply x).sub_const _))
        measurable_const
  · exact measurableSet_le (continuous_abs.measurable.comp (this.sub_const _)) measurable_const

/-- `density_layerBox` is measurable. -/
private theorem density_layerBox_meas (m : ℕ) (h : ℝ) : MeasurableSet (density_layerBox m h) := by
  unfold density_layerBox
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun q =>
    measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply q)) measurable_const

/-- The marked law in cell coordinates has a density `k_J(y_J) R(y₀ - c(y_J)) k_L(y_L)`. -/
private theorem density_marked_structure (L : ℕ) (hL : 0 < L) (fr : LayerFrame) (v₀ : punctSet L →
    ℝ)
    (E D₁ D₂ Db : ℝ) {K : ℝ} (hK : ∀ y, bumpF y ≤ K) (hε : 0 < shellResp L v₀ E)
    (hc : ∀ υ ζ, |υ| ≤ (L : ℝ) ^ (-D₁) →
      (∀ x, |ζ x| ≤ jitterWidth L ((L : ℝ) ^ (-D₂)) (shellResp L v₀ E) x) →
      |calRoot L (density_rimProfile L v₀ υ + ζ) E - calRoot L v₀ E| ≤ 2 * shellResp L v₀ E) :
    ∃ (kJ : (punctSet L → ℝ) → ℝ) (kL : (LayerIdx (80 * L - 12) → ℝ) → ℝ),
      Measurable kJ ∧ Measurable kL ∧
      (∀ x, 0 ≤ kJ x ∧ kJ x ≤ ∏ x, K / jitterWidth L ((L : ℝ) ^ (-D₂)) (shellResp L v₀ E) x) ∧
      (∀ x, x ∉ density_interiorBox L v₀ E ((L : ℝ) ^ (-D₁))
        (jitterWidth L ((L : ℝ) ^ (-D₂)) (shellResp L v₀ E)) → kJ x = 0) ∧
      (∀ x, 0 ≤ kL x ∧ kL x ≤ (K / (L : ℝ) ^ (-Db)) ^ Fintype.card (LayerIdx (80 * L - 12))) ∧
      (∀ x, x ∉ density_layerBox (80 * L - 12) ((L : ℝ) ^ (-Db)) → kL x = 0) ∧
      (markedLaw L fr v₀ E D₁ D₂ Db).map (slotCoord L) =
        volume.withDensity fun y : CellCoord L =>
          ENNReal.ofReal (kJ (density_cellJ L y)) *
            (ENNReal.ofReal (density_rootDens (shellResp L v₀ E ^ 2) (y none -
                calRoot L (density_cellJ L y) E)) *
              ENNReal.ofReal (kL (density_cellL L y))) := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have ha : 0 < (L : ℝ) ^ (-D₁) := Real.rpow_pos_of_pos hLpos _
  have hh : 0 < (L : ℝ) ^ (-Db) := Real.rpow_pos_of_pos hLpos _
  have hw : ∀ x, 0 < jitterWidth L ((L : ℝ) ^ (-D₂)) (shellResp L v₀ E) x := fun x =>
    density_jitterWidth_pos L (Real.rpow_pos_of_pos hLpos _) hε x
  have hK0 : 0 ≤ K := (bumpF_spec.2.1 0).trans (hK 0)
  have h1 := density_interiorLaw_le L v₀ E _ ha _ hw hK hc
  have h2 := density_layerLaw_le fr hh hK (m := 80 * L - 12)
  obtain ⟨kJ, hkJm, hkJ, hkJ0, hJ⟩ := density_exists_density_of_le (volume : Measure (punctSet L →
      ℝ)) _
    (Finset.prod_nonneg fun x _ =>
        div_nonneg hK0 (hw x).le) (density_interiorBox_meas L v₀ E _ _) h1
  obtain ⟨kL, hkLm, hkL, hkL0, hLay⟩ := density_exists_density_of_le
    (volume : Measure (LayerIdx (80 * L - 12) → ℝ)) _ (pow_nonneg (div_nonneg hK0 hh.le) _)
    (density_layerBox_meas _ _) h2
  refine ⟨kJ, kL, hkJm, hkLm, hkJ, hkJ0, hkL, hkL0, ?_⟩
  exact density_cellMarked_eq L hL fr v₀ E D₁ D₂ Db hε kJ kL hkJm hkLm hJ hLay

/-! ### The law (37.3) of one root shift -/

section ShiftLaw

variable {χ : ℝ → ℝ}

/-- A shift cutoff takes values in `[0, 1]`. -/
private theorem density_chi_mem (hχ : IsShiftCutoff χ) (y : ℝ) : 0 ≤ χ y ∧ χ y ≤ 1 := by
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
private theorem density_chi_meas (hχ : IsShiftCutoff χ) : Measurable χ := by
  obtain ⟨K, hK⟩ := hχ.2.1
  exact hK.continuous.measurable

/-- The Cauchy law centred at `0` is symmetric. -/
private theorem density_cauchy_symm (b : ℝ≥0) : (cauchyMeasure 0 b).map Neg.neg =
    cauchyMeasure 0 b := by
  rcases eq_or_ne b 0 with hb | hb
  · subst hb
    rw [cauchyMeasure_zero_scale, Measure.map_dirac' measurable_neg, neg_zero]
  · rw [cauchyMeasure_of_scale_ne_zero 0 hb]
    have h := density_map_withDensity_equiv (volume : Measure ℝ) (MeasurableEquiv.neg ℝ)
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

/-- The Cauchy law centred at `0` charges every interval `[-t, t]` with `t > 0`. -/
private theorem density_cauchy_Icc_ne {t : ℝ} (ht : 0 < t) (b : ℝ≥0) :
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

/-- The unnormalised law (37.3). -/
private theorem density_shiftMass_ne_zero (hχ : IsShiftCutoff χ) {A : ℝ} (hA : 0 < A) (b : ℝ≥0) :
    ((cauchyMeasure 0 b).withDensity fun y => ENNReal.ofReal (χ (y / A))) Set.univ ≠ 0 := by
  intro h0
  have hsub : Set.Icc (-(A / 2)) (A / 2) ⊆ Set.univ := Set.subset_univ _
  have h1 := measure_mono_null hsub h0
  rw [withDensity_apply _ measurableSet_Icc,
    setLIntegral_congr_fun measurableSet_Icc (g := fun _ => 1) (fun y hy => by
      simp only
      rw [hχ.2.2.2.1 (y / A) (by
        rw [abs_div, abs_of_pos hA, div_le_iff₀ hA]
        have := abs_le.2 ⟨hy.1, hy.2⟩
        linarith), ENNReal.ofReal_one])] at h1
  simp only [lintegral_const, one_mul, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    at h1
  exact density_cauchy_Icc_ne (by linarith) b h1

/-- The mass of `χ(y / A)` under the Cauchy law is finite. -/
private theorem density_shiftMass_ne_top (hχ : IsShiftCutoff χ) (A : ℝ) (b : ℝ≥0) :
    ((cauchyMeasure 0 b).withDensity fun y => ENNReal.ofReal (χ (y / A))) Set.univ ≠ ⊤ := by
  rw [withDensity_apply _ MeasurableSet.univ]
  refine ne_top_of_le_ne_top (b := ∫⁻ _ in Set.univ, 1 ∂(cauchyMeasure 0 b)) (by simp) ?_
  refine lintegral_mono fun y => ?_
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (density_chi_mem hχ _).2

/-- The law (37.3) is a probability measure. -/
private theorem density_shiftLaw_prob (hχ : IsShiftCutoff χ) {A : ℝ} (hA : 0 < A) (b : ℝ≥0) :
    IsProbabilityMeasure (shiftLaw χ A b) := by
  refine ⟨?_⟩
  unfold shiftLaw
  simp only [smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (density_shiftMass_ne_zero hχ hA b) (density_shiftMass_ne_top hχ A b)

/-- The law (37.3) gives no mass to `|y| > A`. -/
private theorem density_shiftLaw_support (hχ : IsShiftCutoff χ) {A : ℝ} (hA : 0 < A) (b : ℝ≥0) :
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

/-- The law (37.3) is symmetric. -/
private theorem density_shiftLaw_symm (hχ : IsShiftCutoff χ) (A : ℝ) (b : ℝ≥0) :
    (shiftLaw χ A b).map Neg.neg = shiftLaw χ A b := by
  unfold shiftLaw
  simp only
  have hm : Measurable fun y : ℝ => ENNReal.ofReal (χ (y / A)) :=
    ((density_chi_meas hχ).comp (measurable_id.div_const A)).ennreal_ofReal
  rw [Measure.map_smul _ measurable_neg.aemeasurable]
  have h := density_map_withDensity_equiv (cauchyMeasure 0 b) (MeasurableEquiv.neg ℝ) hm
  have e : (⇑(MeasurableEquiv.neg ℝ) : ℝ → ℝ) = Neg.neg := rfl
  rw [e] at h
  have hmap : ((cauchyMeasure 0 b).withDensity fun y => ENNReal.ofReal (χ (y / A))).map
      Neg.neg = (cauchyMeasure 0 b).withDensity fun y => ENNReal.ofReal (χ (y / A)) := by
    rw [h, density_cauchy_symm b]
    congr 1
    funext y
    have e' : (⇑(MeasurableEquiv.neg ℝ) : ℝ → ℝ) y = -y := rfl
    simp only [Function.comp, MeasurableEquiv.symm_neg, e']
    rw [neg_div, hχ.1]
  rw [hmap]

end ShiftLaw

/-! ### The conditioned total shift -/

section Total

variable {χ : ℝ → ℝ}

/-- The law of the total shift before conditioning. -/
def density_totalShiftRaw (χ : ℝ → ℝ) (A : ℝ) {n : ℕ} (b : Fin n → ℝ≥0) : Measure ℝ :=
  (Measure.pi fun k => shiftLaw χ A (b k)).map fun y => ∑ k, y k

/-- The sum of the coordinates is measurable. -/
private theorem density_totalShiftRaw_meas {n : ℕ} :
    Measurable fun y : Fin n → ℝ => ∑ k, y k :=
  Finset.measurable_sum _ fun k _ => measurable_pi_apply k

/-- The total shift is symmetric when every shift is. -/
private theorem density_totalShiftRaw_symm (hχ : IsShiftCutoff χ) {A : ℝ} (hA : 0 < A) {n : ℕ}
    (b : Fin n → ℝ≥0) :
    (density_totalShiftRaw χ A b).map Neg.neg = density_totalShiftRaw χ A b := by
  have := fun k => density_shiftLaw_prob hχ hA (b k)
  have : ∀ k, IsProbabilityMeasure ((shiftLaw χ A (b k)).map (Neg.neg : ℝ → ℝ)) := fun k =>
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).2 inferInstance
  unfold density_totalShiftRaw
  rw [Measure.map_map measurable_neg density_totalShiftRaw_meas]
  have hn : (Neg.neg ∘ fun y : Fin n → ℝ => ∑ k, y k) =
      (fun y : Fin n → ℝ => ∑ k, y k) ∘ (fun y i => (Neg.neg : ℝ → ℝ) (y i)) := by
    funext y
    simp [Finset.sum_neg_distrib]
  rw [hn, ← Measure.map_map density_totalShiftRaw_meas (by fun_prop),
    Measure.pi_map_pi (fun _ => measurable_neg.aemeasurable)]
  congr 2
  funext k
  exact density_shiftLaw_symm hχ A (b k)

/-- The total shift is almost surely bounded by `n A`. -/
private theorem density_totalShiftRaw_ae (hχ : IsShiftCutoff χ) {A : ℝ} (hA : 0 < A) {n : ℕ}
    (b : Fin n → ℝ≥0) : ∀ᵐ y ∂(Measure.pi fun k => shiftLaw χ A (b k)), |∑ k, y k| ≤ n * A := by
  have := fun k => density_shiftLaw_prob hχ hA (b k)
  have h : ∀ᵐ y ∂(Measure.pi fun k => shiftLaw χ A (b k)), ∀ k, |y k| ≤ A := by
    rw [ae_all_iff]
    intro k
    have := (Measure.tendsto_eval_ae_ae (μ := fun k => shiftLaw χ A (b k)) (i := k)).eventually
      (show ∀ᵐ x ∂(shiftLaw χ A (b k)), |x| ≤ A from by
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 (density_shiftLaw_support hχ hA (b k))] with
            x hx
        simpa using hx)
    exact this
  filter_upwards [h] with y hy
  calc |∑ k, y k| ≤ ∑ k, |y k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin n, A := Finset.sum_le_sum fun k _ => hy k
    _ = n * A := by simp

/-- The facts on the conditioned total shift used by the completion. -/
private theorem density_totalShift_facts (hχ : IsShiftCutoff χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (b : Fin n → ℝ≥0) (σ A d : ℝ), 0 < A → 0 < d →
      (∑ k, (b k : ℝ)) ≤ σ → σ ≤ A → C * (σ / d) ≤ 1 / 2 →
      IsProbabilityMeasure (totalShiftLaw χ A d b) ∧
      (totalShiftLaw χ A d b).map Neg.neg = totalShiftLaw χ A d b ∧
      totalShiftLaw χ A d b {x | d < |x|} = 0 ∧
      ∫ x, x ^ 2 ∂(totalShiftLaw χ A d b) ≤ 2 * (C * σ * A) := by
  obtain ⟨C, hC, H⟩ := shift_sum_tail hχ
  refine ⟨C, hC, fun n b σ A d hA hd hsum hσA hsmall => ?_⟩
  have := fun k => density_shiftLaw_prob hχ hA (b k)
  have : IsProbabilityMeasure (density_totalShiftRaw χ A b) := by
    unfold density_totalShiftRaw
    exact (Measure.isProbabilityMeasure_map_iff density_totalShiftRaw_meas.aemeasurable).2
        inferInstance
  obtain ⟨htail, hmom⟩ := H n b σ A d hA hsum hσA hd Finset.univ
  set S : Set ℝ := {x | |x| ≤ d} with hS
  have hSm : MeasurableSet S := measurableSet_le continuous_abs.measurable measurable_const
  have hσ0 : 0 ≤ σ := (Finset.sum_nonneg fun k _ => (b k).coe_nonneg).trans hsum
  have hhalf : 1 / 2 ≤ (density_totalShiftRaw χ A b).real S := by
    have hc : (density_totalShiftRaw χ A b).real Sᶜ ≤ 1 / 2 := by
      have : (density_totalShiftRaw χ A b).real Sᶜ =
          (Measure.pi fun k => shiftLaw χ A (b k)).real {y | d < |∑ k ∈ Finset.univ, y k|} := by
        unfold Measure.real
        congr 1
        unfold density_totalShiftRaw
        rw [Measure.map_apply density_totalShiftRaw_meas hSm.compl]
        congr 1
        ext y
        simp [hS]
      rw [this]
      refine htail.trans ?_
      refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le).trans hsmall
    rw [probReal_compl_eq_one_sub hSm] at hc
    linarith
  have hint : Integrable (fun x : ℝ => x ^ 2) (density_totalShiftRaw χ A b) := by
    unfold density_totalShiftRaw
    refine (integrable_map_measure (by fun_prop) density_totalShiftRaw_meas.aemeasurable).2 ?_
    refine Integrable.of_bound (C := (n * A) ^ 2) (by fun_prop) ?_
    filter_upwards [density_totalShiftRaw_ae hχ hA b] with y hy
    rw [Function.comp, Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  obtain ⟨hsymm, hm2⟩ :=
      cond_symm_moment (density_totalShiftRaw χ A b) (density_totalShiftRaw_symm hχ hA b) d hhalf
      hint
  have hpos : density_totalShiftRaw χ A b S ≠ 0 := by
    intro h0
    have : (density_totalShiftRaw χ A b).real S = 0 := by simp [Measure.real, h0]
    linarith
  refine ⟨cond_isProbabilityMeasure_of_finite hpos (measure_ne_top _ _), hsymm, ?_, ?_⟩
  · unfold totalShiftLaw
    rw [cond_apply hSm]
    have : S ∩ {x : ℝ | d < |x|} = ∅ := by
      ext x; simp only [hS, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        iff_false, not_and, not_lt]; intro h; exact h
    rw [this]; simp
  · refine hm2.trans ?_
    have : ∫ x, x ^ 2 ∂(density_totalShiftRaw χ A b) ≤ C * σ * A := by
      unfold density_totalShiftRaw
      rw [integral_map density_totalShiftRaw_meas.aemeasurable (by fun_prop)]
      exact hmom
    linarith

end Total

/-! ### The completed law as a convolution at the root -/

private theorem density_rootShift_eq (L : ℕ) (d : ℝ) (y : CellCoord L) :
    rootShift L d y = y + Pi.single none d := by
  funext s
  cases s with
  | none => simp [rootShift]
  | some t => simp [rootShift]

/-- `rootShift` is jointly measurable in the shift and the point. -/
theorem density_rootShift_meas (L : ℕ) : Measurable fun p : CellCoord L × ℝ =>
    rootShift L p.2 p.1 := by
  refine measurable_pi_iff.2 fun s => ?_
  cases s with
  | none =>
    have : (fun p : CellCoord L × ℝ => rootShift L p.2 p.1 none) = fun p => p.1 none + p.2 := by
      funext p; simp [rootShift]
    rw [this]
    exact ((measurable_pi_apply none).comp measurable_fst).add measurable_snd
  | some t =>
    have : (fun p : CellCoord L × ℝ => rootShift L p.2 p.1 (some t)) = fun p => p.1 (some t) := by
      funext p; simp [rootShift]
    rw [this]
    exact (measurable_pi_apply (some t)).comp measurable_fst

/-- `rootShift` preserves Lebesgue measure. -/
private theorem density_rootShift_mp (L : ℕ) (d : ℝ) :
    MeasurePreserving (fun y : CellCoord L => rootShift L d y) volume volume := by
  have h := measurePreserving_add_right (volume : Measure (CellCoord L)) (Pi.single none d)
  have e : (fun y : CellCoord L => rootShift L d y) = fun y => y + Pi.single none d := by
    funext y; exact density_rootShift_eq L d y
  rw [e]; exact h

/-- `rootShift L d` undoes `rootShift L (-d)`. -/
theorem density_rootShift_neg (L : ℕ) (d : ℝ) (y : CellCoord L) :
    rootShift L d (rootShift L (-d) y) = y := by
  funext s
  cases s with
  | none => simp [rootShift]
  | some t => simp [rootShift]

/-- `rootShift L (-d)` undoes `rootShift L d`. -/
theorem density_rootShift_neg' (L : ℕ) (d : ℝ) (y : CellCoord L) :
    rootShift L (-d) (rootShift L d y) = y := by
  simpa using density_rootShift_neg L (-d) y

/-- The translation of the root as a measurable equivalence. -/
def density_rootEquiv (L : ℕ) (d : ℝ) : CellCoord L ≃ᵐ CellCoord L where
  toFun := rootShift L d
  invFun := rootShift L (-d)
  left_inv := density_rootShift_neg' L d
  right_inv := density_rootShift_neg L d
  measurable_toFun := (density_rootShift_meas L).comp (measurable_id.prodMk measurable_const)
  measurable_invFun := (density_rootShift_meas L).comp (measurable_id.prodMk measurable_const)

/-- Adding an independent shift `d ~ ν` to the root of a law with density `F` gives the density
`y ↦ ∫ F(y - d e₀) dν(d)`. -/
private theorem density_completion_formula (L : ℕ) {F : CellCoord L →
    ℝ≥0∞} (hF : Measurable F) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] :
    ((volume.withDensity F).prod ν).map (fun p : CellCoord L × ℝ => rootShift L p.2 p.1) =
      volume.withDensity fun y => ∫⁻ d, F (rootShift L (-d) y) ∂ν := by
  have hjoint : Measurable fun q : ℝ × CellCoord L => F (rootShift L (-q.1) q.2) :=
    hF.comp ((density_rootShift_meas L).comp (measurable_snd.prodMk measurable_fst.neg))
  ext S hS
  rw [Measure.map_apply (density_rootShift_meas L) hS,
      Measure.prod_apply_symm ((density_rootShift_meas L) hS)]
  have h1 : ∀ d : ℝ, (volume.withDensity F) ((fun x : CellCoord L => (x, d)) ⁻¹'
      ((fun p : CellCoord L × ℝ => rootShift L p.2 p.1) ⁻¹' S)) =
      ∫⁻ y in S, F (rootShift L (-d) y) ∂volume := by
    intro d
    have h2 : (fun x : CellCoord L => (x, d)) ⁻¹'
        ((fun p : CellCoord L × ℝ => rootShift L p.2 p.1) ⁻¹' S) = (density_rootEquiv L d) ⁻¹' S :=
            rfl
    have h3 : (volume : Measure (CellCoord L)).map (density_rootEquiv L d) = volume :=
      (density_rootShift_mp L d).map_eq
    rw [h2, ← MeasurableEquiv.map_apply,
        density_map_withDensity_equiv volume (density_rootEquiv L d) hF, h3,
      withDensity_apply _ hS]
    rfl
  simp_rw [h1]
  rw [withDensity_apply _ hS]
  exact lintegral_lintegral_swap (hjoint.aemeasurable)

/-! ### The root bump and its convolution with the total shift -/

section RootBump

/-- The root density is nonnegative. -/
private theorem density_rootDens_nonneg {e : ℝ} (he : 0 < e) (s : ℝ) : 0 ≤ density_rootDens e s :=
  div_nonneg (bumpF_spec.2.1 _) he.le

/-- The root density is at most `K / e`. -/
private theorem density_rootDens_le {e K : ℝ} (hK : ∀ y, bumpF y ≤ K) (he : 0 < e) (s : ℝ) :
    density_rootDens e s ≤ K / e :=
  div_le_div_of_nonneg_right (hK _) he.le

/-- The root density vanishes for `e ≤ |s|`. -/
private theorem density_rootDens_zero {e : ℝ} (he : 0 < e) {s : ℝ} (hs : e ≤
    |s|) : density_rootDens e s = 0 := by
  unfold density_rootDens
  rw [bumpF_spec.2.2.1 _ (by rw [abs_div, abs_of_pos he, le_div_iff₀ he]; simpa using hs),
    zero_div]

/-- The root density is continuous. -/
private theorem density_rootDens_cont (e : ℝ) : Continuous (density_rootDens e) := by
  have := (bumpF_spec.2.2.2 0).continuous
  unfold density_rootDens
  fun_prop

/-- A second difference of the root density of step `t` is at most `K₂ t² / e³`. -/
private theorem density_rootDens_second {e K₂ : ℝ} (hK : ∀ x, |deriv (deriv bumpF) x| ≤
    K₂) (he : 0 < e)
    (u t : ℝ) :
    |density_rootDens e (u + t) + density_rootDens e (u - t) - 2 * density_rootDens e u| ≤ K₂ *
        t ^ 2 / e ^ 3 := by
  have h := density_second_diff_le (bumpF_spec.2.2.2 2) hK (u / e) (t / e)
  have h1 : density_rootDens e (u + t) + density_rootDens e (u - t) - 2 * density_rootDens e u =
      (bumpF (u / e + t / e) + bumpF (u / e - t / e) - 2 * bumpF (u / e)) / e := by
    unfold density_rootDens
    rw [add_div, sub_div]
    ring
  rw [h1, abs_div, abs_of_pos he, div_le_iff₀ he]
  refine h.trans (le_of_eq ?_)
  field_simp

/-- The law of the root coordinate after the total shift is added: `ρ(u) = ∫ R(u - d) dν(d)`. -/
def density_rootConv (e : ℝ) (ν : Measure ℝ) (u : ℝ) : ℝ := ∫ d, density_rootDens e (u - d) ∂ν

variable {e : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

/-- The translated root density `d ↦ R(u - d)` is integrable under a probability measure. -/
private theorem density_rootDens_integrable (e u : ℝ) {K : ℝ} (he : 0 < e) (hK : ∀ y, bumpF y ≤ K) :
    Integrable (fun d => density_rootDens e (u - d)) ν :=
  Integrable.of_bound (C := K / e)
    ((density_rootDens_cont e).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (ae_of_all _ fun d => by
      rw [Real.norm_eq_abs, abs_of_nonneg (density_rootDens_nonneg he _)]
      exact density_rootDens_le hK he _)

omit [IsProbabilityMeasure ν] in
/-- The convolved root density is nonnegative. -/
private theorem density_rootConv_nonneg (he : 0 < e) (u : ℝ) : 0 ≤ density_rootConv e ν u :=
  integral_nonneg fun _ => density_rootDens_nonneg he _

/-- The convolved root density is at most `K / e`. -/
private theorem density_rootConv_le {K : ℝ} (hK : ∀ y, bumpF y ≤ K) (he : 0 < e) (u : ℝ) :
    density_rootConv e ν u ≤ K / e := by
  unfold density_rootConv
  calc ∫ d, density_rootDens e (u - d) ∂ν ≤ ∫ _d, K / e ∂ν :=
        integral_mono_of_nonneg (ae_of_all _ fun d => density_rootDens_nonneg he _)
          (integrable_const _) (ae_of_all _ fun d => density_rootDens_le hK he _)
    _ = K / e := by simp

omit [IsProbabilityMeasure ν] in
/-- The convolved root density vanishes for `|u| > e + d_*` when the shift law lives on
`|d| ≤ d_*`. -/
private theorem density_rootConv_zero {dstar : ℝ} (he : 0 < e) (hsupp : ν {d | dstar < |d|} =
    0) {u : ℝ}
    (hu : e + dstar < |u|) : density_rootConv e ν u = 0 := by
  unfold density_rootConv
  refine integral_eq_zero_of_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hsupp] with d hd
  have hd' : |d| ≤ dstar := by simpa using hd
  have : e ≤ |u - d| := by
    have := abs_sub_abs_le_abs_sub u d
    linarith
  exact density_rootDens_zero he this

/-- The convolved root density is measurable. -/
private theorem density_rootConv_meas (e : ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    Measurable (density_rootConv e ν) := by
  have h : Continuous fun q : ℝ × ℝ => density_rootDens e (q.1 - q.2) :=
    (density_rootDens_cont e).comp (continuous_fst.sub continuous_snd)
  exact (h.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable

/-- For a symmetric shift law living on `|d| ≤ d_*`, `|ρ - R| ≤ K₂ E d² / (2 e³)`: the
symmetrised second difference of the root bump (37.8). -/
private theorem density_rootConv_sub_le {K K₂ dstar m2 : ℝ} (hK : ∀ y, bumpF y ≤ K)
    (hK₂ : ∀ x, |deriv (deriv bumpF) x| ≤ K₂) (he : 0 < e)
    (hsymm : ν.map Neg.neg = ν) (hsupp : ν {d | dstar < |d|} = 0)
    (hmom : ∫ d, d ^ 2 ∂ν ≤ m2) (u : ℝ) :
    |density_rootConv e ν u - density_rootDens e u| ≤ K₂ * m2 / (2 * e ^ 3) := by
  have hI1 := density_rootDens_integrable (ν := ν) e u he hK
  have hI2 : Integrable (fun d => density_rootDens e (u + d)) ν := by
    have h3 : Integrable (fun d => density_rootDens e (u - d)) (ν.map Neg.neg) := by rwa [hsymm]
    have := (integrable_map_measure (by
      exact ((density_rootDens_cont e).comp (continuous_const.sub
          continuous_id)).aestronglyMeasurable)
      measurable_neg.aemeasurable).1 h3
    exact this.congr (ae_of_all _ fun d => by simp [sub_neg_eq_add])
  have hE : ∫ d, density_rootDens e (u + d) ∂ν = density_rootConv e ν u := by
    unfold density_rootConv
    conv_rhs => rw [← hsymm]
    rw [integral_map (φ := Neg.neg) (f := fun d => density_rootDens e (u -
        d)) measurable_neg.aemeasurable
      ((density_rootDens_cont e).comp (continuous_const.sub continuous_id)).aestronglyMeasurable]
    simp [sub_neg_eq_add]
  have hbd : ∀ᵐ d ∂ν, |d| ≤ dstar := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hsupp] with d hd
    simpa using hd
  have hRI : Integrable (fun d : ℝ => K₂ * d ^ 2 / e ^ 3) ν :=
    Integrable.of_bound (C := K₂ * dstar ^ 2 / e ^ 3)
      (by fun_prop : Measurable fun d : ℝ => K₂ * d ^ 2 / e ^ 3).aestronglyMeasurable
      (by
        filter_upwards [hbd] with d hd
        have hK0 : 0 ≤ K₂ := (abs_nonneg _).trans (hK₂ 0)
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have : d ^ 2 ≤ dstar ^ 2 := by
          rw [← sq_abs d]; exact pow_le_pow_left₀ (abs_nonneg _) hd 2
        gcongr)
  have hsum : Integrable (fun d => density_rootDens e (u + d) + density_rootDens e (u - d)) ν :=
      hI2.add hI1
  have hint : ∫ d, (density_rootDens e (u + d) + density_rootDens e (u - d) - 2 *
      density_rootDens e u) ∂ν =
      2 * (density_rootConv e ν u - density_rootDens e u) := by
    rw [integral_sub hsum (integrable_const _), integral_add hI2 hI1, hE]
    simp only [integral_const, probReal_univ, smul_eq_mul]
    unfold density_rootConv
    ring
  have hle : |∫ d, (density_rootDens e (u + d) + density_rootDens e (u - d) - 2 *
      density_rootDens e u) ∂ν| ≤
      ∫ d, K₂ * d ^ 2 / e ^ 3 ∂ν := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hRI (ae_of_all _ fun d => ?_)
    rw [Real.norm_eq_abs]
    exact density_rootDens_second hK₂ he u d
  have hK0 : 0 ≤ K₂ := (abs_nonneg _).trans (hK₂ 0)
  have h2 : ∫ d, K₂ * d ^ 2 / e ^ 3 ∂ν = K₂ / e ^ 3 * ∫ d, d ^ 2 ∂ν := by
    rw [← integral_const_mul]
    congr 1; funext d; ring
  rw [hint, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), h2] at hle
  have h4 : K₂ / e ^ 3 * ∫ d, d ^ 2 ∂ν ≤ K₂ / e ^ 3 * m2 :=
    mul_le_mul_of_nonneg_left hmom (by positivity)
  have : K₂ * m2 / (2 * e ^ 3) = K₂ / e ^ 3 * m2 / 2 := by field_simp
  rw [this]
  linarith

end RootBump

/-! ### Explicit densities of the marked and completed laws -/

/-- The density `k_J(y_J) R(y₀ - c(y_J)) k_L(y_L)` of the marked law in cell coordinates. -/
def density_densM (L : ℕ) (E e : ℝ) (kJ : (punctSet L → ℝ) → ℝ)
    (kL : (LayerIdx (80 * L - 12) → ℝ) → ℝ) (y : CellCoord L) : ℝ :=
  kJ (density_cellJ L y) * density_rootDens e (y none - calRoot L (density_cellJ L y) E) *
      kL (density_cellL L y)

/-- The density of the completed law: the root factor is convolved with `ν`. -/
def density_densC (L : ℕ) (E e : ℝ) (ν : Measure ℝ) (kJ : (punctSet L → ℝ) → ℝ)
    (kL : (LayerIdx (80 * L - 12) → ℝ) → ℝ) (y : CellCoord L) : ℝ :=
  kJ (density_cellJ L y) * density_rootConv e ν (y none - calRoot L (density_cellJ L y) E) *
      kL (density_cellL L y)

/-- `density_cellJ` is measurable. -/
private theorem density_cellJ_meas (L : ℕ) : Measurable (density_cellJ L) :=
  measurable_pi_iff.2 fun x => measurable_pi_apply (some (Sum.inl x))

/-- `density_cellL` is measurable. -/
private theorem density_cellL_meas (L : ℕ) : Measurable (density_cellL L) :=
  measurable_pi_iff.2 fun q => measurable_pi_apply (some (Sum.inr q))

/-- `density_densM` is measurable. -/
private theorem density_densM_meas (L : ℕ) (E e : ℝ) {kJ : (punctSet L → ℝ) → ℝ}
    {kL : (LayerIdx (80 * L - 12) → ℝ) → ℝ} (hJ : Measurable kJ) (hL : Measurable kL) :
    Measurable (density_densM L E e kJ kL) := by
  have hc := density_calRoot_meas L E
  unfold density_densM
  exact ((hJ.comp (density_cellJ_meas L)).mul ((density_rootDens_cont e).measurable.comp
    ((measurable_pi_apply none).sub (hc.comp (density_cellJ_meas L))))).mul (hL.comp
        (density_cellL_meas L))

/-- `density_densC` is measurable. -/
private theorem density_densC_meas (L : ℕ) (E e : ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {kJ : (punctSet L → ℝ) → ℝ} {kL : (LayerIdx (80 * L - 12) → ℝ) → ℝ} (hJ : Measurable kJ)
    (hL : Measurable kL) : Measurable (density_densC L E e ν kJ kL) := by
  have hc := density_calRoot_meas L E
  unfold density_densC
  exact ((hJ.comp (density_cellJ_meas L)).mul ((density_rootConv_meas e ν).comp
    ((measurable_pi_apply none).sub (hc.comp (density_cellJ_meas L))))).mul (hL.comp
        (density_cellL_meas L))

/-- A root shift does not change the interior coordinates. -/
private theorem density_cellJ_rootShift (L : ℕ) (d : ℝ) (y : CellCoord L) : density_cellJ L
    (rootShift L d y) = density_cellJ L y := by
  funext x; simp [density_cellJ, rootShift]

/-- A root shift does not change the layer coordinates. -/
private theorem density_cellL_rootShift (L : ℕ) (d : ℝ) (y : CellCoord L) : density_cellL L
    (rootShift L d y) = density_cellL L y := by
  funext x; simp [density_cellL, rootShift]

/-- A root shift by `d` moves the root coordinate by `d`. -/
private theorem density_rootShift_none (L : ℕ) (d : ℝ) (y : CellCoord L) : rootShift L d y none =
    y none + d := by
  simp [rootShift]

/-- Adding the total shift to the root of the density `density_densM` gives the density
`density_densC`. -/
private theorem density_completed_eq (L : ℕ) (E e : ℝ) (he : 0 < e) {K : ℝ} (hK : ∀ y, bumpF y ≤ K)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {kJ : (punctSet L → ℝ) → ℝ} {kL : (LayerIdx (80 * L - 12) → ℝ) → ℝ} (hJ : Measurable kJ)
    (hL : Measurable kL) (hJ0 : ∀ x, 0 ≤ kJ x) :
    ((volume.withDensity fun y => ENNReal.ofReal (density_densM L E e kJ kL y)).prod ν).map
        (fun p : CellCoord L × ℝ => rootShift L p.2 p.1) =
      volume.withDensity fun y => ENNReal.ofReal (density_densC L E e ν kJ kL y) := by
  have hM := (density_densM_meas L E e hJ hL).ennreal_ofReal
  rw [density_completion_formula L hM ν]
  congr 1
  funext y
  have h1 : ∀ d : ℝ, ENNReal.ofReal (density_densM L E e kJ kL (rootShift L (-d) y)) =
      ENNReal.ofReal (kJ (density_cellJ L y)) * (ENNReal.ofReal (density_rootDens e (y none -
          calRoot L (density_cellJ L y) E - d)) *
        ENNReal.ofReal (kL (density_cellL L y))) := by
    intro d
    unfold density_densM
    rw [density_cellJ_rootShift, density_cellL_rootShift, density_rootShift_none,
      ENNReal.ofReal_mul (mul_nonneg (hJ0 _) (density_rootDens_nonneg he _)),
      ENNReal.ofReal_mul (hJ0 _)]
    have : y none + -d - calRoot L (density_cellJ L y) E = y none -
        calRoot L (density_cellJ L y) E - d := by ring
    rw [this, mul_assoc]
  simp_rw [h1]
  have hmeasR : Measurable fun d : ℝ => ENNReal.ofReal (density_rootDens e (y none -
      calRoot L (density_cellJ L y) E - d)) :=
    ((density_rootDens_cont e).measurable.comp (measurable_const.sub measurable_id)).ennreal_ofReal
  rw [lintegral_const_mul _ (hmeasR.mul_const _), lintegral_mul_const _ hmeasR]
  have h2 : ∫⁻ d, ENNReal.ofReal (density_rootDens e (y none - calRoot L (density_cellJ L y) E -
      d)) ∂ν =
      ENNReal.ofReal (density_rootConv e ν (y none - calRoot L (density_cellJ L y) E)) := by
    unfold density_rootConv
    rw [ofReal_integral_eq_lintegral_ofReal (density_rootDens_integrable e _ he hK)
      (ae_of_all _ fun d => density_rootDens_nonneg he _)]
  rw [h2]
  unfold density_densC
  rw [ENNReal.ofReal_mul (mul_nonneg (hJ0 _) (density_rootConv_nonneg he _)),
    ENNReal.ofReal_mul (hJ0 _)]
  ring

/-- The marked and completed laws of a cell choice have the explicit densities `density_densM`,
`density_densC`,
with the two outer factors bounded and supported in boxes. -/
private theorem density_cell_structure {L : ℕ} (hL : 0 <
    L) (cc : CellChoice L) (D₁ D₂ Db : ℝ) {K : ℝ}
    (hK : ∀ y, bumpF y ≤ K) (hε : 0 < shellResp L cc.v₀ cc.E)
    (hc : ∀ υ ζ, |υ| ≤ (L : ℝ) ^ (-D₁) →
      (∀ x, |ζ x| ≤ jitterWidth L ((L : ℝ) ^ (-D₂)) (shellResp L cc.v₀ cc.E) x) →
      |calRoot L (branchPot L cc.v₀ υ ζ) cc.E - calRoot L cc.v₀ cc.E| ≤
        2 * shellResp L cc.v₀ cc.E)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    ∃ (kJ : (punctSet L → ℝ) → ℝ) (kL : (LayerIdx (80 * L - 12) → ℝ) → ℝ),
      Measurable kJ ∧ Measurable kL ∧
      (∀ x, 0 ≤ kJ x ∧ kJ x ≤
        ∏ x, K / jitterWidth L ((L : ℝ) ^ (-D₂)) (shellResp L cc.v₀ cc.E) x) ∧
      (∀ x, x ∉ density_interiorBox L cc.v₀ cc.E ((L : ℝ) ^ (-D₁))
        (jitterWidth L ((L : ℝ) ^ (-D₂)) (shellResp L cc.v₀ cc.E)) → kJ x = 0) ∧
      (∀ x, 0 ≤ kL x ∧ kL x ≤ (K / (L : ℝ) ^ (-Db)) ^ Fintype.card (LayerIdx (80 * L - 12))) ∧
      (∀ x, x ∉ density_layerBox (80 * L - 12) ((L : ℝ) ^ (-Db)) → kL x = 0) ∧
      cellMarked L D₁ D₂ Db cc = volume.withDensity (fun y =>
        ENNReal.ofReal (density_densM L cc.E (shellResp L cc.v₀ cc.E ^ 2) kJ kL y)) ∧
      ((cellMarked L D₁ D₂ Db cc).prod ν).map (fun p : CellCoord L × ℝ => rootShift L p.2 p.1) =
        volume.withDensity (fun y =>
          ENNReal.ofReal (density_densC L cc.E (shellResp L cc.v₀ cc.E ^ 2) ν kJ kL y)) := by
  obtain ⟨kJ, kL, hJm, hLm, hJb, hJs, hLb, hLs, hmk⟩ :=
    density_marked_structure L hL cc.fr cc.v₀ cc.E D₁ D₂ Db hK hε hc
  have he : 0 < shellResp L cc.v₀ cc.E ^ 2 := pow_pos hε 2
  have hJ0 : ∀ x, 0 ≤ kJ x := fun x => (hJb x).1
  have hmark : cellMarked L D₁ D₂ Db cc = volume.withDensity (fun y =>
      ENNReal.ofReal (density_densM L cc.E (shellResp L cc.v₀ cc.E ^ 2) kJ kL y)) := by
    unfold cellMarked
    rw [hmk]
    congr 1
    funext y
    unfold density_densM
    rw [ENNReal.ofReal_mul (mul_nonneg (hJ0 _) (density_rootDens_nonneg he _)),
      ENNReal.ofReal_mul (hJ0 _), mul_assoc]
  refine ⟨kJ, kL, hJm, hLm, hJb, hJs, hLb, hLs, hmark, ?_⟩
  rw [hmark]
  exact density_completed_eq L cc.E _ he hK ν hJm hLm hJ0

/-! ### Support box and pointwise bounds -/

/-- The cell coordinates on which the marked or the completed density can be nonzero. -/
def density_plusBox (L : ℕ) (v₀ : punctSet L → ℝ) (E a : ℝ) (w : punctSet L → ℝ) (dstar e h : ℝ) :
    Set (CellCoord L) :=
  {y | density_cellJ L y ∈ density_interiorBox L v₀ E a w ∧ density_cellL L y ∈
      density_layerBox (80 * L - 12) h ∧
    |y none - calRoot L (density_cellJ L y) E| ≤ e + dstar}

/-- Both densities vanish off `density_plusBox`. -/
private theorem density_dens_zero_off {L : ℕ} {E e : ℝ} (he : 0 < e) {dstar : ℝ} (hd : 0 ≤ dstar)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hsupp : ν {d | dstar < |d|} = 0)
    {kJ : (punctSet L → ℝ) → ℝ} {kL : (LayerIdx (80 * L - 12) → ℝ) → ℝ}
    {v₀ : punctSet L → ℝ} {a : ℝ} {w : punctSet L → ℝ} {h : ℝ}
    (hJs : ∀ x, x ∉ density_interiorBox L v₀ E a w → kJ x = 0)
    (hLs : ∀ x, x ∉ density_layerBox (80 * L - 12) h → kL x = 0) {y : CellCoord L}
    (hy : y ∉ density_plusBox L v₀ E a w dstar e h) :
    density_densM L E e kJ kL y = 0 ∧ density_densC L E e ν kJ kL y = 0 := by
  by_cases h1 : density_cellJ L y ∈ density_interiorBox L v₀ E a w
  · by_cases h2 : density_cellL L y ∈ density_layerBox (80 * L - 12) h
    · have h3 : e + dstar < |y none - calRoot L (density_cellJ L y) E| := by
        by_contra h
        exact hy ⟨h1, h2, not_lt.1 h⟩
      refine ⟨?_, ?_⟩
      · simp [density_densM, density_rootDens_zero he (by linarith : e ≤ |y none -
          calRoot L (density_cellJ L y) E|)]
      · simp [density_densC, density_rootConv_zero he hsupp h3]
    · simp [density_densM, density_densC, hLs _ h2]
  · simp [density_densM, density_densC, hJs _ h1]

/-- Pointwise bounds for `density_densM`, `density_densC` and their difference from bounds on the
outer
factors, with the shift law symmetric and living on `|d| ≤ d_*`. -/
private theorem density_dens_bounds_all {L : ℕ} {E e K K₂ dstar m2 CJ CL : ℝ} (hK : ∀ y, bumpF y ≤
    K)
    (hK₂ : ∀ x, |deriv (deriv bumpF) x| ≤ K₂) (he : 0 < e)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hsymm : ν.map Neg.neg = ν)
    (hsupp : ν {d | dstar < |d|} = 0) (hmom : ∫ d, d ^ 2 ∂ν ≤ m2)
    {kJ : (punctSet L → ℝ) → ℝ} {kL : (LayerIdx (80 * L - 12) → ℝ) → ℝ}
    (hJ : ∀ x, 0 ≤ kJ x ∧ kJ x ≤ CJ) (hL : ∀ x, 0 ≤ kL x ∧ kL x ≤ CL) (y : CellCoord L) :
    0 ≤ density_densM L E e kJ kL y ∧ density_densM L E e kJ kL y ≤ CJ * (K / e) * CL ∧
      0 ≤ density_densC L E e ν kJ kL y ∧ density_densC L E e ν kJ kL y ≤ CJ * (K / e) * CL ∧
      |density_densM L E e kJ kL y - density_densC L E e ν kJ kL y| ≤ CJ * CL * (K₂ * m2 / (2 *
          e ^ 3)) := by
  set u := y none - calRoot L (density_cellJ L y) E with hu
  have hJ' := hJ (density_cellJ L y)
  have hL' := hL (density_cellL L y)
  have hCJ : 0 ≤ CJ := hJ'.1.trans hJ'.2
  have hCL : 0 ≤ CL := hL'.1.trans hL'.2
  have hR0 := density_rootDens_nonneg he u
  have hRK := density_rootDens_le hK he u
  have hρ0 := density_rootConv_nonneg (ν := ν) he u
  have hρK := density_rootConv_le (ν := ν) hK he u
  have hKe : 0 ≤ K / e := hR0.trans hRK
  have hdiff := density_rootConv_sub_le (ν := ν) hK hK₂ he hsymm hsupp hmom u
  have hbd : 0 ≤ K₂ * m2 / (2 * e ^ 3) := (abs_nonneg _).trans hdiff
  refine ⟨mul_nonneg (mul_nonneg hJ'.1 hR0) hL'.1, ?_, mul_nonneg (mul_nonneg hJ'.1 hρ0) hL'.1, ?_,
      ?_⟩
  · exact mul_le_mul (mul_le_mul hJ'.2 hRK hR0 hCJ) hL'.2 hL'.1 (mul_nonneg hCJ hKe)
  · exact mul_le_mul (mul_le_mul hJ'.2 hρK hρ0 hCJ) hL'.2 hL'.1 (mul_nonneg hCJ hKe)
  · have : density_densM L E e kJ kL y - density_densC L E e ν kJ kL y =
        kJ (density_cellJ L y) * kL (density_cellL L y) * (density_rootDens e u -
            density_rootConv e ν u) := by
      unfold density_densM density_densC; ring
    rw [this, abs_mul, abs_of_nonneg (mul_nonneg hJ'.1 hL'.1), abs_sub_comm]
    exact mul_le_mul (mul_le_mul hJ'.2 hL'.2 hL'.1 hCJ) hdiff (abs_nonneg _)
      (mul_nonneg hCJ hCL)

/-! ### Sizes of the index sets -/

private theorem density_card_punct_le (L : ℕ) : Fintype.card (punctSet L) ≤ (20 * L + 1) ^ 2 := by
  rw [Fintype.card_coe]
  unfold punctSet cellSet
  refine (Finset.card_erase_le).trans ((Finset.card_filter_le _ _).trans ?_)
  rw [Finset.card_product, Int.card_Icc, sq]
  have : ((10 * (L : ℤ) + 1 - -(10 * (L : ℤ))).toNat) = 20 * L + 1 := by omega
  rw [this]

/-- The exterior layer has `80 L` coordinates. -/
private theorem density_card_layer (L : ℕ) (hL : 1 ≤ L) : Fintype.card (LayerIdx (80 * L - 12)) =
    80 * L := by
  simp only [LayerIdx, Fintype.card_sum, Fintype.card_fin, Fintype.card_prod]
  omega

/-! ### The squared norm on the support box -/

private theorem density_sq_le_of_abs_le' {x b : ℝ} (h : |x| ≤ b) : x ^ 2 ≤ b ^ 2 := by
  rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) h 2

/-- On `density_plusBox` the squared norm of the cell coordinates is at most the cost of the profile
plus small corrections, §39.1.1. -/
private theorem density_sqNorm_le {L : ℕ} (hL : 1 ≤ L) (v₀ : punctSet L →
    ℝ) (E : ℝ) {a W h dstar b₀ : ℝ}
    (hε1 : shellResp L v₀ E ≤ 1) (hε0 : 0 ≤ shellResp L v₀ E) (hW0 : 0 ≤ W)
    (ha : a ≤ b₀) (hW : W ≤ b₀) {y : CellCoord L}
    (hy : y ∈ density_plusBox L v₀ E a (jitterWidth L W (shellResp L v₀ E)) dstar
      (shellResp L v₀ E ^ 2) h) :
    ∑ s, y s ^ 2 ≤ 4 * (calRoot L v₀ E ^ 2 + ∑ x, v₀ x ^ 2) + 18 * shellResp L v₀ E ^ 2 +
      6 * dstar ^ 2 + 8 * (20 * L + 1) ^ 2 * b₀ ^ 2 + 8000 * L * h ^ 2 := by
  obtain ⟨⟨hJx, hJc⟩, hLq, hn⟩ := hy
  set ε := shellResp L v₀ E with hε
  set r₀ := calRoot L v₀ E with hr₀
  set c := calRoot L (density_cellJ L y) E with hc
  rw [Fintype.sum_option, Fintype.sum_sum_type]
  have hnone : y none ^ 2 ≤ 3 * r₀ ^ 2 + 18 * ε ^ 2 + 6 * dstar ^ 2 := by
    have h1 : |y none - c| ≤ ε ^ 2 + dstar := hn
    have h2 : |c - r₀| ≤ 2 * ε := hJc
    have p := density_sq_le_of_abs_le' h1
    have q := density_sq_le_of_abs_le' h2
    have e1 : y none = (y none - c) + (c - r₀) + r₀ := by ring
    have e2 : (ε ^ 2 + dstar) ^ 2 ≤ 2 * ε ^ 2 * ε ^ 2 + 2 * dstar ^ 2 := by
      nlinarith [sq_nonneg (ε ^ 2 - dstar)]
    have e3 : ε ^ 2 * ε ^ 2 ≤ ε ^ 2 :=
      mul_le_of_le_one_right (sq_nonneg ε) (by nlinarith)
    rw [e1]
    nlinarith [sq_nonneg (y none - c - (c - r₀)), sq_nonneg (c - r₀ - r₀),
      sq_nonneg (y none - c - r₀)]
  have hJsum : ∑ x, y (some (Sum.inl x)) ^ 2 ≤
      2 * (∑ x, v₀ x ^ 2) + 8 * (20 * L + 1) ^ 2 * b₀ ^ 2 := by
    have hb0 : 0 ≤ b₀ := (hW0.trans hW)
    calc ∑ x, y (some (Sum.inl x)) ^ 2 ≤ ∑ x : punctSet L, (2 * v₀ x ^ 2 + 8 * b₀ ^ 2) := by
          refine Finset.sum_le_sum fun x _ => ?_
          have h1 : |y (some (Sum.inl x)) - v₀ x| ≤ 2 * b₀ := by
            refine (hJx x).trans ?_
            have : jitterWidth L W ε x ≤ W := by
              unfold jitterWidth
              split_ifs
              · nlinarith
              · exact le_rfl
            linarith
          have p := density_sq_le_of_abs_le' h1
          nlinarith [sq_nonneg (y (some (Sum.inl x)) - 2 * v₀ x)]
      _ = 2 * (∑ x, v₀ x ^ 2) + (Fintype.card (punctSet L) : ℝ) * (8 * b₀ ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          simp
      _ ≤ 2 * (∑ x, v₀ x ^ 2) + 8 * (20 * L + 1) ^ 2 * b₀ ^ 2 := by
          have : (Fintype.card (punctSet L) : ℝ) ≤ (20 * L + 1) ^ 2 := by
              exact_mod_cast density_card_punct_le L
          nlinarith [sq_nonneg b₀]
  have hLsum : ∑ q, y (some (Sum.inr q)) ^ 2 ≤ 8000 * L * h ^ 2 := by
    calc ∑ q, y (some (Sum.inr q)) ^ 2 ≤ ∑ _q : LayerIdx (80 * L - 12), (10 * h) ^ 2 :=
          Finset.sum_le_sum fun q _ => density_sq_le_of_abs_le' (hLq q)
      _ = 8000 * L * h ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, density_card_layer L hL]
          simp only [nsmul_eq_mul]
          push_cast
          ring
  have hs : 0 ≤ ∑ x, v₀ x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  nlinarith [sq_nonneg r₀]

/-! ### The Gaussian density from below -/

private theorem density_gaussDens_ge {ι : Type*} [Fintype ι] {M : ℝ} (hM : 2 * Real.pi ≤ M) (y : ι →
    ℝ) :
    Real.exp (-(M / 2 * ∑ i, y i ^ 2)) ≤ gaussDens M y := by
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hM
  unfold gaussDens
  have h1 : ∀ i, Real.exp (-(M / 2 * y i ^ 2)) ≤ gaussianPDFReal 0 (Real.toNNReal M⁻¹) (y i) := by
    intro i
    rw [gaussianPDFReal_def, Real.coe_toNNReal _ (inv_nonneg.2 hM0.le)]
    have hs : 1 ≤ (Real.sqrt (2 * Real.pi * M⁻¹))⁻¹ := by
      rw [one_le_inv₀ (Real.sqrt_pos.2 (by positivity))]
      rw [Real.sqrt_le_one]
      rw [mul_inv_le_iff₀ hM0]; linarith
    calc Real.exp (-(M / 2 * y i ^ 2)) = 1 * Real.exp (-(y i - 0) ^ 2 / (2 * M⁻¹)) := by
          rw [one_mul]; congr 1; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le
  calc Real.exp (-(M / 2 * ∑ i, y i ^ 2)) = ∏ i, Real.exp (-(M / 2 * y i ^ 2)) := by
        rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum]
    _ ≤ _ := Finset.prod_le_prod₀ (fun i _ => (Real.exp_pos _).le) fun i _ => h1 i

/-! ### The size of the sup bound -/

/-- `ε⁻¹ ≤ e^x` from `e^{-x} ≤ ε`. -/
private theorem density_inv_le_exp_of_exp_neg_le {x ε : ℝ} (h : Real.exp (-x) ≤ ε) :
    ε⁻¹ ≤ Real.exp x := by
  have := inv_anti₀ (Real.exp_pos _) h
  rwa [← Real.exp_neg, neg_neg] at this

/-- The jitter widths of the cell are positive. -/
private theorem density_jitter_pos' {L : ℕ} (hL : 1 ≤ L) {D₂ εc : ℝ} (hε0 : 0 <
    εc) (x : punctSet L) :
    0 < jitterWidth L ((L : ℝ) ^ (-D₂)) εc x :=
  density_jitterWidth_pos L (Real.rpow_pos_of_pos (by exact_mod_cast hL) _) hε0 x

/-- `L^D ≤ e^{D' Λ}` for `0 ≤ D ≤ D'` and `log L ≤ Λ`. -/
private theorem density_rpow_le_exp {L : ℕ} (hL : 1 ≤ L) {D D' Λ : ℝ} (hD : 0 ≤ D) (hDD : D ≤ D')
    (hLΛ : Real.log L ≤ Λ) : (L : ℝ) ^ D ≤ Real.exp (D' * Λ) := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1
  rw [Real.rpow_def_of_pos (by linarith)]
  exact Real.exp_le_exp.2 (by nlinarith)

/-- The ratio `K / w_x` of the interior bump is at most `e^{log K + D' Λ + C ℓ}` when
`ε_c⁻¹ ≤ e^{C ℓ}`. -/
private theorem density_jitter_ratio_le {L : ℕ} (hL : 1 ≤ L) {K C D' D₂ Λ εc ℓ : ℝ} (hK : 1 ≤
    K) (hD₂ : 0 ≤ D₂)
    (hD₂' : D₂ ≤ D') (hLΛ : Real.log L ≤ Λ) (hε0 : 0 < εc) (hε1 : εc ≤ 1)
    (hinvε : εc⁻¹ ≤ Real.exp (C * ℓ)) (x : punctSet L) :
    K / jitterWidth L ((L : ℝ) ^ (-D₂)) εc x ≤
      Real.exp (Real.log K) * Real.exp (D' * Λ) * Real.exp (C * ℓ) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hK0 : 0 < K := by linarith
  have hW : 0 < (L : ℝ) ^ (-D₂) := Real.rpow_pos_of_pos hL0 _
  have hj : εc * (L : ℝ) ^ (-D₂) ≤ jitterWidth L ((L : ℝ) ^ (-D₂)) εc x := by
    unfold jitterWidth
    split_ifs
    · exact le_rfl
    · nlinarith
  have hjpos : 0 < εc * (L : ℝ) ^ (-D₂) := mul_pos hε0 hW
  have hKexp : K = Real.exp (Real.log K) := (Real.exp_log hK0).symm
  calc K / jitterWidth L ((L : ℝ) ^ (-D₂)) εc x ≤ K / (εc * (L : ℝ) ^ (-D₂)) :=
        div_le_div_of_nonneg_left hK0.le hjpos hj
    _ = K * (L : ℝ) ^ D₂ * εc⁻¹ := by
        rw [Real.rpow_neg hL0.le]; field_simp
    _ ≤ Real.exp (Real.log K) * Real.exp (D' * Λ) * Real.exp (C * ℓ) := by
        rw [← hKexp]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (density_rpow_le_exp hL hD₂ hD₂' hLΛ) hK0.le)
          hinvε (inv_nonneg.2 hε0.le) (by positivity)

/-- The ratio `K / h` with `h = L^{-D_b}` is at most `e^{log K + D' Λ}`. -/
private theorem density_layer_ratio_le {L : ℕ} (hL : 1 ≤ L) {K D' Db Λ : ℝ} (hK : 1 ≤ K) (hDb : 0 ≤
    Db)
    (hDb' : Db ≤ D') (hLΛ : Real.log L ≤ Λ) :
    K / (L : ℝ) ^ (-Db) ≤ Real.exp (Real.log K) * Real.exp (D' * Λ) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hK0 : 0 < K := by linarith
  have hKexp : K = Real.exp (Real.log K) := (Real.exp_log hK0).symm
  rw [Real.rpow_neg hL0.le, div_inv_eq_mul]
  rw [← hKexp]
  exact mul_le_mul_of_nonneg_left (density_rpow_le_exp hL hDb hDb' hLΛ) hK0.le

/-- `Cst / ε⁶` is at most `e^{log Cst + 6 t}` when `ε⁻¹ ≤ e^t`. -/
private theorem density_cst_ratio_le {Cst εc t : ℝ} (hCst : 1 ≤ Cst) (hε0 : 0 < εc)
    (hinvε : εc⁻¹ ≤ Real.exp t) :
    Cst / (εc ^ 2) ^ 3 ≤ Real.exp (Real.log Cst) * Real.exp (6 * t) := by
  have h2 : (εc ^ 2) ^ 3 = εc ^ 6 := by ring
  have h3 : (εc⁻¹) ^ 6 ≤ Real.exp (6 * t) := by
    calc (εc⁻¹) ^ 6 ≤ Real.exp t ^ 6 := pow_le_pow_left₀ (inv_nonneg.2 hε0.le) hinvε 6
      _ = Real.exp (6 * t) := by rw [← Real.exp_natCast_mul]; norm_num
  rw [h2, div_eq_mul_inv, ← inv_pow]
  calc Cst * (εc⁻¹) ^ 6 = Real.exp (Real.log Cst) * (εc⁻¹) ^ 6 := by
        rw [Real.exp_log (by linarith)]
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le

/-- The interior and layer index sets have at most `441 L²` and `80 L²` elements. -/
private theorem density_card_bounds {L : ℕ} (hL : 1 ≤ L) :
    (Fintype.card (punctSet L) : ℝ) ≤ 441 * (L : ℝ) ^ 2 ∧
      (Fintype.card (LayerIdx (80 * L - 12)) : ℝ) ≤ 80 * (L : ℝ) ^ 2 := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  constructor
  · have := density_card_punct_le L
    have h2 : ((Fintype.card (punctSet L) : ℕ) : ℝ) ≤ ((20 * L + 1) ^ 2 : ℕ) := by
      exact_mod_cast this
    push_cast at h2
    nlinarith
  · rw [density_card_layer L hL]
    push_cast
    nlinarith

/-- The sup bound of the two outer densities, `∏ K / w_x · (K / h)^{card} · Cst / ε_c⁶`, is at
most `exp (C_s L² (Λ + L^{1/10}))`: the loss of (39.1). -/
private theorem density_T_le_exp {L : ℕ} (hL : 1 ≤ L) {K Cst C D' D₂ Db Λ εc : ℝ} (hK : 1 ≤
    K) (hCst : 1 ≤ Cst)
    (hC : 0 < C) (hD₂ : 0 ≤ D₂) (hDb : 0 ≤ Db) (hD₂' : D₂ ≤ D') (hDb' : Db ≤ D')
    (hΛ : 1 ≤ Λ) (hLΛ : Real.log L ≤ Λ) (hε0 : 0 < εc) (hε1 : εc ≤ 1)
    (hlow : Real.exp (-(C * (L : ℝ) ^ (1 / 10 : ℝ))) ≤ εc) :
    (∏ x : punctSet L, K / jitterWidth L ((L : ℝ) ^ (-D₂)) εc x) *
        (K / (L : ℝ) ^ (-Db)) ^ Fintype.card (LayerIdx (80 * L - 12)) * (Cst / (εc ^ 2) ^ 3) ≤
      Real.exp ((Real.log Cst + 521 * (Real.log K + D' + C) + 6 * C) * (L : ℝ) ^ 2 *
        (Λ + (L : ℝ) ^ (1 / 10 : ℝ))) := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = (L : ℝ) ^ (1 / 10 : ℝ) := ⟨_, rfl⟩
  rw [← hℓ] at hlow ⊢
  have hℓ1 : 1 ≤ ℓ := hℓ ▸ Real.one_le_rpow hL1 (by norm_num)
  have hK0 : 0 < K := by linarith
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK
  have hlogC : 0 ≤ Real.log Cst := Real.log_nonneg hCst
  have hD'0 : 0 ≤ D' := hD₂.trans hD₂'
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = Real.log K + D' * Λ + C * ℓ := ⟨_, rfl⟩
  have hg0 : 0 ≤ g := by rw [hg]; positivity
  have hinvε : εc⁻¹ ≤ Real.exp (C * ℓ) := density_inv_le_exp_of_exp_neg_le hlow
  have hexpg : Real.exp g = Real.exp (Real.log K) * Real.exp (D' * Λ) * Real.exp (C * ℓ) := by
    rw [hg, Real.exp_add, Real.exp_add]
  have hw : ∀ x : punctSet L, K / jitterWidth L ((L : ℝ) ^ (-D₂)) εc x ≤ Real.exp g := fun x =>
    hexpg ▸ density_jitter_ratio_le hL hK hD₂ hD₂' hLΛ hε0 hε1 hinvε x
  have hl : K / (L : ℝ) ^ (-Db) ≤ Real.exp g := by
    refine (density_layer_ratio_le hL hK hDb hDb' hLΛ).trans ?_
    rw [hexpg]
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))
  have hjnn : ∀ x : punctSet L, 0 ≤ K / jitterWidth L ((L : ℝ) ^ (-D₂)) εc x := fun x =>
    div_nonneg hK0.le (density_jitter_pos' hL hε0 x).le
  have hP1 : (∏ x : punctSet L, K / jitterWidth L ((L : ℝ) ^ (-D₂)) εc x) ≤
      Real.exp g ^ Fintype.card (punctSet L) := by
    calc _ ≤ ∏ _x : punctSet L, Real.exp g :=
          Finset.prod_le_prod₀ (fun x _ => hjnn x) fun x _ => hw x
      _ = _ := by simp
  have hlnn : 0 ≤ K / (L : ℝ) ^ (-Db) := div_nonneg hK0.le (Real.rpow_pos_of_pos hL0 _).le
  have hP2 : (K / (L : ℝ) ^ (-Db)) ^ Fintype.card (LayerIdx (80 * L - 12)) ≤
      Real.exp g ^ Fintype.card (LayerIdx (80 * L - 12)) := pow_le_pow_left₀ hlnn hl _
  have hP3 := density_cst_ratio_le hCst hε0 hinvε
  obtain ⟨hnJ, hnL⟩ := density_card_bounds hL
  have hprod : (∏ x : punctSet L, K / jitterWidth L ((L : ℝ) ^ (-D₂)) εc x) *
      (K / (L : ℝ) ^ (-Db)) ^ Fintype.card (LayerIdx (80 * L - 12)) * (Cst / (εc ^ 2) ^ 3) ≤
      Real.exp (g * Fintype.card (punctSet L)) *
        Real.exp (g * Fintype.card (LayerIdx (80 * L - 12))) *
        (Real.exp (Real.log Cst) * Real.exp (6 * (C * ℓ))) := by
    have e1 : Real.exp g ^ Fintype.card (punctSet L) =
        Real.exp (g * Fintype.card (punctSet L)) := by
      rw [← Real.exp_natCast_mul, mul_comm]
    have e2 : Real.exp g ^ Fintype.card (LayerIdx (80 * L - 12)) =
        Real.exp (g * Fintype.card (LayerIdx (80 * L - 12))) := by
      rw [← Real.exp_natCast_mul, mul_comm]
    rw [e1] at hP1
    rw [e2] at hP2
    have hn1 : 0 ≤ ∏ x : punctSet L, K / jitterWidth L ((L : ℝ) ^ (-D₂)) εc x :=
      Finset.prod_nonneg fun x _ => hjnn x
    have hn2 : 0 ≤ (K / (L : ℝ) ^ (-Db)) ^ Fintype.card (LayerIdx (80 * L - 12)) :=
      pow_nonneg hlnn _
    exact mul_le_mul (mul_le_mul hP1 hP2 hn2 (Real.exp_pos _).le) hP3
      (div_nonneg (by linarith) (by positivity)) (by positivity)
  refine hprod.trans ?_
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hsum : g * Fintype.card (punctSet L) + g * Fintype.card (LayerIdx (80 * L - 12)) ≤
      521 * (L : ℝ) ^ 2 * g := by
    have h1 := mul_le_mul_of_nonneg_left hnJ hg0
    have h2 := mul_le_mul_of_nonneg_left hnL hg0
    linarith
  have hL2 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
  have hg' : g ≤ (Real.log K + D' + C) * (Λ + ℓ) := by
    have e : (Real.log K + D' + C) * (Λ + ℓ) - g = Real.log K * (Λ - 1) + Real.log K * ℓ +
        D' * ℓ + C * Λ := by rw [hg]; ring
    have := mul_nonneg hlogK (by linarith : 0 ≤ Λ - 1)
    have := mul_nonneg hlogK (by linarith : 0 ≤ ℓ)
    have := mul_nonneg hD'0 (by linarith : 0 ≤ ℓ)
    have := mul_nonneg hC.le (by linarith : 0 ≤ Λ)
    linarith
  have hs1 : 0 ≤ Λ + ℓ := by linarith
  have hΛℓ : 1 ≤ Λ + ℓ := by linarith
  have hA1 : 1 ≤ (L : ℝ) ^ 2 * (Λ + ℓ) :=
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (L : ℝ) ^ 2 * (Λ + ℓ) := mul_le_mul hL2 hΛℓ zero_le_one (by positivity)
  have hQ : Real.log Cst ≤ Real.log Cst * (L : ℝ) ^ 2 * (Λ + ℓ) := by
    calc Real.log Cst = Real.log Cst * 1 := by ring
      _ ≤ Real.log Cst * ((L : ℝ) ^ 2 * (Λ + ℓ)) := mul_le_mul_of_nonneg_left hA1 hlogC
      _ = _ := by ring
  have h6 : 6 * (C * ℓ) ≤ 6 * C * (L : ℝ) ^ 2 * (Λ + ℓ) := by
    have : ℓ ≤ (L : ℝ) ^ 2 * (Λ + ℓ) :=
      calc ℓ ≤ 1 * (Λ + ℓ) := by linarith
        _ ≤ (L : ℝ) ^ 2 * (Λ + ℓ) := mul_le_mul_of_nonneg_right hL2 hs1
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 6 * C)
    linarith
  have key := mul_le_mul_of_nonneg_left hg' (by positivity : (0 : ℝ) ≤ 521 * (L : ℝ) ^ 2)
  have hrhs : (Real.log Cst + 521 * (Real.log K + D' + C) + 6 * C) * (L : ℝ) ^ 2 * (Λ + ℓ) =
      Real.log Cst * (L : ℝ) ^ 2 * (Λ + ℓ) +
        521 * (L : ℝ) ^ 2 * ((Real.log K + D' + C) * (Λ + ℓ)) + 6 * C * (L : ℝ) ^ 2 * (Λ + ℓ) := by
    ring
  rw [hrhs]
  linarith

/-! ### The pointwise comparison with the Gaussian -/

/-- The two bounds `f + f_c ≤ e^{ε' P} φ` and `|f - f_c| ≤ σ e^{ε' P} φ` at a point, from the
bounds on `f`, `f_c`, `|f - f_c|` and a lower bound on `φ` on the support. -/
private theorem density_pointwise_final {P ε' σ φy dM dC B1 B2 : ℝ} (hφ0 : 0 ≤ φy) (hσ : 0 ≤
    σ) (hP : 0 ≤ P)
    (hε' : 0 ≤ ε')
    (hcase : (dM = 0 ∧ dC = 0) ∨ Real.exp (-(ε' / 4 * P)) ≤ φy)
    (hB : dM ≤ B1 ∧ dC ≤ B1 ∧ |dM - dC| ≤ B2)
    (hT1 : 2 * B1 ≤ Real.exp (ε' * P / 2)) (hT2 : B2 ≤ σ * Real.exp (ε' * P / 2)) :
    dM + dC ≤ Real.exp (ε' * P) * φy ∧ |dM - dC| ≤ σ * Real.exp (ε' * P) * φy := by
  rcases hcase with ⟨h1, h2⟩ | hφ
  · subst h1; subst h2
    refine ⟨by simpa using mul_nonneg (Real.exp_pos _).le hφ0, ?_⟩
    simpa using mul_nonneg (mul_nonneg hσ (Real.exp_pos _).le) hφ0
  · have hεP : 0 ≤ ε' * P := mul_nonneg hε' hP
    have hlow : Real.exp (ε' * P / 2) ≤ Real.exp (ε' * P) * φy := by
      calc Real.exp (ε' * P / 2) ≤ Real.exp (ε' * P) * Real.exp (-(ε' / 4 * P)) := by
            rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
        _ ≤ _ := mul_le_mul_of_nonneg_left hφ (Real.exp_pos _).le
    refine ⟨by linarith [hB.1, hB.2.1], ?_⟩
    calc |dM - dC| ≤ B2 := hB.2.2
      _ ≤ σ * Real.exp (ε' * P / 2) := hT2
      _ ≤ σ * (Real.exp (ε' * P) * φy) := mul_le_mul_of_nonneg_left hlow hσ
      _ = _ := by ring

/-- The Radon–Nikodym derivative of a law with a nonnegative measurable density is that
density almost everywhere. -/
private theorem density_toReal_rnDeriv_ae {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [SigmaFinite μ]
    {f : α → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) :
    (fun x => ((μ.withDensity fun x => ENNReal.ofReal (f x)).rnDeriv μ x).toReal) =ᵐ[μ] f := by
  filter_upwards [Measure.rnDeriv_withDensity μ hf.ennreal_ofReal] with x hx
  rw [hx, ENNReal.toReal_ofReal (hf0 x)]

/-- The Gaussian product density is nonnegative. -/
private theorem density_gaussDens_nonneg' {ι : Type*} [Fintype ι] (M : ℝ) (y : ι → ℝ) : 0 ≤
    gaussDens M y :=
  Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _

/-! ### The density bound at one scale -/

/-- The density bounds (37.8) at one `M`: for an admitted cell choice, `f + f_c ≤ e^{ε' P} φ`
and `|f - f_c| ≤ σ e^{ε' P} φ` almost everywhere, both laws are absolutely continuous, and the
completed law has density `f_c`; the scale relations enter as hypotheses, §39.1.1. -/
private theorem density_core {χ : ℝ → ℝ} {κ C₀ C c D₁ D₂ Db : ℝ}
    {K K₂ Cν Cst D' : ℝ} (L₀ : ℕ)
    (hK1 : 1 ≤ K) (hK : ∀ y, bumpF y ≤ K) (hK₂ : ∀ x, |deriv (deriv bumpF) x| ≤ K₂)
    (hCν : ∀ (n : ℕ) (b : Fin n → ℝ≥0) (σ A d : ℝ), 0 < A → 0 < d → (∑ k, (b k : ℝ)) ≤ σ →
      σ ≤ A → Cν * (σ / d) ≤ 1 / 2 →
      IsProbabilityMeasure (totalShiftLaw χ A d b) ∧
      (totalShiftLaw χ A d b).map Neg.neg = totalShiftLaw χ A d b ∧
      totalShiftLaw χ A d b {x | d < |x|} = 0 ∧
      ∫ x, x ^ 2 ∂(totalShiftLaw χ A d b) ≤ 2 * (Cν * σ * A))
    (hCst1 : 1 ≤ Cst) (hCst2 : 2 * K ≤ Cst) (hCst3 : Cν * K₂ ≤ Cst) (hK₂0 : 0 ≤ K₂)
    (hCν0 : 0 < Cν) (hC : 0 < C) (hc : 0 < c)
    (hbr : ∀ L : ℕ, L₀ ≤ L → ∀ (v₀ : punctSet L → ℝ) (E : ℝ), IsUnit (cellMat L v₀ E).det →
      resOpLe (cellMat L v₀ E)⁻¹ ((L : ℝ) ^ C₀) → ∀ (υ : ℝ) (ζ : punctSet L → ℝ),
      |υ| ≤ (L : ℝ) ^ (-D₁) →
      (∀ x, |ζ x| ≤ jitterWidth L ((L : ℝ) ^ (-D₂)) (shellResp L v₀ E) x) →
      |calRoot L (branchPot L v₀ υ ζ) E - calRoot L v₀ E| ≤ 2 * shellResp L v₀ E)
    (hD₁5 : 5 ≤ D₁) (hD₂5 : 5 ≤ D₂) (hDb0 : 0 ≤ Db) (hD₂' : D₂ ≤ D') (hDb' : Db ≤ D')
    {ε' M : ℝ} (hε'0 : 0 < ε') (hε'1 : ε' ≤ 1 / 2)
    (h2π : 2 * Real.pi ≤ M) (hL₀ : L₀ ≤ cellSide M)
    (hLM : Real.log (cellSide M) ≤ Real.log M) (hΛ : 1 ≤ Real.log M)
    (hσA : markProb M ≤ shiftCut M) (hσd : Cν * (markProb M / totalCut M) ≤ 1 / 2)
    (hscale : (Real.log Cst + 521 * (Real.log K + D' + C) + 6 * C) * (cellSide M : ℝ) ^ 2 *
      (Real.log M + (cellSide M : ℝ) ^ (1 / 10 : ℝ)) ≤ ε' / 5 * transP M / Real.log M)
    (cc : CellChoice (cellSide M)) (hadm : CellAdmissible κ C₀ C c M cc)
    (hY : M / 2 * (4 * (calRoot (cellSide M) cc.v₀ cc.E ^ 2 + ∑ x, cc.v₀ x ^ 2) +
        18 * shellResp (cellSide M) cc.v₀ cc.E ^ 2 + 6 * totalCut M ^ 2 +
        8 * (20 * (cellSide M : ℝ) + 1) ^ 2 * ((cellSide M : ℝ) ^ (-(5 : ℝ))) ^ 2 +
        8000 * (cellSide M : ℝ) * ((cellSide M : ℝ) ^ (-Db)) ^ 2) ≤ ε' / 4 * transP M) :
    cellMarked (cellSide M) D₁ D₂ Db cc ≪ volume ∧
      cellCompleted (cellSide M) χ M D₁ D₂ Db cc ≪ volume ∧
      cellCompleted (cellSide M) χ M D₁ D₂ Db cc = volume.withDensity (fun y =>
        ENNReal.ofReal (completedDens (cellSide M) χ M D₁ D₂ Db cc y)) ∧
      ∀ᵐ y : CellCoord (cellSide M),
        markedDens (cellSide M) D₁ D₂ Db cc y + completedDens (cellSide M) χ M D₁ D₂ Db cc y ≤
          Real.exp (ε' * transP M) * gaussDens M y ∧
        |markedDens (cellSide M) D₁ D₂ Db cc y - completedDens (cellSide M) χ M D₁ D₂ Db cc y| ≤
          markProb M * Real.exp (ε' * transP M) * gaussDens M y := by
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) h2π
  have hL1 : 1 ≤ cellSide M := Nat.ceil_pos.2 (Real.rpow_pos_of_pos hM0 _)
  have hL1' : (1 : ℝ) ≤ cellSide M := by exact_mod_cast hL1
  have hL0 : (0 : ℝ) < cellSide M := by linarith
  have hεc0 : 0 < shellResp (cellSide M) cc.v₀ cc.E :=
    lt_of_lt_of_le (Real.exp_pos _) hadm.resp_lower
  have hεc1 : shellResp (cellSide M) cc.v₀ cc.E ≤ 1 :=
    hadm.resp_upper.trans (Real.exp_le_one_iff.2 (by
      have : 0 ≤ c * (cellSide M : ℝ) ^ (1 / 10 : ℝ) :=
        mul_nonneg hc.le (Real.rpow_nonneg hL0.le _)
      linarith))
  have hA : 0 < shiftCut M := Real.rpow_pos_of_pos hM0 _
  have hd : 0 < totalCut M := Real.rpow_pos_of_pos hM0 _
  obtain ⟨hprob, hsymm, hsupp, hmom⟩ := hCν cc.n cc.b (markProb M) (shiftCut M) (totalCut M) hA hd
    hadm.strengths.le hσA hσd
  set ν := totalShiftLaw χ (shiftCut M) (totalCut M) cc.b with hν
  have : IsProbabilityMeasure ν := hprob
  obtain ⟨a₀, hdata⟩ := hadm.data
  have hcb := hbr (cellSide M) hL₀ cc.v₀ cc.E hdata.unit hdata.inv_le
  obtain ⟨kJ, kL, hJm, hLm, hJb, hJs, hLb, hLs, hmark, hcomp⟩ :=
    density_cell_structure hL1 cc D₁ D₂ Db hK hεc0 hcb ν
  set e := shellResp (cellSide M) cc.v₀ cc.E ^ 2 with he
  have he0 : 0 < e := pow_pos hεc0 2
  have he1 : e ≤ 1 := by rw [he]; nlinarith
  set CJ := ∏ x : punctSet (cellSide M), K / jitterWidth (cellSide M)
    ((cellSide M : ℝ) ^ (-D₂)) (shellResp (cellSide M) cc.v₀ cc.E) x with hCJ
  set CL := (K / (cellSide M : ℝ) ^ (-Db)) ^ Fintype.card (LayerIdx (80 * cellSide M - 12))
    with hCL
  set m2 := 2 * (Cν * markProb M * shiftCut M) with hm2
  have hJbd : ∀ x, 0 ≤ kJ x ∧ kJ x ≤ CJ := hJb
  have hLbd : ∀ x, 0 ≤ kL x ∧ kL x ≤ CL := hLb
  have hCJ0 : 0 ≤ CJ := (hJbd (Classical.arbitrary _) |> fun h => h.1.trans h.2)
  have hCL0 : 0 ≤ CL := (hLbd (Classical.arbitrary _) |> fun h => h.1.trans h.2)
  have hP0 : 0 ≤ transP M := by
    rw [transP_eq_rpow hM0]; exact (Real.rpow_pos_of_pos hM0 _).le
  have hσ0 : 0 ≤ markProb M := (Real.exp_pos _).le
  -- the sup bound
  have hTexp : CJ * CL * (Cst / e ^ 3) ≤ Real.exp (ε' * transP M / 2) := by
    have h1 := density_T_le_exp hL1 (Cst := Cst) (C := C) (D' := D') (D₂ := D₂) (Db := Db)
      (Λ := Real.log M) hK1 hCst1 hC (by linarith) hDb0 hD₂' hDb' hΛ hLM hεc0 hεc1
      hadm.resp_lower
    refine le_trans ?_ (h1.trans (Real.exp_le_exp.2 ?_))
    · exact le_of_eq (by rw [he, hCJ, hCL])
    · refine hscale.trans ?_
      have : ε' / 5 * transP M / Real.log M ≤ ε' / 5 * transP M :=
        div_le_self (by positivity) hΛ
      have : ε' / 5 * transP M ≤ ε' * transP M / 2 := by nlinarith [mul_nonneg hε'0.le hP0]
      linarith
  have hB1 : 2 * (CJ * (K / e) * CL) ≤ CJ * CL * (Cst / e ^ 3) := by
    have h3 : 2 * K / e ≤ Cst / e ^ 3 := by
      have he3 : e ^ 3 ≤ e := by nlinarith [pow_pos he0 2, mul_pos he0 he0]
      calc 2 * K / e ≤ Cst / e := div_le_div_of_nonneg_right hCst2 he0.le
        _ ≤ Cst / e ^ 3 := div_le_div_of_nonneg_left (by linarith) (pow_pos he0 3) he3
    calc 2 * (CJ * (K / e) * CL) = CJ * CL * (2 * K / e) := by ring
      _ ≤ CJ * CL * (Cst / e ^ 3) := mul_le_mul_of_nonneg_left h3 (mul_nonneg hCJ0 hCL0)
  have hA1 : shiftCut M ≤ 1 := by
    unfold shiftCut
    have hM1 : 1 ≤ M := by
      have := Real.two_le_pi; linarith
    exact Real.rpow_le_one_of_one_le_of_nonpos hM1 (by norm_num)
  have hB2 : CJ * CL * (K₂ * m2 / (2 * e ^ 3)) ≤ markProb M * (CJ * CL * (Cst / e ^ 3)) := by
    have h1 : K₂ * m2 / (2 * e ^ 3) = markProb M * (Cν * K₂ * shiftCut M) / e ^ 3 := by
      rw [hm2]; field_simp
    have h2 : Cν * K₂ * shiftCut M ≤ Cst := by
      calc Cν * K₂ * shiftCut M ≤ Cν * K₂ * 1 :=
            mul_le_mul_of_nonneg_left hA1 (mul_nonneg hCν0.le hK₂0)
        _ ≤ Cst := by linarith
    have h3 : markProb M * (Cν * K₂ * shiftCut M) / e ^ 3 ≤ markProb M * (Cst / e ^ 3) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h2 (pow_pos he0 3).le) hσ0
    calc CJ * CL * (K₂ * m2 / (2 * e ^ 3)) ≤ CJ * CL * (markProb M * (Cst / e ^ 3)) := by
          rw [h1]; exact mul_le_mul_of_nonneg_left h3 (mul_nonneg hCJ0 hCL0)
      _ = _ := by ring
  have hmomν : ∫ d, d ^ 2 ∂ν ≤ m2 := hmom
  -- the identification of the densities
  have hdMnn : ∀ y, 0 ≤ density_densM (cellSide M) cc.E e kJ kL y := fun y =>
    (density_dens_bounds_all (E := cc.E) hK hK₂ he0 ν hsymm hsupp hmomν hJbd hLbd y).1
  have hdCnn : ∀ y, 0 ≤ density_densC (cellSide M) cc.E e ν kJ kL y := fun y =>
    (density_dens_bounds_all (E := cc.E) hK hK₂ he0 ν hsymm hsupp hmomν hJbd hLbd y).2.2.1
  have hmd : (fun y => markedDens (cellSide M) D₁ D₂ Db cc y) =ᵐ[volume]
      density_densM (cellSide M) cc.E e kJ kL := by
    have := density_toReal_rnDeriv_ae volume (density_densM_meas (cellSide M) cc.E e hJm hLm) hdMnn
    rw [← hmark] at this; exact this
  have hcompl : cellCompleted (cellSide M) χ M D₁ D₂ Db cc = volume.withDensity (fun y =>
      ENNReal.ofReal (density_densC (cellSide M) cc.E e ν kJ kL y)) := hcomp
  have hcd : (fun y => completedDens (cellSide M) χ M D₁ D₂ Db cc y) =ᵐ[volume]
      density_densC (cellSide M) cc.E e ν kJ kL := by
    have := density_toReal_rnDeriv_ae volume (density_densC_meas (cellSide M) cc.E e ν hJm hLm)
        hdCnn
    rw [← hcompl] at this; exact this
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hmark]; exact withDensity_absolutelyContinuous _ _
  · rw [hcompl]; exact withDensity_absolutelyContinuous _ _
  · rw [hcompl]
    refine withDensity_congr_ae ?_
    filter_upwards [hcd] with y hy
    rw [hy]
  · filter_upwards [hmd, hcd] with y h1 h2
    rw [h1, h2]
    have hb := density_dens_bounds_all (E := cc.E) hK hK₂ he0 ν hsymm hsupp hmomν hJbd hLbd y
    refine density_pointwise_final (density_gaussDens_nonneg' M y) hσ0 hP0 hε'0.le ?_
      ⟨hb.2.1.trans (le_refl _), hb.2.2.2.1, hb.2.2.2.2⟩ ?_ ?_
    · by_cases hy : y ∈ density_plusBox (cellSide M) cc.v₀ cc.E ((cellSide M : ℝ) ^ (-D₁))
          (jitterWidth (cellSide M) ((cellSide M : ℝ) ^ (-D₂)) (shellResp (cellSide M) cc.v₀ cc.E))
          (totalCut M) e ((cellSide M : ℝ) ^ (-Db))
      · right
        have hsq := density_sqNorm_le hL1 cc.v₀ cc.E (b₀ := (cellSide M : ℝ) ^ (-(5 : ℝ)))
          hεc1 hεc0.le (Real.rpow_nonneg hL0.le _)
          (Real.rpow_le_rpow_of_exponent_le hL1' (by linarith))
          (Real.rpow_le_rpow_of_exponent_le hL1' (by linarith)) hy
        refine le_trans ?_ (density_gaussDens_ge h2π y)
        apply Real.exp_le_exp.2
        have := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ M / 2)
        linarith
      · left
        exact density_dens_zero_off he0 hd.le ν hsupp hJs hLs hy
    · exact hB1.trans hTexp
    · exact hB2.trans (mul_le_mul_of_nonneg_left hTexp hσ0)

/-! ### The cost of the support box, uniformly in the cell choice -/

/-- `e^{-x} ≤ x⁻¹` for `x > 0`. -/
private theorem density_exp_neg_le_inv {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ x⁻¹ := by
  rw [Real.exp_neg]
  exact inv_anti₀ hx (by linarith [Real.add_one_le_exp x])

/-- `M^{1/5} ≤ L_c`. -/
private theorem density_cellSide_ge (M : ℝ) : M ^ (1 / 5 : ℝ) ≤ (cellSide M : ℝ) := Nat.le_ceil _

/-- `M^{s/5} ≤ L_c^s` for `s ≥ 0`. -/
private theorem density_cellSide_ge_rpow {M : ℝ} (hM : 0 < M) {s : ℝ} (hs : 0 ≤ s) :
    M ^ (s / 5) ≤ (cellSide M : ℝ) ^ s := by
  calc M ^ (s / 5) = (M ^ (1 / 5 : ℝ)) ^ s := by
        rw [← Real.rpow_mul hM.le]; congr 1; ring
    _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hM.le _) (density_cellSide_ge M) hs

/-- `L_c^{-s} ≤ M^{-s/5}` for `s ≥ 0`. -/
private theorem density_cellSide_neg_rpow_le {M : ℝ} (hM : 0 < M) {s : ℝ} (hs : 0 ≤ s) :
    (cellSide M : ℝ) ^ (-s) ≤ M ^ (-(s / 5)) := by
  have hL : (0 : ℝ) < cellSide M :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hM _) (density_cellSide_ge M)
  rw [Real.rpow_neg hL.le, Real.rpow_neg hM.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hM _) (density_cellSide_ge_rpow hM hs)

/-- The squared radius of the support box is at most a constant times `M^{-3/200}`, uniformly in
the admitted cell choices. -/
private theorem density_Ysq_le {κ C₀ C c M Db : ℝ} (hc : 0 < c) (hDb : 4 ≤ Db) (hM : 1 ≤ M)
    (cc : CellChoice (cellSide M)) (hadm : CellAdmissible κ C₀ C c M cc) :
    4 * (calRoot (cellSide M) cc.v₀ cc.E ^ 2 + ∑ x, cc.v₀ x ^ 2) +
        18 * shellResp (cellSide M) cc.v₀ cc.E ^ 2 + 6 * totalCut M ^ 2 +
        8 * (20 * (cellSide M : ℝ) + 1) ^ 2 * ((cellSide M : ℝ) ^ (-(5 : ℝ))) ^ 2 +
        8000 * (cellSide M : ℝ) * ((cellSide M : ℝ) ^ (-Db)) ^ 2 ≤
      (4 * C + 9 / c + 11534) * M ^ (-(3 / 200 : ℝ)) := by
  have hM0 : 0 < M := by linarith
  have hL : (1 : ℝ) ≤ cellSide M := by
    exact_mod_cast Nat.ceil_pos.2 (Real.rpow_pos_of_pos hM0 _)
  have hL0 : (0 : ℝ) < cellSide M := by linarith
  have hm3 : (0 : ℝ) < M ^ (-(3 / 200 : ℝ)) := Real.rpow_pos_of_pos hM0 _
  -- exponent comparison: `M^{-s} ≤ M^{-3/200}` for `s ≥ 3/200`
  have hmono : ∀ s : ℝ, 3 / 200 ≤ s → M ^ (-s) ≤ M ^ (-(3 / 200 : ℝ)) := fun s hs =>
    Real.rpow_le_rpow_of_exponent_le hM (by linarith)
  -- term 1
  have h1 : 4 * (calRoot (cellSide M) cc.v₀ cc.E ^ 2 + ∑ x, cc.v₀ x ^ 2) ≤
      4 * C * M ^ (-(3 / 200 : ℝ)) := by
    have := hadm.cost
    nlinarith
  -- term 2
  have h2 : 18 * shellResp (cellSide M) cc.v₀ cc.E ^ 2 ≤ 9 / c * M ^ (-(3 / 200 : ℝ)) := by
    have hy : M ^ (1 / 50 : ℝ) ≤ (cellSide M : ℝ) ^ (1 / 10 : ℝ) := by
      have := density_cellSide_ge_rpow hM0 (s := 1 / 10) (by norm_num)
      rwa [show (1 / 10 : ℝ) / 5 = 1 / 50 by norm_num] at this
    have hy0 : 0 < M ^ (1 / 50 : ℝ) := Real.rpow_pos_of_pos hM0 _
    have hε0 : 0 ≤ shellResp (cellSide M) cc.v₀ cc.E :=
      (Real.exp_pos _).le.trans hadm.resp_lower
    have hsq : shellResp (cellSide M) cc.v₀ cc.E ^ 2 ≤ Real.exp (-(c *
        (cellSide M : ℝ) ^ (1 / 10 : ℝ))) ^ 2 :=
      pow_le_pow_left₀ hε0 hadm.resp_upper 2
    have hexp : Real.exp (-(c * (cellSide M : ℝ) ^ (1 / 10 : ℝ))) ^ 2 =
        Real.exp (-(2 * c * (cellSide M : ℝ) ^ (1 / 10 : ℝ))) := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    have hpos : 0 < 2 * c * (cellSide M : ℝ) ^ (1 / 10 : ℝ) :=
      by have := Real.rpow_pos_of_pos hL0 (1 / 10 : ℝ); positivity
    have h3 := density_exp_neg_le_inv hpos
    have h4 : (2 * c * (cellSide M : ℝ) ^ (1 / 10 : ℝ))⁻¹ ≤ (2 * c * M ^ (1 / 50 : ℝ))⁻¹ :=
      inv_anti₀ (by positivity) (by nlinarith)
    have h5 : (2 * c * M ^ (1 / 50 : ℝ))⁻¹ = 1 / (2 * c) * M ^ (-(1 / 50 : ℝ)) := by
      rw [Real.rpow_neg hM0.le]; field_simp
    have h6 := hmono (1 / 50) (by norm_num)
    calc 18 * shellResp (cellSide M) cc.v₀ cc.E ^ 2 ≤ 18 * (1 / (2 * c) * M ^ (-(1 / 50 : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          rw [← h5]; exact hsq.trans (hexp ▸ h3.trans h4)
      _ ≤ 18 * (1 / (2 * c) * M ^ (-(3 / 200 : ℝ))) := by
          gcongr
      _ = 9 / c * M ^ (-(3 / 200 : ℝ)) := by field_simp; ring
  -- term 3
  have h3 : 6 * totalCut M ^ 2 ≤ 6 * M ^ (-(3 / 200 : ℝ)) := by
    unfold totalCut
    have : (M ^ (-(1 / 20 : ℝ))) ^ 2 = M ^ (-(1 / 10 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hM0.le]; norm_num
    rw [this]
    have := hmono (1 / 10) (by norm_num)
    linarith
  -- term 4
  have h4 : 8 * (20 * (cellSide M : ℝ) + 1) ^ 2 * ((cellSide M : ℝ) ^ (-(5 : ℝ))) ^ 2 ≤
      3528 * M ^ (-(3 / 200 : ℝ)) := by
    have hsq5 : ((cellSide M : ℝ) ^ (-(5 : ℝ))) ^ 2 = (cellSide M : ℝ) ^ (-(10 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
    have hLL : (cellSide M : ℝ) ^ 2 * (cellSide M : ℝ) ^ (-(10 : ℝ)) =
        (cellSide M : ℝ) ^ (-(8 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hL0]; norm_num
    have hb : (cellSide M : ℝ) ^ (-(8 : ℝ)) ≤ M ^ (-(3 / 200 : ℝ)) := by
      refine (density_cellSide_neg_rpow_le hM0 (s := 8) (by norm_num)).trans ?_
      refine (hmono _ ?_)
      norm_num
    have hnn : 0 ≤ (cellSide M : ℝ) ^ (-(10 : ℝ)) := Real.rpow_nonneg hL0.le _
    rw [hsq5]
    calc 8 * (20 * (cellSide M : ℝ) + 1) ^ 2 * (cellSide M : ℝ) ^ (-(10 : ℝ))
        ≤ 8 * (441 * (cellSide M : ℝ) ^ 2) * (cellSide M : ℝ) ^ (-(10 : ℝ)) := by
          gcongr; nlinarith
      _ = 3528 * ((cellSide M : ℝ) ^ 2 * (cellSide M : ℝ) ^ (-(10 : ℝ))) := by ring
      _ = 3528 * (cellSide M : ℝ) ^ (-(8 : ℝ)) := by rw [hLL]
      _ ≤ 3528 * M ^ (-(3 / 200 : ℝ)) := by gcongr
  -- term 5
  have h5 : 8000 * (cellSide M : ℝ) * ((cellSide M : ℝ) ^ (-Db)) ^ 2 ≤
      8000 * M ^ (-(3 / 200 : ℝ)) := by
    have hsq : ((cellSide M : ℝ) ^ (-Db)) ^ 2 = (cellSide M : ℝ) ^ (-(2 * Db)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; congr 1; push_cast; ring
    have hLL : (cellSide M : ℝ) * (cellSide M : ℝ) ^ (-(2 * Db)) =
        (cellSide M : ℝ) ^ (1 - 2 * Db) := by
      rw [sub_eq_add_neg, Real.rpow_add hL0, Real.rpow_one]
    have hb1 : (cellSide M : ℝ) ^ (1 - 2 * Db) ≤ (cellSide M : ℝ) ^ (-(7 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hL (by linarith)
    have hb2 : (cellSide M : ℝ) ^ (-(7 : ℝ)) ≤ M ^ (-(3 / 200 : ℝ)) := by
      refine (density_cellSide_neg_rpow_le hM0 (s := 7) (by norm_num)).trans ?_
      refine (hmono _ ?_)
      norm_num
    rw [hsq, mul_assoc, hLL]
    have := hb1.trans hb2
    linarith
  have hsum : (4 * C + 9 / c + 11534) * M ^ (-(3 / 200 : ℝ)) =
      4 * C * M ^ (-(3 / 200 : ℝ)) + 9 / c * M ^ (-(3 / 200 : ℝ)) +
        6 * M ^ (-(3 / 200 : ℝ)) + 3528 * M ^ (-(3 / 200 : ℝ)) +
        8000 * M ^ (-(3 / 200 : ℝ)) := by ring
  rw [hsum]
  linarith

/-! ### The regime of large `M` -/

/-- `L_c ≤ M` once `M^{1/5} ≥ 2`. -/
private theorem density_cellSide_le_self {M : ℝ} (hx : 2 ≤ M ^ (1 / 5 : ℝ)) (hM : 0 < M) :
    (cellSide M : ℝ) ≤ M := by
  have h1 := Nat.ceil_lt_add_one (Real.rpow_nonneg hM.le (1 / 5 : ℝ))
  have h2 : (M ^ (1 / 5 : ℝ)) ^ 5 = M := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM.le]; norm_num
  set x := M ^ (1 / 5 : ℝ) with hxdef
  have h3 : (2 : ℝ) ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ (by norm_num) hx 4
  have h4 : x ^ 5 = x * x ^ 4 := by ring
  have : x + 1 ≤ M := by rw [← h2, h4]; nlinarith
  unfold cellSide at *
  linarith

/-- `C_ν σ / d_* ≤ 1/2` once `M^{9/20} ≥ 2 C_ν`, for `σ = e^{-P}` and `d_* = M^{-1/20}`. -/
private theorem density_sigma_over_cut_le {Cν : ℝ} {M : ℝ} (hCν : 0 < Cν) (hM : 1 ≤ M)
    (h : 2 * Cν ≤ M ^ (9 / 20 : ℝ)) :
    Cν * (markProb M / totalCut M) ≤ 1 / 2 := by
  have hM0 : 0 < M := by linarith
  have hP : M ^ (1 / 2 : ℝ) ≤ transP M := by
    rw [transP_eq_rpow hM0]
    exact Real.rpow_le_rpow_of_exponent_le hM (by norm_num)
  have hP0 : 0 < M ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hM0 _
  have h1 : markProb M ≤ (M ^ (1 / 2 : ℝ))⁻¹ := by
    unfold markProb
    exact (density_exp_neg_le_inv (hP0.trans_le hP)).trans (inv_anti₀ hP0 hP)
  have h2 : (M ^ (1 / 2 : ℝ))⁻¹ / totalCut M = (M ^ (9 / 20 : ℝ))⁻¹ := by
    unfold totalCut
    rw [Real.rpow_neg hM0.le, div_inv_eq_mul, ← Real.rpow_neg hM0.le,
      ← Real.rpow_add hM0]
    norm_num
    exact Real.rpow_neg hM0.le _
  have hcut : 0 < totalCut M := Real.rpow_pos_of_pos hM0 _
  have h9 : 0 < M ^ (9 / 20 : ℝ) := Real.rpow_pos_of_pos hM0 _
  calc Cν * (markProb M / totalCut M) ≤ Cν * ((M ^ (1 / 2 : ℝ))⁻¹ / totalCut M) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 hcut.le) hCν.le
    _ = Cν * (M ^ (9 / 20 : ℝ))⁻¹ := by rw [h2]
    _ ≤ 1 / 2 := by
        rw [← div_eq_mul_inv, div_le_iff₀ h9]; linarith

/-- For large `M` the scale relations independent of the cell choice hold: `2π ≤ M`,
`L₀ ≤ L_c`, `log L_c ≤ log M`, `1 ≤ log M`, `σ ≤ A_*`, `C_ν σ / d_* ≤ 1/2` and the loss
(39.1). -/
private theorem density_ev_free (L₀ : ℕ) {Cν C_s : ℝ} (hCν : 0 < Cν) (hCs : 0 <
    C_s) {ε' : ℝ} (hε'0 : 0 < ε')
    (hε'1 : ε' ≤ 1 / 2) :
    ∃ M₁ : ℝ, ∀ M : ℝ, M₁ ≤ M →
      2 * Real.pi ≤ M ∧ L₀ ≤ cellSide M ∧ Real.log (cellSide M) ≤ Real.log M ∧
        1 ≤ Real.log M ∧ markProb M ≤ shiftCut M ∧
        Cν * (markProb M / totalCut M) ≤ 1 / 2 ∧
        C_s * (cellSide M : ℝ) ^ 2 * (Real.log M + (cellSide M : ℝ) ^ (1 / 10 : ℝ)) ≤
          ε' / 5 * transP M / Real.log M := by
  obtain ⟨Ms, hMs⟩ := scales_eventually C_s hCs (ε' / 5) (by positivity) (by linarith)
  have hev : ∀ᶠ M : ℝ in Filter.atTop, 2 * Real.pi ≤ M ∧ (L₀ : ℝ) ≤ M ^ (1 / 5 : ℝ) ∧
      2 ≤ M ^ (1 / 5 : ℝ) ∧ 1 ≤ Real.log M ∧ 2 * Cν ≤ M ^ (9 / 20 : ℝ) ∧ 1 ≤ M ∧ Ms ≤ M :=
    (Filter.eventually_ge_atTop _).and
      (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).eventually_ge_atTop (L₀ : ℝ)).and
        (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).eventually_ge_atTop 2).and
          ((Real.tendsto_log_atTop.eventually_ge_atTop 1).and
            (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 20)).eventually_ge_atTop
                (2 * Cν)).and
              ((Filter.eventually_ge_atTop (1 : ℝ)).and (Filter.eventually_ge_atTop Ms))))))
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.1 hev
  refine ⟨M₁, fun M hM => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hM₁ M hM
  have hM0 : 0 < M := by linarith
  have hs := hMs M h7
  refine ⟨h1, ?_, ?_, h4, hs.1, density_sigma_over_cut_le hCν h6 h5, hs.2.2.2.2.2.2.2.2.1⟩
  · exact_mod_cast h2.trans (density_cellSide_ge M)
  · have hLpos : (0 : ℝ) < cellSide M :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos hM0 _) (density_cellSide_ge M)
    exact Real.log_le_log hLpos (density_cellSide_le_self h3 hM0)

/-- For large `M`, `(M / 2) K_t M^{-3/200} ≤ (ε' / 4) P`: the quadratic cost of the support box
against `ε' P`, (39.4). -/
private theorem density_ev_Y {Kt ε' : ℝ} (hε'0 : 0 < ε') :
    ∃ M₂ : ℝ, ∀ M : ℝ, M₂ ≤ M →
      M / 2 * (Kt * M ^ (-(3 / 200 : ℝ))) ≤ ε' / 4 * transP M := by
  have hev : ∀ᶠ M : ℝ in Filter.atTop, 2 * Kt / ε' ≤ M ^ (3 / 200 - 5 / 10 ^ 9 : ℝ) ∧ 1 ≤ M :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 200 - 5 / 10 ^ 9)).eventually_ge_atTop
      (2 * Kt / ε')).and (Filter.eventually_ge_atTop 1)
  obtain ⟨M₂, hM₂⟩ := Filter.eventually_atTop.1 hev
  refine ⟨M₂, fun M hM => ?_⟩
  obtain ⟨h1, h2⟩ := hM₂ M hM
  have hM0 : 0 < M := by linarith
  have e1 : M / 2 * (Kt * M ^ (-(3 / 200 : ℝ))) = Kt / 2 * M ^ (197 / 200 : ℝ) := by
    have : M ^ (197 / 200 : ℝ) = M * M ^ (-(3 / 200 : ℝ)) := by
      rw [show (197 / 200 : ℝ) = 1 + -(3 / 200) by norm_num, Real.rpow_add hM0, Real.rpow_one]
    rw [this]; ring
  have e2 : transP M = M ^ (197 / 200 : ℝ) * M ^ (3 / 200 - 5 / 10 ^ 9 : ℝ) := by
    rw [transP_eq_rpow hM0, ← Real.rpow_add hM0]; norm_num
  rw [e1, e2]
  have hpos : 0 < M ^ (197 / 200 : ℝ) := Real.rpow_pos_of_pos hM0 _
  have h3 : 2 * Kt ≤ ε' * M ^ (3 / 200 - 5 / 10 ^ 9 : ℝ) := by
    rw [div_le_iff₀ hε'0] at h1
    linarith
  nlinarith [mul_le_mul_of_nonneg_left h3 hpos.le]

/-! ### The density bounds -/

/-- The conjuncts `f + f_c ≤ e^{ε'P} φ` and `|f - f_c| ≤ σ e^{ε'P} φ` at one `ε' ≤ 1/2`,
eventually in `M`, uniformly in the admitted cell choices. -/
private theorem density_two {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (κ C₀ C c D₁ D₂ Db : ℝ)
    (hC₀ : 0 ≤ C₀) (hC : 0 < C) (hc : 0 < c) (hD₁ : C₀ + 5 < D₁)
    (hD₂ : 2 * C₀ + 5 ≤ D₂) (hDb : 4 ≤ Db) {ε' : ℝ} (hε'0 : 0 < ε') (hε'1 : ε' ≤ 1 / 2) :
    ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∀ cc : CellChoice (cellSide M), CellAdmissible κ C₀ C c M cc →
      cellMarked (cellSide M) D₁ D₂ Db cc ≪ volume ∧
      cellCompleted (cellSide M) χ M D₁ D₂ Db cc ≪ volume ∧
      cellCompleted (cellSide M) χ M D₁ D₂ Db cc = volume.withDensity (fun y =>
        ENNReal.ofReal (completedDens (cellSide M) χ M D₁ D₂ Db cc y)) ∧
      ∀ᵐ y : CellCoord (cellSide M),
        markedDens (cellSide M) D₁ D₂ Db cc y + completedDens (cellSide M) χ M D₁ D₂ Db cc y ≤
          Real.exp (ε' * transP M) * gaussDens M y ∧
        |markedDens (cellSide M) D₁ D₂ Db cc y - completedDens (cellSide M) χ M D₁ D₂ Db cc y| ≤
          markProb M * Real.exp (ε' * transP M) * gaussDens M y := by
  obtain ⟨K, hK1, hK⟩ := density_bumpF_sup
  obtain ⟨K₂, hK₂0, hK₂⟩ := density_bumpF_sup₂
  obtain ⟨Cν, hCν0, hCν⟩ := density_totalShift_facts hχ
  obtain ⟨L₀, hbr⟩ := branch_bounds C₀ D₁ D₂ hC₀ hD₁ hD₂
  have hbr' : ∀ L : ℕ, L₀ ≤ L → ∀ (v₀ : punctSet L → ℝ) (E : ℝ), IsUnit (cellMat L v₀ E).det →
      resOpLe (cellMat L v₀ E)⁻¹ ((L : ℝ) ^ C₀) → ∀ (υ : ℝ) (ζ : punctSet L → ℝ),
      |υ| ≤ (L : ℝ) ^ (-D₁) →
      (∀ x, |ζ x| ≤ jitterWidth L ((L : ℝ) ^ (-D₂)) (shellResp L v₀ E) x) →
      |calRoot L (branchPot L v₀ υ ζ) E - calRoot L v₀ E| ≤ 2 * shellResp L v₀ E :=
    fun L hL v₀ E hU hres υ ζ h1 h2 => (hbr L hL v₀ E hU hres υ ζ h1 h2).2.2.2.2.1
  set Cst : ℝ := max (max (2 * K) (Cν * K₂)) 1 with hCst
  set D' : ℝ := max D₂ Db with hD'
  have hCst1 : 1 ≤ Cst := le_max_right _ _
  have hCst2 : 2 * K ≤ Cst := (le_max_left _ _).trans (le_max_left _ _)
  have hCst3 : Cν * K₂ ≤ Cst := (le_max_right _ _).trans (le_max_left _ _)
  have hD₂5 : 5 ≤ D₂ := by linarith
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK1
  have hlogC : 0 ≤ Real.log Cst := Real.log_nonneg hCst1
  have hD'0 : 0 ≤ D' := (by linarith : (0 : ℝ) ≤ D₂).trans (le_max_left _ _)
  have hCs : 0 < Real.log Cst + 521 * (Real.log K + D' + C) + 6 * C := by positivity
  obtain ⟨M₁, hM₁⟩ := density_ev_free L₀ hCν0 hCs hε'0 hε'1
  obtain ⟨M₂, hM₂⟩ := density_ev_Y (Kt := 4 * C + 9 / c + 11534) hε'0
  refine ⟨max M₁ M₂, fun M hM cc hadm => ?_⟩
  obtain ⟨h2π, hL₀, hLM, hΛ, hσA, hσd, hscale⟩ := hM₁ M ((le_max_left _ _).trans hM)
  have hM1 : 1 ≤ M := by have := Real.two_le_pi; linarith
  have hY : M / 2 * (4 * (calRoot (cellSide M) cc.v₀ cc.E ^ 2 + ∑ x, cc.v₀ x ^ 2) +
        18 * shellResp (cellSide M) cc.v₀ cc.E ^ 2 + 6 * totalCut M ^ 2 +
        8 * (20 * (cellSide M : ℝ) + 1) ^ 2 * ((cellSide M : ℝ) ^ (-(5 : ℝ))) ^ 2 +
        8000 * (cellSide M : ℝ) * ((cellSide M : ℝ) ^ (-Db)) ^ 2) ≤ ε' / 4 * transP M :=
    (mul_le_mul_of_nonneg_left (density_Ysq_le hc hDb hM1 cc hadm) (by positivity)).trans
      (hM₂ M ((le_max_right _ _).trans hM))
  exact density_core L₀ hK1 hK hK₂ hCν hCst1 hCst2 hCst3 hK₂0 hCν0 hC hc hbr'
    (by linarith) hD₂5 (by linarith) (le_max_left _ _) (le_max_right _ _) hε'0 hε'1 h2π hL₀
    hLM hΛ hσA hσd hscale cc hadm hY

/-! ### The statements for large `M` -/

/-- `P ≥ 2` for large `M`. -/
private theorem density_transP_ge_two_eventually : ∃ M₃ : ℝ, ∀ M : ℝ, M₃ ≤ M → 2 ≤ transP M := by
  have hev : ∀ᶠ M : ℝ in Filter.atTop, 2 ≤ M ^ (1 - 5 / 10 ^ 9 : ℝ) ∧ 0 < M :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 - 5 / 10 ^ 9)).eventually_ge_atTop 2).and
      (Filter.eventually_gt_atTop 0)
  obtain ⟨M₃, h⟩ := Filter.eventually_atTop.1 hev
  exact ⟨M₃, fun M hM => by rw [transP_eq_rpow (h M hM).2]; exact (h M hM).1⟩

/-- The conjunct `σ f_c ≤ φ / 2` follows from `f + f_c ≤ e^{ε' P} φ` at `ε' ≤ 1/2` and `P ≥ 2`. -/
private theorem density_third_of {P ε' φ f fc : ℝ} (hP : 2 ≤ P) (hε'1 : ε' ≤ 1 / 2) (hφ : 0 ≤ φ)
    (hf0 : 0 ≤ f) (h1 : f + fc ≤ Real.exp (ε' * P) * φ) :
    Real.exp (-P) * fc ≤ φ / 2 := by
  have hε'P : ε' * P ≤ P / 2 := by nlinarith
  have h2 : Real.exp (ε' * P) ≤ Real.exp (P / 2) := Real.exp_le_exp.2 hε'P
  have h3 : Real.exp (-P) * Real.exp (P / 2) = Real.exp (-(P / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h4 : Real.exp (-(P / 2)) ≤ 1 / 2 := by
    have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc Real.exp (-(P / 2)) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
      _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
      _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) this
      _ = 1 / 2 := by norm_num
  have hσ : 0 ≤ Real.exp (-P) := (Real.exp_pos _).le
  calc Real.exp (-P) * fc ≤ Real.exp (-P) * (f + fc) :=
        mul_le_mul_of_nonneg_left (by linarith) hσ
    _ ≤ Real.exp (-P) * (Real.exp (ε' * P) * φ) := mul_le_mul_of_nonneg_left h1 hσ
    _ ≤ Real.exp (-P) * (Real.exp (P / 2) * φ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hφ) hσ
    _ = Real.exp (-(P / 2)) * φ := by rw [← mul_assoc, h3]
    _ ≤ 1 / 2 * φ := mul_le_mul_of_nonneg_right h4 hφ
    _ = φ / 2 := by ring

/-- (37.8) and (39.4), with `|f - f_c| ≤ σ e^{o(P)} φ_M`:
uniform in the number and strengths of the root shifts. -/
theorem density_bounds {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (κ C₀ C c D₁ D₂ Db : ℝ)
    (hκ : 0 < κ) (hC₀ : 0 ≤ C₀) (hC : 0 < C) (hc : 0 < c) (hD₁ : C₀ + 5 < D₁)
    (hD₂ : 2 * C₀ + 5 ≤ D₂) (hDb : 4 ≤ Db) :
    ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∀ cc : CellChoice (cellSide M),
      CellAdmissible κ C₀ C c M cc →
      cellMarked (cellSide M) D₁ D₂ Db cc ≪ volume ∧
      cellCompleted (cellSide M) χ M D₁ D₂ Db cc ≪ volume ∧
      ∀ᵐ y : CellCoord (cellSide M),
        markedDens (cellSide M) D₁ D₂ Db cc y + completedDens (cellSide M) χ M D₁ D₂ Db cc y ≤
          Real.exp (ε * transP M) * gaussDens M y ∧
        |markedDens (cellSide M) D₁ D₂ Db cc y - completedDens (cellSide M) χ M D₁ D₂ Db cc y| ≤
          markProb M * Real.exp (ε * transP M) * gaussDens M y ∧
        markProb M * completedDens (cellSide M) χ M D₁ D₂ Db cc y ≤ gaussDens M y / 2 ∧
        markProb M * markedDens (cellSide M) D₁ D₂ Db cc y ≤
          Real.exp (-transP M + ε * transP M) * gaussDens M y := by
  have _ := hκ
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := density_two hχ κ C₀ C c D₁ D₂ Db hC₀ hC hc hD₁ hD₂ hDb
    (ε' := min ε (1 / 2)) (lt_min hε (by norm_num)) (min_le_right _ _)
  obtain ⟨M₃, hM₃⟩ := density_transP_ge_two_eventually
  refine ⟨max M₀ M₃, fun M hM cc hadm => ?_⟩
  obtain ⟨hac1, hac2, -, hae⟩ := hM₀ M ((le_max_left _ _).trans hM) cc hadm
  have hP : 2 ≤ transP M := hM₃ M ((le_max_right _ _).trans hM)
  refine ⟨hac1, hac2, ?_⟩
  filter_upwards [hae] with y hy
  obtain ⟨h1, h2⟩ := hy
  have hεε : min ε (1 / 2) ≤ ε := min_le_left _ _
  have hP0 : 0 ≤ transP M := by linarith
  have hφ : 0 ≤ gaussDens M y := density_gaussDens_nonneg' M y
  have hσ0 : 0 ≤ markProb M := (Real.exp_pos _).le
  have hmd0 : 0 ≤ markedDens (cellSide M) D₁ D₂ Db cc y := ENNReal.toReal_nonneg
  have hcd0 : 0 ≤ completedDens (cellSide M) χ M D₁ D₂ Db cc y := ENNReal.toReal_nonneg
  have hexp : Real.exp (min ε (1 / 2) * transP M) ≤ Real.exp (ε * transP M) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hεε hP0)
  refine ⟨h1.trans (mul_le_mul_of_nonneg_right hexp hφ), ?_, ?_, ?_⟩
  · refine h2.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hσ0) hφ
  · exact density_third_of hP (min_le_right _ _) hφ hmd0 h1
  · have h3 : markProb M * markedDens (cellSide M) D₁ D₂ Db cc y ≤
        markProb M * (Real.exp (min ε (1 / 2) * transP M) * gaussDens M y) :=
      (mul_le_mul_of_nonneg_left (by linarith) hσ0).trans
        (mul_le_mul_of_nonneg_left h1 hσ0)
    refine h3.trans ?_
    have h4 : markProb M * (Real.exp (min ε (1 / 2) * transP M) * gaussDens M y) =
        Real.exp (-transP M + min ε (1 / 2) * transP M) * gaussDens M y := by
      unfold markProb
      rw [Real.exp_add]; ring
    rw [h4]
    have h6 := mul_le_mul_of_nonneg_right hεε hP0
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) hφ

/-- The completion clause of Lemma 24: completing the marked branch recovers the
Gaussian product law. -/
theorem completion_recovers {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (κ C₀ C c D₁ D₂ Db : ℝ)
    (hκ : 0 < κ) (hC₀ : 0 ≤ C₀) (hC : 0 < C) (hc : 0 < c) (hD₁ : C₀ + 5 < D₁)
    (hD₂ : 2 * C₀ + 5 ≤ D₂) (hDb : 4 ≤ Db) :
    ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∀ cc : CellChoice (cellSide M), CellAdmissible κ C₀ C c M cc →
      ENNReal.ofReal (markProb M) • cellCompleted (cellSide M) χ M D₁ D₂ Db cc +
          volume.withDensity (fun y => ENNReal.ofReal (gaussDens M y -
            markProb M * completedDens (cellSide M) χ M D₁ D₂ Db cc y)) =
        volume.withDensity fun y => ENNReal.ofReal (gaussDens M y) := by
  have _ := hκ
  obtain ⟨M₀, hM₀⟩ := density_two hχ κ C₀ C c D₁ D₂ Db hC₀ hC hc hD₁ hD₂ hDb
    (ε' := 1 / 2) (by norm_num) le_rfl
  obtain ⟨M₃, hM₃⟩ := density_transP_ge_two_eventually
  refine ⟨max M₀ M₃, fun M hM cc hadm => ?_⟩
  obtain ⟨-, -, hceq, hae⟩ := hM₀ M ((le_max_left _ _).trans hM) cc hadm
  have hP : 2 ≤ transP M := hM₃ M ((le_max_right _ _).trans hM)
  have hg : Measurable fun y => ENNReal.ofReal
      (completedDens (cellSide M) χ M D₁ D₂ Db cc y) :=
    ((Measure.measurable_rnDeriv _ _).ennreal_toReal).ennreal_ofReal
  have hsm : Measurable (ENNReal.ofReal (markProb M) • fun y => ENNReal.ofReal
      (completedDens (cellSide M) χ M D₁ D₂ Db cc y)) :=
    hg.const_smul _
  rw [hceq, ← withDensity_smul _ hg, ← withDensity_add_left hsm]
  refine withDensity_congr_ae ?_
  filter_upwards [hae] with y hy
  have hφ : 0 ≤ gaussDens M y := density_gaussDens_nonneg' M y
  have hmd0 : 0 ≤ markedDens (cellSide M) D₁ D₂ Db cc y := ENNReal.toReal_nonneg
  have hcd0 : 0 ≤ completedDens (cellSide M) χ M D₁ D₂ Db cc y := ENNReal.toReal_nonneg
  have h3 : markProb M * completedDens (cellSide M) χ M D₁ D₂ Db cc y ≤ gaussDens M y / 2 :=
    density_third_of hP le_rfl hφ hmd0 hy.1
  have hσ0 : 0 ≤ markProb M := (Real.exp_pos _).le
  have hnn : 0 ≤ markProb M * completedDens (cellSide M) χ M D₁ D₂ Db cc y :=
    mul_nonneg hσ0 hcd0
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [← ENNReal.ofReal_mul hσ0, ← ENNReal.ofReal_add hnn (by linarith)]
  congr 1
  ring

end Anderson2D.Sampling
