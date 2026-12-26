module

public import AndersonEdge.Screen.Caps
public import AndersonEdge.Removal.MaskedPass

/-!
# The marks and the field of a tile law

The joint law of the statuses and of the field at time zero: the Gaussian strip, an independent copy
of one marked tile, the density at one site, and the bound (51.3) [eq:P78], §51.2 [sub:screen-2].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Anderson2D.Grid
open scoped ENNReal

noncomputable section

namespace AndersonEdge.Screen

variable {b q m : ℕ} [NeZero b] [NeZero q] [NeZero m] {t : Tile b q} {s : TileScale}
  {ν : Measure ℝ}

/-! ### Products of measures -/

section Product

variable {ι α β : Type*} [Fintype ι] [MeasurableSpace α] [MeasurableSpace β]

/-- If one coordinate is unchanged by a redraw with independent data, so is the product. -/
private theorem tileSplit_pi_redraw (μ : Measure α) [IsProbabilityMeasure μ] (κ : Measure β)
    [IsProbabilityMeasure κ] (g : α × β → α) (hg : Measurable g) (h : (μ.prod κ).map g = μ) :
    ((Measure.pi fun _ : ι => μ).prod (Measure.pi fun _ : ι => κ)).map
        (fun z i => g (z.1 i, z.2 i)) = Measure.pi fun _ : ι => μ := by
  have e := (measurePreserving_arrowProdEquivProdArrow α β ι (fun _ => μ) (fun _ => κ)).map_eq
  have hm : Measurable fun z : (ι → α) × (ι → β) => fun i => g (z.1 i, z.2 i) :=
    Measurable.of_eval fun i => hg.comp
      (((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd))
  have : ∀ _ : ι, SigmaFinite ((μ.prod κ).map g) := fun _ => by rw [h]; infer_instance
  have hcomp : (fun z : (ι → α) × (ι → β) => fun i => g (z.1 i, z.2 i)) ∘
      MeasurableEquiv.arrowProdEquivProdArrow α β ι = fun x i => g (x i) := by
    funext x i
    rfl
  rw [← e, Measure.map_map hm (MeasurableEquiv.arrowProdEquivProdArrow α β ι).measurable, hcomp,
    Measure.pi_map_pi fun _ => hg.aemeasurable]
  simp only [h]

variable [DecidableEq ι]

/-- Drawing the coordinate `c` of a product measure again. -/
private theorem tileSplit_pi_update (μ : ι → Measure α) [∀ i, IsFiniteMeasure (μ i)] (c : ι)
    [IsProbabilityMeasure (μ c)] (η : Measure α) [IsFiniteMeasure η] :
    ((Measure.pi μ).prod η).map (fun z => Function.update z.1 c z.2) =
      Measure.pi (Function.update μ c η) := by
  have hfin : ∀ i, IsFiniteMeasure (Function.update μ c η i) := fun i => by
    rcases eq_or_ne i c with rfl | hi
    · rw [Function.update_self]; infer_instance
    · rw [Function.update_of_ne hi]; infer_instance
  refine (Measure.pi_eq fun B hB => ?_).symm
  rw [Measure.map_apply measurable_update' (MeasurableSet.univ_pi hB)]
  have e : (fun z : (ι → α) × α => Function.update z.1 c z.2) ⁻¹' Set.univ.pi B =
      (Set.univ.pi (Function.update B c Set.univ)) ×ˢ B c := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun i => ?_, by simpa using h c⟩
      by_cases hi : i = c
      · subst hi; simp
      · simpa [Function.update_of_ne hi] using h i
    · rintro ⟨h1, h2⟩ i
      by_cases hi : i = c
      · subst hi; simpa using h2
      · simpa [Function.update_of_ne hi] using h1 i
  have hp : ∏ i ∈ Finset.univ.erase c, μ i (Function.update B c Set.univ i) =
      ∏ i ∈ Finset.univ.erase c, Function.update μ c η i (B i) :=
    Finset.prod_congr rfl fun i hi => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi),
        Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [e, Measure.prod_prod, Measure.pi_pi,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c),
    ← Finset.mul_prod_erase Finset.univ (fun i => Function.update μ c η i (B i))
      (Finset.mem_univ c), hp]
  simp only [Function.update_self, measure_univ, one_mul]
  rw [mul_comm]

/-- A larger measure in one coordinate gives a larger product. -/
private theorem tileSplit_pi_le (μ : ι → Measure α) [∀ i, IsFiniteMeasure (μ i)] (c : ι)
    (P : Measure α) [IsProbabilityMeasure P] {η : Measure α} [IsFiniteMeasure η] (h : μ c ≤ η) :
    Measure.pi μ ≤ Measure.pi (Function.update μ c η) := by
  have hfin : ∀ i, IsFiniteMeasure (Function.update μ c P i) := fun i => by
    rcases eq_or_ne i c with rfl | hi
    · rw [Function.update_self]; infer_instance
    · rw [Function.update_of_ne hi]; infer_instance
  have : IsProbabilityMeasure (Function.update μ c P c) := by
    rw [Function.update_self]; infer_instance
  have e : ∀ (κ : Measure α) [IsFiniteMeasure κ],
      ((Measure.pi (Function.update μ c P)).prod κ).map (fun z => Function.update z.1 c z.2) =
        Measure.pi (Function.update μ c κ) := fun κ _ => by
    rw [tileSplit_pi_update (Function.update μ c P) c κ, Function.update_idem]
  have e0 := e (μ c)
  rw [Function.update_eq_self] at e0
  rw [← e0, ← e η]
  exact Measure.map_mono (Measure.prod_mono le_rfl h) measurable_update'

/-- The integral over a product, with the coordinate `c` integrated first. -/
private theorem tileSplit_lintegral_update (P : Measure α) [IsProbabilityMeasure P] (c : ι)
    {F : (ι → α) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ W, F W ∂Measure.pi (fun _ : ι => P) =
      ∫⁻ W, ∫⁻ a, F (Function.update W c a) ∂P ∂Measure.pi (fun _ : ι => P) := by
  have e := tileSplit_pi_update (fun _ : ι => P) c P
  rw [show Function.update (fun _ : ι => P) c P = fun _ => P from
    Function.update_eq_self c fun _ => P] at e
  conv_lhs => rw [← e]
  rw [lintegral_map hF measurable_update', lintegral_prod]
  exact (hF.comp measurable_update').aemeasurable

end Product

/-! ### The glued field -/

omit [NeZero m] in
/-- The glued field is measurable. -/
private theorem tileSplit_meas_glue :
    Measurable (glueField : (Site m → TileField (b * q)) → Site (b * m * q) → ℝ) :=
  Measurable.of_eval fun x => (measurable_pi_apply (tilePos b q m x)).comp
    (measurable_pi_apply (tileOf b q m x))

omit [NeZero m] in
/-- The statuses and the glued field are measurable functions of the samples of the tiles. -/
private theorem tileSplit_meas_obs :
    Measurable fun w : Site m → t.Sample => (fun c => (w c).1, glueField fun c => (w c).2.2) :=
  (Measurable.of_eval fun c => (measurable_pi_apply c).fst).prodMk
    (tileSplit_meas_glue.comp
      (Measurable.of_eval fun c => (measurable_pi_apply c).snd.snd))

/-- Independent Gaussian fields on the tiles glue to the Gaussian field on the torus. -/
private theorem tileSplit_glue_gauss :
    (Measure.pi fun _ : Site m => tileGauss (b * q)).map
        (glueField : (Site m → TileField (b * q)) → Site (b * m * q) → ℝ) =
      stdGauss (Site (b * m * q)) := by
  have : IsProbabilityMeasure (tileGauss (b * q)) := by unfold tileGauss; infer_instance
  refine (Measure.pi_eq fun B hB => ?_).symm
  rw [Measure.map_apply tileSplit_meas_glue (MeasurableSet.univ_pi hB)]
  have e : (glueField : (Site m → TileField (b * q)) → Site (b * m * q) → ℝ) ⁻¹' Set.univ.pi B =
      Set.univ.pi fun c => Set.univ.pi fun i => B (masked_Site b q m c i) := by
    ext w
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro hw c i
      have h1 := hw (masked_Site b q m c i)
      unfold glueField at h1
      rwa [masked_tileOf_site, masked_tilePos_site] at h1
    · intro hw x
      have h1 := hw (tileOf b q m x) (tilePos b q m x)
      rwa [masked_site_tile] at h1
  rw [e, Measure.pi_pi]
  simp only [tileGauss, Measure.pi_pi]
  rw [← Fintype.prod_prod_type' fun c i => gaussianReal 0 1 (B (masked_Site b q m c i))]
  refine Fintype.prod_bijective
    (fun p : Site m × (Fin (b * q) × Fin (b * q)) => masked_Site b q m p.1 p.2)
    ⟨fun p p' hp => ?_, fun x => ⟨(tileOf b q m x, tilePos b q m x), masked_site_tile x⟩⟩ _ _
    fun _ => rfl
  have hp' : masked_Site b q m p.1 p.2 = masked_Site b q m p'.1 p'.2 := hp
  refine Prod.ext ?_ ?_
  · rw [← masked_tileOf_site p.1 p.2, hp', masked_tileOf_site]
  · rw [← masked_tilePos_site p.1 p.2, hp', masked_tilePos_site]

omit [NeZero m] in
/-- The observables after the field off the cores is drawn again in every tile. -/
private theorem tileSplit_obs_strip (w : Site m → t.Sample) (Y : Site m → TileField (b * q))
    (r : ℕ) [DecidablePred (· ∈ tileSquare b q r)] :
    (fun c => (w c).1,
        glueField fun c i => if i ∈ tileSquare b q r then (w c).2.2 i else Y c i) =
      (fun c => (w c).1,
        splice (coreOf b q m r)ᶜ (glueField Y) (glueField fun c => (w c).2.2)) := by
  refine Prod.ext rfl (funext fun x => ?_)
  simp only [glueField, splice, coreOf, Set.mem_compl_iff, Set.mem_ofPred_eq]
  by_cases hx : tilePos b q m x ∈ tileSquare b q r <;> simp [hx]

omit [NeZero m] in
/-- The observables of the samples in which the tile `c` carries a mark. -/
private theorem tileSplit_obs_mark (W : Site m → t.Sample) (c : Site m)
    (w : t.Lab × TileField (b * q)) :
    (fun c' => (Function.update W c (1, w) c').1,
        glueField fun c' => (Function.update W c (1, w) c').2.2) =
      (Function.update (fun c' => (W c').1) c 1,
        putTile c w.2 (glueField fun c' => (W c').2.2)) := by
  refine Prod.ext (funext fun c' => ?_) (funext fun x => ?_)
  · rcases eq_or_ne c' c with rfl | hc
    · simp only [Function.update_self]
    · simp only [Function.update_of_ne hc]
  · simp only [glueField, putTile]
    by_cases hx : tileOf b q m x = c
    · rw [ite_eq_left hx, hx, Function.update_self]
    · rw [ite_eq_right hx, Function.update_of_ne hx]

/-- The observables after one site of the glued field is drawn again. -/
private theorem tileSplit_obs_redraw (w : Site m → t.Sample) (j : Site (b * m * q)) (y : ℝ) :
    (fun c => (w c).1, Function.update (glueField fun c => (w c).2.2) j y) =
      (fun c => (Function.update w (tileOf b q m j)
          ((w (tileOf b q m j)).1, (w (tileOf b q m j)).2.1,
            Function.update (w (tileOf b q m j)).2.2 (tilePos b q m j) y) c).1,
        glueField fun c => (Function.update w (tileOf b q m j)
          ((w (tileOf b q m j)).1, (w (tileOf b q m j)).2.1,
            Function.update (w (tileOf b q m j)).2.2 (tilePos b q m j) y) c).2.2) := by
  refine Prod.ext (funext fun c => ?_) (funext fun x => ?_)
  · rcases eq_or_ne c (tileOf b q m j) with rfl | hc
    · simp only [Function.update_self]
    · simp only [Function.update_of_ne hc]
  · simp only [glueField]
    by_cases hx : tileOf b q m x = tileOf b q m j
    · rw [hx, Function.update_self]
      by_cases hi : tilePos b q m x = tilePos b q m j
      · have hxj : x = j := by
          rw [← masked_site_tile x, hx, hi, masked_site_tile]
        rw [hxj, Function.update_self]
        dsimp only
        rw [Function.update_self]
      · have hxj : x ≠ j := fun h => hi (by rw [h])
        rw [Function.update_of_ne hxj]
        dsimp only
        rw [Function.update_of_ne hi]
        simp only [glueField, hx]
    · have hxj : x ≠ j := fun h => hx (by rw [h])
      rw [Function.update_of_ne hxj, Function.update_of_ne hx]
      simp only [glueField]

/-- A product of tile measures is unchanged when one site of the glued field is drawn again, if the
measure of the tile of the site is unchanged when that coordinate is drawn again. -/
private theorem tileSplit_glue_redraw (μ : Site m → Measure t.Sample) [∀ c, IsFiniteMeasure (μ c)]
    (P : Measure t.Sample) [IsProbabilityMeasure P] (j : Site (b * m * q))
    (h : ((μ (tileOf b q m j)).prod (gaussianReal 0 1)).map
        (fun z => (z.1.1, z.1.2.1, Function.update z.1.2.2 (tilePos b q m j) z.2)) =
      μ (tileOf b q m j)) :
    (((Measure.pi μ).map fun w => (fun c => (w c).1, glueField fun c => (w c).2.2)).prod
        (gaussianReal 0 1)).map (fun r => (r.1.1, Function.update r.1.2 j r.2)) =
      (Measure.pi μ).map fun w => (fun c => (w c).1, glueField fun c => (w c).2.2) := by
  set c := tileOf b q m j with hc
  set U : t.Sample × ℝ → t.Sample :=
    fun z => (z.1.1, z.1.2.1, Function.update z.1.2.2 (tilePos b q m j) z.2) with hU
  have mup : Measurable fun z : TileField (b * q) × ℝ =>
      Function.update z.1 (tilePos b q m j) z.2 := measurable_update'
  have mU : Measurable U :=
    measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk
      (mup.comp (measurable_fst.snd.snd.prodMk measurable_snd)))
  set V : (Site m → t.Sample) × ℝ → Site m → t.Sample :=
    fun z => Function.update z.1 c (U (z.1 c, z.2)) with hV
  have mupW : Measurable fun z : (Site m → t.Sample) × t.Sample => Function.update z.1 c z.2 :=
    measurable_update'
  have mV : Measurable V :=
    mupW.comp (measurable_fst.prodMk
      (mU.comp (((measurable_pi_apply c).comp measurable_fst).prodMk measurable_snd)))
  set Φ := fun w : Site m → t.Sample => (fun c => (w c).1, glueField fun c => (w c).2.2) with hΦ
  have mΦ : Measurable Φ := tileSplit_meas_obs
  have hfin : ∀ i, IsFiniteMeasure (Function.update μ c P i) := fun i => by
    rcases eq_or_ne i c with rfl | hi
    · rw [Function.update_self]; infer_instance
    · rw [Function.update_of_ne hi]; infer_instance
  have : IsProbabilityMeasure (Function.update μ c P c) := by
    rw [Function.update_self]; infer_instance
  -- the product, with the tile `c` drawn last
  have e : ((Measure.pi (Function.update μ c P)).prod (μ c)).map
      (fun z => Function.update z.1 c z.2) = Measure.pi μ := by
    rw [tileSplit_pi_update (Function.update μ c P) c (μ c), Function.update_idem,
      Function.update_eq_self]
  have hinv : ((Measure.pi μ).prod (gaussianReal 0 1)).map V = Measure.pi μ := by
    have hcomp : V ∘ Prod.map (fun z : (Site m → t.Sample) × t.Sample =>
          Function.update z.1 c z.2) id =
        (fun z => Function.update z.1 c z.2) ∘ Prod.map id U ∘ MeasurableEquiv.prodAssoc := by
      funext ⟨⟨W, a⟩, y⟩
      simp only [hV, Function.comp_apply, Prod.map_apply, id_eq, Function.update_self,
        Function.update_idem]
      rfl
    conv_lhs => rw [← e, ← Measure.map_id (μ := gaussianReal 0 1)]
    rw [Measure.map_prod_map _ _ mupW measurable_id,
      Measure.map_map mV (mupW.prodMap measurable_id), hcomp,
      ← Measure.map_map mupW
        ((measurable_id.prodMap mU).comp MeasurableEquiv.prodAssoc.measurable),
      ← Measure.map_map (measurable_id.prodMap mU) MeasurableEquiv.prodAssoc.measurable,
      Measure.prodAssoc_prod, ← Measure.map_prod_map _ _ measurable_id mU, Measure.map_id, h, e]
  have mupF : Measurable fun z : (Site (b * m * q) → ℝ) × ℝ => Function.update z.1 j z.2 :=
    measurable_update'
  have hT : Measurable fun r : ((Site m → Fin 3) × (Site (b * m * q) → ℝ)) × ℝ =>
      (r.1.1, Function.update r.1.2 j r.2) :=
    measurable_fst.fst.prodMk (mupF.comp (measurable_fst.snd.prodMk measurable_snd))
  have hcomp : (fun r : ((Site m → Fin 3) × (Site (b * m * q) → ℝ)) × ℝ =>
      (r.1.1, Function.update r.1.2 j r.2)) ∘ Prod.map Φ id = Φ ∘ V := by
    funext z
    exact tileSplit_obs_redraw z.1 j z.2
  conv_lhs => rw [← Measure.map_id (μ := gaussianReal 0 1)]
  rw [Measure.map_prod_map _ _ mΦ measurable_id, Measure.map_map hT (mΦ.prodMap measurable_id),
    hcomp, ← Measure.map_map mΦ mV, hinv]

/-! ### One tile -/

/-- A probability law: the Gaussian field on a square. -/
private theorem tileSplit_gauss_prob (P : ℕ) : IsProbabilityMeasure (tileGauss P) := by
  unfold tileGauss
  infer_instance

open Classical in
/-- The law of one tile is unchanged when the field off the core is drawn again. -/
private theorem tileSplit_strip_tile (h : t.IsTileLaw s) (hν : IsProbabilityMeasure ν)
    (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) :
    ((t.law s ν).prod (tileGauss (b * q))).map
        (fun z => (z.1.1, z.1.2.1,
          fun i => if i ∈ tileSquare b q s.rc then z.1.2.2 i else z.2 i)) = t.law s ν := by
  have := Tile.law_isProbability h hν hR
  have := tileSplit_gauss_prob (b * q)
  have hstrip := Tile.law_strip h hν hR
  set S := tileSquare b q s.rc with hS
  set ψ := fun w : t.Sample => (w.1, w.2.1, fun i : S => w.2.2 i) with hψ
  set φ := fun (Y : TileField (b * q)) (i : ↥Sᶜ) => Y i with hφ
  have mψ : Measurable ψ := measurable_fst.prodMk (measurable_snd.fst.prodMk
    (Measurable.of_eval fun i : S => (measurable_pi_apply i.val).comp measurable_snd.snd))
  have mφ : Measurable φ := Measurable.of_eval fun i : ↥Sᶜ => measurable_pi_apply i.val
  have hφlaw : (tileGauss (b * q)).map φ = Measure.pi fun _ : ↥Sᶜ => gaussianReal 0 1 := by
    have h1 := (measurePreserving_piEquivPiSubtypeProd
      (fun _ : Fin (b * q) × Fin (b * q) => gaussianReal 0 1) (fun i => i ∈ Sᶜ)).map_eq
    have e : φ = Prod.fst ∘ MeasurableEquiv.piEquivPiSubtypeProd
        (fun _ : Fin (b * q) × Fin (b * q) => ℝ) (fun i => i ∈ Sᶜ) := funext fun _ => rfl
    unfold tileGauss
    rw [e, ← Measure.map_map measurable_fst (MeasurableEquiv.measurable _), h1,
      Measure.map_fst_prod, measure_univ, one_smul]
  set G : (Fin 3 × t.Lab × (S → ℝ)) × (↥Sᶜ → ℝ) → t.Sample := fun z =>
    (z.1.1, z.1.2.1, fun i => if hi : i ∈ S then z.1.2.2 ⟨i, hi⟩ else z.2 ⟨i, hi⟩) with hG
  have mG : Measurable G := by
    refine measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk
      (Measurable.of_eval fun i => ?_))
    by_cases hi : i ∈ S
    · simp only [dite_eq_left hi]
      exact (measurable_pi_apply _).comp measurable_fst.snd.snd
    · simp only [dite_eq_right hi]
      exact (measurable_pi_apply _).comp measurable_snd
  have e1 : (fun z : t.Sample × TileField (b * q) =>
      (z.1.1, z.1.2.1, fun i => if i ∈ S then z.1.2.2 i else z.2 i)) = G ∘ Prod.map ψ φ := by
    funext z
    refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
    simp only [hG, hψ, hφ, Function.comp_apply]
    split_ifs <;> rfl
  have e2 : G ∘ (fun w : t.Sample => (ψ w, fun i : ↥Sᶜ => w.2.2 i)) = id := by
    funext w
    refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
    simp only [hG, hψ, Function.comp_apply, id_eq]
    split_ifs <;> rfl
  have mpair : Measurable fun w : t.Sample => (ψ w, fun i : ↥Sᶜ => w.2.2 i) :=
    mψ.prodMk (mφ.comp measurable_snd.snd)
  rw [e1, ← Measure.map_map mG (mψ.prodMap mφ), ← Measure.map_prod_map _ _ mψ mφ, hφlaw,
    ← hstrip, Measure.map_map mG mpair, e2, Measure.map_id]

/-- The three alternatives of one tile have finite mass. -/
private theorem tileSplit_finite (h : t.IsTileLaw s) :
    IsFiniteMeasure t.present ∧
      IsFiniteMeasure (t.prior.prod ((tileGauss (b * q)).withDensity t.lateIn)) ∧
      IsFiniteMeasure (t.prior.prod ((tileGauss (b * q)).withDensity (t.absent s ν))) := by
  have := tileSplit_gauss_prob (b * q)
  have := h.prior
  have : IsFiniteMeasure ((tileGauss (b * q)).withDensity t.lateIn) :=
    isFiniteMeasure_withDensity (by rw [h.mass_late.1]; exact ENNReal.one_ne_top)
  have h0 : IsFiniteMeasure ((tileGauss (b * q)).withDensity (t.absent s ν)) := by
    refine isFiniteMeasure_withDensity (ne_top_of_le_ne_top ENNReal.one_ne_top ?_)
    refine (lintegral_mono fun x => (tsub_le_self : t.absent s ν x ≤ 1)).trans ?_
    simp
  have : IsProbabilityMeasure t.present := ⟨h.mass⟩
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- The three alternatives of one tile against the reference law of label and field. -/
private theorem tileSplit_branch (h : t.IsTileLaw s) :
    ENNReal.ofReal s.p • t.present ≤
        ENNReal.ofReal (s.p * s.Λ) • t.prior.prod (tileGauss (b * q)) ∧
      ENNReal.ofReal s.p' • t.prior.prod ((tileGauss (b * q)).withDensity t.lateIn) ≤
        ENNReal.ofReal (s.p' * s.Λ') • t.prior.prod (tileGauss (b * q)) ∧
      t.prior.prod ((tileGauss (b * q)).withDensity (t.absent s ν)) ≤
        t.prior.prod (tileGauss (b * q)) := by
  have := tileSplit_gauss_prob (b * q)
  have := h.prior
  have h1 : t.present ≤ ENNReal.ofReal s.Λ • t.prior.prod (tileGauss (b * q)) :=
    (withDensity_mono (ae_of_all _ h.sup_dens)).trans_eq (withDensity_const _)
  have h2 : t.prior.prod ((tileGauss (b * q)).withDensity t.lateIn) ≤
      ENNReal.ofReal s.Λ' • t.prior.prod (tileGauss (b * q)) := by
    have h3 : (tileGauss (b * q)).withDensity t.lateIn ≤
        ENNReal.ofReal s.Λ' • tileGauss (b * q) :=
      (withDensity_mono (ae_of_all _ fun x => (h.sup_late x).1)).trans_eq (withDensity_const _)
    exact (Measure.prod_mono le_rfl h3).trans_eq (Measure.prod_smul_right _)
  have h4 : (tileGauss (b * q)).withDensity (t.absent s ν) ≤ tileGauss (b * q) :=
    (withDensity_mono (ae_of_all _ fun x => (tsub_le_self : t.absent s ν x ≤ 1))).trans_eq
      ((withDensity_const _).trans (one_smul _ _))
  refine ⟨?_, ?_, Measure.prod_mono le_rfl h4⟩
  · refine Measure.le_iff.2 fun A _ => ?_
    rw [ENNReal.ofReal_mul h.p_pos.le]
    simp only [smul_apply, smul_eq_mul, mul_assoc]
    exact mul_le_mul' le_rfl (h1 A)
  · refine Measure.le_iff.2 fun A _ => ?_
    rw [ENNReal.ofReal_mul h.late_nonneg.1]
    simp only [smul_apply, smul_eq_mul, mul_assoc]
    exact mul_le_mul' le_rfl (h2 A)

/-- The law of one tile against a reference law in which status, label and field are independent
and the field is Gaussian. -/
private theorem tileSplit_law_le (h : t.IsTileLaw s) :
    t.law s ν ≤ (ENNReal.ofReal (s.p * s.Λ) • Measure.dirac 1 +
      ENNReal.ofReal (s.p' * s.Λ') • Measure.dirac 2 + Measure.dirac (0 : Fin 3)).prod
        (t.prior.prod (tileGauss (b * q))) := by
  have := tileSplit_gauss_prob (b * q)
  have := h.prior
  obtain ⟨h1, h2, h0⟩ := tileSplit_branch (ν := ν) h
  unfold Tile.law
  rw [Measure.add_prod, Measure.add_prod, Measure.prod_smul_left, Measure.prod_smul_left]
  refine add_le_add (add_le_add ?_ ?_) (Measure.prod_mono le_rfl h0)
  · exact (Measure.prod_mono le_rfl h1).trans_eq (Measure.prod_smul_right _)
  · exact (Measure.prod_mono le_rfl h2).trans_eq (Measure.prod_smul_right _)

/-- The reference law is unchanged when one coordinate of the field is drawn again. -/
private theorem tileSplit_ref_redraw (h : t.IsTileLaw s) (κ : Measure (Fin 3)) [IsFiniteMeasure κ]
    (i : Fin (b * q) × Fin (b * q)) :
    ((κ.prod (t.prior.prod (tileGauss (b * q)))).prod (gaussianReal 0 1)).map
        (fun z => (z.1.1, z.1.2.1, Function.update z.1.2.2 i z.2)) =
      κ.prod (t.prior.prod (tileGauss (b * q))) := by
  have := tileSplit_gauss_prob (b * q)
  have := h.prior
  have h1 : ((tileGauss (b * q)).prod (gaussianReal 0 1)).map
      (fun z => Function.update z.1 i z.2) = tileGauss (b * q) := by
    have e := tileSplit_pi_update (fun _ : Fin (b * q) × Fin (b * q) => gaussianReal 0 1) i
      (gaussianReal 0 1)
    rw [show Function.update (fun _ : Fin (b * q) × Fin (b * q) => gaussianReal 0 1) i
      (gaussianReal 0 1) = fun _ => gaussianReal 0 1 from
        Function.update_eq_self i fun _ => gaussianReal 0 1] at e
    exact e
  have mu : Measurable fun z : TileField (b * q) × ℝ => Function.update z.1 i z.2 :=
    measurable_update'
  have h2 : ((t.prior.prod (tileGauss (b * q))).prod (gaussianReal 0 1)).map
      (fun z => (z.1.1, Function.update z.1.2 i z.2)) = t.prior.prod (tileGauss (b * q)) := by
    have e : (fun z : (t.Lab × TileField (b * q)) × ℝ => (z.1.1, Function.update z.1.2 i z.2)) =
        Prod.map id (fun z => Function.update z.1 i z.2) ∘ MeasurableEquiv.prodAssoc :=
      funext fun _ => rfl
    rw [e, ← Measure.map_map (measurable_id.prodMap mu) MeasurableEquiv.prodAssoc.measurable,
      Measure.prodAssoc_prod, ← Measure.map_prod_map _ _ measurable_id mu, Measure.map_id, h1]
  have mv : Measurable fun z : (t.Lab × TileField (b * q)) × ℝ =>
      (z.1.1, Function.update z.1.2 i z.2) :=
    measurable_fst.fst.prodMk (mu.comp (measurable_fst.snd.prodMk measurable_snd))
  have e : (fun z : (Fin 3 × (t.Lab × TileField (b * q))) × ℝ =>
      (z.1.1, z.1.2.1, Function.update z.1.2.2 i z.2)) =
        Prod.map (id : Fin 3 → Fin 3) (fun z : (t.Lab × TileField (b * q)) × ℝ =>
          (z.1.1, Function.update z.1.2 i z.2)) ∘ MeasurableEquiv.prodAssoc :=
    funext fun _ => rfl
  rw [e, ← Measure.map_map (measurable_id.prodMap mv) MeasurableEquiv.prodAssoc.measurable,
    Measure.prodAssoc_prod, ← Measure.map_prod_map _ _ measurable_id mv, Measure.map_id, h2]

/-- The integral of a function on presence over the law of one tile: the mass `p` is paid. -/
private theorem tileSplit_law_present (h : t.IsTileLaw s) (g : t.Sample → ℝ≥0∞)
    (hg : Measurable g) :
    ∫⁻ a, (if a.1 = 1 then g a else 0) ∂t.law s ν =
      ENNReal.ofReal s.p * ∫⁻ w, g (1, w) ∂t.present := by
  have hm : Measurable fun a : t.Sample => if a.1 = 1 then g a else 0 :=
    Measurable.ite (measurable_fst (measurableSet_singleton 1)) hg measurable_const
  have br : ∀ (x : Fin 3) (η : Measure (t.Lab × TileField (b * q))) [SFinite η],
      ∫⁻ a, (if a.1 = 1 then g a else 0) ∂(Measure.dirac x).prod η =
        ∫⁻ w, (if x = 1 then g (x, w) else 0) ∂η := fun x η _ => by
    rw [Measure.dirac_prod, lintegral_map hm measurable_prodMk_left]
  obtain ⟨_, _, _⟩ := tileSplit_finite (ν := ν) h
  unfold Tile.law
  rw [lintegral_add_measure, lintegral_add_measure, br, br, br]
  simp only [Fin.reduceEq, ↓reduceIte, lintegral_zero, add_zero, lintegral_smul_measure,
    smul_eq_mul]

/-! ### The law of marks and field -/

/-- The law of marks and field is a probability law. -/
theorem markField_prob (h : t.IsTileLaw s) (hν : IsProbabilityMeasure ν)
    (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) : IsProbabilityMeasure (markField t s ν m) := by
  have := Tile.law_isProbability h hν hR
  unfold markField
  infer_instance

/-- The field outside the cores is Gaussian and independent of the statuses and of the cores. -/
theorem markField_strip (h : t.IsTileLaw s) (hν : IsProbabilityMeasure ν)
    (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) {f : (Site m → Fin 3) × (Site (b * m * q) → ℝ) → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ r, f r ∂markField t s ν m =
      ∫⁻ r, ∫⁻ Y, f (r.1, splice (coreOf b q m s.rc)ᶜ Y r.2) ∂stdGauss (Site (b * m * q))
        ∂markField t s ν m := by
  classical
  have := Tile.law_isProbability h hν hR
  have := tileSplit_gauss_prob (b * q)
  have : IsProbabilityMeasure (stdGauss (Site (b * m * q))) := by unfold stdGauss; infer_instance
  set Φ := fun w : Site m → t.Sample => (fun c => (w c).1, glueField fun c => (w c).2.2) with hΦ
  have mΦ : Measurable Φ := tileSplit_meas_obs
  set R : t.Sample × TileField (b * q) → t.Sample := fun z =>
    (z.1.1, z.1.2.1, fun i => if i ∈ tileSquare b q s.rc then z.1.2.2 i else z.2 i) with hRdef
  have mR : Measurable R := by
    refine measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk
      (Measurable.of_eval fun i => ?_))
    by_cases hi : i ∈ tileSquare b q s.rc
    · simp only [ite_eq_left hi]
      exact (measurable_pi_apply _).comp measurable_fst.snd.snd
    · simp only [ite_eq_right hi]
      exact (measurable_pi_apply _).comp measurable_snd
  have mS : Measurable fun z : ((Site m → Fin 3) × (Site (b * m * q) → ℝ)) ×
      (Site (b * m * q) → ℝ) => (z.1.1, splice (coreOf b q m s.rc)ᶜ z.2 z.1.2) := by
    refine measurable_fst.fst.prodMk (Measurable.of_eval fun x => ?_)
    unfold splice
    by_cases hx : x ∈ (coreOf b q m s.rc)ᶜ
    · simp only [ite_eq_left hx]
      exact (measurable_pi_apply _).comp measurable_snd
    · simp only [ite_eq_right hx]
      exact (measurable_pi_apply _).comp measurable_fst.snd
  have mI : Measurable fun r : (Site m → Fin 3) × (Site (b * m * q) → ℝ) =>
      ∫⁻ Y, f (r.1, splice (coreOf b q m s.rc)ᶜ Y r.2) ∂stdGauss (Site (b * m * q)) :=
    Measurable.lintegral_prod_right'
      (f := fun z : ((Site m → Fin 3) × (Site (b * m * q) → ℝ)) × (Site (b * m * q) → ℝ) =>
        f (z.1.1, splice (coreOf b q m s.rc)ᶜ z.2 z.1.2)) (hf.comp mS)
  have mRall : Measurable fun z : (Site m → t.Sample) × (Site m → TileField (b * q)) =>
      fun c => R (z.1 c, z.2 c) :=
    Measurable.of_eval fun c => mR.comp
      (((measurable_pi_apply c).comp measurable_fst).prodMk
        ((measurable_pi_apply c).comp measurable_snd))
  have key := tileSplit_pi_redraw (ι := Site m) (t.law s ν) (tileGauss (b * q)) R mR
    (tileSplit_strip_tile h hν hR)
  unfold markField
  rw [lintegral_map hf mΦ, lintegral_map mI mΦ]
  conv_lhs => rw [← key]
  have mfR : Measurable fun z : (Site m → t.Sample) × (Site m → TileField (b * q)) =>
      f (Φ fun c => R (z.1 c, z.2 c)) := hf.comp (mΦ.comp mRall)
  have e : ∫⁻ w, f (Φ w) ∂Measure.map
        (fun (z : (Site m → t.Sample) × (Site m → TileField (b * q))) c => R (z.1 c, z.2 c))
        ((Measure.pi fun _ : Site m => t.law s ν).prod
          (Measure.pi fun _ : Site m => tileGauss (b * q))) =
      ∫⁻ z, f (Φ fun c => R (z.1 c, z.2 c)) ∂(Measure.pi fun _ : Site m => t.law s ν).prod
        (Measure.pi fun _ : Site m => tileGauss (b * q)) :=
    lintegral_map (hf.comp mΦ) mRall
  rw [e, lintegral_prod _ mfR.aemeasurable]
  refine lintegral_congr fun w => ?_
  have mY : Measurable fun Y : Site (b * m * q) → ℝ =>
      f ((Φ w).1, splice (coreOf b q m s.rc)ᶜ Y (Φ w).2) :=
    hf.comp (mS.comp (measurable_const.prodMk measurable_id))
  rw [← tileSplit_glue_gauss, lintegral_map mY tileSplit_meas_glue]
  refine lintegral_congr fun Y => ?_
  have h1 : Φ (fun c => R (w c, Y c)) =
      ((Φ w).1, splice (coreOf b q m s.rc)ᶜ (glueField Y) (Φ w).2) :=
    tileSplit_obs_strip w Y s.rc
  rw [h1]

/-- The event that the tile `c` is marked: an independent marked tile there. -/
theorem markField_present (h : t.IsTileLaw s) (hν : IsProbabilityMeasure ν)
    (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) (c : Site m)
    {f : (Site m → Fin 3) × (Site (b * m * q) → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ r, (if r.1 c = 1 then f r else 0) ∂markField t s ν m =
      ENNReal.ofReal s.p * ∫⁻ r, ∫⁻ w, f (Function.update r.1 c 1, putTile c w.2 r.2) ∂t.present
        ∂markField t s ν m := by
  have := Tile.law_isProbability h hν hR
  have : IsProbabilityMeasure t.present := ⟨h.mass⟩
  set Φ := fun w : Site m → t.Sample => (fun c => (w c).1, glueField fun c => (w c).2.2) with hΦ
  have mΦ : Measurable Φ := tileSplit_meas_obs
  have mf1 : Measurable fun r : (Site m → Fin 3) × (Site (b * m * q) → ℝ) =>
      if r.1 c = 1 then f r else 0 :=
    Measurable.ite (((measurable_pi_apply c).comp measurable_fst) (measurableSet_singleton 1))
      hf measurable_const
  have mg : Measurable fun z : ((Site m → Fin 3) × (Site (b * m * q) → ℝ)) ×
      (t.Lab × TileField (b * q)) => f (Function.update z.1.1 c 1, putTile c z.2.2 z.1.2) := by
    refine hf.comp (Measurable.prodMk ?_ (Measurable.of_eval fun x => ?_))
    · exact (measurable_of_finite fun z : Site m → Fin 3 => Function.update z c 1).comp
        measurable_fst.fst
    · unfold putTile
      by_cases hx : tileOf b q m x = c
      · simp only [ite_eq_left hx]
        exact (measurable_pi_apply _).comp measurable_snd.snd
      · simp only [ite_eq_right hx]
        exact (measurable_pi_apply _).comp measurable_fst.snd
  have mI : Measurable fun r : (Site m → Fin 3) × (Site (b * m * q) → ℝ) =>
      ∫⁻ w, f (Function.update r.1 c 1, putTile c w.2 r.2) ∂t.present :=
    Measurable.lintegral_prod_right'
      (f := fun z : ((Site m → Fin 3) × (Site (b * m * q) → ℝ)) × (t.Lab × TileField (b * q)) =>
        f (Function.update z.1.1 c 1, putTile c z.2.2 z.1.2)) mg
  have mF : Measurable fun W : Site m → t.Sample => if (W c).1 = 1 then f (Φ W) else 0 :=
    mf1.comp mΦ
  unfold markField
  rw [lintegral_map mf1 mΦ, lintegral_map mI mΦ]
  have e := tileSplit_lintegral_update (t.law s ν) c mF
  refine e.trans ?_
  have inner : ∀ W : Site m → t.Sample,
      ∫⁻ a, (if (Function.update W c a c).1 = 1 then f (Φ (Function.update W c a)) else 0)
          ∂t.law s ν =
        ENNReal.ofReal s.p * ∫⁻ w, f (Function.update (Φ W).1 c 1, putTile c w.2 (Φ W).2)
          ∂t.present := fun W => by
    simp only [Function.update_self]
    have mu : Measurable fun a : t.Sample => f (Φ (Function.update W c a)) :=
      hf.comp (mΦ.comp (measurable_update W))
    rw [tileSplit_law_present h (fun a => f (Φ (Function.update W c a))) mu]
    refine congrArg _ (lintegral_congr fun w => ?_)
    have h1 : Φ (Function.update W c (1, w)) =
        (Function.update (Φ W).1 c 1, putTile c w.2 (Φ W).2) := tileSplit_obs_mark W c w
    rw [h1]
  rw [lintegral_congr inner, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- At one site the total density of the two or three alternatives is at most `3/2`. -/
theorem markField_site (h : t.IsTileLaw s) (hν : IsProbabilityMeasure ν)
    (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) (j : Site (b * m * q)) :
    ∃ ρ : Measure ((Site m → Fin 3) × (Site (b * m * q) → ℝ)), ρ Set.univ ≤ ENNReal.ofReal (3 / 2) ∧
      markField t s ν m ≤ (ρ.prod (gaussianReal 0 1)).map
        fun r => (r.1.1, Function.update r.1.2 j r.2) := by
  have := Tile.law_isProbability h hν hR
  have := tileSplit_gauss_prob (b * q)
  have := h.prior
  set c := tileOf b q m j with hc
  set κ : Measure (Fin 3) := ENNReal.ofReal (s.p * s.Λ) • Measure.dirac 1 +
    ENNReal.ofReal (s.p' * s.Λ') • Measure.dirac 2 + Measure.dirac 0 with hκ
  have hκfin : IsFiniteMeasure κ := by
    have := Measure.smul_finite (Measure.dirac (1 : Fin 3))
      (ENNReal.ofReal_ne_top (r := s.p * s.Λ))
    have := Measure.smul_finite (Measure.dirac (2 : Fin 3))
      (ENNReal.ofReal_ne_top (r := s.p' * s.Λ'))
    rw [hκ]
    infer_instance
  set M := κ.prod (t.prior.prod (tileGauss (b * q))) with hM
  set μ := Function.update (fun _ : Site m => t.law s ν) c M with hμ
  have hfin : ∀ i, IsFiniteMeasure (μ i) := fun i => by
    rcases eq_or_ne i c with rfl | hi
    · rw [hμ, Function.update_self]; infer_instance
    · rw [hμ, Function.update_of_ne hi]; infer_instance
  refine ⟨(Measure.pi μ).map fun w => (fun c => (w c).1, glueField fun c => (w c).2.2), ?_, ?_⟩
  · rw [Measure.map_apply tileSplit_meas_obs MeasurableSet.univ, Set.preimage_univ,
      Measure.pi_univ, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c)]
    have h1 : ∏ i ∈ Finset.univ.erase c, μ i Set.univ = 1 :=
      Finset.prod_eq_one fun i hi => by
        rw [hμ, Function.update_of_ne (Finset.ne_of_mem_erase hi), measure_univ]
    have h2 : μ c Set.univ = κ Set.univ := by
      rw [hμ, Function.update_self, hM, ← Set.univ_prod_univ, Measure.prod_prod,
        measure_univ (μ := t.prior.prod (tileGauss (b * q))), mul_one]
    have h3 := h.small
    have h4 := h.dens_nonneg
    have h5 := h.p_pos.le
    have h6 := h.late_nonneg.1
    rw [h1, h2, mul_one, hκ]
    simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (mul_nonneg h5 h4.1) (mul_nonneg h6 h4.2),
      ← ENNReal.ofReal_add (add_nonneg (mul_nonneg h5 h4.1) (mul_nonneg h6 h4.2)) zero_le_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · have hred : ((μ c).prod (gaussianReal 0 1)).map
        (fun z => (z.1.1, z.1.2.1, Function.update z.1.2.2 (tilePos b q m j) z.2)) = μ c := by
      rw [hμ, Function.update_self]
      exact tileSplit_ref_redraw h κ _
    rw [tileSplit_glue_redraw μ (t.law s ν) j hred]
    unfold markField
    exact Measure.map_mono (tileSplit_pi_le (fun _ : Site m => t.law s ν) c (t.law s ν)
      (tileSplit_law_le h)) tileSplit_meas_obs

/-- (51.3) [eq:P78] for the law of marks and field, with real shifts `r` and strengths `a ≥ 0` which
are functions of the statuses. -/
theorem mark_cap (h : t.IsTileLaw s) (hν : IsProbabilityMeasure ν) (hR : ∀ᵐ y ∂ν, |y| ≤ s.R)
    (E C u : ℝ) (r a : (Site m → Fin 3) → Site (b * m * q) → ℝ) (ha : ∀ z x, 0 ≤ a z x) :
    markField t s ν m {w | ¬ HasCap E (Real.exp (C * u))
        (fun x => w.2 x / Real.sqrt s.M + r w.1 x) (a w.1)} ≤
      ENNReal.ofReal (4 * ((b * m * q : ℕ) : ℝ) ^ 2 * (Real.sqrt (Real.pi / 2) * Real.sqrt s.M) *
        (3 / 2) * Real.exp (-(C * u))) :=
  torus_cap (N := b * m * q) (Θ := Site m → Fin 3) h.M_pos (by norm_num) r a
    (fun _ => measurable_of_finite _) (fun _ => measurable_of_finite _) ha
    fun j => markField_site h hν hR j

end AndersonEdge.Screen
