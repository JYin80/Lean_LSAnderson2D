module

public import AndersonEdge.Removal.Start
public import AndersonEdge.Shift.LateTile
public import AndersonEdge.Shift.TwoTori

/-!
# Coupling of a mixed and a pure law of tiles

The coupling of §63.1 [ss:localize:1] and §63.3 [ss:localize:3] as one product law: every tile of
the large torus carries a sample of the mixed law, a filler of the density `L_c`, and a sample of
the pure law on the small torus. About every source the pure sample is read from the mixed one, with
the filler in the tiles with a contact of the second alternative, and from its own sample
elsewhere.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

variable {b q : ℕ} [NeZero b] [NeZero q]

/-- The absent status with a field of density `L_c`: the pure side of the coupling on the mass `p'`
(§63.1 [ss:localize:1]). -/
def Tile.fillLaw (t : Tile b q) : Measure t.Sample :=
  (Measure.dirac 0).prod (t.prior.prod ((tileGauss (b * q)).withDensity t.lateOut))

/-- The pure sample of one tile: the mixed one, or the filler when the mixed one carries a contact
of the second alternative (§63.1 [ss:localize:1]). -/
def Tile.swapLate {t : Tile b q} (x y : t.Sample) : t.Sample := if x.1 = 2 then y else x

/-- One product law of mixed samples, fillers and pure samples of the other torus, with one entry
for every tile of the torus of the mixed law (§63.4 [ss:localize:4]). -/
def coupleLaw (s : TileScale) (t : Tile b q) (ν : Measure ℝ) (m₀ m : ℕ) [NeZero m₀] [NeZero m] :
    Measure (Site m → t.Sample × t.Sample × (Site m₀ → t.Sample)) :=
  Measure.pi fun _ => (t.law s ν).prod (t.fillLaw.prod (startLaw s.pure t ν m₀))

/-- The pure sample on the torus of side `m₀` that belongs to the source `c`: it follows the mixed
sample on the tiles within `k` of the source (§63.3 [ss:localize:3]). -/
def pureNear {t : Tile b q} (k : ℕ) {m₀ m : ℕ} [NeZero m₀] [NeZero m] (c : Site m)
    (ω : Site m → t.Sample × t.Sample × (Site m₀ → t.Sample)) (d : Site m₀) : t.Sample :=
  if torusDist d 0 ≤ k then
    Tile.swapLate (ω (nearMap m₀ m 0 c d)).1 (ω (nearMap m₀ m 0 c d)).2.1
  else (ω c).2.2 d

section

variable {s : TileScale} {t : Tile b q} {ν : Measure ℝ}

omit [NeZero b] [NeZero q] in
/-- The absent density of the pure law, §63.1 [ss:localize:1]. -/
private theorem tileCouple_absent_pure (x : TileField (b * q)) :
    t.absent s.pure ν x = 1 - ENNReal.ofReal s.p * t.Fc ν x := by
  simp only [Tile.absent, TileScale.pure, ENNReal.ofReal_zero, zero_mul, add_zero]

/-- The filler completes the absent density: `p' L_c + (1 - p F_c - p' L_c) = 1 - p F_c`,
(63.2) [disp:localize:2]. -/
private theorem tileCouple_absent_add (h : t.IsTileLaw s) (hν : IsProbabilityMeasure ν)
    (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) (x : TileField (b * q)) :
    ENNReal.ofReal s.p' * t.lateOut x + t.absent s ν x = t.absent s.pure ν x := by
  have h1 := h.small
  have h2 := h.dens_nonneg
  have h3 := h.p_pos.le
  have h4 := h.late_nonneg.1
  have hle : ENNReal.ofReal s.p * t.Fc ν x + ENNReal.ofReal s.p' * t.lateOut x ≤ 1 := by
    calc _ ≤ ENNReal.ofReal s.p * ENNReal.ofReal s.Λ +
          ENNReal.ofReal s.p' * ENNReal.ofReal s.Λ' := by
          gcongr
          · exact Tile.Fc_le h hν hR x
          · exact (h.sup_late x).2
      _ = ENNReal.ofReal (s.p * s.Λ + s.p' * s.Λ') := by
          rw [ENNReal.ofReal_add (mul_nonneg h3 h2.1) (mul_nonneg h4 h2.2), ENNReal.ofReal_mul h3,
            ENNReal.ofReal_mul h4]
      _ ≤ 1 := by
          rw [ENNReal.ofReal_le_one]
          linarith
  rw [tileCouple_absent_pure, Tile.absent]
  set u := ENNReal.ofReal s.p * t.Fc ν x
  set v := ENNReal.ofReal s.p' * t.lateOut x
  have hu : u ≠ ⊤ := ((le_self_add.trans hle).trans_lt ENNReal.one_lt_top).ne
  rw [tsub_add_eq_tsub_tsub, add_comm]
  exact tsub_add_cancel_of_le (ENNReal.le_sub_of_add_le_left hu hle)

/-- The filler of a tile law is a probability law. -/
private theorem tileCouple_fill_prob (h : t.IsTileLaw s) : IsProbabilityMeasure t.fillLaw := by
  have := h.prior
  have : IsProbabilityMeasure ((tileGauss (b * q)).withDensity t.lateOut) :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, h.mass_late.2]⟩
  unfold Tile.fillLaw
  infer_instance

omit [NeZero b] [NeZero q] in
/-- The pure sample of one tile is a measurable function of the mixed one and the filler. -/
private theorem tileCouple_meas_swap :
    Measurable fun z : t.Sample × t.Sample => Tile.swapLate z.1 z.2 :=
  Measurable.ite ((measurable_fst.comp measurable_fst) (measurableSet_singleton (2 : Fin 3)))
    measurable_snd measurable_fst

/-- A branch of the mixed law with status other than `2` is not read from the filler. -/
private theorem tileCouple_keep (h : t.IsTileLaw s) {a : Fin 3} (ha : a ≠ 2)
    (μ : Measure (t.Lab × TileField (b * q))) [SFinite μ] :
    (((Measure.dirac a).prod μ).prod t.fillLaw).map (fun z => Tile.swapLate z.1 z.2) =
      (Measure.dirac a).prod μ := by
  have := tileCouple_fill_prob h
  have h1 : ∀ᵐ x ∂(Measure.dirac a).prod μ, x.1 ≠ 2 :=
    Measure.quasiMeasurePreserving_fst.ae
      ((ae_dirac_iff (measurableSet_singleton (2 : Fin 3)).compl).2 ha)
  have h2 : (fun z : t.Sample × t.Sample => Tile.swapLate z.1 z.2)
      =ᵐ[((Measure.dirac a).prod μ).prod t.fillLaw] Prod.fst :=
    (Measure.quasiMeasurePreserving_fst.ae h1).mono fun z hz => ite_eq_right hz
  rw [Measure.map_congr h2, Measure.map_fst_prod, measure_univ, one_smul]

/-- The branch of status `2` of the mixed law is replaced by the filler. -/
private theorem tileCouple_move (h : t.IsTileLaw s)
    (μ : Measure (t.Lab × TileField (b * q))) [SFinite μ] :
    (((Measure.dirac (2 : Fin 3)).prod μ).prod t.fillLaw).map (fun z => Tile.swapLate z.1 z.2) =
      μ Set.univ • t.fillLaw := by
  have := tileCouple_fill_prob h
  have h1 : ∀ᵐ x ∂(Measure.dirac (2 : Fin 3)).prod μ, x.1 = 2 :=
    Measure.quasiMeasurePreserving_fst.ae
      ((ae_dirac_iff (measurableSet_singleton (2 : Fin 3))).2 rfl)
  have h2 : (fun z : t.Sample × t.Sample => Tile.swapLate z.1 z.2)
      =ᵐ[((Measure.dirac (2 : Fin 3)).prod μ).prod t.fillLaw] Prod.snd :=
    (Measure.quasiMeasurePreserving_fst.ae h1).mono fun z hz => ite_eq_left hz
  rw [Measure.map_congr h2, Measure.map_snd_prod, ← Set.univ_prod_univ, Measure.prod_prod,
    measure_univ, one_mul]

/-- The pure sample of one tile has the pure law, and the second alternative has probability `p'`,
§63.1 [ss:localize:1]. -/
theorem swapLate_law (h : t.IsTileLaw s) (hν : IsProbabilityMeasure ν)
    (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) : IsProbabilityMeasure t.fillLaw ∧
      ((t.law s ν).prod t.fillLaw).map (fun z => Tile.swapLate z.1 z.2) = t.law s.pure ν ∧
      t.law s ν {x | x.1 = 2} = ENNReal.ofReal s.p' := by
  have := h.prior
  have : IsProbabilityMeasure (tileGauss (b * q)) := by
    unfold tileGauss
    infer_instance
  have : IsProbabilityMeasure t.present := ⟨h.mass⟩
  have : IsProbabilityMeasure ((tileGauss (b * q)).withDensity t.lateIn) :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, h.mass_late.1]⟩
  have hprob := tileCouple_fill_prob h
  have hmass : (ENNReal.ofReal s.p' •
      t.prior.prod ((tileGauss (b * q)).withDensity t.lateIn)) Set.univ = ENNReal.ofReal s.p' := by
    rw [smul_apply, measure_univ, smul_eq_mul, mul_one]
  refine ⟨hprob, ?_, ?_⟩
  · have hsw := tileCouple_meas_swap (t := t)
    -- The filler completes the absent density.
    have hfill : ENNReal.ofReal s.p' • t.fillLaw +
        (Measure.dirac 0).prod (t.prior.prod ((tileGauss (b * q)).withDensity (t.absent s ν))) =
        (Measure.dirac 0).prod
          (t.prior.prod ((tileGauss (b * q)).withDensity (t.absent s.pure ν))) := by
      have hm := h.meas_late.2
      have e : (ENNReal.ofReal s.p' • t.lateOut) + t.absent s ν = t.absent s.pure ν :=
        funext fun x => tileCouple_absent_add h hν hR x
      have e1 : ENNReal.ofReal s.p' • t.fillLaw = (Measure.dirac 0).prod (t.prior.prod
          ((tileGauss (b * q)).withDensity (ENNReal.ofReal s.p' • t.lateOut))) := by
        rw [withDensity_smul _ hm, Measure.prod_smul_right, Measure.prod_smul_right, Tile.fillLaw]
      have hm' : Measurable (ENNReal.ofReal s.p' • t.lateOut) := hm.const_smul _
      rw [e1, ← Measure.prod_add, ← Measure.prod_add, ← withDensity_add_left hm', e]
    have hp : s.pure.p = s.p := by simp only [TileScale.pure]
    have hp' : s.pure.p' = 0 := by simp only [TileScale.pure]
    unfold Tile.law
    rw [Measure.add_prod, Measure.add_prod, Measure.map_add _ _ hsw, Measure.map_add _ _ hsw,
      tileCouple_keep h (by decide), tileCouple_move h, tileCouple_keep h (by decide), hmass,
      add_assoc, hfill, hp, hp', ENNReal.ofReal_zero, zero_smul, Measure.prod_zero, add_zero]
  · have hset : {x : t.Sample | x.1 = 2} = ({2} : Set (Fin 3)) ×ˢ Set.univ := by
      ext x
      simp
    unfold Tile.law
    rw [hset, add_apply, add_apply, Measure.prod_prod, Measure.prod_prod,
      Measure.prod_prod, hmass]
    simp

/-- A pure law gives the status `2` probability zero at every tile (§63.1 [ss:localize:1]). -/
private theorem tileCouple_status_ae (h : t.IsTileLaw s) (hp : s.p' = 0)
    (hν : IsProbabilityMeasure ν) (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) (m : ℕ) [NeZero m] :
    ∀ᵐ w ∂startLaw s t ν m, ∀ c, (w c).1 ≠ 2 := by
  have := t.law_isProbability h hν hR
  have h0 : t.law s ν {x | x.1 = 2} = 0 := by
    rw [(swapLate_law h hν hR).2.2, hp, ENNReal.ofReal_zero]
  refine ae_all_iff.2 fun c => ?_
  unfold startLaw
  refine (measure_eq_zero_iff_ae_notMem
    (s := (fun w : Site m → t.Sample => w c) ⁻¹' {x : t.Sample | x.1 = 2})).1 ?_
  exact Measure.pi_eval_preimage_null (fun _ : Site m => t.law s ν) h0

omit [NeZero b] [NeZero q] in
/-- The pure sample about a source is a measurable function of the coupled samples
(§63.3 [ss:localize:3]). -/
theorem tileCouple_measurable_pureNear (k : ℕ) {m₀ m : ℕ} [NeZero m₀] [NeZero m] (c : Site m) :
    Measurable (pureNear (t := t) (m₀ := m₀) k c) := by
  refine Measurable.of_eval fun d => ?_
  unfold pureNear
  split_ifs
  · exact tileCouple_meas_swap.comp
      ((measurable_fst.comp (measurable_pi_apply _)).prodMk
        (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply _))))
  · exact (measurable_pi_apply d).comp
      (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply c)))

/-- The pure sample about the source `c` has the pure law on the small torus, §63.3
[ss:localize:3]. -/
private theorem tileCouple_map_pureNear (h : t.IsTileLaw s) (hν : IsProbabilityMeasure ν)
    (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) {m₀ m k : ℕ} [NeZero m₀] [NeZero m] (hk₀ : 2 * k < m₀)
    (hk : 2 * k < m) (c : Site m) :
    (coupleLaw s t ν m₀ m).map (pureNear k c) = startLaw s.pure t ν m₀ := by
  have hR' : ∀ᵐ y ∂ν, |y| ≤ s.pure.R := by simpa only [TileScale.pure] using hR
  have := t.law_isProbability h hν hR
  have : IsProbabilityMeasure (t.law s.pure ν) := t.law_isProbability h.pure hν hR'
  have := (swapLate_law h hν hR).1
  have : IsProbabilityMeasure (startLaw s.pure t ν m₀) := by
    unfold startLaw
    infer_instance
  set e : Site m₀ → Site m := nearMap m₀ m 0 c with he
  set B := Finset.univ.filter fun d : Site m₀ => torusDist d 0 ≤ k with hB
  have hmem : ∀ d, d ∈ B ↔ torusDist d 0 ≤ k := fun d => by
    rw [hB, Finset.mem_filter]
    exact and_iff_right (Finset.mem_univ _)
  -- The source of the small torus goes to `c`, and the map is injective within `k` of it.
  have he0 : e 0 = c := by simp [he, nearMap]
  have hB0 : (0 : Site m₀) ∈ B := (hmem 0).2 (by simp [torusDist, cyclicDist])
  have hinj : Set.InjOn e B := fun d hd d' hd' hdd => by
    have h1 := (nearMap_inv (0 : Site m₀) c hk₀ hk ((hmem d).1 hd)).2
    have h2 := (nearMap_inv (0 : Site m₀) c hk₀ hk ((hmem d').1 hd')).2
    rw [← h1, ← h2]
    exact congrArg _ hdd
  refine (Measure.pi_eq fun S hS => ?_).symm
  rw [Measure.map_apply (tileCouple_measurable_pureNear k c) (MeasurableSet.univ_pi hS)]
  -- The preimage of a box is a box over the tiles of the large torus.
  set A : Site m → Set (t.Sample × t.Sample × (Site m₀ → t.Sample)) := fun c' =>
    {z | (∀ d ∈ B, e d = c' → Tile.swapLate z.1 z.2.1 ∈ S d) ∧
      (c' = c → ∀ d ∉ B, z.2.2 d ∈ S d)} with hA
  have hpre : pureNear k c ⁻¹' Set.univ.pi S = Set.univ.pi A := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_univ_pi, hA, Set.mem_ofPred_eq]
    constructor
    · intro hω c'
      refine ⟨fun d hd hdc => ?_, fun hc d hd => ?_⟩
      · have h1 := hω d
        rw [pureNear, ite_eq_left ((hmem d).1 hd)] at h1
        rwa [← hdc]
      · have h1 := hω d
        rw [pureNear, ite_eq_right (mt (hmem d).2 hd)] at h1
        rwa [hc]
    · intro hω d
      unfold pureNear
      split_ifs with hd
      · exact (hω (e d)).1 d ((hmem d).2 hd) rfl
      · exact (hω c).2 rfl d (mt (hmem d).1 hd)
  rw [hpre]
  unfold coupleLaw
  rw [Measure.pi_pi]
  set μ := (t.law s ν).prod (t.fillLaw.prod (startLaw s.pure t ν m₀)) with hμ
  have : IsProbabilityMeasure μ := by
    rw [hμ]
    infer_instance
  have hT : ∀ d, ((t.law s ν).prod t.fillLaw) ((fun p => Tile.swapLate p.1 p.2) ⁻¹' S d) =
      t.law s.pure ν (S d) := fun d => by
    rw [← Measure.map_apply tileCouple_meas_swap (hS d), (swapLate_law h hν hR).2.1]
  set U : Set (Site m₀ → t.Sample) := Set.univ.pi fun d => if d ∈ B then Set.univ else S d with hU
  have hUm : MeasurableSet U := MeasurableSet.univ_pi fun d => by
    split_ifs
    exacts [MeasurableSet.univ, hS d]
  have hUv : startLaw s.pure t ν m₀ U = ∏ d ∈ Bᶜ, t.law s.pure ν (S d) := by
    unfold startLaw
    rw [hU, Measure.pi_pi, ← Finset.prod_subset (Finset.subset_univ Bᶜ)]
    · exact Finset.prod_congr rfl fun d hd => by rw [ite_eq_right (Finset.mem_compl.1 hd)]
    · intro d _ hd
      rw [Finset.mem_compl, not_not] at hd
      rw [ite_eq_left hd, measure_univ]
  have hmp : MeasurePreserving
      (fun z : t.Sample × t.Sample × (Site m₀ → t.Sample) => ((z.1, z.2.1), z.2.2)) μ
      (((t.law s ν).prod t.fillLaw).prod (startLaw s.pure t ν m₀)) :=
    (measurePreserving_prodAssoc _ _ _).symm MeasurableEquiv.prodAssoc
  -- A tile within `k` of the source: the swapped pair, and at `c` also the own sample.
  have hA1 : ∀ d ∈ B, μ (A (e d)) = t.law s.pure ν (S d) *
      (if d = 0 then ∏ d' ∈ Bᶜ, t.law s.pure ν (S d') else 1) := by
    intro d hd
    have hset : A (e d) = (fun z => ((z.1, z.2.1), z.2.2)) ⁻¹'
        (((fun p => Tile.swapLate p.1 p.2) ⁻¹' S d) ×ˢ (if d = 0 then U else Set.univ)) := by
      ext z
      have h0 : e d = c ↔ d = 0 :=
        ⟨fun h' => hinj hd hB0 (h'.trans he0.symm), fun h' => h' ▸ he0⟩
      have h1 : (∀ d' ∈ B, e d' = e d → Tile.swapLate z.1 z.2.1 ∈ S d') ↔
          Tile.swapLate z.1 z.2.1 ∈ S d :=
        ⟨fun h' => h' d hd rfl, fun h' d' hd' hee => by rwa [hinj hd' hd hee]⟩
      have h2 : z.2.2 ∈ U ↔ ∀ d' ∉ B, z.2.2 d' ∈ S d' := by
        rw [hU, Set.mem_univ_pi]
        refine forall_congr' fun d' => ?_
        split_ifs with hd' <;> simp [hd']
      simp only [hA, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, h0, h1]
      split_ifs with hd0
      · simp only [hd0, true_implies, h2]
      · simp only [hd0, false_implies, Set.mem_univ]
    have hUm' : MeasurableSet (if d = 0 then U else Set.univ) := by
      split_ifs
      exacts [hUm, MeasurableSet.univ]
    rw [hset, hmp.measure_preimage
      ((tileCouple_meas_swap (hS d)).prod hUm').nullMeasurableSet, Measure.prod_prod, hT]
    split_ifs
    · rw [hUv]
    · rw [measure_univ]
  have hA0 : ∀ c' ∉ B.image e, μ (A c') = 1 := fun c' hc' => by
    have hset : A c' = Set.univ := by
      refine Set.eq_univ_of_forall fun z => ⟨fun d hd hdc => ?_, fun hcc => ?_⟩
      · exact absurd (Finset.mem_image.2 ⟨d, hd, hdc⟩) hc'
      · exact absurd (Finset.mem_image.2 ⟨0, hB0, he0.trans hcc.symm⟩) hc'
    rw [hset, measure_univ]
  rw [← Finset.prod_subset (Finset.subset_univ (B.image e)) fun c' _ hc' => hA0 c' hc',
    Finset.prod_image hinj, Finset.prod_congr rfl hA1, Finset.prod_mul_distrib,
    Finset.prod_ite_eq' B 0, ite_eq_left hB0, Finset.prod_mul_prod_compl]

/-- The marginals of the product law, §63.3 [ss:localize:3]: the mixed samples have the mixed law,
and for every source the pure sample has exactly the pure law on its torus. -/
theorem coupleLaw_map (h : t.IsTileLaw s) (hν : IsProbabilityMeasure ν)
    (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) {m₀ m k : ℕ} [NeZero m₀] [NeZero m] (hk₀ : 2 * k < m₀)
    (hk : 2 * k < m) : IsProbabilityMeasure (coupleLaw s t ν m₀ m) ∧
      (coupleLaw s t ν m₀ m).map (fun ω c => (ω c).1) = startLaw s t ν m ∧
      ∀ c : Site m, (coupleLaw s t ν m₀ m).map (pureNear k c) = startLaw s.pure t ν m₀ := by
  have hR' : ∀ᵐ y ∂ν, |y| ≤ s.pure.R := by simpa only [TileScale.pure] using hR
  have := t.law_isProbability h hν hR
  have : IsProbabilityMeasure (t.law s.pure ν) := t.law_isProbability h.pure hν hR'
  have := (swapLate_law h hν hR).1
  have : IsProbabilityMeasure (startLaw s.pure t ν m₀) := by
    unfold startLaw
    infer_instance
  refine ⟨by unfold coupleLaw; infer_instance, ?_,
    fun c => tileCouple_map_pureNear h hν hR hk₀ hk c⟩
  exact (measurePreserving_pi
    (fun _ : Site m => (t.law s ν).prod (t.fillLaw.prod (startLaw s.pure t ν m₀)))
    (fun _ => t.law s ν) fun _ => measurePreserving_fst).map_eq

/-- The probability that every one of `n` disjoint sets of at most `K` tiles contains a contact of
the second alternative is at most `(K p')ⁿ`, §63.3 [ss:localize:3]. -/
theorem hit_all_le (h : t.IsTileLaw s) (hν : IsProbabilityMeasure ν) (hR : ∀ᵐ y ∂ν, |y| ≤ s.R)
    {m n K : ℕ} [NeZero m] (T : Fin n → Finset (Site m))
    (hT : Pairwise fun i j => Disjoint (T i) (T j))
    (hK : ∀ i, (T i).card ≤ K) :
    startLaw s t ν m {w | ∀ i, ∃ d ∈ T i, (w d).1 = 2} ≤ ENNReal.ofReal ((K * s.p') ^ n) := by
  have := t.law_isProbability h hν hR
  have h2 := (swapLate_law h hν hR).2.2
  have hp := h.late_nonneg.1
  -- One choice of a tile in every set.
  have hone : ∀ f ∈ Fintype.piFinset T,
      startLaw s t ν m {w | ∀ i, (w (f i)).1 = 2} = ENNReal.ofReal s.p' ^ n := by
    intro f hf
    rw [Fintype.mem_piFinset] at hf
    have hinj : Function.Injective f := fun i j hij => by
      by_contra hne
      exact Finset.disjoint_left.1 (hT hne) (hf i) (hij ▸ hf j)
    have hset : {w : Site m → t.Sample | ∀ i, (w (f i)).1 = 2} =
        Set.univ.pi fun d => if d ∈ Finset.univ.image f then {x | x.1 = 2} else Set.univ := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
      constructor
      · intro hw d
        split_ifs with hd
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hd
          exact hw i
        · exact Set.mem_univ _
      · intro hw i
        have h1 := hw (f i)
        rwa [ite_eq_left (Finset.mem_image_of_mem f (Finset.mem_univ i))] at h1
    have hfac : ∀ d, t.law s ν (if d ∈ Finset.univ.image f then {x | x.1 = 2} else Set.univ) =
        if d ∈ Finset.univ.image f then ENNReal.ofReal s.p' else 1 := fun d => by
      split_ifs
      · exact h2
      · exact measure_univ
    unfold startLaw
    rw [hset, Measure.pi_pi, Finset.prod_congr rfl fun d _ => hfac d, Finset.prod_ite_mem,
      Finset.univ_inter, Finset.prod_const, Finset.card_image_of_injective _ hinj,
      Finset.card_univ, Fintype.card_fin]
  have hsub : {w : Site m → t.Sample | ∀ i, ∃ d ∈ T i, (w d).1 = 2} ⊆
      ⋃ f ∈ Fintype.piFinset T, {w | ∀ i, (w (f i)).1 = 2} := fun w hw => by
    choose f hf hw2 using hw
    exact Set.mem_biUnion (Fintype.mem_piFinset.2 hf) hw2
  calc _ ≤ ∑ f ∈ Fintype.piFinset T, startLaw s t ν m {w | ∀ i, (w (f i)).1 = 2} :=
        (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ = (∏ i, ((T i).card : ℝ≥0∞)) * ENNReal.ofReal s.p' ^ n := by
        rw [Finset.sum_congr rfl hone, Finset.sum_const, Fintype.card_piFinset, nsmul_eq_mul,
          Nat.cast_prod]
    _ ≤ (K : ℝ≥0∞) ^ n * ENNReal.ofReal s.p' ^ n := by
        gcongr
        exact (Finset.prod_le_prod fun i _ => Nat.cast_le.2 (hK i)).trans_eq
          (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
    _ = ENNReal.ofReal ((K * s.p') ^ n) := by
        rw [← mul_pow, ENNReal.ofReal_pow (mul_nonneg (Nat.cast_nonneg _) hp),
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-! ### A pure law and the data of the second alternative -/

omit [NeZero b] [NeZero q] in
/-- The law of one tile of a pure law does not read the data of the second alternative
(§63.1 [ss:localize:1]). -/
private theorem tileCouple_law_withLate (hp : s.p' = 0) (σ' Λ' : ℝ) (rc : ℕ)
    (L₁ Lc : TileField (b * q) → ℝ≥0∞) :
    (t.withLate L₁ Lc).law (s.withLate 0 σ' Λ' rc) ν = t.law s ν := by
  have h1 : (t.withLate L₁ Lc).absent (s.withLate 0 σ' Λ' rc) ν = t.absent s ν := by
    funext x
    simp only [Tile.absent, Tile.Fc, Tile.withLate, TileScale.withLate, hp, ENNReal.ofReal_zero,
      zero_mul]
  have h2 : (t.withLate L₁ Lc).present = t.present := by
    dsimp +instances only [Tile.present, Tile.withLate]
  have h3 : (s.withLate 0 σ' Λ' rc).p = s.p := by simp only [TileScale.withLate]
  have h4 : (s.withLate 0 σ' Λ' rc).p' = 0 := by simp only [TileScale.withLate]
  unfold Tile.law
  rw [h1, h2, h3, h4, hp, ENNReal.ofReal_zero]
  simp +instances only [zero_smul, Measure.prod_zero, Tile.withLate]

omit [NeZero b] [NeZero q] in
/-- The law of the tiles of a pure law does not read the data of the second alternative. -/
private theorem tileCouple_startLaw_withLate (hp : s.p' = 0) (σ' Λ' : ℝ) (rc : ℕ)
    (L₁ Lc : TileField (b * q) → ℝ≥0∞) (m : ℕ) [NeZero m] :
    startLaw (s.withLate 0 σ' Λ' rc) (t.withLate L₁ Lc) ν m = startLaw s t ν m := by
  unfold startLaw
  rw [tileCouple_law_withLate hp]
  dsimp +instances only [Tile.withLate]

/-- The Hamiltonian on sites does not read the data of the second alternative. -/
private theorem tileCouple_ham (σ' Λ' : ℝ) (rc : ℕ) (L₁ Lc : TileField (b * q) → ℝ≥0∞) (m : ℕ)
    [NeZero m] (w : Site m → t.Sample) :
    startHam (s.withLate 0 σ' Λ' rc) (t.withLate L₁ Lc) m w = startHam s t m w := by
  simp only [startHam, TileScale.withLate]

omit [NeZero b] [NeZero q] in
/-- With no contact of the second alternative the strengths do not read its strength. -/
private theorem tileCouple_str (σ' Λ' : ℝ) (rc : ℕ) (L₁ Lc : TileField (b * q) → ℝ≥0∞) {m : ℕ}
    (w : Site m → t.Sample) (hw : ∀ c, (w c).1 ≠ 2) :
    startStr (s.withLate 0 σ' Λ' rc) (t := t.withLate L₁ Lc) w = startStr s w := by
  funext c
  simp only [startStr, TileScale.withLate, ite_eq_right (hw c)]

/-- With no contact of the second alternative the scattering matrix on units does not read the
data of that alternative. -/
private theorem tileCouple_units (σ' Λ' : ℝ) (rc : ℕ) (L₁ Lc : TileField (b * q) → ℝ≥0∞) (m : ℕ)
    [NeZero m] (w : Site m → t.Sample) (hw : ∀ c, (w c).1 ≠ 2) :
    startUnits (s.withLate 0 σ' Λ' rc) (t.withLate L₁ Lc) m w = startUnits s t m w := by
  have hE : (s.withLate 0 σ' Λ' rc).E = s.E := by simp only [TileScale.withLate]
  unfold startUnits
  rw [tileCouple_ham, tileCouple_str σ' Λ' rc L₁ Lc w hw, hE]

/-- With no contact of the second alternative the inverse with two probes does not read the data
of that alternative. -/
private theorem tileCouple_probe (σ' Λ' : ℝ) (rc : ℕ) (L₁ Lc : TileField (b * q) → ℝ≥0∞) {m : ℕ}
    [NeZero m] (x y : Site (b * m * q)) (w : Site m → t.Sample) (hw : ∀ c, (w c).1 ≠ 2) :
    startProbe (s.withLate 0 σ' Λ' rc) (t.withLate L₁ Lc) m x y w = startProbe s t m x y w := by
  have hE : (s.withLate 0 σ' Λ' rc).E = s.E := by simp only [TileScale.withLate]
  unfold startProbe
  rw [tileCouple_ham, tileCouple_str σ' Λ' rc L₁ Lc w hw, hE]

/-- A pure law does not see the densities, the strength and the density bound of the second
alternative: the time-zero energy is the same with any of them (§63.1 [ss:localize:1]). -/
theorem startEnergy_withLate (h : t.IsTileLaw s) (hp : s.p' = 0)
    (hν : IsProbabilityMeasure ν) (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) (σ' Λ' : ℝ) (rc : ℕ)
    (L₁ Lc : TileField (b * q) → ℝ≥0∞) (m : ℕ) [NeZero m] :
    startEnergy (s.withLate 0 σ' Λ' rc) (t.withLate L₁ Lc) ν m = startEnergy s t ν m := by
  have h1 : ∫ w, Anderson2D.Transmission.transEnergy
        (startUnits (s.withLate 0 σ' Λ' rc) (t.withLate L₁ Lc) m w) ∂startLaw s t ν m =
      ∫ w, Anderson2D.Transmission.transEnergy (startUnits s t m w) ∂startLaw s t ν m :=
    integral_congr_ae ((tileCouple_status_ae h hp hν hR m).mono fun w hw =>
      congrArg Anderson2D.Transmission.transEnergy (tileCouple_units σ' Λ' rc L₁ Lc m w hw))
  unfold startEnergy
  rw [tileCouple_startLaw_withLate hp]
  exact congrArg (fun I => (((b * m : ℕ) : ℝ) ^ 2)⁻¹ * I) h1

/-- The same for the mean square between two unit probes, the premise (63.1) [disp:localize:1]. -/
theorem startProbe_withLate (h : t.IsTileLaw s) (hp : s.p' = 0)
    (hν : IsProbabilityMeasure ν) (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) (σ' Λ' : ℝ) (rc : ℕ)
    (L₁ Lc : TileField (b * q) → ℝ≥0∞) {m : ℕ} [NeZero m] (x y : Site (b * m * q)) :
    ∫ w, ‖startProbe (s.withLate 0 σ' Λ' rc) (t.withLate L₁ Lc) m x y w x y‖ ^ 2
        ∂startLaw (s.withLate 0 σ' Λ' rc) (t.withLate L₁ Lc) ν m =
      ∫ w, ‖startProbe s t m x y w x y‖ ^ 2 ∂startLaw s t ν m := by
  have h1 : ∫ w, ‖startProbe (s.withLate 0 σ' Λ' rc) (t.withLate L₁ Lc) m x y w x y‖ ^ 2
      ∂startLaw s t ν m = ∫ w, ‖startProbe s t m x y w x y‖ ^ 2 ∂startLaw s t ν m :=
    integral_congr_ae ((tileCouple_status_ae h hp hν hR m).mono fun w hw =>
      congrArg (fun G : Matrix (Site (b * m * q)) (Site (b * m * q)) ℂ => ‖G x y‖ ^ 2)
        (tileCouple_probe σ' Λ' rc L₁ Lc x y w hw))
  rw [tileCouple_startLaw_withLate hp]
  exact h1

end

end AndersonEdge
