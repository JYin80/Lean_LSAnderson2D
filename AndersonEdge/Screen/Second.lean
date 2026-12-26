module

public import AndersonEdge.Pins.Basic
public import AndersonEdge.Screen.TileSplit

/-!
# The two experiments

The first experiment: the law of marks and field with auxiliary pins in ring and gap. The second
one: an independent marked tile with its pins, and the same strip, §51.2 [sub:screen-2]. The maps of
ring and gap are applied first and the maps of the tile last. The tile has any number of units and
of sites per unit, and pins at a free size `κ`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Anderson2D.Grid
open scoped ENNReal

noncomputable section

namespace AndersonEdge.Screen

variable {b q m : ℕ} [NeZero b] [NeZero q] [NeZero m]

/-- The properties of a tile with pins that the screen uses, §51.2 [sub:screen-2] and §61.1
[ss:screencheck:1], at the size `κ`: the base density is at most `e^{κ^{0.85}}` jointly with the
labels, the pins of amplitude `κ^{-W}` act on it with independent uniform variables, and
(29.9) [eq:P34] holds at all pins with accuracy `acc` outside probability `exc`. -/
structure TilePins (κ acc exc Cn W : ℝ) (s : TileScale) (p : PinTile b q) : Prop where
  /-- The tile has the properties of a tile law. -/
  tile : p.toTile.IsTileLaw s
  /-- The labels have a probability law. -/
  prior : IsProbabilityMeasure p.skLaw
  /-- The label space is standard. -/
  borel : StandardBorelSpace p.Sk
  /-- The base density is measurable. -/
  meas_base : Measurable p.baseDens
  /-- The bound of the base density. -/
  base_le : ∀ w, p.baseDens w ≤ ENNReal.ofReal (Real.exp (κ ^ (0.85 : ℝ)))
  /-- The base law has mass one. -/
  base_mass : p.base Set.univ = 1
  /-- The base density depends on the core only. -/
  base_core : ∀ σ x x', (∀ i ∈ tileSquare b q s.rc, x i = x' i) →
    p.baseDens (σ, x) = p.baseDens (σ, x')
  /-- The pin maps are measurable. -/
  meas_pin : Measurable fun w : (p.J → ℝ) × (p.Sk × TileField (b * q)) => p.pinMap w.1 w.2
  /-- The law on presence is the image of the base law and of the uniform law on the whole cube. -/
  present : p.toTile.present = (p.base.prod (cubeLaw p.J)).map
    fun w => ((w.1.1, w.2), p.pinMap (fun j => p.amp * w.2 j) w.1)
  /-- The amplitude of the pins. -/
  amp_eq : p.amp = κ ^ (-W)
  /-- The number of pins. -/
  card_le : (Fintype.card p.J : ℝ) ≤ κ ^ Cn
  /-- The pins are at different sites. -/
  pos_inj : Function.Injective p.pos
  /-- They are in the core. -/
  pos_core : ∀ j, p.pos j ∈ tileSquare b q s.rc
  /-- The chart squares are in the core and do not contain the centre. -/
  region_core : p.region ⊆ tileSquare b q s.rc ∧ tileCtr b q ∉ p.region
  /-- Outside the chart squares the pin maps are translations by the shifts of the pins there. -/
  pin_off : ∀ t w, ∀ i ∉ p.region, p.pinMap t w i =
    w.2 i + Real.sqrt s.M * ∑ j, if p.pos j = i then t j else 0
  /-- (29.9) [eq:P34] at the pins, outside a small set of the base law and of the cube. -/
  compare : (p.base.prod (cubeLaw p.J)) {w | ¬ p.PinsOK s acc (fun j => p.amp * w.2 j) w.1} ≤
    ENNReal.ofReal exc

/-- The tile with pins of §§45, 46 has these properties at the size `u`. -/
theorem pinned_tilePins {P : ℕ} [NeZero P] {s : TileScale} {D' a' c' C₁ Cn W : ℝ}
    {p : PinTile P 1} (h : IsPinned s D' a' c' C₁ Cn W p) :
    TilePins s.v (Real.exp (-(a' * s.v))) (Real.exp (-(D' * s.v))) Cn W s p where
  tile := h.tile
  prior := h.prior
  borel := h.borel
  meas_base := h.meas_base
  base_le := h.base_le
  base_mass := h.base_mass
  base_core := h.base_core
  meas_pin := h.meas_pin
  present := h.present
  amp_eq := h.amp_eq
  card_le := h.card_le
  pos_inj := h.pos_inj
  pos_core := h.pos_core
  region_core := h.region_core
  pin_off := h.pin_off
  compare := h.compare

/-- The field of the second experiment before the maps of the tile: the core `w` in the tile `c`,
the strip `Y`, and the cores of `X` in the other tiles. -/
def secondBase (r : ℕ) (c : Site m) (w : TileField (b * q)) (Y X : Site (b * m * q) → ℝ) :
    Site (b * m * q) → ℝ :=
  putTile c (coreOver r c w Y) (splice (coreOf b q m r)ᶜ Y X)

/-- The field of the second experiment: the maps of the tile at the shifts `t`, after the strip `Y`
is in place. -/
def secondField (p : PinTile b q) (r : ℕ) (c : Site m) (t : p.J → ℝ)
    (w : p.Sk × TileField (b * q)) (Y X : Site (b * m * q) → ℝ) : Site (b * m * q) → ℝ :=
  putTile c (p.pinMap t (w.1, coreOver r c w.2 Y)) (splice (coreOf b q m r)ᶜ Y X)

/-- The scaled uniform variables. -/
theorem cube_box {κ : Type*} [Fintype κ] {w : ℝ} (hw : 0 < w) :
    (cubeLaw κ).map (fun t j => w * t j) = Pins.boxLaw (fun _ => -w) fun _ => w := by
  have h0 : IsProbabilityMeasure jitter := ⟨by
    rw [jitter, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul]
    norm_num
    exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top⟩
  have h1 : jitter.map (fun x => w * x) = Pins.pinLaw (-w) w := by
    have e : (fun x => w * x) ⁻¹' Set.Icc (-w) w = Set.Icc (-1) 1 := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Icc]
      constructor
      · rintro ⟨h2, h3⟩
        exact ⟨by nlinarith, by nlinarith⟩
      · rintro ⟨h2, h3⟩
        exact ⟨by nlinarith, by nlinarith⟩
    have hm : Measurable fun x : ℝ => w * x := by fun_prop
    unfold jitter Pins.pinLaw
    have h2 : (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal |w⁻¹| = (ENNReal.ofReal (w - -w))⁻¹ := by
      rw [abs_of_pos (inv_pos.2 hw), sub_neg_eq_add, ← two_mul, ENNReal.ofReal_inv_of_pos hw,
        ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
        ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
    have h3 : (volume.restrict (Set.Icc (-1) 1)).map (fun x : ℝ => w * x) =
        ENNReal.ofReal |w⁻¹| • volume.restrict (Set.Icc (-w) w) := by
      rw [← e, ← Measure.restrict_map hm measurableSet_Icc, Real.map_volume_mul_left hw.ne',
        Measure.restrict_smul]
    rw [Measure.map_smul _ hm.aemeasurable, h3, smul_smul, h2]
  unfold cubeLaw Pins.boxLaw
  rw [Measure.pi_map_pi (f := fun _ x => w * x) fun _ => Measurable.aemeasurable (by fun_prop), h1]

/-! ### Gaussian fields -/

/-- The standard Gaussian law is a probability law. -/
private theorem second_gauss_prob (ι : Type*) [Fintype ι] : IsProbabilityMeasure (stdGauss ι) := by
  unfold stdGauss
  infer_instance

/-- The Gaussian field on a square is a standard Gaussian vector. -/
private theorem second_tileGauss (P : ℕ) : tileGauss P = stdGauss (Fin P × Fin P) := by
  unfold tileGauss stdGauss
  rfl

/-- The Gaussian field on a square is a probability law. -/
private theorem second_tile_prob (P : ℕ) : IsProbabilityMeasure (tileGauss P) := by
  rw [second_tileGauss]
  exact second_gauss_prob _

/-- Coordinates taken from two independent standard Gaussian vectors, at different places, form a
standard Gaussian vector. -/
private theorem second_pick {ι κ₁ κ₂ : Type*} [Fintype ι] [Fintype κ₁] [Fintype κ₂]
    {e : ι → κ₁ ⊕ κ₂} (he : Function.Injective e) {F : (ι → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, ∫⁻ y, F (fun i => Sum.elim x y (e i)) ∂stdGauss κ₂ ∂stdGauss κ₁ =
      ∫⁻ z, F z ∂stdGauss ι := by
  have := second_gauss_prob κ₂
  have h1 : (Measure.pi fun _ : κ₁ ⊕ κ₂ => gaussianReal 0 1).map (fun w i => w (e i)) =
      Measure.pi fun _ : ι => gaussianReal 0 1 := by
    have h := (iIndepFun_pi (μ := fun _ : κ₁ ⊕ κ₂ => gaussianReal 0 1)
      (X := fun _ x => x) fun _ => aemeasurable_id).precomp he
    rw [iIndepFun_iff_map_fun_eq_pi_map fun i => (measurable_pi_apply _).aemeasurable] at h
    rw [h]
    exact congrArg Measure.pi (funext fun i =>
      (measurePreserving_eval (fun _ : κ₁ ⊕ κ₂ => gaussianReal 0 1) (e i)).map_eq)
  have h2 := measurePreserving_sumPiEquivProdPi_symm fun _ : κ₁ ⊕ κ₂ => gaussianReal 0 1
  have m1 : Measurable fun (w : κ₁ ⊕ κ₂ → ℝ) i => w (e i) := by fun_prop
  have h3 : ∀ z : (κ₁ → ℝ) × (κ₂ → ℝ), (fun i => (MeasurableEquiv.sumPiEquivProdPi
      fun _ : κ₁ ⊕ κ₂ => ℝ).symm z (e i)) = fun i => Sum.elim z.1 z.2 (e i) := fun z => by
    funext i
    rcases e i with k | k <;> rfl
  have m2 : Measurable fun z : (κ₁ → ℝ) × (κ₂ → ℝ) => F fun i => Sum.elim z.1 z.2 (e i) := by
    simp only [← h3]
    exact hF.comp (m1.comp h2.measurable)
  unfold stdGauss at this ⊢
  have mF : Measurable fun w : κ₁ ⊕ κ₂ → ℝ => F fun i => w (e i) := hF.comp m1
  rw [← h1, lintegral_map hF m1, ← h2.map_eq, lintegral_map mF h2.measurable]
  simp only [h3]
  exact (lintegral_prod _ m2.aemeasurable).symm

/-- Drawing one coordinate of a Gaussian field on a square again. -/
private theorem second_redraw {P : ℕ} (i : Fin P × Fin P) {F : TileField P → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ x, ∫⁻ y, F (Function.update x i y) ∂gaussianReal 0 1 ∂tileGauss P =
      ∫⁻ x, F x ∂tileGauss P := by
  rw [second_tileGauss]
  have he : Function.Injective fun k : Fin P × Fin P =>
      if k = i then (Sum.inr k : (Fin P × Fin P) ⊕ (Fin P × Fin P)) else Sum.inl k := by
    intro k l h
    beta_reduce at h
    split_ifs at h with h1 h2 h2
    · rw [h1, h2]
    · exact Sum.inl_injective h
  rw [← second_pick he hF]
  refine lintegral_congr fun x => ?_
  have h := measurePreserving_eval (fun _ : Fin P × Fin P => gaussianReal 0 1) i
  have mx : Measurable fun y : ℝ => F (Function.update x i y) := hF.comp (measurable_update x)
  rw [← h.map_eq, lintegral_map mx h.measurable]
  unfold stdGauss
  refine lintegral_congr fun y => congrArg F (funext fun k => ?_)
  by_cases hk : k = i
  · subst hk
    simp
  · simp [hk]

/-! ### Fields in a tile and outside it -/

omit [NeZero b] [NeZero q] [NeZero m] in
/-- The site with position `i` in the tile `c`, in the two notations. -/
private theorem second_siteOf (c : Site m) (i : Fin (b * q) × Fin (b * q)) :
    siteOf b q m c i = masked_Site b q m c i := by
  unfold siteOf masked_Site
  rfl

/-- The tile of a site given by its position. -/
private theorem second_tileOf (c : Site m) (i : Fin (b * q) × Fin (b * q)) :
    tileOf b q m (siteOf b q m c i) = c := by
  rw [second_siteOf, masked_tileOf_site]

/-- The position of a site given by its position. -/
private theorem second_tilePos (c : Site m) (i : Fin (b * q) × Fin (b * q)) :
    tilePos b q m (siteOf b q m c i) = i := by
  rw [second_siteOf, masked_tilePos_site]

/-- A site of the tile `c` is the site with its position in that tile. -/
private theorem second_site_tile {c : Site m} {x : Site (b * m * q)} (h : tileOf b q m x = c) :
    siteOf b q m c (tilePos b q m x) = x := by
  rw [second_siteOf, ← h, masked_site_tile]

/-- A site is determined by its position in the tile `c`. -/
private theorem second_pos_inj {c : Site m} {x y : Site (b * m * q)} (hx : tileOf b q m x = c)
    (hy : tileOf b q m y = c) (h : tilePos b q m x = tilePos b q m y) : x = y := by
  rw [← second_site_tile hx, h, second_site_tile hy]

open Classical in
/-- The field `x` in the core of radius `r` and `y` on the rest of the tile. -/
def second_mix (b q r : ℕ) [NeZero b] [NeZero q] (x y : TileField (b * q)) :
    TileField (b * q) := fun i => if i ∈ tileSquare b q r then x i else y i

omit [NeZero m] in
/-- A field put into a tile is measurable. -/
@[fun_prop]
private theorem second_meas_put {α : Type*} [MeasurableSpace α] (c : Site m)
    {f : α → TileField (b * q)} {g : α → Site (b * m * q) → ℝ} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun a => putTile c (f a) (g a) := by
  refine Measurable.of_eval fun x => ?_
  unfold putTile
  split_ifs <;> fun_prop

omit [NeZero m] in
/-- A field with the core replaced is measurable. -/
@[fun_prop]
private theorem second_meas_over {α : Type*} [MeasurableSpace α] (r : ℕ) (c : Site m)
    {f : α → TileField (b * q)} {g : α → Site (b * m * q) → ℝ} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun a => coreOver r c (f a) (g a) := by
  refine Measurable.of_eval fun x => ?_
  unfold coreOver
  split_ifs <;> fun_prop

/-- A field with the core replaced is measurable. -/
@[fun_prop]
private theorem second_meas_mix {α : Type*} [MeasurableSpace α] (r : ℕ)
    {f g : α → TileField (b * q)} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a => second_mix b q r (f a) (g a) := by
  refine Measurable.of_eval fun x => ?_
  unfold second_mix
  split_ifs <;> fun_prop

/-- A field changed on a set of sites is measurable. -/
@[fun_prop]
private theorem second_meas_splice {α : Type*} [MeasurableSpace α] {N : ℕ} (A : Set (Site N))
    {f g : α → Site N → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a => splice A (f a) (g a) := by
  refine Measurable.of_eval fun x => ?_
  unfold splice
  split_ifs <;> fun_prop

/-- A field with one site changed is measurable. -/
@[fun_prop]
private theorem second_meas_update {α ι : Type*} [MeasurableSpace α] [DecidableEq ι] (j : ι)
    {f : α → ι → ℝ} {g : α → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a => Function.update (f a) j (g a) := by
  have h : Measurable fun z : (ι → ℝ) × ℝ => Function.update z.1 j z.2 := measurable_update'
  exact h.comp (hf.prodMk hg)

/-- The field `y` in the tile `c` gives the rest of the tile. -/
private theorem second_over_put (r : ℕ) (c : Site m) (x y : TileField (b * q))
    (Y : Site (b * m * q) → ℝ) : coreOver r c x (putTile c y Y) = second_mix b q r x y := by
  funext i
  unfold coreOver second_mix putTile
  rw [second_tileOf, second_tilePos, ite_eq_left rfl]

omit [NeZero m] in
/-- The strip of the tile `c` is not seen when a field is put into this tile. -/
private theorem second_put_splice (A : Set (Site (b * m * q))) (c : Site m)
    (x y : TileField (b * q)) (Y X : Site (b * m * q) → ℝ) :
    putTile c x (splice A (putTile c y Y) X) = putTile c x (splice A Y X) := by
  funext i
  unfold putTile splice
  by_cases h : tileOf b q m i = c
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]
    dsimp only
    rw [ite_eq_right h]

/-- One site drawn again inside the tile `c`. -/
private theorem second_update_in {c : Site m} {j : Site (b * m * q)} (h : tileOf b q m j = c)
    (x : TileField (b * q)) (X : Site (b * m * q) → ℝ) (y : ℝ) :
    Function.update (putTile c x X) j y =
      putTile c (Function.update x (tilePos b q m j) y) X := by
  funext i
  unfold putTile
  by_cases hi : i = j
  · rw [hi, Function.update_self, ite_eq_left h, Function.update_self]
  · rw [Function.update_of_ne hi]
    by_cases hc : tileOf b q m i = c
    · rw [ite_eq_left hc, ite_eq_left hc,
        Function.update_of_ne fun h' => hi (second_pos_inj hc h h')]
    · rw [ite_eq_right hc, ite_eq_right hc]

omit [NeZero m] in
/-- One site drawn again outside the tile `c`. -/
private theorem second_update_out {c : Site m} {j : Site (b * m * q)} (h : tileOf b q m j ≠ c)
    (x : TileField (b * q)) (X : Site (b * m * q) → ℝ) (y : ℝ) :
    Function.update (putTile c x X) j y = putTile c x (Function.update X j y) := by
  funext i
  unfold putTile
  by_cases hi : i = j
  · rw [hi, Function.update_self, ite_eq_right h, Function.update_self]
  · rw [Function.update_of_ne hi, Function.update_of_ne hi]

/-- The Gaussian field in the tile `c` is independent of the field in the other tiles. -/
private theorem second_split (c : Site m) {F : (Site (b * m * q) → ℝ) → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ Y, F Y ∂stdGauss (Site (b * m * q)) =
      ∫⁻ Y, ∫⁻ y, F (putTile c y Y) ∂tileGauss (b * q) ∂stdGauss (Site (b * m * q)) := by
  have := second_gauss_prob (Site (b * m * q))
  have := second_tile_prob (b * q)
  have he : Function.Injective fun x : Site (b * m * q) =>
      if tileOf b q m x = c then
        (Sum.inr (tilePos b q m x) : Site (b * m * q) ⊕ (Fin (b * q) × Fin (b * q)))
      else Sum.inl x := by
    intro x y h
    beta_reduce at h
    split_ifs at h with h1 h2 h2
    · exact second_pos_inj h1 h2 (Sum.inr_injective h)
    · exact Sum.inl_injective h
  rw [← second_pick he hF, second_tileGauss]
  refine lintegral_congr fun Y => lintegral_congr fun y => congrArg F (funext fun x => ?_)
  unfold putTile
  split_ifs <;> rfl

/-- The Gaussian field on a tile with the field off the core drawn again. -/
private theorem second_mix_gauss (r : ℕ) {F : TileField (b * q) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, ∫⁻ y, F (second_mix b q r x y) ∂tileGauss (b * q) ∂tileGauss (b * q) =
      ∫⁻ x, F x ∂tileGauss (b * q) := by
  classical
  have he : Function.Injective fun i : Fin (b * q) × Fin (b * q) =>
      if i ∈ tileSquare b q r then
        (Sum.inl i : (Fin (b * q) × Fin (b * q)) ⊕ (Fin (b * q) × Fin (b * q)))
      else Sum.inr i := by
    intro k l h
    beta_reduce at h
    split_ifs at h with h1 h2 h2
    · exact Sum.inl_injective h
    · exact Sum.inr_injective h
  rw [second_tileGauss, ← second_pick he hF]
  refine lintegral_congr fun x => lintegral_congr fun y => congrArg F (funext fun i => ?_)
  unfold second_mix
  split_ifs <;> rfl

/-- The uniform variables have modulus at most one. -/
private theorem second_cube_le (κ : Type) [Fintype κ] : ∀ᵐ t ∂cubeLaw κ, ∀ j, |t j| ≤ 1 := by
  have : IsProbabilityMeasure jitter := ⟨by
    rw [jitter, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul]
    norm_num
    exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top⟩
  have h : ∀ᵐ x ∂jitter, |x| ≤ 1 := by
    refine Measure.ae_smul_measure ?_ _
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact abs_le.2 hx
  exact ae_all_iff.2 fun j => (Measure.tendsto_eval_ae_ae (μ := fun _ : κ => jitter)).eventually h

/-- Two measures are ordered if the integrals of the nonnegative measurable functions are. -/
private theorem second_le {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    (h : ∀ F : α → ℝ≥0∞, Measurable F → ∫⁻ x, F x ∂μ ≤ ∫⁻ x, F x ∂ν) : μ ≤ ν := by
  refine Measure.le_iff.2 fun A hA => ?_
  have := h (A.indicator 1) (measurable_one.indicator hA)
  rwa [lintegral_indicator_one hA, lintegral_indicator_one hA] at this

/-! ### Laws with a Gaussian strip -/

section Strip

variable {s : TileScale} {κ acc exc Cn W : ℝ} {p : PinTile b q} {ν : Measure ℝ} {I : Type}
  [Fintype I] {M E w ε δ : ℝ} {mid : I → Finset (Site (b * m * q))} {S : PinSys (b * m * q) I}

/-- The base law of a tile with pins as an integral over the prior and the Gaussian field. -/
private theorem second_base_lintegral (h : TilePins κ acc exc Cn W s p)
    {F : p.Sk × TileField (b * q) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x ∂p.base =
      ∫⁻ σ, ∫⁻ x, p.baseDens (σ, x) * F (σ, x) ∂tileGauss (b * q) ∂p.skLaw := by
  have := second_tile_prob (b * q)
  have := h.meas_base
  unfold PinTile.base
  rw [lintegral_withDensity_eq_lintegral_mul _ h.meas_base hF]
  simp only [Pi.mul_apply]
  exact lintegral_prod _ (by fun_prop)

/-- The base law of the tile is unchanged when the field off the core is drawn again. -/
private theorem second_mix_base (h : TilePins κ acc exc Cn W s p)
    {F : p.Sk × TileField (b * q) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, ∫⁻ y, F (x.1, second_mix b q s.rc x.2 y) ∂tileGauss (b * q) ∂p.base =
      ∫⁻ x, F x ∂p.base := by
  have := second_tile_prob (b * q)
  have hd := h.meas_base
  have m1 : Measurable fun x : p.Sk × TileField (b * q) =>
      ∫⁻ y, F (x.1, second_mix b q s.rc x.2 y) ∂tileGauss (b * q) :=
    Measurable.lintegral_prod_right'
      (f := fun z : (p.Sk × TileField (b * q)) × TileField (b * q) =>
        F (z.1.1, second_mix b q s.rc z.1.2 z.2)) (by fun_prop)
  rw [second_base_lintegral h m1, second_base_lintegral h hF]
  refine lintegral_congr fun σ => ?_
  rw [← second_mix_gauss s.rc (F := fun x => p.baseDens (σ, x) * F (σ, x)) (by fun_prop)]
  refine lintegral_congr fun x => ?_
  rw [← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr fun y => ?_
  rw [h.base_core σ x (second_mix b q s.rc x y) fun i hi => (ite_eq_left hi).symm]

/-- The base law of the tile is at most `e^{κ^{17/20}}` times the law of independent labels and
Gaussian field. -/
private theorem second_base_le (h : TilePins κ acc exc Cn W s p) :
    p.base ≤ ENNReal.ofReal (Real.exp (κ ^ (0.85 : ℝ))) • p.skLaw.prod (tileGauss (b * q)) :=
  (withDensity_mono (ae_of_all _ h.base_le)).trans_eq (withDensity_const _)

/-- The law of the auxiliary pins before the shifts is at most the law of independent labels and
Gaussian field. -/
private theorem second_aux_le (hS : IsAux M E w ε δ mid S) :
    S.base ≤ S.lab.prod (stdGauss (Site (b * m * q))) :=
  (withDensity_mono (ae_of_all _ hS.dens_le)).trans_eq
    ((withDensity_const _).trans (one_smul _ _))

/-- The law of the auxiliary pins before the shifts is finite. -/
private theorem second_aux_finite (hS : IsAux M E w ε δ mid S) : IsFiniteMeasure S.base := by
  have := hS.prob
  have := second_gauss_prob (Site (b * m * q))
  exact isFiniteMeasure_of_le _ (second_aux_le hS)

/-- The upper bound of the output law for the integral of a function. -/
private theorem second_aux_upper (hS : IsAux M E w ε δ mid S) {y : I → ℝ} (hy : ∀ j, |y j| ≤ w)
    {F : (Site (b * m * q) → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F (S.map y z) ∂S.base ≤ 2 * ∫⁻ Y, F Y ∂stdGauss (Site (b * m * q)) := by
  have hm : Measurable (S.map y) := hS.meas_map.comp (measurable_prodMk_left (x := y))
  rw [← lintegral_map hF hm]
  refine (lintegral_mono' (hS.upper y hy) le_rfl).trans_eq ?_
  rw [lintegral_smul_measure, smul_eq_mul]

/-- The field in the tile `c` after a map `T`, with a Gaussian strip: the strip of the tile is drawn
with the field of the tile, and the strip of the other tiles is independent of it. -/
private theorem second_strip_split (r : ℕ) (c : Site m) (x : TileField (b * q))
    (X : Site (b * m * q) → ℝ) {F : (Site (b * m * q) → ℝ) → ℝ≥0∞} (hF : Measurable F)
    {T : TileField (b * q) → TileField (b * q)} (hT : Measurable T) (A : Set (Site (b * m * q))) :
    ∫⁻ Y, F (putTile c (T (coreOver r c x Y)) (splice A Y X)) ∂stdGauss (Site (b * m * q)) =
      ∫⁻ Y, ∫⁻ y, F (putTile c (T (second_mix b q r x y)) (splice A Y X))
        ∂tileGauss (b * q) ∂stdGauss (Site (b * m * q)) := by
  rw [second_split c (by fun_prop)]
  simp only [second_over_put, second_put_splice]

/-- The field before the maps for a Gaussian core and strip: a Gaussian field in the tile `c`, and
the Gaussian strip in the other tiles. -/
private theorem second_core (r : ℕ) (c : Site m) (X : Site (b * m * q) → ℝ)
    {F : (Site (b * m * q) → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ e, F (secondBase r c e.1 e.2 X) ∂(tileGauss (b * q)).prod (stdGauss (Site (b * m * q))) =
      ∫⁻ Y, ∫⁻ x, F (putTile c x (splice (coreOf b q m r)ᶜ Y X)) ∂tileGauss (b * q)
        ∂stdGauss (Site (b * m * q)) := by
  have := second_tile_prob (b * q)
  have := second_gauss_prob (Site (b * m * q))
  unfold secondBase
  rw [lintegral_prod _ (by fun_prop)]
  simp only [second_strip_split r c _ X hF (T := fun x => x) measurable_id]
  rw [lintegral_lintegral_swap (by fun_prop)]
  exact lintegral_congr fun Y => second_mix_gauss r
    (F := fun x => F (putTile c x (splice (coreOf b q m r)ᶜ Y X))) (by fun_prop)

/-- The order of integration for two pairs of independent variables. -/
private theorem second_comm {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] (α : Measure A) (β : Measure B) (γ : Measure C)
    (η : Measure D) [SFinite α] [SFinite β] [SFinite γ] [SFinite η]
    {F : (A × B) × (C × D) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ d, F d ∂(α.prod β).prod (γ.prod η) =
      ∫⁻ θ, ∫⁻ e, F ((θ.1, e.1), (θ.2, e.2)) ∂β.prod η ∂α.prod γ := by
  rw [lintegral_prod _ hF.aemeasurable, lintegral_prod _ (by fun_prop),
    lintegral_prod _ (by fun_prop)]
  refine lintegral_congr fun a => ?_
  have h1 : ∀ x : B, ∫⁻ y, F ((a, x), y) ∂γ.prod η = ∫⁻ c, ∫⁻ d, F ((a, x), (c, d)) ∂η ∂γ :=
    fun x => lintegral_prod _ (by fun_prop)
  have h2 : ∀ c : C, ∫⁻ e, F ((a, e.1), (c, e.2)) ∂β.prod η =
      ∫⁻ x, ∫⁻ d, F ((a, x), (c, d)) ∂η ∂β := fun c => lintegral_prod _ (by fun_prop)
  simp only [h1, h2]
  exact lintegral_lintegral_swap (by fun_prop)

end Strip

/-! ### The two experiments -/

/-- The first experiment, §51.2 [sub:screen-2]: the law of marks and field against the law with
auxiliary pins in the strip. -/
theorem first_lower {t : Tile b q} {s : TileScale} {ν : Measure ℝ} (h : t.IsTileLaw s)
    (hν : IsProbabilityMeasure ν) (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) {κ : Type} [Fintype κ]
    {M E w ε δ : ℝ} {mid : κ → Finset (Site (b * m * q))} {S : PinSys (b * m * q) κ}
    (hS : IsAux M E w ε δ mid S) {f : (Site m → Fin 3) × (Site (b * m * q) → ℝ) → ℝ≥0∞}
    (hf : Measurable f) {B : ℝ≥0∞} (hB : ∀ r, f r ≤ B) :
    ∫⁻ r, f r ∂markField t s ν m ≤
      2 * ∫⁻ r, ∫⁻ y, ∫⁻ x, f (r.1, splice (coreOf b q m s.rc)ᶜ (S.map (fun j => w * y j) x) r.2)
        ∂S.base ∂cubeLaw κ ∂markField t s ν m + B * ENNReal.ofReal δ := by
  have := markField_prob (m := m) h hν hR
  rw [markField_strip h hν hR hf]
  refine (lintegral_mono fun r : (Site m → Fin 3) × (Site (b * m * q) → ℝ) => hS.lower
    (fun Y => f (r.1, splice (coreOf b q m s.rc)ᶜ Y r.2)) (by fun_prop) B fun Y => hB _).trans_eq ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
    lintegral_const, measure_univ, mul_one]

section Pinned

variable {s : TileScale} {κ acc exc Cn W : ℝ} {p : PinTile b q} {ν : Measure ℝ} {I : Type}
  [Fintype I] {M E w ε δ : ℝ} {mid : I → Finset (Site (b * m * q))} {S : PinSys (b * m * q) I}

/-- The base law of the tile with the strip taken from the auxiliary pins: at most twice the base
law, jointly with the labels. -/
theorem base_strip (h : TilePins κ acc exc Cn W s p) (hS : IsAux M E w ε δ mid S) (c : Site m)
    {y : I → ℝ} (hy : ∀ j, |y j| ≤ w) {f : p.Sk × TileField (b * q) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, ∫⁻ z, f (x.1, coreOver s.rc c x.2 (S.map y z)) ∂S.base ∂p.base ≤
      2 * ∫⁻ x, f x ∂p.base := by
  have := second_tile_prob (b * q)
  have := second_gauss_prob (Site (b * m * q))
  calc ∫⁻ x, ∫⁻ z, f (x.1, coreOver s.rc c x.2 (S.map y z)) ∂S.base ∂p.base
      ≤ ∫⁻ x, 2 * ∫⁻ y, f (x.1, second_mix b q s.rc x.2 y) ∂tileGauss (b * q) ∂p.base := by
        refine lintegral_mono fun x => ?_
        refine (second_aux_upper hS hy (F := fun Y => f (x.1, coreOver s.rc c x.2 Y))
          (by fun_prop)).trans_eq ?_
        rw [second_split c (by fun_prop)]
        simp only [second_over_put, lintegral_const, measure_univ, mul_one]
    _ = 2 * ∫⁻ x, f x ∂p.base := by
        rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, second_mix_base h hf]

/-- The second experiment, §51.2 [sub:screen-2]: its output law is at most `2/p` times the law of
marks and field on the event that the tile `c` is marked. -/
theorem second_upper (h : TilePins κ acc exc Cn W s p) (hν : IsProbabilityMeasure ν)
    (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) (hS : IsAux M E w ε δ mid S) (hw : 0 ≤ w) (c : Site m)
    {f : (Site m → Fin 3) × (Site (b * m * q) → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ENNReal.ofReal s.p * ∫⁻ r, ∫⁻ x, ∫⁻ y, ∫⁻ z, f (Function.update r.1 c 1,
        secondField p s.rc c (fun j => p.amp * x.2 j) x.1 (S.map (fun j => w * y j) z) r.2)
          ∂S.base ∂cubeLaw I ∂p.base.prod (cubeLaw p.J) ∂markField p.toTile s ν m ≤
      2 * ∫⁻ r, (if r.1 c = 1 then f r else 0) ∂markField p.toTile s ν m := by
  have := hS.prob
  have := h.prior
  have := second_tile_prob (b * q)
  have := second_gauss_prob (Site (b * m * q))
  have := markField_prob (m := m) h.tile hν hR
  have := second_aux_finite hS
  have : IsProbabilityMeasure p.base := ⟨h.base_mass⟩
  have hpin := h.meas_pin
  have hupd : Measurable fun z : Site m → Fin 3 => Function.update z c 1 := measurable_of_finite _
  set A := (coreOf b q m s.rc)ᶜ with hA
  set g : (Site m → Fin 3) × (Site (b * m * q) → ℝ) → ℝ≥0∞ := fun r =>
    ∫⁻ x, f (Function.update r.1 c 1, putTile c (p.pinMap (fun j => p.amp * x.2 j) x.1) r.2)
      ∂p.base.prod (cubeLaw p.J) with hg
  have mpin : Measurable fun x : (p.Sk × TileField (b * q)) × (p.J → ℝ) =>
      p.pinMap (fun j => p.amp * x.2 j) x.1 :=
    hpin.comp (Measurable.prodMk (by fun_prop) measurable_fst)
  have mg : Measurable g := by
    refine Measurable.lintegral_prod_right (f := fun
      (r : (Site m → Fin 3) × (Site (b * m * q) → ℝ))
      (x : (p.Sk × TileField (b * q)) × (p.J → ℝ)) => f (Function.update r.1 c 1,
      putTile c (p.pinMap (fun j => p.amp * x.2 j) x.1) r.2)) (hf.comp (Measurable.prodMk ?_ ?_))
    · exact hupd.comp measurable_fst.fst
    · exact second_meas_put c (mpin.comp measurable_snd) measurable_fst.snd
  -- the law of a marked tile
  have hpres : ∀ r : (Site m → Fin 3) × (Site (b * m * q) → ℝ),
      ∫⁻ x, f (Function.update r.1 c 1, putTile c x.2 r.2) ∂p.toTile.present = g r := fun r => by
    have mf : Measurable fun x : (p.Sk × (p.J → ℝ)) × TileField (b * q) =>
        f (Function.update r.1 c 1, putTile c x.2 r.2) := by fun_prop
    rw [h.present]
    exact lintegral_map mf (Measurable.prodMk (by fun_prop) mpin)
  -- the integral at fixed statuses and field
  have key : ∀ r : (Site m → Fin 3) × (Site (b * m * q) → ℝ),
      ∫⁻ x, ∫⁻ y, ∫⁻ z, f (Function.update r.1 c 1, secondField p s.rc c
          (fun j => p.amp * x.2 j) x.1 (S.map (fun j => w * y j) z) r.2)
          ∂S.base ∂cubeLaw I ∂p.base.prod (cubeLaw p.J) ≤
        2 * ∫⁻ Y, g (r.1, splice A Y r.2) ∂stdGauss (Site (b * m * q)) := fun r => by
    have mF : Measurable fun X : Site (b * m * q) → ℝ => f (Function.update r.1 c 1, X) := by
      fun_prop
    have mT : ∀ (t : p.J → ℝ) (σ : p.Sk), Measurable fun x => p.pinMap t (σ, x) := fun t σ =>
      hpin.comp (measurable_prodMk_left.comp measurable_prodMk_left)
    have mz : Measurable fun z : ((p.Sk × TileField (b * q)) × (p.J → ℝ)) ×
        ((Site (b * m * q) → ℝ) × TileField (b * q)) => f (Function.update r.1 c 1,
          putTile c (p.pinMap (fun j => p.amp * z.1.2 j)
            (z.1.1.1, second_mix b q s.rc z.1.1.2 z.2.2)) (splice A z.2.1 r.2)) := by
      refine mF.comp (second_meas_put c (hpin.comp (Measurable.prodMk ?_ ?_)) ?_) <;> fun_prop
    calc _ ≤ ∫⁻ x, 2 * ∫⁻ Y, ∫⁻ y, f (Function.update r.1 c 1,
          putTile c (p.pinMap (fun j => p.amp * x.2 j) (x.1.1, second_mix b q s.rc x.1.2 y))
            (splice A Y r.2)) ∂tileGauss (b * q) ∂stdGauss (Site (b * m * q))
              ∂p.base.prod (cubeLaw p.J) := by
          refine lintegral_mono fun x => ?_
          have mx : Measurable fun Y : Site (b * m * q) → ℝ => f (Function.update r.1 c 1,
              secondField p s.rc c (fun j => p.amp * x.2 j) x.1 Y r.2) := by
            unfold secondField
            exact mF.comp (second_meas_put c ((mT _ _).comp (by fun_prop)) (by fun_prop))
          refine (lintegral_mono_ae (g := fun _ => 2 * ∫⁻ Y, f (Function.update r.1 c 1,
            secondField p s.rc c (fun j => p.amp * x.2 j) x.1 Y r.2)
              ∂stdGauss (Site (b * m * q))) ?_).trans_eq ?_
          · filter_upwards [second_cube_le I] with y hy
            refine second_aux_upper hS (fun j => ?_) mx
            rw [abs_mul, abs_of_nonneg hw]
            exact mul_le_of_le_one_right hw (hy j)
          · rw [lintegral_const, measure_univ, mul_one]
            exact congrArg _ (second_strip_split s.rc c x.1.2 r.2 mF (mT _ x.1.1) A)
      _ = 2 * ∫⁻ Y, ∫⁻ x, ∫⁻ y, f (Function.update r.1 c 1,
          putTile c (p.pinMap (fun j => p.amp * x.2 j) (x.1.1, second_mix b q s.rc x.1.2 y))
            (splice A Y r.2)) ∂tileGauss (b * q) ∂p.base.prod (cubeLaw p.J)
              ∂stdGauss (Site (b * m * q)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
          refine congrArg _ (lintegral_lintegral_swap (Measurable.aemeasurable ?_))
          exact Measurable.lintegral_prod_right' (mz.comp
            (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))
      _ = _ := by
          refine congrArg _ (lintegral_congr fun Y => ?_)
          have mG : Measurable fun x : (p.Sk × TileField (b * q)) × (p.J → ℝ) =>
              f (Function.update r.1 c 1,
                putTile c (p.pinMap (fun j => p.amp * x.2 j) x.1) (splice A Y r.2)) :=
            mF.comp (second_meas_put c mpin measurable_const)
          have mY : Measurable fun x : (p.Sk × TileField (b * q)) × (p.J → ℝ) =>
              ∫⁻ y, f (Function.update r.1 c 1, putTile c (p.pinMap (fun j => p.amp * x.2 j)
                (x.1.1, second_mix b q s.rc x.1.2 y)) (splice A Y r.2)) ∂tileGauss (b * q) :=
            Measurable.lintegral_prod_right' (mz.comp
              (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
          rw [lintegral_prod_symm _ mY.aemeasurable]
          refine Eq.trans ?_ (lintegral_prod_symm _ mG.aemeasurable).symm
          exact lintegral_congr fun t => second_mix_base h (F := fun x =>
            f (Function.update r.1 c 1, putTile c (p.pinMap (fun j => p.amp * t j) x)
              (splice A Y r.2))) (mG.comp measurable_prodMk_right)
  rw [markField_present h.tile hν hR c hf]
  simp only [hpres]
  rw [markField_strip h.tile hν hR mg, mul_left_comm,
    ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  exact mul_le_mul' le_rfl (lintegral_mono key)

/-- The field before all shifts, with the strip everywhere outside the tile: at most
`e^{κ^{17/20}}` times the Gaussian law, for the form guard. -/
theorem base_field_le (h : TilePins κ acc exc Cn W s p) (hS : IsAux M E w ε δ mid S)
    (c : Site m) :
    (p.base.prod S.base).map (fun r => secondBase s.rc c r.1.2 r.2.2 r.2.2) ≤
      ENNReal.ofReal (Real.exp (κ ^ (0.85 : ℝ))) • stdGauss (Site (b * m * q)) := by
  have := hS.prob
  have := h.prior
  have := second_tile_prob (b * q)
  have := second_gauss_prob (Site (b * m * q))
  have := second_aux_finite hS
  have hm : Measurable fun r : (p.Sk × TileField (b * q)) × (S.Lb × (Site (b * m * q) → ℝ)) =>
      secondBase s.rc c r.1.2 r.2.2 r.2.2 := by
    unfold secondBase
    fun_prop
  have he : ∀ (x : TileField (b * q)) (Y : Site (b * m * q) → ℝ) (y : TileField (b * q)),
      secondBase s.rc c x (putTile c y Y) (putTile c y Y) =
        putTile c (second_mix b q s.rc x y) Y := fun x Y y => by
    unfold secondBase
    rw [second_over_put]
    have h1 : splice (coreOf b q m s.rc)ᶜ (putTile c y Y) (putTile c y Y) = putTile c y Y :=
      funext fun i => ite_self _
    rw [h1]
    funext i
    unfold putTile
    split_ifs <;> rfl
  refine second_le fun F hF => ?_
  have hFm : Measurable fun r : (p.Sk × TileField (b * q)) × (S.Lb × (Site (b * m * q) → ℝ)) =>
      F (secondBase s.rc c r.1.2 r.2.2 r.2.2) := hF.comp hm
  rw [lintegral_map hF hm, lintegral_smul_measure, smul_eq_mul]
  refine (lintegral_mono' (Measure.prod_mono (second_base_le h) (second_aux_le hS)) le_rfl).trans_eq
    ?_
  rw [Measure.prod_smul_left, lintegral_smul_measure, smul_eq_mul, second_comm _ _ _ _ hFm]
  dsimp only
  rw [lintegral_const, measure_univ, mul_one, lintegral_prod _ (by unfold secondBase; fun_prop)]
  have h1 : ∀ x : TileField (b * q),
      ∫⁻ Y, F (secondBase s.rc c x Y Y) ∂stdGauss (Site (b * m * q)) =
        ∫⁻ Y, ∫⁻ y, F (putTile c (second_mix b q s.rc x y) Y) ∂tileGauss (b * q)
          ∂stdGauss (Site (b * m * q)) := fun x => by
    rw [second_split c (by unfold secondBase; fun_prop)]
    simp only [he]
  simp only [h1]
  rw [lintegral_lintegral_swap (by fun_prop), second_split c hF]
  refine congrArg _ (lintegral_congr fun Y => ?_)
  exact second_mix_gauss s.rc (F := fun x => F (putTile c x Y)) (by fun_prop)

/-- The density at one site of the field before the shifts in the first experiment, jointly with the
statuses and labels. -/
theorem first_site (h : p.toTile.IsTileLaw s) (hν : IsProbabilityMeasure ν)
    (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) (hS : IsAux M E w ε δ mid S) (j : Site (b * m * q)) :
    ∃ ρ : Measure (((Site m → Fin 3) × S.Lb) × (Site (b * m * q) → ℝ)),
      ρ Set.univ ≤ ENNReal.ofReal (3 / 2) ∧
      ((markField p.toTile s ν m).prod S.base).map
          (fun r => ((r.1.1, r.2.1), splice (coreOf b q m s.rc)ᶜ r.2.2 r.1.2)) ≤
        (ρ.prod (gaussianReal 0 1)).map fun r => (r.1.1, Function.update r.1.2 j r.2) := by
  have := hS.prob
  have := second_gauss_prob (Site (b * m * q))
  have := markField_prob (m := m) h hν hR
  have := second_aux_finite hS
  obtain ⟨ρ₀, hρ, hle⟩ := markField_site (m := m) h hν hR j
  have : IsFiniteMeasure ρ₀ := ⟨hρ.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨(ρ₀.prod S.lab).map fun r => ((r.1.1, r.2), r.1.2), ?_, second_le fun F hF => ?_⟩
  · rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ,
      ← Set.univ_prod_univ, Measure.prod_prod, measure_univ (μ := S.lab), mul_one]
    exact hρ
  · have mH : ∀ l, Measurable fun r : (Site m → Fin 3) × (Site (b * m * q) → ℝ) =>
        F ((r.1, l), r.2) := fun l => by fun_prop
    rw [lintegral_map hF (by fun_prop), lintegral_map hF (by fun_prop)]
    calc ∫⁻ r, F ((r.1.1, r.2.1), splice (coreOf b q m s.rc)ᶜ r.2.2 r.1.2)
          ∂(markField p.toTile s ν m).prod S.base
        ≤ ∫⁻ r, F ((r.1.1, r.2.1), splice (coreOf b q m s.rc)ᶜ r.2.2 r.1.2)
          ∂(markField p.toTile s ν m).prod (S.lab.prod (stdGauss (Site (b * m * q)))) :=
          lintegral_mono' (Measure.prod_mono le_rfl (second_aux_le hS)) le_rfl
      _ = ∫⁻ l, ∫⁻ r, F ((r.1, l), r.2) ∂markField p.toTile s ν m ∂S.lab := by
          rw [lintegral_prod_symm _ (by fun_prop), lintegral_prod _ (by fun_prop)]
          refine lintegral_congr fun l => ?_
          rw [markField_strip h hν hR (mH l), lintegral_lintegral_swap (by fun_prop)]
      _ ≤ ∫⁻ l, ∫⁻ r, F ((r.1.1, l), Function.update r.1.2 j r.2)
          ∂ρ₀.prod (gaussianReal 0 1) ∂S.lab := by
          refine lintegral_mono fun l => (lintegral_mono' hle le_rfl).trans_eq ?_
          rw [lintegral_map (mH l) (by fun_prop)]
      _ = _ := by
          rw [lintegral_prod _ (by fun_prop), lintegral_map (by fun_prop) (by fun_prop),
            lintegral_prod_symm _ (by fun_prop)]
          exact lintegral_congr fun l => lintegral_prod _ (by fun_prop)

/-- The density at one site of the field before the shifts in the second experiment, jointly with
the statuses and labels. -/
theorem second_site (h : TilePins κ acc exc Cn W s p) (hν : IsProbabilityMeasure ν)
    (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) (hS : IsAux M E w ε δ mid S) (c : Site m) (j : Site (b * m * q)) :
    ∃ ρ : Measure (((Site m → Fin 3) × p.Sk × S.Lb) × (Site (b * m * q) → ℝ)),
      ρ Set.univ ≤ ENNReal.ofReal (3 / 2 * Real.exp (κ ^ (0.85 : ℝ))) ∧
      ((markField p.toTile s ν m).prod (p.base.prod S.base)).map
          (fun r => ((r.1.1, r.2.1.1, r.2.2.1),
            secondBase s.rc c r.2.1.2 r.2.2.2 r.1.2)) ≤
        (ρ.prod (gaussianReal 0 1)).map fun r => (r.1.1, Function.update r.1.2 j r.2) := by
  have := hS.prob
  have := h.prior
  have := second_tile_prob (b * q)
  have := second_gauss_prob (Site (b * m * q))
  have := markField_prob (m := m) h.tile hν hR
  have := second_aux_finite hS
  have : IsProbabilityMeasure p.base := ⟨h.base_mass⟩
  obtain ⟨ρ₀, hρ, hle⟩ := markField_site (m := m) h.tile hν hR j
  have : IsFiniteMeasure ρ₀ := ⟨hρ.trans_lt ENNReal.ofReal_lt_top⟩
  set K := ENNReal.ofReal (Real.exp (κ ^ (0.85 : ℝ))) with hK
  have hKtop : K ≠ ⊤ := ENNReal.ofReal_ne_top
  -- a Gaussian field in the tile `c`, and a sample of `η` in the other tiles
  set Ψ : (p.Sk × S.Lb) × (((Site m → Fin 3) × (Site (b * m * q) → ℝ)) × TileField (b * q)) →
      ((Site m → Fin 3) × p.Sk × S.Lb) × (Site (b * m * q) → ℝ) :=
    fun z => ((z.2.1.1, z.1.1, z.1.2), putTile c z.2.2 z.2.1.2) with hΨ
  have mΨ : Measurable Ψ := by fun_prop
  -- the field before the shifts against this law
  have upper : ∀ F : ((Site m → Fin 3) × p.Sk × S.Lb) × (Site (b * m * q) → ℝ) → ℝ≥0∞,
      Measurable F → ∫⁻ r, F r ∂((markField p.toTile s ν m).prod (p.base.prod S.base)).map
          (fun r => ((r.1.1, r.2.1.1, r.2.2.1), secondBase s.rc c r.2.1.2 r.2.2.2 r.1.2)) ≤
        K * ∫⁻ θ, ∫⁻ r, ∫⁻ x, F ((r.1, θ.1, θ.2), putTile c x r.2) ∂tileGauss (b * q)
          ∂markField p.toTile s ν m ∂p.skLaw.prod S.lab := fun F hF => by
    have m0 : Measurable fun r : ((Site m → Fin 3) × (Site (b * m * q) → ℝ)) ×
        ((p.Sk × TileField (b * q)) × (S.Lb × (Site (b * m * q) → ℝ))) =>
        F ((r.1.1, r.2.1.1, r.2.2.1), secondBase s.rc c r.2.1.2 r.2.2.2 r.1.2) := by
      unfold secondBase
      fun_prop
    rw [lintegral_map hF (by unfold secondBase; fun_prop)]
    have h0 : p.base.prod S.base ≤ K • (p.skLaw.prod (tileGauss (b * q))).prod
        (S.lab.prod (stdGauss (Site (b * m * q)))) :=
      (Measure.prod_mono (second_base_le h) (second_aux_le hS)).trans_eq (Measure.prod_smul_left _)
    have := Measure.smul_finite ((p.skLaw.prod (tileGauss (b * q))).prod
      (S.lab.prod (stdGauss (Site (b * m * q))))) hKtop
    refine (lintegral_mono' (Measure.prod_mono le_rfl h0) le_rfl).trans_eq ?_
    rw [Measure.prod_smul_right, lintegral_smul_measure, smul_eq_mul,
      lintegral_prod _ m0.aemeasurable]
    refine congrArg _ ?_
    have h1 : ∀ r : (Site m → Fin 3) × (Site (b * m * q) → ℝ),
        ∫⁻ d, F ((r.1, d.1.1, d.2.1), secondBase s.rc c d.1.2 d.2.2 r.2)
          ∂(p.skLaw.prod (tileGauss (b * q))).prod (S.lab.prod (stdGauss (Site (b * m * q)))) =
        ∫⁻ θ, ∫⁻ Y, ∫⁻ x, F ((r.1, θ.1, θ.2),
          putTile c x (splice (coreOf b q m s.rc)ᶜ Y r.2)) ∂tileGauss (b * q)
            ∂stdGauss (Site (b * m * q)) ∂p.skLaw.prod S.lab := fun r => by
      refine (second_comm _ _ _ _ (m0.comp measurable_prodMk_left)).trans ?_
      exact lintegral_congr fun θ => second_core s.rc c r.2
        (F := fun X => F ((r.1, θ.1, θ.2), X)) (by fun_prop)
    simp only [h1]
    rw [lintegral_lintegral_swap (by fun_prop)]
    refine lintegral_congr fun θ => (markField_strip h.tile hν hR (f := fun r =>
      ∫⁻ x, F ((r.1, θ.1, θ.2), putTile c x r.2) ∂tileGauss (b * q)) (by fun_prop)).symm
  -- the integral over the law with one site drawn again
  have lower : ∀ (η : Measure ((Site m → Fin 3) × (Site (b * m * q) → ℝ))) [IsFiniteMeasure η]
      (F : ((Site m → Fin 3) × p.Sk × S.Lb) × (Site (b * m * q) → ℝ) → ℝ≥0∞), Measurable F →
      ∫⁻ r, F r ∂((K • ((p.skLaw.prod S.lab).prod (η.prod (tileGauss (b * q)))).map Ψ).prod
          (gaussianReal 0 1)).map (fun r => (r.1.1, Function.update r.1.2 j r.2)) =
        K * ∫⁻ θ, ∫⁻ r, ∫⁻ x, ∫⁻ y, F ((r.1, θ.1, θ.2),
          Function.update (putTile c x r.2) j y) ∂gaussianReal 0 1 ∂tileGauss (b * q) ∂η
            ∂p.skLaw.prod S.lab := fun η _ F hF => by
    rw [lintegral_map hF (by fun_prop), Measure.prod_smul_left, lintegral_smul_measure,
      smul_eq_mul, lintegral_prod _ (by fun_prop), lintegral_map (by fun_prop) mΨ,
      lintegral_prod _ (by fun_prop)]
    exact congrArg _ (lintegral_congr fun θ => lintegral_prod _ (by fun_prop))
  have mass : ∀ (η : Measure ((Site m → Fin 3) × (Site (b * m * q) → ℝ))) [IsFiniteMeasure η],
      η Set.univ ≤ ENNReal.ofReal (3 / 2) →
      (K • ((p.skLaw.prod S.lab).prod (η.prod (tileGauss (b * q)))).map Ψ) Set.univ ≤
        ENNReal.ofReal (3 / 2 * Real.exp (κ ^ (0.85 : ℝ))) := fun η _ hη => by
    rw [smul_apply, Measure.map_apply mΨ MeasurableSet.univ, Set.preimage_univ,
      ← Set.univ_prod_univ, Measure.prod_prod, measure_univ (μ := p.skLaw.prod S.lab), one_mul,
      ← Set.univ_prod_univ, Measure.prod_prod, measure_univ (μ := tileGauss (b * q)), mul_one,
      smul_eq_mul, mul_comm (3 / 2 : ℝ), ENNReal.ofReal_mul (Real.exp_nonneg _)]
    exact mul_le_mul' le_rfl hη
  by_cases hj : tileOf b q m j = c
  · refine ⟨_, mass (markField p.toTile s ν m) ?_, second_le fun F hF =>
      (upper F hF).trans_eq ?_⟩
    · rw [measure_univ]
      exact ENNReal.one_le_ofReal.2 (by norm_num)
    · rw [lower _ F hF]
      refine congrArg _ (lintegral_congr fun θ => lintegral_congr fun r => ?_)
      simp only [second_update_in hj]
      exact (second_redraw (tilePos b q m j)
        (F := fun x => F ((r.1, θ.1, θ.2), putTile c x r.2)) (by fun_prop)).symm
  · refine ⟨_, mass ρ₀ hρ, second_le fun F hF => (upper F hF).trans ?_⟩
    rw [lower _ F hF]
    refine mul_le_mul' le_rfl (lintegral_mono fun θ => (lintegral_mono' hle le_rfl).trans_eq ?_)
    rw [lintegral_map (by fun_prop) (by fun_prop), lintegral_prod _ (by fun_prop)]
    refine lintegral_congr fun r => ?_
    simp only [second_update_out hj]
    exact lintegral_lintegral_swap (by fun_prop)

end Pinned

end AndersonEdge.Screen
