module

public import AndersonEdge.Chart.Main
public import AndersonEdge.Well.Law
public import AndersonEdge.Well.PinLaw
public import AndersonEdge.Well.Places

/-!
# The tile with pins at bounded shifted energy

The law of §60 with the charts of Proposition 23 [pr:chart] at precision `k²` at the pins and at the
centre, §60.4 [ss:well:4]. The pins are applied to the base law with independent uniform variables,
then the central map; no rotation and no last increment is used.
-/

@[expose] public section

open MeasureTheory Anderson2D.Grid
open scoped ENNReal

noncomputable section

namespace AndersonEdge.Well

open Chart Packet

/-- The mesh of the tile has at least one site per unit. -/
instance well_meshInv_neZero (A k : ℝ) : NeZero (meshInv A k) :=
  ⟨(Nat.ceil_pos.2 (Real.exp_pos (A * k))).ne'⟩

/-- The field of a tile on the core square of side `n`. -/
def coreField {q : ℕ} [NeZero q] (n : ℕ) [NeZero n] (x : TileField (100 * q)) (z : Site n) : ℝ :=
  x (coreAt 100 q z)

/-- The properties of the tile with pins at the size `k` and the shifted energy `u`, §60: a law with
pins with accuracy `e^{-a' k²}` outside probability `e^{-D' k}`, one pin in each cell of the core at
the scale `k^{-20}` in the mesh `η = h √k`, and for almost every field of the base law the form
bounds and a witness of (45.2) [eq:P42] at size `k`. -/
structure IsNearTile {q : ℕ} [NeZero q] (s : TileScale) (k u D' a' Cn W : ℝ) (p : PinTile 100 q) :
    Prop where
  /-- The properties of a law with pins. -/
  law : IsPinLaw s k (Real.exp (-(a' * k ^ 2))) (Real.exp (-(D' * k))) Cn W p
  /-- The centre is not a pin, and the pins are one in each cell of a partition of the core. -/
  net : tileCtr 100 q ∉ Set.range p.pos ∧ IsCellNet ((q : ℝ) ^ 2) (wellD q k) (k ^ (-20 : ℝ))
    {z : Site (coreSide ((q : ℝ) ^ 2)) | coreAt 100 q z ∈ Set.range p.pos}
  /-- The bound of the field, the form bounds and the witness before the pins. -/
  witness : ∀ᵐ w ∂p.base, let V := coreField (coreSide ((q : ℝ) ^ 2)) w.2
    (∀ z, |V z| ≤ k ^ 2) ∧
      FormOK (3 / 4) (k ^ 6 / 2) ((q : ℝ) ^ 2) (wellD q k) (wellX q k u V) ∧
      ∃ ψ, IsWitness (Real.exp (-k ^ (0.005 : ℝ))) ((q : ℝ) ^ 2) (wellD q k) (wellX q k u V) ψ

/-! ### Gaussian vectors seen at some of the coordinates -/

private theorem tile_std (ι : Type*) [Fintype ι] : IsProbabilityMeasure (stdGauss ι) := by
  unfold stdGauss
  infer_instance

private theorem tile_tileGauss (P : ℕ) : tileGauss P = stdGauss (Fin P × Fin P) := rfl

private theorem tile_tileGauss_prob (P : ℕ) : IsProbabilityMeasure (tileGauss P) := by
  rw [tile_tileGauss]
  exact tile_std _

section Gauss

attribute [local instance] tile_std tile_tileGauss_prob

variable {α β : Type*} [Fintype α] [Fintype β]

omit [Fintype α] [Fintype β] in
private theorem tile_extend_meas {𝕜 Ω : Type*} [MeasurableSpace 𝕜] [MeasurableSpace Ω] {e : α → β}
    (he : Function.Injective e) {g : Ω → α → 𝕜} {x : Ω → β → 𝕜} (hg : Measurable g)
    (hx : Measurable x) : Measurable fun w => Function.extend e (g w) (x w) := by
  refine measurable_pi_iff.2 fun i => ?_
  by_cases hi : ∃ p, e p = i
  · obtain ⟨p, rfl⟩ := hi
    simp only [he.extend_apply]
    exact (measurable_pi_apply p).comp hg
  · simp only [Function.extend_apply' _ _ _ hi]
    exact (measurable_pi_apply i).comp hx

/-- Drawing some of the coordinates again does not change the Gaussian law. -/
private theorem tile_resample {e : α → β} (he : Function.Injective e) :
    MeasurePreserving (fun p : (α → ℝ) × (β → ℝ) => Function.extend e p.1 p.2)
      ((stdGauss α).prod (stdGauss β)) (stdGauss β) := by
  classical
  refine ⟨tile_extend_meas he measurable_fst measurable_snd, ?_⟩
  refine (Measure.pi_eq fun B hB => ?_).symm
  rw [Measure.map_apply (tile_extend_meas he measurable_fst measurable_snd)
    (MeasurableSet.univ_pi hB)]
  have hset : (fun p : (α → ℝ) × (β → ℝ) => Function.extend e p.1 p.2) ⁻¹' Set.univ.pi B =
      (Set.univ.pi fun p => B (e p)) ×ˢ
        (Set.univ.pi fun i => if ∃ p, e p = i then Set.univ else B i) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun a => ?_, fun i => ?_⟩
      · have := h (e a)
        rwa [he.extend_apply] at this
      · split_ifs with hi
        · trivial
        · have := h i
          rwa [Function.extend_apply' _ _ _ hi] at this
    · rintro ⟨h1, h2⟩ i
      by_cases hi : ∃ p, e p = i
      · obtain ⟨a, rfl⟩ := hi
        rw [he.extend_apply]
        exact h1 a
      · rw [Function.extend_apply' _ _ _ hi]
        have := h2 i
        rwa [ite_eq_right hi] at this
  rw [hset, Measure.prod_prod]
  unfold stdGauss
  rw [Measure.pi_pi, Measure.pi_pi, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun i => ∃ p, e p = i) fun i => ProbabilityTheory.gaussianReal 0 1 (B i)]
  congr 1
  · have : (Finset.univ.filter fun i => ∃ p, e p = i) = Finset.univ.image e := by
      ext i; simp
    rw [this, Finset.prod_image fun a _ b _ h => he h]
  · rw [Finset.prod_filter]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : ∃ p, e p = i
    · rw [ite_eq_left hi, ite_eq_right (not_not.2 hi), measure_univ]
    · rw [ite_eq_right hi, ite_eq_left hi]

private theorem tile_marginal {e : α → β} (he : Function.Injective e) :
    MeasurePreserving (fun x : β → ℝ => x ∘ e) (stdGauss β) (stdGauss α) := by
  have hm : Measurable fun x : β → ℝ => x ∘ e :=
    measurable_pi_iff.2 fun p => measurable_pi_apply (e p)
  refine ⟨hm, ?_⟩
  have h := tile_resample he
  rw [← h.map_eq, Measure.map_map hm h.measurable]
  have : ((fun x : β → ℝ => x ∘ e) ∘ fun p : (α → ℝ) × (β → ℝ) => Function.extend e p.1 p.2) =
      Prod.fst := by
    funext p a
    exact he.extend_apply _ _ a
  rw [this]
  exact (measurePreserving_fst (μ := stdGauss α) (ν := stdGauss β)).map_eq

variable {T Υ : Type} {n P : ℕ}

/-- The field of the tile in the square of the chart `a`, with the sketch of this chart. -/
def tile_loc (site : T → Sq n → Fin P × Fin P) (a : T) (w : (T → Υ) × TileField P) :
    (Sq n → ℝ) × Υ := (w.2 ∘ site a, w.1 a)

variable [MeasurableSpace Υ]

private theorem tile_loc_meas (site : T → Sq n → Fin P × Fin P) (a : T) :
    Measurable (tile_loc (Υ := Υ) site a) := by
  refine Measurable.prodMk ?_ ((measurable_pi_apply a).comp measurable_fst)
  exact measurable_pi_iff.2 fun p => (measurable_pi_apply (site a p)).comp measurable_snd

private theorem tile_loc_mp [Fintype T] {μ : Measure Υ} [IsProbabilityMeasure μ]
    (site : T → Sq n → Fin P × Fin P) {a : T} (ha : Function.Injective (site a)) :
    MeasurePreserving (tile_loc site a) ((Measure.pi fun _ : T => μ).prod (tileGauss P))
      ((stdGauss (Sq n)).prod μ) := by
  have h1 : MeasurePreserving (fun x : TileField P => x ∘ site a) (tileGauss P)
      (stdGauss (Sq n)) := tile_marginal ha
  have h2 := measurePreserving_eval (fun _ : T => μ) a
  exact (h1.prod h2).comp Measure.measurePreserving_swap

/-- The change of the Gaussian law under a map of some of the coordinates. -/
private theorem tile_extend_density {α β : Type} [Fintype α] [Fintype β] {e : α → β}
    (he : Function.Injective e) {θ : (α → ℝ) → α → ℝ} (hθ : Measurable θ) {D : Set (α → ℝ)}
    (hinj : Set.InjOn θ D) {q : (α → ℝ) → ENNReal} (hq : Measurable q)
    (hd : ∀ A ⊆ D, MeasurableSet A → stdGauss α (θ '' A) = ∫⁻ X in A, q X ∂stdGauss α)
    {A : Set (β → ℝ)} (hA : ∀ x ∈ A, x ∘ e ∈ D) (hAm : MeasurableSet A) :
    Set.InjOn (fun x : β → ℝ => Function.extend e (θ (x ∘ e)) x) A ∧
    stdGauss β ((fun x : β → ℝ => Function.extend e (θ (x ∘ e)) x) '' A) =
      ∫⁻ x in A, q (x ∘ e) ∂stdGauss β := by
  have hce : Measurable fun x : β → ℝ => x ∘ e :=
    measurable_pi_iff.2 fun p => measurable_pi_apply (e p)
  have hG : Measurable fun x : β → ℝ => Function.extend e (θ (x ∘ e)) x :=
    tile_extend_meas he (hθ.comp hce) measurable_id
  have hcomp : ∀ (g : α → ℝ) (x : β → ℝ), Function.extend e g x ∘ e = g := fun g x =>
    funext fun a => he.extend_apply g x a
  have hext : ∀ (g g' : α → ℝ) (x : β → ℝ),
      Function.extend e g (Function.extend e g' x) = Function.extend e g x := by
    intro g g' x
    funext i
    by_cases hi : ∃ a, e a = i
    · obtain ⟨a, rfl⟩ := hi
      rw [he.extend_apply, he.extend_apply]
    · rw [Function.extend_apply' _ _ _ hi, Function.extend_apply' _ _ _ hi,
        Function.extend_apply' _ _ _ hi]
  have hself : ∀ x : β → ℝ, Function.extend e (x ∘ e) x = x := by
    intro x
    funext i
    by_cases hi : ∃ a, e a = i
    · obtain ⟨a, rfl⟩ := hi
      rw [he.extend_apply]
      rfl
    · rw [Function.extend_apply' _ _ _ hi]
  have hback : ∀ (g : α → ℝ) (x X : β → ℝ),
      Function.extend e (θ (X ∘ e)) X = Function.extend e g x →
      θ (X ∘ e) = g ∧ Function.extend e (X ∘ e) x = X := by
    intro g x X h
    refine ⟨?_, ?_⟩
    · rw [← hcomp (θ (X ∘ e)) X, h, hcomp]
    · rw [← hext (X ∘ e) g x, ← h, hext, hself]
  have hGinj : Set.InjOn (fun x : β → ℝ => Function.extend e (θ (x ∘ e)) x) A := by
    intro X hX X' hX' h
    obtain ⟨h1, h2⟩ := hback _ _ _ h
    rw [← h2, hinj (hA X hX) (hA X' hX') h1, hself]
  refine ⟨hGinj, ?_⟩
  have hmp := tile_resample he
  have hGA : MeasurableSet ((fun x : β → ℝ => Function.extend e (θ (x ∘ e)) x) '' A) :=
    hAm.image_of_measurable_injOn hG hGinj
  have hAx : ∀ x : β → ℝ, MeasurableSet {g : α → ℝ | Function.extend e g x ∈ A} := fun x =>
    (tile_extend_meas he measurable_id measurable_const) hAm
  have hqm : Measurable (A.indicator fun x : β → ℝ => q (x ∘ e)) := (hq.comp hce).indicator hAm
  have hqm' : Measurable fun p : (α → ℝ) × (β → ℝ) =>
      A.indicator (fun x : β → ℝ => q (x ∘ e)) (Function.extend e p.1 p.2) :=
    hqm.comp hmp.measurable
  rw [← hmp.measure_preimage hGA.nullMeasurableSet, Measure.prod_apply_symm (hmp.measurable hGA),
    ← lintegral_indicator hAm, ← hmp.lintegral_comp hqm,
    lintegral_prod_symm _ hqm'.aemeasurable]
  refine lintegral_congr fun x => ?_
  have hset : (fun g : α → ℝ => (g, x)) ⁻¹' ((fun p : (α → ℝ) × (β → ℝ) =>
      Function.extend e p.1 p.2) ⁻¹' ((fun x : β → ℝ => Function.extend e (θ (x ∘ e)) x) '' A)) =
      θ '' {g | Function.extend e g x ∈ A} := by
    ext g
    constructor
    · rintro ⟨X, hX, h⟩
      obtain ⟨h1, h2⟩ := hback _ _ _ h
      exact ⟨X ∘ e, by rw [Set.mem_ofPred_eq, h2]; exact hX, h1⟩
    · rintro ⟨g', hg', rfl⟩
      refine ⟨_, hg', ?_⟩
      change Function.extend e (θ (Function.extend e g' x ∘ e)) (Function.extend e g' x) = _
      rw [hcomp, hext]
  rw [hset, hd _ (fun g hg => by have := hA _ hg; rwa [hcomp] at this) (hAx x),
    ← lintegral_indicator (hAx x)]
  refine lintegral_congr fun g => ?_
  by_cases hg : Function.extend e g x ∈ A
  · rw [Set.indicator_of_mem (show g ∈ {g | Function.extend e g x ∈ A} from hg),
      Set.indicator_of_mem hg, hcomp]
  · rw [Set.indicator_of_notMem (show g ∉ {g | Function.extend e g x ∈ A} from hg),
      Set.indicator_of_notMem hg]

end Gauss

/-! ### One chart, extended by the identity -/

open Classical in
/-- The map `Θ_y` of a chart for `|y| ≤ ε` on its inner domain, and the identity otherwise. -/
def tile_cut {Υ : Type} {n : ℕ} (ε : ℝ) (Dom : Set ((Sq n → ℝ) × Υ))
    (Φ : ℝ → (Sq n → ℝ) × Υ → Sq n → ℝ) (τ : ℝ → (Sq n → ℝ) × Υ → ℝ) (y : ℝ)
    (w : (Sq n → ℝ) × Υ) : Sq n → ℝ := if w ∈ Dom ∧ |y| ≤ ε then Φ (τ y w) w else w.1

open Classical in
/-- The log Jacobian of `tile_cut`. -/
def tile_jac {Υ : Type} {n : ℕ} (ε : ℝ) (Dom : Set ((Sq n → ℝ) × Υ))
    (J : ℝ → (Sq n → ℝ) × Υ → ℝ) (y : ℝ) (w : (Sq n → ℝ) × Υ) : ℝ :=
  if w ∈ Dom ∧ |y| ≤ ε then J y w else 0

/-- The properties of the maps `m y` of one chart that are the identity off the inner domain, with
log Jacobians `j y`: displacement at most `K |y|`, density for `|y| ≤ ε`. -/
structure Tile_Move {Υ : Type} [MeasurableSpace Υ] {n : ℕ} (K ε : ℝ) (o : Sq n)
    (Dom : Set ((Sq n → ℝ) × Υ)) (m : ℝ → (Sq n → ℝ) × Υ → Sq n → ℝ)
    (j : ℝ → (Sq n → ℝ) × Υ → ℝ) : Prop where
  /-- The bound is nonnegative. -/
  nonneg : 0 ≤ K
  /-- The inner domain is measurable. -/
  meas_dom : MeasurableSet Dom
  /-- The maps are jointly measurable. -/
  meas_map : Measurable fun p : ℝ × ((Sq n → ℝ) × Υ) => m p.1 p.2
  /-- The log Jacobians are jointly measurable. -/
  meas_jac : Measurable fun p : ℝ × ((Sq n → ℝ) × Υ) => j p.1 p.2
  /-- The start. -/
  zero : ∀ w, m 0 w = w.1
  /-- Displacement and log Jacobian. -/
  move : ∀ y w, vlen (m y w - w.1) ≤ K * |y| ∧ |j y w| ≤ K * |y|
  /-- Only the central square moves. -/
  supp : ∀ y w x, ¬ InCenter o x → m y w x = w.1 x
  /-- The maps are one-to-one on the inner domain. -/
  inj : ∀ y : ℝ, |y| ≤ ε → ∀ Y, Set.InjOn (fun X => m y (X, Y)) {X | (X, Y) ∈ Dom}
  /-- The change of the Gaussian law. -/
  density : ∀ y : ℝ, |y| ≤ ε → ∀ Y, ∀ A ⊆ {X | (X, Y) ∈ Dom}, MeasurableSet A →
    stdGauss (Sq n) ((fun X => m y (X, Y)) '' A) =
      ∫⁻ X in A, ENNReal.ofReal (Real.exp (j y (X, Y))) ∂stdGauss (Sq n)

section One

variable {Υ : Type} [MeasurableSpace Υ] {μ : Measure Υ} {u C C₁ D : ℝ} {n : ℕ} {o : Sq n}
  {Dom Ret : Set ((Sq n → ℝ) × Υ)} {b : (Sq n → ℝ) × Υ → Sq n → ℝ}
  {Φ : ℝ → (Sq n → ℝ) × Υ → Sq n → ℝ} {τ J : ℝ → (Sq n → ℝ) × Υ → ℝ}

private theorem tile_flow_supp (h : ChartMap u C C₁ D o μ Dom Ret b Φ τ J) (hu : 0 < u)
    {w : (Sq n → ℝ) × Υ} (hw : w ∈ Dom) {t : ℝ} (ht : |t| ≤ u ^ (-C)) {x : Sq n}
    (hx : ¬ InCenter o x) : Φ t w x = w.1 x := by
  have hT : 0 < u ^ (-C) := Real.rpow_pos_of_pos hu _
  have hd : ∀ s ∈ Set.Icc (-(u ^ (-C))) (u ^ (-C)),
      HasDerivWithinAt (fun s => Φ s w x) 0 (Set.Icc (-(u ^ (-C))) (u ^ (-C))) s := by
    intro s hs
    have h1 := hasDerivAt_pi.1 (h.flow w hw s (abs_le.2 hs)).1 x
    rw [h.supp _ x hx] at h1
    exact h1.hasDerivWithinAt
  have h1 := (convex_Icc (-(u ^ (-C))) (u ^ (-C))).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := 0) hd (fun _ _ => by simp) (Set.mem_Icc.2 ⟨by linarith, hT.le⟩) (abs_le.1 ht)
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h1
  rw [h1, h.start w hw]

private theorem tile_move (h : ChartMap u C C₁ D o μ Dom Ret b Φ τ J) (hu : 0 < u) :
    Tile_Move (u ^ C) (u ^ (-(2 * C))) o Dom (tile_cut (u ^ (-(2 * C))) Dom Φ τ)
      (tile_jac (u ^ (-(2 * C))) Dom J) := by
  classical
  set ε := u ^ (-(2 * C)) with hε
  have hε0 : 0 < ε := Real.rpow_pos_of_pos hu _
  have hK : 0 ≤ u ^ C := Real.rpow_nonneg hu.le _
  have hv0 : ∀ x : Sq n → ℝ, vlen (x - x) = 0 := fun x => by simp [vlen]
  have hmem : MeasurableSet {p : ℝ × ((Sq n → ℝ) × Υ) | p.2 ∈ Dom ∧ |p.1| ≤ ε} :=
    (h.meas_dom.preimage measurable_snd).inter (measurableSet_le
      (continuous_abs.measurable.comp measurable_fst) measurable_const)
  have hin : ∀ {y w}, w ∈ Dom → |y| ≤ ε → tile_cut ε Dom Φ τ y w = Φ (τ y w) w :=
    fun hw hy => ite_eq_left ⟨hw, hy⟩
  have hinj : ∀ {y w}, w ∈ Dom → |y| ≤ ε → tile_jac ε Dom J y w = J y w :=
    fun hw hy => ite_eq_left ⟨hw, hy⟩
  refine
    { nonneg := hK
      meas_dom := h.meas_dom
      meas_map := ?_
      meas_jac := Measurable.ite hmem h.meas_jac measurable_const
      zero := fun w => ?_
      move := fun y w => ?_
      supp := fun y w x hx => ?_
      inj := fun y hy Y => ?_
      density := fun y hy Y A hA hAm => ?_ }
  · refine Measurable.ite hmem ?_ (measurable_fst.comp measurable_snd)
    exact h.meas_flow.comp (h.meas_time.prodMk measurable_snd)
  · by_cases hw : w ∈ Dom
    · have h0 : |(0 : ℝ)| ≤ ε := by rw [abs_zero]; exact hε0.le
      rw [hin hw h0]
      have h1 := (h.time_close w hw 0 h0).2
      rw [sub_zero, zero_pow two_ne_zero, mul_zero, abs_nonpos_iff] at h1
      rw [h1, h.start w hw]
    · exact ite_eq_right fun hc => hw hc.1
  · by_cases hw : w ∈ Dom ∧ |y| ≤ ε
    · rw [hin hw.1 hw.2, hinj hw.1 hw.2]
      exact h.move_small w hw.1 y hw.2
    · have h1 : 0 ≤ u ^ C * |y| := mul_nonneg hK (abs_nonneg _)
      rw [tile_cut, tile_jac, ite_eq_right hw, ite_eq_right hw, hv0, abs_zero]
      exact ⟨h1, h1⟩
  · by_cases hw : w ∈ Dom ∧ |y| ≤ ε
    · rw [hin hw.1 hw.2]
      exact tile_flow_supp h hu hw.1 (h.time_close w hw.1 y hw.2).1 hx
    · rw [tile_cut, ite_eq_right hw]
  · refine (h.move_density y hy Y).1.congr fun X hX => ?_
    exact (hin hX hy).symm
  · rw [Set.image_congr fun X hX => hin (hA hX) hy, (h.move_density y hy Y).2 A hA hAm]
    exact setLIntegral_congr_fun hAm fun X hX => by rw [hinj (hA hX) hy]

end One

/-! ### Charts on disjoint squares -/

section Glue

variable {T Υ 𝕜 : Type} {n P : ℕ}

/-- The values `g a` on the square of the chart `a`, and `x` outside the squares. -/
def tile_glue (site : T → Sq n → Fin P × Fin P) (g : T → Sq n → 𝕜) (x : Fin P × Fin P → 𝕜) :
    Fin P × Fin P → 𝕜 :=
  Function.extend (fun p : T × Sq n => site p.1 p.2) (fun p => g p.1 p.2) x

/-- The maps `m (y a)` on all squares together. -/
def tile_map (site : T → Sq n → Fin P × Fin P) (m : ℝ → (Sq n → ℝ) × Υ → Sq n → ℝ) (y : T → ℝ)
    (w : (T → Υ) × TileField P) : TileField P :=
  tile_glue site (fun a => m (y a) (tile_loc site a w)) w.2

/-- The pairs that are in `D` on every square. -/
def tile_dom (site : T → Sq n → Fin P × Fin P) (D : Set ((Sq n → ℝ) × Υ)) :
    Set ((T → Υ) × TileField P) := {w | ∀ a, tile_loc site a w ∈ D}

variable {site : T → Sq n → Fin P × Fin P}

private theorem tile_glue_at (hs : Function.Injective fun p : T × Sq n => site p.1 p.2)
    (g : T → Sq n → 𝕜) (x : Fin P × Fin P → 𝕜) (a : T) (p : Sq n) :
    tile_glue site g x (site a p) = g a p :=
  hs.extend_apply (fun p : T × Sq n => g p.1 p.2) x (a, p)

private theorem tile_glue_off (g : T → Sq n → 𝕜) (x : Fin P × Fin P → 𝕜) {i : Fin P × Fin P}
    (hi : ∀ a, i ∉ Set.range (site a)) : tile_glue site g x i = x i :=
  Function.extend_apply' _ _ _ fun ⟨p, hp⟩ => hi p.1 ⟨p.2, hp⟩

private theorem tile_cases (site : T → Sq n → Fin P × Fin P) (i : Fin P × Fin P) :
    (∃ a p, site a p = i) ∨ ∀ a, i ∉ Set.range (site a) := by
  by_cases h : ∃ a p, site a p = i
  · exact Or.inl h
  · exact Or.inr fun a ⟨p, hp⟩ => h ⟨a, p, hp⟩

private theorem tile_one_inj (hs : Function.Injective fun p : T × Sq n => site p.1 p.2) (a : T) :
    Function.Injective (site a) := fun p q h =>
  congrArg Prod.snd (hs (a₁ := (a, p)) (a₂ := (a, q)) h)

private theorem tile_sq_disjoint (hs : Function.Injective fun p : T × Sq n => site p.1 p.2)
    {a b : T} (hab : a ≠ b) : Disjoint (Set.range (site a)) (Set.range (site b)) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  exact hab (congrArg Prod.fst (hs (a₁ := (b, q)) (a₂ := (a, p)) hq)).symm

variable {m : ℝ → (Sq n → ℝ) × Υ → Sq n → ℝ}

private theorem tile_map_at (hs : Function.Injective fun p : T × Sq n => site p.1 p.2)
    (y : T → ℝ) (w : (T → Υ) × TileField P) (a : T) (p : Sq n) :
    tile_map site m y w (site a p) = m (y a) (tile_loc site a w) p :=
  tile_glue_at hs _ _ a p

private theorem tile_map_off (y : T → ℝ) (w : (T → Υ) × TileField P) {i : Fin P × Fin P}
    (hi : ∀ a, i ∉ Set.range (site a)) : tile_map site m y w i = w.2 i :=
  tile_glue_off _ _ hi

private theorem tile_loc_map (hs : Function.Injective fun p : T × Sq n => site p.1 p.2)
    (y : T → ℝ) (w : (T → Υ) × TileField P) (a : T) :
    tile_loc site a (w.1, tile_map site m y w) = (m (y a) (tile_loc site a w), w.1 a) :=
  Prod.ext (funext fun p => tile_map_at hs y w a p) rfl

private theorem tile_loc_same (hm : ∀ w, m 0 w = w.1)
    (hs : Function.Injective fun p : T × Sq n => site p.1 p.2) {y : T → ℝ} {a : T} (ha : y a = 0)
    (w : (T → Υ) × TileField P) :
    tile_loc site a (w.1, tile_map site m y w) = tile_loc site a w := by
  rw [tile_loc_map hs, ha, hm]
  rfl

/-- Maps that move different squares one after the other. -/
private theorem tile_map_map (hm : ∀ w, m 0 w = w.1)
    (hs : Function.Injective fun p : T × Sq n => site p.1 p.2) {y y' : T → ℝ}
    (hy : ∀ a, y a = 0 ∨ y' a = 0) (w : (T → Υ) × TileField P) :
    tile_map site m y' (w.1, tile_map site m y w) = tile_map site m (fun a => y a + y' a) w := by
  funext i
  rcases tile_cases site i with ⟨a, p, rfl⟩ | hi
  · rw [tile_map_at hs, tile_map_at hs]
    rcases hy a with h | h
    · rw [tile_loc_same hm hs h, h, zero_add]
    · rw [h, add_zero, hm, tile_loc_map hs]
  · rw [tile_map_off _ _ hi, tile_map_off _ _ hi]
    exact tile_map_off _ _ hi

/-- The Euclidean distance of a glued vector is at most the sum of the distances on the squares. -/
private theorem tile_glue_len [Fintype T] [RCLike 𝕜]
    (hs : Function.Injective fun p : T × Sq n => site p.1 p.2) (g : T → Sq n → 𝕜)
    (x : Fin P × Fin P → 𝕜) :
    vlen (tile_glue site g x - x) ≤ ∑ a, vlen (g a - x ∘ site a) := by
  classical
  have h1 : ∑ i, ‖(tile_glue site g x - x) i‖ ^ 2 =
      ∑ a, ∑ p, ‖(g a - x ∘ site a) p‖ ^ 2 := by
    rw [← Fintype.sum_prod_type' (f := fun a p => ‖(g a - x ∘ site a) p‖ ^ 2)]
    refine (Fintype.sum_of_injective _ hs _ _ (fun i hi => ?_) fun p => ?_).symm
    · rw [Pi.sub_apply, tile_glue_off _ _ fun a ⟨p, hp⟩ => hi ⟨(a, p), hp⟩, sub_self, norm_zero,
        zero_pow two_ne_zero]
    · rw [Pi.sub_apply, Pi.sub_apply, tile_glue_at hs]
      rfl
  have h2 : ∀ a, 0 ≤ vlen (g a - x ∘ site a) := fun a => Real.sqrt_nonneg _
  have h3 : ∀ a, ∑ p, ‖(g a - x ∘ site a) p‖ ^ 2 = vlen (g a - x ∘ site a) ^ 2 := fun a =>
    (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
  rw [vlen, h1, Finset.sum_congr rfl fun a _ => h3 a]
  refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun a _ => h2 a, ?_⟩
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun a _ => h2 a

variable [MeasurableSpace Υ]

private theorem tile_dom_meas [Finite T] {D : Set ((Sq n → ℝ) × Υ)} (hD : MeasurableSet D) :
    MeasurableSet (tile_dom site D) := by
  have : tile_dom site D = ⋂ a, tile_loc site a ⁻¹' D := by
    ext w; simp [tile_dom]
  rw [this]
  exact MeasurableSet.iInter fun a => hD.preimage (tile_loc_meas site a)

end Glue

/-! ### The small maps of the tile -/

section Small

attribute [local instance] tile_std tile_tileGauss_prob

variable {T Υ : Type} {n P : ℕ} [MeasurableSpace Υ] {K ε : ℝ} {o : Sq n}
  {Dom : Set ((Sq n → ℝ) × Υ)} {m : ℝ → (Sq n → ℝ) × Υ → Sq n → ℝ} {j : ℝ → (Sq n → ℝ) × Υ → ℝ}
  {site : T → Sq n → Fin P × Fin P}

private theorem tile_small_one (h : Tile_Move K ε o Dom m j)
    (hs : Function.Injective fun p : T × Sq n => site p.1 p.2) (a : T) {δ : ℝ} (hδ : δ ≤ ε) :
    SmallMaps (K * δ) (Set.range (site a)) {y : ℝ | |y| ≤ δ}
      (tile_loc site a ⁻¹' Dom : Set ((T → Υ) × TileField P))
      (fun y w => Function.extend (site a) (m y (tile_loc site a w)) w.2)
      (fun y w => j y (tile_loc site a w)) := by
  have he := tile_one_inj hs a
  have hloc : Measurable (tile_loc (Υ := Υ) site a) := tile_loc_meas site a
  have hpair : Measurable fun w : ℝ × ((T → Υ) × TileField P) => (w.1, tile_loc site a w.2) :=
    measurable_fst.prodMk (hloc.comp measurable_snd)
  have hslice : ∀ (y : ℝ) (Y : Υ), Measurable fun X : Sq n → ℝ => (y, ((X, Y) : (Sq n → ℝ) × Υ)) :=
    fun y Y => measurable_const.prodMk (measurable_id.prodMk measurable_const)
  have hden : ∀ y : ℝ, |y| ≤ δ → ∀ ℓ : T → Υ, ∀ A ⊆ {x : TileField P | (ℓ, x) ∈
      (tile_loc site a ⁻¹' Dom : Set ((T → Υ) × TileField P))}, MeasurableSet A → _ :=
    fun y hy ℓ A hA hAm => tile_extend_density he
      (θ := fun X => m y (X, ℓ a)) (D := {X | (X, ℓ a) ∈ Dom})
      (q := fun X => ENNReal.ofReal (Real.exp (j y (X, ℓ a))))
      (h.meas_map.comp (hslice y (ℓ a))) (h.inj y (hy.trans hδ) (ℓ a))
      (Real.measurable_exp.comp (h.meas_jac.comp (hslice y (ℓ a)))).ennreal_ofReal
      (h.density y (hy.trans hδ) (ℓ a)) (fun x hx => hA hx) hAm
  refine
    { meas_adm := measurableSet_le continuous_abs.measurable measurable_const
      meas_dom := h.meas_dom.preimage hloc
      meas_map := tile_extend_meas he (h.meas_map.comp hpair) (measurable_snd.comp measurable_snd)
      meas_jac := h.meas_jac.comp hpair
      small := fun y hy w _ => ((h.move y _).2).trans (mul_le_mul_of_nonneg_left hy h.nonneg)
      inj := fun y hy ℓ => (hden y hy ℓ _ subset_rfl ?_).1
      density := fun y hy ℓ A hA hAm => (hden y hy ℓ A hA hAm).2
      fixed := fun y w i hi => Function.extend_apply' _ _ _ hi
      core := fun ℓ x x' hx => ?_ }
  · exact h.meas_dom.preimage (hloc.comp measurable_prodMk_left)
  · have e : tile_loc site a (ℓ, x) = tile_loc site a (ℓ, x') :=
      Prod.ext (funext fun p => hx _ ⟨p, rfl⟩) rfl
    refine ⟨by rw [Set.mem_preimage, Set.mem_preimage, e], fun y => ⟨by rw [e], ?_⟩⟩
    rintro _ ⟨p, rfl⟩
    rw [he.extend_apply, he.extend_apply, e]

private theorem tile_small_mono {Q : ℕ} {A L : Type*} [MeasurableSpace A] [MeasurableSpace L]
    {κ κ' : ℝ} {C C' : Set (Fin Q × Fin Q)} {adm : Set A} {D : Set (L × TileField Q)}
    {F : A → L × TileField Q → TileField Q} {i : A → L × TileField Q → ℝ}
    (h : SmallMaps κ C adm D F i) (hκ : κ ≤ κ') (hC : C ⊆ C') : SmallMaps κ' C' adm D F i := by
  refine { h with
    small := fun k hk w hw => (h.small k hk w hw).trans hκ
    fixed := fun k w i hi => h.fixed k w i fun hc => hi (hC hc)
    core := fun ℓ x x' hx => ?_ }
  obtain ⟨h1, h2⟩ := h.core ℓ x x' fun i hi => hx i (hC hi)
  refine ⟨h1, fun k => ⟨(h2 k).1, fun i hi => ?_⟩⟩
  by_cases hi' : i ∈ C
  · exact (h2 k).2 i hi'
  · rw [h.fixed k _ i hi', h.fixed k _ i hi']
    exact hx i hi

/-- All charts together are a family of small maps, with parameters `|y a| ≤ δ a`. -/
private theorem tile_small [Fintype T] [StandardBorelSpace Υ] (h : Tile_Move K ε o Dom m j)
    (hs : Function.Injective fun p : T × Sq n => site p.1 p.2) {δ : T → ℝ} (hδ : ∀ a, δ a ≤ ε)
    {κ : ℝ} (hκ : ∑ a, K * δ a ≤ κ) {C : Set (Fin P × Fin P)}
    (hC : ∀ a, Set.range (site a) ⊆ C) :
    SmallMaps κ C {y : T → ℝ | ∀ a, |y a| ≤ δ a} (tile_dom site Dom)
      (tile_map site m) (fun y w => ∑ a, j (y a) (tile_loc site a w)) := by
  have h1 := smallMaps_disjoint (fun a => K * δ a) (fun a => Set.range (site a))
    (fun a b hab => tile_sq_disjoint hs hab) (fun a => {y : ℝ | |y| ≤ δ a})
    (fun a => (tile_loc site a ⁻¹' Dom : Set ((T → Υ) × TileField P)))
    (fun a y w => Function.extend (site a) (m y (tile_loc site a w)) w.2)
    (fun a y w => j y (tile_loc site a w)) fun a => tile_small_one h hs a (hδ a)
  have h2 := tile_small_mono h1 hκ (Set.iUnion_subset hC)
  have e1 : (⋂ a, (tile_loc site a ⁻¹' Dom : Set ((T → Υ) × TileField P))) =
      tile_dom site Dom := by
    ext w; simp [tile_dom]
  have e2 : (fun (k : T → ℝ) (w : (T → Υ) × TileField P) i => w.2 i +
      ∑ a, (Function.extend (site a) (m (k a) (tile_loc site a w)) w.2 i - w.2 i)) =
      tile_map site m := by
    funext y w i
    rcases tile_cases site i with ⟨a, p, rfl⟩ | hi
    · rw [tile_map_at hs, Finset.sum_eq_single a, (tile_one_inj hs a).extend_apply]
      · ring
      · intro b _ hb
        rw [Function.extend_apply', sub_self]
        rintro ⟨q, hq⟩
        exact hb (congrArg Prod.fst (hs (a₁ := (b, q)) (a₂ := (a, p)) hq))
      · exact fun h => absurd (Finset.mem_univ a) h
    · rw [tile_map_off _ _ hi, Finset.sum_eq_zero, add_zero]
      intro a _
      rw [Function.extend_apply' _ _ _ (hi a), sub_self]
  rw [e1, e2] at h2
  exact h2

end Small

/-! ### The output densities -/

section Dens

attribute [local instance] tile_std tile_tileGauss_prob

variable {L : Type} [MeasurableSpace L] {Q : ℕ} {π : Measure L} [IsProbabilityMeasure π]
  {D : Set (L × TileField Q)}

/-- The density of the image under a family of small maps, as a real function that is zero at the
parameters outside `adm`. -/
private theorem tile_out {K₀ K : Type} [MeasurableSpace K₀] [StandardBorelSpace K₀]
    [MeasurableSpace K] [StandardBorelSpace L] {κ Λ : ℝ} {C : Set (Fin Q × Fin Q)} {adm₀ : Set K₀}
    {F : K₀ → L × TileField Q → TileField Q} {i : K₀ → L × TileField Q → ℝ}
    (h : SmallMaps κ C adm₀ D F i) (hΛ : 0 ≤ Λ) {g : L × TileField Q → ENNReal}
    (hg : Measurable g) (hgΛ : ∀ w, g w ≤ ENNReal.ofReal Λ) (hgD : ∀ w ∉ D, g w = 0)
    (hgC : ∀ ℓ x x', (∀ i ∈ C, x i = x' i) → g (ℓ, x) = g (ℓ, x')) {adm : Set K}
    (hadm : MeasurableSet adm) {sh : K → K₀} (hsh : Measurable sh)
    (hsa : ∀ k ∈ adm, sh k ∈ adm₀) :
    ∃ out : K → L → TileField Q → ℝ,
      (Measurable fun w : K × (L × TileField Q) => out w.1 w.2.1 w.2.2) ∧
      (∀ k ℓ x, 0 ≤ out k ℓ x ∧ out k ℓ x ≤ Real.exp κ * Λ) ∧
      (∀ k ℓ x x', (∀ i ∈ C, x i = x' i) → out k ℓ x = out k ℓ x') ∧
      (∀ k ∈ adm, ∀ w ∈ D, out k w.1 (F (sh k) w) = (g w).toReal * Real.exp (-i (sh k) w)) ∧
      (∀ k ℓ z, (k ∈ adm → ∀ x, (ℓ, x) ∈ D → F (sh k) (ℓ, x) ≠ z) → out k ℓ z = 0) ∧
      ∀ k ∈ adm, ((π.prod (tileGauss Q)).withDensity g).map (fun w => (w.1, F (sh k) w)) =
        (π.prod (tileGauss Q)).withDensity fun w => ENNReal.ofReal (out k w.1 w.2) := by
  classical
  obtain ⟨q', m1, m2, m3, m4, m5, m6⟩ := image_density h π hΛ g hg hgΛ hgD hgC
  have hfin : ∀ w, q' w ≠ ⊤ := fun w => ((m2 w).trans_lt ENNReal.ofReal_lt_top).ne
  have hexp : 0 ≤ Real.exp κ * Λ := mul_nonneg (Real.exp_nonneg _) hΛ
  refine ⟨fun k ℓ x => if k ∈ adm then (q' (sh k, ℓ, x)).toReal else 0, ?_, fun k ℓ x => ?_,
    fun k ℓ x x' hx => ?_, fun k hk w hw => ?_, fun k ℓ z hz => ?_, fun k hk => ?_⟩
  · refine Measurable.ite (hadm.preimage measurable_fst) ?_ measurable_const
    exact (m1.comp ((hsh.comp measurable_fst).prodMk measurable_snd)).ennreal_toReal
  · dsimp only
    split_ifs
    · exact ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal hexp (m2 _)⟩
    · exact ⟨le_rfl, hexp⟩
  · dsimp only
    rw [m3 (sh k) ℓ x x' hx]
  · dsimp only
    rw [ite_eq_left hk, m4 (sh k) (hsa k hk) w hw, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  · dsimp only
    by_cases hk : k ∈ adm
    · rw [ite_eq_left hk, m5 (sh k) (hsa k hk) ℓ z (hz hk), ENNReal.toReal_zero]
    · rw [ite_eq_right hk]
  · rw [m6 (sh k) (hsa k hk)]
    refine congrArg _ (funext fun w => ?_)
    dsimp only
    rw [ite_eq_left hk, ENNReal.ofReal_toReal (hfin _)]

/-- A map with an independent parameter: the density of the joint image is the density at fixed
parameter. -/
private theorem tile_fiber {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
    {β : Measure (L × TileField Q)} [SFinite β] {g : Θ → L × TileField Q → ENNReal}
    {F : Θ → L × TileField Q → TileField Q}
    (hg : Measurable fun w : Θ × (L × TileField Q) => g w.1 w.2)
    (hF : Measurable fun w : Θ × (L × TileField Q) => F w.1 w.2)
    (h : ∀ᵐ θ ∂ν, β.map (fun w => (w.1, F θ w)) = (π.prod (tileGauss Q)).withDensity (g θ)) :
    ((π.prod ν).prod (tileGauss Q)).withDensity (fun w => g w.1.2 (w.1.1, w.2)) =
      (β.prod ν).map fun w => ((w.1.1, w.2), F w.2 w.1) := by
  have mT : Measurable fun w : (L × TileField Q) × Θ => ((w.1.1, w.2), F w.2 w.1) :=
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      (hF.comp measurable_swap)
  have mg : Measurable fun w : (L × Θ) × TileField Q => g w.1.2 (w.1.1, w.2) :=
    hg.comp ((measurable_snd.comp measurable_fst).prodMk
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  have mgs : ∀ θ, Measurable (g θ) := fun θ => hg.comp measurable_prodMk_left
  have mφs : ∀ θ, Measurable fun w : L × TileField Q => φ ((w.1, θ), w.2) := fun θ =>
    hφ.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  have mφ' : Measurable fun w : (L × TileField Q) × Θ => φ ((w.1.1, w.2), F w.2 w.1) := hφ.comp mT
  have mφ'' : Measurable fun w : (L × Θ) × TileField Q => g w.1.2 (w.1.1, w.2) * φ w := mg.mul hφ
  have mφ3 : Measurable fun w : Θ × (L × TileField Q) =>
      g w.1 w.2 * φ ((w.2.1, w.1), w.2.2) :=
    hg.mul (hφ.comp (((measurable_fst.comp measurable_snd).prodMk measurable_fst).prodMk
      (measurable_snd.comp measurable_snd)))
  rw [lintegral_map hφ mT, lintegral_withDensity_eq_lintegral_mul _ mg hφ,
    lintegral_prod_symm _ mφ'.aemeasurable]
  have right : ∫⁻ θ, ∫⁻ w, φ ((w.1, θ), F θ w) ∂β ∂ν =
      ∫⁻ θ, ∫⁻ w, g θ w * φ ((w.1, θ), w.2) ∂π.prod (tileGauss Q) ∂ν := by
    refine lintegral_congr_ae ?_
    filter_upwards [h] with θ hθ
    have mFθ : Measurable fun w : L × TileField Q => (w.1, F θ w) :=
      measurable_fst.prodMk (hF.comp measurable_prodMk_left)
    have e1 := lintegral_map (μ := β) (mφs θ) mFθ
    rw [hθ, lintegral_withDensity_eq_lintegral_mul _ (mgs θ) (mφs θ)] at e1
    exact e1.symm
  rw [right]
  change ∫⁻ w, g w.1.2 (w.1.1, w.2) * φ w ∂(π.prod ν).prod (tileGauss Q) = _
  rw [lintegral_prod _ mφ''.aemeasurable, lintegral_prod_symm _
    (mφ''.lintegral_prod_right').aemeasurable]
  refine lintegral_congr fun θ => ?_
  exact (lintegral_prod _ (mφ3.comp measurable_prodMk_left).aemeasurable).symm

private theorem tile_cube (J : Type) [Fintype J] :
    ∀ᵐ θ ∂cubeLaw J, ∀ j, |θ j| ≤ 1 := by
  refine ae_all_iff.2 fun j => ?_
  have h1 : ∀ᵐ x ∂jitter, |x| ≤ 1 := by
    unfold jitter
    refine Measure.ae_smul_measure ?_ _
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact abs_le.2 hx
  have : IsFiniteMeasure jitter := ⟨by
    rw [jitter, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul]
    exact ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top⟩
  exact (Measure.quasiMeasurePreserving_eval (fun _ : J => jitter) j).ae h1

end Dens

/-! ### The tile with pins -/

section Pin

attribute [local instance] tile_std tile_tileGauss_prob

variable {J Υ : Type} [Fintype J] [MeasurableSpace Υ] {n b q : ℕ}

/-- The perturbations of the pencils at the pins and at the centre for the shifts `t j` and `y` of
`H`. -/
def tile_ys (t : J → ℝ) (y : ℝ) : Option J → ℝ
  | none => -y
  | some j => -t j

/-- The tile with the charts on the squares `site a`: the square of the pin `j` for `a = some j`,
the central square for `a = none`. The labels are the sketches. -/
def tile_pin (μ : Measure Υ) (site : Option J → Sq n → Fin (b * q) × Fin (b * q))
    (m : ℝ → (Sq n → ℝ) × Υ → Sq n → ℝ) (pos : J → Fin (b * q) × Fin (b * q)) (amp : ℝ)
    (g : (Option J → Υ) × TileField (b * q) → ENNReal)
    (out : (J → ℝ) × ℝ → (Option J → Υ) → TileField (b * q) → ℝ) : PinTile b q where
  Sk := Option J → Υ
  skLaw := Measure.pi fun _ => μ
  J := J
  pos := pos
  amp := amp
  baseDens := g
  region := ⋃ j, Set.range (site (some j))
  pinMap t := tile_map site m (tile_ys t 0)
  cenMap y := tile_map site m (tile_ys (fun _ => 0) y)
  out := out

omit [Fintype J] in
private theorem tile_ys_add (t : J → ℝ) (y : ℝ) :
    (fun a => tile_ys t 0 a + tile_ys (fun _ => 0) y a) = tile_ys t y := by
  funext a
  cases a <;> simp [tile_ys]

omit [Fintype J] in
private theorem tile_ys_or (t : J → ℝ) (y : ℝ) (a : Option J) :
    tile_ys t 0 a = 0 ∨ tile_ys (fun _ => 0) y a = 0 := by
  cases a <;> simp [tile_ys]

omit [Fintype J] in
private theorem tile_ys_meas {Ω : Type*} [MeasurableSpace Ω] {t : Ω → J → ℝ} {y : Ω → ℝ}
    (ht : Measurable t) (hy : Measurable y) : Measurable fun w => tile_ys (t w) (y w) := by
  refine measurable_pi_iff.2 fun a => ?_
  cases a with
  | none => exact hy.neg
  | some j => exact ((measurable_pi_apply j).comp ht).neg

variable {K ε : ℝ} {o : Sq n} {Dom : Set ((Sq n → ℝ) × Υ)}
  {m : ℝ → (Sq n → ℝ) × Υ → Sq n → ℝ} {jac : ℝ → (Sq n → ℝ) × Υ → ℝ}
  {site : Option J → Sq n → Fin (b * q) × Fin (b * q)}

omit [Fintype J] in
private theorem tile_map_meas (h : Tile_Move K ε o Dom m jac)
    (hs : Function.Injective fun p : Option J × Sq n => site p.1 p.2) :
    Measurable fun w : (Option J → ℝ) × ((Option J → Υ) × TileField (b * q)) =>
      tile_map site m w.1 w.2 := by
  refine tile_extend_meas (Ω := (Option J → ℝ) × ((Option J → Υ) × TileField (b * q)))
    (e := fun p : Option J × Sq n => site p.1 p.2)
    (g := fun w p => m (w.1 p.1) (tile_loc site p.1 w.2) p.2) (x := fun w => w.2.2) hs ?_
    (measurable_snd.comp measurable_snd)
  refine measurable_pi_iff.2 fun p => ?_
  have h1 : Measurable fun w : (Option J → ℝ) × ((Option J → Υ) × TileField (b * q)) =>
      (w.1 p.1, tile_loc site p.1 w.2) :=
    ((measurable_pi_apply p.1).comp measurable_fst).prodMk
      ((tile_loc_meas site p.1).comp measurable_snd)
  have h2 : Measurable fun w : (Option J → ℝ) × ((Option J → Υ) × TileField (b * q)) =>
      m (w.1 p.1) (tile_loc site p.1 w.2) := h.meas_map.comp h1
  exact (measurable_pi_apply p.2).comp h2

private theorem tile_snd_density {L : Type} [MeasurableSpace L] {Q : ℕ} (π : Measure L)
    [IsProbabilityMeasure π] {G : L × TileField Q → ENNReal} (hG : Measurable G) :
    ((π.prod (tileGauss Q)).withDensity G).map Prod.snd =
      (tileGauss Q).withDensity fun x => ∫⁻ ℓ, G (ℓ, x) ∂π := by
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  have m1 : Measurable fun w : L × TileField Q => φ w.2 := hφ.comp measurable_snd
  have m2 : Measurable fun w : L × TileField Q => G w * φ w.2 := hG.mul m1
  have m3 : Measurable fun x : TileField Q => ∫⁻ ℓ, G (ℓ, x) ∂π := hG.lintegral_prod_left'
  rw [lintegral_map hφ measurable_snd, lintegral_withDensity_eq_lintegral_mul _ hG m1,
    lintegral_withDensity_eq_lintegral_mul _ m3 hφ]
  change ∫⁻ w, G w * φ w.2 ∂π.prod (tileGauss Q) = _
  rw [lintegral_prod_symm _ m2.aemeasurable]
  refine lintegral_congr fun x => ?_
  have m4 : Measurable fun ℓ => G (ℓ, x) := hG.comp measurable_prodMk_right
  exact lintegral_mul_const (φ x) m4

variable {μ : Measure Υ} [IsProbabilityMeasure μ] {pos : J → Fin (b * q) × Fin (b * q)} {amp : ℝ}
  {g : (Option J → Υ) × TileField (b * q) → ENNReal}
  {out : (J → ℝ) × ℝ → (Option J → Υ) → TileField (b * q) → ℝ}

/-- The output laws at fixed uniform variables and central shift. -/
def tile_IsOut (μ : Measure Υ) (site : Option J → Sq n → Fin (b * q) × Fin (b * q))
    (m : ℝ → (Sq n → ℝ) × Υ → Sq n → ℝ) (amp R : ℝ)
    (g : (Option J → Υ) × TileField (b * q) → ENNReal)
    (out : (J → ℝ) × ℝ → (Option J → Υ) → TileField (b * q) → ℝ) : Prop :=
  ∀ θ : J → ℝ, (∀ j, |θ j| ≤ 1) → ∀ y : ℝ, |y| ≤ R →
    (((Measure.pi fun _ : Option J => μ).prod (tileGauss (b * q))).withDensity g).map
      (fun w => (w.1, tile_map site m (tile_ys (fun j => amp * θ j) y) w)) =
    ((Measure.pi fun _ : Option J => μ).prod (tileGauss (b * q))).withDensity
      fun w => ENNReal.ofReal (out (θ, y) w.1 w.2)

private theorem tile_joint (h : Tile_Move K ε o Dom m jac)
    (hs : Function.Injective fun p : Option J × Sq n => site p.1 p.2)
    (hgm : ((Measure.pi fun _ : Option J => μ).prod (tileGauss (b * q))).withDensity g Set.univ = 1)
    (hout : Measurable fun w : ((J → ℝ) × ℝ) × ((Option J → Υ) × TileField (b * q)) =>
      out w.1 w.2.1 w.2.2) {R : ℝ} (hO : tile_IsOut μ site m amp R g out) {y : ℝ} (hy : |y| ≤ R) :
    (((Measure.pi fun _ : Option J => μ).prod (cubeLaw J)).prod (tileGauss (b * q))).withDensity
        (fun w => ENNReal.ofReal (out (w.1.2, y) w.1.1 w.2)) =
      ((((Measure.pi fun _ : Option J => μ).prod (tileGauss (b * q))).withDensity g).prod
        (cubeLaw J)).map fun w =>
          ((w.1.1, w.2), tile_map site m (tile_ys (fun j => amp * w.2 j) y) w.1) := by
  have : IsProbabilityMeasure
      (((Measure.pi fun _ : Option J => μ).prod (tileGauss (b * q))).withDensity g) := ⟨hgm⟩
  refine tile_fiber (g := fun θ w => ENNReal.ofReal (out (θ, y) w.1 w.2))
    (F := fun θ w => tile_map site m (tile_ys (fun j => amp * θ j) y) w) ?_ ?_ ?_
  · exact (hout.comp ((measurable_fst.prodMk measurable_const).prodMk
      measurable_snd)).ennreal_ofReal
  · refine (tile_map_meas h hs).comp (Measurable.prodMk (tile_ys_meas ?_ measurable_const)
      measurable_snd)
    refine measurable_pi_iff.2 fun j => Measurable.const_mul ?_ amp
    exact (measurable_pi_apply j).comp measurable_fst
  · filter_upwards [tile_cube J] with θ hθ
    exact hO θ hθ y hy

/-- The law on presence is the image of the base law and of the cube. -/
private theorem tile_present (h : Tile_Move K ε o Dom m jac)
    (hs : Function.Injective fun p : Option J × Sq n => site p.1 p.2)
    (hgm : ((Measure.pi fun _ : Option J => μ).prod (tileGauss (b * q))).withDensity g Set.univ = 1)
    (hout : Measurable fun w : ((J → ℝ) × ℝ) × ((Option J → Υ) × TileField (b * q)) =>
      out w.1 w.2.1 w.2.2) {R : ℝ} (hR : 0 ≤ R) (hO : tile_IsOut μ site m amp R g out) :
    (tile_pin μ site m pos amp g out).toTile.present =
      ((tile_pin μ site m pos amp g out).base.prod (cubeLaw J)).map fun w =>
        ((w.1.1, w.2), (tile_pin μ site m pos amp g out).pinMap (fun j => amp * w.2 j) w.1) :=
  tile_joint h hs hgm hout hO (y := 0) (abs_zero.trans_le hR)

end Pin

section Law

attribute [local instance] tile_std tile_tileGauss_prob

variable {J Υ : Type} [Fintype J] [MeasurableSpace Υ] {b q : ℕ} [NeZero b] [NeZero q]
  {s : TileScale}
  {K ε : ℝ} {Dom Sk : Set ((Sq (chartSide s) → ℝ) × Υ)}
  {m : ℝ → (Sq (chartSide s) → ℝ) × Υ → Sq (chartSide s) → ℝ}
  {jac : ℝ → (Sq (chartSide s) → ℝ) × Υ → ℝ}
  {site : Option J → Sq (chartSide s) → Fin (b * q) × Fin (b * q)}
  {μ : Measure Υ} [IsProbabilityMeasure μ] {pos : J → Fin (b * q) × Fin (b * q)} {amp : ℝ}
  {g : (Option J → Υ) × TileField (b * q) → ENNReal}
  {out : (J → ℝ) × ℝ → (Option J → Υ) → TileField (b * q) → ℝ}

/-- The central map moves the central part of the central square by at most `K |y|`. -/
private theorem tile_cen_moves (h : Tile_Move K ε (chartMid s) Dom m jac)
    (hs : Function.Injective fun p : Option J × Sq (chartSide s) => site p.1 p.2)
    (hsc : site none = chartSite b q s)
    (hr : s.rc + 1 ≤ b / 2 * q ∧ b / 2 * q + s.rc + 2 ≤ b * q) (hc : 16 * s.chartN ≤ s.rc) (y : ℝ)
    (w : (Option J → Υ) × TileField (b * q)) :
    (∀ i ∉ tileSquare b q (4 * s.chartN), tile_map site m (tile_ys (fun _ => 0) y) w i = w.2 i) ∧
      vlen (tile_map site m (tile_ys (fun _ => 0) y) w - w.2) ≤ K * |y| := by
  have h0 : ∀ (j : J), tile_ys (fun _ : J => (0 : ℝ)) y (some j) = 0 := fun j => by simp [tile_ys]
  constructor
  · intro i hi
    rcases tile_cases site i with ⟨a, p, rfl⟩ | hi'
    · rw [tile_map_at hs]
      cases a with
      | none =>
        refine h.supp _ _ _ fun hp => hi ?_
        rw [hsc]
        exact ((chartSite_spec hr hc).2.2.2.2 p).1 hp
      | some j =>
        rw [h0, h.zero]
        rfl
    · exact tile_map_off _ _ hi'
  · refine (tile_glue_len hs _ _).trans ?_
    rw [Fintype.sum_option, Finset.sum_eq_zero, add_zero]
    · have h1 := (h.move (-y) (tile_loc site none w)).1
      rw [abs_neg] at h1
      exact h1
    · intro j _
      rw [h0, h.zero]
      simp [tile_loc, vlen]

private theorem tile_tileLaw (h : Tile_Move K ε (chartMid s) Dom m jac)
    (hs : Function.Injective fun p : Option J × Sq (chartSide s) => site p.1 p.2)
    (hsc : site none = chartSite b q s)
    (hr : s.rc + 1 ≤ b / 2 * q ∧ b / 2 * q + s.rc + 2 ≤ b * q) (hc : 16 * s.chartN ≤ s.rc)
    (hM : 0 < s.M) (hp : 0 < s.p) (hp' : s.p' = 0) (hσ' : s.σ' = 0) (hΛ' : s.Λ' = 1)
    (hΛ : 0 ≤ s.Λ) (hsm : s.p * s.Λ ≤ 1 / 2) (hf : s.IsFine) (hR0 : 0 ≤ s.R) (hRε : s.R ≤ ε)
    (hKΘ : K ≤ s.v ^ s.CΘ)
    (hgm : ((Measure.pi fun _ : Option J => μ).prod (tileGauss (b * q))).withDensity g Set.univ = 1)
    (hout : Measurable fun w : ((J → ℝ) × ℝ) × ((Option J → Υ) × TileField (b * q)) =>
      out w.1 w.2.1 w.2.2)
    (hob : ∀ k ℓ x, 0 ≤ out k ℓ x ∧ out k ℓ x ≤ s.Λ)
    (hoc : ∀ k ℓ x x', (∀ i ∈ tileSquare b q s.rc, x i = x' i) → out k ℓ x = out k ℓ x')
    (hO : tile_IsOut μ site m amp s.R g out)
    (hSm : MeasurableSet (Dom ∩ Sk))
    (hSk : ((Measure.pi fun _ : Option J => μ).prod (tileGauss (b * q))).withDensity g
      {w | tile_loc site none w ∉ Dom ∩ Sk} ≤ ENNReal.ofReal (Real.exp (-(s.a₀ * s.v))))
    (hext : ∀ w ∈ Dom ∩ Sk, ∀ y : ℝ, |y| ≤ ε →
      IsUnit (chartPencil s.M (4 - s.E) (chartSide s) (m y w)).det ∧
      IsUnit (chartPencil s.M (4 - s.E) (chartSide s) w.1 + y • pointProj ℝ (chartMid s)).det ∧
      OpLe (schurS (bdry ℝ (chartSide s)) (chartPencil s.M (4 - s.E) (chartSide s) (m y w)) -
        schurS (bdry ℝ (chartSide s)) (chartPencil s.M (4 - s.E) (chartSide s) w.1 +
          y • pointProj ℝ (chartMid s))) (Real.exp (-(s.a₀ * s.v)))) :
    (tile_pin μ site m pos amp g out).toTile.IsTileLaw s := by
  have hβ : IsProbabilityMeasure
      (((Measure.pi fun _ : Option J => μ).prod (tileGauss (b * q))).withDensity g) := ⟨hgm⟩
  set t := (tile_pin μ site m pos amp g out).toTile with ht
  set π : Measure ((Option J → Υ) × (J → ℝ)) :=
    (Measure.pi fun _ : Option J => μ).prod (cubeLaw J) with hπ
  have hpr : t.present = ((((Measure.pi fun _ : Option J => μ).prod
      (tileGauss (b * q))).withDensity g).prod (cubeLaw J)).map fun w =>
        ((w.1.1, w.2), tile_map site m (tile_ys (fun j => amp * w.2 j) 0) w.1) :=
    tile_present (pos := pos) h hs hgm hout hR0 hO
  have hmap := tile_map_meas h hs
  have hswap : ∀ y : ℝ, Measurable fun w : ((Option J → Υ) × (J → ℝ)) × TileField (b * q) =>
      (((w.1.2, y) : (J → ℝ) × ℝ), ((w.1.1, w.2) : (Option J → Υ) × TileField (b * q))) :=
    fun y => ((measurable_snd.comp measurable_fst).prodMk measurable_const).prodMk
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hpinM : Measurable fun w : ((Option J → Υ) × TileField (b * q)) × (J → ℝ) =>
      ((w.1.1, w.2), tile_map site m (tile_ys (fun j => amp * w.2 j) 0) w.1) := by
    refine ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk (hmap.comp
      (Measurable.prodMk (tile_ys_meas ?_ measurable_const) measurable_fst))
    refine measurable_pi_iff.2 fun j => Measurable.const_mul ?_ amp
    exact (measurable_pi_apply j).comp measurable_snd
  have hprA : ∀ A : Set (((Option J → Υ) × (J → ℝ)) × TileField (b * q)), MeasurableSet A →
      t.present A = ((((Measure.pi fun _ : Option J => μ).prod
        (tileGauss (b * q))).withDensity g).prod (cubeLaw J)) ((fun w =>
        ((w.1.1, w.2), tile_map site m (tile_ys (fun j => amp * w.2 j) 0) w.1)) ⁻¹' A) :=
    fun A hA => (congrArg (fun ν : Measure (((Option J → Υ) × (J → ℝ)) × TileField (b * q)) => ν A)
      hpr).trans (Measure.map_apply hpinM hA)
  have hcen : Measurable fun w : (((Option J → Υ) × (J → ℝ)) × TileField (b * q)) × ℝ =>
      tile_map site m (tile_ys (fun _ => 0) w.2) (w.1.1.1, w.1.2) :=
    hmap.comp ((tile_ys_meas measurable_const measurable_snd).prodMk
      ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
        (measurable_snd.comp measurable_fst)))
  have hint : ∀ (y : ℝ) (x : TileField (b * q)),
      Integrable (fun ℓ : (Option J → Υ) × (J → ℝ) => out (ℓ.2, y) ℓ.1 x) π := fun y x =>
    Integrable.of_bound ((hout.comp (hswap y)).comp measurable_prodMk_right).aestronglyMeasurable
      s.Λ (Filter.Eventually.of_forall fun ℓ => by
        rw [Real.norm_of_nonneg (hob _ _ _).1]; exact (hob _ _ _).2)
  refine
    { M_pos := hM
      p_pos := hp
      late_nonneg := ⟨hp'.ge, hσ'.ge⟩
      dens_nonneg := ⟨hΛ, by rw [hΛ']; exact zero_le_one⟩
      small := by rw [hp', zero_mul, add_zero]; exact hsm
      room := hr
      chart_core := hc
      prior := inferInstanceAs (IsProbabilityMeasure π)
      meas_dens := (hout.comp (hswap 0)).ennreal_ofReal
      sup_dens := fun w => ENNReal.ofReal_le_ofReal (hob _ _ _).2
      mass := ?_
      core_dens := fun ℓ x x' hx => congrArg ENNReal.ofReal (hoc _ _ x x' hx)
      meas_chg := hcen
      meas_shift := ?_
      sup_shift := fun y _ x => ENNReal.ofReal_le_ofReal ?_
      core_shift := fun y _ x x' hx => ?_
      shift_law := fun y hy => ?_
      literal := fun h => absurd hf h
      moves := fun _ ℓ y x hy => ?_
      exterior := fun _ => ?_
      meas_late := ⟨measurable_const, measurable_const⟩
      sup_late := fun x => ?_
      mass_late := ?_
      core_late := fun x x' _ => ⟨rfl, rfl⟩ }
  · refine (hprA _ MeasurableSet.univ).trans ?_
    rw [Set.preimage_univ]
    exact measure_univ
  · have hsw : Measurable fun p : (ℝ × TileField (b * q)) × ((Option J → Υ) × (J → ℝ)) =>
        (((p.2.2, p.1.1) : (J → ℝ) × ℝ), ((p.2.1, p.1.2) : (Option J → Υ) × TileField (b * q))) :=
      ((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_fst)).prodMk
        ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_fst))
    have h2 : StronglyMeasurable (Function.uncurry fun (w : ℝ × TileField (b * q))
        (ℓ : (Option J → Υ) × (J → ℝ)) => out (ℓ.2, w.1) ℓ.1 w.2) :=
      (hout.comp hsw).stronglyMeasurable
    have h3 : Measurable fun w : ℝ × TileField (b * q) => ∫ ℓ, out (ℓ.2, w.1) ℓ.1 w.2 ∂π :=
      h2.integral_prod_right.measurable
    exact h3.ennreal_ofReal
  · refine (integral_mono (hint y x) (integrable_const s.Λ) fun ℓ => (hob _ _ _).2).trans ?_
    simp
  · refine congrArg ENNReal.ofReal (integral_congr_ae (Filter.Eventually.of_forall fun ℓ => ?_))
    exact hoc _ _ x x' hx
  · have h1 := tile_joint h hs hgm hout hO hy
    have h2 := congrArg (Measure.map Prod.snd) h1
    have h0 : Measurable fun w : ((Option J → Υ) × (J → ℝ)) × TileField (b * q) =>
        ENNReal.ofReal (out (w.1.2, y) w.1.1 w.2) := (hout.comp (hswap y)).ennreal_ofReal
    rw [tile_snd_density _ h0, Measure.map_map measurable_snd ?_] at h2
    · have h3 : Measurable fun w : ((Option J → Υ) × (J → ℝ)) × TileField (b * q) =>
          tile_map site m (tile_ys (fun _ => 0) y) (w.1.1, w.2) :=
        hcen.comp measurable_prodMk_right
      rw [hpr]
      refine (Measure.map_map h3 hpinM).trans ?_
      refine Eq.trans ?_ (h2.symm.trans ?_)
      · congr 1
        funext w
        change tile_map site m (tile_ys (fun _ => 0) y) (w.1.1, tile_map site m
          (tile_ys (fun j => amp * w.2 j) 0) w.1) = _
        rw [tile_map_map h.zero hs (tile_ys_or _ y), tile_ys_add]
        rfl
      · refine congrArg _ (funext fun x => ?_)
        exact (ofReal_integral_eq_lintegral_ofReal (hint y x)
          (Filter.Eventually.of_forall fun ℓ => (hob _ _ _).1)).symm
    · refine ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk (hmap.comp
        (Measurable.prodMk (tile_ys_meas ?_ measurable_const) measurable_fst))
      refine measurable_pi_iff.2 fun j => Measurable.const_mul ?_ amp
      exact (measurable_pi_apply j).comp measurable_snd
  · obtain ⟨h1, h2⟩ := tile_cen_moves h hs hsc hr hc y (ℓ.1, x)
    refine ⟨h1, le_trans (le_of_eq ?_) (h2.trans (mul_le_mul_of_nonneg_right hKΘ (abs_nonneg _)))⟩
    rw [vlen]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => ?_)
    rw [Real.norm_eq_abs, sq_abs]
    rfl
  · have hm1 : Measurable fun w : ((Option J → Υ) × (J → ℝ)) × TileField (b * q) =>
        tile_loc site none (w.1.1, w.2) := (tile_loc_meas site none).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    set B : Set (((Option J → Υ) × (J → ℝ)) × TileField (b * q)) :=
      {w | tile_loc site none (w.1.1, w.2) ∉ Dom ∩ Sk} with hBd
    have hB : MeasurableSet B := hm1 hSm.compl
    refine (measure_mono (μ := t.present) (t := B) ?_).trans ?_
    · intro w hw hc'
      refine hw ?_
      refine (exteriorOK_chart hr hc t w.1 w.2).2 fun y hy => ?_
      have hy' : |-y| ≤ ε := by rw [abs_neg]; exact hy.trans hRε
      have h1 := hext _ hc' (-y) hy'
      have e1 : t.chg w.1 y w.2 ∘ chartSite b q s = m (-y) (tile_loc site none (w.1.1, w.2)) := by
        rw [← hsc]
        exact funext fun p => tile_map_at hs _ _ none p
      have e2 : (tile_loc site none (w.1.1, w.2)).1 = w.2 ∘ chartSite b q s := by rw [← hsc]; rfl
      rw [e2, neg_smul, ← sub_eq_add_neg] at h1
      dsimp only
      rw [e1]
      exact h1
    · refine (hprA B hB).trans_le ?_
      have e : (fun w : ((Option J → Υ) × TileField (b * q)) × (J → ℝ) =>
          ((w.1.1, w.2), tile_map site m (tile_ys (fun j => amp * w.2 j) 0) w.1)) ⁻¹' B =
          {w | tile_loc site none w ∉ Dom ∩ Sk} ×ˢ Set.univ := by
        ext w
        simp only [hBd, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, and_true]
        rw [tile_loc_same h.zero hs (by simp [tile_ys])]
      refine (congrArg _ e).trans_le ?_
      refine (Measure.prod_prod (μ := ((Measure.pi fun _ : Option J => μ).prod
        (tileGauss (b * q))).withDensity g) (ν := cubeLaw J) _ _).trans_le ?_
      rw [measure_univ, mul_one]
      exact hSk
  · rw [hΛ', ENNReal.ofReal_one]
    exact ⟨le_rfl, le_rfl⟩
  · have e : ∫⁻ _, (1 : ENNReal) ∂tileGauss (b * q) = 1 := by simp
    exact ⟨e, e⟩

end Law

/-! ### Matrices between the squares and the outside -/

section Block

variable {Q n : ℕ} {J : Type} [Fintype J]

private theorem tile_vlen_norm {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    vlen v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ ι)‖ := (EuclideanSpace.norm_eq _).symm

private theorem tile_opLe_add {ι κ : Type*} [Fintype ι] [Fintype κ] {A B : Matrix ι κ ℝ} {a b : ℝ}
    (hA : OpLe A a) (hB : OpLe B b) : OpLe (A + B) (a + b) := by
  intro v
  have h : vlen ((A + B).mulVec v) ≤ vlen (A.mulVec v) + vlen (B.mulVec v) := by
    rw [Matrix.add_mulVec, tile_vlen_norm, tile_vlen_norm, tile_vlen_norm, WithLp.toLp_add]
    exact norm_add_le _ _
  linarith [hA v, hB v]

private theorem tile_opLe_sum {ι κ : Type*} [Fintype ι] [Fintype κ] {A : J → Matrix ι κ ℝ} {a : ℝ}
    (hA : ∀ j, OpLe (A j) a) : OpLe (∑ j, A j) (Fintype.card J * a) := by
  classical
  have h : ∀ F : Finset J, OpLe (∑ j ∈ F, A j) (F.card * a) := by
    intro F
    induction F using Finset.induction_on with
    | empty => intro v; simp [vlen]
    | insert j F hj ih =>
      rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
      have := tile_opLe_add (hA j) ih
      convert this using 1
      push_cast
      ring
  exact h Finset.univ

private theorem tile_opLe_neg {ι κ : Type*} [Fintype ι] [Fintype κ] {A : Matrix ι κ ℝ} {a : ℝ}
    (hA : OpLe A a) : OpLe (-A) a := by
  intro v
  rw [Matrix.neg_mulVec, tile_vlen_norm, WithLp.toLp_neg, norm_neg, ← tile_vlen_norm]
  exact hA v

private theorem tile_opLe_mono {ι κ : Type*} [Fintype ι] [Fintype κ] {A : Matrix ι κ ℝ} {a b : ℝ}
    (hA : OpLe A a) (h : a ≤ b) : OpLe A b := fun v =>
  (hA v).trans (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _))

private theorem tile_hop_symm (i i' : Fin Q × Fin Q) : tileHop Q i i' = tileHop Q i' i := by
  simp only [tileHop, Matrix.of_apply]
  rw [abs_sub_comm (i.1 : ℤ), abs_sub_comm (i.2 : ℤ)]

private theorem tile_dist_one (u v : ℤ) :
    |u| + |v| = 1 ↔ (u = 1 ∧ v = 0) ∨ (u = -1 ∧ v = 0) ∨ (u = 0 ∧ v = 1) ∨
      (u = 0 ∧ v = -1) := by
  rcases abs_cases u with ⟨hu, _⟩ | ⟨hu, _⟩ <;> rcases abs_cases v with ⟨hv, _⟩ | ⟨hv, _⟩ <;>
    rw [hu, hv] <;> omega

open Classical in
/-- The Schur term of a union of squares that are not adjacent is the sum of the Schur terms of the
squares. The matrix `N` is the hopping off the diagonal and `-A j` on the square `j`. -/
private theorem tile_region {sq : J → Sq n → Fin Q × Fin Q}
    (hs : Function.Injective fun p : J × Sq n => sq p.1 p.2)
    (hadj : ∀ j j', j ≠ j' → ∀ p p', tileHop Q (sq j p) (sq j' p') = 0)
    {N : Matrix (Fin Q × Fin Q) (Fin Q × Fin Q) ℝ} (hN : ∀ i i', i ≠ i' → N i i' = tileHop Q i i')
    {A : J → Matrix (Sq n) (Sq n) ℝ} (hA : ∀ j p p', N (sq j p) (sq j p') = -(A j p p'))
    (hdet : ∀ j, IsUnit (A j).det)
    {R : Set (Fin Q × Fin Q)} (hR : R = ⋃ j, Set.range (sq j)) {E : J → Matrix (Bd n) ↥Rᶜ ℝ}
    (hE : ∀ j p z, tileHop Q (sq j p) z.val = (bdry ℝ n * E j) p z) :
    IsUnit (blockOf N R).det ∧ blockSchur N R =
        -∑ j, (E j).transpose * schurS (bdry ℝ n) (A j) * E j := by
  have hmem : ∀ j p, sq j p ∈ R := fun j p => hR ▸ Set.mem_iUnion.2 ⟨j, p, rfl⟩
  have hcov : ∀ i : R, ∃ j p, i = ⟨sq j p, hmem j p⟩ := by
    rintro ⟨i, hi⟩
    obtain ⟨j, p, rfl⟩ := Set.mem_iUnion.1 (hR ▸ hi)
    exact ⟨j, p, rfl⟩
  let I : J → Matrix R (Sq n) ℝ := fun j => Matrix.of fun i p => if i.val = sq j p then 1 else 0
  have hI : ∀ j p j' p', I j' ⟨sq j p, hmem j p⟩ p' = if j = j' ∧ p = p' then 1 else 0 := by
    intro j p j' p'
    simp only [I, Matrix.of_apply]
    refine if_congr ?_ rfl rfl
    rw [show (sq j p = sq j' p') ↔ ((j, p) = (j', p')) from hs.eq_iff (a := (j, p)) (b := (j', p')),
      Prod.mk.injEq]
  have hNI : ∀ j (i : R) p, (∑ k : R, N i.val k.val * I j k p) = N i.val (sq j p) := by
    intro j i p
    rw [Finset.sum_eq_single ⟨sq j p, hmem j p⟩]
    · simp [I]
    · intro k _ hk
      have : k.val ≠ sq j p := fun h => hk (Subtype.ext h)
      simp [I, this]
    · exact fun h => absurd (Finset.mem_univ _) h
  have h1 : ∀ j, blockOf N R * I j = I j * (-(A j)) := by
    intro j
    ext i p
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine (hNI j i p).trans ?_
    obtain ⟨j', p', rfl⟩ := hcov i
    simp only [hI, Matrix.neg_apply]
    by_cases hj : j' = j
    · subst hj
      rw [hA, Finset.sum_eq_single p']
      · simp
      · intro q _ hq
        simp [Ne.symm hq]
      · exact fun h => absurd (Finset.mem_univ _) h
    · rw [hN _ _ (fun h => hj (congrArg Prod.fst (hs (a₁ := (j', p')) (a₂ := (j, p)) h))),
        hadj j' j hj, Finset.sum_eq_zero]
      intro q _
      simp [hj]
  have h2 : ∑ j, I j * (I j).transpose = 1 := by
    ext i i'
    obtain ⟨j, p, rfl⟩ := hcov i
    obtain ⟨j', p', rfl⟩ := hcov i'
    rw [Matrix.sum_apply, Finset.sum_eq_single j]
    · rw [Matrix.mul_apply, Finset.sum_eq_single p]
      · simp only [Matrix.transpose_apply, hI, Matrix.one_apply, Subtype.mk.injEq]
        have e : (sq j p = sq j' p') ↔ (j' = j ∧ p' = p) := by
          rw [eq_comm, show (sq j' p' = sq j p) ↔ ((j', p') = (j, p)) from
            hs.eq_iff (a := (j', p')) (b := (j, p)), Prod.mk.injEq]
        simp [e]
      · intro q _ hq
        simp [hI, Ne.symm hq]
      · exact fun h => absurd (Finset.mem_univ _) h
    · intro k _ hk
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun q _ => ?_
      simp [hI, Ne.symm hk]
    · exact fun h => absurd (Finset.mem_univ _) h
  have h3 : blockOf N R * ∑ j, I j * (-(A j)⁻¹) * (I j).transpose = 1 := by
    rw [← h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.mul_assoc (I j), neg_mul_neg,
      Matrix.mul_nonsing_inv _ (hdet j), Matrix.mul_one]
  have h4 : ∀ j, (I j).transpose * N.submatrix (Subtype.val : R → _) (Subtype.val : ↥Rᶜ → _) =
      bdry ℝ n * E j := by
    intro j
    ext p z
    rw [← hE, Matrix.mul_apply, Finset.sum_eq_single ⟨sq j p, hmem j p⟩]
    · have hne : sq j p ≠ z.val := fun h => z.property (h ▸ hmem j p)
      simp only [Matrix.transpose_apply, hI, Matrix.submatrix_apply, and_self, ite_true, one_mul]
      exact hN _ _ hne
    · intro k _ hk
      have : k.val ≠ sq j p := fun h => hk (Subtype.ext h)
      simp [I, this]
    · exact fun h => absurd (Finset.mem_univ _) h
  have h5 : ∀ j, N.submatrix (Subtype.val : ↥Rᶜ → _) (Subtype.val : R → _) * I j =
      (bdry ℝ n * E j).transpose := by
    intro j
    rw [← h4, Matrix.transpose_mul, Matrix.transpose_transpose]
    congr 1
    ext z i
    have hne : z.val ≠ i.val := fun h => z.property (h ▸ i.property)
    rw [Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.submatrix_apply, hN _ _ hne,
      hN _ _ hne.symm, tile_hop_symm]
  refine ⟨Matrix.isUnit_det_of_right_inverse h3, ?_⟩
  have h6 : ∀ i : DecidableEq R, @Inv.inv _ (@Matrix.inv R ℝ _ i _) (blockOf N R) =
      ∑ j, I j * (-(A j)⁻¹) * (I j).transpose := by
    intro i
    refine Matrix.inv_eq_right_inv ?_
    convert h3
  rw [blockSchur, h6, Matrix.mul_sum, Matrix.sum_mul,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h7 : N.submatrix (Subtype.val : ↥Rᶜ → _) (Subtype.val : R → _) *
      (I j * (-(A j)⁻¹) * (I j).transpose) *
        N.submatrix (Subtype.val : R → _) (Subtype.val : ↥Rᶜ → _) =
      (N.submatrix (Subtype.val : ↥Rᶜ → _) (Subtype.val : R → _) * I j) * (-(A j)⁻¹) *
        ((I j).transpose * N.submatrix (Subtype.val : R → _) (Subtype.val : ↥Rᶜ → _)) := by
    simp only [Matrix.mul_assoc]
  rw [h7, h4, h5, schurS, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg]

end Block

/-! ### Squares inside the tile seen from the outside -/

section Exit

variable {Q n : ℕ}

/-- A matrix with nonnegative entries, row sums at most `r` and column sums at most `c`. -/
private theorem tile_schur_test {ι κ : Type*} [Fintype ι] [Fintype κ] {A : Matrix ι κ ℝ}
    {r c B : ℝ} (h0 : ∀ i j, 0 ≤ A i j) (hr0 : 0 ≤ r) (hr : ∀ i, ∑ j, A i j ≤ r)
    (hc : ∀ j, ∑ i, A i j ≤ c) (hB : 0 ≤ B) (hrc : r * c ≤ B ^ 2) : OpLe A B := by
  intro v
  have h1 : ∀ i, ‖(A.mulVec v) i‖ ^ 2 ≤ r * ∑ j, A i j * v j ^ 2 := fun i => by
    rw [Real.norm_eq_abs, sq_abs]
    have h2 : (∑ j, A i j * v j) ^ 2 ≤ (∑ j, A i j) * ∑ j, A i j * v j ^ 2 :=
      Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun j _ => h0 i j)
        (fun j _ => mul_nonneg (h0 i j) (sq_nonneg _)) fun j _ => le_of_eq (by ring)
    exact h2.trans (mul_le_mul_of_nonneg_right (hr i)
      (Finset.sum_nonneg fun j _ => mul_nonneg (h0 i j) (sq_nonneg _)))
  have h3 : ∑ i, ‖(A.mulVec v) i‖ ^ 2 ≤ B ^ 2 * ∑ j, ‖v j‖ ^ 2 := by
    calc ∑ i, ‖(A.mulVec v) i‖ ^ 2 ≤ ∑ i, r * ∑ j, A i j * v j ^ 2 :=
          Finset.sum_le_sum fun i _ => h1 i
      _ = r * ∑ j, (∑ i, A i j) * v j ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          simp only [Finset.sum_mul]
      _ ≤ r * ∑ j, c * v j ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hr0
          exact mul_le_mul_of_nonneg_right (hc j) (sq_nonneg _)
      _ = r * c * ∑ j, ‖v j‖ ^ 2 := by
          rw [← Finset.mul_sum, mul_assoc]
          simp only [Real.norm_eq_abs, sq_abs]
      _ ≤ _ := mul_le_mul_of_nonneg_right hrc (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [vlen, vlen, ← Real.sqrt_sq hB, ← Real.sqrt_mul (sq_nonneg B)]
  exact Real.sqrt_le_sqrt h3

private theorem tile_hop_or (x z : Fin Q × Fin Q) : tileHop Q x z = 0 ∨ tileHop Q x z = 1 := by
  rw [tileHop, Matrix.of_apply]
  split_ifs <;> simp

/-- A site of a tile has at most four neighbours. -/
private theorem tile_nb (x : Fin Q × Fin Q) :
    (Finset.univ.filter fun z => tileHop Q x z = 1).card ≤ 4 := by
  let S : Finset (ℤ × ℤ) := {(1, 0), (-1, 0), (0, 1), (0, -1)}
  refine le_trans (Finset.card_le_card_of_injOn (t := S)
    (fun z => ((x.1 : ℤ) - z.1, (x.2 : ℤ) - z.2)) (fun z hz => ?_) fun z _ z' _ h => ?_)
    (Finset.card_le_four)
  · have h1 : tileHop Q x z = 1 := by simpa using hz
    rw [tileHop, Matrix.of_apply] at h1
    have h2 : |(x.1 : ℤ) - z.1| + |(x.2 : ℤ) - z.2| = 1 := by
      by_contra h3
      rw [ite_eq_right h3] at h1
      exact zero_ne_one h1
    rw [tile_dist_one] at h2
    simpa [S] using h2
  · have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    dsimp only at h1 h2
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

private theorem tile_bdry_foot {i i' : Sq n} {e : Bd n} (h : bdry ℝ n i e = 1)
    (h' : bdry ℝ n i' e = 1) : i = i' := by
  have key : ∀ i : Sq n, bdry ℝ n i e = 1 →
      (e.1 = 0 ∧ i.1.val = 0 ∧ i.2 = e.2) ∨ (e.1 = 1 ∧ i.1.val + 1 = n ∧ i.2 = e.2) ∨
      (e.1 = 2 ∧ i.2.val = 0 ∧ i.1 = e.2) ∨ (e.1 = 3 ∧ i.2.val + 1 = n ∧ i.1 = e.2) := by
    intro i hi
    by_contra h0
    rw [bdry, Matrix.of_apply, ite_eq_right h0] at hi
    exact zero_ne_one hi
  rcases key i h with ⟨a, c, d⟩ | ⟨a, c, d⟩ | ⟨a, c, d⟩ | ⟨a, c, d⟩ <;>
    rcases key i' h' with ⟨a', c', d'⟩ | ⟨a', c', d'⟩ | ⟨a', c', d'⟩ | ⟨a', c', d'⟩ <;>
    first
    | exact Prod.ext (Fin.ext (by omega)) (d.trans d'.symm)
    | exact Prod.ext (d.trans d'.symm) (Fin.ext (by omega))
    | exact absurd (a.symm.trans a') (by decide)

/-- Each of the four directions at a site of the square leads to a neighbour in the square or
through one edge of the boundary. -/
private theorem tile_four (i : Sq n) :
    4 ≤ (Finset.univ.filter fun i' : Sq n =>
        |(i.1.val : ℤ) - i'.1.val| + |(i.2.val : ℤ) - i'.2.val| = 1).card +
      (Finset.univ.filter fun e : Bd n => bdry ℝ n i e = 1).card := by
  classical
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := i
  let f : Fin 4 → Sq n ⊕ Bd n := fun k =>
    if k = 0 then (if x = 0 then Sum.inr (0, ⟨y, hy⟩) else Sum.inl (⟨x - 1, by omega⟩, ⟨y, hy⟩))
    else if k = 1 then
      (if h : x + 1 = n then Sum.inr (1, ⟨y, hy⟩) else Sum.inl (⟨x + 1, by omega⟩, ⟨y, hy⟩))
    else if k = 2 then
      (if y = 0 then Sum.inr (2, ⟨x, hx⟩) else Sum.inl (⟨x, hx⟩, ⟨y - 1, by omega⟩))
    else (if h : y + 1 = n then Sum.inr (3, ⟨x, hx⟩) else Sum.inl (⟨x, hx⟩, ⟨y + 1, by omega⟩))
  have h := Finset.card_le_card_of_injOn (s := Finset.univ)
    (t := (Finset.univ.filter fun i' : Sq n =>
      |(x : ℤ) - i'.1.val| + |(y : ℤ) - i'.2.val| = 1).disjSum
        (Finset.univ.filter fun e : Bd n => bdry ℝ n (⟨x, hx⟩, ⟨y, hy⟩) e = 1)) f ?_ ?_
  · rw [Finset.card_disjSum] at h
    simpa using h
  · intro k _
    have ha : ∀ a : ℕ, a ≠ 0 → |(a : ℤ) - ((a - 1 : ℕ) : ℤ)| = 1 := fun a h => by
      rw [Nat.cast_sub (by omega)]; simp
    fin_cases k
    · by_cases h : x = 0
      · simp [f, h, bdry]
      · simp [f, h, ha x h]
    · by_cases h : x + 1 = n
      · simp [f, h, bdry]
      · simp [f, h]
    · by_cases h : y = 0
      · simp [f, h, bdry]
      · simp [f, h, ha y h]
    · by_cases h : y + 1 = n
      · simp [f, h, bdry]
      · simp [f, h]
  · let g : Sq n ⊕ Bd n → Fin 4 := Sum.elim (fun i' => if i'.1.val < x then 0 else
      if x < i'.1.val then 1 else if i'.2.val < y then 2 else 3) Prod.fst
    have hg : ∀ k, g (f k) = k := by
      intro k
      fin_cases k
      · by_cases h : x = 0
        · simp [f, g, h]
        · simp [f, g, h, Nat.pos_of_ne_zero h]
      · by_cases h : x + 1 = n <;> simp [f, g, h]
      · by_cases h : y = 0
        · simp [f, g, h]
        · simp [f, g, h, Nat.pos_of_ne_zero h]
      · by_cases h : y + 1 = n <;> simp [f, g, h]
    exact (Function.LeftInverse.injective hg).injOn

private theorem tile_kin (i i' : Sq n) : Chart.dirKin ℝ n i i' = if i = i' then 4 else
    if |(i.1.val : ℤ) - i'.1.val| + |(i.2.val : ℤ) - i'.2.val| = 1 then -1 else 0 := rfl

/-- The hopping from a square of the tile to sites outside it is the boundary coupling `B_∂`
followed by a matrix with entries zero and one, at most one in a row and four in a column. -/
private theorem tile_exit {sq : Sq n → Fin Q × Fin Q} (hinj : Function.Injective sq)
    (hhop : ∀ i i', tileHop Q (sq i) (sq i') = -(Chart.dirKin ℝ n i i') + if i = i' then 4 else 0)
    {Z : Set (Fin Q × Fin Q)} [Fintype Z] (hZ : ∀ z ∈ Z, z ∉ Set.range sq) :
    ∃ A : Matrix (Bd n) Z ℝ, OpLe A 2 ∧ OpLe A.transpose 2 ∧
      ∀ i (z : Z), tileHop Q (sq i) z.val = (bdry ℝ n * A) i z := by
  classical
  have hNbr : ∀ i i', tileHop Q (sq i) (sq i') = 1 ↔
      |(i.1.val : ℤ) - i'.1.val| + |(i.2.val : ℤ) - i'.2.val| = 1 := by
    intro i i'
    rw [hhop, tile_kin]
    by_cases h : i = i'
    · subst h
      simp
    · rw [ite_eq_right h, ite_eq_right h]
      split_ifs with h1 <;> simp [h1]
  let N : Sq n → Finset Z := fun i => Finset.univ.filter fun z => tileHop Q (sq i) z.val = 1
  let E : Sq n → Finset (Bd n) := fun i => Finset.univ.filter fun e => bdry ℝ n i e = 1
  have hNE : ∀ i, Fintype.card (N i) ≤ Fintype.card (E i) := by
    intro i
    rw [Fintype.card_coe, Fintype.card_coe]
    let I : Finset (Sq n) := Finset.univ.filter fun i' : Sq n =>
      |(i.1.val : ℤ) - i'.1.val| + |(i.2.val : ℤ) - i'.2.val| = 1
    have h1 : I.card + (N i).card ≤ 4 := by
      rw [← Finset.card_image_of_injective I hinj,
        ← Finset.card_image_of_injective (N i) Subtype.val_injective,
        ← Finset.card_union_of_disjoint]
      · refine (Finset.card_le_card fun z hz => ?_).trans (tile_nb (sq i))
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rcases Finset.mem_union.1 hz with h | h
        · obtain ⟨i', hi', rfl⟩ := Finset.mem_image.1 h
          exact (hNbr i i').2 (Finset.mem_filter.1 hi').2
        · obtain ⟨z', hz', rfl⟩ := Finset.mem_image.1 h
          exact (Finset.mem_filter.1 hz').2
      · refine Finset.disjoint_left.2 fun z h h' => ?_
        obtain ⟨i', -, rfl⟩ := Finset.mem_image.1 h
        obtain ⟨z', -, hz'⟩ := Finset.mem_image.1 h'
        exact hZ z'.val z'.property ⟨i', hz'.symm⟩
    have h2 : 4 ≤ I.card + (E i).card := tile_four i
    omega
  have φ : ∀ i, N i ↪ E i := fun i => (Function.Embedding.nonempty_of_card_le (hNE i)).some
  let P : Bd n → Z → Prop := fun e z => ∃ i, ∃ h : z ∈ N i, (φ i ⟨z, h⟩).val = e
  have hE : ∀ i (z : N i), bdry ℝ n i (φ i z).val = 1 := fun i z =>
    (Finset.mem_filter.1 (φ i z).property).2
  have F3 : ∀ i e z, bdry ℝ n i e = 1 → P e z → ∃ h : z ∈ N i, (φ i ⟨z, h⟩).val = e := by
    rintro i e z hb ⟨i', h, rfl⟩
    obtain rfl := tile_bdry_foot hb (hE i' ⟨z, h⟩)
    exact ⟨h, rfl⟩
  have F2 : ∀ e z z', P e z → P e z' → z = z' := by
    rintro e z z' ⟨i, h, he⟩ h'
    obtain ⟨h2, h3⟩ := F3 i e z' (he ▸ hE i _) h'
    exact congrArg Subtype.val ((φ i).injective (Subtype.ext (he.trans h3.symm)))
  let A : Matrix (Bd n) Z ℝ := Matrix.of fun e z => if P e z then 1 else 0
  have hA0 : ∀ e z, 0 ≤ A e z := fun e z => by
    simp only [A, Matrix.of_apply]
    split_ifs <;> norm_num
  have hrow : ∀ e, ∑ z, A e z ≤ 1 := by
    intro e
    simp only [A, Matrix.of_apply, Finset.sum_boole]
    exact_mod_cast Finset.card_le_one.2 fun z hz z' hz' =>
      F2 e z z' (Finset.mem_filter.1 hz).2 (Finset.mem_filter.1 hz').2
  have hcol : ∀ z, ∑ e, A e z ≤ 4 := by
    intro z
    simp only [A, Matrix.of_apply, Finset.sum_boole]
    rcases isEmpty_or_nonempty (Sq n) with hem | hne
    · have h0 : ∀ e, ¬ P e z := fun e ⟨i, _⟩ => hem.false i
      simp [h0]
    choose! g hg1 hg2 using fun (e : Bd n) (h : P e z) => h
    refine le_trans (Nat.cast_le.2 ((Finset.card_le_card_of_injOn (fun e => sq (g e))
      (fun e he => ?_) fun e he e' he' h => ?_).trans (tile_nb z.val))) (by norm_num)
    · have h1 := hg1 e (Finset.mem_filter.1 he).2
      have h2 := (Finset.mem_filter.1 h1).2
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      rw [tile_hop_symm]
      exact h2
    · have h1 := hg2 e (Finset.mem_filter.1 he).2
      have h2 := hg2 e' (Finset.mem_filter.1 he').2
      have h3 : g e = g e' := hinj h
      have h4 : ∀ (i i' : Sq n) (hi : z ∈ N i) (hi' : z ∈ N i'), i = i' →
          (φ i ⟨z, hi⟩).val = (φ i' ⟨z, hi'⟩).val := by
        rintro i i' hi hi' rfl
        rfl
      exact h1.symm.trans ((h4 _ _ _ _ h3).trans h2)
  refine ⟨A, tile_schur_test hA0 zero_le_one hrow hcol two_pos.le (by norm_num),
    tile_schur_test (fun z e => hA0 e z) (by norm_num) hcol hrow two_pos.le (by norm_num),
    fun i z => ?_⟩
  have hb01 : ∀ e, bdry ℝ n i e = 0 ∨ bdry ℝ n i e = 1 := fun e => by
    rw [bdry, Matrix.of_apply]
    split_ifs <;> simp
  rw [Matrix.mul_apply]
  by_cases hz : z ∈ N i
  · have h1 : tileHop Q (sq i) z.val = 1 := (Finset.mem_filter.1 hz).2
    have h2 : A (φ i ⟨z, hz⟩).val z = 1 := by
      simp only [A, Matrix.of_apply]
      exact ite_eq_left ⟨i, hz, rfl⟩
    rw [h1, Finset.sum_eq_single (φ i ⟨z, hz⟩).val, hE, h2, mul_one]
    · intro e _ hne
      rcases hb01 e with h | h
      · rw [h, zero_mul]
      · have : ¬ P e z := fun hP => hne (F3 i e z h hP).choose_spec.symm
        simp only [A, Matrix.of_apply, ite_eq_right this, mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  · have h1 : tileHop Q (sq i) z.val = 0 := (tile_hop_or _ _).resolve_right fun h =>
      hz (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    rw [h1, Finset.sum_eq_zero]
    intro e _
    rcases hb01 e with h | h
    · rw [h, zero_mul]
    · have : ¬ P e z := fun hP => hz (F3 i e z h hP).choose
      simp only [A, Matrix.of_apply, ite_eq_right this, mul_zero]

private theorem tile_opLe_mul {ι κ η : Type*} [Fintype ι] [Fintype κ] [Fintype η]
    {A : Matrix ι κ ℝ} {B : Matrix κ η ℝ} {a b : ℝ} (hA : OpLe A a) (ha : 0 ≤ a) (hB : OpLe B b) :
    OpLe (A * B) (a * b) := by
  intro v
  rw [← Matrix.mulVec_mulVec, mul_assoc]
  exact (hA _).trans (mul_le_mul_of_nonneg_left (hB v) ha)

/-- The block of `H - E` on a square of the tile is minus the pencil of the chart. -/
private theorem tile_block {M E : ℝ} {sq : Sq n → Fin Q × Fin Q} (hinj : Function.Injective sq)
    (hhop : ∀ i i', tileHop Q (sq i) (sq i') = -(Chart.dirKin ℝ n i i') + if i = i' then 4 else 0)
    (x : TileField Q) (i i' : Sq n) :
    siteMat M E x (sq i) (sq i') = -(chartPencil M (4 - E) n (x ∘ sq) i i') := by
  simp only [siteMat, chartPencil, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.diagonal_apply, Matrix.one_apply, hinj.eq_iff, hhop, RCLike.ofReal_real_eq_id, id_eq,
    smul_eq_mul, Function.comp_apply]
  split_ifs <;> ring

end Exit


/-- (29.9) [eq:P34] for several charts at once, §60.4 [ss:well:4]: on disjoint squares that are not
adjacent the Schur term of the union is the sum of the Schur terms of the squares, so the errors add
up. The map of the pin `j` acts on its square only. -/
theorem pinsOK_of_squares {b q : ℕ} [NeZero b] [NeZero q] {s : TileScale} (p : PinTile b q)
    {n : ℕ} (site : p.J → Sq n → Fin (b * q) × Fin (b * q)) (o : Sq n)
    (hsite : ∀ j, Function.Injective (site j)) (ho : ∀ j, site j o = p.pos j)
    (hhop : ∀ j i i', tileHop (b * q) (site j i) (site j i') = -(Chart.dirKin ℝ n i i') +
      if i = i' then 4 else 0)
    (hsep : ∀ j j', j ≠ j' → ∀ i i', site j i ≠ site j' i' ∧
      tileHop (b * q) (site j i) (site j' i') = 0)
    (hreg : p.region = ⋃ j, Set.range (site j)) {ε : ℝ} (hε : 0 ≤ ε) {t : p.J → ℝ}
    {w : p.Sk × TileField (b * q)}
    (h : ∀ j, let A := chartPencil s.M (4 - s.E) n (p.pinMap t w ∘ site j)
      let A' := chartPencil s.M (4 - s.E) n (w.2 ∘ site j) - t j • pointProj ℝ o
      IsUnit A.det ∧ IsUnit A'.det ∧ OpLe (schurS (bdry ℝ n) A - schurS (bdry ℝ n) A') ε) :
    p.PinsOK s (4 * Fintype.card p.J * ε) t w := by
  classical
  set R : Set (Fin (b * q) × Fin (b * q)) := p.region with hR
  have hs' : Function.Injective fun i : p.J × Sq n => site i.1 i.2 := by
    rintro ⟨j, i⟩ ⟨j', i'⟩ e
    by_cases hj : j = j'
    · subst hj
      exact congrArg (Prod.mk j) (hsite j e)
    · exact absurd e (hsep j j' hj i i').1
  have hmem : ∀ j i, site j i ∈ R := fun j i => hreg ▸ Set.mem_iUnion.2 ⟨j, i, rfl⟩
  choose P hP hP' hPE using fun j => tile_exit (Z := Rᶜ) (hsite j) (hhop j) (fun z hz hz' => hz (by
    obtain ⟨i, rfl⟩ := hz'
    exact hmem j i))
  set N₁ := siteMat s.M s.E (p.pinMap t w) with hN₁
  set N₂ := p.ideal s t w.2 with hN₂
  have hoff : ∀ (x : TileField (b * q)) i i', i ≠ i' →
      siteMat s.M s.E x i i' = tileHop (b * q) i i' := fun x i i' hi => by
    simp [siteMat, Matrix.diagonal_apply_ne _ hi, Matrix.one_apply_ne hi]
  have hid : ∀ i i', N₂ i i' = siteMat s.M s.E w.2 i i' +
      if i = i' then ∑ j', if p.pos j' = i then t j' else 0 else 0 := fun i i' => by
    have e : N₂ = siteMat s.M s.E w.2 +
      Matrix.diagonal fun i => ∑ j', if p.pos j' = i then t j' else 0 := by
      rw [hN₂, PinTile.ideal]
    rw [e, Matrix.add_apply, Matrix.diagonal_apply]
  have hoff₂ : ∀ i i', i ≠ i' → N₂ i i' = tileHop (b * q) i i' := fun i i' hi => by
    rw [hid, ite_eq_right hi, add_zero, hoff _ _ _ hi]
  have hb₂ : ∀ (j : p.J) (i i' : Sq n), N₂ (site j i) (site j i') =
      -((chartPencil s.M (4 - s.E) n (w.2 ∘ site j) - t j • pointProj ℝ o) i i') := by
    intro j i i'
    have e2 : ∀ (j' : p.J) (i : Sq n), p.pos j' = site j i ↔ j' = j ∧ o = i := by
      intro j' i
      rw [← ho, show site j' o = site j i ↔ (j', o) = (j, i) from
        hs'.eq_iff (a := (j', o)) (b := (j, i)), Prod.mk.injEq]
    rw [hid, tile_block (hsite j) (hhop j), Matrix.sub_apply, Matrix.smul_apply, pointProj,
      Matrix.single_apply, neg_sub]
    refine (congrArg₂ (· + ·) rfl ?_).trans (neg_add_eq_sub _ _)
    by_cases hi : i = i'
    · subst hi
      rw [ite_eq_left rfl]
      by_cases hoi : o = i
      · rw [Finset.sum_eq_single j]
        · simp [e2, hoi]
        · intro j' _ hj'
          rw [ite_eq_right fun h => hj' ((e2 j' i).1 h).1]
        · exact fun h => absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_zero fun j' _ => ite_eq_right fun h => hoi ((e2 j' i).1 h).2]
        simp [hoi]
    · have h1 : site j i ≠ site j i' := fun h => hi (hsite j h)
      have h2 : ¬ (o = i ∧ o = i') := fun h => hi (h.1.symm.trans h.2)
      rw [ite_eq_right h1, ite_eq_right h2]
      simp
  obtain ⟨u₁, v₁⟩ := tile_region (R := R) hs' (fun j j' hj i i' => (hsep j j' hj i i').2) (hoff _)
    (fun j => tile_block (hsite j) (hhop j) _) (fun j => (h j).1) hreg hPE
  obtain ⟨u₂, v₂⟩ := tile_region (R := R) hs' (fun j j' hj i i' => (hsep j j' hj i i').2) hoff₂
    hb₂ (fun j => (h j).2.1) hreg hPE
  refine ⟨u₁, u₂, ?_⟩
  have key : blockSchur N₁ R - blockSchur N₂ R = -∑ j, (P j).transpose *
      (schurS (bdry ℝ n) (chartPencil s.M (4 - s.E) n (p.pinMap t w ∘ site j)) -
        schurS (bdry ℝ n) (chartPencil s.M (4 - s.E) n (w.2 ∘ site j) - t j • pointProj ℝ o)) *
          P j := by
    rw [v₁, v₂, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, ← Finset.sum_sub_distrib]
    simp only [Matrix.mul_sub, Matrix.sub_mul]
  have hfin := tile_opLe_neg (tile_opLe_sum fun j =>
    tile_opLe_mul (tile_opLe_mul (hP' j) two_pos.le (h j).2.2) (mul_nonneg two_pos.le hε) (hP j))
  rw [← key] at hfin
  refine tile_opLe_mono hfin (le_of_eq ?_)
  ring

/-! ### The squares of the charts in the tile -/

section Sites

variable {N r n c b q : ℕ} [NeZero N] [NeZero b] [NeZero q]

private theorem tile_val (x : ZMod (2 * r + 1)) : -(r : ℤ) ≤ x.valMinAbs ∧ x.valMinAbs ≤ r := by
  have h := ZMod.valMinAbs_mem_Ioc x
  simp only [Set.mem_Ioc] at h
  omega

private theorem tile_val_cast {c : ℤ} (h : -(r : ℤ) ≤ c) (h' : c ≤ r) :
    ((c : ZMod (2 * r + 1))).valMinAbs = c := by
  rw [ZMod.valMinAbs_spec]
  refine ⟨rfl, ?_⟩
  simp only [Set.mem_Ioc]
  omega

private theorem tile_cyc (x y : ZMod (2 * r + 1)) {t : ℕ}
    (h : (t : ℤ) ≤ |x.valMinAbs - y.valMinAbs|)
    (h' : (t : ℤ) + |x.valMinAbs - y.valMinAbs| ≤ 2 * r + 1) : t ≤ cyclicDist x y := by
  have hx := tile_val x
  have hy := tile_val y
  have key : ∀ a b : ZMod (2 * r + 1), ((a - b).val : ℤ) =
      if b.valMinAbs ≤ a.valMinAbs then a.valMinAbs - b.valMinAbs
      else a.valMinAbs - b.valMinAbs + (2 * r + 1) := by
    intro a b
    have ha := tile_val a
    have hb := tile_val b
    have e : a - b = ((a.valMinAbs - b.valMinAbs : ℤ) : ZMod (2 * r + 1)) := by
      rw [Int.cast_sub, ZMod.coe_valMinAbs, ZMod.coe_valMinAbs]
    split_ifs with hab
    · rw [e, ZMod.val_intCast, Int.emod_eq_of_lt (by omega) (by push_cast; omega)]
    · rw [e, ZMod.val_intCast, ← Int.add_emod_right, Int.emod_eq_of_lt (by push_cast; omega)
        (by push_cast; omega)]
      push_cast
      ring
  have h1 := key x y
  have h2 := key y x
  unfold cyclicDist
  rw [le_min_iff]
  rcases abs_cases (x.valMinAbs - y.valMinAbs) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at h h' <;>
    split_ifs at h1 h2 <;> omega

/-- The site at the position `p` of the square with central position `(c, c)` about `z`. -/
def tile_sq (c : ℕ) (z : Site N) (p : Sq n) : Site N :=
  (z.1 + (((p.1.val : ℤ) - c : ℤ) : ZMod N), z.2 + (((p.2.val : ℤ) - c : ℤ) : ZMod N))

/-- The squares about the sites `ctr a` of the core, as sites of the tile. -/
def tile_site {T : Type} (b q : ℕ) [NeZero b] [NeZero q] (c : ℕ) (ctr : T → Site N) (a : T)
    (p : Sq n) : Fin (b * q) × Fin (b * q) := coreAt b q (tile_sq c (ctr a) p)

omit [NeZero N] in
private theorem tile_abs_le (hN : N = 2 * r + 1) (x : ZMod N) :
    |x.valMinAbs| ≤ cyclicDist x 0 ∧ |x.valMinAbs| ≤ r := by
  subst hN
  have hx := tile_val x
  have h0 : |x.valMinAbs| ≤ r := abs_le.2 hx
  refine ⟨?_, h0⟩
  have h := tile_cyc x 0 (t := x.valMinAbs.natAbs)
    (by rw [ZMod.valMinAbs_zero, sub_zero, Int.abs_eq_natAbs])
    (by rw [ZMod.valMinAbs_zero, sub_zero, ← Int.abs_eq_natAbs]; omega)
  rw [Int.abs_eq_natAbs]
  exact_mod_cast h

omit [NeZero N] in
private theorem tile_far_le (hN : N = 2 * r + 1) (x y : ZMod N) :
    (cyclicDist x y : ℤ) ≤ |x.valMinAbs - y.valMinAbs| := by
  subst hN
  have hx := tile_val x
  have hy := tile_val y
  have e : ∀ a b : ZMod (2 * r + 1), a - b = ((a.valMinAbs - b.valMinAbs : ℤ) :
      ZMod (2 * r + 1)) := fun a b => by rw [Int.cast_sub, ZMod.coe_valMinAbs, ZMod.coe_valMinAbs]
  have key : ∀ a b : ZMod (2 * r + 1), b.valMinAbs ≤ a.valMinAbs →
      ((a - b).val : ℤ) = a.valMinAbs - b.valMinAbs := by
    intro a b hab
    have ha := tile_val a
    have hb := tile_val b
    rw [e, ZMod.val_intCast, Int.emod_eq_of_lt (by omega) (by push_cast; omega)]
  unfold cyclicDist
  rcases le_total y.valMinAbs x.valMinAbs with h | h
  · have h1 := key x y h
    have h2 := min_le_left (x - y).val (y - x).val
    rw [abs_of_nonneg (by omega)]
    omega
  · have h1 := key y x h
    have h2 := min_le_right (x - y).val (y - x).val
    rw [abs_of_nonpos (by omega)]
    omega

omit [NeZero N] in
private theorem tile_sq_cen (hN : N = 2 * r + 1) (hn : n = 2 * c + 1) {z : Site N}
    (hz : torusDist z 0 + c ≤ r) (p : Sq n) :
    (cen (tile_sq c z p)).1 = (cen z).1 + p.1.val - c ∧
      (cen (tile_sq c z p)).2 = (cen z).2 + p.2.val - c := by
  have h1 := (tile_abs_le hN z.1).1
  have h2 := (tile_abs_le hN z.2).1
  have h3 : cyclicDist z.1 0 ≤ torusDist z 0 := le_max_left _ _
  have h4 : cyclicDist z.2 0 ≤ torusDist z 0 := le_max_right _ _
  have hp1 := p.1.isLt
  have hp2 := p.2.isLt
  subst hN
  have key : ∀ (x : ZMod (2 * r + 1)) (k : ℕ), |x.valMinAbs| + c ≤ r → k ≤ 2 * c →
      (x + (((k : ℤ) - c : ℤ) : ZMod (2 * r + 1))).valMinAbs = x.valMinAbs + k - c := by
    intro x k hx hk
    have h5 := abs_le.1 (show |x.valMinAbs| ≤ (r : ℤ) - c by omega)
    have e : x + (((k : ℤ) - c : ℤ) : ZMod (2 * r + 1)) =
        ((x.valMinAbs + k - c : ℤ) : ZMod (2 * r + 1)) := by
      conv_lhs => rw [← ZMod.coe_valMinAbs x]
      push_cast
      ring
    rw [e]
    exact tile_val_cast (by omega) (by omega)
  exact ⟨key z.1 _ (by omega) (by omega), key z.2 _ (by omega) (by omega)⟩

private theorem tile_core_val (hN : N = 2 * r + 1)
    (hr : r + 1 ≤ b / 2 * q ∧ b / 2 * q + r + 2 ≤ b * q) (z : Site N) :
    ((coreAt b q z).1.val : ℤ) = (b / 2 * q : ℕ) + (cen z).1 ∧
      ((coreAt b q z).2.val : ℤ) = (b / 2 * q : ℕ) + (cen z).2 := by
  have h1 := abs_le.1 (tile_abs_le hN z.1).2
  have h2 := abs_le.1 (tile_abs_le hN z.2).2
  have key : ∀ x : ℤ, -(r : ℤ) ≤ x → x ≤ r →
      ((Fin.ofNat (b * q) (((b / 2 * q : ℕ) : ℤ) + x).toNat).val : ℤ) = (b / 2 * q : ℕ) + x := by
    intro x hx hx'
    have e : (Fin.ofNat (b * q) (((b / 2 * q : ℕ) : ℤ) + x).toNat).val =
        (((b / 2 * q : ℕ) : ℤ) + x).toNat := Nat.mod_eq_of_lt (by omega)
    rw [e]
    omega
  exact ⟨key _ h1.1 h1.2, key _ h2.1 h2.2⟩

private theorem tile_mem_square (hr : r + 1 ≤ b / 2 * q ∧ b / 2 * q + r + 2 ≤ b * q)
    (x : Fin (b * q) × Fin (b * q)) (m : ℕ) :
    x ∈ tileSquare b q m ↔ |(x.1.val : ℤ) - (b / 2 * q : ℕ)| ≤ m ∧
      |(x.2.val : ℤ) - (b / 2 * q : ℕ)| ≤ m := by
  have h : b / 2 * q < b * q := by omega
  have e : (tileCtr b q).1.val = b / 2 * q ∧ (tileCtr b q).2.val = b / 2 * q :=
    ⟨Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt h⟩
  simp only [tileSquare, Set.mem_ofPred_eq]
  rw [e.1, e.2]

variable {T : Type} {ctr : T → Site N}

private theorem tile_core (hN : N = 2 * r + 1)
    (hr : r + 1 ≤ b / 2 * q ∧ b / 2 * q + r + 2 ≤ b * q) :
    Function.Injective (coreAt b q : Site N → _) ∧
      (∀ z : Site N, coreAt b q z ∈ tileSquare b q r) ∧ coreAt b q (0 : Site N) = tileCtr b q := by
  subst hN
  obtain ⟨h1, h2, h3, -⟩ := coreAt_spec hr.1 hr.2
  exact ⟨h1, fun z => h2 ▸ ⟨z, rfl⟩, h3⟩

private theorem tile_site_val (hN : N = 2 * r + 1) (hn : n = 2 * c + 1)
    (hr : r + 1 ≤ b / 2 * q ∧ b / 2 * q + r + 2 ≤ b * q)
    (hc : ∀ a, torusDist (ctr a) 0 + c ≤ r) (a : T) (p : Sq n) :
    ((tile_site b q c ctr a p).1.val : ℤ) = (b / 2 * q : ℕ) + (cen (ctr a)).1 + p.1.val - c ∧
      ((tile_site b q c ctr a p).2.val : ℤ) = (b / 2 * q : ℕ) + (cen (ctr a)).2 + p.2.val - c := by
  have h1 := tile_core_val hN hr (tile_sq c (ctr a) p)
  have h2 := tile_sq_cen hN hn (hc a) p
  unfold tile_site
  omega

private theorem tile_site_spec (hN : N = 2 * r + 1) (hn : n = 2 * c + 1)
    (hr : r + 1 ≤ b / 2 * q ∧ b / 2 * q + r + 2 ≤ b * q)
    (hc : ∀ a, torusDist (ctr a) 0 + c ≤ r)
    (hsep : ∀ a a', a ≠ a' → 2 * c + 1 < torusDist (ctr a) (ctr a')) :
    (Function.Injective fun p : T × Sq n => tile_site b q c ctr p.1 p.2) ∧
      (∀ a (p : Sq n), tile_site b q c ctr a p ∈ tileSquare b q r) ∧
      (∀ a a', a ≠ a' → ∀ p p' : Sq n,
        tileHop (b * q) (tile_site b q c ctr a p) (tile_site b q c ctr a' p') = 0) ∧
      (∀ a, ∃ c₁ c₂ : ℕ, (1 ≤ c₁ ∧ c₁ + n + 1 ≤ b * q) ∧ (1 ≤ c₂ ∧ c₂ + n + 1 ≤ b * q) ∧
        ∀ p : Sq n, (tile_site b q c ctr a p).1.val = c₁ + p.1.val ∧
          (tile_site b q c ctr a p).2.val = c₂ + p.2.val) ∧
      ∀ a (p : Sq n), p.1.val = c → p.2.val = c → tile_site b q c ctr a p = coreAt b q (ctr a) := by
  have hv := tile_site_val (b := b) (q := q) (c := c) (ctr := ctr) hN hn hr hc
  have hfar : ∀ a a', a ≠ a' → (2 * c + 1 : ℤ) < |(cen (ctr a)).1 - (cen (ctr a')).1| ∨
      (2 * c + 1 : ℤ) < |(cen (ctr a)).2 - (cen (ctr a')).2| := by
    intro a a' hab
    have h1 := hsep a a' hab
    have h2 := tile_far_le hN (ctr a).1 (ctr a').1
    have h3 := tile_far_le hN (ctr a).2 (ctr a').2
    rcases lt_max_iff.1 h1 with h | h
    · refine Or.inl (lt_of_lt_of_le ?_ h2)
      exact_mod_cast h
    · refine Or.inr (lt_of_lt_of_le ?_ h3)
      exact_mod_cast h
  refine ⟨?_, fun a p => (tile_core hN hr).2.1 _, fun a a' hab p p' => ?_, fun a => ?_,
    fun a p h1 h2 => ?_⟩
  · rintro ⟨a, p⟩ ⟨a', p'⟩ h
    dsimp only at h
    have h1 := hv a p
    have h2 := hv a' p'
    rw [h] at h1
    have p1 := p.1.isLt
    have p2 := p.2.isLt
    have q1 := p'.1.isLt
    have q2 := p'.2.isLt
    by_cases hab : a = a'
    · subst hab
      have e : p = p' := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      rw [e]
    · exfalso
      rcases hfar a a' hab with h3 | h3 <;> rw [lt_abs] at h3 <;> omega
  · have h1 := hv a p
    have h2 := hv a' p'
    have p1 := p.1.isLt
    have p2 := p.2.isLt
    have q1 := p'.1.isLt
    have q2 := p'.2.isLt
    simp only [tileHop, Matrix.of_apply]
    refine ite_eq_right fun hd => ?_
    rw [tile_dist_one, h1.1, h1.2, h2.1, h2.2] at hd
    rcases hfar a a' hab with h3 | h3 <;> rw [lt_abs] at h3 <;> omega
  · have h1 := (tile_abs_le hN (ctr a).1).1
    have h2 := (tile_abs_le hN (ctr a).2).1
    have h3 : cyclicDist (ctr a).1 0 ≤ torusDist (ctr a) 0 := le_max_left _ _
    have h4 : cyclicDist (ctr a).2 0 ≤ torusDist (ctr a) 0 := le_max_right _ _
    have h5 := hc a
    have h6 := abs_le.1 (show |(cen (ctr a)).1| ≤ (r : ℤ) - c by
      change |(ctr a).1.valMinAbs| ≤ _; omega)
    have h7 := abs_le.1 (show |(cen (ctr a)).2| ≤ (r : ℤ) - c by
      change |(ctr a).2.valMinAbs| ≤ _; omega)
    refine ⟨((b / 2 * q : ℕ) + (cen (ctr a)).1 - c).toNat,
      ((b / 2 * q : ℕ) + (cen (ctr a)).2 - c).toNat, by omega, by omega, fun p => ?_⟩
    have h8 := hv a p
    omega
  · have h3 := hv a p
    have h4 := tile_core_val hN hr (ctr a)
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

private theorem tile_chartSite {s : TileScale} (hN : N = 2 * r + 1)
    (hr : r + 1 ≤ b / 2 * q ∧ b / 2 * q + r + 2 ≤ b * q)
    (hc : ∀ a, torusDist (ctr a) 0 + 16 * s.chartN ≤ r) {a : T} (ha : ctr a = 0) :
    tile_site b q (16 * s.chartN) ctr a = chartSite b q s := by
  funext p
  have hn : chartSide s = 2 * (16 * s.chartN) + 1 := by unfold chartSide; omega
  have h1 := tile_site_val (b := b) (q := q) hN hn hr hc a p
  have p1 := p.1.isLt
  have p2 := p.2.isLt
  have h0 := hc a
  have e0 : (cen (ctr a)).1 = 0 ∧ (cen (ctr a)).2 = 0 := by
    rw [ha]
    exact ⟨ZMod.valMinAbs_zero _, ZMod.valMinAbs_zero _⟩
  have key : ∀ k < chartSide s, (Fin.ofNat (b * q) (b / 2 * q + k - 16 * s.chartN)).val =
      b / 2 * q + k - 16 * s.chartN := fun k hk => Nat.mod_eq_of_lt (by omega)
  have k1 : (chartSite b q s p).1.val = b / 2 * q + p.1.val - 16 * s.chartN := key _ p1
  have k2 : (chartSite b q s p).2.val = b / 2 * q + p.2.val - 16 * s.chartN := key _ p2
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

end Sites

/-! ### The density of the base law -/

section Base

attribute [local instance] tile_std tile_tileGauss_prob

/-- A law dominated by a multiple of `ν` has a density that is bounded at every point. -/
private theorem tile_rn {X : Type*} [MeasurableSpace X] {ν β : Measure X} [IsFiniteMeasure ν]
    [IsFiniteMeasure β] {c : ENNReal} (hc : c ≠ ⊤) (h : β ≤ c • ν) :
    ∃ f : X → ENNReal, Measurable f ∧ (∀ x, f x ≤ c) ∧ β = ν.withDensity f := by
  have : IsFiniteMeasure (c • ν) := ⟨by
    rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top _ _)⟩
  have h1 := Measure.withDensity_rnDeriv_eq β (c • ν) (Measure.absolutelyContinuous_of_le h)
  have h2 := Measure.rnDeriv_le_one_of_le h
  have hm : Measurable fun x => min (β.rnDeriv (c • ν) x) 1 :=
    (Measure.measurable_rnDeriv _ _).min measurable_const
  refine ⟨fun x => c * min (β.rnDeriv (c • ν) x) 1, hm.const_mul c, fun x => ?_, ?_⟩
  · exact (mul_le_mul_right (min_le_right _ _) c).trans_eq (mul_one c)
  · have h3 : (c • ν).withDensity (fun x => min (β.rnDeriv (c • ν) x) 1) = β := by
      refine Eq.trans (withDensity_congr_ae ?_) h1
      filter_upwards [h2] with x hx
      exact min_eq_left hx
    refine h3.symm.trans ?_
    rw [withDensity_smul_measure, ← withDensity_smul _ hm]
    rfl

variable {J : Type} [Fintype J]

/-- An event that holds for all uniform variables in the cube outside a set of the base law. -/
private theorem tile_prod_le {X : Type*} [MeasurableSpace X] {β : Measure X} [SFinite β]
    {t : ENNReal} {B : Set X} (hB : β B ≤ t) {A : Set (X × (J → ℝ))}
    (hA : ∀ w ∈ A, w.1 ∈ B ∨ ¬ ∀ j, |w.2 j| ≤ 1) : (β.prod (cubeLaw J)) A ≤ t := by
  have := cubeLaw_isProbability J
  have h1 : cubeLaw J {θ | ¬ ∀ j, |θ j| ≤ 1} = 0 := ae_iff.1 (tile_cube J)
  have hsub : A ⊆ B ×ˢ Set.univ ∪ Set.univ ×ˢ {θ | ¬ ∀ j, |θ j| ≤ 1} := fun w hw =>
    (hA w hw).imp (fun h => ⟨h, trivial⟩) fun h => ⟨trivial, h⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [Measure.prod_prod, Measure.prod_prod, h1, mul_zero, add_zero, measure_univ, mul_one]
  exact hB

/-- For the charts on disjoint squares the density test of one of them fails with probability at
most `Λ₀ T C_p e^{-a u}` under a law of density at most `Λ₀`. -/
private theorem tile_union {T Υ : Type} [Fintype T] [MeasurableSpace Υ] {μ : Measure Υ}
    [IsProbabilityMeasure μ] {u C a₀ Cp M d : ℝ} {n P : ℕ} (o : Sq n)
    (site : T → Sq n → Fin P × Fin P) (hsite : ∀ a, Function.Injective (site a))
    {Dom Sk : Set ((Sq n → ℝ) × Υ)}
    {Φ : ℝ → (Sq n → ℝ) × Υ → Sq n → ℝ} {τ : ℝ → (Sq n → ℝ) × Υ → ℝ}
    {DomC : Υ → Set (Sq n → ℂ)}
    (h' : ChartFine u C a₀ Cp M d o μ Dom Sk Φ τ DomC) {Λ₀ : ℝ} (hΛ : 0 ≤ Λ₀)
    {β : Measure ((T → Υ) × TileField P)}
    (hβ : β ≤ ENNReal.ofReal Λ₀ • (Measure.pi fun _ : T => μ).prod (tileGauss P)) :
    β {w | ∃ a, (w.2 ∘ site a, w.1 a) ∉ Sk} ≤
      ENNReal.ofReal (Λ₀ * (Fintype.card T * (Cp * Real.exp (-(accA a₀ * u))))) := by
  have key : ∀ (S : Set ((Sq n → ℝ) × Υ)) (t : ℝ), MeasurableSet S →
      ((stdGauss (Sq n)).prod μ) Sᶜ ≤ ENNReal.ofReal t →
      ((Measure.pi fun _ : T => μ).prod (tileGauss P))
        {w | ∃ a, (w.2 ∘ site a, w.1 a) ∉ S} ≤ ENNReal.ofReal (Fintype.card T * t) := by
    intro S t hS ht
    have e : {w : (T → Υ) × TileField P | ∃ a, (w.2 ∘ site a, w.1 a) ∉ S} =
        ⋃ a, tile_loc site a ⁻¹' Sᶜ := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, Set.mem_compl_iff, tile_loc]
    rw [e, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    refine (measure_iUnion_fintype_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal t) fun a _ => ?_).trans_eq ?_
    · rw [(tile_loc_mp site (hsite a)).measure_preimage hS.compl.nullMeasurableSet]
      exact ht
    · rw [Finset.card_univ, nsmul_eq_mul]
  refine (hβ _).trans ?_
  rw [smul_apply, smul_eq_mul, ENNReal.ofReal_mul hΛ]
  exact mul_le_mul_right (key Sk _ h'.meas_test h'.test_prob) _

variable {Υ : Type} [MeasurableSpace Υ] {n b q : ℕ} {K ε : ℝ} {o : Sq n}
  {Dom Sk : Set ((Sq n → ℝ) × Υ)} {site : Option J → Sq n → Fin (b * q) × Fin (b * q)}
  {μ : Measure Υ} [IsProbabilityMeasure μ] {g : (Option J → Υ) × TileField (b * q) → ENNReal}

/-- The pairs for which a chart is outside its domain or its additional test. -/
private theorem tile_bad {u C C₁ D a₀ Cp M d Λ t : ℝ} {Ret : Set ((Sq n → ℝ) × Υ)}
    {bf : (Sq n → ℝ) × Υ → Sq n → ℝ} {Φ : ℝ → (Sq n → ℝ) × Υ → Sq n → ℝ}
    {τ jc : ℝ → (Sq n → ℝ) × Υ → ℝ} {DomC : Υ → Set (Sq n → ℂ)}
    (h : ChartMap u C C₁ D o μ Dom Ret bf Φ τ jc) (hF : ChartFine u C a₀ Cp M d o μ Dom Sk Φ τ DomC)
    (hs : Function.Injective fun p : Option J × Sq n => site p.1 p.2) (hΛ : 0 ≤ Λ)
    (hg : ∀ w, g w ≤ ENNReal.ofReal Λ) (hgD : ∀ w ∉ tile_dom site Dom, g w = 0)
    (ht : Λ * (Fintype.card (Option J) * (Cp * Real.exp (-(accA a₀ * u)))) ≤ t) :
    (((Measure.pi fun _ : Option J => μ).prod (tileGauss (b * q))).withDensity g)
      {w | ∃ a, tile_loc site a w ∉ Dom ∩ Sk} ≤ ENNReal.ofReal t := by
  set ν := (Measure.pi fun _ : Option J => μ).prod (tileGauss (b * q)) with hν
  have hle : ν.withDensity g ≤ ENNReal.ofReal Λ • ν := by
    refine (withDensity_mono (Filter.Eventually.of_forall hg)).trans ?_
    rw [withDensity_const]
  have h1 := (tile_union o site (tile_one_inj hs) hF hΛ hle)
  have h2 : (ν.withDensity g) (tile_dom site Dom)ᶜ = 0 := by
    have hD : MeasurableSet (tile_dom site Dom)ᶜ := (tile_dom_meas h.meas_dom).compl
    rw [withDensity_apply _ hD, setLIntegral_congr_fun hD fun w hw => hgD w hw]
    exact lintegral_zero
  have hsub : {w : (Option J → Υ) × TileField (b * q) | ∃ a, tile_loc site a w ∉ Dom ∩ Sk} ⊆
      (tile_dom site Dom)ᶜ ∪ {w | ∃ a, (w.2 ∘ site a, w.1 a) ∉ Sk} := by
    rintro w ⟨a, ha⟩
    by_cases hd : w ∈ tile_dom site Dom
    · exact Or.inr ⟨a, fun hk => ha ⟨hd a, hk⟩⟩
    · exact Or.inl hd
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [h2, zero_add]
  exact h1.trans (ENNReal.ofReal_le_ofReal ht)

end Base

section Select

attribute [local instance] tile_std tile_tileGauss_prob

variable {α L : Type} [Fintype α] [MeasurableSpace L] {π : Measure L} [IsProbabilityMeasure π]
  {Q : ℕ} {e : α → Fin Q × Fin Q} {Λ : ℝ} {β : Measure ((α → ℝ) × L)} [IsProbabilityMeasure β]

private theorem tile_select (he : Function.Injective e) (hΛ : 0 ≤ Λ)
    (hβ : β ≤ ENNReal.ofReal Λ • (stdGauss α).prod π) {G : (α → ℝ) × L → Prop}
    (hG : ∀ᵐ w ∂β, G w) {R : Set ((α → ℝ) × L)} (hR : MeasurableSet R) (hRβ : ∀ᵐ w ∂β, w ∈ R) :
    ∃ q : TileField Q × L → ℝ, Measurable q ∧ (∀ w, 0 ≤ q w) ∧ (∀ w, q w ≤ Λ) ∧
      ∫ w, q w ∂(tileGauss Q).prod π = 1 ∧ (∀ w, (w.1 ∘ e, w.2) ∉ R → q w = 0) ∧
      (∀ ℓ x x', (∀ i ∈ Set.range e, x i = x' i) → q (x, ℓ) = q (x', ℓ)) ∧
      ∀ᵐ w ∂(tileGauss Q).prod π, q w ≠ 0 → G (w.1 ∘ e, w.2) := by
  obtain ⟨f, hf, hfΛ, hfβ⟩ := tile_rn ENNReal.ofReal_ne_top hβ
  set F : (α → ℝ) × L → ENNReal := R.indicator f with hFd
  have hF : Measurable F := hf.indicator hR
  have hFf : ∀ w, F w ≤ f w := fun w => Set.indicator_le_self _ _ _
  have hFt : ∀ w, F w ≠ ⊤ := fun w =>
    (((hFf w).trans (hfΛ w)).trans_lt ENNReal.ofReal_lt_top).ne
  have hmp : MeasurePreserving (fun w : TileField Q × L => (w.1 ∘ e, w.2))
      ((tileGauss Q).prod π) ((stdGauss α).prod π) :=
    (tile_marginal he).prod (MeasurePreserving.id π)
  have hq : Measurable fun w : TileField Q × L => (F (w.1 ∘ e, w.2)).toReal :=
    (hF.comp hmp.measurable).ennreal_toReal
  refine ⟨fun w => (F (w.1 ∘ e, w.2)).toReal, hq, fun w => ENNReal.toReal_nonneg,
    fun w => ENNReal.toReal_le_of_le_ofReal hΛ ((hFf _).trans (hfΛ _)), ?_, fun w hw => ?_,
    fun ℓ x x' hx => ?_, ?_⟩
  · have hm : ∫⁻ w, F w ∂(stdGauss α).prod π = 1 := by
      have h1 : β R = 1 := by
        have := measure_congr (μ := β) (s := R) (t := Set.univ)
          (Filter.eventuallyEqSet_univ.2 hRβ)
        rw [this, measure_univ]
      rw [hFd, lintegral_indicator hR, ← withDensity_apply _ hR, ← hfβ, h1]
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun w => ENNReal.toReal_nonneg) hq.aestronglyMeasurable]
    have h2 : ∫⁻ w, ENNReal.ofReal (F (w.1 ∘ e, w.2)).toReal ∂(tileGauss Q).prod π = 1 := by
      rw [← hm, ← hmp.lintegral_comp hF]
      exact lintegral_congr fun w => ENNReal.ofReal_toReal (hFt _)
    rw [h2, ENNReal.toReal_one]
  · dsimp only
    rw [hFd, Set.indicator_of_notMem hw, ENNReal.toReal_zero]
  · have h1 : x ∘ e = x' ∘ e := funext fun p => hx _ ⟨p, rfl⟩
    dsimp only
    rw [h1]
  · rw [hfβ, ae_withDensity_iff hf] at hG
    filter_upwards [hmp.quasiMeasurePreserving.ae hG] with w hw hq0
    refine hw fun h0 => hq0 ?_
    have h1 := hFf (w.1 ∘ e, w.2)
    rw [h0, nonpos_iff_eq_zero] at h1
    rw [h1, ENNReal.toReal_zero]

end Select

section Tests

attribute [local instance] tile_std tile_tileGauss_prob

variable {s : TileScale} {Q : Finset (Site (coreSide s.M))}

/-- The central sites of the squares: the pins and the centre. -/
def tile_ctr {N : ℕ} (Q : Finset (Site N)) : Option {z // z ∈ Q} → Site N :=
  fun a => a.elim 0 Subtype.val

private theorem tile_sites (hrc : s.rc = ⌈8 * Real.sqrt s.M⌉₊) (hc : 16 * s.chartN ≤ s.rc)
    (hQ1 : ∀ z ∈ Q, 32 * s.chartN + 1 < torusDist z 0 ∧ torusDist z 0 + 16 * s.chartN + 1 ≤ s.rc)
    (hQ2 : ∀ z ∈ Q, ∀ z' ∈ Q, z ≠ z' → 32 * s.chartN + 1 < torusDist z z') :
    coreSide s.M = 2 * s.rc + 1 ∧ (∀ a, torusDist (tile_ctr Q a) 0 + 16 * s.chartN ≤ s.rc) ∧
      ∀ a b, a ≠ b → 2 * (16 * s.chartN) + 1 < torusDist (tile_ctr Q a) (tile_ctr Q b) := by
  have h0 : torusDist (0 : Site (coreSide s.M)) 0 = 0 := by simp [torusDist, cyclicDist]
  have hsym : ∀ x y : Site (coreSide s.M), torusDist x y = torusDist y x := fun x y => by
    simp only [torusDist, cyclicDist, min_comm]
  refine ⟨by rw [coreSide, hrc], fun a => ?_, fun a b hab => ?_⟩
  · cases a with
    | none => change torusDist (0 : Site (coreSide s.M)) 0 + _ ≤ _; omega
    | some j => have := (hQ1 j.val j.property).2; change torusDist j.val 0 + _ ≤ _; omega
  · cases a with
    | none =>
      cases b with
      | none => exact absurd rfl hab
      | some j =>
        have := (hQ1 j.val j.property).1
        change _ < torusDist 0 j.val
        rw [hsym]
        omega
    | some i =>
      cases b with
      | none => have := (hQ1 i.val i.property).1; change _ < torusDist i.val 0; omega
      | some j =>
        have := hQ2 i.val i.property j.val j.property fun h => hab (congrArg some (Subtype.ext h))
        change _ < torusDist i.val j.val
        omega

variable {N r c n b q : ℕ} [NeZero N] [NeZero b] [NeZero q] {T : Type} [Fintype T]
  {ctr : T → Site N}

/-- The sites of the squares in the core square. -/
def tile_mask (c n : ℕ) (ctr : T → Site N) : Finset (Site N) :=
  Finset.univ.image fun p : T × Sq n => tile_sq c (ctr p.1) p.2

omit [NeZero N] in
private theorem tile_mask_card : (tile_mask c n ctr).card ≤ Fintype.card T * n ^ 2 := by
  refine Finset.card_image_le.trans (le_of_eq ?_)
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, sq]

variable {Υ : Type} [MeasurableSpace Υ] {μ : Measure Υ} [IsProbabilityMeasure μ]
  {Ret : Set ((Sq n → ℝ) × Υ)}

/-- The test that the field in the square `a` is retained. -/
def tile_test (c : ℕ) (ctr : T → Site N) (Ret : Set ((Sq n → ℝ) × Υ)) (a : T) :
    Set ((Site N → ℝ) × (T → Υ)) := {w | (w.1 ∘ tile_sq c (ctr a), w.2 a) ∈ Ret}

private theorem tile_test_spec (hs : Function.Injective fun p : T × Sq n =>
      tile_site b q c ctr p.1 p.2) (hR : MeasurableSet Ret) {t : ℝ}
    (hd : ((stdGauss (Sq n)).prod μ) Retᶜ ≤ ENNReal.ofReal t) :
    (∀ a, MeasurableSet (tile_test c ctr Ret a)) ∧
      (∀ a X X' Y, (∀ x ∈ tile_mask c n ctr, X x = X' x) →
        ((X, Y) ∈ tile_test c ctr Ret a ↔ (X', Y) ∈ tile_test c ctr Ret a)) ∧
      ∀ a, ((stdGauss (Site N)).prod (Measure.pi fun _ : T => μ)) (tile_test c ctr Ret a)ᶜ ≤
        ENNReal.ofReal t := by
  have hinj : ∀ a, Function.Injective (tile_sq (n := n) c (ctr a)) := fun a p p' h =>
    tile_one_inj hs a (congrArg (coreAt b q) h)
  have hmp : ∀ a, MeasurePreserving
      (fun w : (Site N → ℝ) × (T → Υ) => (w.1 ∘ tile_sq (n := n) c (ctr a), w.2 a))
      ((stdGauss (Site N)).prod (Measure.pi fun _ : T => μ)) ((stdGauss (Sq n)).prod μ) :=
    fun a => (tile_marginal (hinj a)).prod (measurePreserving_eval (fun _ : T => μ) a)
  refine ⟨fun a => hR.preimage (hmp a).measurable, fun a X X' Y hX => ?_, fun a => ?_⟩
  · have e : X ∘ tile_sq (n := n) c (ctr a) = X' ∘ tile_sq (n := n) c (ctr a) := funext fun p =>
      hX _ (Finset.mem_image.2 ⟨(a, p), Finset.mem_univ _, rfl⟩)
    change (X ∘ _, Y a) ∈ Ret ↔ (X' ∘ _, Y a) ∈ Ret
    rw [e]
  · refine le_trans (le_of_eq ?_) hd
    exact (hmp a).measure_preimage hR.compl.nullMeasurableSet

/-- The density on the tile of a law on the core that is carried by the tests. -/
private theorem tile_law (hN : N = 2 * r + 1)
    (hr : r + 1 ≤ b / 2 * q ∧ b / 2 * q + r + 2 ≤ b * q)
    (htm : ∀ a, MeasurableSet (tile_test c ctr Ret a)) {Λ : ℝ}
    (hΛ : 0 ≤ Λ) {β : Measure ((Site N → ℝ) × (T → Υ))} [IsProbabilityMeasure β]
    (hβ : β ≤ ENNReal.ofReal Λ • (stdGauss (Site N)).prod (Measure.pi fun _ : T => μ))
    {G : (Site N → ℝ) → Prop}
    (hG : ∀ᵐ w ∂β, (∀ a, w ∈ tile_test c ctr Ret a) ∧ G w.1) :
    ∃ f : TileField (b * q) × (T → Υ) → ℝ, Measurable f ∧ (∀ w, 0 ≤ f w) ∧ (∀ w, f w ≤ Λ) ∧
      ∫ w, f w ∂(tileGauss (b * q)).prod (Measure.pi fun _ : T => μ) = 1 ∧
      (∀ w, w.swap ∉ tile_dom (tile_site b q c ctr) Ret → f w = 0) ∧
      (∀ ℓ x x', (∀ i ∈ tileSquare b q r, x i = x' i) → f (x, ℓ) = f (x', ℓ)) ∧
      ∀ᵐ w ∂(tileGauss (b * q)).prod (Measure.pi fun _ : T => μ),
        f w ≠ 0 → G (w.1 ∘ coreAt b q) := by
  obtain ⟨hinj, hsq, -⟩ := tile_core (b := b) (q := q) hN hr
  have hRm : MeasurableSet {w | ∀ a, w ∈ tile_test (c := c) (ctr := ctr) (Ret := Ret) a} := by
    have e : {w | ∀ a, w ∈ tile_test (c := c) (ctr := ctr) (Ret := Ret) a} =
        ⋂ a, tile_test c ctr Ret a := by ext w; simp
    rw [e]
    exact MeasurableSet.iInter htm
  obtain ⟨f, q1, q2, q3, q4, q5, q6, q7⟩ := tile_select (Q := b * q) hinj hΛ hβ
    (G := fun w => G w.1) (hG.mono fun w hw => hw.2) hRm (hG.mono fun w hw => hw.1)
  refine ⟨f, q1, q2, q3, q4, fun w hw => q5 w hw, fun ℓ x x' hx => q6 ℓ x x' ?_, q7⟩
  rintro _ ⟨z, rfl⟩
  exact hx _ (hsq z)

end Tests

/-- A base law for tiles with pins on the core of §45.1 [sub:packet-1] at the inverse variance `M`,
the distance `d` and the size `κ`: for every mask of area at most `κ^{-60}` and at most `Ct κ^41`
tests on the mask and the labels, each of failure at most `κ^{-200}`, a law with density at most
`e^{κ^{0.82}}` that is carried by all tests and by the property `G` of the field. The laws of §45.4
[sub:packet-4] and of §60.3 [ss:well:3] are of this form. -/
def HasBaseLaw (M d κ Ct : ℝ) (G : (Site (coreSide M) → ℝ) → Prop) : Prop :=
  ∀ mask : Finset (Site (coreSide M)), packH M d ^ 2 * mask.card ≤ κ ^ (-60 : ℝ) →
    ∀ (Υ : Type) [MeasurableSpace Υ] (π : Measure Υ) [IsProbabilityMeasure π]
      (T : Type) [Fintype T] (test : T → Set ((Site (coreSide M) → ℝ) × Υ)),
      (Fintype.card T : ℝ) ≤ Ct * κ ^ (41 : ℝ) → (∀ a, MeasurableSet (test a)) →
      (∀ a X X' Y, (∀ x ∈ mask, X x = X' x) → ((X, Y) ∈ test a ↔ (X', Y) ∈ test a)) →
      (∀ a, ((stdGauss (Site (coreSide M))).prod π) (test a)ᶜ ≤
        ENNReal.ofReal (κ ^ (-200 : ℝ))) →
      ∃ β : Measure ((Site (coreSide M) → ℝ) × Υ), IsProbabilityMeasure β ∧
        β ≤ ENNReal.ofReal (Real.exp (κ ^ (0.82 : ℝ))) •
          (stdGauss (Site (coreSide M))).prod π ∧
        ∀ᵐ w ∂β, (∀ a, w ∈ test a) ∧ G w.1

/-- The parameters of a pure tile law with charts at precision `κ²`, for a free inverse variance:
the common part of the laws of §60 and §66.1. The distance `d` is that of the frame of §45.1
[sub:packet-1]; it differs from `4 - E` at the reference energy of §60. -/
structure IsPinScale (κ₀ Λ d₀ a₀ Bch CΘ C₀ κ d : ℝ) (q : ℕ) (s : TileScale) : Prop where
  /-- The size. -/
  size : κ₀ ≤ κ
  /-- The size of the frame is `κ`, and the distance is small. -/
  edge : edgeU s.M (4 - d) = κ ∧ |d| ≤ d₀
  /-- The inverse variance is an exponential of `κ`. -/
  mesh : 1 < s.M ∧ κ ≤ Λ * Real.log s.M ∧ Real.log s.M ≤ Λ * κ
  /-- The energy. -/
  energy : |4 - s.E| * s.M ≤ Λ * κ
  /-- The number of sites per unit. -/
  side : Real.sqrt s.M ≤ q ∧ (q : ℝ) ≤ Real.sqrt s.M + 1
  /-- The radius of the core. -/
  core : s.rc = ⌈8 * Real.sqrt s.M⌉₊
  /-- The charts. -/
  chart : s.v = κ ^ 2 ∧ s.a₀ = a₀ ∧ s.Bch = Bch ∧ s.CΘ = CΘ
  /-- The range of the central shifts. -/
  shift : s.R = κ ^ 3 * κ ^ (-C₀)
  /-- The mass of a mark and the bound of the densities. -/
  mass : 0 < s.p ∧ s.p * s.Λ ≤ 1 / 2 ∧ Real.exp (κ ^ (17 / 20 : ℝ)) ≤ s.Λ
  /-- There is no second alternative. -/
  pure : s.p' = 0 ∧ s.σ' = 0 ∧ s.Λ' = 1

/-! ### The tile with pins from the charts and the selected density -/

section Assemble

attribute [local instance] tile_std tile_tileGauss_prob

variable {s : TileScale} {b q : ℕ} [NeZero b] [NeZero q] {Q : Finset (Site (coreSide s.M))}
  {Υ : Type} [MeasurableSpace Υ] [StandardBorelSpace Υ] {μ : Measure Υ} [IsProbabilityMeasure μ]
  {C C₁ D a Cp : ℝ} {Dom Ret Sk : Set ((Sq (chartSide s) → ℝ) × Υ)}
  {bf : (Sq (chartSide s) → ℝ) × Υ → Sq (chartSide s) → ℝ}
  {Φ : ℝ → (Sq (chartSide s) → ℝ) × Υ → Sq (chartSide s) → ℝ}
  {τ Jc : ℝ → (Sq (chartSide s) → ℝ) × Υ → ℝ} {DomC : Υ → Set (Sq (chartSide s) → ℂ)}

private theorem tile_isPinLaw {κ d acc exc Cn W η Λq : ℝ}
    (h : ChartMap s.v C C₁ D (chartMid s) μ Dom Ret bf Φ τ Jc)
    (hF : ChartFine s.v C a Cp s.M (4 - s.E) (chartMid s) μ Dom Sk Φ τ DomC)
    (hv0 : 0 < s.v) (hκ0 : 0 < κ) (hrc : s.rc = ⌈8 * Real.sqrt s.M⌉₊)
    (hr : s.rc + 1 ≤ b / 2 * q ∧ b / 2 * q + s.rc + 2 ≤ b * q) (hc : 16 * s.chartN ≤ s.rc)
    (hM : 0 < s.M) (hp : 0 < s.p) (hp' : s.p' = 0) (hσ' : s.σ' = 0) (hΛ' : s.Λ' = 1)
    (hsm : s.p * s.Λ ≤ 1 / 2) (hf : s.IsFine) (hR0 : 0 ≤ s.R) (hRε : s.R ≤ s.v ^ (-(2 * C)))
    (hKΘ : s.v ^ C ≤ s.v ^ s.CΘ) (haa : s.a₀ ≤ a)
    (hnet : IsCellNet s.M d (κ ^ (-20 : ℝ)) {z | z ∈ Q})
    (hQ1 : ∀ z ∈ Q, 32 * s.chartN + 1 < torusDist z 0 ∧ torusDist z 0 + 16 * s.chartN + 1 ≤ s.rc)
    (hQ2 : ∀ z ∈ Q, ∀ z' ∈ Q, z ≠ z' → 32 * s.chartN + 1 < torusDist z z')
    (hQn : (Q.card : ℝ) ≤ κ ^ Cn) (hW : κ ^ (-W) ≤ s.v ^ (-(2 * C)))
    (hη : Q.card * (s.v ^ C * κ ^ (-W)) + s.v ^ C * s.R ≤ η)
    (hΛ0 : 0 ≤ Λq) (hΛ1 : Λq ≤ Real.exp (κ ^ (0.85 : ℝ))) (hΛ2 : Real.exp η * Λq ≤ s.Λ)
    (hb1 : Λq * ((Q.card + 1) * (Cp * Real.exp (-(accA a * s.v)))) ≤ Real.exp (-(s.a₀ * s.v)))
    (hb2 : Λq * ((Q.card + 1) * (Cp * Real.exp (-(accA a * s.v)))) ≤ exc)
    (hcmp : 4 * Q.card * Real.exp (-(a * s.v)) ≤ acc)
    {f : TileField (b * q) × (Option {z // z ∈ Q} → Υ) → ℝ}
    (hf1 : Measurable f) (hf0 : ∀ w, 0 ≤ f w) (hfΛ : ∀ w, f w ≤ Λq)
    (hfm : ∫ w, f w ∂(tileGauss (b * q)).prod (Measure.pi fun _ : Option {z // z ∈ Q} => μ) = 1)
    (hret : ∀ w, w.swap ∉ tile_dom (tile_site b q (16 * s.chartN) (tile_ctr Q)) Ret → f w = 0)
    (hfC : ∀ ℓ x x', (∀ i ∈ tileSquare b q s.rc, x i = x' i) → f (x, ℓ) = f (x', ℓ))
    {G : (Site (coreSide s.M) → ℝ) → Prop}
    (hG : ∀ᵐ w ∂(tileGauss (b * q)).prod (Measure.pi fun _ : Option {z // z ∈ Q} => μ),
      f w ≠ 0 → G (w.1 ∘ coreAt b q)) :
    ∃ p : PinTile b q, IsPinLaw s κ acc exc Cn W p ∧ tileCtr b q ∉ Set.range p.pos ∧
      IsCellNet s.M d (κ ^ (-20 : ℝ))
        {z : Site (coreSide s.M) | coreAt b q z ∈ Set.range p.pos} ∧
      ∀ᵐ w ∂p.base, G (w.2 ∘ coreAt b q) := by
  obtain ⟨hN, hctr, hsep⟩ := tile_sites hrc hc hQ1 hQ2
  have hn : chartSide s = 2 * (16 * s.chartN) + 1 := by unfold chartSide; omega
  have hsc := tile_chartSite (b := b) (q := q) hN hr hctr (a := none) rfl
  obtain ⟨hs, hsin, hadj, hsq, hmid⟩ := tile_site_spec (n := chartSide s) hN hn hr hctr hsep
  obtain ⟨hinj, -, hzero⟩ := tile_core (b := b) (q := q) hN hr
  have hval := tile_site_val (b := b) (q := q) hN hn hr hctr
  set site := tile_site (n := chartSide s) b q (16 * s.chartN) (tile_ctr Q) with hsite
  have hMv := tile_move h hv0
  set ε := s.v ^ (-(2 * C)) with hε
  set m := tile_cut ε Dom Φ τ with hm
  set jac := tile_jac ε Dom Jc with hjac
  set π : Measure (Option {z // z ∈ Q} → Υ) := Measure.pi fun _ => μ with hπ
  set amp := κ ^ (-W) with hamp
  have hamp0 : 0 ≤ amp := Real.rpow_nonneg hκ0.le _
  have hcardT : (Fintype.card (Option {z // z ∈ Q}) : ℝ) = Q.card + 1 := by
    rw [Fintype.card_option, Fintype.card_coe]
    push_cast
    rfl
  -- the density
  set g : (Option {z // z ∈ Q} → Υ) × TileField (b * q) → ENNReal :=
    fun w => ENNReal.ofReal (f w.swap) with hg
  have g1 : Measurable g := (hf1.comp measurable_swap).ennreal_ofReal
  have g2 : ∀ w, g w ≤ ENNReal.ofReal Λq := fun w => ENNReal.ofReal_le_ofReal (hfΛ _)
  have g3 : ∀ w ∉ tile_dom site Dom, g w = 0 := fun w hw => by
    rw [hg]
    dsimp only
    rw [hret w.swap (fun hw' => hw fun a => h.ret_sub (hw' a)), ENNReal.ofReal_zero]
  have hswap : MeasurePreserving Prod.swap (π.prod (tileGauss (b * q)))
      ((tileGauss (b * q)).prod π) := Measure.measurePreserving_swap
  have g4 : (π.prod (tileGauss (b * q))).withDensity g Set.univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    refine (hswap.lintegral_comp hf1.ennreal_ofReal).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal ?_ (Filter.Eventually.of_forall hf0), hfm,
      ENNReal.ofReal_one]
    refine Integrable.of_bound hf1.aestronglyMeasurable Λq (Filter.Eventually.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (hf0 w)]
    exact hfΛ w
  have gC : ∀ ℓ x x', (∀ i ∈ tileSquare b q s.rc, x i = x' i) → g (ℓ, x) = g (ℓ, x') :=
    fun ℓ x x' hx => congrArg ENNReal.ofReal (hfC ℓ x x' hx)
  -- the parameters
  set δs : Option {z // z ∈ Q} → ℝ := fun a => a.elim s.R fun _ => amp with hδs
  have hδε : ∀ a, δs a ≤ ε := by
    intro a
    cases a with
    | none => exact hRε
    | some j => exact hW
  have hκ' : ∑ a, s.v ^ C * δs a ≤ η := by
    rw [Fintype.sum_option]
    simp only [hδs, Option.elim_none, Option.elim_some, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, nsmul_eq_mul]
    linarith
  have hSM := tile_small hMv hs hδε hκ' (C := tileSquare b q s.rc) fun a => by
    rintro _ ⟨p, rfl⟩
    exact hsin a p
  set adm : Set (({z // z ∈ Q} → ℝ) × ℝ) := {k | (∀ j, |k.1 j| ≤ 1) ∧ |k.2| ≤ s.R} with hadm
  have hadmM : MeasurableSet adm := by
    have e : adm = (⋂ j, {k : ({z // z ∈ Q} → ℝ) × ℝ | |k.1 j| ≤ 1}) ∩ {k | |k.2| ≤ s.R} := by
      ext k; simp [hadm]
    rw [e]
    refine (MeasurableSet.iInter fun j => ?_).inter
      (measurableSet_le (continuous_abs.measurable.comp measurable_snd) measurable_const)
    exact measurableSet_le (continuous_abs.measurable.comp
      ((measurable_pi_apply j).comp measurable_fst)) measurable_const
  set sh : ({z // z ∈ Q} → ℝ) × ℝ → Option {z // z ∈ Q} → ℝ :=
    fun k => tile_ys (fun j => amp * k.1 j) k.2 with hsh
  have hshM : Measurable sh := by
    refine tile_ys_meas (measurable_pi_iff.2 fun j => Measurable.const_mul ?_ amp) measurable_snd
    exact (measurable_pi_apply j).comp measurable_fst
  have hsa : ∀ k ∈ adm, ∀ a, |sh k a| ≤ δs a := by
    rintro k ⟨hk1, hk2⟩ a
    cases a with
    | none => change |-k.2| ≤ s.R; rwa [abs_neg]
    | some j =>
      change |-(amp * k.1 j)| ≤ amp
      rw [abs_neg, abs_mul, abs_of_nonneg hamp0]
      exact mul_le_of_le_one_right hamp0 (hk1 j)
  obtain ⟨out, o1, o2, o3, o4, o5, o6⟩ := tile_out (π := π) hSM hΛ0 g1 g2 g3 gC hadmM hshM hsa
  have hO : tile_IsOut μ site m amp s.R g out := fun θ hθ y hy => o6 (θ, y) ⟨hθ, hy⟩
  have ob : ∀ k ℓ x, 0 ≤ out k ℓ x ∧ out k ℓ x ≤ s.Λ := fun k ℓ x =>
    ⟨(o2 k ℓ x).1, (o2 k ℓ x).2.trans hΛ2⟩
  have hsΛ : 0 ≤ s.Λ := (mul_nonneg (Real.exp_nonneg _) hΛ0).trans hΛ2
  have ha0 : Real.exp (-(a * s.v)) ≤ Real.exp (-(s.a₀ * s.v)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right haa hv0.le))
  have hbad : ∀ t, Λq * ((Q.card + 1) * (Cp * Real.exp (-(accA a * s.v)))) ≤ t →
      ((π.prod (tileGauss (b * q))).withDensity g) {w | ∃ a, tile_loc site a w ∉ Dom ∩ Sk} ≤
        ENNReal.ofReal t := fun t ht =>
    tile_bad h hF hs hΛ0 g2 g3 (by rw [hcardT]; exact ht)
  set pos : {z // z ∈ Q} → Fin (b * q) × Fin (b * q) := fun j => coreAt b q j.val with hpos
  have hposs : ∀ j, pos j = site (some j) (chartMid s) := fun j =>
    (hmid (some j) (chartMid s) rfl rfl).symm
  have hcut : ∀ {y w}, w ∈ Dom → |y| ≤ ε → m y w = Φ (τ y w) w :=
    fun hw hy => ite_eq_left ⟨hw, hy⟩
  have hext : ∀ w ∈ Dom ∩ Sk, ∀ y : ℝ, |y| ≤ ε →
      IsUnit (chartPencil s.M (4 - s.E) (chartSide s) (m y w)).det ∧
      IsUnit (chartPencil s.M (4 - s.E) (chartSide s) w.1 + y • pointProj ℝ (chartMid s)).det ∧
      OpLe (schurS (bdry ℝ (chartSide s)) (chartPencil s.M (4 - s.E) (chartSide s) (m y w)) -
        schurS (bdry ℝ (chartSide s)) (chartPencil s.M (4 - s.E) (chartSide s) w.1 +
          y • pointProj ℝ (chartMid s))) (Real.exp (-(a * s.v))) := fun w hw y hy => by
    rw [hcut hw.1 hy]
    exact hF.exterior w hw y hy
  have hctrsq : tileCtr b q = site none (chartMid s) := by
    rw [hmid none (chartMid s) rfl rfl]
    exact hzero.symm
  have hregion : ∀ i, i ∉ ⋃ j, Set.range (site (some j)) → ∀ j, pos j ≠ i := by
    rintro i hi j rfl
    exact hi (Set.mem_iUnion.2 ⟨j, chartMid s, (hposs j).symm⟩)
  have hposI : Function.Injective pos := fun i j hij => Subtype.ext (hinj hij)
  have hcenter : ((π.prod (tileGauss (b * q))).withDensity g)
      {w | tile_loc site none w ∉ Dom ∩ Sk} ≤ ENNReal.ofReal (Real.exp (-(s.a₀ * s.v))) := by
    refine le_trans (measure_mono ?_) (hbad _ hb1)
    exact fun w (hw : tile_loc site none w ∉ Dom ∩ Sk) => ⟨none, hw⟩
  have hoffp : ∀ (t : {z // z ∈ Q} → ℝ) (w : (Option {z // z ∈ Q} → Υ) × TileField (b * q)) i,
      i ∉ ⋃ j, Set.range (site (some j)) → tile_map site m (tile_ys t 0) w i =
        pinField pos s.M t w.2 i := by
    intro t w i hi
    have e : pinField pos s.M t w.2 i = w.2 i := by
      rw [pinField, Pi.add_apply, Finset.sum_apply, Finset.sum_eq_zero, add_zero]
      exact fun j _ => Pi.single_eq_of_ne (hregion i hi j).symm _
    rw [e]
    rcases tile_cases site i with ⟨a, p, rfl⟩ | hi'
    · cases a with
      | none =>
        rw [tile_map_at hs, tile_ys, neg_zero, hMv.zero]
        rfl
      | some j =>
        exact absurd ((Set.mem_iUnion (s := fun j => Set.range (site (some j)))).2 ⟨j, p, rfl⟩) hi
    · exact tile_map_off _ _ hi'
  have hctrpos : tileCtr b q ∉ Set.range pos := by
    rintro ⟨j, hj⟩
    have h2 : coreAt b q j.val = coreAt b q (0 : Site (coreSide s.M)) := hj.trans hzero.symm
    have h3 := (hQ1 j.val j.property).1
    rw [hinj h2] at h3
    simp [torusDist, cyclicDist] at h3
  refine ⟨tile_pin μ site m pos amp g out, ?_, hctrpos, ?_, ?_⟩
  · refine
      { tile := tile_tileLaw hMv hs hsc hr hc hM hp hp' hσ' hΛ' hsΛ hsm hf hR0 hRε hKΘ g4 o1 ob o3
          hO (h.meas_dom.inter hF.meas_test) hcenter fun w hw y hy => ?_
        prior := inferInstanceAs (IsProbabilityMeasure π)
        borel := inferInstanceAs (StandardBorelSpace (Option {z // z ∈ Q} → Υ))
        meas_base := g1
        base_le := fun w => (g2 w).trans (ENNReal.ofReal_le_ofReal hΛ1)
        base_mass := g4
        base_core := gC
        meas_pin := (tile_map_meas hMv hs).comp
          ((tile_ys_meas measurable_fst measurable_const).prodMk measurable_snd)
        present := tile_present hMv hs g4 o1 hR0 hO
        amp_eq := rfl
        pins := ?_
        card_le := le_trans (le_of_eq (congrArg Nat.cast (Fintype.card_coe Q))) hQn
        pos_inj := hposI
        pos_core := fun j => (tile_core (b := b) (q := q) hN hr).2.1 _
        region_core := ⟨?_, ?_⟩
        pin_off := hoffp
        compare := ?_ }
    · obtain ⟨e1, e2, e3⟩ := hext w hw y hy
      exact ⟨e1, e2, tile_opLe_mono e3 ha0⟩
    · obtain ⟨-, -, B, x, m₁, m₂, S, k1, -, -, -, k5, -⟩ := hnet
      obtain ⟨i, -⟩ := k1 0
      obtain ⟨z, hz, -⟩ := k5 i
      exact ⟨⟨z, hz.2⟩⟩
    · refine Set.iUnion_subset fun j => ?_
      rintro _ ⟨p, rfl⟩
      have k1 := hval (some j) p
      have k2 := (hQ1 j.val j.property).2
      have k3 := (tile_abs_le hN (tile_ctr Q (some j)).1).1
      have k4 := (tile_abs_le hN (tile_ctr Q (some j)).2).1
      have k5 : cyclicDist (tile_ctr Q (some j)).1 0 ≤ torusDist j.val 0 := le_max_left _ _
      have k6 : cyclicDist (tile_ctr Q (some j)).2 0 ≤ torusDist j.val 0 := le_max_right _ _
      have k7 := abs_le.1 (show |(cen (tile_ctr Q (some j))).1| ≤ (torusDist j.val 0 : ℤ) by
        change |(tile_ctr Q (some j)).1.valMinAbs| ≤ _; omega)
      have k8 := abs_le.1 (show |(cen (tile_ctr Q (some j))).2| ≤ (torusDist j.val 0 : ℤ) by
        change |(tile_ctr Q (some j)).2.valMinAbs| ≤ _; omega)
      have p1 := p.1.isLt
      have p2 := p.2.isLt
      rw [tile_mem_square hr, abs_le, abs_le]
      omega
    · intro hmem
      obtain ⟨j, p, hp⟩ := Set.mem_iUnion.1 hmem
      rw [hctrsq] at hp
      have := congrArg Prod.fst (hs (a₁ := (some j, p)) (a₂ := (none, chartMid s)) hp)
      exact Option.some_ne_none j this
    · have : SFinite ((π.prod (tileGauss (b * q))).withDensity g) := inferInstance
      refine tile_prod_le (hbad _ hb2) fun w hw => ?_
      by_contra hno
      rw [not_or, not_not] at hno
      obtain ⟨hw1, hw2⟩ := hno
      have hw3 : ∀ a, tile_loc site a w.1 ∈ Dom ∩ Sk := fun a => by
        by_contra ha
        exact hw1 ⟨a, ha⟩
      refine hw ?_
      have h2 := pinsOK_of_squares (s := s) (tile_pin μ site m pos amp g out)
        (fun j => site (some j)) (chartMid s) (fun j => tile_one_inj hs (some j))
        (fun j => (hposs j).symm) (fun j i i' => ?_)
        (fun j j' hj i i' => ⟨fun e => hj ?_, hadj _ _ (fun e => hj (Option.some.inj e)) i i'⟩) rfl
        (Real.exp_nonneg (-(a * s.v))) (t := fun j => amp * w.2 j) (w := w.1) fun j => ?_
      · obtain ⟨k1, k2, k3⟩ := h2
        have k4 : 4 * (Fintype.card {z // z ∈ Q} : ℝ) * Real.exp (-(a * s.v)) ≤ acc := by
          rw [Fintype.card_coe]; exact hcmp
        exact ⟨k1, k2, fun v => (k3 v).trans (mul_le_mul_of_nonneg_right k4 (Real.sqrt_nonneg _))⟩
      · obtain ⟨c₁, c₂, -, -, hc⟩ := hsq (some j)
        rw [tile_kin, tileHop, Matrix.of_apply]
        have e1 : ((site (some j) i).1.val : ℤ) - (site (some j) i').1.val =
            (i.1.val : ℤ) - i'.1.val := by have := hc i; have := hc i'; omega
        have e2 : ((site (some j) i).2.val : ℤ) - (site (some j) i').2.val =
            (i.2.val : ℤ) - i'.2.val := by have := hc i; have := hc i'; omega
        rw [e1, e2]
        by_cases hi : i = i'
        · subst hi
          simp
        · rw [ite_eq_right hi, ite_eq_right hi]
          split_ifs <;> simp
      · exact Option.some.inj (congrArg Prod.fst (hs (a₁ := (some j, i)) (a₂ := (some j', i')) e))
      · have k1 := hext _ (hw3 (some j)) (-(amp * w.2 j)) (by
          rw [abs_neg, abs_mul, abs_of_nonneg hamp0]
          exact (mul_le_of_le_one_right hamp0 (hw2 j)).trans hW)
        have e : tile_map site m (tile_ys (fun j => amp * w.2 j) 0) w.1 ∘ site (some j) =
            m (-(amp * w.2 j)) (tile_loc site (some j) w.1) :=
          funext fun p => tile_map_at hs _ _ _ p
        rw [neg_smul, ← sub_eq_add_neg, ← e] at k1
        exact k1
  · have e : {z : Site (coreSide s.M) | coreAt b q z ∈ Set.range pos} = {z | z ∈ Q} := by
      ext z
      constructor
      · rintro ⟨j, hj⟩
        rw [← hinj hj]
        exact j.property
      · exact fun hz => ⟨⟨z, hz⟩, rfl⟩
    exact e ▸ hnet
  · change ∀ᵐ w ∂(π.prod (tileGauss (b * q))).withDensity g, G (w.2 ∘ coreAt b q)
    rw [ae_withDensity_iff g1]
    filter_upwards [hswap.quasiMeasurePreserving.ae hG] with w hw hw0
    refine hw fun h0 => hw0 ?_
    rw [hg]
    dsimp only
    rw [h0, ENNReal.ofReal_zero]

end Assemble

/-! ### Large sizes -/

section Large

open Filter Topology

private theorem tile_ev_poly (K r c : ℝ) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, K * x ^ r ≤ Real.exp (c * x) := by
  have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero r c hc).const_mul K
  rw [mul_zero] at h1
  filter_upwards [h1.eventually (ge_mem_nhds one_pos)] with x hx
  have h2 := mul_le_mul_of_nonneg_right hx (Real.exp_pos (c * x)).le
  rwa [mul_assoc, mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one,
    one_mul] at h2

private theorem tile_ev_pow : ∀ᶠ x : ℝ in atTop, 1 + x ^ (0.82 : ℝ) ≤ x ^ (0.85 : ℝ) := by
  filter_upwards [(tendsto_rpow_atTop (show (0 : ℝ) < 0.03 by norm_num)).eventually_ge_atTop 2,
    eventually_ge_atTop 1] with x hx hx1
  have hx0 : 0 < x := by linarith
  have h1 : 1 ≤ x ^ (0.82 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have h2 : x ^ (0.85 : ℝ) = x ^ (0.82 : ℝ) * x ^ (0.03 : ℝ) := by
    rw [← Real.rpow_add hx0]; norm_num
  rw [h2]
  nlinarith

/-- The powers of the size `κ`: the ranges of the shifts, the number of the pins and the sum of the
Jacobians. -/
private theorem tile_num_pow {C CΘ C₀ W Cq κ : ℝ} (h1 : 4 * |C| + 43 ≤ CΘ)
    (h2 : 4 * |C| + 43 ≤ C₀) (h3 : 4 * |C| + 43 ≤ W) (hq : 0 < Cq) (hκ : 2 * Cq ≤ κ)
    (hκ2 : 2 ≤ κ) :
    (κ ^ 2) ^ C ≤ (κ ^ 2) ^ CΘ ∧ κ ^ 3 * κ ^ (-C₀) ≤ (κ ^ 2) ^ (-(2 * C)) ∧
      κ ^ (-W) ≤ (κ ^ 2) ^ (-(2 * C)) ∧ Cq * κ ^ (41 : ℝ) ≤ κ ^ (42 : ℝ) ∧
      Cq * κ ^ (41 : ℝ) * ((κ ^ 2) ^ C * κ ^ (-W)) + (κ ^ 2) ^ C * (κ ^ 3 * κ ^ (-C₀)) ≤ 1 := by
  have hκ0 : 0 < κ := by linarith
  have hκ1 : 1 ≤ κ := by linarith
  have hC := le_abs_self C
  have hC' := abs_nonneg C
  have e2 : ∀ x : ℝ, (κ ^ 2) ^ x = κ ^ (2 * x) := fun x => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hκ0.le]; norm_num
  have e3 : κ ^ 3 = κ ^ (3 : ℝ) := by rw [← Real.rpow_natCast]; norm_num
  have hinv : κ ^ (-1 : ℝ) = 1 / κ := by rw [Real.rpow_neg_one, one_div]
  refine ⟨Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by linarith), ?_, ?_, ?_, ?_⟩
  · rw [e2, e3, ← Real.rpow_add hκ0]
    exact Real.rpow_le_rpow_of_exponent_le hκ1 (by linarith)
  · rw [e2]
    exact Real.rpow_le_rpow_of_exponent_le hκ1 (by linarith)
  · calc Cq * κ ^ (41 : ℝ) ≤ κ ^ (1 : ℝ) * κ ^ (41 : ℝ) := by
          rw [Real.rpow_one]; gcongr; linarith
      _ = κ ^ (42 : ℝ) := by rw [← Real.rpow_add hκ0]; norm_num
  · have k1 : κ ^ (41 : ℝ) * ((κ ^ 2) ^ C * κ ^ (-W)) ≤ κ ^ (-1 : ℝ) := by
      rw [e2, ← Real.rpow_add hκ0, ← Real.rpow_add hκ0]
      exact Real.rpow_le_rpow_of_exponent_le hκ1 (by linarith)
    have k2 : (κ ^ 2) ^ C * (κ ^ 3 * κ ^ (-C₀)) ≤ κ ^ (-1 : ℝ) := by
      rw [e2, e3, ← Real.rpow_add hκ0, ← Real.rpow_add hκ0]
      exact Real.rpow_le_rpow_of_exponent_le hκ1 (by linarith)
    rw [hinv] at k1 k2
    have k3 : Cq * (1 / κ) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_div_iff₀ hκ0 two_pos]; linarith
    have k4 : 1 / κ ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hκ2
    have k5 := mul_le_mul_of_nonneg_left k1 hq.le
    rw [mul_assoc]
    linarith

/-- The exponentials of the size `κ`: the density bounds, the exceptional sets and the
accuracies. -/
private theorem tile_num_exp {a₀ a a' D' Cp Cq : ℝ} (ha : 1 < a) (ha₀ : a₀ ≤ a)
    (ha' : a' + 1 ≤ a) : ∃ K : ℝ, ∀ κ : ℝ, K ≤ κ →
    Real.exp (κ ^ (0.82 : ℝ)) ≤ Real.exp (κ ^ (0.85 : ℝ)) ∧
    Real.exp 1 * Real.exp (κ ^ (0.82 : ℝ)) ≤ Real.exp (κ ^ (17 / 20 : ℝ)) ∧
    (∀ x : ℝ, 0 ≤ x → x ≤ Cq * κ ^ (41 : ℝ) →
      Real.exp (κ ^ (0.82 : ℝ)) * ((x + 1) * (Cp * Real.exp (-(accA a * κ ^ 2)))) ≤
        Real.exp (-(a₀ * κ ^ 2)) ∧
      Real.exp (κ ^ (0.82 : ℝ)) * ((x + 1) * (Cp * Real.exp (-(accA a * κ ^ 2)))) ≤
        Real.exp (-(D' * κ)) ∧
      4 * x * Real.exp (-(a * κ ^ 2)) ≤ Real.exp (-(a' * κ ^ 2))) := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 (tile_ev_pow.and ((tile_ev_poly ((Cq + 1) * |Cp|) 41 1
    one_pos).and ((tile_ev_poly (4 * Cq) 41 1 one_pos).and
      (eventually_ge_atTop (max 1 |D'|)))))
  refine ⟨K, fun κ hκ => ?_⟩
  obtain ⟨k1, k2, k3, k4⟩ := hK κ hκ
  rw [one_mul] at k2 k3
  have hκ1 : 1 ≤ κ := (le_max_left _ _).trans k4
  have hκD : D' ≤ κ := (le_abs_self _).trans ((le_max_right _ _).trans k4)
  have hκ0 : 0 < κ := by linarith
  have hsq : κ ≤ κ ^ 2 := by nlinarith
  have h85 : κ ^ (0.85 : ℝ) ≤ κ := by
    conv_rhs => rw [← Real.rpow_one κ]
    exact Real.rpow_le_rpow_of_exponent_le hκ1 (by norm_num)
  have h41 : 1 ≤ κ ^ (41 : ℝ) := Real.one_le_rpow hκ1 (by norm_num)
  refine ⟨Real.exp_le_exp.2 (by linarith), ?_, fun x hx0 hx => ?_⟩
  · rw [← Real.exp_add, show (17 / 20 : ℝ) = 0.85 by norm_num]
    exact Real.exp_le_exp.2 k1
  · have key : Real.exp (κ ^ (0.82 : ℝ)) * ((x + 1) * (Cp * Real.exp (-(accA a * κ ^ 2)))) ≤
        Real.exp (-(a * κ ^ 2)) := by
      have hE := (Real.exp_pos (-(accA a * κ ^ 2))).le
      have h5 : (x + 1) * |Cp| ≤ Real.exp κ := by
        refine le_trans ?_ k2
        have h6 : x + 1 ≤ (Cq + 1) * κ ^ (41 : ℝ) := by linarith
        calc (x + 1) * |Cp| ≤ (Cq + 1) * κ ^ (41 : ℝ) * |Cp| :=
              mul_le_mul_of_nonneg_right h6 (abs_nonneg _)
          _ = _ := by ring
      calc Real.exp (κ ^ (0.82 : ℝ)) * ((x + 1) * (Cp * Real.exp (-(accA a * κ ^ 2))))
          ≤ Real.exp (κ ^ (0.82 : ℝ)) * ((x + 1) * (|Cp| * Real.exp (-(accA a * κ ^ 2)))) := by
            gcongr
            exact le_abs_self Cp
        _ = Real.exp (κ ^ (0.82 : ℝ)) * ((x + 1) * |Cp|) * Real.exp (-(accA a * κ ^ 2)) := by ring
        _ ≤ Real.exp (κ ^ 2) * Real.exp (κ ^ 2) * Real.exp (-(accA a * κ ^ 2)) := by
            gcongr
            · linarith
            · exact h5.trans (Real.exp_le_exp.2 hsq)
        _ = Real.exp (2 * κ ^ 2 - accA a * κ ^ 2) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ ≤ _ := by
            refine Real.exp_le_exp.2 ?_
            have : 0 < a * κ ^ 2 := by positivity
            unfold accA
            linarith
    refine ⟨key.trans (Real.exp_le_exp.2 ?_), key.trans (Real.exp_le_exp.2 ?_), ?_⟩
    · exact neg_le_neg (mul_le_mul_of_nonneg_right ha₀ (by positivity))
    · refine neg_le_neg ?_
      have h7 : D' * κ ≤ κ * κ := mul_le_mul_of_nonneg_right hκD hκ0.le
      nlinarith
    · calc 4 * x * Real.exp (-(a * κ ^ 2)) ≤ Real.exp κ * Real.exp (-(a * κ ^ 2)) := by
            gcongr
            linarith
        _ ≤ Real.exp (κ ^ 2) * Real.exp (-(a * κ ^ 2)) := by gcongr
        _ = Real.exp (-((a - 1) * κ ^ 2)) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ _ := Real.exp_le_exp.2 (neg_le_neg
            (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))

/-- The mesh is exponentially small in the size, so that the charts are in the fine regime. -/
private theorem tile_num_fine (B : ℝ) (hB : 1 ≤ B) {Λ : ℝ} (hΛ : 0 < Λ) : ∃ K : ℝ,
    ∀ (κ : ℝ) (s : TileScale), K ≤ κ → 1 < s.M → κ ≤ Λ * Real.log s.M → s.v = κ ^ 2 → s.Bch = B →
      s.IsFine ∧ κ ^ (1200000 * (2 * B)) ≤ s.chartN ∧
      (s.chartN : ℝ) ≤ Real.sqrt s.M * κ ^ (-(24 * (2 * B))) ∧
      (s.chartN : ℝ) ≤ Real.sqrt s.M / 2 := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 ((tile_ev_poly 2 (1200000 * (2 * B) + 24 * (2 * B))
    (1 / (2 * Λ)) (by positivity)).and (eventually_ge_atTop 2))
  refine ⟨K, fun κ s hκ hM hl hv hBch => ?_⟩
  obtain ⟨k1, k2⟩ := hK κ hκ
  have hκ0 : 0 < κ := by linarith
  have hκ1 : 1 ≤ κ := by linarith
  have e2 : ∀ x : ℝ, (κ ^ 2) ^ x = κ ^ (2 * x) := fun x => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hκ0.le]; norm_num
  have e1 : s.chartK ^ (-2 : ℝ) = κ ^ (-(24 * (2 * B))) := by
    rw [TileScale.chartK, hv, hBch, e2, ← Real.rpow_mul hκ0.le]; congr 1; ring
  have e1' : s.chartK ^ (100000 : ℝ) = κ ^ (1200000 * (2 * B)) := by
    rw [TileScale.chartK, hv, hBch, e2, ← Real.rpow_mul hκ0.le]; congr 1; ring
  have hsM : Real.exp (1 / (2 * Λ) * κ) ≤ Real.sqrt s.M := by
    rw [← Real.exp_log (Real.sqrt_pos.2 (zero_lt_one.trans hM)), Real.log_sqrt (by linarith)]
    refine Real.exp_le_exp.2 ?_
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith
  have hS := Real.sqrt_nonneg s.M
  have hP : 0 < κ ^ (-(24 * (2 * B))) := Real.rpow_pos_of_pos hκ0 _
  have h3 : 2 * κ ^ (1200000 * (2 * B)) ≤ Real.sqrt s.M * κ ^ (-(24 * (2 * B))) := by
    have h4 := mul_le_mul_of_nonneg_right (k1.trans hsM) hP.le
    rw [mul_assoc, ← Real.rpow_add hκ0] at h4
    convert h4 using 3
    ring
  have h5 : 1 ≤ κ ^ (1200000 * (2 * B)) := Real.one_le_rpow hκ1 (by linarith)
  have h6 : κ ^ (1200000 * (2 * B)) ≤ s.chartN := by
    have := Nat.lt_floor_add_one (Real.sqrt s.M * κ ^ (-(24 * (2 * B))))
    rw [TileScale.chartN, e1]
    linarith
  have h7 : (s.chartN : ℝ) ≤ Real.sqrt s.M * κ ^ (-(24 * (2 * B))) := by
    rw [TileScale.chartN, e1]
    exact Nat.floor_le (mul_nonneg hS hP.le)
  refine ⟨by rw [TileScale.IsFine, e1']; exact h6, h6, h7, h7.trans ?_⟩
  have h8 : κ ^ (-(24 * (2 * B))) ≤ 1 / 2 := by
    refine (Real.rpow_le_rpow_of_exponent_le hκ1 (show -(24 * (2 * B)) ≤ -1 by linarith)).trans ?_
    rw [Real.rpow_neg_one, one_div]
    exact inv_anti₀ two_pos k2
  have := mul_le_mul_of_nonneg_left h8 hS
  linarith

/-- The room for the core in a tile of `100` units with about `√M` sites per unit. -/
private theorem tile_room {M : ℝ} {q n₀ : ℕ} (hM : 1 < M) (hq : Real.sqrt M ≤ q)
    (hn : (n₀ : ℝ) ≤ Real.sqrt M / 2) :
    (⌈8 * Real.sqrt M⌉₊ + 1 ≤ 100 / 2 * q ∧ 100 / 2 * q + ⌈8 * Real.sqrt M⌉₊ + 2 ≤ 100 * q) ∧
      16 * n₀ ≤ ⌈8 * Real.sqrt M⌉₊ := by
  have h0 : 0 < Real.sqrt M := Real.sqrt_pos.2 (by linarith)
  have hq1 : 0 < q := by exact_mod_cast h0.trans_le hq
  have h1 : ⌈8 * Real.sqrt M⌉₊ ≤ 8 * q := by
    refine Nat.ceil_le.2 ?_
    push_cast
    linarith
  refine ⟨by omega, ?_⟩
  have h2 : ((16 * n₀ : ℕ) : ℝ) ≤ ⌈8 * Real.sqrt M⌉₊ := by
    refine le_trans ?_ (Nat.le_ceil _)
    push_cast
    linarith
  exact_mod_cast h2

end Large


/-- The tile with pins of §§60.4, 66.1 [ss:well:4] for every base law: the charts of Proposition 23
[pr:chart] at precision `κ²` at the pins and at the centre give a law with pins, one pin in each
cell of the core at the scale `κ^{-20}`, and a base law with the property `G`. The order of the
constants is that of `near_pins_exist`; the exponent `Λ` of the inverse variance is free. -/
theorem pins_of_base : ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ a₀ a' : ℝ, 1 < a₀ → 1 < a' → ∃ B₁ : ℝ, 0 < B₁ ∧
    ∀ Bch : ℝ, B₁ ≤ Bch → ∃ Cm : ℝ, 13 ≤ Cm ∧ ∀ CΘ C₀ W : ℝ, Cm ≤ CΘ → Cm ≤ C₀ → Cm ≤ W →
    ∀ Λ D' : ℝ, 0 < Λ → ∃ Ct κ₀ : ℝ, 0 < Ct ∧ ∀ (κ d : ℝ) (q : ℕ) [NeZero q] (s : TileScale)
      (G : (Site (coreSide s.M) → ℝ) → Prop), IsPinScale κ₀ Λ d₀ a₀ Bch CΘ C₀ κ d q s →
      HasBaseLaw s.M d κ Ct G →
      ∃ p : PinTile 100 q, IsPinLaw s κ (Real.exp (-(a' * κ ^ 2))) (Real.exp (-(D' * κ))) 42 W p ∧
        tileCtr 100 q ∉ Set.range p.pos ∧ IsCellNet s.M d (κ ^ (-20 : ℝ))
          {z : Site (coreSide s.M) | coreAt 100 q z ∈ Set.range p.pos} ∧
        ∀ᵐ w ∂p.base, G (coreField (coreSide s.M) w.2) := by
  obtain ⟨d₁, Bp, Cq, hd₁, hBp, hCq, HP⟩ := exists_pin_places'
  refine ⟨d₁, hd₁, fun a₀ a' ha₀ ha' => ?_⟩
  obtain ⟨a, haa₀, haa'⟩ : ∃ a : ℝ, a₀ ≤ a ∧ a' + 1 ≤ a :=
    ⟨max a₀ (a' + 1), le_max_left _ _, le_max_right _ _⟩
  obtain ⟨Bc, HC⟩ := pr_chart a (by linarith)
  refine ⟨max Bc (max Bp 1), lt_max_of_lt_right (lt_max_of_lt_left hBp), fun Bch hB => ?_⟩
  simp only [max_le_iff] at hB
  obtain ⟨hBc, hBp', hB1⟩ := hB
  obtain ⟨u₀, HP⟩ := HP (2 * Bch) (by linarith)
  obtain ⟨C, C₁, Cr, Cp, u₁, hCr, HC⟩ := HC Bch 101 hBc (by norm_num)
  refine ⟨max 13 (4 * |C| + 43), le_max_left _ _, fun CΘ C₀ W h1 h2 h3 Λ D' hΛ => ?_⟩
  simp only [max_le_iff] at h1 h2 h3
  obtain ⟨K₁, hK₁⟩ := tile_num_exp (a₀ := a₀) (a := a) (a' := a') (D' := D') (Cp := Cp) (Cq := Cq)
    (by linarith) haa₀ haa'
  obtain ⟨K₂, hK₂⟩ := tile_num_fine Bch hB1 hΛ
  refine ⟨Cq + 1, max (max K₁ K₂) (max (max u₀ u₁) (max (2 * Cq) (max 2 Λ))), by linarith,
    fun κ d q _ s G hs HB => ?_⟩
  have hsize := hs.size
  simp only [max_le_iff] at hsize
  obtain ⟨⟨hκ₁, hκ₂⟩, ⟨hu₀, hu₁⟩, hκq, hκ2, hκΛ⟩ := hsize
  obtain ⟨hM, hl, hl'⟩ := hs.mesh
  obtain ⟨hv, hsa, hsB, hsC⟩ := hs.chart
  obtain ⟨hedge, hd⟩ := hs.edge
  have hκ0 : 0 < κ := by linarith
  have hκ1 : 1 ≤ κ := by linarith
  have hsq : κ ≤ κ ^ 2 := by nlinarith
  have hv0 : 0 < s.v := by rw [hv]; positivity
  have hΛκ : Λ * κ ≤ κ ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hκΛ hκ0.le
  obtain ⟨n1, n2, n3⟩ := hK₁ κ hκ₁
  obtain ⟨hfine, f1, f2, f3⟩ := hK₂ κ s hκ₂ hM hl hv hsB
  obtain ⟨p1, p2, p3, p4, p5⟩ := tile_num_pow h1.2 h2.2 h3.2 hCq hκq hκ2
  obtain ⟨hr, hc⟩ := tile_room hM hs.side.1 f3
  rw [← hs.core] at hr hc
  have hPar := chartPar_of_isFine (Cr := Cr) hfine hv0 (show u₁ ≤ s.v by rw [hv]; linarith) hM.le
    (by rw [hv]; nlinarith) (by have := hs.energy; rw [hv]; nlinarith)
  rw [hsB] at hPar
  have hcen : IsCenter (chartMid s) := (chartSite_spec (b := 100) (q := q) hr hc).2.2.2.1
  obtain ⟨Dom, Ret, Sk, bf, Φ, τ, J, DomC, bC, Ψ, Λc, hmap, -, hfn⟩ := HC _ _ _ _ _ _ hPar _ hcen
  have HP := HP s.M d hM hd (by rw [hedge]; exact hu₀) s.chartN
  rw [hedge, ← hs.core] at HP
  obtain ⟨Q, q1, q2, q3, q4, q5⟩ := HP f1 f2
  obtain ⟨hN, hctr, hsep⟩ := tile_sites (s := s) hs.core hc q4 q5
  have hside : chartSide s = 2 * (16 * s.chartN) + 1 := by unfold chartSide; omega
  obtain ⟨hinj, -⟩ := tile_site_spec (b := 100) (q := q) (n := chartSide s) hN hside hr hctr hsep
  have : IsProbabilityMeasure (stdGauss (Bd (chartSide s) ×
    Fin (min ⌈Cr * s.v ^ 3⌉₊ (4 * chartSide s)))) := tile_std _
  -- the base law
  have h200 : s.v ^ (-101 : ℝ) ≤ κ ^ (-200 : ℝ) := by
    rw [hv, ← Real.rpow_natCast, ← Real.rpow_mul hκ0.le]
    exact Real.rpow_le_rpow_of_exponent_le hκ1 (by norm_num)
  obtain ⟨t1, t2, t3⟩ := tile_test_spec (b := 100) (q := q) hinj hmap.meas_ret
    (hmap.discard.trans (ENNReal.ofReal_le_ofReal h200))
  have hcardT : (Fintype.card (Option {z // z ∈ Q}) : ℝ) = Q.card + 1 := by
    rw [Fintype.card_option, Fintype.card_coe]
    push_cast
    rfl
  have h41 : 1 ≤ κ ^ (41 : ℝ) := Real.one_le_rpow hκ1 (by norm_num)
  have hmask : packH s.M d ^ 2 *
      (tile_mask (16 * s.chartN) (chartSide s) (tile_ctr Q)).card ≤ κ ^ (-60 : ℝ) := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) q3
    have k1 : ((tile_mask (16 * s.chartN) (chartSide s) (tile_ctr Q)).card : ℝ) ≤
        ((Fintype.card (Option {z // z ∈ Q}) * chartSide s ^ 2 : ℕ) : ℝ) :=
      Nat.cast_le.2 tile_mask_card
    refine k1.trans (le_of_eq ?_)
    rw [Nat.cast_mul, hcardT, Nat.cast_pow, chartSide]
    push_cast
    ring
  have hcard2 : (Fintype.card (Option {z // z ∈ Q}) : ℝ) ≤ (Cq + 1) * κ ^ (41 : ℝ) := by
    rw [hcardT]
    linarith
  obtain ⟨β, hβ, hβle, hβae⟩ := HB _ hmask _ (Measure.pi fun _ => stdGauss (Bd (chartSide s) ×
    Fin (min ⌈Cr * s.v ^ 3⌉₊ (4 * chartSide s)))) _ _ hcard2 t1 t2 t3
  obtain ⟨f, w1, w2, w3, w4, w5, w6, w7⟩ := tile_law (b := 100) (q := q) (G := G) hN hr t1
    (Real.exp_nonneg _) hβle hβae
  obtain ⟨m1, m2, m3⟩ := n3 Q.card (Nat.cast_nonneg _) q2
  have hκR : 0 ≤ (κ ^ 2) ^ C * κ ^ (-W) := by positivity
  obtain ⟨p, r1, r2, r3, r4⟩ := tile_isPinLaw (κ := κ) (d := d) (acc := Real.exp (-(a' * κ ^ 2)))
    (exc := Real.exp (-(D' * κ))) (Cn := 42) (W := W) (η := 1) hmap hfn hv0 hκ0 hs.core hr hc
    (zero_lt_one.trans hM) hs.mass.1 hs.pure.1 hs.pure.2.1 hs.pure.2.2 hs.mass.2.1 hfine
    (by rw [hs.shift]; positivity) (by rw [hs.shift, hv]; exact p2) (by rw [hv, hsC]; exact p1)
    (by rw [hsa]; exact haa₀) q1 q4 q5 (q2.trans p4) (by rw [hv]; exact p3)
    (by
      rw [hs.shift, hv]
      exact (add_le_add (mul_le_mul_of_nonneg_right q2 hκR) le_rfl).trans p5)
    (Real.exp_nonneg _) n1 (n2.trans hs.mass.2.2) (by rw [hsa, hv]; exact m1)
    (by rw [hv]; exact m2) (by rw [hv]; exact m3) w1 w2 w3 w4 w5 w6 w7
  exact ⟨p, r1, r2, r3, r4⟩

/-! ### The parameters of the laws of §60 -/

section Near

open Filter Packet

private theorem tile_ev_small {α β c : ℝ} (hαβ : α < β) (hc : 0 < c) :
    ∀ᶠ u : ℝ in atTop, u ^ α ≤ c * u ^ β := by
  filter_upwards [(tendsto_rpow_atTop (show 0 < β - α by linarith)).eventually_ge_atTop (1 / c),
    eventually_gt_atTop 0] with u h1 h2
  have h3 : u ^ β = u ^ (β - α) * u ^ α := by rw [← Real.rpow_add h2]; ring_nf
  have h4 : 0 < u ^ α := Real.rpow_pos_of_pos h2 _
  rw [div_le_iff₀ hc] at h1
  rw [h3]
  nlinarith

private theorem tile_ev_const {β : ℝ} (hβ : 0 < β) (C : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ u : ℝ in atTop, C ≤ c * u ^ β := by
  filter_upwards [(tendsto_rpow_atTop hβ).eventually_ge_atTop (C / c)] with u h1
  rwa [div_le_iff₀' hc] at h1

private theorem tile_dens_mono {α : Type*} [MeasurableSpace α] (μ : Measure α) {x y : ℝ}
    (h : x ≤ y) :
    ENNReal.ofReal x • μ ≤ ENNReal.ofReal y • μ := by
  refine Measure.le_iff.2 fun S _ => ?_
  rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  gcongr

private theorem tile_mesh_pos (A k : ℝ) : 1 ≤ meshInv A k := (well_meshInv_neZero A k).one_le

private theorem tile_mesh_log {A k : ℝ} (hA : 0 < A) (hk : 0 ≤ k) :
    A * k ≤ Real.log (meshInv A k) ∧ Real.log (meshInv A k) ≤ A * k + 1 := by
  have h0 : (1 : ℝ) ≤ meshInv A k := by exact_mod_cast tile_mesh_pos A k
  have h1 : (meshInv A k : ℝ) ≤ Real.exp (A * k) + 1 := (Nat.ceil_lt_add_one (Real.exp_pos _).le).le
  have h2 : 1 ≤ Real.exp (A * k) := Real.one_le_exp (by positivity)
  have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  refine ⟨(Real.le_log_iff_exp_le (by linarith)).2 (Nat.le_ceil _), ?_⟩
  rw [Real.log_le_iff_le_exp (by linarith), Real.exp_add]
  nlinarith

private theorem tile_mesh_ge {A : ℝ} (hA : 0 < A) (c : ℝ) :
    ∀ᶠ k : ℝ in atTop, c * k ≤ (meshInv A k : ℝ) ^ 2 := by
  filter_upwards [eventually_ge_atTop (|c| / A ^ 2), eventually_gt_atTop 0] with k h1 hk
  have h2 : A * k ≤ meshInv A k := by
    have h3 : Real.exp (A * k) ≤ meshInv A k := Nat.le_ceil _
    linarith [Real.add_one_le_exp (A * k)]
  rw [div_le_iff₀ (by positivity)] at h1
  calc c * k ≤ |c| * k := by gcongr; exact le_abs_self c
    _ ≤ k * A ^ 2 * k := by gcongr
    _ = (A * k) ^ 2 := by ring
    _ ≤ _ := by gcongr

/-- The parameters of the tile of §60 for bounded shifted energy are those of a pure tile law with
charts at precision `k²`: the inverse variance is `e^{2 A k}` up to a factor, so that the exponent
`2 A + 2 + 1 / A` suffices. -/
theorem tile_near_scale (A U a₀ Bch CΘ C₀ κ₀ d₀ : ℝ) (hA : 0 < A) (hd₀ : 0 < d₀) (hC : 13 ≤ C₀) :
    ∃ k₀ : ℝ, ∀ k u : ℝ, k₀ ≤ k → |u| ≤ U →
      IsPinScale κ₀ (2 * A + 2 + 1 / A) d₀ a₀ Bch CΘ C₀ k (wellD (meshInv A k) k) (meshInv A k)
        (nearTile A k u a₀ Bch CΘ C₀) := by
  set Λ : ℝ := 2 * A + 2 + 1 / A with hΛ
  have hΛ0 : 0 < Λ := by positivity
  obtain ⟨k₂, hk₂, HS⟩ := near_sizes A 0 C₀ le_rfl hC (by linarith)
  obtain ⟨k₃, hev⟩ := eventually_atTop.1
    ((tile_mesh_ge hA ((A + 2) / d₀)).and (tile_mesh_ge hA 1))
  refine ⟨max κ₀ (max (max k₂ k₃) (max |U| 2)), fun k u hk hu => ?_⟩
  simp only [max_le_iff] at hk
  obtain ⟨hk0, ⟨hk2, hk3⟩, hkU, hk22⟩ := hk
  obtain ⟨m1, m2⟩ := hev k hk3
  have k0 : 0 < k := by linarith
  have hq1 : (1 : ℝ) ≤ meshInv A k := by exact_mod_cast tile_mesh_pos A k
  have hq0 : (0 : ℝ) < meshInv A k := by linarith
  obtain ⟨l1, l2⟩ := tile_mesh_log hA k0.le
  have hπ := Real.pi_gt_three
  have hlog0 : 0 ≤ Real.log (meshInv A k) := Real.log_nonneg hq1
  have hc : Real.log (meshInv A k) / (2 * Real.pi) ≤ A * k + 1 :=
    (div_le_self hlog0 (by linarith)).trans l2
  have hc0 : 0 ≤ Real.log (meshInv A k) / (2 * Real.pi) := div_nonneg hlog0 (by positivity)
  have hsq : Real.sqrt ((meshInv A k : ℝ) ^ 2) = meshInv A k := Real.sqrt_sq hq0.le
  have hUk : |u| ≤ k := by linarith [le_abs_self U]
  have hu1 := abs_le.1 hUk
  have hf := frame_size (q := meshInv A k) (tile_mesh_pos A k) k0 (by nlinarith : k ≤ _)
  have hlM : Real.log ((meshInv A k : ℝ) ^ 2) = 2 * Real.log (meshInv A k) := by
    rw [Real.log_pow]; push_cast; ring
  have hAA : A * (1 / A) = 1 := by field_simp
  have hs := HS k u a₀ Bch CΘ hk2
  refine ⟨hk0, ⟨hf.1, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_, ⟨rfl, rfl, rfl, rfl⟩, rfl,
    ⟨Real.exp_pos _, ?_, le_rfl⟩, rfl, rfl, rfl⟩
  · rw [wellD, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (meshInv A k : ℝ) ^ 2),
      div_le_iff₀ (by positivity)]
    have h1 : |k - Real.log (meshInv A k) / (2 * Real.pi)| ≤ (A + 2) * k := by
      rw [abs_le]; constructor <;> nlinarith [mul_pos hA k0]
    rw [div_mul_eq_mul_div, div_le_iff₀ hd₀] at m1
    linarith
  · change 1 < (meshInv A k : ℝ) ^ 2
    nlinarith
  · change k ≤ Λ * Real.log ((meshInv A k : ℝ) ^ 2)
    rw [hlM]
    have h2 : (1 / A) * (A * k) = k := by rw [← mul_assoc, mul_comm (1 / A), hAA, one_mul]
    have h3 : (1 / A) * (2 * Real.log (meshInv A k)) ≤ Λ * (2 * Real.log (meshInv A k)) := by
      gcongr; rw [hΛ]; linarith
    have h4 : (1 / A) * (A * k) ≤ (1 / A) * (2 * Real.log (meshInv A k)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  · change Real.log ((meshInv A k : ℝ) ^ 2) ≤ Λ * k
    rw [hlM, hΛ]
    have : 0 < 1 / A * k := by positivity
    nlinarith
  · change |4 - meshEnergy (meshInv A k : ℝ)⁻¹ u| * (meshInv A k : ℝ) ^ 2 ≤ Λ * k
    have h1 : (4 - meshEnergy (meshInv A k : ℝ)⁻¹ u) * (meshInv A k : ℝ) ^ 2 =
        u - Real.log (meshInv A k) / (2 * Real.pi) := by
      rw [meshEnergy, one_div, inv_inv]; field_simp; ring
    have hM0 : 0 ≤ (meshInv A k : ℝ) ^ 2 := by positivity
    have : 0 < 1 / A * k := by positivity
    rw [show |4 - meshEnergy (meshInv A k : ℝ)⁻¹ u| * (meshInv A k : ℝ) ^ 2 =
      |(4 - meshEnergy (meshInv A k : ℝ)⁻¹ u) * (meshInv A k : ℝ) ^ 2| by
        rw [abs_mul, abs_of_nonneg hM0], h1, abs_le, hΛ]
    constructor <;> nlinarith [mul_pos hA k0]
  · exact hsq.le
  · change (meshInv A k : ℝ) ≤ Real.sqrt ((meshInv A k : ℝ) ^ 2) + 1
    rw [hsq]; linarith
  · change 8 * meshInv A k = ⌈8 * Real.sqrt ((meshInv A k : ℝ) ^ 2)⌉₊
    rw [hsq]; exact_mod_cast (Nat.ceil_natCast (8 * meshInv A k)).symm
  · have h := hs.1
    change _ + 0 * (1 : ℝ) ≤ 1 / 2 at h
    rwa [zero_mul, add_zero] at h

/-- The law `well_law` of the core of §60.3 [ss:well:3] is a base law for tiles with pins at bounded
shifted energy: the bound `e^{C (1 + u² + k^{0.3})}` of its density is below `e^{k^{0.82}}`. -/
theorem tile_near_base (A U Ct : ℝ) (hA : 0 < A) (hCt : 0 < Ct) :
    ∃ k₀ : ℝ, ∀ k u : ℝ, k₀ ≤ k → |u| ≤ U →
      HasBaseLaw ((meshInv A k : ℝ) ^ 2) (wellD (meshInv A k) k) k Ct
        fun V => (∀ z, |V z| ≤ k ^ 2) ∧
          FormOK (3 / 4) (k ^ 6 / 2) ((meshInv A k : ℝ) ^ 2) (wellD (meshInv A k) k)
            (wellX (meshInv A k) k u V) ∧
          ∃ ψ, IsWitness (Real.exp (-k ^ (0.005 : ℝ))) ((meshInv A k : ℝ) ^ 2)
            (wellD (meshInv A k) k) (wellX (meshInv A k) k u V) ψ := by
  obtain ⟨Cw, hCw, HW⟩ := well_law
  obtain ⟨k₁, HW⟩ := HW A Ct hA hCt
  obtain ⟨k₃, hev⟩ := eventually_atTop.1
    ((tile_ev_const (show (0 : ℝ) < 0.4 by norm_num) (|U|) one_pos).and
    ((tile_ev_const (show (0 : ℝ) < 0.82 by norm_num) (Cw * (1 + U ^ 2))
      (show (0 : ℝ) < 1 / 2 by norm_num)).and
    (tile_ev_small (show (0.3 : ℝ) < 0.82 by norm_num) (show 0 < 1 / (2 * Cw) by positivity))))
  refine ⟨max k₁ k₃, fun k u hk hu => ?_⟩
  simp only [max_le_iff] at hk
  obtain ⟨hk1, hk3⟩ := hk
  obtain ⟨e1, e2, e3⟩ := hev k hk3
  have hu4 : |u| ≤ k ^ (0.4 : ℝ) := by linarith [le_abs_self U]
  intro mask hmask Υ _ π _ T _ test h1 h2 h3 h4
  obtain ⟨β, b1, b2, b3⟩ := HW k u hk1 hu4 mask hmask Υ π T test h1 h2 h3 h4
  refine ⟨β, b1, b2.trans (tile_dens_mono _ (Real.exp_le_exp.2 ?_)), b3.mono fun w hw => hw⟩
  have hu2 : u ^ 2 ≤ U ^ 2 := by
    have := abs_le.1 hu
    exact sq_le_sq' (by linarith) (by linarith)
  have e4 : Cw * k ^ (0.3 : ℝ) ≤ 1 / 2 * k ^ (0.82 : ℝ) := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at e3
    linarith
  nlinarith

end Near


/-- The tile with pins of §60.4 [ss:well:4]. The accuracies `a₀` of the centre and `a'` of the pins
come first, then the chart power `Bch`, then the powers `CΘ`, `C₀`, `W`, then `A`, `U` and the
exceptional exponent `D'`, then the threshold; `k`, `u` and the tile come last. -/
theorem near_pins_exist (a₀ a' : ℝ) (ha₀ : 1 < a₀) (ha' : 1 < a') : ∃ B₁ : ℝ, 0 < B₁ ∧
    ∀ Bch : ℝ, B₁ ≤ Bch → ∃ Cm : ℝ, 13 ≤ Cm ∧ ∀ CΘ C₀ W : ℝ, Cm ≤ CΘ → Cm ≤ C₀ → Cm ≤ W →
    ∀ A U D' : ℝ, 0 < A → ∃ k₀ : ℝ, ∀ k u : ℝ, k₀ ≤ k → |u| ≤ U →
      ∃ p : PinTile 100 (meshInv A k),
        IsNearTile (nearTile A k u a₀ Bch CΘ C₀) k u D' a' 42 W p := by
  obtain ⟨d₀, hd₀, H⟩ := pins_of_base
  obtain ⟨B₁, hB₁, H⟩ := H a₀ a' ha₀ ha'
  refine ⟨B₁, hB₁, fun Bch hB => ?_⟩
  obtain ⟨Cm, hCm, H⟩ := H Bch hB
  refine ⟨Cm, hCm, fun CΘ C₀ W hΘ hC hW A U D' hA => ?_⟩
  obtain ⟨Ct, κ₀, hCt, H⟩ := H CΘ C₀ W hΘ hC hW (2 * A + 2 + 1 / A) D' (by positivity)
  obtain ⟨k₁, h₁⟩ := tile_near_scale A U a₀ Bch CΘ C₀ κ₀ d₀ hA hd₀ (hCm.trans hC)
  obtain ⟨k₂, h₂⟩ := tile_near_base A U Ct hA hCt
  refine ⟨max k₁ k₂, fun k u hk hu => ?_⟩
  obtain ⟨p, p1, p2, p3, p4⟩ := H k _ (meshInv A k) (nearTile A k u a₀ Bch CΘ C₀) _
    (h₁ k u ((le_max_left _ _).trans hk) hu) (h₂ k u ((le_max_right _ _).trans hk) hu)
  exact ⟨p, p1, ⟨p2, p3⟩, p4⟩

end AndersonEdge.Well
