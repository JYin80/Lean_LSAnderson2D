module

public import AndersonEdge.Incoming.AuxMean

/-!
# The second moment of one reference tile

§§53.3, 53.4: the second moment from one tile of the
reference torus is close in mean to the truncated moment on the periodic copy of its block.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal
open Anderson2D Anderson2D.Transmission Anderson2D.Variation Anderson2D.Sampling
open Anderson2D.Native

noncomputable section

namespace AndersonEdge.Incoming

/-- The second moment `X_I` from a tile per site, in the torus distance and without truncation,
§53.4. -/
def tileFull {P m : ℕ} [NeZero P] [NeZero m]
    (S : Matrix (Site (P * m * 1)) (Site (P * m * 1)) ℂ) (c : Site m) : ℝ :=
  ((P : ℝ) ^ 2)⁻¹ * ∑ x with tileOf P 1 m x = c, ∑ y,
    (Anderson2D.torusDist x y : ℝ) ^ 2 * ‖S x y‖ ^ 2

/-- The premise (53.1) [eq:G106] of §53.4: the fourth moment in the scaled distance of the column of
each prospective centre is at most `e^{(8+η)P}`. -/
def HasFourth (M E η : ℝ) {P : ℕ} [NeZero P] (s : TileScale) (t : Tile P 1) (ν : Measure ℝ)
    (m : ℕ) [NeZero m] : Prop :=
  ∀ c : Site m, ∫ w, ∑ y, (edgeMesh M E * Anderson2D.torusDist (centreSite P 1 m c) y) ^ 4 *
    ‖(startSites s t m w - 1) y (centreSite P 1 m c)‖ ^ 2 ∂startLaw s t ν m ≤
      Real.exp ((8 + η) * edgeP M E)

/-! ### Measurability and counts -/

/-- A number below `u` is below `e^u`. -/
private theorem tileGap_linear_exp (A : ℝ) {u : ℝ} (_ : 0 ≤ u) (h : A ≤ u) : A ≤ Real.exp u := by
  linarith [Real.add_one_le_exp u]

/-- The number of sites of the torus of side `m`. -/
private theorem tileGap_card_site (m : ℕ) [NeZero m] :
    (Fintype.card (Site m) : ℝ) = (m : ℝ) ^ 2 := by
  rw [Fintype.card_prod, ZMod.card]; push_cast; ring

/-- A bounded nonnegative measurable function is integrable for a finite measure. -/
private theorem tileGap_int_of_bdd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) {B : ℝ} (h : ∀ w, 0 ≤ f w ∧ f w ≤ B) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable B (ae_of_all _ fun w => by
    rw [Real.norm_of_nonneg (h w).1]; exact (h w).2)

/-- The potential on the torus of tiles is measurable in the fields of the tiles. -/
private theorem tileGap_gluePot_meas {P m : ℕ} [NeZero P] [NeZero m] (M : ℝ) {Ω : Type*}
    [MeasurableSpace Ω] {f : Site m → Ω → TileField (P * 1)} (hf : ∀ c, Measurable (f c)) :
    Measurable fun w => gluePot P 1 m M fun c => f c w := by
  refine Measurable.of_eval fun x => ?_
  exact ((measurable_pi_apply _).comp (hf _)).div_const _

/-- The function supported at the centres is measurable in its values. -/
private theorem tileGap_atCentres_meas {P m : ℕ} [NeZero P] [NeZero m] {Ω : Type*}
    [MeasurableSpace Ω] {f : Site m → Ω → ℝ} (hf : ∀ c, Measurable (f c)) :
    Measurable fun w => atCentres P 1 m fun c => f c w := by
  refine Measurable.of_eval fun x => ?_
  unfold atCentres
  by_cases h : tilePos P 1 m x = tileCtr P 1
  · simp only [ite_eq_left h]; exact hf _
  · simp only [ite_eq_right h]; exact measurable_const

/-- The strengths are measurable in the sample. -/
private theorem tileGap_startStr_meas {P m : ℕ} [NeZero P] [NeZero m] (s : TileScale) (t : Tile P 1)
    (c : Site m) :
    Measurable fun w : Site m → t.Sample => startStr s w c := by
  have h : Measurable fun w : Site m → t.Sample => (w c).1 :=
    measurable_fst.comp (measurable_pi_apply c)
  exact (Measurable.of_discrete (f := fun i : Fin 3 =>
    if i = 1 then s.p else if i = 2 then s.σ' else 0)).comp h

/-- The function supported at the centres is nonnegative when its values are. -/
private theorem tileGap_atCentres_nonneg {P m : ℕ} [NeZero P] [NeZero m] {f : Site m → ℝ}
    (hf : ∀ c, 0 ≤ f c) (x : Site (P * m * 1)) : 0 ≤ atCentres P 1 m f x := by
  unfold atCentres; split_ifs; exacts [hf _, le_rfl]

/-- The strengths are nonnegative. -/
private theorem tileGap_startStr_nonneg {P m : ℕ} [NeZero P] [NeZero m] {s : TileScale}
    (hp : 0 ≤ s.p) (hσ : 0 ≤ s.σ') {t : Tile P 1} (w : Site m → t.Sample) (c : Site m) :
    0 ≤ startStr s w c := by
  unfold startStr; split_ifs; exacts [hp, hσ, le_rfl]

/-- The potential and the strengths are measurable in the sample. -/
private theorem tileGap_start_pair_meas {P m : ℕ} [NeZero P] [NeZero m] (s : TileScale)
    (t : Tile P 1) :
    Measurable fun w : Site m → t.Sample =>
      ((gluePot P 1 m s.M (fun c => (w c).2.2), atCentres P 1 m (startStr s w)) :
        (Site (P * m * 1) → ℝ) × (Site (P * m * 1) → ℝ)) := by
  refine Measurable.prodMk ?_ ?_
  · exact tileGap_gluePot_meas s.M (f := fun c (w : Site m → t.Sample) => (w c).2.2) fun c =>
      (measurable_snd.comp measurable_snd).comp (measurable_pi_apply c)
  · exact tileGap_atCentres_meas fun c => tileGap_startStr_meas s t c

/-- The entries of the compression are measurable in the sample. -/
private theorem tileGap_heightSites_meas {P m : ℕ} [NeZero P] [NeZero m] (s : TileScale)
    (t : Tile P 1) (ξ : ℝ) (x y : Site (P * m * 1)) :
    Measurable fun w : Site m → t.Sample => heightSites s t m ξ w x y := by
  have h := ((scat_meas s.E ξ).2.1 x y).comp (tileGap_start_pair_meas (m := m) s t)
  exact h

/-- The scattering matrix at time zero is the compression at the height zero. -/
private theorem tileGap_startSites_eq {P m : ℕ} [NeZero P] [NeZero m] (s : TileScale) (t : Tile P 1)
    (w : Site m → t.Sample) : startSites s t m w = heightSites s t m 0 w := by
  unfold startSites heightSites; rfl

/-- The entries of the compression are at most one in modulus. -/
private theorem tileGap_heightSites_le {P m : ℕ} [NeZero P] [NeZero m]
    {s : TileScale} (hp : 0 ≤ s.p) (hσ : 0 ≤ s.σ') (t : Tile P 1) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (w : Site m → t.Sample) (x y : Site (P * m * 1)) : ‖heightSites s t m ξ w x y‖ ≤ 1 :=
  scat_entry_le (combesThomas_torusHam_symm _)
    (tileGap_atCentres_nonneg fun c => tileGap_startStr_nonneg hp hσ w c) _ hξ x y

/-- The bounded measurable functions of the sample of one tile. -/
private theorem tileGap_tileFull_ok {P m : ℕ} [NeZero P]
    [NeZero m] {s : TileScale} (hp : 0 ≤ s.p) (hσ : 0 ≤ s.σ') (t : Tile P 1) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (c : Site m) : Measurable (fun w => tileFull (heightSites s t m ξ w) c) ∧
      ∃ B, ∀ w, 0 ≤ tileFull (heightSites s t m ξ w) c ∧ tileFull (heightSites s t m ξ w) c ≤
        B := by
  refine ⟨?_, ((P : ℝ) ^ 2)⁻¹ * ∑ x with tileOf P 1 m x = c, ∑ y,
    (Anderson2D.torusDist x y : ℝ) ^ 2, fun w => ⟨?_, ?_⟩⟩
  · unfold tileFull
    refine measurable_const.mul (Finset.measurable_sum _ fun x _ => Finset.measurable_sum _
      fun y _ => measurable_const.mul ?_)
    exact (tileGap_heightSites_meas s t ξ x y).norm.pow_const 2
  · unfold tileFull; positivity
  · unfold tileFull
    gcongr with x _ y _
    exact mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (norm_nonneg _) (tileGap_heightSites_le hp hσ t hξ w x y))

/-- There is at most one mark in a tile. -/
private theorem tileGap_marks_tile {P m : ℕ} [NeZero P] [NeZero m] (f : Site m → ℝ) (c : Site m) :
    ∑ x with tileOf P 1 m x = c, (if atCentres P 1 m f x = 0 then (0 : ℝ) else 4) ≤ 4 := by
  have h1 : ∀ x : Site (P * m * 1), (if atCentres P 1 m f x = 0 then (0 : ℝ) else 4) ≤
      if tilePos P 1 m x = tileCtr P 1 then 4 else 0 := fun x => by
    unfold atCentres
    split_ifs <;> norm_num at *
  refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have h2 : (Finset.filter (fun x : Site (P * m * 1) => tilePos P 1 m x = tileCtr P 1)
      (Finset.filter (fun x => tileOf P 1 m x = c) Finset.univ)).card ≤ 1 := by
    refine Finset.card_le_one.2 fun x hx y hy => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    have hx' := masked_site_tile (b := P) (q := 1) (m := m) x
    have hy' := masked_site_tile (b := P) (q := 1) (m := m) y
    rw [hx.1, hx.2] at hx'
    rw [hy.1, hy.2] at hy'
    exact hx'.symm.trans hy'
  have h3 : ((Finset.filter (fun x : Site (P * m * 1) => tilePos P 1 m x = tileCtr P 1)
      (Finset.filter (fun x => tileOf P 1 m x = c) Finset.univ)).card : ℝ) ≤ 1 := by
    exact_mod_cast h2
  linarith

/-- The distance of a site from itself is zero. -/
private theorem tileGap_dist_self {N : ℕ} [NeZero N] (x : Site N) :
    (Anderson2D.torusDist x x : ℝ) = 0 := by
  simp [Anderson2D.torusDist, Anderson2D.cyclicDist]

/-- The short moment of a row from the count of the marks. -/
private theorem tileGap_shortSite_le {N : ℕ} [NeZero N] {R A : ℝ}
    {S : Matrix (Site N) (Site N) ℂ} {x : Site N} (h : ∑ y, ‖(S - 1) x y‖ ^ 2 ≤ A) :
    0 ≤ shortSite R S x ∧ shortSite R S x ≤ R ^ 2 * A := by
  refine ⟨Finset.sum_nonneg fun y _ => by split_ifs <;> positivity, ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (sq_nonneg R))
  unfold shortSite
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  split_ifs with hd
  · by_cases hxy : x = y
    · subst hxy
      rw [tileGap_dist_self]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
      positivity
    · rw [Matrix.sub_apply, Matrix.one_apply_ne hxy, sub_zero]
      gcongr
  · positivity

/-- The short moment of a tile is at most `4R²/P²`, since a tile has at most one mark. -/
private theorem tileGap_tileShort_le {P m : ℕ} [NeZero P] [NeZero m] {s : TileScale}
    (hp : 0 ≤ s.p) (hσ : 0 ≤ s.σ') (t : Tile P 1) (R : ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (w : Site m → t.Sample) (c : Site m) : 0 ≤ tileShort R (heightSites s t m ξ w) c ∧
      tileShort R (heightSites s t m ξ w) c ≤ 4 * (((P : ℝ) ^ 2)⁻¹ * R ^ 2) := by
  have h1 : ∀ x, _ := fun x => tileGap_shortSite_le (R := R)
    (scat_row_le (combesThomas_torusHam_symm (gluePot P 1 m s.M fun c => (w c).2.2))
      (tileGap_atCentres_nonneg fun c => tileGap_startStr_nonneg hp hσ w c) s.E hξ x)
  refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => (h1 x).1), ?_⟩
  unfold tileShort
  calc _ ≤ ((P : ℝ) ^ 2)⁻¹ * ∑ x with tileOf P 1 m x = c,
        R ^ 2 * (if atCentres P 1 m (startStr s w) x = 0 then (0 : ℝ) else 4) := by
        gcongr with x _; exact (h1 x).2
    _ ≤ ((P : ℝ) ^ 2)⁻¹ * (R ^ 2 * 4) := by
        rw [← Finset.mul_sum]; gcongr; exact tileGap_marks_tile _ c
    _ = _ := by ring

/-- The short moment of a row is measurable. -/
private theorem tileGap_shortSite_meas {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [NeZero N] (R : ℝ)
    {S : Ω → Matrix (Site N) (Site N) ℂ} (hS : ∀ x y, Measurable fun w => S w x y) (x : Site N) :
    Measurable fun w => shortSite R (S w) x := by
  unfold shortSite
  refine Finset.measurable_sum _ fun y _ => ?_
  split_ifs
  · exact measurable_const.mul ((hS x y).norm.pow_const 2)
  · exact measurable_const

/-- The short moment of a tile is measurable. -/
private theorem tileGap_tileShort_meas {Ω : Type*} [MeasurableSpace Ω] {P m : ℕ} [NeZero P]
    [NeZero m] (R : ℝ)
    {S : Ω → Matrix (Site (P * m * 1)) (Site (P * m * 1)) ℂ}
    (hS : ∀ x y, Measurable fun w => S w x y) (c : Site m) :
    Measurable fun w => tileShort R (S w) c := by
  unfold tileShort
  exact measurable_const.mul (Finset.measurable_sum _ fun x _ => tileGap_shortSite_meas R hS x)

/-! ### The tail -/

/-- The part of the second moment of a tile beyond the distance `R` against the fourth moment of the
column of its centre, for a symmetric matrix whose other rows in the tile are those of the
identity. -/
private theorem tileGap_tail_point {P m : ℕ} [NeZero P] [NeZero m] {R q : ℝ} (hR : 0 < R)
    (hq : 0 < q) {S : Matrix (Site (P * m * 1)) (Site (P * m * 1)) ℂ}
    (hS : ∀ x y, S x y = S y x) (c : Site m)
    (h0 : ∀ x, tileOf P 1 m x = c → x ≠ centreSite P 1 m c → ∀ y, (S - 1) x y = 0) :
    tileFull S c - tileShort R S c ≤ ((P : ℝ) ^ 2)⁻¹ * (q ^ 4 * R ^ 2)⁻¹ *
      ∑ y, (q * Anderson2D.torusDist (centreSite P 1 m c) y) ^ 4 *
        ‖(S - 1) y (centreSite P 1 m c)‖ ^ 2 := by
  unfold tileFull tileShort
  rw [← mul_sub, ← Finset.sum_sub_distrib, mul_assoc ((P : ℝ) ^ 2)⁻¹]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.sum_eq_single (centreSite P 1 m c)]
  · unfold shortSite
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    split_ifs with hd
    · rw [sub_self]; positivity
    · by_cases hy : centreSite P 1 m c = y
      · rw [← hy, tileGap_dist_self] at hd
        exact absurd hR.le hd
      · rw [Matrix.sub_apply, Matrix.one_apply_ne (Ne.symm hy), sub_zero, sub_zero,
          hS y (centreSite P 1 m c)]
        set d : ℝ := (Anderson2D.torusDist (centreSite P 1 m c) y : ℝ)
        have h1 : 1 ≤ d ^ 2 / R ^ 2 :=
          (one_le_div (by positivity)).2 (pow_le_pow_left₀ hR.le (not_le.1 hd).le 2)
        calc d ^ 2 * ‖S (centreSite P 1 m c) y‖ ^ 2
            ≤ d ^ 2 / R ^ 2 * (d ^ 2 * ‖S (centreSite P 1 m c) y‖ ^ 2) :=
              le_mul_of_one_le_left (by positivity) h1
          _ = _ := by field_simp
  · intro x hx hxc
    have hx' := h0 x (Finset.mem_filter.1 hx).2 hxc
    unfold shortSite
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun y _ => ?_
    by_cases hy : x = y
    · rw [← hy, tileGap_dist_self]; simp
    · have h1 := hx' y
      rw [Matrix.sub_apply, Matrix.one_apply_ne hy, sub_zero] at h1
      rw [h1]; simp
  · intro h
    refine absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩) h
    rw [masked_centre, masked_tileOf_site]

/-- The omitted second moment beyond `R_*`, §53.4: per site at most
`P_*^{−2}h^{−4}R_*^{−2}e^{(8+η)P}`. -/
theorem tile_tail {P m : ℕ} [NeZero P] [NeZero m] {M E η a₀ Bch CΘ C₀ R : ℝ} {t : Tile P 1}
    {ν : Measure ℝ} (ht : t.IsTileLaw (edgeTile M E η a₀ Bch CΘ C₀)) (hh : 0 < edgeMesh M E)
    (hν : IsProbabilityMeasure ν) (hR : ∀ᵐ y ∂ν, |y| ≤ (edgeTile M E η a₀ Bch CΘ C₀).R)
    (h : HasFourth M E η (edgeTile M E η a₀ Bch CΘ C₀) t ν m) (hR0 : 0 < R) (c : Site m) :
    let s := edgeTile M E η a₀ Bch CΘ C₀
    ∫ w, (tileFull (startSites s t m w) c - tileShort R (startSites s t m w) c)
      ∂startLaw s t ν m ≤
        ((P : ℝ) ^ 2)⁻¹ * (edgeMesh M E ^ 4 * R ^ 2)⁻¹ * Real.exp ((8 + η) * edgeP M E) := by
  intro s
  have hp : 0 ≤ s.p := (Real.exp_pos _).le
  have hσ : 0 ≤ s.σ' := le_rfl
  have hpr : IsProbabilityMeasure (t.law s ν) := t.law_isProbability ht hν hR
  have : IsProbabilityMeasure (startLaw s t ν m) := by unfold startLaw; infer_instance
  set μ := startLaw s t ν m
  have ha : ∀ w : Site m → t.Sample, ∀ x, 0 ≤ atCentres P 1 m (startStr s w) x := fun w =>
    tileGap_atCentres_nonneg fun c => tileGap_startStr_nonneg hp hσ w c
  have hle : ∀ w x y, ‖startSites s t m w x y‖ ≤ 1 := fun w x y => by
    rw [tileGap_startSites_eq]; exact tileGap_heightSites_le hp hσ t le_rfl w x y
  have hSm : ∀ x y, Measurable fun w : Site m → t.Sample => startSites s t m w x y := fun x y => by
    simp only [tileGap_startSites_eq]; exact tileGap_heightSites_meas s t 0 x y
  -- the inequality for one sample
  have hpt : ∀ w, tileFull (startSites s t m w) c - tileShort R (startSites s t m w) c ≤
      ((P : ℝ) ^ 2)⁻¹ * (edgeMesh M E ^ 4 * R ^ 2)⁻¹ *
        ∑ y, (edgeMesh M E * Anderson2D.torusDist (centreSite P 1 m c) y) ^ 4 *
          ‖(startSites s t m w - 1) y (centreSite P 1 m c)‖ ^ 2 := fun w => by
    have hH := combesThomas_torusHam_symm (gluePot P 1 m s.M fun c => (w c).2.2)
    refine tileGap_tail_point hR0 hh (fun x y => ?_) c fun x hx hxc y => ?_
    · exact (congrFun (congrFun (scatMatrix_transpose hH (atCentres P 1 m (startStr s w)) s.E 0)
        x) y).symm
    · have h1 : atCentres P 1 m (startStr s w) x = 0 := masked_atCentres_off _ fun h2 =>
        hxc (hx ▸ (masked_centre_iff x).1 h2)
      have h2 := scat_row_le hH (ha w) s.E le_rfl x
      rw [ite_eq_left h1] at h2
      have h3 := (Finset.single_le_sum (f := fun y => ‖(startSites s t m w - 1) x y‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ y)).trans h2
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h3 (sq_nonneg _)))
  -- the integrals exist
  have hi1 : Integrable (fun w => tileFull (startSites s t m w) c) μ := by
    obtain ⟨h1, B, h2⟩ := tileGap_tileFull_ok hp hσ t le_rfl c
    simp only [tileGap_startSites_eq]
    exact tileGap_int_of_bdd h1 h2
  have hi2 : Integrable (fun w => tileShort R (startSites s t m w) c) μ := by
    simp only [tileGap_startSites_eq]
    exact tileGap_int_of_bdd (tileGap_tileShort_meas R (tileGap_heightSites_meas s t 0) c)
      fun w => tileGap_tileShort_le hp hσ t R le_rfl w c
  have hi3 : Integrable (fun w => ∑ y, (edgeMesh M E * Anderson2D.torusDist (centreSite P 1 m c) y)
      ^ 4 * ‖(startSites s t m w - 1) y (centreSite P 1 m c)‖ ^ 2) μ := by
    refine integrable_finsetSum _ fun y _ => Integrable.const_mul ?_ _
    have h1 : ‖(1 : Matrix (Site (P * m * 1)) (Site (P * m * 1)) ℂ) y (centreSite P 1 m c)‖ ≤
        1 := by
      rw [Matrix.one_apply]; split_ifs <;> simp
    refine tileGap_int_of_bdd (B := (1 + 1) ^ 2) ?_ fun w => ⟨sq_nonneg _, ?_⟩
    · simp only [Matrix.sub_apply]
      exact ((hSm _ _).sub_const _).norm.pow_const 2
    · rw [Matrix.sub_apply]
      gcongr
      exact (norm_sub_le _ _).trans (add_le_add (hle w _ _) h1)
  calc ∫ w, (tileFull (startSites s t m w) c - tileShort R (startSites s t m w) c) ∂μ
      ≤ ∫ w, ((P : ℝ) ^ 2)⁻¹ * (edgeMesh M E ^ 4 * R ^ 2)⁻¹ *
          ∑ y, (edgeMesh M E * Anderson2D.torusDist (centreSite P 1 m c) y) ^ 4 *
            ‖(startSites s t m w - 1) y (centreSite P 1 m c)‖ ^ 2 ∂μ :=
        integral_mono (hi1.sub hi2) (hi3.const_mul _) hpt
    _ = ((P : ℝ) ^ 2)⁻¹ * (edgeMesh M E ^ 4 * R ^ 2)⁻¹ *
          ∫ w, ∑ y, (edgeMesh M E * Anderson2D.torusDist (centreSite P 1 m c) y) ^ 4 *
            ‖(startSites s t m w - 1) y (centreSite P 1 m c)‖ ^ 2 ∂μ := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (h c) (by positivity)

/-! ### The change of a tile -/

/-- The squared change of the rows of one tile. -/
def tileGap_diff {P m : ℕ} [NeZero P] [NeZero m]
    (S S' : Matrix (Site (P * m * 1)) (Site (P * m * 1)) ℂ) (c : Site m) : ℝ :=
  ∑ x with tileOf P 1 m x = c, ∑ y, ‖(S - S') x y‖ ^ 2

/-- The difference of two squares with a weight `lam`. -/
private theorem tileGap_sq_split {A B : ℂ} {lam : ℝ} (hl : 0 < lam) :
    |‖A‖ ^ 2 - ‖B‖ ^ 2| ≤ (1 + lam⁻¹) * ‖A - B‖ ^ 2 + lam * ‖B‖ ^ 2 := by
  have h1 : ‖A‖ ≤ ‖B‖ + ‖A - B‖ := by simpa using norm_add_le B (A - B)
  have h2 : ‖B‖ ≤ ‖A‖ + ‖A - B‖ := by
    have := norm_add_le A (B - A); rw [norm_sub_rev B A] at this; simpa using this
  have h0 := norm_nonneg A
  have h3 := norm_nonneg B
  have h4 := norm_nonneg (A - B)
  set x := ‖A‖
  set y := ‖B‖
  set d := ‖A - B‖
  have h5 : 2 * (d * y) ≤ lam⁻¹ * d ^ 2 + lam * y ^ 2 := by
    have h6 : 0 ≤ lam⁻¹ * (d - lam * y) ^ 2 := by positivity
    have h7 : lam⁻¹ * (d - lam * y) ^ 2 = lam⁻¹ * d ^ 2 - 2 * (d * y) + lam * y ^ 2 := by
      field_simp; ring
    linarith
  rw [abs_le]
  constructor <;> nlinarith

/-- The change of the short moment of a tile. -/
private theorem tileGap_tileShort_change {P m : ℕ} [NeZero P] [NeZero m] (R : ℝ) {lam : ℝ}
    (hl : 0 < lam)
    (S S' : Matrix (Site (P * m * 1)) (Site (P * m * 1)) ℂ) (c : Site m) :
    |tileShort R S c - tileShort R S' c| ≤
      (1 + lam⁻¹) * (((P : ℝ) ^ 2)⁻¹ * R ^ 2 * tileGap_diff S S' c) + lam * tileShort R S' c := by
  unfold tileShort tileGap_diff
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
  have h1 : |∑ x with tileOf P 1 m x = c, (shortSite R S x - shortSite R S' x)| ≤
      ∑ x with tileOf P 1 m x = c, ((1 + lam⁻¹) * R ^ 2 * (∑ y, ‖(S - S') x y‖ ^ 2) +
        lam * shortSite R S' x) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    unfold shortSite
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    split_ifs with hd
    · rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
      have h2 := tileGap_sq_split (A := S x y) (B := S' x y) hl
      have h3 : 0 ≤ (Anderson2D.torusDist x y : ℝ) := Nat.cast_nonneg _
      calc _ ≤ (Anderson2D.torusDist x y : ℝ) ^ 2 * ((1 + lam⁻¹) * ‖S x y - S' x y‖ ^ 2 +
              lam * ‖S' x y‖ ^ 2) := by gcongr
        _ = (1 + lam⁻¹) * (Anderson2D.torusDist x y : ℝ) ^ 2 * ‖S x y - S' x y‖ ^ 2 +
              lam * ((Anderson2D.torusDist x y : ℝ) ^ 2 * ‖S' x y‖ ^ 2) := by ring
        _ ≤ _ := by gcongr; exact le_rfl
    · simp only [sub_self, abs_zero, mul_zero, add_zero]; positivity
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- The squared change of the rows of one tile is between `0` and `16`. -/
private theorem tileGap_tileDiff_le {P m : ℕ} [NeZero P] [NeZero m] {s : TileScale}
    (hp : 0 ≤ s.p) (hσ : 0 ≤ s.σ') (t : Tile P 1) {ξ ξ' : ℝ} (hξ : 0 ≤ ξ) (hξ' : 0 ≤ ξ')
    (w : Site m → t.Sample) (c : Site m) :
    0 ≤ tileGap_diff (heightSites s t m ξ w) (heightSites s t m ξ' w) c ∧
      tileGap_diff (heightSites s t m ξ w) (heightSites s t m ξ' w) c ≤ 16 := by
  refine ⟨by unfold tileGap_diff; positivity, ?_⟩
  have h1 := scat_row_le (combesThomas_torusHam_symm (gluePot P 1 m s.M fun c => (w c).2.2))
      (tileGap_atCentres_nonneg fun c => tileGap_startStr_nonneg hp hσ w c) s.E hξ
  have h2 := scat_row_le (combesThomas_torusHam_symm (gluePot P 1 m s.M fun c => (w c).2.2))
      (tileGap_atCentres_nonneg fun c => tileGap_startStr_nonneg hp hσ w c) s.E hξ'
  unfold tileGap_diff
  calc _ ≤ ∑ x with tileOf P 1 m x = c,
        4 * (if atCentres P 1 m (startStr s w) x = 0 then (0 : ℝ) else 4) := by
        refine Finset.sum_le_sum fun x _ => ?_
        have h3 : ∀ y, ‖(heightSites s t m ξ w - heightSites s t m ξ' w) x y‖ ^ 2 ≤
            2 * ‖(heightSites s t m ξ w - 1) x y‖ ^ 2 +
              2 * ‖(heightSites s t m ξ' w - 1) x y‖ ^ 2 := fun y => by
          have e1 : (heightSites s t m ξ w - heightSites s t m ξ' w) x y =
              (heightSites s t m ξ w - 1) x y - (heightSites s t m ξ' w - 1) x y := by
            simp only [Matrix.sub_apply]; ring
          rw [e1]
          have := norm_sub_le ((heightSites s t m ξ w - 1) x y) ((heightSites s t m ξ' w - 1) x y)
          have h5 := norm_nonneg ((heightSites s t m ξ w - 1) x y -
            (heightSites s t m ξ' w - 1) x y)
          nlinarith [sq_nonneg (‖(heightSites s t m ξ w - 1) x y‖ -
            ‖(heightSites s t m ξ' w - 1) x y‖)]
        refine (Finset.sum_le_sum fun y _ => h3 y).trans ?_
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have := h1 x
        have := h2 x
        unfold heightSites startHam
        linarith
    _ ≤ 16 := by
        rw [← Finset.mul_sum]; linarith [tileGap_marks_tile (P := P) (startStr s w) c]

/-- The squared change of the rows of one tile is measurable. -/
private theorem tileGap_tileDiff_meas {Ω : Type*} [MeasurableSpace Ω] {P m : ℕ} [NeZero P]
    [NeZero m]
    {S S' : Ω → Matrix (Site (P * m * 1)) (Site (P * m * 1)) ℂ}
    (hS : ∀ x y, Measurable fun w => S w x y) (hS' : ∀ x y, Measurable fun w => S' w x y)
    (c : Site m) : Measurable fun w => tileGap_diff (S w) (S' w) c := by
  unfold tileGap_diff
  exact Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun y _ =>
    ((hS x y).sub (hS' x y)).norm.pow_const 2

/-- The mean of `tileGap_diff` does not depend on the tile. -/
private theorem tileGap_tileDiff_shift {P m : ℕ} [NeZero P]
    [NeZero m] (s : TileScale) (t : Tile P 1) (ν : Measure ℝ)
    (hp : IsProbabilityMeasure (t.law s ν)) (ξ ξ' : ℝ) (c : Site m) :
    ∫ w, tileGap_diff (heightSites s t m ξ w) (heightSites s t m ξ' w) c ∂startLaw s t ν m =
      ∫ w, tileGap_diff (heightSites s t m ξ w) (heightSites s t m ξ' w) 0 ∂startLaw s t ν m := by
  obtain ⟨hmp, e, h1, -, h2⟩ := tile_shift (m := m) s t ν hp c
  have hmeas := tileGap_tileDiff_meas (tileGap_heightSites_meas (m := m) s t ξ)
    (tileGap_heightSites_meas s t ξ')
    (0 : Site m)
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hmeas.aestronglyMeasurable, hmp.map_eq]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [tileGap_diff, Matrix.sub_apply, h2]
  symm
  refine Finset.sum_bij (fun x _ => e x) (fun x hx => ?_) (fun x _ y _ h => e.injective h)
    (fun y hy => ⟨e.symm y, ?_, by simp⟩) (fun x _ => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; rw [h1, hx, zero_add]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    have := h1 (e.symm y); rw [Equiv.apply_symm_apply, hy] at this
    simpa using this.symm
  · exact Fintype.sum_equiv e _ _ fun y => rfl

/-- The change with the height in the mean, per tile, from (53.4) [eq:G109]. -/
private theorem tileGap_height_mean
    {P m : ℕ} [NeZero P] [NeZero m] {s : TileScale} {t : Tile P 1} {ν : Measure ℝ}
    (ht : t.IsTileLaw s) (hp' : s.p' = 0) (hp : 0 ≤ s.p) (hσ : 0 ≤ s.σ')
    (hν : IsProbabilityMeasure ν) (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) {W : Set (Site m → t.Sample)}
    (hW : MeasurableSet W) {δ A ξ : ℝ} (hδ : 0 ≤ δ) (hA : 0 ≤ A) (hξ : 0 ≤ ξ)
    (hW1 : startLaw s t ν m Wᶜ ≤ ENNReal.ofReal δ)
    (hW2 : ∫⁻ w in W, ENNReal.ofReal (traceIm (startHam s t m w)
      (atCentres P 1 m (startStr s w)) s.E) ∂startLaw s t ν m ≤
        ENNReal.ofReal (A * ((P * m : ℕ) : ℝ) ^ 2)) (c : Site m) :
    ∫ w, tileGap_diff (heightSites s t m ξ w) (heightSites s t m 0 w) c ∂startLaw s t ν m ≤
      4 * ξ * A * (P : ℝ) ^ 2 + 16 * δ := by
  have hpr : IsProbabilityMeasure (t.law s ν) := t.law_isProbability ht hν hR
  have : IsProbabilityMeasure (startLaw s t ν m) := by unfold startLaw; infer_instance
  set μ := startLaw s t ν m
  let D : Site m → (Site m → t.Sample) → ℝ := fun c w =>
    tileGap_diff (heightSites s t m ξ w) (heightSites s t m 0 w) c
  have hDm : ∀ c, Measurable (D c) := fun c =>
    tileGap_tileDiff_meas (tileGap_heightSites_meas s t ξ) (tileGap_heightSites_meas s t 0) c
  have hDb : ∀ c w, 0 ≤ D c w ∧ D c w ≤ 16 := fun c w =>
    tileGap_tileDiff_le hp hσ t hξ le_rfl w c
  have hDi : ∀ c, Integrable (D c) μ := fun c => tileGap_int_of_bdd (hDm c) (hDb c)
  have hm : (0 : ℝ) < (m : ℝ) ^ 2 := by
    have : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
    positivity
  have hsum : ∀ᵐ w ∂μ, ∑ c, D c w ≤ 4 * ξ * traceIm (startHam s t m w)
      (atCentres P 1 m (startStr s w)) s.E := by
    filter_upwards [start_det_ae (m := m) ht hp' hν hR] with w hw
    have h1 := scat_height_le (combesThomas_torusHam_symm (gluePot P 1 m s.M fun c => (w c).2.2))
      (tileGap_atCentres_nonneg fun c => tileGap_startStr_nonneg hp hσ w c) s.E hξ hw
    refine le_trans (le_of_eq ?_) h1
    simp only [D, tileGap_diff]
    exact Finset.sum_fiberwise _ _ _
  have hsum' : ∀ w, ∑ c, D c w ≤ 16 * (m : ℝ) ^ 2 := fun w => by
    refine (Finset.sum_le_card_nsmul _ _ 16 fun c _ => (hDb c w).2).trans (le_of_eq ?_)
    rw [nsmul_eq_mul, Finset.card_univ, tileGap_card_site]; ring
  have hF : ∫⁻ w, ENNReal.ofReal (∑ c, D c w) ∂μ ≤
      ENNReal.ofReal (4 * ξ * (A * ((P * m : ℕ) : ℝ) ^ 2) + 16 * (m : ℝ) ^ 2 * δ) := by
    rw [← lintegral_add_compl _ hW, ENNReal.ofReal_add (by positivity) (by positivity)]
    refine add_le_add ?_ ?_
    · calc _ ≤ ∫⁻ w in W, ENNReal.ofReal (4 * ξ) * ENNReal.ofReal (traceIm (startHam s t m w)
              (atCentres P 1 m (startStr s w)) s.E) ∂μ := by
            refine lintegral_mono_ae ((ae_restrict_of_ae hsum).mono fun w hw => ?_)
            rw [← ENNReal.ofReal_mul (by positivity)]
            exact ENNReal.ofReal_le_ofReal hw
        _ = ENNReal.ofReal (4 * ξ) * _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (4 * ξ) * ENNReal.ofReal (A * ((P * m : ℕ) : ℝ) ^ 2) := by gcongr
        _ = _ := (ENNReal.ofReal_mul (by positivity)).symm
    · calc _ ≤ ∫⁻ _ in Wᶜ, ENNReal.ofReal (16 * (m : ℝ) ^ 2) ∂μ :=
            lintegral_mono fun w => ENNReal.ofReal_le_ofReal (hsum' w)
        _ = ENNReal.ofReal (16 * (m : ℝ) ^ 2) * μ Wᶜ := by
            rw [setLIntegral_const]
        _ ≤ ENNReal.ofReal (16 * (m : ℝ) ^ 2) * ENNReal.ofReal δ := by gcongr
        _ = _ := (ENNReal.ofReal_mul (by positivity)).symm
  have hF' : ∫ w, ∑ c, D c w ∂μ ≤
      4 * ξ * (A * ((P * m : ℕ) : ℝ) ^ 2) + 16 * (m : ℝ) ^ 2 * δ := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun w => Finset.sum_nonneg fun c _ => (hDb c w).1)
      (Finset.measurable_sum _ fun c _ => hDm c).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hF
  rw [integral_finsetSum _ fun c _ => hDi c] at hF'
  have hall : ∀ c', ∫ w, D c' w ∂μ = ∫ w, D c w ∂μ := fun c' => by
    rw [tileGap_tileDiff_shift s t ν hpr ξ 0 c', tileGap_tileDiff_shift s t ν hpr ξ 0 c]
  rw [Finset.sum_congr rfl fun c' _ => hall c', Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    tileGap_card_site] at hF'
  have h9 : (m : ℝ) ^ 2 * ∫ w, D c w ∂μ ≤ (m : ℝ) ^ 2 * (4 * ξ * A * (P : ℝ) ^ 2 + 16 * δ) := by
    refine hF'.trans (le_of_eq ?_); push_cast; ring
  exact le_of_mul_le_mul_left h9 hm

/-- The short moment of a tile and of its block, when the entries agree. -/
private theorem tileGap_short_block {P m a : ℕ} [NeZero P] [NeZero m] [NeZero a] (h3 : 3 ≤ a)
    (ha : a ≤ m) {s : TileScale} (hp : 0 ≤ s.p) (hσ : 0 ≤ s.σ') (t : Tile P 1) {R ξ ε : ℝ}
    (hR : 8 * R ≤ (P * a : ℕ)) (hξ : 0 ≤ ξ) (hε : 0 ≤ ε) (w : Site m → t.Sample)
    (c : Site m) (h : ∀ x y : Site (P * a * 1), tileOf P 1 a x = midTile a →
      (Anderson2D.torusDist x y : ℝ) ≤ R → ‖heightSites s t m ξ w (blockSite P m a c x)
        (blockSite P m a c y) - heightSites s t a ξ (blockSample m a c w) x y‖ ≤ ε) :
    |tileShort R (heightSites s t m ξ w) c -
      tileShort R (heightSites s t a ξ (blockSample m a c w)) (midTile a)| ≤
        2 * R ^ 2 * ε * ((P * a : ℕ) : ℝ) ^ 4 := by
  have hP1 : ((P : ℝ) ^ 2)⁻¹ ≤ 1 := by
    have : (1 : ℝ) ≤ P := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne P)
    exact inv_le_one_of_one_le₀ (one_le_pow₀ this)
  set S := heightSites s t m ξ w
  set S' := heightSites s t a ξ (blockSample m a c w)
  have hS : ∀ x y, ‖S x y‖ ≤ 1 := tileGap_heightSites_le hp hσ t hξ w
  have hS' : ∀ x y, ‖S' x y‖ ≤ 1 := tileGap_heightSites_le hp hσ t hξ _
  unfold tileShort
  rw [block_tile_sum (a := a) c (shortSite R S), ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (by positivity)]
  have hcard : ∀ q : Finset (Site (P * a * 1)), (q.card : ℝ) ≤ ((P * a : ℕ) : ℝ) ^ 2 := fun q => by
    calc (q.card : ℝ) ≤ (Fintype.card (Site (P * a * 1)) : ℝ) := by exact_mod_cast q.card_le_univ
      _ = _ := by rw [tileGap_card_site, mul_one]
  have hrow : ∀ x : Site (P * a * 1), tileOf P 1 a x = midTile a →
      |shortSite R S (blockSite P m a c x) - shortSite R S' x| ≤
        ((P * a : ℕ) : ℝ) ^ 2 * (R ^ 2 * (2 * ε)) := by
    intro x hx
    unfold shortSite
    rw [block_ball_sum h3 ha c hx hR (fun y => ‖S (blockSite P m a c x) y‖ ^ 2),
      ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (R ^ 2 * (2 * ε)) fun y _ => ?_).trans ?_
    · split_ifs with hd
      · rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
        gcongr
        have h1 := h x y hx hd
        have h2 := abs_norm_sub_norm_le (S (blockSite P m a c x) (blockSite P m a c y)) (S' x y)
        have h4 := hS (blockSite P m a c x) (blockSite P m a c y)
        have h5 := hS' x y
        have h6 := norm_nonneg (S (blockSite P m a c x) (blockSite P m a c y))
        have h7 := norm_nonneg (S' x y)
        rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul (by linarith) (h2.trans h1) (abs_nonneg _) (by norm_num)
      · simp only [sub_self, abs_zero]; positivity
    · rw [nsmul_eq_mul]; gcongr; exact hcard _
  calc _ ≤ 1 * |∑ x with tileOf P 1 a x = midTile a, (shortSite R S (blockSite P m a c x) -
          shortSite R S' x)| := by gcongr
    _ ≤ 1 * ∑ x with tileOf P 1 a x = midTile a, ((P * a : ℕ) : ℝ) ^ 2 * (R ^ 2 * (2 * ε)) := by
        gcongr
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x hx => ?_)
        exact hrow x (by simpa using hx)
    _ ≤ 1 * (((P * a : ℕ) : ℝ) ^ 2 * (((P * a : ℕ) : ℝ) ^ 2 * (R ^ 2 * (2 * ε)))) := by
        rw [Finset.sum_const, nsmul_eq_mul]; gcongr; exact hcard _
    _ = _ := by ring

/-- A constant times `u⁴` is below `e^{T/100}`. -/
private theorem tileGap_poly_rows (A : ℝ) : ∃ u₀ : ℝ, 100 ≤ u₀ ∧ ∀ u : ℝ, u₀ ≤ u →
    A * u ^ 4 ≤ Real.exp (upT u / 100) ∧ 1000 * upT u ≤ u ∧ 1000 ≤ upT u ∧
      upT u / 32 = u ^ (9 / 10 : ℝ) := by
  obtain ⟨u₀, h1, H⟩ := clock_rows (max (200 * |A|) 1000)
  refine ⟨max u₀ 100, le_max_right _ _, fun u hu => ?_⟩
  have hu1 : 100 ≤ u := (le_max_right _ _).trans hu
  obtain ⟨c1, c2, c3, c4, c5⟩ := H u ((le_max_left _ _).trans hu)
  have hT : 1000 ≤ upT u := (le_max_right _ _).trans c1
  have hA : 200 * |A| ≤ upT u := (le_max_left _ _).trans c1
  have hl : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
  have hl' : 1000 * Real.log u ≤ upT u :=
    le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hl) c3
  refine ⟨?_, le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)) c2, hT, c5⟩
  have h4 : u ^ 4 ≤ Real.exp (upT u / 200) := by
    calc u ^ 4 = Real.exp (Real.log u) ^ 4 := by rw [Real.exp_log (by linarith)]
      _ = Real.exp (4 * Real.log u) := by rw [← Real.exp_natCast_mul]; norm_num
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  have h5 : A ≤ Real.exp (upT u / 200) := by
    linarith [le_abs_self A, Real.add_one_le_exp (upT u / 200)]
  calc A * u ^ 4 ≤ Real.exp (upT u / 200) * Real.exp (upT u / 200) := by gcongr
    _ = _ := by rw [← Real.exp_add]; ring_nf

/-- The rows of the comparison of the two tori. -/
private theorem tileGap_gap_rows {T u C C' : ℝ} (hC : 0 ≤ C) (hC' : 0 ≤ C') (hu : 100 ≤ u)
    (h1 : (100 * (1 + C + C')) * u ^ 4 ≤ Real.exp (T / 100)) (hT : 1000 ≤ T) :
    let third := 2 * Real.exp (-T) + 8 * Real.exp (T / 2) * (2 * Real.exp (-(32 * T)))
    Real.exp (-(T / 5)) + ((1 + (Real.exp (-(T / 8)))⁻¹) * (4 * C' * u ^ 3 * Real.exp (-(T / 4)) +
      16 * Real.exp (T / 2) * Real.exp (-(32 * T))) + Real.exp (-(T / 8)) * (C * u + third)) +
      third ≤ Real.exp (-(T / 16)) := by
  intro third
  set G := Real.exp (T / 100) with hG
  have hu4 : 1 ≤ u ^ 4 := one_le_pow₀ (by linarith)
  have p1 : 0 ≤ C * u ^ 4 := by positivity
  have p2 : 0 ≤ C' * u ^ 4 := by positivity
  have h1' : 100 * u ^ 4 + 100 * (C * u ^ 4) + 100 * (C' * u ^ 4) ≤ G := by linarith
  have hG1 : 100 ≤ G := by linarith
  have hu3 : u ^ 3 ≤ u ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hu1 : u ≤ u ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
  have g1 : 100 * (C' * u ^ 3) ≤ G := by
    have : C' * u ^ 3 ≤ C' * u ^ 4 := by gcongr
    linarith
  have g2 : 100 * (C * u) ≤ G := by
    have : C * u ≤ C * u ^ 4 := by gcongr
    linarith
  have e : ∀ {x y : ℝ}, x ≤ y → Real.exp x ≤ Real.exp y := fun h => Real.exp_le_exp.2 h
  -- every term is at most `e^{-T/16} / 10`
  have hq : Real.exp (-(T / 16) - T / 100) * G = Real.exp (-(T / 16)) := by
    rw [hG, ← Real.exp_add]; ring_nf
  set Q := Real.exp (-(T / 16) - T / 100) with hQ
  have hQ0 : 0 < Q := Real.exp_pos _
  have a1 : Real.exp (-(T / 5)) ≤ Q := e (by linarith)
  have a2 : Real.exp (-T) ≤ Q := e (by linarith)
  have a3 : Real.exp (T / 2) * Real.exp (-(32 * T)) ≤ Q := by
    rw [← Real.exp_add]; exact e (by linarith)
  have hinv : (Real.exp (-(T / 8)))⁻¹ = Real.exp (T / 8) := by rw [← Real.exp_neg, neg_neg]
  have a4 : (1 + (Real.exp (-(T / 8)))⁻¹) * Real.exp (-(T / 4)) * G ≤ 2 * Q := by
    rw [hinv]
    calc _ ≤ (Real.exp (T / 8) + Real.exp (T / 8)) * Real.exp (-(T / 4)) * G := by
          gcongr; exact Real.one_le_exp (by linarith)
      _ = 2 * Real.exp (T / 8 + -(T / 4) + T / 100) := by rw [Real.exp_add, Real.exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (e (by linarith)) (by norm_num)
  have a5 : (1 + (Real.exp (-(T / 8)))⁻¹) * (Real.exp (T / 2) * Real.exp (-(32 * T))) ≤ 2 * Q := by
    rw [hinv]
    calc _ ≤ (Real.exp (T / 8) + Real.exp (T / 8)) * (Real.exp (T / 2) * Real.exp (-(32 * T))) := by
          gcongr; exact Real.one_le_exp (by linarith)
      _ = 2 * Real.exp (T / 8 + (T / 2 + -(32 * T))) := by rw [Real.exp_add, Real.exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (e (by linarith)) (by norm_num)
  have a6 : Real.exp (-(T / 8)) * G ≤ Q := by
    rw [hG, ← Real.exp_add]; exact e (by linarith)
  have a7 : Real.exp (-(T / 8)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have ht : third ≤ 18 * Q := by simp only [third]; nlinarith
  have ht0 : 0 ≤ third := by simp only [third]; positivity
  have b1 : (1 + (Real.exp (-(T / 8)))⁻¹) * (4 * C' * u ^ 3 * Real.exp (-(T / 4)) +
      16 * Real.exp (T / 2) * Real.exp (-(32 * T))) ≤ 33 * Q := by
    have h3 : (1 + (Real.exp (-(T / 8)))⁻¹) * Real.exp (-(T / 4)) * (100 * (C' * u ^ 3)) ≤ 2 * Q :=
      le_trans (by gcongr) a4
    nlinarith
  have b2 : Real.exp (-(T / 8)) * (C * u + third) ≤ 19 * Q := by
    have h3 : Real.exp (-(T / 8)) * (100 * (C * u)) ≤ Q := le_trans (by gcongr) a6
    have h4 : Real.exp (-(T / 8)) * third ≤ 1 * third := by gcongr
    nlinarith
  calc _ ≤ Q + (33 * Q + 19 * Q) + 18 * Q := by gcongr
    _ = Q * 71 := by ring
    _ ≤ Q * G := by gcongr; linarith
    _ = _ := hq

/-- The error of the entries, summed over the auxiliary square. -/
private theorem tileGap_entry_rows {h u T X : ℝ} (hh : 0 < h) (hh7 : h⁻¹ ≤ Real.exp (7 * u))
    (hu : 100 ≤ u)
    (hT : 1000 * T ≤ u) (hT0 : 1000 ≤ T) (hX0 : 0 ≤ X) (hX : X ≤ h⁻¹ * Real.exp (6 * T)) :
    2 * (h⁻¹ * Real.exp (T / 4)) ^ 2 * Real.exp (-u ^ 2) * X ^ 4 ≤ 2 * Real.exp (-T) := by
  have hi : 0 ≤ h⁻¹ := (inv_pos.2 hh).le
  calc _ ≤ 2 * (Real.exp (7 * u) * Real.exp (T / 4)) ^ 2 * Real.exp (-u ^ 2) *
        (Real.exp (7 * u) * Real.exp (6 * T)) ^ 4 := by gcongr; exact hX.trans (by gcongr)
    _ = 2 * Real.exp (42 * u + 24.5 * T + -u ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul,
          mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
        push_cast; ring_nf
    _ ≤ _ := by gcongr; nlinarith

/-! ### The comparison -/

set_option maxHeartbeats 1000000 in
-- the proof joins all lemmas of the comparison at one point
/-- §§53.3, 53.4: there is one function `Y` of the sample on the auxiliary square with
`0 ≤ Y ≤ e^T` and mean at most `Cu`, such that `E|X_I − Y(block of I)| ≤ e^{−T/16}` for every tile
`I` of the reference torus. The constant `C` precedes the tile and the exponent `C_l` of the
side. -/
theorem tile_gap (hE : EdgeListsStmt) : ∃ d₀ C : ℝ, 0 < d₀ ∧ 0 < C ∧
    ∀ Cl C₁ η CΘ C₀ : ℝ, 0 < C₁ → 0 < η → η ≤ 1 / 2 → ∃ u₀ : ℝ,
    ∀ (M E a₀ Bch D' a' c Cn W : ℝ) (P m : ℕ) [NeZero P] [NeZero m] (p : PinTile P 1)
      (ν : Measure ℝ), 1 < M → 4 - d₀ ≤ E → 7 / 2 ≤ E → E ≤ 4 → u₀ ≤ edgeU M E → IsPitch M P →
      Real.log (P * m : ℕ) ≤ Cl * edgeU M E → auxCount M E P ≤ m →
      let s := edgeTile M E η a₀ Bch CΘ C₀
      IsPinned s D' a' c C₁ Cn W p → IsCentralShift 3 (edgeU M E ^ (-C₀)) s.p s.R ν →
      HasFourth M E η s p.toTile ν m →
      ∃ Y : (Site (auxCount M E P) → p.toTile.Sample) → ℝ, Measurable Y ∧
        (∀ w, 0 ≤ Y w ∧ Y w ≤ Real.exp (upT (edgeU M E))) ∧
        ∫ w, Y w ∂startLaw s p.toTile ν (auxCount M E P) ≤ C * edgeU M E ∧
        ∀ c : Site m, ∫ w, |tileFull (startSites s p.toTile m w) c -
          Y (blockSample m (auxCount M E P) c w)| ∂startLaw s p.toTile ν m ≤
            Real.exp (-(upT (edgeU M E) / 16)) := by
  obtain ⟨d₀, C, hd₀, hC, H1⟩ := aux_short_mean hE
  obtain ⟨C', hC', H7⟩ := tile_mass
  refine ⟨d₀, C, hd₀, hC, ?_⟩
  intro Cl C₁ η CΘ C₀ hC₁ hη hη'
  obtain ⟨u₁, H1⟩ := H1 C₁ η CΘ C₀ hC₁ hη hη'
  obtain ⟨u₂, H3⟩ := block_compare Cl
  obtain ⟨u₃, H7⟩ := H7 Cl
  obtain ⟨u₄, H8⟩ := tile_guard 8
  obtain ⟨u₅, H15⟩ := aux_scales (1 / 100) (by norm_num)
  obtain ⟨u₆, hu₆, H16⟩ := pitch_rows
  obtain ⟨u₇, hu₇, H17⟩ := tileGap_poly_rows (max (100 * (1 + C + C')) 800)
  refine ⟨max (max (max u₁ u₂) (max u₃ u₄)) (max u₅ (max u₆ u₇)), ?_⟩
  intro M E a₀ Bch D' a' c Cn W P m _ _ p ν hM hE hE7 hE4 hu hP hlog ham s hp hν hfour
  simp only [max_le_iff] at hu
  obtain ⟨⟨⟨hu1, hu2⟩, hu3, hu4⟩, hu5, hu6, hu7⟩ := hu
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := H16 M E P hM hE7 hE4 hu6 hP
  obtain ⟨c1, c2, c3, c4⟩ := H17 _ hu7
  obtain ⟨x1, -, -, ⟨x2, x3⟩, -, -⟩ := H15 M E P hM hE7 hE4 hu5 hP
  have hu100 : 100 ≤ edgeU M E := hu₇.trans hu7
  have hpt : p.toTile.IsTileLaw s := hp.tile
  have := hν.prob
  have hpr : IsProbabilityMeasure (p.toTile.law s ν) := p.toTile.law_isProbability hpt hν.prob
    hν.support
  have hprm : ∀ (m : ℕ) [NeZero m], IsProbabilityMeasure (startLaw s p.toTile ν m) := fun m _ => by
    unfold startLaw; infer_instance
  have := hprm m
  have := hprm (auxCount M E P)
  have hsp : 0 ≤ s.p := (Real.exp_pos _).le
  have hp0 : s.p' = 0 := by simp only [s, edgeTile]
  have hP0 : (0 : ℝ) < P := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne P)
  set u := edgeU M E with hudef
  set T := upT u with hT
  set a := auxCount M E P with ha
  set h := edgeMesh M E with hh
  set R := shortRad M E with hRdef
  set ξ := topHeight M E with hξdef
  have hRe : R = h⁻¹ * Real.exp (T / 4) := rfl
  have hξe : ξ = h ^ 2 * Real.exp (-(3 / 4 * T)) := rfl
  have hξ : 0 ≤ ξ := by rw [hξe]; positivity
  have hR0 : 0 < R := by rw [hRe]; positivity
  have hsq : 1 ≤ Real.sqrt u := Real.one_le_sqrt.2 (by linarith)
  have hhP : 1 ≤ h * P := by linarith
  have hhP2 : ((P : ℝ) ^ 2)⁻¹ * R ^ 2 ≤ Real.exp (T / 2) := by
    have e1 : ((P : ℝ) ^ 2)⁻¹ * R ^ 2 = ((h * P) ^ 2)⁻¹ * Real.exp (T / 2) := by
      rw [hRe, mul_pow, ← Real.exp_natCast_mul]; push_cast
      rw [show (2 : ℝ) * (T / 4) = T / 2 by ring]; field_simp
    rw [e1]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (inv_le_one_of_one_le₀ (one_le_pow₀ hhP))
  -- the side of the auxiliary square
  have hPa : ((P * a : ℕ) : ℝ) ≤ h⁻¹ * Real.exp (6 * T) := by
    have h2 : (2 : ℝ) ≤ Real.exp T := tileGap_linear_exp _ (by linarith) (by linarith)
    calc ((P * a : ℕ) : ℝ) = h⁻¹ * (h * ((P * a : ℕ) : ℝ)) := by field_simp
      _ ≤ h⁻¹ * (Real.exp T * Real.exp (5 * T)) :=
          mul_le_mul_of_nonneg_left (x3.trans (by gcongr)) (inv_nonneg.2 r3.le)
      _ = _ := by rw [← Real.exp_add]; ring_nf
  have h8R : 8 * R ≤ ((P * a : ℕ) : ℝ) := by
    have h2 : (8 : ℝ) ≤ Real.exp T := tileGap_linear_exp _ (by linarith) (by linarith)
    calc 8 * R ≤ Real.exp T * (h⁻¹ * Real.exp (T / 4)) := by rw [hRe]; gcongr
      _ = h⁻¹ * Real.exp (T + T / 4) := by rw [Real.exp_add]; ring
      _ ≤ h⁻¹ * (h * ((P * a : ℕ) : ℝ)) := by
          gcongr; exact (Real.exp_le_exp.2 (by linarith)).trans x2
      _ = _ := by field_simp
  have hPa0 : (0 : ℝ) < ((P * a : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (P * a))
  have hloga : Real.log ((P * a : ℕ) : ℝ) ≤ 8 * u := by
    have h2 := Real.log_le_log hPa0 (hPa.trans (mul_le_mul_of_nonneg_right r5 (Real.exp_pos _).le))
    rw [← Real.exp_add, Real.log_exp] at h2; linarith
  -- the two guards
  obtain ⟨G, hG, hG1, hG2, hG3⟩ :=
    H7 M E η a₀ Bch CΘ C₀ P m p.toTile ν hM hE7 hE4 hu3 hP hpt hν.prob
    hν.support hlog
  obtain ⟨G', hG', hG'1, hG'2⟩ := H8 M E η a₀ Bch CΘ C₀ P a p.toTile ν hM hE7 hE4 hu4 hP hpt hν.prob
    hν.support hloga
  let b : Site m → (Site m → p.toTile.Sample) → ℝ := fun c w =>
    tileShort R (heightSites s p.toTile m ξ w) c
  let b₀ : Site m → (Site m → p.toTile.Sample) → ℝ := fun c w =>
    tileShort R (heightSites s p.toTile m 0 w) c
  let Y : (Site a → p.toTile.Sample) → ℝ := fun w =>
    tileShort R (heightSites s p.toTile a ξ w) (midTile a)
  let D : Site m → (Site m → p.toTile.Sample) → ℝ := fun c w =>
    tileGap_diff (heightSites s p.toTile m 0 w) (heightSites s p.toTile m ξ w) c
  set BB := 4 * Real.exp (T / 2) with hBB
  have hbB : ∀ c w, 0 ≤ b c w ∧ b c w ≤ BB := fun c w => by
    obtain ⟨h1, h2⟩ := tileGap_tileShort_le hsp le_rfl p.toTile R hξ w c
    exact ⟨h1, h2.trans (by rw [hBB]; gcongr)⟩
  have hb₀B : ∀ c w, 0 ≤ b₀ c w ∧ b₀ c w ≤ BB := fun c w => by
    obtain ⟨h1, h2⟩ := tileGap_tileShort_le hsp le_rfl p.toTile R le_rfl w c
    exact ⟨h1, h2.trans (by rw [hBB]; gcongr)⟩
  have hYB : ∀ w, 0 ≤ Y w ∧ Y w ≤ BB := fun w => by
    obtain ⟨h1, h2⟩ := tileGap_tileShort_le hsp le_rfl p.toTile R hξ w (midTile a)
    exact ⟨h1, h2.trans (by rw [hBB]; gcongr)⟩
  have hDB : ∀ c w, 0 ≤ D c w ∧ D c w ≤ 16 := fun c w =>
    tileGap_tileDiff_le hsp le_rfl p.toTile le_rfl hξ w c
  have hbm : ∀ c, Measurable (b c) := fun c => tileGap_tileShort_meas R
    (tileGap_heightSites_meas s _ ξ) c
  have hb₀m : ∀ c, Measurable (b₀ c) := fun c => tileGap_tileShort_meas R
    (tileGap_heightSites_meas s _ 0) c
  have hYm : Measurable Y := tileGap_tileShort_meas R (tileGap_heightSites_meas s _ ξ) _
  have hDm : ∀ c, Measurable (D c) := fun c =>
    tileGap_tileDiff_meas (tileGap_heightSites_meas s _ 0) (tileGap_heightSites_meas s _ ξ) c
  have hYi : ∫ w, Y w ∂startLaw s p.toTile ν a ≤ C * u :=
    H1 M E a₀ Bch D' a' c Cn W P p ν hM hE hE7 hE4 hu1 hP hp hν
  refine ⟨Y, hYm, fun w => ⟨(hYB w).1, (hYB w).2.trans ?_⟩, hYi, fun c => ?_⟩
  · have h2 : (4 : ℝ) ≤ Real.exp (T / 2) := tileGap_linear_exp _ (by linarith) (by linarith)
    calc BB ≤ Real.exp (T / 2) * Real.exp (T / 2) := by rw [hBB]; gcongr
      _ = _ := by rw [← Real.exp_add]; ring_nf
  set μ := startLaw s p.toTile ν m with hμ
  have hmp := block_law ham (p.toTile.law s ν) c
  let Z : (Site m → p.toTile.Sample) → ℝ := fun w => Y (blockSample m a c w)
  have hZm : Measurable Z := hYm.comp hmp.measurable
  have hZB : ∀ w, 0 ≤ Z w ∧ Z w ≤ BB := fun w => hYB _
  have hZ : ∫ w, Z w ∂μ ≤ C * u := by
    refine le_trans (le_of_eq ?_) hYi
    have h2 := integral_map (μ := μ) hmp.measurable.aemeasurable (f := Y) hYm.aestronglyMeasurable
    rw [hμ] at h2 ⊢
    unfold startLaw at h2 ⊢
    rw [hmp.map_eq] at h2
    exact h2.symm
  let X : (Site m → p.toTile.Sample) → ℝ := fun w => tileFull (heightSites s p.toTile m 0 w) c
  obtain ⟨hXm, BX, hXB⟩ := tileGap_tileFull_ok hsp le_rfl p.toTile le_rfl c
  have hXi : Integrable X μ := tileGap_int_of_bdd hXm hXB
  have hbi := tileGap_int_of_bdd (μ := μ) (hbm c) (hbB c)
  have hb₀i := tileGap_int_of_bdd (μ := μ) (hb₀m c) (hb₀B c)
  have hZi := tileGap_int_of_bdd (μ := μ) hZm hZB
  have hDi := tileGap_int_of_bdd (μ := μ) (hDm c) (hDB c)
  -- the tail
  have t1 : ∫ w, (X w - b₀ c w) ∂μ ≤ Real.exp (-(T / 5)) := by
    have h1 := tile_tail hpt r3 hν.prob hν.support hfour hR0 c
    simp only [tileGap_startSites_eq] at h1
    refine h1.trans ?_
    have e0 : edgeP M E = T / 32 := c4.symm
    have e1 : ((P : ℝ) ^ 2)⁻¹ * (h ^ 4 * R ^ 2)⁻¹ = ((h * P) ^ 2)⁻¹ * Real.exp (-(T / 2)) := by
      have e2 : R ^ 2 = (h ^ 2)⁻¹ * Real.exp (T / 2) := by
        rw [hRe, mul_pow, ← Real.exp_natCast_mul]; push_cast
        rw [show (2 : ℝ) * (T / 4) = T / 2 by ring]; field_simp
      rw [e2, Real.exp_neg]; field_simp
    rw [e1, e0]
    calc ((h * P) ^ 2)⁻¹ * Real.exp (-(T / 2)) * Real.exp ((8 + η) * (T / 32))
        ≤ 1 * Real.exp (-(T / 2)) * Real.exp ((8 + η) * (T / 32)) := by
          gcongr; exact inv_le_one_of_one_le₀ (one_le_pow₀ hhP)
      _ = Real.exp (-(T / 2) + (8 + η) * (T / 32)) := by rw [one_mul, ← Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
  -- the block
  have t3 : ∫ w, |b c w - Z w| ∂μ ≤ 2 * Real.exp (-T) + 8 * Real.exp (T / 2) *
      (2 * Real.exp (-(32 * T))) := by
    let Bd : Set (Site m → p.toTile.Sample) := Gᶜ ∪ blockSample m a c ⁻¹' G'ᶜ
    have hBd : MeasurableSet Bd := hG.compl.union (hmp.measurable hG'.compl)
    have hBdP : μ.real Bd ≤ 2 * Real.exp (-(32 * T)) := by
      have h1 : μ Bd ≤ ENNReal.ofReal (Real.exp (-(32 * T))) + ENNReal.ofReal
        (Real.exp (-(32 * T))) := by
        refine (measure_union_le _ _).trans (add_le_add hG1 ?_)
        have h2 := hmp.measure_preimage hG'.compl.nullMeasurableSet
        exact h2.le.trans hG'1
      rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le] at h1
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) (h1.trans (le_of_eq (by ring_nf)))
    have hpt : ∀ w, |b c w - Z w| ≤ 2 * Real.exp (-T) + Bd.indicator (fun _ => 2 * BB) w := by
      intro w
      by_cases hw : w ∈ Bd
      · rw [Set.indicator_of_mem hw]
        have h1 := hbB c w
        have h2 := hZB w
        have h3 := Real.exp_pos (-T)
        rw [abs_le]; constructor <;> linarith
      · rw [Set.indicator_of_notMem hw, add_zero]
        simp only [Bd, Set.mem_union, not_or, Set.mem_compl_iff, not_not, Set.mem_preimage] at hw
        have h1 := H3 M E η a₀ Bch CΘ C₀ P m p.toTile hM hE7 hE4 hu2 hP hlog ham c w (hG2 w hw.1)
          (hG'2 _ hw.2)
        have h2 := tileGap_short_block x1 ham hsp le_rfl p.toTile h8R hξ
          (Real.exp_pos _).le w c h1
        refine h2.trans ?_
        have h3 := tileGap_entry_rows r3 r5 hu100 c2 c3 hPa0.le hPa
        rw [hRe]; exact h3
    have hii : Integrable (Bd.indicator fun _ => 2 * BB) μ :=
      (integrable_const _).indicator hBd
    calc _ ≤ ∫ w, (2 * Real.exp (-T) + Bd.indicator (fun _ => 2 * BB) w) ∂μ :=
          integral_mono (hbi.sub hZi).abs ((integrable_const _).add hii) hpt
      _ = 2 * Real.exp (-T) + μ.real Bd * (2 * BB) := by
          rw [integral_add (integrable_const _) hii, integral_indicator_const _ hBd]; simp
      _ ≤ 2 * Real.exp (-T) + 2 * Real.exp (-(32 * T)) * (2 * BB) := by
          gcongr
      _ = _ := by rw [hBB]; ring
  -- the height
  have t4 : ∫ w, D c w ∂μ ≤ 4 * ξ * (C' * u ^ 3) * (P : ℝ) ^ 2 + 16 * Real.exp (-(32 * T)) := by
    have h1 := tileGap_height_mean hpt hp0 hsp le_rfl hν.prob hν.support hG
      (Real.exp_pos (-(32 * T))).le (show 0 ≤ C' * u ^ 3 by positivity) hξ hG1 ?_ c
    · refine le_trans (le_of_eq ?_) h1
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      simp only [D, tileGap_diff]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [Matrix.sub_apply, Matrix.sub_apply, norm_sub_rev]
    · have h2 : (u : ℝ) ^ (3 : ℝ) = u ^ 3 := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [← h2]; exact hG3
  set lam := Real.exp (-(T / 8)) with hlam
  have hlam0 : 0 < lam := Real.exp_pos _
  have t2 : ∫ w, |b₀ c w - b c w| ∂μ ≤ (1 + lam⁻¹) * (((P : ℝ) ^ 2)⁻¹ * R ^ 2 * ∫ w, D c w ∂μ) +
      lam * ∫ w, b c w ∂μ := by
    calc _ ≤ ∫ w, ((1 + lam⁻¹) * (((P : ℝ) ^ 2)⁻¹ * R ^ 2 * D c w) + lam * b c w) ∂μ :=
          integral_mono (hb₀i.sub hbi).abs (((hDi.const_mul _).const_mul _).add (hbi.const_mul _))
            fun w => tileGap_tileShort_change R hlam0 _ _ c
      _ = _ := by
          rw [integral_add ((hDi.const_mul _).const_mul _) (hbi.const_mul _), integral_const_mul,
            integral_const_mul, integral_const_mul]
  have t5 : ∫ w, b c w ∂μ ≤ C * u + (2 * Real.exp (-T) + 8 * Real.exp (T / 2) *
      (2 * Real.exp (-(32 * T)))) := by
    calc _ ≤ ∫ w, (Z w + |b c w - Z w|) ∂μ :=
          integral_mono hbi (hZi.add (hbi.sub hZi).abs) fun w => by
            linarith [le_abs_self (b c w - Z w)]
      _ = _ := integral_add hZi (hbi.sub hZi).abs
      _ ≤ _ := add_le_add hZ t3
  have t6 : ((P : ℝ) ^ 2)⁻¹ * R ^ 2 * ∫ w, D c w ∂μ ≤ 4 * C' * u ^ 3 * Real.exp (-(T / 4)) +
      16 * Real.exp (T / 2) * Real.exp (-(32 * T)) := by
    have e1 : R ^ 2 * ξ = Real.exp (-(T / 4)) := by
      rw [hRe, hξe, mul_pow, ← Real.exp_natCast_mul]; push_cast
      calc _ = Real.exp (2 * (T / 4)) * Real.exp (-(3 / 4 * T)) := by field_simp
        _ = _ := by rw [← Real.exp_add]; ring_nf
    calc _ ≤ ((P : ℝ) ^ 2)⁻¹ * R ^ 2 *
          (4 * ξ * (C' * u ^ 3) * (P : ℝ) ^ 2 + 16 * Real.exp (-(32 * T))) := by gcongr
      _ = 4 * C' * u ^ 3 * (R ^ 2 * ξ) + 16 * (((P : ℝ) ^ 2)⁻¹ * R ^ 2) * Real.exp (-(32 * T)) := by
          field_simp
      _ ≤ _ := by rw [e1]; gcongr
  have hrow := tileGap_gap_rows hC.le hC'.le hu100 (T := T) (u := u)
    ((mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans c1) c3
  calc ∫ w, |tileFull (startSites s p.toTile m w) c - Y (blockSample m a c w)| ∂μ
      ≤ ∫ w, ((X w - b₀ c w) + |b₀ c w - b c w| + |b c w - Z w|) ∂μ := by
        refine integral_mono (hXi.sub hZi).abs
          (((hXi.sub hb₀i).add (hb₀i.sub hbi).abs).add (hbi.sub hZi).abs) fun w => ?_
        have h0 : 0 ≤ X w - b₀ c w := by
          simp only [X, b₀, tileFull, tileShort, shortSite]
          rw [← mul_sub, ← Finset.sum_sub_distrib]
          refine mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => ?_)
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_nonneg fun y _ => by split_ifs <;> [simp; (rw [sub_zero]; positivity)]
        have e1 : tileFull (startSites s p.toTile m w) c - Y (blockSample m a c w) =
            (X w - b₀ c w) + (b₀ c w - b c w) + (b c w - Z w) := by
          rw [tileGap_startSites_eq]
          simp only [X, Z]
          ring
        calc |tileFull (startSites s p.toTile m w) c - Y (blockSample m a c w)|
            ≤ |X w - b₀ c w| + |b₀ c w - b c w| + |b c w - Z w| := by
              rw [e1]; exact abs_add_three _ _ _
          _ = _ := by rw [abs_of_nonneg h0]
    _ = ∫ w, (X w - b₀ c w) ∂μ + ∫ w, |b₀ c w - b c w| ∂μ + ∫ w, |b c w - Z w| ∂μ := by
        have e1 := integral_add ((hXi.sub hb₀i).add (hb₀i.sub hbi).abs) (hbi.sub hZi).abs
        have e2 := integral_add (hXi.sub hb₀i) (hb₀i.sub hbi).abs
        simp only [Pi.add_apply, Pi.sub_apply] at e1 e2
        rw [e1, e2]
    _ ≤ _ := by
        refine le_trans (add_le_add (add_le_add t1 (t2.trans (add_le_add ?_ ?_))) t3) hrow
        · exact mul_le_mul_of_nonneg_left t6 (by positivity)
        · exact mul_le_mul_of_nonneg_left t5 hlam0.le

end AndersonEdge.Incoming
