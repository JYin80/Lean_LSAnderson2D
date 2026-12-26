module

public import AndersonEdge.Incoming.AuxLaw
public import AndersonEdge.Incoming.BlockCompare
public import AndersonEdge.Incoming.CurrentShort
public import AndersonEdge.Incoming.TileMass

/-!
# The short estimate on the auxiliary square

§53.3: the second moment up to the distance `R_*` of the compression at the
height `a = h²e^{−3T/4}` under the tile law of the auxiliary square.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal
open Anderson2D Anderson2D.Transmission Anderson2D.Variation Anderson2D.Sampling
open Anderson2D.Native Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial AndersonEdge.Exposure

noncomputable section

namespace AndersonEdge.Incoming

/-- The second moment of the row `x` of a scattering matrix up to the distance `R`, in the torus
distance. -/
def shortSite {N : ℕ} [NeZero N] (R : ℝ) (S : Matrix (Site N) (Site N) ℂ) (x : Site N) : ℝ :=
  ∑ y, if (Anderson2D.torusDist x y : ℝ) ≤ R then
    (Anderson2D.torusDist x y : ℝ) ^ 2 * ‖S x y‖ ^ 2 else 0

/-- The mean of `shortSite` over the sites of one tile. -/
def tileShort {P m : ℕ} [NeZero P] [NeZero m] (R : ℝ)
    (S : Matrix (Site (P * m * 1)) (Site (P * m * 1)) ℂ) (c : Site m) : ℝ :=
  ((P : ℝ) ^ 2)⁻¹ * ∑ x with tileOf P 1 m x = c, shortSite R S x

/-! ### Measurability and counts -/

/-- A number below `u` is below `e^u`. -/
private theorem auxMean_linear_exp (A : ℝ) {u : ℝ} (_ : 0 ≤ u) (h : A ≤ u) : A ≤ Real.exp u := by
  linarith [Real.add_one_le_exp u]

/-- The number of sites of the torus of side `m`. -/
private theorem auxMean_card_site (m : ℕ) [NeZero m] :
    (Fintype.card (Site m) : ℝ) = (m : ℝ) ^ 2 := by
  rw [Fintype.card_prod, ZMod.card]; push_cast; ring

/-- A bounded nonnegative measurable function is integrable for a finite measure. -/
private theorem auxMean_int_of_bdd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) {B : ℝ} (h : ∀ w, 0 ≤ f w ∧ f w ≤ B) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable B (ae_of_all _ fun w => by
    rw [Real.norm_of_nonneg (h w).1]; exact (h w).2)

/-- The potential on the torus of tiles is measurable in the fields of the tiles. -/
private theorem auxMean_gluePot_meas {P m : ℕ} [NeZero P] [NeZero m] (M : ℝ) {Ω : Type*}
    [MeasurableSpace Ω] {f : Site m → Ω → TileField (P * 1)} (hf : ∀ c, Measurable (f c)) :
    Measurable fun w => gluePot P 1 m M fun c => f c w := by
  refine Measurable.of_eval fun x => ?_
  exact ((measurable_pi_apply _).comp (hf _)).div_const _

/-- The function supported at the centres is measurable in its values. -/
private theorem auxMean_atCentres_meas {P m : ℕ} [NeZero P] [NeZero m] {Ω : Type*}
    [MeasurableSpace Ω] {f : Site m → Ω → ℝ} (hf : ∀ c, Measurable (f c)) :
    Measurable fun w => atCentres P 1 m fun c => f c w := by
  refine Measurable.of_eval fun x => ?_
  unfold atCentres
  by_cases h : tilePos P 1 m x = tileCtr P 1
  · simp only [ite_eq_left h]; exact hf _
  · simp only [ite_eq_right h]; exact measurable_const

/-- The strengths are measurable in the sample. -/
private theorem auxMean_startStr_meas {P m : ℕ} [NeZero P] [NeZero m] (s : TileScale) (t : Tile P 1)
    (c : Site m) :
    Measurable fun w : Site m → t.Sample => startStr s w c := by
  have h : Measurable fun w : Site m → t.Sample => (w c).1 :=
    measurable_fst.comp (measurable_pi_apply c)
  exact (Measurable.of_discrete (f := fun i : Fin 3 =>
    if i = 1 then s.p else if i = 2 then s.σ' else 0)).comp h

/-- The function supported at the centres is nonnegative when its values are. -/
private theorem auxMean_atCentres_nonneg {P m : ℕ} [NeZero P] [NeZero m] {f : Site m → ℝ}
    (hf : ∀ c, 0 ≤ f c) (x : Site (P * m * 1)) : 0 ≤ atCentres P 1 m f x := by
  unfold atCentres; split_ifs; exacts [hf _, le_rfl]

/-- The strengths are nonnegative. -/
private theorem auxMean_startStr_nonneg {P m : ℕ} [NeZero P] [NeZero m] {s : TileScale}
    (hp : 0 ≤ s.p) (hσ : 0 ≤ s.σ') {t : Tile P 1} (w : Site m → t.Sample) (c : Site m) :
    0 ≤ startStr s w c := by
  unfold startStr; split_ifs; exacts [hp, hσ, le_rfl]

/-- The potential and the strengths are measurable in the sample. -/
private theorem auxMean_start_pair_meas {P m : ℕ} [NeZero P] [NeZero m] (s : TileScale)
    (t : Tile P 1) :
    Measurable fun w : Site m → t.Sample =>
      ((gluePot P 1 m s.M (fun c => (w c).2.2), atCentres P 1 m (startStr s w)) :
        (Site (P * m * 1) → ℝ) × (Site (P * m * 1) → ℝ)) := by
  refine Measurable.prodMk ?_ ?_
  · exact auxMean_gluePot_meas s.M (f := fun c (w : Site m → t.Sample) => (w c).2.2) fun c =>
      (measurable_snd.comp measurable_snd).comp (measurable_pi_apply c)
  · exact auxMean_atCentres_meas fun c => auxMean_startStr_meas s t c

/-- The entries of the compression are measurable in the sample. -/
private theorem auxMean_heightSites_meas {P m : ℕ} [NeZero P] [NeZero m] (s : TileScale)
    (t : Tile P 1) (ξ : ℝ) (x y : Site (P * m * 1)) :
    Measurable fun w : Site m → t.Sample => heightSites s t m ξ w x y := by
  have h := ((scat_meas s.E ξ).2.1 x y).comp (auxMean_start_pair_meas (m := m) s t)
  exact h

/-- There is at most one mark in a tile. -/
private theorem auxMean_marks_tile {P m : ℕ} [NeZero P] [NeZero m] (f : Site m → ℝ) (c : Site m) :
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
private theorem auxMean_dist_self {N : ℕ} [NeZero N] (x : Site N) :
    (Anderson2D.torusDist x x : ℝ) = 0 := by
  simp [Anderson2D.torusDist, Anderson2D.cyclicDist]

/-- The short moment of a row from the count of the marks. -/
private theorem auxMean_shortSite_le {N : ℕ} [NeZero N] {R A : ℝ}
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
      rw [auxMean_dist_self]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
      positivity
    · rw [Matrix.sub_apply, Matrix.one_apply_ne hxy, sub_zero]
      gcongr
  · positivity

/-- The short moment of a tile is at most `4R²/P²`, since a tile has at most one mark. -/
private theorem auxMean_tileShort_le {P m : ℕ} [NeZero P] [NeZero m] {s : TileScale}
    (hp : 0 ≤ s.p) (hσ : 0 ≤ s.σ') (t : Tile P 1) (R : ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (w : Site m → t.Sample) (c : Site m) : 0 ≤ tileShort R (heightSites s t m ξ w) c ∧
      tileShort R (heightSites s t m ξ w) c ≤ 4 * (((P : ℝ) ^ 2)⁻¹ * R ^ 2) := by
  have h1 : ∀ x, _ := fun x => auxMean_shortSite_le (R := R)
    (scat_row_le (combesThomas_torusHam_symm (gluePot P 1 m s.M fun c => (w c).2.2))
      (auxMean_atCentres_nonneg fun c => auxMean_startStr_nonneg hp hσ w c) s.E hξ x)
  refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => (h1 x).1), ?_⟩
  unfold tileShort
  calc _ ≤ ((P : ℝ) ^ 2)⁻¹ * ∑ x with tileOf P 1 m x = c,
        R ^ 2 * (if atCentres P 1 m (startStr s w) x = 0 then (0 : ℝ) else 4) := by
        gcongr with x _; exact (h1 x).2
    _ ≤ ((P : ℝ) ^ 2)⁻¹ * (R ^ 2 * 4) := by
        rw [← Finset.mul_sum]; gcongr; exact auxMean_marks_tile _ c
    _ = _ := by ring

/-- The short moment of a row is measurable. -/
private theorem auxMean_shortSite_meas {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [NeZero N] (R : ℝ)
    {S : Ω → Matrix (Site N) (Site N) ℂ} (hS : ∀ x y, Measurable fun w => S w x y) (x : Site N) :
    Measurable fun w => shortSite R (S w) x := by
  unfold shortSite
  refine Finset.measurable_sum _ fun y _ => ?_
  split_ifs
  · exact measurable_const.mul ((hS x y).norm.pow_const 2)
  · exact measurable_const

/-- The short moment of a tile is measurable. -/
private theorem auxMean_tileShort_meas {Ω : Type*} [MeasurableSpace Ω] {P m : ℕ} [NeZero P]
    [NeZero m] (R : ℝ)
    {S : Ω → Matrix (Site (P * m * 1)) (Site (P * m * 1)) ℂ}
    (hS : ∀ x y, Measurable fun w => S w x y) (c : Site m) :
    Measurable fun w => tileShort R (S w) c := by
  unfold tileShort
  exact measurable_const.mul (Finset.measurable_sum _ fun x _ => auxMean_shortSite_meas R hS x)

/-- The mean of the short moment does not depend on the tile. -/
private theorem auxMean_tileShort_shift {P m : ℕ} [NeZero P]
    [NeZero m] (s : TileScale) (t : Tile P 1) (ν : Measure ℝ)
    (hp : IsProbabilityMeasure (t.law s ν)) (R ξ : ℝ) (c : Site m) :
    ∫ w, tileShort R (heightSites s t m ξ w) c ∂startLaw s t ν m =
      ∫ w, tileShort R (heightSites s t m ξ w) 0 ∂startLaw s t ν m := by
  obtain ⟨hmp, e, h1, h3, h2⟩ := tile_shift (m := m) s t ν hp c
  have hmeas := auxMean_tileShort_meas R (auxMean_heightSites_meas (m := m) s t ξ) (0 : Site m)
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hmeas.aestronglyMeasurable, hmp.map_eq]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [tileShort, shortSite, h2]
  refine congrArg (fun z => ((P : ℝ) ^ 2)⁻¹ * z) ?_
  symm
  refine Finset.sum_bij (fun x _ => e x) (fun x hx => ?_) (fun x _ y _ h => e.injective h)
    (fun y hy => ⟨e.symm y, ?_, by simp⟩) (fun x _ => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; rw [h1, hx, zero_add]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    have := h1 (e.symm y); rw [Equiv.apply_symm_apply, hy] at this
    simpa using this.symm
  · exact Fintype.sum_equiv e _ _ fun y => by simp only [h3]

/-- A constant times `u⁴` is below `e^{T/100}`. -/
private theorem auxMean_poly_rows (A : ℝ) : ∃ u₀ : ℝ, 100 ≤ u₀ ∧ ∀ u : ℝ, u₀ ≤ u →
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

/-- The path at a node is measurable. -/
private theorem auxMean_gridZ_meas {L n : ℕ} (g : GridNodes n) (γ : ℝ) (k : ℕ) :
    Measurable fun ω : GridSpace (Site L) n (fun _ => Site L → ℝ) => ctGridZ g γ ω k := by
  refine Measurable.of_eval fun x => ?_
  simp only [ctGridZ]
  refine Finset.measurable_sum _ fun m _ => measurable_const.mul ?_
  unfold drawAt
  split_ifs with hm
  · exact (measurable_pi_apply x).comp ((measurable_pi_apply _).comp
      (measurable_fst.comp measurable_snd))
  · exact measurable_const

/-- The potential and the strengths of the history are measurable. -/
private theorem auxMean_hist_meas {L n : ℕ} [NeZero L] (γ : ℝ) (g : GridNodes n)
    (k₀ k₁ : Fin (n + 1))
    {Φ : (Site L → ℝ) × (Site L → ℝ) → (Site L → ℝ) × (Site L → ℝ)} (hΦ : Measurable Φ) (k : ℕ) :
    Measurable fun ω : GridSpace (Site L) n (fun _ => Site L → ℝ) =>
      (ctHistPot 1 γ g k₀ k₁ Φ ω k, ctHistStr 1 γ g k₀ k₁ Φ ω) := by
  have hs : ∀ j : Fin (n + 1), Measurable fun ω : GridSpace (Site L) n (fun _ => Site L → ℝ) =>
      ω.1 j := fun j => (measurable_pi_apply j).comp measurable_fst
  have hVi : Measurable (ctHistVi (L := L) 1 γ g k₀ k₁) := by
    have h1 := (hs k₀).add
      (((auxMean_gridZ_meas (L := L) g γ k₁).sub (auxMean_gridZ_meas g γ k₀)).const_smul
        ((1 : ℝ)⁻¹))
    exact h1
  have hP : Measurable fun ω : GridSpace (Site L) n (fun _ => Site L → ℝ) =>
      Φ (ctHistVi 1 γ g k₀ k₁ ω, ω.1 k₁) := hΦ.comp (hVi.prodMk (hs k₁))
  have h1 := ((hVi.add hP.fst).add
    (((auxMean_gridZ_meas (L := L) g γ k).sub (auxMean_gridZ_meas g γ k₁)).const_smul
      ((1 : ℝ)⁻¹))).prodMk hP.snd
  exact h1

/-- The square of a modulus against another number and the difference. -/
private theorem auxMean_sq_two (A B : ℂ) : ‖A‖ ^ 2 ≤ 2 * ‖B‖ ^ 2 + 2 * ‖A - B‖ ^ 2 := by
  have h1 : ‖A‖ ≤ ‖B‖ + ‖A - B‖ := by simpa using norm_add_le B (A - B)
  nlinarith [norm_nonneg A, norm_nonneg B, norm_nonneg (A - B), sq_nonneg (‖B‖ - ‖A - B‖)]

/-- The short moment of all rows. -/
def auxMean_all {N : ℕ} [NeZero N] (R : ℝ) (S : Matrix (Site N) (Site N) ℂ) : ℝ :=
  ∑ x, shortSite R S x

/-- The full second moment. -/
def auxMean_full {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) : ℝ :=
  ∑ x, ∑ y, (Anderson2D.torusDist x y : ℝ) ^ 2 * ‖S y x‖ ^ 2

/-- The short moment of a matrix from the full moment of another one and their difference. -/
private theorem auxMean_allShort_le {N : ℕ} [NeZero N] (R : ℝ)
    (S S' : Matrix (Site N) (Site N) ℂ) :
    auxMean_all R S ≤ 2 * auxMean_full S' + 2 * R ^ 2 * ∑ x, ∑ y, ‖(S - S') x y‖ ^ 2 := by
  have h1 : auxMean_full S' = ∑ x, ∑ y, (Anderson2D.torusDist x y : ℝ) ^ 2 * ‖S' x y‖ ^ 2 := by
    unfold auxMean_full
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [show Anderson2D.torusDist y x = Anderson2D.torusDist x y from by
      simp only [Anderson2D.torusDist, Anderson2D.cyclicDist, min_comm]]
  rw [h1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  unfold auxMean_all shortSite
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  split_ifs with hd
  · have h2 := auxMean_sq_two (S x y) (S' x y)
    have h3 : 0 ≤ (Anderson2D.torusDist x y : ℝ) := Nat.cast_nonneg _
    rw [Matrix.sub_apply]
    calc _ ≤ (Anderson2D.torusDist x y : ℝ) ^ 2 *
      (2 * ‖S' x y‖ ^ 2 + 2 * ‖S x y - S' x y‖ ^ 2) := by
          gcongr
      _ = 2 * ((Anderson2D.torusDist x y : ℝ) ^ 2 * ‖S' x y‖ ^ 2) +
          2 * (Anderson2D.torusDist x y : ℝ) ^ 2 * ‖S x y - S' x y‖ ^ 2 := by ring
      _ ≤ _ := by gcongr
  · positivity

/-- The compression at the height `ξ` against the one of the current estimate. -/
private theorem auxMean_scat_both {N : ℕ} [NeZero N]
    {H : Matrix (Site N) (Site N) ℝ} (hH : H.transpose = H) {a : Site N → ℝ} (ha : ∀ x, 0 ≤ a x)
    (E : ℝ) {ξ δ η B y₀ : ℝ} (hξ : 0 ≤ ξ) (hδ : 0 < δ) (hη : 0 < η) (hy : 0 < y₀)
    (hy' : ∀ x, y₀ ≤ (ctRoot H a E δ η (-Complex.I) x).im)
    (hB : ∀ x, ‖ctRoot H a E δ η (-Complex.I) x‖ ≤ B) (hu : IsUnit (scatArg H a E 0).det) :
    ∑ x, ∑ y, ‖(scatMatrix H a E ξ - ctScat H a E δ η) x y‖ ^ 2 ≤
      (8 * ξ + 8 * ((η * y₀)⁻¹ * (η * B + δ) ^ 2)) * traceIm H a E := by
  have h1 := scat_height_le hH ha E hξ hu
  have h2 := scat_final_le hH ha E hδ hη hy hy' hB hu
  calc _ ≤ ∑ x, ∑ y, (2 * ‖(scatMatrix H a E ξ - scatMatrix H a E 0) x y‖ ^ 2 +
        2 * ‖(ctScat H a E δ η - scatMatrix H a E 0) x y‖ ^ 2) := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        have e1 : (scatMatrix H a E ξ - ctScat H a E δ η) x y =
            (scatMatrix H a E ξ - scatMatrix H a E 0) x y -
              (ctScat H a E δ η - scatMatrix H a E 0) x y := by
          simp only [Matrix.sub_apply]; ring
        rw [e1]
        set z := (scatMatrix H a E ξ - scatMatrix H a E 0) x y
        set z' := (ctScat H a E δ η - scatMatrix H a E 0) x y
        have h3 := norm_sub_le z z'
        nlinarith [norm_nonneg z, norm_nonneg z', norm_nonneg (z - z'), sq_nonneg (‖z‖ - ‖z'‖)]
    _ = 2 * (∑ x, ∑ y, ‖(scatMatrix H a E ξ - scatMatrix H a E 0) x y‖ ^ 2) +
        2 * ∑ x, ∑ y, ‖(ctScat H a E δ η - scatMatrix H a E 0) x y‖ ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by nlinarith

/-- The mass is nonnegative. -/
private theorem auxMean_traceIm_nonneg {N : ℕ} [NeZero N]
    {H : Matrix (Site N) (Site N) ℝ} (hH : H.transpose = H) {a : Site N → ℝ} (ha : ∀ x, 0 ≤ a x)
    (E : ℝ) (hu : IsUnit (scatArg H a E 0).det) : 0 ≤ traceIm H a E := by
  rw [traceIm_eq hH ha E hu]
  exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => mul_nonneg (ha y) (sq_nonneg _)

/-- The rows of the numbers in the short estimate. -/
private theorem auxMean_short_rows {h hg u T C' R ξ η env δ : ℝ} (hh : 0 < h)
    (hh7 : h⁻¹ ≤ Real.exp (7 * u))
    (h1 : h ≤ hg) (h2 : hg ≤ 2 * h) (hu : 100 ≤ u) (hT : 1000 * T ≤ u) (hT0 : 1000 ≤ T)
    (hC' : 0 ≤ C') (hG : 100 * C' * u ^ 4 ≤ Real.exp (T / 100))
    (hR : R = h⁻¹ * Real.exp (T / 4)) (hξ : ξ = h ^ 2 * Real.exp (-(3 / 4 * T)))
    (hη : η = 1 / u * (Real.exp (-T) * hg ^ 2)) (henv : env = Real.exp (2 * (1 / 100 * T)))
    (hδ : δ = Real.exp (-u ^ 2)) :
    2 * R ^ 2 * (8 * ξ + 8 * ((η * env⁻¹)⁻¹ * (η * env + δ) ^ 2)) * (C' * u ^ 3) ≤ 1 := by
  have hu0 : 0 < u := by linarith
  have hg0 : 0 < hg := hh.trans_le h1
  have henv0 : 0 < env := henv ▸ Real.exp_pos _
  have henv1 : 1 ≤ env := henv ▸ Real.one_le_exp (by linarith)
  have hη0 : 0 < η := by rw [hη]; positivity
  have hR2 : R ^ 2 = (h ^ 2)⁻¹ * Real.exp (T / 2) := by
    rw [hR, mul_pow, ← Real.exp_natCast_mul]; push_cast
    rw [show (2 : ℝ) * (T / 4) = T / 2 by ring]; field_simp
  have e1 : R ^ 2 * ξ = Real.exp (-(T / 4)) := by
    rw [hR2, hξ]
    calc _ = Real.exp (T / 2) * Real.exp (-(3 / 4 * T)) := by field_simp
      _ = _ := by rw [← Real.exp_add]; ring_nf
  have hδη : δ ≤ η := by
    have h3 : Real.exp (-(7 * u)) ≤ h := by
      rw [Real.exp_neg]; exact inv_le_of_inv_le₀ hh hh7
    calc δ ≤ Real.exp (-u) * (Real.exp (-T) * Real.exp (-(7 * u)) ^ 2) := by
          rw [hδ, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          push_cast; nlinarith
      _ ≤ 1 / u * (Real.exp (-T) * hg ^ 2) := by
          have h4 : Real.exp (-u) ≤ 1 / u := by
            rw [Real.exp_neg, one_div]
            exact inv_anti₀ hu0 (by linarith [Real.add_one_le_exp u])
          have h5 := h3.trans h1
          gcongr
      _ = η := hη.symm
  have e2 : (η * env⁻¹)⁻¹ * (η * env + δ) ^ 2 ≤ 4 * η * env ^ 3 := by
    calc _ ≤ (η * env⁻¹)⁻¹ * (η * env + η * env) ^ 2 := by
          have h3 : δ ≤ η * env := hδη.trans (le_mul_of_one_le_right hη0.le henv1)
          have h4 : 0 ≤ δ := hδ ▸ (Real.exp_pos _).le
          gcongr
      _ = _ := by field_simp; ring
  have e3 : R ^ 2 * η ≤ 4 * Real.exp (-(T / 2)) := by
    rw [hR2, hη]
    calc _ ≤ (h ^ 2)⁻¹ * Real.exp (T / 2) * (1 * (Real.exp (-T) * (2 * h) ^ 2)) := by
          gcongr; rw [div_le_one hu0]; linarith
      _ = 4 * (Real.exp (T / 2) * Real.exp (-T)) := by field_simp; ring
      _ = _ := by rw [← Real.exp_add]; ring_nf
  have e4 : env ^ 3 = Real.exp (6 / 100 * T) := by
    rw [henv, ← Real.exp_natCast_mul]; push_cast; ring_nf
  have e5 : R ^ 2 * (4 * η * env ^ 3) ≤ 16 * Real.exp (-(T / 4)) := by
    calc _ = 4 * (R ^ 2 * η) * env ^ 3 := by ring
      _ ≤ 4 * (4 * Real.exp (-(T / 2))) * env ^ 3 := by gcongr
      _ = 16 * Real.exp (-(T / 2) + 6 / 100 * T) := by rw [e4, Real.exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by norm_num)
  have e6 : u ^ 3 ≤ u ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  calc _ ≤ 2 * R ^ 2 * (8 * ξ + 8 * (4 * η * env ^ 3)) * (C' * u ^ 4) := by
        have h3 : 0 ≤ ξ := by rw [hξ]; positivity
        gcongr
    _ = (16 * (R ^ 2 * ξ) + 16 * (R ^ 2 * (4 * η * env ^ 3))) * (C' * u ^ 4) := by ring
    _ ≤ (16 * Real.exp (-(T / 4)) + 16 * (16 * Real.exp (-(T / 4)))) * (C' * u ^ 4) := by
        rw [e1]; gcongr
    _ = 2.72 * (Real.exp (-(T / 4)) * (100 * C' * u ^ 4)) := by ring
    _ ≤ 2.72 * (Real.exp (-(T / 4)) * Real.exp (T / 100)) := by gcongr
    _ = 2.72 * Real.exp (-(T / 4) + T / 100) := by rw [Real.exp_add]
    _ ≤ 2.72 * Real.exp (-2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by norm_num)
    _ ≤ 1 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
        linarith [Real.add_one_le_exp (2 : ℝ)]

/-- The weight of a state is the imaginary part of its field. -/
private theorem auxMean_im {L : ℕ} [NeZero L] (σ : RespData L) (x : Site L) :
    σ.y x = (σ.ν x).im := rfl

/-- The field at a node is the solution of the equation with the regularizer. -/
private theorem auxMean_node_root {L n : ℕ} [NeZero L] (E δ γ : ℝ) (g : GridNodes n)
    (k₀ k₁ : Fin (n + 1))
    (Φ : (Site L → ℝ) × (Site L → ℝ) → (Site L → ℝ) × (Site L → ℝ))
    (ω : GridSpace (Site L) n fun _ => Site L → ℝ) (k : ℕ) (x : Site L) :
    (ctNode 1 E δ γ g k₀ k₁ Φ ω k).ν x = ctRoot (torusHam L (ctHistPot 1 γ g k₀ k₁ Φ ω k))
      (ctHistStr 1 γ g k₀ k₁ Φ ω) E δ (remVar γ (gridTime g k)) (-Complex.I) x := by
  simp [ctNode, ctRegState]

/-- The second moment of the current is integrable on the grid. -/
private theorem auxMean_allFull_int {L n : ℕ} [NeZero L] {E δ η γ : ℝ} (hδ : 0 < δ)
    (hη : 0 ≤ η) (g : GridNodes n) (k₀ k₁ : Fin (n + 1))
    {Φ : (Site L → ℝ) × (Site L → ℝ) → (Site L → ℝ) × (Site L → ℝ)} (hΦ : Measurable Φ)
    (h0 : ∀ w x, 0 ≤ (Φ w).2 x) (P : ∀ _ : Fin (n + 1), Measure (Site L → ℝ))
    [∀ k, IsProbabilityMeasure (P k)] (k : ℕ) :
    Integrable (fun ω => auxMean_full (ctScat (torusHam L (ctHistPot 1 γ g k₀ k₁ Φ ω k))
      (ctHistStr 1 γ g k₀ k₁ Φ ω) E δ η)) (gridMeasure P) := by
  have : IsProbabilityMeasure (gridMeasure (ι := Site L) P) := by
    unfold gridMeasure stdGauss; infer_instance
  have hQ := auxMean_hist_meas γ g k₀ k₁ hΦ k
  have h1 := (ctRoot_aemeas E δ η hδ hη ((gridMeasure P).map fun ω =>
    (ctHistPot 1 γ g k₀ k₁ Φ ω k, ctHistStr 1 γ g k₀ k₁ Φ ω)) (by
      have hms : MeasurableSet {w : (Site L → ℝ) × (Site L → ℝ) | ∃ x, w.2 x < 0} := by
        have : {w : (Site L → ℝ) × (Site L → ℝ) | ∃ x, w.2 x < 0} = ⋃ x, {w | w.2 x < 0} := by
          ext; simp
        rw [this]
        exact MeasurableSet.iUnion fun x => measurableSet_lt
          ((measurable_pi_apply x).comp measurable_snd) measurable_const
      rw [Measure.map_apply hQ hms]
      convert measure_empty (μ := gridMeasure P)
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_exists,
        not_lt]
      exact h0 _)).2
  have h2 := h1.comp_measurable hQ
  have h3 : ∀ x y, AEStronglyMeasurable (fun ω => ctScat (torusHam L (ctHistPot 1 γ g k₀ k₁ Φ ω k))
      (ctHistStr 1 γ g k₀ k₁ Φ ω) E δ η x y) (gridMeasure P) := fun x y =>
    (show Continuous fun A : Matrix (Site L) (Site L) ℂ => A x y from
      (continuous_apply y).comp (continuous_apply x)).comp_aestronglyMeasurable h2
  refine integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ =>
    Integrable.const_mul ?_ _
  refine Integrable.of_bound ((h3 y x).norm.pow 2) 9 (ae_of_all _ fun ω => ?_)
  have h0' : ∀ x, 0 ≤ ctHistStr 1 γ g k₀ k₁ Φ ω x := fun x => h0 _ x
  have h4 := ctScat_row_le (combesThomas_torusHam_symm (ctHistPot 1 γ g k₀ k₁ Φ ω k)) h0' E hδ hη y
  have h5 : ‖(ctScat (torusHam L (ctHistPot 1 γ g k₀ k₁ Φ ω k)) (ctHistStr 1 γ g k₀ k₁ Φ ω) E δ η -
      1) y x‖ ^ 2 ≤ 4 := by
    refine (Finset.single_le_sum (f := fun x => ‖(ctScat (torusHam L (ctHistPot 1 γ g k₀ k₁ Φ ω k))
      (ctHistStr 1 γ g k₀ k₁ Φ ω) E δ η - 1) y x‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ x)).trans (h4.trans ?_)
    split_ifs <;> norm_num
  have h6 : ‖(1 : Matrix (Site L) (Site L) ℂ) y x‖ ≤ 1 := by
    rw [Matrix.one_apply]; split_ifs <;> simp
  rw [Real.norm_of_nonneg (by positivity)]
  set S := ctScat (torusHam L (ctHistPot 1 γ g k₀ k₁ Φ ω k)) (ctHistStr 1 γ g k₀ k₁ Φ ω) E δ η
  have h7 : ‖S y x‖ ≤ ‖(S - 1) y x‖ + ‖(1 : Matrix (Site L) (Site L) ℂ) y x‖ := by
    have := norm_add_le ((S - 1) y x) ((1 : Matrix (Site L) (Site L) ℂ) y x)
    rwa [Matrix.sub_apply, sub_add_cancel] at this
  have h8 : ‖(S - 1) y x‖ ≤ 2 := by nlinarith [norm_nonneg ((S - 1) y x)]
  nlinarith [norm_nonneg (S y x)]

/-- The short moment at the height `ξ`, less a multiple of the mass, cut at `B`; zero where the
resolvent at zero height does not exist. -/
def auxMean_cut {N : ℕ} [NeZero N] (E ξ R κ B : ℝ) : (Site N → ℝ) × (Site N → ℝ) → ℝ :=
  {w | IsUnit (scatArg (torusHam N w.1) w.2 E 0).det}.indicator fun w =>
    min (max (auxMean_all R (scatMatrix (torusHam N w.1) w.2 E ξ) -
      κ * traceIm (torusHam N w.1) w.2 E) 0) B

/-- The short moment of all rows is measurable in the potential and the strengths. -/
private theorem auxMean_allShort_meas {N : ℕ} [NeZero N] (E ξ R : ℝ) :
    Measurable fun w : (Site N → ℝ) × (Site N → ℝ) =>
      auxMean_all R (scatMatrix (torusHam N w.1) w.2 E ξ) :=
  Finset.measurable_sum _ fun x _ => auxMean_shortSite_meas R (scat_meas E ξ).2.1 x

/-- The mass is measurable in the potential and the strengths. -/
private theorem auxMean_trace_meas {N : ℕ} [NeZero N] (E : ℝ) :
    Measurable fun w : (Site N → ℝ) × (Site N → ℝ) => traceIm (torusHam N w.1) w.2 E :=
  Finset.measurable_sum _ fun x _ => Complex.measurable_im.comp ((scat_meas E 0).1 x x)

/-- The cut moment is measurable, nonnegative and at most `B`. -/
private theorem auxMean_cutShort_ok {N : ℕ} [NeZero N] (E ξ R κ : ℝ) {B : ℝ}
    (hB : 0 ≤ B) : Measurable (auxMean_cut (N := N) E ξ R κ B) ∧
      ∀ w, 0 ≤ auxMean_cut (N := N) E ξ R κ B w ∧ auxMean_cut (N := N) E ξ R κ B w ≤ B := by
  refine ⟨(((auxMean_allShort_meas E ξ R).sub
    ((auxMean_trace_meas E).const_mul κ)).max measurable_const).min
    measurable_const |>.indicator (scat_meas E 0).2.2, fun w => ?_⟩
  unfold auxMean_cut
  by_cases hw : w ∈ {w : (Site N → ℝ) × (Site N → ℝ) |
      IsUnit (scatArg (torusHam N w.1) w.2 E 0).det}
  · rw [Set.indicator_of_mem hw]
    exact ⟨le_min (le_max_right _ _) hB, min_le_right _ _⟩
  · rw [Set.indicator_of_notMem hw]; exact ⟨le_rfl, hB⟩

/-- On the event of the current estimate the cut moment is at most twice the full moment. -/
private theorem auxMean_cutShort_le {N : ℕ}
    [NeZero N] {V D : Site N → ℝ} (hD : ∀ x, 0 ≤ D x) {E ξ R B δ η y₀ b : ℝ}
    (hξ : 0 ≤ ξ) (hδ : 0 < δ) (hη : 0 < η) (hy : 0 < y₀)
    (hy' : ∀ x, y₀ ≤ (ctRoot (torusHam N V) D E δ η (-Complex.I) x).im)
    (hB : ∀ x, ‖ctRoot (torusHam N V) D E δ η (-Complex.I) x‖ ≤ b) :
    auxMean_cut E ξ R (2 * R ^ 2 * (8 * ξ + 8 * ((η * y₀)⁻¹ * (η * b + δ) ^ 2))) B (V, D) ≤
      2 * auxMean_full (ctScat (torusHam N V) D E δ η) := by
  have h0 : 0 ≤ auxMean_full (ctScat (torusHam N V) D E δ η) := by unfold auxMean_full; positivity
  unfold auxMean_cut
  by_cases hw : (V, D) ∈ {w : (Site N → ℝ) × (Site N → ℝ) |
      IsUnit (scatArg (torusHam N w.1) w.2 E 0).det}
  · rw [Set.indicator_of_mem hw]
    refine (min_le_left _ _).trans (max_le ?_ (by positivity))
    have h1 := auxMean_scat_both (combesThomas_torusHam_symm V) hD E hξ hδ hη hy hy' hB hw
    have h2 := auxMean_allShort_le R (scatMatrix (torusHam N V) D E ξ)
      (ctScat (torusHam N V) D E δ η)
    have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * R ^ 2 by positivity)
    linarith
  · rw [Set.indicator_of_notMem hw]; positivity

/-- The cut moment in the mean over the grid. -/
private theorem auxMean_cut_grid {L n : ℕ} [NeZero L] {γ : ℝ}
    (g : GridNodes n) (k₀ k₁ : Fin (n + 1))
    {Φ : (Site L → ℝ) × (Site L → ℝ) → (Site L → ℝ) × (Site L → ℝ)} (hΦ : Measurable Φ)
    (h0 : ∀ w x, 0 ≤ (Φ w).2 x) (Pr : ∀ _ : Fin (n + 1), Measure (Site L → ℝ))
    [∀ k, IsProbabilityMeasure (Pr k)] {𝒢 : Set (GridSpace (Site L) n fun _ => Site L → ℝ)}
    (h𝒢 : MeasurableSet 𝒢) {E ξ R B δ env A q : ℝ} (hB : 0 ≤ B) (hξ : 0 ≤ ξ)
    (hδ : 0 < δ) (hη : 0 < remVar γ (gridTime g n)) (henv : 0 < env) (hq : 0 ≤ q)
    (h1 : gridMeasure Pr 𝒢ᶜ ≤ ENNReal.ofReal q)
    (h2 : ∀ ω ∈ 𝒢, ∀ x, 0 < (ctNode 1 E δ γ g k₀ k₁ Φ ω n).y x ∧
      ‖(ctNode 1 E δ γ g k₀ k₁ Φ ω n).ν x‖ + 1 / (ctNode 1 E δ γ g k₀ k₁ Φ ω n).y x ≤ env)
    (h3 : ∫ ω in 𝒢, auxMean_full (ctScat (torusHam L (ctHistPot 1 γ g k₀ k₁ Φ ω n))
      (ctHistStr 1 γ g k₀ k₁ Φ ω) E δ (remVar γ (gridTime g n))) ∂gridMeasure Pr ≤ A) :
    ∫ ω, auxMean_cut E ξ R (2 * R ^ 2 * (8 * ξ + 8 * ((remVar γ (gridTime g n) * env⁻¹)⁻¹ *
      (remVar γ (gridTime g n) * env + δ) ^ 2))) B
      (ctHistPot 1 γ g k₀ k₁ Φ ω n, ctHistStr 1 γ g k₀ k₁ Φ ω) ∂gridMeasure Pr ≤
        2 * A + B * q := by
  have : IsProbabilityMeasure (gridMeasure (ι := Site L) Pr) := by
    unfold gridMeasure stdGauss; infer_instance
  set η := remVar γ (gridTime g n) with hηd
  set κ := 2 * R ^ 2 * (8 * ξ + 8 * ((η * env⁻¹)⁻¹ * (η * env + δ) ^ 2))
  have hQm := auxMean_hist_meas γ g k₀ k₁ hΦ n
  obtain ⟨hGm, hG0⟩ := auxMean_cutShort_ok (N := L) E ξ R κ hB
  have hGi : Integrable (fun ω => auxMean_cut E ξ R κ B
      (ctHistPot 1 γ g k₀ k₁ Φ ω n, ctHistStr 1 γ g k₀ k₁ Φ ω)) (gridMeasure Pr) :=
    auxMean_int_of_bdd (hGm.comp hQm) fun ω => hG0 _
  have hFi := auxMean_allFull_int (E := E) (γ := γ) hδ hη.le g k₀ k₁ hΦ h0 Pr n
  rw [← integral_add_compl h𝒢 hGi]
  refine add_le_add ?_ ?_
  · calc _ ≤ ∫ ω in 𝒢, 2 * auxMean_full (ctScat (torusHam L (ctHistPot 1 γ g k₀ k₁ Φ ω n))
          (ctHistStr 1 γ g k₀ k₁ Φ ω) E δ η) ∂gridMeasure Pr := by
          refine setIntegral_mono_on hGi.integrableOn (hFi.const_mul 2).integrableOn h𝒢
            fun ω hω => ?_
          have h0' : ∀ x, 0 ≤ ctHistStr 1 γ g k₀ k₁ Φ ω x := fun x => h0 _ x
          refine auxMean_cutShort_le h0' hξ hδ hη (inv_pos.2 henv) (fun x => ?_) fun x => ?_
          · have h4 := h2 ω hω x
            have h5 := auxMean_node_root E δ γ g k₀ k₁ Φ ω n x
            rw [← hηd] at h5
            rw [← h5]
            rw [← auxMean_im]
            refine inv_le_of_inv_le₀ h4.1 ?_
            have h6 := norm_nonneg ((ctNode 1 E δ γ g k₀ k₁ Φ ω n).ν x)
            have h7 := h4.2
            rw [one_div] at h7
            linarith
          · have h4 := h2 ω hω x
            have h5 := auxMean_node_root E δ γ g k₀ k₁ Φ ω n x
            rw [← hηd] at h5
            rw [← h5]
            have h6 : 0 < 1 / (ctNode 1 E δ γ g k₀ k₁ Φ ω n).y x := one_div_pos.2 h4.1
            linarith [h4.2]
      _ = 2 * _ := integral_const_mul _ _
      _ ≤ _ := by gcongr
  · calc _ ≤ ∫ _ in 𝒢ᶜ, B ∂gridMeasure Pr :=
          setIntegral_mono hGi.integrableOn (integrable_const _).integrableOn fun ω => (hG0 _).2
      _ = B * (gridMeasure Pr).real 𝒢ᶜ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ _ := by gcongr; exact ENNReal.toReal_le_of_le_ofReal hq h1

set_option maxHeartbeats 1000000 in
-- one proof joins the guard, the cut and the mean over the tiles
/-- The mean of one tile from the cut moment under the tile law and the mass on the guard. -/
private theorem auxMean_cut_tile
    {P a : ℕ} [NeZero P] [NeZero a] {s : TileScale} {t : Tile P 1} {ν : Measure ℝ}
    (ht : t.IsTileLaw s) (hp' : s.p' = 0) (hp : 0 ≤ s.p) (hσ : 0 ≤ s.σ')
    (hν : IsProbabilityMeasure ν) (hRν : ∀ᵐ y ∂ν, |y| ≤ s.R) {W : Set (Site a → t.Sample)}
    (hW : MeasurableSet W) {R ξ κ A q : ℝ} (hξ : 0 ≤ ξ) (hκ : 0 ≤ κ) (hA : 0 ≤ A)
    (hq : 0 ≤ q) (hW1 : startLaw s t ν a Wᶜ ≤ ENNReal.ofReal q)
    (hW2 : ∫⁻ w in W, ENNReal.ofReal (traceIm (startHam s t a w)
      (atCentres P 1 a (startStr s w)) s.E) ∂startLaw s t ν a ≤ ENNReal.ofReal A) (c : Site a) :
    (P : ℝ) ^ 2 * (a : ℝ) ^ 2 * ∫ w, tileShort R (heightSites s t a ξ w) c ∂startLaw s t ν a ≤
      ∫ w, auxMean_cut s.E ξ R κ (4 * R ^ 2 * (a : ℝ) ^ 2)
        (gluePot P 1 a s.M (fun c => (w c).2.2), atCentres P 1 a (startStr s w))
          ∂startLaw s t ν a + κ * A + 4 * R ^ 2 * (a : ℝ) ^ 2 * q := by
  have hpr : IsProbabilityMeasure (t.law s ν) := t.law_isProbability ht hν hRν
  have : IsProbabilityMeasure (startLaw s t ν a) := by unfold startLaw; infer_instance
  have hP0 : (0 : ℝ) < P := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne P)
  set μ := startLaw s t ν a
  set B := 4 * R ^ 2 * (a : ℝ) ^ 2 with hB
  have hB0 : 0 ≤ B := by positivity
  let S : (Site a → t.Sample) → (Site (P * a * 1) → ℝ) × (Site (P * a * 1) → ℝ) := fun w =>
    (gluePot P 1 a s.M (fun c => (w c).2.2), atCentres P 1 a (startStr s w))
  have hSm : Measurable S := auxMean_start_pair_meas s t
  let X : (Site a → t.Sample) → ℝ := fun w => traceIm (startHam s t a w)
    (atCentres P 1 a (startStr s w)) s.E
  have hXm : Measurable X := by
    have h := (auxMean_trace_meas (N := P * a * 1) s.E).comp hSm
    exact h
  let f : (Site a → t.Sample) → ℝ := fun w => auxMean_all R (heightSites s t a ξ w)
  have hfm : Measurable f := by
    have h := (auxMean_allShort_meas (N := P * a * 1) s.E ξ R).comp hSm
    exact h
  obtain ⟨hGm, hG0⟩ := auxMean_cutShort_ok (N := P * a * 1) s.E ξ R κ hB0
  have hdet : ∀ᵐ w ∂μ, IsUnit (scatArg (startHam s t a w) (atCentres P 1 a (startStr s w)) s.E
      0).det := start_det_ae ht hp' hν hRν
  have hX0 : ∀ᵐ w ∂μ, 0 ≤ X w := hdet.mono fun w hw =>
    auxMean_traceIm_nonneg (combesThomas_torusHam_symm _)
      (auxMean_atCentres_nonneg fun c => auxMean_startStr_nonneg hp hσ w c) s.E hw
  have hXi : IntegrableOn X W μ := by
    refine ⟨hXm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_restrict_of_ae hX0)]
    exact hW2.trans_lt ENNReal.ofReal_lt_top
  have hXI : ∫ w in W, X w ∂μ ≤ A := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae hX0) hXm.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hA hW2
  have hf1 : ∀ w, f w = (P : ℝ) ^ 2 * ∑ c, tileShort R (heightSites s t a ξ w) c := by
    intro w
    simp only [f, auxMean_all]
    rw [← Finset.sum_fiberwise Finset.univ (tileOf P 1 a), Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    unfold tileShort; field_simp
  have hts := fun w c => auxMean_tileShort_le hp hσ t R hξ w (c : Site a)
  have hf1B : ∀ w, 0 ≤ f w ∧ f w ≤ B := fun w => by
    rw [hf1]
    refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun c _ => (hts w c).1), ?_⟩
    calc _ ≤ (P : ℝ) ^ 2 * ∑ _c : Site a, 4 * (((P : ℝ) ^ 2)⁻¹ * R ^ 2) := by
          gcongr with c _; exact (hts w c).2
      _ = B := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, auxMean_card_site, hB]; field_simp
  have hfi : Integrable f μ := auxMean_int_of_bdd hfm hf1B
  let G : (Site a → t.Sample) → ℝ := fun w => auxMean_cut s.E ξ R κ B (S w)
  have hGi : Integrable G μ := auxMean_int_of_bdd (hGm.comp hSm) fun w => hG0 _
  have hpt : ∀ᵐ w ∂μ, f w ≤ G w + W.indicator (fun w => κ * X w) w +
      Wᶜ.indicator (fun _ => B) w := by
    filter_upwards [hdet, hX0] with w hw hx
    have h1 := hf1B w
    have h2 : 0 ≤ G w := (hG0 (S w)).1
    by_cases hwW : w ∈ W
    · rw [Set.indicator_of_mem hwW, Set.indicator_of_notMem (by simpa using hwW), add_zero]
      have h3 : G w = min (max (f w - κ * X w) 0) B := Set.indicator_of_mem
        (show S w ∈ {w : (Site (P * a * 1) → ℝ) × (Site (P * a * 1) → ℝ) |
          IsUnit (scatArg (torusHam (P * a * 1) w.1) w.2 s.E 0).det} from hw) _
      rw [h3]
      have h4 : f w - κ * X w ≤ min (max (f w - κ * X w) 0) B :=
        le_min (le_max_left _ _) (by linarith [mul_nonneg hκ hx])
      linarith
    · rw [Set.indicator_of_notMem hwW, Set.indicator_of_mem (by simpa using hwW)]; linarith
  have i1 : Integrable (W.indicator fun w => κ * X w) μ :=
    (integrable_indicator_iff hW).2 (hXi.const_mul κ)
  have i2 : Integrable (Wᶜ.indicator fun _ => B) μ := (integrable_const _).indicator hW.compl
  have h5 := integral_mono_ae hfi ((hGi.add i1).add i2) hpt
  have h6 : ∫ w, (G w + W.indicator (fun w => κ * X w) w + Wᶜ.indicator (fun _ => B) w) ∂μ =
      ∫ w, G w ∂μ + κ * ∫ w in W, X w ∂μ + μ.real Wᶜ * B := by
    have e1 := integral_add (hGi.add i1) i2
    have e2 := integral_add hGi i1
    simp only [Pi.add_apply] at e1 e2
    rw [e1, e2, integral_indicator hW, integral_const_mul, integral_indicator_const _ hW.compl,
      smul_eq_mul]
  have g5 : ∫ w, f w ∂μ = (P : ℝ) ^ 2 * (a : ℝ) ^ 2 *
      ∫ w, tileShort R (heightSites s t a ξ w) c ∂μ := by
    have hi : ∀ c, Integrable (fun w => tileShort R (heightSites s t a ξ w) c) μ := fun c =>
      auxMean_int_of_bdd (auxMean_tileShort_meas R
        (auxMean_heightSites_meas s _ ξ) c) fun w => hts w c
    simp_rw [hf1]
    rw [integral_const_mul, integral_finsetSum _ fun c _ => hi c, mul_assoc]
    refine congrArg (fun z => (P : ℝ) ^ 2 * z) ?_
    rw [Finset.sum_congr rfl fun c' _ => (auxMean_tileShort_shift s t ν hpr R ξ c').trans
      (auxMean_tileShort_shift s t ν hpr R ξ c).symm, Finset.sum_const,
      nsmul_eq_mul, Finset.card_univ, auxMean_card_site]
  rw [← g5]
  refine h5.trans (h6.le.trans ?_)
  have h7 : μ.real Wᶜ ≤ q := ENNReal.toReal_le_of_le_ofReal hq hW1
  rw [mul_comm _ B]
  gcongr

/-! ### The estimate -/

set_option maxHeartbeats 1000000 in
-- the proof joins all lemmas of the short estimate at one point
/-- §53.3, the unrestricted short estimate at the height `a` for the central tile
of the auxiliary square: the mean of `Y` is at most `Cu`, with `C` before all constants of the tile
and before the central shift law. -/
theorem aux_short_mean (hE : EdgeListsStmt) : ∃ d₀ C : ℝ, 0 < d₀ ∧ 0 < C ∧
    ∀ C₁ η CΘ C₀ : ℝ, 0 < C₁ → 0 < η → η ≤ 1 / 2 → ∃ u₀ : ℝ,
    ∀ (M E a₀ Bch D' a' c Cn W : ℝ) (P : ℕ) [NeZero P] (p : PinTile P 1) (ν : Measure ℝ),
      1 < M → 4 - d₀ ≤ E → 7 / 2 ≤ E → E ≤ 4 → u₀ ≤ edgeU M E → IsPitch M P →
      let s := edgeTile M E η a₀ Bch CΘ C₀
      IsPinned s D' a' c C₁ Cn W p → IsCentralShift 3 (edgeU M E ^ (-C₀)) s.p s.R ν →
        ∫ w, tileShort (shortRad M E)
          (heightSites s p.toTile (auxCount M E P) (topHeight M E) w) (midTile (auxCount M E P))
            ∂startLaw s p.toTile ν (auxCount M E P) ≤ C * edgeU M E := by
  obtain ⟨d₀, C, hd₀, hC, H1⟩ := current_short hE
  obtain ⟨ε, hε, H1⟩ := H1 (1 / 100) (by norm_num) (by norm_num)
  obtain ⟨C', hC', H4⟩ := tile_mass
  refine ⟨d₀, 2 * C + 2, hd₀, by positivity, ?_⟩
  intro C₁ η CΘ C₀ hC₁ hη hη'
  obtain ⟨u₁, H15⟩ := pinned_realization C₁ 1024 η CΘ C₀ hC₁ (by norm_num) hη
  obtain ⟨u₂, H3⟩ := markMap_ok η hη'
  obtain ⟨u₃, H4⟩ := H4 8
  obtain ⟨u₄, H5⟩ := aux_scales ε hε
  obtain ⟨u₅, hu₅, H6⟩ := pitch_rows
  obtain ⟨u₆, hu₆, H7⟩ := auxMean_poly_rows (100 * C')
  refine ⟨max (max (max u₁ u₂) (max u₃ u₄)) (max u₅ u₆), ?_⟩
  intro M E a₀ Bch D' a' c Cn W P _ p ν hM hE hE7 hE4 hu hP s hp hν
  simp only [max_le_iff] at hu
  obtain ⟨⟨⟨hu1, hu2⟩, hu3, hu4⟩, hu5, hu6⟩ := hu
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := H6 M E P hM hE7 hE4 hu5 hP
  obtain ⟨c1, c2, c3, c4⟩ := H7 _ hu6
  obtain ⟨x1, x5, x6, ⟨x2, x3⟩, x7, x8⟩ := H5 M E P hM hE7 hE4 hu4 hP
  have hu100 : 100 ≤ edgeU M E := hu₆.trans hu6
  obtain ⟨mark, move, hreal⟩ := H15 M E a₀ Bch D' a' c Cn W P p hM (by linarith) hE4 hu1 hp ν hν
  have hΦ := H3 M E P (auxCount M E P) mark move hM hE7 hE4 hu2 hP hreal.meas_mark
    hreal.meas_move hreal.small
  have hEE : 4 - (4 - E) = E := by ring
  obtain ⟨n, g, k₀, k₁, Pr, hPr, 𝒢, hg, h𝒢, h𝒢1, hroot, hcur⟩ := H1 (P * auxCount M E P * 1)
    (edgeU M E) M (4 - E) (gridMesh M E) (by rw [hEE]; exact x5) x6 (by linarith) _ hΦ
  simp only [hEE] at hroot hcur
  have hpt : p.toTile.IsTileLaw s := hp.tile
  have := hν.prob
  have hsp : 0 ≤ s.p := (Real.exp_pos _).le
  have hp0 : s.p' = 0 := by simp only [s, edgeTile]
  have hP0 : (0 : ℝ) < P := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne P)
  have ha0 : (0 : ℝ) < auxCount M E P := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (auxCount M E P))
  have hsq : 1 ≤ Real.sqrt (edgeU M E) := Real.one_le_sqrt.2 (by linarith)
  have hhP : 1 ≤ edgeMesh M E * P := by linarith
  have hR0 : 0 < shortRad M E := by unfold shortRad; positivity
  have hξ : 0 ≤ topHeight M E := by unfold topHeight; positivity
  have hg0 : 0 < gridMesh M E := r3.trans_le x7
  have hηe : remVar (1 / edgeU M E) (gridTime g n) =
      1 / edgeU M E * (Real.exp (-upT (edgeU M E)) * gridMesh M E ^ 2) := by
    have h1 := hg.last
    unfold physTime at h1
    have h2 : gridTime g n = upT (edgeU M E) - 2 * Real.log (gridMesh M E) := by linarith
    rw [h2]; unfold remVar
    refine congrArg (fun z => 1 / edgeU M E * z) ?_
    rw [show -(upT (edgeU M E) - 2 * Real.log (gridMesh M E)) =
      -upT (edgeU M E) + (Real.log (gridMesh M E) + Real.log (gridMesh M E)) by ring, Real.exp_add,
      Real.exp_add, Real.exp_log hg0]; ring
  have hη0 : 0 < remVar (1 / edgeU M E) (gridTime g n) := by rw [hηe]; positivity
  have hB0 : 0 ≤ 4 * shortRad M E ^ 2 * (auxCount M E P : ℝ) ^ 2 := by positivity
  have hκ1 := auxMean_short_rows r3 r5 x7 x8 hu100 c2 c3 hC'.le c1 rfl rfl hηe rfl
    (show regEps (edgeU M E) = _ from rfl)
  have g2 := auxMean_cut_grid g k₀ k₁ hΦ.meas (fun w x => (hΦ.point w x).1) Pr h𝒢 (E := E)
    (R := shortRad M E) hB0 hξ (Real.exp_pos _) hη0 (Real.exp_pos _) (Real.exp_pos _).le
    h𝒢1 hroot hcur
  -- the tile law
  have haT : ((auxCount M E P : ℕ) : ℝ) ^ 2 ≤ Real.exp (12 * upT (edgeU M E)) := by
    have h1 : ((auxCount M E P : ℕ) : ℝ) ≤
        Real.exp (upT (edgeU M E)) * Real.exp (5 * upT (edgeU M E)) := by
      calc ((auxCount M E P : ℕ) : ℝ) ≤ (auxCount M E P : ℕ) * (edgeMesh M E * P) :=
            le_mul_of_one_le_right ha0.le hhP
        _ = edgeMesh M E * ((P * auxCount M E P : ℕ) : ℝ) := by push_cast; ring
        _ ≤ 2 * Real.exp (5 * upT (edgeU M E)) := x3
        _ ≤ _ := by gcongr; exact auxMean_linear_exp _ (by linarith) (by linarith)
    calc ((auxCount M E P : ℕ) : ℝ) ^ 2 ≤
          (Real.exp (upT (edgeU M E)) * Real.exp (5 * upT (edgeU M E))) ^ 2 := by gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_natCast_mul]; push_cast; ring_nf
  have hPa0 : (0 : ℝ) < ((P * auxCount M E P : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (P * auxCount M E P))
  have hloga : Real.log ((P * auxCount M E P : ℕ) : ℝ) ≤ 8 * edgeU M E := by
    have h1 : ((P * auxCount M E P : ℕ) : ℝ) ≤ Real.exp (7 * edgeU M E) *
        (Real.exp (upT (edgeU M E)) * Real.exp (5 * upT (edgeU M E))) := by
      calc ((P * auxCount M E P : ℕ) : ℝ) = (edgeMesh M E)⁻¹ *
            (edgeMesh M E * ((P * auxCount M E P : ℕ) : ℝ)) := by field_simp
        _ ≤ _ := by
            refine mul_le_mul r5 (x3.trans ?_) (by positivity) (Real.exp_pos _).le
            gcongr; exact auxMean_linear_exp _ (by linarith) (by linarith)
    have h2 := Real.log_le_log hPa0 h1
    rw [← Real.exp_add, ← Real.exp_add, Real.log_exp] at h2; linarith
  obtain ⟨W', hW', hW'1, -, hW'3⟩ := H4 M E η a₀ Bch CΘ C₀ P (auxCount M E P) p.toTile ν hM hE7 hE4
    hu3 hP hpt hν.prob hν.support hloga
  have hu3' : (edgeU M E : ℝ) ^ (3 : ℝ) = edgeU M E ^ 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hu3'] at hW'3
  set env := Real.exp (2 * (1 / 100 * upT (edgeU M E))) with henv
  set ηf := remVar (1 / edgeU M E) (gridTime g n) with hηf
  set κ := 2 * shortRad M E ^ 2 * (8 * topHeight M E + 8 * ((ηf * env⁻¹)⁻¹ *
    (ηf * env + regEps (edgeU M E)) ^ 2)) with hκ
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  obtain ⟨hGm, hG0⟩ := auxMean_cutShort_ok (N := P * auxCount M E P * 1) E (topHeight M E)
    (shortRad M E) κ hB0
  have g3 := aux_law hM hu100 hpt hν.prob hν.support haT hreal hg hGm hG0
  have g4 := auxMean_cut_tile hpt hp0 hsp le_rfl hν.prob hν.support hW'
    (R := shortRad M E) hξ hκ0
    (by positivity) (Real.exp_pos _).le hW'1 hW'3 (midTile (auxCount M E P))
  have comb : ∀ {x y z k b e q A : ℝ}, x ≤ y + k + b → -q ≤ z - y → z ≤ A + e →
      x ≤ A + e + q + k + b := by intros; linarith
  have g6 := comb g4 (abs_le.1 g3).1 g2
  clear g4 g3 g2
  set u := edgeU M E with hudef
  set T := upT u with hT
  set a := auxCount M E P with ha
  set R := shortRad M E with hRdef
  set B := 4 * R ^ 2 * (a : ℝ) ^ 2 with hB
  have hV : (0 : ℝ) < (P : ℝ) ^ 2 * (a : ℝ) ^ 2 := by positivity
  refine le_of_mul_le_mul_left ?_ hV
  have hLL : ((P * a * 1 : ℕ) : ℝ) ^ 2 = (P : ℝ) ^ 2 * (a : ℝ) ^ 2 := by push_cast; ring
  have hLL' : ((P * a : ℕ) : ℝ) ^ 2 = (P : ℝ) ^ 2 * (a : ℝ) ^ 2 := by push_cast; ring
  have hR1 : R ^ 2 ≤ (P : ℝ) ^ 2 * Real.exp (T / 2) := by
    have h1 : R ^ 2 = ((edgeMesh M E ^ 2)⁻¹) * Real.exp (T / 2) := by
      rw [hRdef]; unfold shortRad
      rw [mul_pow, ← Real.exp_natCast_mul]; push_cast
      rw [show (2 : ℝ) * (T / 4) = T / 2 by ring]; field_simp
    rw [h1]; gcongr
    rw [inv_le_iff_one_le_mul₀ (by positivity), ← mul_pow, mul_comm]
    exact one_le_pow₀ hhP
  have hBe : B * (3 * Real.exp (-(16 * T))) ≤ (P : ℝ) ^ 2 * (a : ℝ) ^ 2 * 1 := by
    calc _ = 12 * Real.exp (-(16 * T)) * R ^ 2 * (a : ℝ) ^ 2 := by rw [hB]; ring
      _ ≤ 12 * Real.exp (-(16 * T)) * ((P : ℝ) ^ 2 * Real.exp (T / 2)) * (a : ℝ) ^ 2 := by gcongr
      _ = (P : ℝ) ^ 2 * (a : ℝ) ^ 2 * (12 * Real.exp (-(16 * T) + T / 2)) := by
          rw [Real.exp_add]; ring
      _ ≤ _ := by
          gcongr
          calc 12 * Real.exp (-(16 * T) + T / 2) ≤ 12 * Real.exp (-12) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by norm_num)
            _ ≤ 1 := by
                rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
                linarith [Real.add_one_le_exp (12 : ℝ)]
  have e16 : Real.exp (-(20 * T)) ≤ Real.exp (-(16 * T)) := Real.exp_le_exp.2 (by linarith)
  have e17 : Real.exp (-(32 * T)) ≤ Real.exp (-(16 * T)) := Real.exp_le_exp.2 (by linarith)
  have hκ2 : κ * (C' * u ^ 3) ≤ 1 := hκ1
  have h1 : κ * (C' * u ^ 3 * ((P * a : ℕ) : ℝ) ^ 2) ≤ (P : ℝ) ^ 2 * (a : ℝ) ^ 2 * 1 := by
    rw [hLL']
    calc _ = (P : ℝ) ^ 2 * (a : ℝ) ^ 2 * (κ * (C' * u ^ 3)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hκ2 hV.le
  have h2 := mul_le_mul_of_nonneg_left e16 hB0
  have h3 := mul_le_mul_of_nonneg_left e17 hB0
  have h4 : (P : ℝ) ^ 2 * (a : ℝ) ^ 2 * 1 ≤ (P : ℝ) ^ 2 * (a : ℝ) ^ 2 * u := by
    gcongr; linarith
  rw [hLL] at g6
  refine (g6.trans ?_ : _ ≤ 2 * (C * (u * ((P : ℝ) ^ 2 * (a : ℝ) ^ 2))) +
    (P : ℝ) ^ 2 * (a : ℝ) ^ 2 * u + (P : ℝ) ^ 2 * (a : ℝ) ^ 2 * u).trans (le_of_eq (by ring))
  linarith

end AndersonEdge.Incoming
