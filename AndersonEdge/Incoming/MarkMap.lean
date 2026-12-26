module

public import AndersonEdge.Incoming.Scales
public import AndersonEdge.Common.MarkRun
public import AndersonEdge.Exposure.Main
public import AndersonEdge.Removal.Experiment
public import Anderson2D.Native.History
public import AndersonEdge.Removal.MaskedPass

/-!
# The marks on the auxiliary square

§53.1, first item: the flag and the correction of each tile at the time `i` as a
function of the native potential at `i` and of one coin per tile.
-/

@[expose] public section

open MeasureTheory AndersonEdge.Exposure AndersonEdge.Chart
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Native Anderson2D.Spatial

noncomputable section

namespace AndersonEdge.Incoming

/-- What §53.2 uses of the map from the native potential at `i` and the coins to
the correction `Δ` and the strengths `D`: it is measurable, `Δ` has counting second norm at most
`he^{−3P/2}` on every tile, `0 ≤ D ≤ e^{−P}`, and the marked points are at scaled distance more
than one. -/
structure MarkOK {L : ℕ} [NeZero L] (h P : ℝ)
    (Φ : (Site L → ℝ) × (Site L → ℝ) → (Site L → ℝ) × (Site L → ℝ)) : Prop where
  /-- The map is measurable. -/
  meas : Measurable Φ
  /-- The correction on the tiles. -/
  corr : ∃ (κp : ℝ) (cg : CellGrid L), cg.Comparable 4 κp (1 / h) ∧ ∀ w I,
    Real.sqrt (∑ x with cg.cell x = I, (Φ w).1 x ^ 2) ≤ h * Real.exp (-(3 / 2 * P))
  /-- The strengths. -/
  point : ∀ w x, 0 ≤ (Φ w).2 x ∧ (Φ w).2 x ≤ Real.exp (-P)
  /-- The points are apart. -/
  apart : ∀ w x y, (Φ w).2 x ≠ 0 → (Φ w).2 y ≠ 0 → h * torusDist x y ≤ 1 → x = y

/-- The site of the auxiliary square at the position `i` of the tile `c`. -/
def markTileSite (P a : ℕ) (c : Site a) (i : Fin (P * 1) × Fin (P * 1)) : Site (P * a * 1) :=
  ((c.1.val * (P * 1) + i.1.val : ℕ), (c.2.val * (P * 1) + i.2.val : ℕ))

/-- The normalized native observation of a tile at the time `i`: `√M e^{s}` times the potential,
where `e^{−2s} = (1 − e^{−i})/(1 − e^{−T})`. -/
def tileObs (P a : ℕ) (M u : ℝ) (Z : Site (P * a * 1) → ℝ) (c : Site a) : TileField (P * 1) :=
  fun i => Real.sqrt M * Real.exp (expS u) * Z (markTileSite P a c i)

/-- The coin of a tile: the uniform variable on `[−1/2, 1/2]` at its centre, moved to `[0, 1]`. -/
def tileCoin (P a : ℕ) (U : Site (P * a * 1) → ℝ) (c : Site a) : ℝ :=
  U (centreSite P 1 a c) + 1 / 2

/-- The correction and the strengths on the auxiliary square, §53.1: tile by
tile, the flag `mark` and the changed field `move` of the realization of §46.1 [sub:exposure-1] at
the native observation, in physical units. -/
def markMap (P a : ℕ) [NeZero P] (M u p : ℝ) (mark : TileField (P * 1) × ℝ → Bool)
    (move : TileField (P * 1) → TileField (P * 1))
    (w : (Site (P * a * 1) → ℝ) × (Site (P * a * 1) → ℝ)) :
    (Site (P * a * 1) → ℝ) × (Site (P * a * 1) → ℝ) :=
  (fun x => (Real.sqrt M * Real.exp (expS u))⁻¹ *
      (move (tileObs P a M u w.1 (tileOf P 1 a x)) (tilePos P 1 a x) -
        tileObs P a M u w.1 (tileOf P 1 a x) (tilePos P 1 a x)),
    atCentres P 1 a fun c => if mark (tileObs P a M u w.1 c, tileCoin P a w.2 c) then p else 0)

/-! ### The tiles of the auxiliary square -/

/-- A sum over the sites of one tile is a sum over the positions in the tile. -/
private theorem markMap_sum {P a : ℕ} [NeZero P] [NeZero a] (c : Site a)
    (S : Finset (Site (P * a * 1))) (hS : ∀ x, x ∈ S ↔ tileOf P 1 a x = c)
    (f : Site a → Fin (P * 1) × Fin (P * 1) → ℝ) :
    ∑ x ∈ S, f (tileOf P 1 a x) (tilePos P 1 a x) = ∑ i, f c i := by
  refine Finset.sum_bij' (fun x _ => tilePos P 1 a x) (fun i _ => markTileSite P a c i)
    (fun _ _ => Finset.mem_univ _) (fun i _ => (hS _).2 (masked_tileOf_site c i))
    (fun x hx => ?_) (fun i _ => masked_tilePos_site c i) (fun x hx => ?_)
  · rw [← (hS x).1 hx]
    exact masked_site_tile x
  · rw [(hS x).1 hx]

/-- The intervals `⌊t/P_*⌋` of one coordinate of the auxiliary square are arcs of length `P_*`. -/
private theorem markMap_arc {P a : ℕ} [NeZero P] [NeZero a] {κm κp ℓ : ℝ} (h1 : κm * ℓ ≤ P)
    (h2 : (P : ℝ) ≤ κp * ℓ) (cz : ZMod (P * a * 1) → Fin a)
    (hcz : ∀ t, (cz t).val = t.val / (P * 1)) : ArcComparable cz κm κp ℓ := by
  intro i
  have hP : 0 < P * 1 := by
    rw [mul_one]
    exact Nat.pos_of_neZero P
  have hend : i.val * (P * 1) + P * 1 ≤ P * a * 1 :=
    calc i.val * (P * 1) + P * 1 = (i.val + 1) * (P * 1) := by ring
      _ ≤ a * (P * 1) := Nat.mul_le_mul_right _ i.isLt
      _ = P * a * 1 := by ring
  have hst : ((i.val * (P * 1) : ℕ) : ZMod (P * a * 1)).val = i.val * (P * 1) :=
    ZMod.val_natCast_of_lt (by omega)
  refine ⟨((i.val * (P * 1) : ℕ) : ZMod (P * a * 1)), P * 1, hP, by omega, fun t => ?_,
    Or.inl (by rwa [mul_one]), by rwa [mul_one]⟩
  rw [Fin.ext_iff, hcz]
  constructor
  · intro h
    have h3 : i.val * (P * 1) ≤ t.val := by
      rw [← h]
      exact Nat.div_mul_le_self _ _
    have h4 : t.val < i.val * (P * 1) + P * 1 := by
      rw [← h]
      exact Nat.lt_div_mul_add hP
    rw [ZMod.val_sub (hst.le.trans h3), hst]
    omega
  · intro h
    have h3 := ZMod.val_add (t - ((i.val * (P * 1) : ℕ) : ZMod (P * a * 1)))
      ((i.val * (P * 1) : ℕ) : ZMod (P * a * 1))
    rw [sub_add_cancel, hst, Nat.mod_eq_of_lt (by omega)] at h3
    exact Nat.div_eq_of_lt_le (by omega) (by rw [add_mul, one_mul]; omega)

/-- Two different residues modulo `L` which agree modulo a divisor `m` of `L` are at cyclic
distance at least `m`. -/
private theorem markMap_cyclic {m L : ℕ} [NeZero L] (hm : m ∣ L) {x y : ZMod L}
    (h : x.val % m = y.val % m) (hxy : x ≠ y) : m ≤ cyclicDist x y := by
  have key : ∀ x y : ZMod L, x.val % m = y.val % m → x ≠ y → m ≤ (x - y).val := by
    intro x y h hxy
    refine Nat.le_of_dvd (Nat.pos_of_ne_zero fun h0 => hxy ?_) ?_
    · exact sub_eq_zero.1 ((ZMod.val_eq_zero _).1 h0)
    · have h1 : (x.cast : ZMod m) = y.cast := by
        rw [← ZMod.natCast_val x, ← ZMod.natCast_val y]
        exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 h
      rw [← ZMod.natCast_eq_zero_iff, ZMod.natCast_val, ZMod.cast_sub hm, h1, sub_self]
  exact le_min (key x y h hxy) (key y x h.symm hxy.symm)

/-- Two different centres of tiles are at distance at least `P_*`. -/
private theorem markMap_apart {P a : ℕ} [NeZero P] [NeZero a] {x y : Site (P * a * 1)}
    (hx : tilePos P 1 a x = tileCtr P 1) (hy : tilePos P 1 a y = tileCtr P 1) (hxy : x ≠ y) :
    P ≤ torusDist x y := by
  have hm : P * 1 ∣ P * a * 1 := ⟨a, by ring⟩
  have h := hx.trans hy.symm
  have h1 : x.1.val % (P * 1) = y.1.val % (P * 1) := by
    have := congrArg (fun q : Fin (P * 1) × Fin (P * 1) => q.1.val) h
    simpa [tilePos, Fin.val_ofNat] using this
  have h2 : x.2.val % (P * 1) = y.2.val % (P * 1) := by
    have := congrArg (fun q : Fin (P * 1) × Fin (P * 1) => q.2.val) h
    simpa [tilePos, Fin.val_ofNat] using this
  have h3 : x.1 ≠ y.1 ∨ x.2 ≠ y.2 := by
    by_contra hc
    rw [not_or, not_not, not_not] at hc
    exact hxy (Prod.ext hc.1 hc.2)
  refine (mul_one P).symm.le.trans ?_
  rcases h3 with h3 | h3
  · exact (markMap_cyclic hm h1 h3).trans (le_max_left _ _)
  · exact (markMap_cyclic hm h2 h3).trans (le_max_right _ _)

/-- The step `s` of §46.1 [sub:exposure-1] is not negative for `u ≥ e`. -/
private theorem markMap_step {u : ℝ} (hu : Real.exp 1 ≤ u) : 0 ≤ expS u := by
  have hu0 : 0 < u := (Real.exp_pos 1).trans_le hu
  have hlog : 1 ≤ Real.log u := (Real.le_log_iff_exp_le hu0).2 hu
  have hQ : 0 < expP u := Real.rpow_pos_of_pos hu0 _
  have hi0 : 0 < expI u := div_pos (by positivity) (by linarith)
  have hi : expI u ≤ 32 * expP u := div_le_self (by positivity) hlog
  have h1 : Real.exp (-expI u) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h2 : Real.exp (-(32 * expP u)) ≤ Real.exp (-expI u) := Real.exp_le_exp.2 (by linarith)
  have h3 : (1 - Real.exp (-expI u)) / (1 - Real.exp (-(32 * expP u))) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have h4 : 0 ≤ (1 - Real.exp (-expI u)) / (1 - Real.exp (-(32 * expP u))) :=
    div_nonneg (by linarith) (by linarith)
  have h5 := Real.log_nonpos h4 h3
  unfold expS
  linarith

/-! ### The bounds of the marks -/

/-- §53.1: the deterministic bounds of the correction and of the marks, from the
displacement `p²e^{ηP}` of (46.2) [eq:P36]. The threshold does not depend on the tile. -/
theorem markMap_ok (η : ℝ) (hη : η ≤ 1 / 2) : ∃ u₀ : ℝ, ∀ (M E : ℝ) (P a : ℕ) [NeZero P]
    [NeZero a] (mark : TileField (P * 1) × ℝ → Bool)
    (move : TileField (P * 1) → TileField (P * 1)), 1 < M → 7 / 2 ≤ E → E ≤ 4 →
    u₀ ≤ edgeU M E → IsPitch M P → Measurable mark → Measurable move →
    (∀ x, vlen (move x - x) ≤ Real.exp (-edgeP M E) ^ 2 * Real.exp (η * expP (edgeU M E))) →
      MarkOK (gridMesh M E) (upT (edgeU M E) / 32)
        (markMap P a M (edgeU M E) (Real.exp (-edgeP M E)) mark move) := by
  obtain ⟨u₁, H1⟩ := aux_scales (1 / 100) (by norm_num)
  obtain ⟨u₂, -, H2⟩ := pitch_rows
  refine ⟨max (max u₁ u₂) (Real.exp 1), fun M E P a _ _ mark move hM hE hE4 hu hP hmark hmove
    hsmall => ?_⟩
  simp only [max_le_iff] at hu
  obtain ⟨⟨a1, a2⟩, a3⟩ := hu
  obtain ⟨-, -, -, -, hhg, -⟩ := H1 M E P hM hE hE4 a1 hP
  obtain ⟨hPh, -, hh0, -⟩ := H2 M E P hM hE hE4 a2 hP
  have hM0 : 0 < M := by linarith
  have hu1 : 1 ≤ edgeU M E := le_trans (Real.one_le_exp zero_le_one) a3
  have hu0 : 0 < edgeU M E := by linarith
  have hsq : 1 ≤ Real.sqrt (edgeU M E) := Real.one_le_sqrt.2 hu1
  have hg0 : 0 < gridMesh M E := hh0.trans_le hhg
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have hgP : 98 ≤ gridMesh M E * P := by
    have := mul_le_mul_of_nonneg_right hhg hP0
    linarith
  have hQ0 : 0 ≤ expP (edgeU M E) := Real.rpow_nonneg hu0.le _
  have hPQ : edgeP M E = expP (edgeU M E) := by
    unfold edgeP expP
    norm_num
  have hTQ : upT (edgeU M E) / 32 = expP (edgeU M E) := by
    unfold upT expP
    ring
  set c : ℝ := Real.sqrt M * Real.exp (expS (edgeU M E)) with hc
  have hc0 : 0 < c := mul_pos (Real.sqrt_pos.2 hM0) (Real.exp_pos _)
  have hgc : 1 ≤ gridMesh M E * c := by
    have h1 : edgeMesh M E * Real.sqrt M = Real.sqrt (edgeU M E) := by
      rw [edgeMesh, ← Real.sqrt_mul (div_nonneg hu0.le hM0.le), div_mul_cancel₀ _ hM0.ne']
    have h2 : 1 ≤ gridMesh M E * Real.sqrt M := by
      have := mul_le_mul_of_nonneg_right hhg (Real.sqrt_nonneg M)
      linarith
    have h3 : 1 ≤ Real.exp (expS (edgeU M E)) := Real.one_le_exp (markMap_step a3)
    rw [hc, ← mul_assoc]
    exact one_le_mul_of_one_le_of_one_le h2 h3
  have hci : c⁻¹ ≤ gridMesh M E := by
    rw [inv_le_iff_one_le_mul₀ hc0]
    exact hgc
  have hbound : c⁻¹ * (Real.exp (-edgeP M E) ^ 2 * Real.exp (η * expP (edgeU M E))) ≤
      gridMesh M E * Real.exp (-(3 / 2 * (upT (edgeU M E) / 32))) := by
    refine mul_le_mul hci ?_ (by positivity) hg0.le
    rw [hPQ, hTQ, ← Real.exp_natCast_mul, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right hη hQ0
    push_cast
    linarith
  have hobs : ∀ d : Site a, Measurable fun w : (Site (P * a * 1) → ℝ) × (Site (P * a * 1) → ℝ) =>
      tileObs P a M (edgeU M E) w.1 d := fun d =>
    Measurable.of_eval fun i =>
      measurable_const.mul ((measurable_pi_apply _).comp measurable_fst)
  have hcoin : ∀ d : Site a, Measurable fun w : (Site (P * a * 1) → ℝ) × (Site (P * a * 1) → ℝ) =>
      tileCoin P a w.2 d := fun d =>
    ((measurable_pi_apply _).comp measurable_snd).add_const _
  have hdiv : ∀ t : ZMod (P * a * 1), t.val / (P * 1) < a := fun t =>
    Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt t) (by ring))
  have hPa : (P : ℝ) ≤ gridMesh M E * P * (1 / gridMesh M E) := by
    rw [mul_one_div, mul_div_cancel_left₀ _ hg0.ne']
  have h4P : 4 * (1 / gridMesh M E) ≤ P := by
    rw [mul_one_div, div_le_iff₀ hg0]
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Measurable.prodMk (Measurable.of_eval fun x => ?_) (Measurable.of_eval fun x => ?_)
    · exact measurable_const.mul
        (((measurable_pi_apply _).comp (hmove.comp (hobs _))).sub
          ((measurable_pi_apply _).comp (hobs _)))
    · unfold atCentres
      by_cases h : tilePos P 1 a x = tileCtr P 1
      · simp only [h, ite_true]
        exact Measurable.ite (hmark.comp ((hobs _).prodMk (hcoin _))
          (measurableSet_singleton true)) measurable_const measurable_const
      · simp only [h, ite_false]
        exact measurable_const
  · set cz : ZMod (P * a * 1) → Fin a := fun t => ⟨t.val / (P * 1), hdiv t⟩ with hcz
    have harc : ArcComparable cz 4 (gridMesh M E * P) (1 / gridMesh M E) :=
      markMap_arc h4P hPa cz fun _ => rfl
    refine ⟨gridMesh M E * P, ⟨a, a, cz, cz⟩, ⟨harc, harc⟩, fun w I => ?_⟩
    set d : Site a := ((I.1.val : ZMod a), (I.2.val : ZMod a)) with hd
    set y := tileObs P a M (edgeU M E) w.1 d with hy
    have hone : ∀ (t : ZMod (P * a * 1)) (j : Fin a),
        cz t = j ↔ ((t.val / (P * 1) : ℕ) : ZMod a) = (j.val : ZMod a) := by
      intro t j
      constructor
      · intro h
        rw [← h]
      · intro h
        have := congrArg ZMod.val h
        rw [ZMod.val_natCast_of_lt (hdiv t), ZMod.val_natCast_of_lt j.isLt] at this
        exact Fin.ext this
    have hmem : ∀ x : Site (P * a * 1),
        x ∈ Finset.univ.filter (fun x => CellGrid.cell ⟨a, a, cz, cz⟩ x = I) ↔
          tileOf P 1 a x = d := by
      intro x
      rw [Finset.mem_filter_univ]
      unfold CellGrid.cell tileOf
      rw [hd, Prod.ext_iff, Prod.ext_iff]
      exact and_congr (hone _ _) (hone _ _)
    have hsum : ∑ x with CellGrid.cell ⟨a, a, cz, cz⟩ x = I,
        (markMap P a M (edgeU M E) (Real.exp (-edgeP M E)) mark move w).1 x ^ 2 =
          c⁻¹ ^ 2 * ∑ i, ‖(move y - y) i‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine (markMap_sum d _ hmem fun e i =>
        (c⁻¹ * (move (tileObs P a M (edgeU M E) w.1 e) i -
          tileObs P a M (edgeU M E) w.1 e i)) ^ 2).trans (Finset.sum_congr rfl fun i _ => ?_)
      rw [Real.norm_eq_abs, sq_abs, mul_pow, Pi.sub_apply]
    rw [hsum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.2 hc0.le)]
    exact (mul_le_mul_of_nonneg_left (hsmall y) (inv_nonneg.2 hc0.le)).trans hbound
  · intro w x
    have h1 : Real.exp (-edgeP M E) = Real.exp (-(upT (edgeU M E) / 32)) := by rw [hPQ, hTQ]
    simp only [markMap, atCentres]
    split_ifs
    · exact ⟨(Real.exp_pos _).le, h1.le⟩
    · exact ⟨le_rfl, (Real.exp_pos _).le⟩
    · exact ⟨le_rfl, (Real.exp_pos _).le⟩
  · intro w x y hx hy hd
    have hctr : ∀ z, (markMap P a M (edgeU M E) (Real.exp (-edgeP M E)) mark move w).2 z ≠ 0 →
        tilePos P 1 a z = tileCtr P 1 := fun z hz => by
      by_contra h
      simp only [markMap] at hz
      exact hz (masked_atCentres_off _ h)
    by_contra hxy
    have h1 : (P : ℝ) ≤ torusDist x y := by
      exact_mod_cast markMap_apart (hctr x hx) (hctr y hy) hxy
    have h2 := mul_le_mul_of_nonneg_left h1 hg0.le
    linarith

/-! ### The marks of the history -/

/-- The native potential at `i` and the coins at `i` are known in the enlarged past of `i`,
§53.1. -/
private theorem markMap_past {L n : ℕ} [NeZero L] (u : ℝ) (g : GridNodes n)
    {k₀ k₁ : Fin (n + 1)} (hk : k₀ < k₁) :
    Measurable[gridPast k₁] fun ω : GridSpace (Site L) n (fun _ => Site L → ℝ) =>
      (ctHistVi 1 (1 / u) g k₀ k₁ ω, ω.1 k₁) := by
  let _ : MeasurableSpace (GridSpace (Site L) n fun _ => Site L → ℝ) := gridPast k₁
  have hseed : ∀ j : Fin (n + 1), j ≤ k₁ →
      Measurable fun ω : GridSpace (Site L) n (fun _ => Site L → ℝ) => ω.1 j := fun j hj =>
    Measurable.of_comap_le (le_sup_of_le_left (le_iSup₂_of_le j (Fin.le_def.1 hj) le_rfl))
  have hdraw : ∀ m : ℕ, m < (k₁ : ℕ) →
      Measurable fun ω : GridSpace (Site L) n (fun _ => Site L → ℝ) => drawAt ω m := by
    intro m hm
    by_cases hmn : m < n
    · simp only [drawAt, dite_eq_left hmn]
      exact Measurable.of_comap_le
        (le_sup_of_le_right (le_iSup₂_of_le (⟨m, hmn⟩ : Fin n) hm le_rfl))
    · simp only [drawAt, dite_eq_right hmn]
      exact measurable_const
  have hZ : ∀ k : ℕ, k ≤ (k₁ : ℕ) → Measurable
      fun ω : GridSpace (Site L) n (fun _ => Site L → ℝ) => ctGridZ g (1 / u) ω k := by
    intro k hkk
    refine Measurable.of_eval fun y => Finset.measurable_sum _ fun m hm => ?_
    exact measurable_const.mul ((measurable_pi_apply y).comp
      (hdraw m ((Finset.mem_range.1 hm).trans_le hkk)))
  refine Measurable.prodMk ?_ (hseed k₁ le_rfl)
  unfold ctHistVi
  exact (hseed k₀ hk.le).add
    (((hZ k₁ le_rfl).sub (hZ k₀ (Fin.le_def.1 hk.le))).const_smul (1 : ℝ)⁻¹)

/-- The correction and the strengths of the history are `MarkData` at the node `i`: they are known
in the enlarged past of `i`, §53.1. -/
theorem markData_of_ok {L n : ℕ} [NeZero L] {h P : ℝ}
    {Φ : (Site L → ℝ) × (Site L → ℝ) → (Site L → ℝ) × (Site L → ℝ)} (hΦ : MarkOK h P Φ) (u : ℝ)
    (g : GridNodes n) (k₀ k₁ : Fin (n + 1)) (hk : k₀ < k₁) :
    MarkData (Ωs := fun _ => Site L → ℝ) h P k₁
      (fun ω => (Φ (ctHistVi 1 (1 / u) g k₀ k₁ ω, ω.1 k₁)).1)
      (fun ω => ctHistStr 1 (1 / u) g k₀ k₁ Φ ω) := by
  have hF : Measurable[gridPast k₁] fun ω : GridSpace (Site L) n (fun _ => Site L → ℝ) =>
      Φ (ctHistVi 1 (1 / u) g k₀ k₁ ω, ω.1 k₁) := hΦ.meas.comp (markMap_past u g hk)
  obtain ⟨κp, cg, hcg, hb⟩ := hΦ.corr
  exact ⟨⟨measurable_fst.comp hF, measurable_snd.comp hF⟩, ⟨κp, cg, hcg, fun ω I => hb _ I⟩,
    fun ω x => hΦ.point (ctHistVi 1 (1 / u) g k₀ k₁ ω, ω.1 k₁) x,
    fun ω x y => hΦ.apart (ctHistVi 1 (1 / u) g k₀ k₁ ω, ω.1 k₁) x y⟩

end AndersonEdge.Incoming
