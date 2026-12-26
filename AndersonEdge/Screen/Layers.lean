module

public import AndersonEdge.Screen.Current
public import AndersonEdge.Screen.Recurrence
public import AndersonEdge.Screen.Step

/-!
# The layers

One step of the iteration and the decay of the power absorbed beyond a layer of tiles, for a contact
and for two unit probes, §51.4 [sub:screen-4] and §61.3 [ss:screencheck:3].
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge.Screen

open Readings

/-! ### Distances of sites and of tiles -/

section Distance

variable {N : ℕ} [NeZero N]

/-- The cyclic distance is the size of the centred representative of the difference. -/
private theorem layers_cyc (x y : ZMod N) : cyclicDist x y = (x - y).valMinAbs.natAbs := by
  rw [ZMod.valMinAbs_natAbs_eq_min, cyclicDist, ← neg_sub x y, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

/-- The distance is at most the size of an integer representative of the difference. -/
private theorem layers_cyc_le {x y : ZMod N} {z : ℤ} (h : x - y = (z : ZMod N)) :
    cyclicDist x y ≤ z.natAbs := by
  rw [layers_cyc, h]
  exact ZMod.natAbs_min_of_le_div_two N _ _ (ZMod.coe_valMinAbs _) (ZMod.natAbs_valMinAbs_le _)

/-- The triangle inequality on the torus. -/
private theorem layers_tri (x y z : Site N) : torusDist x z ≤ torusDist x y + torusDist y z := by
  have h : ∀ a b c : ZMod N, cyclicDist a c ≤ cyclicDist a b + cyclicDist b c := fun a b c => by
    rw [layers_cyc, layers_cyc, layers_cyc, ← sub_add_sub_cancel a b c]
    exact (ZMod.natAbs_valMinAbs_add_le _ _).trans (Int.natAbs_add_le _ _)
  have h1 := h x.1 y.1 z.1
  have h2 := h x.2 y.2 z.2
  unfold torusDist
  omega

omit [NeZero N] in
/-- The distance is symmetric. -/
private theorem layers_comm (x y : Site N) : torusDist x y = torusDist y x := by
  simp [torusDist, cyclicDist, min_comm]

omit [NeZero N] in
/-- The distance of a site from itself. -/
private theorem layers_self (x : Site N) : torusDist x x = 0 := by
  simp [torusDist, cyclicDist]

end Distance

section Tiles

variable {b q m : ℕ} [NeZero b] [NeZero q] [NeZero m]

/-- One coordinate: a site whose tile has distance `j` from the tile `c` has distance at least
`j - 1/2` pitches from the centre of `c`. -/
private theorem layers_coord (hb : Even b) (u : ZMod (b * m * q)) (c : ZMod m) :
    2 * cyclicDist ((u.val / (b * q) : ℕ) : ZMod m) c * (b * q) ≤
      2 * cyclicDist u ((c.val * (b * q) + b / 2 * q : ℕ) : ZMod (b * m * q)) + b * q := by
  have hP : 0 < b * q := Nat.pos_of_neZero _
  have hH : 2 * (b / 2 * q) = b * q := by
    rw [← mul_assoc, Nat.mul_div_cancel' hb.two_dvd]
  have hN : ((b * m * q : ℕ) : ℤ) = m * (b * q : ℕ) := by push_cast; ring
  have hp : u.val % (b * q) < b * q := Nat.mod_lt _ hP
  have hu : u = ((u.val / (b * q) * (b * q) + u.val % (b * q) : ℕ) : ZMod (b * m * q)) := by
    rw [Nat.div_add_mod', ZMod.natCast_zmod_val]
  set a := u.val / (b * q)
  set r := u.val % (b * q)
  set P := b * q
  set H := b / 2 * q
  set z := (u - ((c.val * P + H : ℕ) : ZMod (b * m * q))).valMinAbs with hz
  have h1 : ((z - (((a : ℤ) - c.val) * P + r - H) : ℤ) : ZMod (b * m * q)) = 0 := by
    rw [Int.cast_sub, hz, ZMod.coe_valMinAbs, hu]
    push_cast
    ring
  obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h1
  have h2 : z = ((a : ℤ) - c.val + m * t) * P + r - H := by
    rw [hN] at ht
    linear_combination ht
  have h3 : cyclicDist ((a : ℕ) : ZMod m) c ≤ ((a : ℤ) - c.val + m * t).natAbs :=
    layers_cyc_le (by push_cast; simp)
  rw [layers_cyc u, ← hz]
  set j : ℤ := (a : ℤ) - c.val + m * t
  have h4 : 2 * |j| * P ≤ 2 * |z| + P := by
    have h5 : 2 * (j * P) = 2 * z + (P - 2 * r) := by
      have : (2 : ℤ) * H = P := by exact_mod_cast hH
      rw [h2]
      linear_combination this
    have h6 : |(P : ℤ) - 2 * r| ≤ P := by
      rw [abs_le]
      constructor <;> omega
    calc 2 * |j| * P = |2 * (j * P)| := by
          rw [abs_mul, abs_mul, abs_two, Nat.abs_cast, mul_assoc]
      _ ≤ |2 * z| + |(P : ℤ) - 2 * r| := by rw [h5]; exact abs_add_le _ _
      _ ≤ _ := by rw [abs_mul, abs_two]; linarith
  have h7 : 2 * j.natAbs * P ≤ 2 * z.natAbs + P := by
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at h4
    exact_mod_cast h4
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h3)).trans h7

/-- A site whose tile has distance `j` from the tile `c` has distance at least `j - 1/2` pitches
from the centre of `c`. -/
private theorem layers_ctr_dist (hb : Even b) (x : Site (b * m * q)) (c : Site m) :
    2 * torusDist (tileOf b q m x) c * (b * q) ≤
      2 * torusDist x (centreSite b q m c) + b * q := by
  have h1 := layers_coord hb x.1 c.1
  have h2 := layers_coord hb x.2 c.2
  have h3 : cyclicDist x.1 (centreSite b q m c).1 ≤ torusDist x (centreSite b q m c) :=
    le_max_left _ _
  have h4 : cyclicDist x.2 (centreSite b q m c).2 ≤ torusDist x (centreSite b q m c) :=
    le_max_right _ _
  rcases max_choice (cyclicDist (tileOf b q m x).1 c.1) (cyclicDist (tileOf b q m x).2 c.2) with
    h | h
  · have : torusDist (tileOf b q m x) c = cyclicDist (tileOf b q m x).1 c.1 := h
    rw [this]
    exact h1.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ h3) _)
  · have : torusDist (tileOf b q m x) c = cyclicDist (tileOf b q m x).2 c.2 := h
    rw [this]
    exact h2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ h4) _)

/-- A site whose tile has distance at least two from the tile `c` is outside the radius `80 √κ`
about the centre of `c`. -/
private theorem layers_far {κ h ρ : ℝ} {rc : ℕ} (hf : TileFrame κ h ρ b q rc)
    (x : Site (b * m * q)) (c : Site m) (hd : 2 ≤ torusDist (tileOf b q m x) c) :
    80 * Real.sqrt κ ≤ sdist h x (centreSite b q m c) := by
  have h1 := layers_ctr_dist hf.even x c
  have h2 : 3 * (b * q) ≤ 2 * torusDist x (centreSite b q m c) := by
    have := Nat.mul_le_mul_right (b * q) (Nat.mul_le_mul_left 2 hd)
    omega
  have h3 : (3 : ℝ) * (b * q : ℕ) ≤ 2 * torusDist x (centreSite b q m c) := by exact_mod_cast h2
  have h4 := hf.pitch.1
  have h5 := mul_le_mul_of_nonneg_left h3 hf.mesh.1.le
  unfold sdist
  nlinarith [Real.sqrt_nonneg κ]

/-- The tile of a centre. -/
private theorem layers_ctr_tile (c : Site m) : tileOf b q m (centreSite b q m c) = c := by
  rw [masked_centre, masked_tileOf_site]

/-! ### The strengths and the sources -/

/-- The strengths at a site which is no centre. -/
private theorem layers_str_off {p : ℝ} {pr : Site (b * m * q) → ℝ} {z : Site m → Fin 3}
    {x : Site (b * m * q)} (h : ∀ c, x ≠ centreSite b q m c) :
    markStr b q p pr z x = pr x := by
  unfold markStr
  rw [masked_atCentres_off _ fun h' => h _ ((masked_centre_iff x).1 h'), zero_add]

omit [NeZero m] in
/-- The part of the strength which comes from the marks. -/
private theorem layers_mark_bound {p : ℝ} (hp : 0 ≤ p) (z : Site m → Fin 3)
    (x : Site (b * m * q)) : 0 ≤ atCentres b q m (fun c => if z c = 1 then p else 0) x ∧
      atCentres b q m (fun c => if z c = 1 then p else 0) x ≤ p := by
  unfold atCentres
  beta_reduce
  split_ifs <;> constructor <;> linarith

omit [NeZero m] in
/-- The strengths are nonnegative. -/
private theorem layers_str_nonneg {p : ℝ} (hp : 0 ≤ p) {pr : Site (b * m * q) → ℝ}
    (hpr : ∀ x, 0 ≤ pr x) (z : Site m → Fin 3) (x : Site (b * m * q)) :
    0 ≤ markStr b q p pr z x := add_nonneg (layers_mark_bound hp z x).1 (hpr x)

/-- The strengths of the two sources: between zero and one, and zero off the two sites. -/
private theorem layers_source {pr : Site (b * m * q) → ℝ} {x₀ y₀ : Site (b * m * q)}
    (h : IsSource b q m pr x₀ y₀) :
    (∀ x, 0 ≤ pr x ∧ pr x ≤ 1) ∧ ∀ x, x ≠ x₀ → (y₀ = x₀ ∨ x ≠ y₀) → pr x = 0 := by
  rcases h with ⟨rfl, -⟩ | ⟨hne, rfl⟩
  · exact ⟨fun x => ⟨le_rfl, zero_le_one⟩, fun _ _ _ => rfl⟩
  · refine ⟨fun x => ?_, fun x hx hy => ?_⟩
    · rw [Pi.add_apply]
      rcases eq_or_ne x x₀ with rfl | hx
      · rw [Pi.single_eq_same, Pi.single_eq_of_ne hne]
        norm_num
      · rw [Pi.single_eq_of_ne hx, Pi.single_apply]
        split_ifs <;> norm_num
    · rw [Pi.add_apply, Pi.single_eq_of_ne hx,
        Pi.single_eq_of_ne (hy.resolve_left fun h => hne h.symm), add_zero]

end Tiles

/-! ### Measurability -/

section Meas

open Matrix Anderson2D.Transmission Anderson2D.Sampling

variable {α : Type*} [MeasurableSpace α] {N : ℕ} [NeZero N]

/-- The determinant of a measurable matrix. -/
private theorem layers_meas_det {F : α → Matrix (Site N) (Site N) ℂ}
    (hF : ∀ x y, Measurable fun r => F r x y) : Measurable fun r => (F r).det := by
  simp only [det_apply']
  exact Finset.measurable_sum _ fun σ _ =>
    measurable_const.mul (Finset.measurable_prod _ fun k _ => hF _ _)

/-- The entries of the inverse are quotients of two polynomials in the entries. -/
private theorem layers_meas_inv {F : α → Matrix (Site N) (Site N) ℂ}
    (hF : ∀ x y, Measurable fun r => F r x y) (i j : Site N) :
    Measurable fun r => (F r)⁻¹ i j := by
  have e : ∀ r, (F r)⁻¹ i j = ((F r).det)⁻¹ * ((F r).updateRow j (Pi.single i 1)).det := fun r => by
    rw [inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, adjugate_apply]
  simp only [e]
  refine (layers_meas_det hF).inv.mul (layers_meas_det fun x y => ?_)
  simp only [updateRow_apply]
  split_ifs
  exacts [measurable_const, hF x y]

/-- The source column with measurable potential and strengths. -/
private theorem layers_meas_col (E : ℝ) {V A : α → Site N → ℝ} (hV : Measurable V)
    (hA : Measurable A) (x₀ y : Site N) : Measurable fun r => srcCol E (V r) (A r) x₀ y := by
  have h0 : ∀ x, Measurable fun r => V r x := fun x => (measurable_pi_apply x).comp hV
  have h1 : ∀ x, Measurable fun r => A r x := fun x => (measurable_pi_apply x).comp hA
  have h2 : ∀ x z, Measurable fun r => scatArg (torusHam N (V r)) (A r) E 0 x z := fun x z => by
    have := h0 x
    have := h1 x
    simp only [scatArg, torusHam, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
      Matrix.add_apply, smul_eq_mul, diagonal_apply]
    split_ifs <;> fun_prop
  simp only [srcCol, scatResolvent_eq]
  exact (Complex.measurable_ofReal.comp (h1 x₀).sqrt).mul (layers_meas_inv h2 y x₀)

/-- The current with measurable potential and strengths. -/
private theorem layers_meas_cur (E : ℝ) {V A : α → Site N → ℝ} (hV : Measurable V)
    (hA : Measurable A) (x₀ : Site N) (β₁ β₂ : Site N → ℝ) :
    Measurable fun r => bondCur β₁ β₂ (srcCol E (V r) (A r) x₀) := by
  have h := layers_meas_col E hV hA x₀
  have h' : ∀ y, Measurable fun r => star (srcCol E (V r) (A r) x₀ y) := fun y =>
    Complex.continuous_conj.measurable.comp (h y)
  unfold bondCur
  exact Finset.measurable_sum _ fun x _ =>
    ((Complex.measurable_im.comp ((h' x).mul (h _))).const_mul _).add
      ((Complex.measurable_im.comp ((h' x).mul (h _))).const_mul _)

variable {b q m : ℕ} [NeZero b] [NeZero q] [NeZero m]

/-- The potential and the strengths are measurable functions of statuses and field. -/
private theorem layers_meas_data (s : TileScale) (pr : Site (b * m * q) → ℝ) :
    Measurable (fun (r : (Site m → Fin 3) × (Site (b * m * q) → ℝ)) x => r.2 x / Real.sqrt s.M) ∧
      Measurable fun r : (Site m → Fin 3) × (Site (b * m * q) → ℝ) => markStr b q s.p pr r.1 :=
  ⟨Measurable.of_eval fun x => ((measurable_pi_apply x).comp measurable_snd).div_const _,
    (measurable_of_finite fun z : Site m → Fin 3 => markStr b q s.p pr z).comp measurable_fst⟩

/-- The absorbed power is a measurable function of statuses and field. -/
private theorem layers_meas_absorbed (s : TileScale) (pr : Site (b * m * q) → ℝ)
    (x₀ y : Site (b * m * q)) : Measurable fun r => absorbed s pr x₀ r y := by
  obtain ⟨h1, h2⟩ := layers_meas_data (m := m) s pr
  exact ((measurable_pi_apply y).comp h2).mul ((layers_meas_col s.E h1 h2 x₀ y).norm.pow_const 2)

end Meas

/-! ### The power beyond a layer -/

section Power

variable {b q m : ℕ} [NeZero b] [NeZero q] [NeZero m] {s : TileScale}
  {pr : Site (b * m * q) → ℝ}

/-- The absorbed powers are nonnegative with sum at most one at every sample. -/
private theorem layers_absorbed (hp : 0 ≤ s.p) (hpr : ∀ x, 0 ≤ pr x) (x₀ : Site (b * m * q))
    (r : (Site m → Fin 3) × (Site (b * m * q) → ℝ)) :
    (∀ y, 0 ≤ absorbed s pr x₀ r y) ∧ ∑ y, absorbed s pr x₀ r y ≤ 1 := by
  have h := layers_str_nonneg hp hpr r.1
  exact ⟨fun y => mul_nonneg (h y) (sq_nonneg _), absorbed_le_one _ _ h x₀⟩

/-- The power absorbed in a set of sites is between zero and one at every sample. -/
private theorem layers_part (hp : 0 ≤ s.p) (hpr : ∀ x, 0 ≤ pr x) (x₀ : Site (b * m * q))
    (r : (Site m → Fin 3) × (Site (b * m * q) → ℝ)) (Q : Site (b * m * q) → Prop)
    [DecidablePred Q] : 0 ≤ ∑ y, (if Q y then absorbed s pr x₀ r y else 0) ∧
      ∑ y, (if Q y then absorbed s pr x₀ r y else 0) ≤ 1 := by
  obtain ⟨h1, h2⟩ := layers_absorbed hp hpr x₀ r
  refine ⟨Finset.sum_nonneg fun y _ => ?_, (Finset.sum_le_sum fun y _ => ?_).trans h2⟩ <;>
    split_ifs
  exacts [h1 y, le_rfl, le_rfl, h1 y]

variable {t : Tile b q} {ν : Measure ℝ}

/-- The integrands are integrable. -/
private theorem layers_integrable (h : t.IsTileLaw s) (hν : IsProbabilityMeasure ν)
    (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) (hpr : ∀ x, 0 ≤ pr x) (x₀ y : Site (b * m * q)) :
    Integrable (fun r => absorbed s pr x₀ r y) (markField t s ν m) := by
  have := markField_prob (m := m) h hν hR
  refine Integrable.of_bound (layers_meas_absorbed s pr x₀ y).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun r => ?_)
  obtain ⟨h1, h2⟩ := layers_absorbed h.p_pos.le hpr x₀ r
  rw [Real.norm_of_nonneg (h1 y)]
  exact (Finset.single_le_sum (fun z _ => h1 z) (Finset.mem_univ y)).trans h2

/-- The power absorbed in a set of sites is integrable. -/
private theorem layers_integrable_part (h : t.IsTileLaw s) (hν : IsProbabilityMeasure ν)
    (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) (hpr : ∀ x, 0 ≤ pr x) (x₀ : Site (b * m * q))
    (Q : Site (b * m * q) → Prop) [DecidablePred Q] :
    Integrable (fun r => ∑ y, (if Q y then absorbed s pr x₀ r y else 0)) (markField t s ν m) := by
  refine integrable_finsetSum _ fun y _ => ?_
  split_ifs
  exacts [layers_integrable h hν hR hpr x₀ y, integrable_zero _ _ _]

end Power

/-- The power beyond a layer is between zero and one, and the integrands are integrable. -/
theorem farPower_bounds {b q m : ℕ} [NeZero b] [NeZero q] [NeZero m] {t : Tile b q} {s : TileScale}
    {ν : Measure ℝ} (h : t.IsTileLaw s) (hν : IsProbabilityMeasure ν) (hR : ∀ᵐ y ∂ν, |y| ≤ s.R)
    {pr : Site (b * m * q) → ℝ} (hpr : ∀ x, 0 ≤ pr x) (x₀ : Site (b * m * q)) :
    (∀ y, Integrable (fun r => absorbed s pr x₀ r y) (markField t s ν m)) ∧
      (∀ k, 0 ≤ farPower t s ν pr x₀ k ∧ farPower t s ν pr x₀ k ≤ 1) ∧
      ∀ k, farPower t s ν pr x₀ (k + 1) ≤ farPower t s ν pr x₀ k := by
  have := markField_prob (m := m) h hν hR
  have hi := fun k : ℕ => layers_integrable_part h hν hR hpr x₀
    fun y => k ≤ torusDist (tileOf b q m y) (tileOf b q m x₀)
  have hb := fun (k : ℕ) r => layers_part h.p_pos.le hpr x₀ r
    fun y => k ≤ torusDist (tileOf b q m y) (tileOf b q m x₀)
  refine ⟨layers_integrable h hν hR hpr x₀, fun k => ⟨integral_nonneg fun r => (hb k r).1, ?_⟩,
    fun k => ?_⟩
  · have h1 := integral_mono (hi k) (integrable_const 1) fun r => (hb k r).2
    rwa [integral_const, probReal_univ, one_smul] at h1
  · refine integral_mono (hi (k + 1)) (hi k) fun r => Finset.sum_le_sum fun y _ => ?_
    have h1 := (layers_absorbed h.p_pos.le hpr x₀ r).1 y
    split_ifs with h2 h3
    exacts [le_rfl, absurd ((Nat.le_succ k).trans h2) h3, h1, le_rfl]

/-- The powers absorbed at the centres of the tiles at distance `k` are at most the loss of one
layer. -/
private theorem layers_loss {b q m : ℕ} [NeZero b] [NeZero q] [NeZero m] {t : Tile b q}
    {s : TileScale} {ν : Measure ℝ} (h : t.IsTileLaw s) (hν : IsProbabilityMeasure ν)
    (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) {pr : Site (b * m * q) → ℝ} (hpr : ∀ x, 0 ≤ pr x)
    (x₀ : Site (b * m * q)) (k : ℕ) :
    ∑ c with torusDist c (tileOf b q m x₀) = k,
        ∫ r, absorbed s pr x₀ r (centreSite b q m c) ∂markField t s ν m ≤
      farPower t s ν pr x₀ k - farPower t s ν pr x₀ (k + 1) := by
  classical
  have hi := fun k : ℕ => layers_integrable_part h hν hR hpr x₀
    fun y => k ≤ torusDist (tileOf b q m y) (tileOf b q m x₀)
  unfold farPower
  rw [← integral_sub (hi k) (hi (k + 1)),
    ← integral_finsetSum _ fun c _ => layers_integrable h hν hR hpr x₀ (centreSite b q m c)]
  refine integral_mono (integrable_finsetSum _ fun c _ =>
    layers_integrable h hν hR hpr x₀ (centreSite b q m c)) ((hi k).sub (hi (k + 1))) fun r => ?_
  have h1 := (layers_absorbed h.p_pos.le hpr x₀ r).1
  have e : (∑ y, (if k ≤ torusDist (tileOf b q m y) (tileOf b q m x₀) then absorbed s pr x₀ r y
      else 0)) - (∑ y, if k + 1 ≤ torusDist (tileOf b q m y) (tileOf b q m x₀) then
        absorbed s pr x₀ r y else 0) =
      ∑ y with torusDist (tileOf b q m y) (tileOf b q m x₀) = k, absorbed s pr x₀ r y := by
    rw [← Finset.sum_sub_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> first | omega | simp
  beta_reduce
  rw [e, ← Finset.sum_image (f := fun y => absorbed s pr x₀ r y)
    fun c _ c' _ hc => masked_centre_injective hc]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun y _ _ => h1 y
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hy
  rw [Finset.mem_filter] at hc ⊢
  exact ⟨Finset.mem_univ _, by rw [layers_ctr_tile]; exact hc.2⟩

/-! ### The current through the pieces -/

section Current

open Matrix Chart Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary

variable {N : ℕ} [NeZero N]

/-- The current is linear in the weights. -/
private theorem layers_cur_sum {C : Type*} [Fintype C] (β₁ β₂ : C → Site N → ℝ) (v : Site N → ℂ) :
    bondCur (fun x => ∑ c, β₁ c x) (fun x => ∑ c, β₂ c x) v = ∑ c, bondCur (β₁ c) (β₂ c) v := by
  unfold bondCur
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]

/-- The source column has square at most `2 R²` on the event of the cap. -/
private theorem layers_col_sq {E R : ℝ} {v a : Site N → ℝ} (h : HasCap E R v a) {x₀ : Site N}
    (ha : 0 ≤ a x₀ ∧ a x₀ ≤ 2) : vecSq (srcCol E v a x₀) ≤ 2 * R ^ 2 := by
  have h1 := h.2 (Pi.single x₀ 1)
  have h2 : vlen (Pi.single x₀ (1 : ℂ) : Site N → ℂ) = 1 := by
    unfold vlen
    rw [Finset.sum_eq_single x₀ (fun z _ hz => by simp [Pi.single_eq_of_ne hz]) (by simp)]
    simp
  rw [h2, mul_one, mulVec_single_one] at h1
  have h3 : ∑ y, ‖scatResolvent (torusHam N v) a E 0 y x₀‖ ^ 2 ≤ R ^ 2 := by
    have h4 : 0 ≤ ∑ y, ‖scatResolvent (torusHam N v) a E 0 y x₀‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [← Real.sq_sqrt h4]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  have h5 : vecSq (srcCol E v a x₀) =
      a x₀ * ∑ y, ‖scatResolvent (torusHam N v) a E 0 y x₀‖ ^ 2 := by
    unfold vecSq srcCol
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt ha.1]
  rw [h5]
  exact mul_le_mul ha.2 h3 (Finset.sum_nonneg fun _ _ => sq_nonneg _) zero_le_two

end Current

/-- One layer in abstract form: a random variable bounded by a sum of currents off an exceptional
event, each current bounded by the mean of a power. -/
private theorem layers_sum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (S : Finset ι)
    {T : Ω → ℝ} {J G : ι → Ω → ℝ} {Bad : Set Ω} {A δ ε : ℝ} (hA : 0 ≤ A) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hT : Integrable T μ) (hT0 : ∀ r, 0 ≤ T r) (hJ : ∀ c, Measurable (J c)) (hJ0 : ∀ c r, 0 ≤ J c r)
    (hG : ∀ c, Integrable (G c) μ) (hG0 : ∀ c r, 0 ≤ G c r)
    (h1 : ∀ r, r ∉ Bad → T r ≤ ∑ c ∈ S, J c r) (h1' : ∀ r, T r ≤ 1)
    (h2 : ∀ c ∈ S, ∫⁻ r, ENNReal.ofReal (J c r) ∂μ ≤
      ENNReal.ofReal A * ∫⁻ r, ENNReal.ofReal (G c r) ∂μ + ENNReal.ofReal δ)
    (h3 : μ Bad ≤ ENNReal.ofReal ε) :
    ∫ r, T r ∂μ ≤ A * (∑ c ∈ S, ∫ r, G c r ∂μ) + S.card * δ + ε := by
  have g0 : ∀ c, 0 ≤ ∫ r, G c r ∂μ := fun c => integral_nonneg (hG0 c)
  have gs : 0 ≤ ∑ c ∈ S, (A * ∫ r, G c r ∂μ + δ) :=
    Finset.sum_nonneg fun c _ => add_nonneg (mul_nonneg hA (g0 c)) hδ
  have e : A * (∑ c ∈ S, ∫ r, G c r ∂μ) + S.card * δ + ε =
      (∑ c ∈ S, (A * ∫ r, G c r ∂μ + δ)) + ε := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  rw [e, ← ENNReal.ofReal_le_ofReal_iff (add_nonneg gs hε),
    ofReal_integral_eq_lintegral_ofReal hT (Filter.Eventually.of_forall hT0)]
  have p1 : ∀ r, ENNReal.ofReal (T r) ≤
      (∑ c ∈ S, ENNReal.ofReal (J c r)) + Bad.indicator 1 r := fun r => by
    by_cases hr : r ∈ Bad
    · rw [Set.indicator_of_mem hr]
      exact le_add_of_nonneg_of_le zero_le (ENNReal.ofReal_le_one.2 (h1' r))
    · rw [Set.indicator_of_notMem hr, add_zero, ← ENNReal.ofReal_sum_of_nonneg fun c _ => hJ0 c r]
      exact ENNReal.ofReal_le_ofReal (h1 r hr)
  have mJ : ∀ c, Measurable fun r => ENNReal.ofReal (J c r) := fun c => (hJ c).ennreal_ofReal
  refine (lintegral_mono p1).trans ?_
  rw [lintegral_add_left (Finset.measurable_sum _ fun c _ => mJ c),
    lintegral_finsetSum _ fun c _ => mJ c, ENNReal.ofReal_add gs hε,
    ENNReal.ofReal_sum_of_nonneg fun c _ => add_nonneg (mul_nonneg hA (g0 c)) hδ]
  refine add_le_add (Finset.sum_le_sum fun c hc => (h2 c hc).trans_eq ?_)
    ((lintegral_indicator_one_le _).trans h3)
  rw [ENNReal.ofReal_add (mul_nonneg hA (g0 c)) hδ, ENNReal.ofReal_mul hA,
    ofReal_integral_eq_lintegral_ofReal (hG c) (Filter.Eventually.of_forall (hG0 c))]

/-- At a sample where the inverse is bounded, the power beyond the layer `k` is at most the sum of
the truncated currents through the pieces at distance `k`. -/
private theorem layers_pointwise {b q m : ℕ} [NeZero b] [NeZero q] [NeZero m] {s : TileScale}
    (hp : 0 ≤ s.p ∧ s.p ≤ 1) {pr : Site (b * m * q) → ℝ} {x₀ y₀ : Site (b * m * q)}
    (hs : IsSource b q m pr x₀ y₀) {k : ℕ} (hk : 3 ≤ k)
    (hy : y₀ = x₀ ∨ k + 2 ≤ torusDist (tileOf b q m y₀) (tileOf b q m x₀))
    {χ : Site (b * m * q) → ℝ} {β₁ β₂ : Site m → Site (b * m * q) → ℝ}
    (c1 : ∀ x, torusDist (tileOf b q m x) (tileOf b q m x₀) + 2 ≤ k → χ x = 0)
    (c2 : ∀ x, k + 1 ≤ torusDist (tileOf b q m x) (tileOf b q m x₀) → χ x = 1)
    (c3 : ∀ c, χ (centreSite b q m c) = if k ≤ torusDist c (tileOf b q m x₀) then 1 else 0)
    (c4 : ∀ x, (∑ c, β₁ c x) = χ x - χ (x + (1, 0)) ∧ (∑ c, β₂ c x) = χ x - χ (x + (0, 1)))
    (c5 : ∀ c, torusDist c (tileOf b q m x₀) ≠ k → β₁ c = 0 ∧ β₂ c = 0)
    (c6 : ∀ c x, |β₁ c x| ≤ 1 ∧ |β₂ c x| ≤ 1) {R B : ℝ} (hB : 4 * R ^ 2 ≤ B)
    (r : (Site m → Fin 3) × (Site (b * m * q) → ℝ))
    (hr : HasCap s.E R (fun x => r.2 x / Real.sqrt s.M) (markStr b q s.p pr r.1)) :
    ∑ y, (if k ≤ torusDist (tileOf b q m y) (tileOf b q m x₀) then absorbed s pr x₀ r y else 0) ≤
      ∑ c with torusDist c (tileOf b q m x₀) = k, min B |bondCur (β₁ c) (β₂ c)
        (srcCol s.E (fun x => r.2 x / Real.sqrt s.M) (markStr b q s.p pr r.1) x₀)| := by
  obtain ⟨hpr, hoff⟩ := layers_source hs
  set a := markStr b q s.p pr r.1 with ha
  set φ := srcCol s.E (fun x => r.2 x / Real.sqrt s.M) a x₀ with hφ
  have hχ₀ : χ x₀ = 0 := c1 x₀ (by rw [layers_self]; omega)
  have e1 : ∀ y, (if k ≤ torusDist (tileOf b q m y) (tileOf b q m x₀) then absorbed s pr x₀ r y
      else 0) = χ y * (a y * ‖φ y‖ ^ 2) := fun y => by
    have e0 : absorbed s pr x₀ r y = a y * ‖φ y‖ ^ 2 := by simp only [absorbed, ha, hφ]
    rw [e0]
    by_cases hc : ∃ c, y = centreSite b q m c
    · obtain ⟨c, rfl⟩ := hc
      rw [c3, layers_ctr_tile]
      split_ifs <;> ring
    · push Not at hc
      rcases eq_or_ne y x₀ with rfl | hx
      · rw [hχ₀, layers_self, ite_eq_right (by omega), zero_mul]
      · rcases eq_or_ne y y₀ with rfl | hy'
        · have h1 := hy.resolve_left hx
          rw [c2 y (by omega), ite_eq_left (by omega), one_mul]
        · have : a y = 0 := by rw [ha, layers_str_off hc, hoff y hx (Or.inr hy')]
          rw [this]
          split_ifs <;> ring
  have e2 : bondCur (fun x => χ x - χ (x + (1, 0))) (fun x => χ x - χ (x + (0, 1))) φ =
      ∑ c, bondCur (β₁ c) (β₂ c) φ := by
    rw [← layers_cur_sum]
    simp only [(c4 _).1, (c4 _).2]
  have h2 : a x₀ ≤ 2 := by
    have := (layers_mark_bound hp.1 r.1 x₀).2
    have := (hpr x₀).2
    have : a x₀ = atCentres b q m (fun c => if r.1 c = 1 then s.p else 0) x₀ + pr x₀ := by
      rw [ha, markStr]
    linarith [hp.2]
  have h3 := layers_col_sq hr ⟨layers_str_nonneg hp.1 (fun x => (hpr x).1) r.1 x₀, h2⟩
  rw [Finset.sum_congr rfl fun y _ => e1 y, far_current hr.1 hχ₀, e2, Finset.sum_filter]
  refine Finset.sum_le_sum fun c _ => ?_
  split_ifs with hc
  · rw [min_eq_right ((bondCur_le (c6 c) φ).trans (by linarith))]
    exact le_abs_self _
  · obtain ⟨g1, g2⟩ := c5 c hc
    rw [g1, g2]
    simp [bondCur]

/-- The number of tiles is at most the number of sites on a side, squared. -/
private theorem layers_card {b q m : ℕ} [NeZero b] [NeZero q] [NeZero m] (S : Finset (Site m)) :
    (S.card : ℝ) ≤ ((b * m * q : ℕ) : ℝ) ^ 2 := by
  have h1 : S.card ≤ m * m := by
    refine (Finset.card_le_univ S).trans_eq ?_
    rw [Fintype.card_prod, ZMod.card]
  have h2 : m ≤ b * m * q :=
    (Nat.le_mul_of_pos_left m (Nat.pos_of_neZero b)).trans
      (Nat.le_mul_of_pos_right _ (Nat.pos_of_neZero q))
  have h3 : S.card ≤ (b * m * q) ^ 2 := h1.trans (by rw [sq]; exact Nat.mul_le_mul h2 h2)
  exact_mod_cast h3

/-- The two error terms of one layer. -/
private theorem layers_error {Λ C D₁ κ M N n : ℝ} (hκ : 2 ≤ κ) (hM : 0 < M)
    (hlog : Real.log M ≤ Λ * κ) (hN0 : 0 ≤ N) (hN : N ≤ Real.exp (C * κ)) (hn : n ≤ N ^ 2) :
    n * Real.exp (-((D₁ + 2 * max C 0 + 1) * κ)) +
      4 * N ^ 2 * (Real.sqrt (Real.pi / 2) * Real.sqrt M) * (3 / 2) *
        Real.exp (-((D₁ + 2 * max C 0 + Λ / 2 + 2) * κ)) ≤ Real.exp (-(D₁ * κ)) := by
  have h1 : N ^ 2 ≤ Real.exp (2 * max C 0 * κ) := by
    have : N ≤ Real.exp (max C 0 * κ) :=
      hN.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)))
    calc N ^ 2 ≤ Real.exp (max C 0 * κ) ^ 2 := pow_le_pow_left₀ hN0 this 2
      _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have h2 : Real.sqrt M ≤ Real.exp (Λ / 2 * κ) := by
    refine Real.sqrt_le_iff.2 ⟨(Real.exp_pos _).le, ?_⟩
    rw [← Real.exp_natCast_mul]
    refine ((Real.log_le_iff_le_exp hM).1 hlog).trans_eq ?_
    congr 1; push_cast; ring
  have h3 : Real.sqrt (Real.pi / 2) ≤ 4 / 3 :=
    Real.sqrt_le_iff.2 ⟨by norm_num, by linarith [Real.pi_lt_d2]⟩
  set x := Real.exp (-κ) with hx
  have hx0 : 0 < x := Real.exp_pos _
  have hx1 : x ≤ 1 / 4 := by
    have h4 : (4 : ℝ) ≤ Real.exp κ := by
      have h5 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h6 : Real.exp 1 ^ 2 = Real.exp 2 := by rw [← Real.exp_natCast_mul]; norm_num
      have h7 : Real.exp 2 ≤ Real.exp κ := Real.exp_le_exp.2 hκ
      nlinarith
    rw [hx, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h4
  set d := Real.exp (-(D₁ * κ)) with hd
  have hd0 : 0 < d := Real.exp_pos _
  have e1 : Real.exp (2 * max C 0 * κ) * Real.exp (-((D₁ + 2 * max C 0 + 1) * κ)) = d * x := by
    rw [hd, hx, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (2 * max C 0 * κ) * Real.exp (Λ / 2 * κ) *
      Real.exp (-((D₁ + 2 * max C 0 + Λ / 2 + 2) * κ)) = d * x ^ 2 := by
    rw [hd, hx, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1; push_cast; ring
  have t1 : n * Real.exp (-((D₁ + 2 * max C 0 + 1) * κ)) ≤ d * x := by
    rw [← e1]
    exact mul_le_mul_of_nonneg_right (hn.trans h1) (Real.exp_pos _).le
  have t2 : 4 * N ^ 2 * (Real.sqrt (Real.pi / 2) * Real.sqrt M) * (3 / 2) *
      Real.exp (-((D₁ + 2 * max C 0 + Λ / 2 + 2) * κ)) ≤ 8 * (d * x ^ 2) := by
    rw [← e2]
    calc _ ≤ 4 * Real.exp (2 * max C 0 * κ) * (4 / 3 * Real.exp (Λ / 2 * κ)) * (3 / 2) *
          Real.exp (-((D₁ + 2 * max C 0 + Λ / 2 + 2) * κ)) := by gcongr
      _ = _ := by ring
  nlinarith [mul_pos hd0 hx0]

/-- One layer, §51.4 [sub:screen-4]: the sum of (51.4) [eq:P79] over the tiles at distance `k`. A
second probe is at distance at least `k + 2`. -/
theorem layer_step : ∀ Λ C c D₁ η' : ℝ, 0 < Λ → 0 < c → 0 < D₁ → 0 < η' →
    ∃ D a₁ : ℝ, 0 < D ∧ 0 < a₁ ∧ ∀ D' a' : ℝ, D ≤ D' → a₁ ≤ a' → ∃ B₁ : ℝ, ∀ B : ℝ, B₁ ≤ B →
    ∀ Cs Cn : ℝ, 7 ≤ Cn → ∃ W₀ : ℝ, ∀ W : ℝ, W₀ ≤ W → ∃ κ₀ : ℝ, ∀ (κ ρ : ℝ) (b q m : ℕ)
    [NeZero b] [NeZero q] [NeZero m] (s : TileScale) (p : PinTile b q) (ν : Measure ℝ),
    TileSetting κ₀ Λ C c D' a' Cn W κ ρ m s p ν → AuxRegime B Cs κ ρ s.M s.E → 5 ≤ m →
    ∀ (pr : Site (b * m * q) → ℝ) (x₀ y₀ : Site (b * m * q)), IsSource b q m pr x₀ y₀ →
    ∀ k : ℕ, 3 ≤ k → (y₀ = x₀ ∨ k + 2 ≤ torusDist (tileOf b q m y₀) (tileOf b q m x₀)) →
    farPower p.toTile s ν pr x₀ k ≤ Real.exp ((2 + η') * (c * κ ^ (9 / 10 : ℝ))) *
        (farPower p.toTile s ν pr x₀ k - farPower p.toTile s ν pr x₀ (k + 1)) +
      Real.exp (-(D₁ * κ)) := by
  classical
  intro Λ C c D₁ η' h1 h2 h3 h4
  have hC : 0 ≤ max C 0 := le_max_right _ _
  set CD := D₁ + 2 * max C 0 + Λ / 2 + 2 with hCD
  obtain ⟨D, a₁, hD, ha, H⟩ := screen_current Λ C c (D₁ + 2 * max C 0 + 1) (2 * CD + 1) η' h1 h2
    (by linarith) (by linarith) h4
  obtain ⟨K₂, HG⟩ := exists_grid
  obtain ⟨K₃, HC⟩ := exists_cut
  refine ⟨D, a₁, hD, ha, fun D' a' hD' ha' => ?_⟩
  obtain ⟨B₁, H⟩ := H D' a' hD' ha'
  refine ⟨B₁, fun B hB Cs Cn hCn => ?_⟩
  obtain ⟨W₀, H⟩ := H B hB Cs Cn hCn
  refine ⟨W₀, fun W hW => ?_⟩
  obtain ⟨K₁, H⟩ := H W hW
  refine ⟨max (max K₁ K₂) (max K₃ 2), ?_⟩
  intro κ ρ b q m _ _ _ s p ν hS hreg hm pr x₀ y₀ hs k hk hy
  have hκ := hS.size
  simp only [max_le_iff] at hκ
  obtain ⟨⟨hκ1, hκ2⟩, hκ3, hκ4⟩ := hκ
  have ht := hS.pins.tile
  have hprob := markField_prob (m := m) ht hS.prob hS.range
  have hp : 0 ≤ s.p ∧ s.p ≤ 1 := by
    refine ⟨ht.p_pos.le, ?_⟩
    rw [hS.strength, Real.exp_le_one_iff, neg_nonpos]
    have : 0 ≤ κ ^ (9 / 10 : ℝ) := Real.rpow_nonneg (by linarith) _
    positivity
  obtain ⟨hpr, hoff⟩ := layers_source hs
  have hpr0 : ∀ x, 0 ≤ pr x := fun x => (hpr x).1
  obtain ⟨ι, _, cell, mid, hG, hG1⟩ := HG κ _ ρ b q m s.rc hκ2 hS.frame hm
  obtain ⟨χ, β₁, β₂, c1, c2, c3, c4, c5, c6⟩ := HC κ _ ρ b q m s.rc hκ3 hS.frame hm ι cell mid hG
    (tileOf b q m x₀) k (by omega)
  obtain ⟨mV, mA⟩ := layers_meas_data (m := m) s pr
  have hfar : ∀ c' : Site m, torusDist c' (tileOf b q m x₀) = k →
      IsFarSource (Real.sqrt (κ / s.M)) (Real.sqrt κ) (centreSite b q m c') pr x₀ := by
    intro c' hc'
    have g1 : 80 * Real.sqrt κ ≤ sdist (Real.sqrt (κ / s.M)) x₀ (centreSite b q m c') :=
      layers_far hS.frame x₀ c' (by rw [layers_comm]; omega)
    refine ⟨hpr, fun x hx => ?_, g1⟩
    have hx₀ : x ≠ x₀ := by rintro rfl; linarith
    refine hoff x hx₀ (hy.imp_right fun hy => ?_)
    rintro rfl
    have g2 := layers_tri (tileOf b q m x) c' (tileOf b q m x₀)
    have g3 : 80 * Real.sqrt κ ≤ sdist (Real.sqrt (κ / s.M)) x (centreSite b q m c') :=
      layers_far hS.frame x c' (by omega)
    linarith
  have hB : 4 * Real.exp (CD * κ) ^ 2 ≤ Real.exp ((2 * CD + 1) * κ) := by
    have g1 : (4 : ℝ) ≤ Real.exp κ := by
      have g2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have g3 : Real.exp 1 ^ 2 = Real.exp 2 := by rw [← Real.exp_natCast_mul]; norm_num
      have g4 : Real.exp 2 ≤ Real.exp κ := Real.exp_le_exp.2 hκ4
      nlinarith
    calc 4 * Real.exp (CD * κ) ^ 2 ≤ Real.exp κ * Real.exp (CD * κ) ^ 2 := by gcongr
      _ = _ := by rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have hcap := mark_cap (m := m) ht hS.prob hS.range s.E CD κ (fun _ _ => 0)
    (markStr b q s.p pr) (layers_str_nonneg hp.1 hpr0)
  simp only [add_zero] at hcap
  have hM0 : 0 ≤ s.M := ht.M_pos.le
  have key := layers_sum (Finset.univ.filter fun c' : Site m => torusDist c' (tileOf b q m x₀) = k)
    (J := fun c' r => min (Real.exp ((2 * CD + 1) * κ)) |bondCur (β₁ c') (β₂ c')
      (srcCol s.E (fun x => r.2 x / Real.sqrt s.M) (markStr b q s.p pr r.1) x₀)|)
    (G := fun c' r => absorbed s pr x₀ r (centreSite b q m c'))
    (Real.exp_pos ((2 + η') * (c * κ ^ (9 / 10 : ℝ)))).le
    (Real.exp_pos (-((D₁ + 2 * max C 0 + 1) * κ))).le (by positivity)
    (layers_integrable_part ht hS.prob hS.range hpr0 x₀
      fun y => k ≤ torusDist (tileOf b q m y) (tileOf b q m x₀))
    (fun r => (layers_part hp.1 hpr0 x₀ r _).1)
    (fun c' => measurable_const.min
      (continuous_abs.measurable.comp (layers_meas_cur s.E mV mA x₀ (β₁ c') (β₂ c'))))
    (fun c' r => le_min (Real.exp_pos _).le (abs_nonneg _))
    (fun c' => layers_integrable ht hS.prob hS.range hpr0 x₀ _)
    (fun c' r => (layers_absorbed hp.1 hpr0 x₀ r).1 _)
    (fun r hr => layers_pointwise hp hs hk hy c1 c2 c3 c4 c5 (fun c' => (c6 c').size) hB r
      (not_not.1 hr))
    (fun r => (layers_part hp.1 hpr0 x₀ r _).2)
    (fun c' hc' => H κ ρ b q m s p ν { hS with size := hκ1 } hreg hm ι cell mid hG hG1 c' pr x₀
      (hfar c' (Finset.mem_filter.1 hc').2) (β₁ c') (β₂ c') (c6 c'))
    hcap
  have hloss := mul_le_mul_of_nonneg_left (layers_loss ht hS.prob hS.range hpr0 x₀ k)
    (Real.exp_pos ((2 + η') * (c * κ ^ (9 / 10 : ℝ)))).le
  have herr := layers_error (D₁ := D₁) hκ4 ht.M_pos hS.energy.1 (Nat.cast_nonneg _) hS.sites
    (layers_card (b := b) (q := q)
      (Finset.univ.filter fun c' : Site m => torusDist c' (tileOf b q m x₀) = k))
  rw [← hCD] at herr
  calc farPower p.toTile s ν pr x₀ k ≤ _ := key
    _ ≤ _ := by linarith

/-- The decay over the layers, §51.4 [sub:screen-4] and §61.3 [ss:screencheck:3], for both
sources. -/
theorem layer_decay : ∀ Λ C c D₁ η' : ℝ, 0 < Λ → 0 < c → 0 < D₁ → 0 < η' →
    ∃ D a₁ : ℝ, 0 < D ∧ 0 < a₁ ∧ ∀ D' a' : ℝ, D ≤ D' → a₁ ≤ a' → ∃ B₁ : ℝ, ∀ B : ℝ, B₁ ≤ B →
    ∀ Cs Cn : ℝ, 7 ≤ Cn → ∃ W₀ : ℝ, ∀ W : ℝ, W₀ ≤ W → ∃ κ₀ : ℝ, ∀ (κ ρ : ℝ) (b q m : ℕ)
    [NeZero b] [NeZero q] [NeZero m] (s : TileScale) (p : PinTile b q) (ν : Measure ℝ),
    TileSetting κ₀ Λ C c D' a' Cn W κ ρ m s p ν → AuxRegime B Cs κ ρ s.M s.E → 5 ≤ m →
    ∀ (pr : Site (b * m * q) → ℝ) (x₀ y₀ : Site (b * m * q)), IsSource b q m pr x₀ y₀ →
    ∀ k : ℕ, 3 ≤ k → (y₀ = x₀ ∨ k + 1 ≤ torusDist (tileOf b q m y₀) (tileOf b q m x₀)) →
    farPower p.toTile s ν pr x₀ k ≤
      Real.exp (-((k - 3 : ℝ) * Real.exp (-((2 + η') * (c * κ ^ (9 / 10 : ℝ)))))) +
        Real.exp (-(D₁ * κ)) := by
  intro Λ C c D₁ η' h1 h2 h3 h4
  obtain ⟨D, a₁, hD, ha, H⟩ := layer_step Λ C c D₁ η' h1 h2 h3 h4
  refine ⟨D, a₁, hD, ha, fun D' a' hD' ha' => ?_⟩
  obtain ⟨B₁, H⟩ := H D' a' hD' ha'
  refine ⟨B₁, fun B hB Cs Cn hCn => ?_⟩
  obtain ⟨W₀, H⟩ := H B hB Cs Cn hCn
  refine ⟨W₀, fun W hW => ?_⟩
  obtain ⟨κ₀, H⟩ := H W hW
  refine ⟨max κ₀ 0, fun κ ρ b q m _ _ _ s p ν hS hreg hm pr x₀ y₀ hs k hk hy => ?_⟩
  have hκ : 0 ≤ κ := (le_max_right _ _).trans hS.size
  have hb := farPower_bounds hS.pins.tile hS.prob hS.range (fun x => ((layers_source hs).1 x).1) x₀
  have hP : 0 ≤ κ ^ (9 / 10 : ℝ) := Real.rpow_nonneg hκ _
  have := (layer_recurrence (A := Real.exp ((2 + η') * (c * κ ^ (9 / 10 : ℝ)))) (m₁ := k)
    (F := farPower p.toTile s ν pr x₀) (Real.one_le_exp (by positivity)) (Real.exp_nonneg _)
    (hb.2.1 3).2 (fun j hj hjk => H κ ρ b q m s p ν
      { hS with size := (le_max_left _ _).trans hS.size } hreg hm pr x₀ y₀ hs j hj
        (hy.imp_right fun h => by omega)) k hk le_rfl).2
  rwa [div_eq_mul_inv, ← Real.exp_neg] at this

end AndersonEdge.Screen
