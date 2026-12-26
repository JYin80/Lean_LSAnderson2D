module

public import AndersonEdge.Screen.Step
public import AndersonEdge.Well.Frame
public import AndersonEdge.Well.Tile

/-!
# The tile of §60 in the setting of the screen

The parameters and the law of §61.1 [ss:screencheck:1] at one precision: the tile of §60 with pins
is a case of the setting of the screen at the size `k`, with charts of precision `k²` in the ring.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge

open Screen Well

/-- A law with pins at a free size has the properties that the screen uses. -/
theorem pinLaw_tilePins {b q : ℕ} [NeZero b] [NeZero q] {s : TileScale} {κ acc exc Cn W : ℝ}
    {p : PinTile b q} (h : IsPinLaw s κ acc exc Cn W p) : TilePins κ acc exc Cn W s p := by
  refine
    { tile := h.tile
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
      region_core := ⟨h.region_core.1.trans fun i hi => ?_, h.region_core.2⟩
      pin_off := fun t w i hi => ?_
      compare := h.compare }
  · simp only [tileSquare, Set.mem_ofPred_eq] at hi ⊢
    omega
  · rw [h.pin_off t w i hi, pinField, Pi.add_apply, Finset.sum_apply, Finset.mul_sum]
    refine congrArg (w.2 i + ·) (Finset.sum_congr rfl fun j _ => ?_)
    by_cases hj : p.pos j = i
    · subst hj
      simp
    · rw [Pi.single_eq_of_ne (Ne.symm hj), ite_eq_right hj, mul_zero]

/-- The geometry of a tile of one hundred units with core radius `⌈8 √M⌉` sites at the size `κ`, in
the mesh `√(κ/M)`, §§61.1, 66.1 [ss:screencheck:1]. The number of sites per unit is `√M` up to two
parts in a hundred, so that `√M` need not be an integer. -/
theorem tile_frame {q : ℕ} [NeZero q] {κ M : ℝ} (hκ : 1 ≤ κ) (hM : 0 < M) (hq : Real.sqrt M ≤ q)
    (hq' : 100 * (q : ℝ) ≤ 102 * Real.sqrt M) (hh : Real.sqrt (κ / M) ≤ κ ^ (-21 : ℝ)) :
    TileFrame κ (Real.sqrt (κ / M)) (κ ^ (-20 : ℝ)) 100 q ⌈8 * Real.sqrt M⌉₊ := by
  have hs : 0 < Real.sqrt κ := Real.sqrt_pos.2 (by linarith)
  have hsM : 0 < Real.sqrt M := Real.sqrt_pos.2 hM
  have h0 : 0 < Real.sqrt (κ / M) := Real.sqrt_pos.2 (by positivity)
  have e : Real.sqrt (κ / M) * Real.sqrt M = Real.sqrt κ := by
    rw [Real.sqrt_div (by linarith), div_mul_cancel₀ _ hsM.ne']
  have c1 := Nat.le_ceil (8 * Real.sqrt M)
  have c2 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 8 * Real.sqrt M)).le
  refine ⟨⟨50, rfl⟩, ⟨h0, hh.trans (Real.rpow_le_one_of_one_le_of_nonpos hκ (by norm_num))⟩,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, Or.inr ⟨rfl, hh⟩⟩
  · push_cast
    nlinarith [mul_le_mul_of_nonneg_left hq h0.le]
  · push_cast
    nlinarith [mul_le_mul_of_nonneg_left hq' h0.le]
  · nlinarith [mul_le_mul_of_nonneg_left c1 h0.le]
  · nlinarith [mul_le_mul_of_nonneg_left c2 h0.le]

/-- The cells of the pins in the core of radius `⌈8 √M⌉` sites, for a net in the frame of §45.1
[sub:packet-1] at the size `κ`. -/
theorem tile_net {q : ℕ} [NeZero q] {κ M d : ℝ} (Cn : ℝ) (hκ : 1 ≤ κ) (hM : 1 ≤ M)
    (hq : Real.sqrt M ≤ q) (hu : edgeU M (4 - d) = κ) (hh : Real.sqrt (κ / M) ≤ κ ^ (-21 : ℝ))
    {J : Type} {pos : J → Fin (100 * q) × Fin (100 * q)} (hc : tileCtr 100 q ∉ Set.range pos)
    (hn : IsCellNet M d (κ ^ (-20 : ℝ))
      {z : Site (Packet.coreSide M) | coreAt 100 q z ∈ Set.range pos}) :
    IsCoreNet κ Cn (Real.sqrt (κ / M)) (κ ^ (-20 : ℝ)) ⌈8 * Real.sqrt M⌉₊ pos := by
  have hq1 : 1 ≤ q := NeZero.one_le
  have hr : ⌈8 * Real.sqrt M⌉₊ ≤ 8 * q := Nat.ceil_le.2 (by push_cast; linarith)
  have key : ∀ w : ZMod (Packet.coreSide M),
      (((Fin.ofNat (100 * q) (((100 / 2 * q : ℕ) : ℤ) + w.valMinAbs).toNat : Fin (100 * q)) : ℕ) :
        ℤ) = (100 / 2 * q : ℕ) + w.valMinAbs := fun w => by
    have h := ZMod.natAbs_valMinAbs_le w
    have h3 : Packet.coreSide M / 2 = ⌈8 * Real.sqrt M⌉₊ := by
      unfold Packet.coreSide
      omega
    rw [h3] at h
    rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  refine Or.inr ⟨rfl, hh, hc, M, d, Packet.coreSide M, inferInstance, coreAt 100 q, ?_, ?_,
    fun z => ⟨key _, key _⟩, hn⟩
  · unfold Packet.coreSide
    omega
  · unfold Packet.packH
    rw [hu]

/-- The geometry of a tile of one hundred units with core radius eight units at the size `k`, in the
mesh `√k / q`. -/
theorem near_frame {q : ℕ} [NeZero q] {k : ℝ} (hk : 1 ≤ k)
    (hq : Real.sqrt k / q ≤ k ^ (-21 : ℝ)) :
    TileFrame k (Real.sqrt (k / (q : ℝ) ^ 2)) (k ^ (-20 : ℝ)) 100 q (8 * q) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have e : Real.sqrt ((q : ℝ) ^ 2) = q := Real.sqrt_sq hq0.le
  have h := tile_frame (q := q) hk (by positivity : 0 < (q : ℝ) ^ 2) e.le (by rw [e]; linarith)
    (by rwa [Real.sqrt_div (by linarith), e])
  have e8 : ⌈8 * Real.sqrt ((q : ℝ) ^ 2)⌉₊ = 8 * q := by
    rw [e]
    exact_mod_cast Nat.ceil_natCast (8 * q)
  rwa [e8] at h

/-- The cells of the pins of the tile of §60. -/
theorem near_net {q : ℕ} [NeZero q] {s : TileScale} {k u D' a' Cn W : ℝ} {p : PinTile 100 q}
    (hk : 1 ≤ k) (hq : Real.sqrt k / q ≤ k ^ (-21 : ℝ)) (h : IsNearTile s k u D' a' Cn W p) :
    IsCoreNet k Cn (Real.sqrt (k / (q : ℝ) ^ 2)) (k ^ (-20 : ℝ)) (8 * q) p.pos := by
  have hq1 : 1 ≤ q := NeZero.one_le
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have e : Real.sqrt ((q : ℝ) ^ 2) = q := Real.sqrt_sq hq0.le
  have h1 : Real.sqrt k ≤ q := by
    have := hq.trans (Real.rpow_le_one_of_one_le_of_nonpos hk (by norm_num))
    rwa [div_le_one hq0] at this
  have h2 : k ≤ 4 * (q : ℝ) ^ 2 := by
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ k), Real.sqrt_nonneg k]
  have h3 := tile_net (q := q) (d := wellD q k) Cn hk (by nlinarith : (1 : ℝ) ≤ (q : ℝ) ^ 2) e.le
    (frame_size hq1 (by linarith) h2).1 (by rwa [Real.sqrt_div (by linarith), e]) h.net.1 h.net.2
  have e8 : ⌈8 * Real.sqrt ((q : ℝ) ^ 2)⌉₊ = 8 * q := by
    rw [e]
    exact_mod_cast Nat.ceil_natCast (8 * q)
  rwa [e8] at h3

/-- The mesh number `⌈e^{Ak}⌉` of §64 has logarithm between `0` and `A k + 1`. -/
private theorem near_mesh_log {A k : ℝ} (hA : 0 < A) (hk : 0 ≤ k) :
    0 ≤ Real.log (meshInv A k) ∧ Real.log (meshInv A k) ≤ A * k + 1 := by
  have h0 : (1 : ℝ) ≤ meshInv A k := by exact_mod_cast (well_meshInv_neZero A k).one_le
  have h1 : (meshInv A k : ℝ) ≤ Real.exp (A * k) + 1 := (Nat.ceil_lt_add_one (Real.exp_pos _).le).le
  have h2 : 1 ≤ Real.exp (A * k) := Real.one_le_exp (by positivity)
  have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  refine ⟨Real.log_nonneg h0, ?_⟩
  rw [Real.log_le_iff_le_exp (by linarith), Real.exp_add]
  nlinarith

/-- The mesh number `⌈e^{Ak}⌉` of §64 is eventually above every power of `k`. -/
private theorem near_mesh_poly {A : ℝ} (hA : 0 < A) (r : ℝ) :
    ∀ᶠ k : ℝ in Filter.atTop, k ^ r ≤ meshInv A k := by
  have hlim : Filter.Tendsto (fun k : ℝ => k ^ r * Real.exp (-A * k)) Filter.atTop (nhds 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero r A hA
  filter_upwards [hlim.eventually (gt_mem_nhds one_pos), Filter.eventually_gt_atTop 0] with k h1 hk
  refine le_trans ?_ (Nat.le_ceil _)
  have : Real.exp (-A * k) * Real.exp (A * k) = 1 := by
    rw [← Real.exp_add]
    simp
  nlinarith [Real.exp_pos (A * k), Real.rpow_pos_of_pos hk r]

/-- The parameters of the tile of §60 that enter the setting of the screen. -/
private theorem near_fields (A k u a₀ Bch CΘ C₀ : ℝ) :
    (nearTile A k u a₀ Bch CΘ C₀).M = (meshInv A k : ℝ) ^ 2 ∧
      (nearTile A k u a₀ Bch CΘ C₀).E = meshEnergy (meshInv A k : ℝ)⁻¹ u ∧
      (nearTile A k u a₀ Bch CΘ C₀).v = k ^ 2 ∧
      (nearTile A k u a₀ Bch CΘ C₀).p = Real.exp (-k ^ (9 / 10 : ℝ)) ∧
      (nearTile A k u a₀ Bch CΘ C₀).rc = 8 * meshInv A k ∧
      (nearTile A k u a₀ Bch CΘ C₀).Bch = Bch := by
  simp only [nearTile, and_self]

/-- The tile of §60 in the setting of the screen, §61.1 [ss:screencheck:1] and the charts of §61.2
[ss:screencheck:2]: the mesh and the energy have exponents at most `(2A + 2) k` for every bounded
shifted energy of either sign, and the fine regime holds at the precision `k²` for every power
`B`. -/
theorem near_setting (A U C D' a' W a₀ Bch CΘ C₀ B Cs κ₀ : ℝ) (hA : 0 < A) (ha' : 0 ≤ a') :
    ∃ k₀ : ℝ, ∀ k u : ℝ, k₀ ≤ k → |u| ≤ U → ∀ p : PinTile 100 (meshInv A k),
      let s := nearTile A k u a₀ Bch CΘ C₀
      IsNearTile s k u D' a' 42 W p → ∀ ν : Measure ℝ, IsProbabilityMeasure ν →
      (∀ᵐ y ∂ν, |y| ≤ s.R) → ∀ (m : ℕ) [NeZero m], ((100 * m : ℕ) : ℝ) ≤ Real.exp (C * k) →
        TileSetting κ₀ (2 * A + 2) (C + A + 1) 1 D' a' 42 W k (k ^ (-20 : ℝ)) m s p ν ∧
          AuxRegime B Cs k (k ^ (-20 : ℝ)) s.M s.E := by
  obtain ⟨k₁, -, hreg⟩ := near_regime A (max B 1) hA (lt_max_of_lt_right one_pos)
  obtain ⟨k₂, hpoly⟩ := Filter.eventually_atTop.1
    ((near_mesh_poly hA 22).and (near_mesh_poly hA 1))
  refine ⟨max (max k₁ k₂) (max (max κ₀ U) 2), ?_⟩
  intro k u hk hu p s hp ν hν hR m _ hm
  simp only [max_le_iff] at hk
  obtain ⟨⟨hk1, hk2⟩, ⟨hk3, hk4⟩, hk5⟩ := hk
  have k0 : 0 < k := by linarith
  obtain ⟨q22, q1⟩ := hpoly k hk2
  rw [Real.rpow_one] at q1
  obtain ⟨r1, r2, r3, -⟩ := hreg k u a₀ CΘ C₀ hk1 (hu.trans hk4)
  have hq0 : (0 : ℝ) < meshInv A k := by linarith
  obtain ⟨hM, hE, -, hP, hrc, -⟩ := near_fields A k u a₀ Bch CΘ C₀
  have hl := near_mesh_log hA k0.le
  have hsq : Real.sqrt k ≤ k := Real.sqrt_le_iff.2 ⟨k0.le, by nlinarith⟩
  have hh : Real.sqrt k / meshInv A k ≤ k ^ (-21 : ℝ) := by
    have h1 : 0 < k ^ (22 : ℝ) := by positivity
    have h5 : k ^ (-21 : ℝ) = k / k ^ (22 : ℝ) := by
      rw [show (-21 : ℝ) = 1 - 22 by norm_num, Real.rpow_sub k0, Real.rpow_one]
    rw [h5]
    gcongr
  have hen : |4 - s.E| * s.M ≤ (2 * A + 2) * k := by
    have hpi := Real.pi_gt_three
    have h1 : (4 - s.E) * s.M = u - Real.log (meshInv A k) / (2 * Real.pi) := by
      rw [hE, hM, meshEnergy, one_div, inv_inv]
      field_simp
      ring
    have h2 : Real.log (meshInv A k) / (2 * Real.pi) ≤ A * k + 1 :=
      (div_le_self hl.1 (by linarith)).trans hl.2
    have h3 : 0 ≤ Real.log (meshInv A k) / (2 * Real.pi) := div_nonneg hl.1 (by positivity)
    have h4 := abs_le.1 (hu.trans hk4)
    have hM0 : 0 ≤ s.M := by
      rw [hM]
      positivity
    rw [show |4 - s.E| * s.M = |(4 - s.E) * s.M| by rw [abs_mul, abs_of_nonneg hM0], h1, abs_le]
    constructor <;> nlinarith [mul_pos hA k0]
  refine ⟨⟨hk3, ⟨?_, ?_⟩, ⟨?_, hen⟩, ?_, ?_, ?_, ?_, ?_, hν, hR⟩, ?_⟩
  · rw [hM]
    nlinarith
  · rw [hM]
    nlinarith
  · rw [hM, Real.log_pow]
    push_cast
    nlinarith
  · rw [hP, one_mul]
  · rw [hM, hrc]
    exact near_frame (by linarith) hh
  · have h1 : (meshInv A k : ℝ) ≤ Real.exp (A * k + 1) :=
      (Real.log_le_iff_le_exp hq0).1 hl.2
    have h2 : Real.exp (C * k) * Real.exp (A * k + 1) ≤ Real.exp ((C + A + 1) * k) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith)
    rw [Nat.cast_mul]
    exact (mul_le_mul hm h1 hq0.le (Real.exp_pos _).le).trans h2
  · refine pinLaw_tilePins (hp.law.mono (Real.exp_le_exp.2 (neg_le_neg ?_)) le_rfl)
    gcongr
    nlinarith
  · rw [hM, hrc]
    exact near_net (by linarith) hh hp
  · obtain ⟨tM, tE, tv, -, -, tB⟩ := near_fields A k u a₀ (max B 1) CΘ C₀
    rw [TileScale.IsFine, TileScale.chartN, TileScale.chartK, tM, tv, tB] at r1
    rw [tM, tv] at r2
    rw [tM, tE, tv] at r3
    rw [hM, hE]
    refine Or.inr ⟨rfl, k ^ 2, by nlinarith, le_rfl, r2, r3, ?_⟩
    have v1 : (1 : ℝ) ≤ k ^ 2 := by nlinarith
    have v0 : (0 : ℝ) < k ^ 2 := by positivity
    have hB : B ≤ max B 1 := le_max_left _ _
    rw [← Real.rpow_mul v0.le, ← Real.rpow_mul v0.le,
      show 12 * max B 1 * (100000 : ℝ) = 1200000 * max B 1 by ring,
      show 12 * max B 1 * (-2 : ℝ) = -(24 * max B 1) by ring] at r1
    refine (Real.rpow_le_rpow_of_exponent_le v1 (by linarith)).trans (r1.trans ?_)
    exact_mod_cast Nat.floor_le_floor (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le v1 (by linarith)) (Real.sqrt_nonneg _))

end AndersonEdge
