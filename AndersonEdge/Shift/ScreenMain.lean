module

public import AndersonEdge.Screen.Layers
public import AndersonEdge.Shift.NearTile
public import AndersonEdge.Shift.ScreenSetting
public import AndersonEdge.Shift.ScreenUnits
public import AndersonEdge.Well.Assembly

/-!
# The screen at the auxiliary spacing

The screen of §61 [screencheck] for a tile with pins at a free size, for the tile of §60, and the
existence of the tile of §§60–65 with its incident average and its screen.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge

open Screen Well Anderson2D.Transmission

/-- Three comparisons of sizes at large `κ` for the layers and the fourth moment of §61.3
[ss:screencheck:3]. -/
private theorem screenMain_size_rows (C c η : ℝ) (hc : 0 < c) (hη : 0 < η) :
    ∃ κ₀ : ℝ, 2 ≤ κ₀ ∧ ∀ κ : ℝ, κ₀ ≤ κ →
    let Pe := c * κ ^ (9 / 10 : ℝ)
    4 * (5 * κ) ^ 4 ≤ Real.exp ((8 + η) * Pe) ∧
      4 * κ ^ 4 * (256 + 346 * Real.exp ((2 + η / 16) * Pe) ^ 4 + 1) ≤
        Real.exp ((8 + η) * Pe) ∧
      ∀ m : ℝ, 1 ≤ m → m ≤ Real.exp (C * κ) → (m + 1) ^ 4 * Real.exp (-((4 * C + 4) * κ)) ≤ 1 := by
  have h1 : ∀ᶠ κ : ℝ in Filter.atTop,
      2500 * κ ^ 4 ≤ Real.exp (c * (η / 2) * κ ^ (9 / 10 : ℝ)) := by
    have h := (isLittleO_pow_exp_pos_mul_atTop (k := 5) (b := c * (η / 2))
      (by positivity)).comp_tendsto (tendsto_rpow_atTop (show (0 : ℝ) < 9 / 10 by norm_num))
    have h' := h.bound (show (0 : ℝ) < 1 / 2500 by norm_num)
    filter_upwards [h', Filter.eventually_ge_atTop 1] with κ h2 h3
    have h0 : 0 ≤ κ := by linarith
    simp only [Function.comp_apply, Real.norm_eq_abs, Real.abs_exp] at h2
    rw [abs_of_nonneg (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul h0] at h2
    have h4 : κ ^ 4 ≤ κ ^ ((9 / 10 : ℝ) * (5 : ℕ)) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le h3 (by norm_num)
    linarith
  obtain ⟨κ₁, h1⟩ := Filter.eventually_atTop.1 h1
  refine ⟨max κ₁ 2, le_max_right _ _, fun κ hκ => ?_⟩
  intro Pe
  have k2 : 2 ≤ κ := (le_max_right _ _).trans hκ
  have h2 := h1 κ ((le_max_left _ _).trans hκ)
  have hPe : 0 ≤ Pe := by positivity
  have e1 : c * (η / 2) * κ ^ (9 / 10 : ℝ) = η / 2 * Pe := by
    simp only [Pe]
    ring
  rw [e1] at h2
  have hX : 1 ≤ Real.exp ((8 + η / 4) * Pe) := Real.one_le_exp (by positivity)
  have e2 : Real.exp ((2 + η / 16) * Pe) ^ 4 = Real.exp ((8 + η / 4) * Pe) := by
    rw [← Real.exp_natCast_mul]
    exact congrArg Real.exp (by push_cast; ring)
  have h3 : Real.exp (η / 2 * Pe) * Real.exp ((8 + η / 4) * Pe) ≤ Real.exp ((8 + η) * Pe) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith [mul_nonneg hη.le hPe]
  have h4 : 0 ≤ κ ^ 4 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · calc 4 * (5 * κ) ^ 4 = 2500 * κ ^ 4 * 1 := by ring
      _ ≤ Real.exp (η / 2 * Pe) * Real.exp ((8 + η / 4) * Pe) := by gcongr
      _ ≤ _ := h3
  · rw [e2]
    refine le_trans ?_ h3
    calc 4 * κ ^ 4 * (256 + 346 * Real.exp ((8 + η / 4) * Pe) + 1)
        ≤ 4 * κ ^ 4 * (603 * Real.exp ((8 + η / 4) * Pe)) := by gcongr; linarith
      _ ≤ 2500 * κ ^ 4 * Real.exp ((8 + η / 4) * Pe) := by
          nlinarith [mul_nonneg h4 (by linarith : 0 ≤ Real.exp ((8 + η / 4) * Pe))]
      _ ≤ _ := by gcongr
  · intro m hm1 hm
    have h5 : m + 1 ≤ Real.exp ((C + 1) * κ) := by
      have h6 : 2 ≤ Real.exp κ := by linarith [Real.add_one_le_exp κ]
      rw [add_mul, one_mul, Real.exp_add]
      nlinarith [Real.exp_pos (C * κ)]
    calc (m + 1) ^ 4 * Real.exp (-((4 * C + 4) * κ))
        ≤ Real.exp ((C + 1) * κ) ^ 4 * Real.exp (-((4 * C + 4) * κ)) := by gcongr
      _ = 1 := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_eq_one_iff]
        push_cast
        ring

/-- The screen of §§61, 66 for a tile with pins at the size `κ` and marks of mass and strength
`e^{-c κ^{0.9}}`, for a pure law, every law of central shifts and every number of tiles: the layer
profile and the fourth moment with loss `e^{(2+η) c κ^{0.9}}` of one layer and additive error
`e^{-D κ}`. The order of the constants is that of §51 [sec:screen]. -/
theorem tile_screen : ∀ Λ C c D η : ℝ, 0 < Λ → 0 < c → 0 < D → 0 < η →
    ∃ D₁ a₁ : ℝ, 0 < D₁ ∧ 0 < a₁ ∧ ∀ D' a' : ℝ, D₁ ≤ D' → a₁ ≤ a' → ∃ B₁ : ℝ, ∀ B : ℝ, B₁ ≤ B →
    ∀ Cs Cn : ℝ, 7 ≤ Cn → ∃ W₀ : ℝ, ∀ W : ℝ, W₀ ≤ W → ∃ κ₀ : ℝ, ∀ (κ ρ l : ℝ) (b q m : ℕ)
    [NeZero b] [NeZero q] [NeZero m] (s : TileScale) (p : PinTile b q) (ν : Measure ℝ),
    TileSetting κ₀ Λ C c D' a' Cn W κ ρ m s p ν → AuxRegime B Cs κ ρ s.M s.E → s.p' = 0 →
    0 ≤ l → l * b ≤ κ →
      LayerScreen s p.toTile ν m l (c * κ ^ (9 / 10 : ℝ)) η (Real.exp (-(D * κ))) := by
  intro Λ C c D η hΛ hc hD hη
  obtain ⟨κ₁, hκ₁, hrows⟩ := screenMain_size_rows C c η hc hη
  set Df := max (D + 2) (4 * C + 4) with hDf
  have hDf1 : D + 2 ≤ Df := le_max_left _ _
  have hDf2 : 4 * C + 4 ≤ Df := le_max_right _ _
  obtain ⟨D₁, a₁, hD₁, ha₁, H⟩ :=
    layer_decay Λ C c Df (η / 16) hΛ hc (by linarith) (by positivity)
  refine ⟨D₁, a₁, hD₁, ha₁, fun D' a' hD' ha' => ?_⟩
  obtain ⟨B₁, H⟩ := H D' a' hD' ha'
  refine ⟨B₁, fun B hB Cs Cn hCn => ?_⟩
  obtain ⟨W₀, H⟩ := H B hB Cs Cn hCn
  refine ⟨W₀, fun W hW => ?_⟩
  obtain ⟨κ₂, H⟩ := H W hW
  refine ⟨max κ₁ κ₂, ?_⟩
  intro κ ρ l b q m _ _ _ s p ν hS hreg hp hl hlb
  have hκ1 : κ₁ ≤ κ := (le_max_left _ _).trans hS.size
  have k2 : 2 ≤ κ := hκ₁.trans hκ1
  obtain ⟨r1, r2, r3⟩ := hrows κ hκ1
  set Pe := c * κ ^ (9 / 10 : ℝ) with hPe
  have hPe0 : 0 ≤ Pe := by positivity
  have hlb0 : 0 ≤ l * b := by positivity
  by_cases hm : m ≤ 9
  · refine small_screen hS.pins.tile hS.prob hS.range hm hl (Real.exp_pos _).le (le_trans ?_ r1)
    gcongr
  have H' := H κ ρ b q m s p ν { hS with size := (le_max_right _ _).trans hS.size } hreg
    (by omega)
  have hloss : Real.exp (-((2 + η) * Pe)) ≤ Real.exp (-((2 + η / 16) * Pe)) :=
    Real.exp_le_exp.2 (by nlinarith [mul_nonneg hη.le hPe0])
  have hexp : ∀ k : ℕ, 4 ≤ k → Real.exp (-((k - 3 : ℝ) * Real.exp (-((2 + η / 16) * Pe)))) ≤
      Real.exp (-((k - 3 : ℝ) * Real.exp (-((2 + η) * Pe)))) := fun k hk => by
    have : (4 : ℝ) ≤ k := by exact_mod_cast hk
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    gcongr
    linarith
  have herr : 4 * Real.exp (-(Df * κ)) ≤ Real.exp (-(D * κ)) := by
    have h1 : (2 : ℝ) ^ 2 ≤ Real.exp 1 ^ 2 := by
      gcongr
      linarith [Real.add_one_le_exp (1 : ℝ)]
    have h2 : Real.exp 1 ^ 2 ≤ Real.exp ((Df - D) * κ) := by
      rw [← Real.exp_natCast_mul]
      refine Real.exp_le_exp.2 ?_
      push_cast
      nlinarith
    have h3 : Real.exp (-(D * κ)) = Real.exp ((Df - D) * κ) * Real.exp (-(Df * κ)) := by
      rw [← Real.exp_add]
      exact congrArg Real.exp (by ring)
    rw [h3]
    gcongr
    linarith
  have hlay : ∀ c' : Site m, ∀ k : ℕ, 4 ≤ k → farPower p.toTile s ν 0 (centreSite b q m c') k ≤
      Real.exp (-((k - 3 : ℝ) * Real.exp (-((2 + η / 16) * Pe)))) + Real.exp (-(Df * κ)) :=
    fun c' k hk => H' 0 _ _ (Or.inl ⟨rfl, rfl, c', rfl⟩) k (by omega) (Or.inl rfl)
  refine ⟨fun c' => ?_, fun c' k hk => ?_, fun x y k hk hxy => ?_⟩
  · refine (unit_moment hS.pins.tile hp hS.prob hS.range c' hl
      (A₁ := Real.exp ((2 + η / 16) * Pe)) (Real.one_le_exp (by positivity)) (Real.exp_pos _).le
      fun k hk => by rw [div_eq_mul_inv, ← Real.exp_neg]; exact hlay c' k hk).trans
      (le_trans ?_ r2)
    have hbq : (m : ℝ) ≤ Real.exp (C * κ) := by
      refine le_trans ?_ hS.sites
      have : 1 ≤ b * q := Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne b))
        (Nat.pos_of_ne_zero (NeZero.ne q))
      exact_mod_cast (by nlinarith : m ≤ b * m * q)
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    have h5 : ((m : ℝ) + 1) ^ 4 * Real.exp (-(Df * κ)) ≤ 1 := by
      refine le_trans ?_ (r3 m hm1 hbq)
      gcongr
    gcongr
  · refine (unit_layer hS.pins.tile hp hS.prob hS.range c' (by omega)).trans ?_
    linarith [hlay c' k hk, hexp k hk]
  · have hb : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne b)
    have hne : x ≠ y := by
      rintro rfl
      have h0 : unitDist x x = 0 := by simp [unitDist, torusDist, cyclicDist]
      rw [h0] at hxy
      nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have hd : k + 1 ≤ torusDist (tileOf b q m y) (tileOf b q m x) := by
      have h1 := lt_of_mul_lt_mul_right (hxy.trans_lt (unitDist_lt x y)) hb.le
      have h2 : k + 1 < torusDist (tileOf b q m y) (tileOf b q m x) + 1 := by exact_mod_cast h1
      omega
    refine (unit_probes hS.pins.tile hp hS.prob hS.range x y (by omega) hxy).trans ?_
    have := H' _ x y (Or.inr ⟨hne, rfl⟩) k (by omega) (Or.inr hd)
    linarith [hexp k hk, Real.exp_pos (-(Df * κ))]

/-- The screen of §61 for every tile with pins of §60, as a property: the exceptional exponent and
the accuracy, then `Bch`, then `CΘ`, `C₀`, then `W`, then `k` are above bounds that may depend on
all earlier constants. -/
def NearScreen (A U C D η a₀ : ℝ) : Prop :=
  ∃ D₁ a₁ : ℝ, ∀ D' a' : ℝ, D₁ ≤ D' → a₁ ≤ a' → ∃ Bs : ℝ, ∀ Bch : ℝ, Bs ≤ Bch → ∃ Cs : ℝ,
    ∀ CΘ C₀ : ℝ, Cs ≤ CΘ → Cs ≤ C₀ → ∃ Ws : ℝ, ∀ W : ℝ, Ws ≤ W → ∃ ks : ℝ, ∀ k u : ℝ, ks ≤ k →
    |u| ≤ U → ∀ p : PinTile 100 (meshInv A k),
      let s := nearTile A k u a₀ Bch CΘ C₀
      IsNearTile s k u D' a' 42 W p → ∀ ν : Measure ℝ, IsCentralShift 3 (k ^ (-C₀)) s.p s.R ν →
        ∀ (m : ℕ) [NeZero m], ((100 * m : ℕ) : ℝ) ≤ Real.exp (C * k) →
          LayerScreen s p.toTile ν m 1 (k ^ (9 / 10 : ℝ)) η (Real.exp (-(D * k)))

/-- The screen of §61 [screencheck] at one precision for the tile of §60, for every exponent `A` of
the mesh, every bound `U` of the shifted energy, every side exponent `C`, every error exponent `D`
and every loss `η`. -/
theorem near_screen (A U C D η a₀ : ℝ) (hA : 0 < A) (hD : 0 < D) (hη : 0 < η) :
    NearScreen A U C D η a₀ := by
  obtain ⟨D₁, a₁, -, ha₁, H⟩ := tile_screen (2 * A + 2) (C + A + 1) 1 D η (by positivity)
    one_pos hD hη
  refine ⟨D₁, a₁, fun D' a' hD' ha' => ?_⟩
  obtain ⟨B₁, H⟩ := H D' a' hD' ha'
  refine ⟨0, fun Bch _ => ⟨0, fun CΘ C₀ _ _ => ?_⟩⟩
  obtain ⟨W₀, H⟩ := H B₁ le_rfl 0 42 (by norm_num)
  refine ⟨W₀, fun W hW => ?_⟩
  obtain ⟨κ₀, H⟩ := H W hW
  obtain ⟨k₀, hset⟩ := near_setting A U C D' a' W a₀ Bch CΘ C₀ B₁ 0 (max κ₀ 100) hA
    (ha₁.le.trans ha')
  refine ⟨k₀, ?_⟩
  intro k u hk hu p s hp ν hν m _ hm
  obtain ⟨h1, h2⟩ := hset k u hk hu p hp ν hν.prob hν.support m hm
  have hp' : s.p' = 0 := by simp only [s, nearTile]
  have h3 := H k _ 1 100 _ m s p ν { h1 with size := (le_max_left _ _).trans h1.size } h2 hp'
    zero_le_one (by
      have := (le_max_right _ _).trans h1.size
      push_cast
      linarith)
  rwa [one_mul] at h3

/-- The tile of §60 with its incident average (§60.4) and its screen (§61): the premises
`IsTileLaw` and `LocalIncident` of the clock at bounded shifted energy, and the time-zero bounds on
which its other premises rest. The chart powers, `C₀` and the threshold on `k` come after all other
constants; the tile comes before the central shift law, the side, the residual fraction and the
number of pieces. -/
theorem near_tile_exists {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (A U C Cs D ξ η a₀ : ℝ) (hA : 0 < A)
    (hC : 1 ≤ C) (hCs : 0 < Cs) (hD : 0 < D) (hξ : 0 < ξ) (hη : 0 < η) (hη' : η ≤ 1 / 2)
    (ha₀ : 1 < a₀) :
    ∃ Bch CΘ C₀ k₀ : ℝ, 0 < Bch ∧ 13 ≤ C₀ ∧ ∀ k u : ℝ, k₀ ≤ k → |u| ≤ U →
      ∃ t : Tile 100 (meshInv A k),
        NearPar.Good ⟨A, C, Cs, D, ξ, η, a₀, Bch, CΘ, C₀⟩ χ k u t := by
  obtain ⟨D₁, a₁, hS⟩ := near_screen A U C D η a₀ hA hD hη
  obtain ⟨D', a', hD', ha', B₁, hB₁, hP⟩ := near_pinned hχ A U D ξ a₀ hA hD hξ ha₀ D₁ a₁
  obtain ⟨Bs, hS⟩ := hS D' a' hD' ha'
  obtain ⟨Cm, hCm, hP⟩ := hP (max B₁ Bs) (le_max_left _ _)
  obtain ⟨Cs', hS⟩ := hS (max B₁ Bs) (le_max_right _ _)
  obtain ⟨W₀, hP⟩ := hP (max Cm Cs') (max Cm Cs') (le_max_left _ _) (le_max_left _ _)
  obtain ⟨Ws, hS⟩ := hS (max Cm Cs') (max Cm Cs') (le_max_right _ _) (le_max_right _ _)
  obtain ⟨k₁, hP⟩ := hP (max W₀ Ws) (le_max_left _ _)
  obtain ⟨k₂, hS⟩ := hS (max W₀ Ws) (le_max_right _ _)
  refine ⟨max B₁ Bs, max Cm Cs', max Cm Cs', max k₁ k₂, lt_max_of_lt_left hB₁,
    hCm.trans (le_max_left _ _), fun k u hk hu => ?_⟩
  obtain ⟨p, hp, ht, hI⟩ := hP k u ((le_max_left _ _).trans hk) hu
  exact ⟨p.toTile, ht, hξ, fun τ hτ hτ1 n hn => hI τ ((Real.exp_pos _).trans_le hτ) hτ1 n hn,
    fun ν hν m _ hm => hS k u ((le_max_right _ _).trans hk) hu p hp ν hν m hm⟩

end AndersonEdge
