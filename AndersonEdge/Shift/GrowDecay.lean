module

public import AndersonEdge.Removal.Decay
public import AndersonEdge.Shift.GrowStart
public import AndersonEdge.Shift.GrowTile
public import AndersonEdge.Shift.Closing

/-!
# The end of the clock at growing shifted energy

Proposition 29 [pr:decay] for the late law of §66.3, with the order of the constants of the text,
and (65.4) [disp:last-scale:4] on the completed law.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

noncomputable section

namespace AndersonEdge

open Anderson2D.Transmission Anderson2D.Variation

/-- The parameters of the late law do not depend on the constants of the tile properties (§66.1). -/
private theorem growDecay_scale (c : GrowPar) (a u : ℝ) :
    c.scale a u = growTile a u c.η c.a₀ c.Bch c.CΘ c.C₀ := by
  simp only [GrowPar.scale]

/-- The cutoff of the shifts, `A_* = u^{-C₀}` (§66.1). -/
private theorem growDecay_cut (c : GrowPar) (u : ℝ) : c.cut u = u ^ (-c.C₀) := by
  simp only [GrowPar.cut]

/-- A tile with the properties of §66.1 at the additive exponent `D'` has them at every smaller
exponent `D`. -/
private theorem growDecay_good_mono {χ : ℝ → ℝ} {A C Cs D D' ξ η a₀ Bch CΘ C₀ a u : ℝ}
    [NeZero ⌈1 / a⌉₊] {t : Tile 100 ⌈1 / a⌉₊} (hu : 0 ≤ u) (hD : D ≤ D')
    (H : GrowPar.Good ⟨A, C, Cs, D', ξ, η, a₀, Bch, CΘ, C₀⟩ χ a u t) :
    GrowPar.Good ⟨A, C, Cs, D, ξ, η, a₀, Bch, CΘ, C₀⟩ χ a u t := by
  simp only [GrowPar.Good, growDecay_scale, growDecay_cut] at H ⊢
  exact IsGoodTile.mono_exp hu hD H

/-- §66.3: the energy at the end of the clock at growing shifted energy. `C_in` of the early law is
numerical, `C_T`, `C_N`, `C_τ` depend on it and on `ε₀` and precede `A`. -/
theorem grow_decay {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (ε₀ : ℝ) (hε : 0 < ε₀) :
    ∃ CT CN Cs : ℝ, 1 ≤ CT ∧ 100 * (4 + CT) ≤ CN ∧ Cs = 1000 * 10 ^ 6 * (CT + 2 * CN + 1) ∧
    ∀ A D ξ η a₀ : ℝ, 2 * Real.pi + 1 ≤ A → 9 * CN ≤ D → 0 < ξ → 0 < η → η ≤ 1 / 4 → 1 < a₀ →
    ∃ Bch CΘ C₀ u₀ : ℝ, 0 < Bch ∧ 13 ≤ C₀ ∧
    let c : GrowPar := ⟨A, CN + 1, Cs, D, ξ, η, a₀, Bch, CΘ, C₀⟩
    ∀ (a u : ℝ) [NeZero ⌈1 / a⌉₊], u₀ ≤ u → c.Mesh a u →
    ∃ t : Tile 100 ⌈1 / a⌉₊, c.Good χ a u t ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
        let s := c.scale a u
        let τ := Real.exp (-(Cs * u))
        (tileRemoval χ s (c.cut u) τ t (cutShift χ (c.cut u) s.p τ n s.R)
          (lastTiles CN u) n).energy (CT * u) ≤ ε₀ := by
  -- the numerical coefficient of the early law, then the clock and the side of Proposition 29
  obtain ⟨Cin, hCin, hstart⟩ := grow_start hχ
  obtain ⟨CT, CN, hCT, hCN, hrem⟩ := removal_decay hχ (3 * Cin + 1) (3 * Cin + 1) 1 ε₀
    (by positivity) (by positivity) one_pos hε
  obtain ⟨K₁, hrem⟩ := hrem CN le_rfl
  set Cs : ℝ := 1000 * 10 ^ 6 * (CT + 2 * CN + 1) with hCs
  obtain ⟨K₂, hinp⟩ := grow_inputs hχ CT CN Cs hCT hCN le_rfl
  have hCN5 : 500 ≤ CN := by linarith
  have hCspos : 0 < Cs := by positivity
  have hCsT : 2 * CT ≤ Cs := by rw [hCs]; nlinarith
  refine ⟨CT, CN, Cs, hCT, hCN, rfl, fun A D ξ η a₀ hA hD hξ hη hη' ha₀ => ?_⟩
  obtain ⟨D₁, hstart⟩ := hstart A (CN + 1) hA (by linarith)
  have hD0 : 0 < D := by linarith
  have hπ := Real.pi_gt_three
  -- the tile is built at the exponent `max D D₁` and then used at `D`
  obtain ⟨Bch, CΘ, C₀, k₁, hBch, hC₀, htile⟩ := grow_tile_exists hχ A (CN + 1) Cs (max D D₁) ξ η a₀
    hA (by linarith) hCspos (lt_max_of_lt_left hD0) hξ hη hη' ha₀
  have hval : GrowPar.Valid ⟨A, CN + 1, Cs, max D D₁, ξ, η, a₀, Bch, CΘ, C₀⟩ :=
    ⟨hA, show 1 ≤ CN + 1 by linarith, hCspos, lt_max_of_lt_left hD0, hξ, ⟨hη, hη'⟩, ha₀, hBch, hC₀⟩
  obtain ⟨k₂, hstart⟩ := hstart ⟨A, CN + 1, Cs, max D D₁, ξ, η, a₀, Bch, CΘ, C₀⟩ rfl rfl
    (le_max_right _ _) hval
  obtain ⟨k₃, hterm⟩ := terminal_bound hχ (A + 1) CT (by linarith) hCT
  obtain ⟨k₄, hsm⟩ := strength_small C₀
  refine ⟨Bch, CΘ, C₀, max (max (max k₁ k₂) (max k₃ k₄)) (max (max K₁ K₂) 2), hBch, hC₀, ?_⟩
  intro c a u _ hk hmesh
  simp only [max_le_iff] at hk
  obtain ⟨⟨⟨hk1, hk2⟩, hk3, hk4⟩, ⟨hK1, hK2⟩, hk22⟩ := hk
  obtain ⟨t, ht⟩ := htile a u hk1 hmesh
  have hk0 : 0 < u := by linarith
  have hkone : 1 ≤ u := by linarith
  refine ⟨t, growDecay_good_mono hk0.le (le_max_left _ _) ht, ?_⟩
  obtain ⟨ha0, ha2, ha3⟩ := hmesh
  have ha3' : Real.log (1 / a) ≤ A * u + 1 := ha3
  have ha1 : a ≤ 1 := by
    by_contra h
    push Not at h
    have h1 : Real.log (1 / a) ≤ 0 :=
      Real.log_nonpos (by positivity) (by rw [div_le_one ha0]; exact h.le)
    nlinarith
  obtain ⟨hA0, hR4, hR10, hR3⟩ := cut_facts hk22 hC₀
  obtain ⟨hN1, hN2, hN3, hN4, hN5⟩ := last_side hCN5 hkone
  -- the late law, common to both exponents
  set s₀ : TileScale := growTile a u η a₀ Bch CΘ C₀ with hs₀
  set τ := Real.exp (-(Cs * u)) with hτ
  have hsmall : 4 * s₀.p ≤ u ^ (-C₀) := by
    refine le_trans ?_ (hsm u hk4)
    have h9 : 0 ≤ u ^ (9 / 10 : ℝ) := by positivity
    have : s₀.p ≤ Real.exp (-u ^ (9 / 10 : ℝ)) := Real.exp_le_exp.2 (by linarith)
    linarith
  have hrc : s₀.rc ≤ 8 * ⌈1 / a⌉₊ := by
    have h : s₀.rc = ⌈8 / a⌉₊ := by simp only [hs₀, growTile]
    rw [h]
    refine Nat.ceil_le.2 ?_
    have := Nat.le_ceil (1 / a)
    push_cast
    calc 8 / a = 8 * (1 / a) := by ring
      _ ≤ _ := by gcongr
  have hstart := hstart a u hk2 ⟨ha0, ha2, ha3⟩ t ht
  simp only [GrowPar.Good, growDecay_scale, growDecay_cut, ← hs₀] at ht hstart
  obtain ⟨n₀, hrem⟩ := hrem u hK1 (100 * lastTiles CN u) s₀.p (u ^ (-C₀)) τ
  have hτ1 : τ ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hτT : τ ≤ Real.exp (-(2 * (CT * u))) := Real.exp_le_exp.2 (by nlinarith)
  refine ⟨max n₀ 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  intro s τ'
  have hsc : s = s₀ := by simp only [s, c, growDecay_scale, hs₀]
  have hcut : c.cut u = u ^ (-C₀) := by simp only [c, growDecay_cut]
  have hτ' : τ' = τ := by simp only [τ', hτ]
  rw [hsc, hcut, hτ']
  have hν := cutShift_isCentralShift hχ (A := u ^ (-C₀)) (σ := s₀.p) (τ := τ) (R := s₀.R) (n := n)
    (Real.exp_pos _) hsmall (Real.exp_pos _) hτ1 hn1 hR4
  obtain ⟨h1, h2, h3⟩ := hstart _ hν (lastTiles CN u) hN4 hN3
  have hap := hterm u a u hk3 ha0 ha1 (by nlinarith) (by rw [abs_of_pos hk0]; nlinarith)
    ⌈1 / a⌉₊ (lastTiles CN u) n s₀
    (u ^ (-C₀)) τ t _ rfl rfl rfl rfl hrc hR10 hR3 hA0 hsmall (Real.exp_pos _) hτT hn1 ht.law
    hν.prob hν.support
  have htb : TimeBounds (tileRemoval χ s₀ (u ^ (-C₀)) τ t (cutShift χ (u ^ (-C₀)) s₀.p τ n s₀.R)
      (lastTiles CN u) n) u (3 * Cin + 1) (3 * Cin + 1) 1 (CT * u) ⌈Real.exp u⌉₊ :=
    timeBounds_of_start ht.law rfl hn1 h1 (h2 hN5) h3 hap
  exact hrem _ rfl rfl rfl rfl ((le_max_left _ _).trans hn)
    (hinp u hK2 a Cin 1 (max D D₁) ξ η a₀ Bch CΘ C₀ (lastTiles CN u) n ha0 ha2 rfl
      (hD.trans (le_max_left _ _)) hξ hn1 t _ ht.law hν (ht.incident τ le_rfl hτ1 n hn1) htb)

/-- (65.4) [disp:last-scale:4] with `B₀ = 10⁶` on the completed late law of §66.3. -/
theorem grow_complete {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) :
    ∃ CT CN Cs Cout : ℝ, 1 ≤ CT ∧ 100 * (4 + CT) ≤ CN ∧
      Cs = 1000 * 10 ^ 6 * (CT + 2 * CN + 1) ∧ 0 < Cout ∧
    ∀ A ξ η a₀ : ℝ, 2 * Real.pi + 1 ≤ A → 0 < ξ → 0 < η → η ≤ 1 / 4 → 1 < a₀ →
    ∃ D Bch CΘ C₀ u₀ : ℝ, 0 < Bch ∧ 13 ≤ C₀ ∧
    let c : GrowPar := ⟨A, CN + 1, Cs, D, ξ, η, a₀, Bch, CΘ, C₀⟩
    ∀ (a u : ℝ) [NeZero ⌈1 / a⌉₊], u₀ ≤ u → c.Mesh a u →
    let s := c.scale a u
    let τ := Real.exp (-(Cs * u))
    let q := ⌈1 / a⌉₊
    let m := lastTiles CN u
    let N : ℝ := (100 * m : ℕ)
    ∃ t : Tile 100 q, t.IsTileLaw s ∧ ∃ n₀ : ℕ, ∀ (n : ℕ) (i j : Site (100 * m * q)), n₀ ≤ n →
      tilePos 100 q m i ∉ tileSquare 100 q (s.rc + 4 * q) →
      tilePos 100 q m j ∉ tileSquare 100 q (s.rc + 4 * q) → N / 20 ≤ unitDist i j →
      ∫ ω, ‖maskState s τ t (probeStr (N ^ (-2 : ℝ)) {i, j}) ∅ (fun _ => 0) ω i j‖ ^ (1 / 2 : ℝ)
          ∂fullLaw χ s (c.cut u) τ t (cutShift χ (c.cut u) s.p τ n s.R) m n ≤
        Cout * N ^ (-(10 ^ 6 + 1) : ℝ) := by
  obtain ⟨ε₀, Cout, hε, hCout, hclos⟩ := closing hχ
  obtain ⟨CT, CN, Cs, hCT, hCN, rfl, hdecay⟩ := grow_decay hχ ε₀ hε
  refine ⟨CT, CN, 1000 * 10 ^ 6 * (CT + 2 * CN + 1), Cout, hCT, hCN, rfl, hCout,
    fun A ξ η a₀ hA hξ hη hη' ha₀ => ?_⟩
  have hπ := Real.pi_gt_three
  -- the feedback argument takes `A + 1` for the mesh and the energy
  obtain ⟨D₀, K₀, hclos⟩ := hclos CT CN ξ (A + 1) hCT hCN hξ (by linarith)
  obtain ⟨Bch, CΘ, C₀, k₁, hBch, hC₀, hdecay⟩ := hdecay A (max D₀ (9 * CN)) ξ η a₀ hA
    (le_max_right _ _) hξ hη hη' ha₀
  obtain ⟨k₂, hsm⟩ := strength_small C₀
  have h910 : ∀ᶠ u : ℝ in Filter.atTop, 100 * u ^ (9 / 10 : ℝ) ≤ u := by
    have h := tendsto_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)
    filter_upwards [h.eventually_ge_atTop 100, Filter.eventually_gt_atTop 0] with u hu h0
    calc 100 * u ^ (9 / 10 : ℝ) ≤ u ^ (1 / 10 : ℝ) * u ^ (9 / 10 : ℝ) := by gcongr
      _ = u := by rw [← Real.rpow_add h0]; norm_num
  obtain ⟨k₃, hk₃⟩ := Filter.eventually_atTop.1 h910
  refine ⟨max D₀ (9 * CN), Bch, CΘ, C₀, max (max K₀ k₁) (max k₂ (max k₃ 1)), hBch, hC₀, ?_⟩
  intro c a u _ hk hmesh
  simp only [max_le_iff] at hk
  obtain ⟨⟨hk0, hk1⟩, hk2, hk3, hkone⟩ := hk
  obtain ⟨t, ht, hdec⟩ := hdecay a u hk1 hmesh
  refine ⟨t, ht.law, ?_⟩
  obtain ⟨ha0, ha2, ha3⟩ := hmesh
  have ha3' : Real.log (1 / a) ≤ A * u + 1 := ha3
  have ha1 : a ≤ 1 := by
    by_contra h
    push Not at h
    have h1 : Real.log (1 / a) ≤ 0 :=
      Real.log_nonpos (by positivity) (by rw [div_le_one ha0]; exact h.le)
    nlinarith
  have hrc : (c.scale a u).rc ≤ 8 * ⌈1 / a⌉₊ := by
    have h : (c.scale a u).rc = ⌈8 / a⌉₊ := by simp only [growDecay_scale, growTile]
    rw [h]
    refine Nat.ceil_le.2 ?_
    have := Nat.le_ceil (1 / a)
    push_cast
    calc 8 / a = 8 * (1 / a) := by ring
      _ ≤ _ := by gcongr
  have hP : 0 ≤ u ^ (9 / 10 : ℝ) := by positivity
  have hsm' : 4 * (c.scale a u).p ≤ u ^ (-C₀) := by
    refine le_trans ?_ (hsm u hk2)
    have : (c.scale a u).p ≤ Real.exp (-u ^ (9 / 10 : ℝ)) := Real.exp_le_exp.2 (by linarith)
    linarith
  exact hclos (max D₀ (9 * CN)) u a u (le_max_left _ _) hk0 ha0 ha1 (by nlinarith)
    (by rw [abs_of_pos (by linarith)]; nlinarith) ⌈1 / a⌉₊
    (c.scale a u) C₀ (100 * u ^ (9 / 10 : ℝ)) η rfl rfl rfl rfl hrc rfl hC₀ hsm'
    (Real.exp_le_exp.2 (by linarith [hk₃ u hk3])) (by positivity) le_rfl (by linarith) t ht hdec

end AndersonEdge
