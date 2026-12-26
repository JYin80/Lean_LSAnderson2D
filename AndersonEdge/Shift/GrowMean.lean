module

public import AndersonEdge.Removal.Caps
public import AndersonEdge.Removal.EarlyRemoval
public import AndersonEdge.Shift.GrowEarly
public import AndersonEdge.Shift.GrowPar
public import AndersonEdge.Shift.Localize
public import AndersonEdge.Shift.MeshCompare
public import AndersonEdge.Shift.Side
public import AndersonEdge.Shift.StepTools

/-!
# The mean on the comparison side at growing shifted energy

The conclusion of §66.2: one early insertion bounds the late mean on the side `W(u)`.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge

open Anderson2D.Transmission
open Anderson2D.Variation Anderson2D.Sampling AndersonEdge.StepT Filter

/-- The absorption of the errors of §66.2 [ss:growing:2] into the coefficient: a bound
`(1 + Kθ) 2.9 C u + Kθ` with `θ ≤ u⁻¹` and `u` large is at most `3 C u`. -/
private theorem growMean_final {K Cin u θ X : ℝ} (hK : 0 ≤ K) (hCin : 0 < Cin) (hu : 1 ≤ u)
    (h1 : 58 * K ≤ u) (h2 : 20 * K ≤ Cin * u) (hθ : θ ≤ u⁻¹)
    (h : X ≤ (1 + K * θ) * (2.9 * Cin * u) + K * θ) : X ≤ 3 * Cin * u := by
  have hu0 : 0 < u := by linarith
  have h3 : K * θ ≤ 1 / 58 := by
    calc K * θ ≤ K * u⁻¹ := by gcongr
      _ ≤ 1 / 58 := by rw [← div_eq_mul_inv, div_le_iff₀ hu0]; linarith
  have h4 : K * θ ≤ K := by
    calc K * θ ≤ K * u⁻¹ := by gcongr
      _ ≤ K * 1 := by gcongr; exact inv_le_one_of_one_le₀ hu
      _ = K := mul_one K
  have h5 : 0 < Cin * u := by positivity
  nlinarith

/-- The mean of §66.2: on the side `W(u) = 100 ⌈e^{u^{0.91}}/100⌉` the energy at time zero is at
most `3 C_in u`, for every tile law with the parameters of §66.1 and every central shift law of the
class. `C_in` is the constant of the early law and precedes all other constants. -/
theorem grow_mean {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) : ∃ Cin : ℝ, 0 < Cin ∧
    ∀ c : GrowPar, c.Valid → ∃ u₂ : ℝ, ∀ (a u : ℝ) [NeZero ⌈1 / a⌉₊], u₂ ≤ u → c.Mesh a u →
      ∀ t : Tile 100 ⌈1 / a⌉₊, t.IsTileLaw (c.scale a u) → ∀ ν : Measure ℝ,
      IsCentralShift 3 (c.cut u) (c.scale a u).p (c.scale a u).R ν →
        startEnergy (c.scale a u) t ν (recTiles u) ≤ 3 * Cin * u := by
  -- The early law, (62.3) [disp:point-bridge:3], the mixed law (66.4) [disp:growing:4], the
  -- removal of the marked contacts of the early law and (63.3) [disp:localize:3].
  obtain ⟨Cin, hCin, He⟩ := early_unit_tile hχ
  refine ⟨Cin, hCin, fun c hc => ?_⟩
  have hπ := Real.pi_gt_three
  have hA := hc.A_ge
  obtain ⟨C₁, B', κ₁, hC₁, Hm⟩ := start_mesh_compare (c.A + 1) 3 (by linarith)
  obtain ⟨D₂, C₃, c₁, κ₂, hC₃, hc₁, Hl⟩ := localize 1500 1 (by norm_num) one_pos
  obtain ⟨C₄, hC₄, Hc⟩ := late_cap
  obtain ⟨C₂, hC₂, Hr⟩ := early_removal hχ
  obtain ⟨Bch, CΘ, C₀, u₀, hBch, hC₀, He⟩ := He 6 1 (max D₂ 0 + 1) 1 (1 / 4) 20 le_rfl one_pos
    (by norm_num) (by norm_num) (by norm_num)
  have E0 : ∀ᶠ t : ℝ in atTop, 5 ≤ 1 * t ^ (9 / 10 : ℝ) := ev_const (by norm_num) 5 1 one_pos
  have E1 : ∀ᶠ t : ℝ in atTop, 1 * t ^ (91 / 100 : ℝ) ≤ 1 / 2 * t ^ (1 : ℝ) :=
    ev_rpow (by norm_num) 1 (1 / 2) (by norm_num)
  have E2 : ∀ᶠ t : ℝ in atTop, (|C₀| + 2) * Real.log t ≤ 1 * t ^ (9 / 10 : ℝ) :=
    ev_log (by norm_num) _ 1 one_pos
  have E3 : ∀ᶠ t : ℝ in atTop, 48 * t ^ (9 / 10 : ℝ) ≤ 1 * t ^ (91 / 100 : ℝ) :=
    ev_rpow (by norm_num) 48 _ (by norm_num)
  have G1 := ev_small (show (91 / 100 : ℝ) < 1 by norm_num) one_pos 64 4 1 1 one_pos
  have G2 := ev_small (show (91 / 100 : ℝ) < 1 by norm_num) one_pos (C₂ * (16 * (5 + 32 * C₄))) 4 1
    0 one_pos
  have G3 := ev_small (show (0 : ℝ) < 9 / 10 by norm_num) (by norm_num) (15 * C₁ + 1) 0 100 1
    (by norm_num)
  have G4 := ev_small (show (0 : ℝ) < 9 / 10 by norm_num) (by norm_num) 1 0 72 0 (by norm_num)
  have G5 := ev_small (show (0 : ℝ) < 9 / 10 by norm_num) (by norm_num) 1 0 76 0 (by norm_num)
  have G6 := ev_small (show (0 : ℝ) < 1 by norm_num) one_pos 1 0 1 0 one_pos
  have G7 := ev_small (show (0 : ℝ) < 91 / 100 by norm_num) (by norm_num) 1 0 1 0 one_pos
  have G8 := ev_small (show (0 : ℝ) < 9 / 10 by norm_num) (by norm_num)
    (20000 * (6 + |D₂|)) 0 (7 / 2) 2 (by norm_num)
  have E6 : ∀ᶠ t : ℝ in atTop, 2 * Real.log t ≤ 6 * t ^ (9 / 10 : ℝ) :=
    ev_log (by norm_num) 2 _ (by norm_num)
  have E7 : ∀ᶠ t : ℝ in atTop, |B'| * 2 * t ^ (91 / 100 : ℝ) ≤ 1 * t ^ (1 : ℝ) :=
    ev_rpow (by norm_num) _ 1 one_pos
  have E8 : ∀ᶠ t : ℝ in atTop, 1 * t ^ (1 / 2 : ℝ) ≤ 1 * t ^ (91 / 100 : ℝ) :=
    ev_rpow (by norm_num) _ 1 one_pos
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 9 + 12 * C₃ + C₁ := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  obtain ⟨T, hT⟩ := eventually_atTop.1 (((((E0.and E1).and (E2.and E3)).and (G1.and G2)).and
    (((G3.and G4).and (G5.and G6)).and ((G7.and G8).and (E6.and E7)))).and (E8.and
      (eventually_ge_atTop (max (max (max κ₁ κ₂) (max u₀ 10)) (max (1 / c₁)
        (max (58 * K) (20 * K / Cin)))))))
  refine ⟨T, ?_⟩
  intro a u _ hu hmesh t ht ν hν
  obtain ⟨ha0, ha2, ha3⟩ := hmesh
  obtain ⟨⟨⟨⟨⟨e0, e1⟩, e2, e3⟩, g1, g2⟩, ⟨⟨g3, g4⟩, g5, g6⟩, ⟨g7, g8⟩, e6, e7⟩, e8, eT⟩ := hT u hu
  simp only [max_le_iff] at eT
  obtain ⟨⟨⟨hκ₁, hκ₂⟩, hu₀, h10⟩, hc₁u, hK1, hK2⟩ := eT
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  set P : ℝ := u ^ (9 / 10 : ℝ) with hP
  set x : ℝ := u ^ (91 / 100 : ℝ) with hx
  set θ : ℝ := u ^ (-500 : ℝ) with hθ
  simp only [Real.rpow_one, Real.rpow_zero, one_mul, mul_one, Real.exp_zero] at *
  have hP0 : 0 ≤ P := by linarith only [e0]
  have hPx : P ≤ x := by linarith only [e3, hP0]
  have hx5 : 5 ≤ x := e0.trans hPx
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hu1 (by norm_num)
  have hθu : θ ≤ u⁻¹ := by
    rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
  have hu2 : u ^ 2 ≤ Real.exp (48 * P / 8) := by
    rw [← Real.exp_log (show 0 < u ^ 2 by positivity), Real.log_pow]
    exact Real.exp_le_exp.2 (by push_cast; linarith only [e6])
  obtain ⟨W1, W2⟩ := recTiles_range (κ := u) (by linarith)
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = ((100 * recTiles u : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hW, ← hx] at W1 W2
  have hW0 : 0 < W := (Real.exp_pos _).trans_le W1
  -- the early law
  obtain ⟨q, iq, hq, se, hse, heU, te, m₀, im₀, hte, w1, w2, hinc, hst⟩ :
      ∃ (q : ℕ) (_ : NeZero q), q = ⌈Real.exp u⌉₊ ∧ ∃ se : TileScale,
        se = edgeTile ((q : ℝ) ^ 2) (meshEnergy (q : ℝ)⁻¹ u) (1 / 4) 20 Bch CΘ C₀ ∧
        edgeU se.M se.E = u ∧ ∃ (t : Tile 100 q) (m₀ : ℕ) (_ : NeZero m₀), t.IsTileLaw se ∧
        Real.exp (400 * u) ≤ (100 * m₀ : ℕ) ∧ ((100 * m₀ * q : ℕ) : ℝ) ≤ Real.exp (1500 * u) ∧
        (∀ n : ℕ, 1 ≤ n → LocalIncident χ se (u ^ (-C₀)) (Real.exp (-(6 * u))) 1
          (u ^ (-600 : ℝ)) (u ^ (604 : ℝ)) (Real.exp (-u)) t n) ∧
        ∀ ν : Measure ℝ, IsCentralShift 3 (u ^ (-C₀)) se.p se.R ν →
          startEnergy se t ν m₀ ≤ 2.9 * Cin * u ∧
            LayerScreen se t ν m₀ (Real.sqrt u) (u ^ (9 / 10 : ℝ)) (1 / 4)
              (Real.exp (-((max D₂ 0 + 1) * u))) :=
    ⟨_, inferInstance, rfl, _, rfl, by simpa only [one_mul] using He u hu₀⟩
  rw [← hP] at hst
  have hMe : se.M = (q : ℝ) ^ 2 := by rw [hse]; simp only [edgeTile]
  have hEe : se.E = meshEnergy (q : ℝ)⁻¹ u := by rw [hse]; simp only [edgeTile]
  have hpe' : se.p' = 0 := by rw [hse]; simp only [edgeTile]
  obtain ⟨sl, hsl⟩ : ∃ sl : TileScale, sl = c.scale a u := ⟨_, rfl⟩
  rw [← hsl] at ht hν ⊢
  have hslM : sl.M = (a ^ 2)⁻¹ := by rw [hsl]; simp only [GrowPar.scale, growTile]
  have hslE : sl.E = meshEnergy a u := by rw [hsl]; simp only [GrowPar.scale, growTile]
  have hslp' : sl.p' = 0 := by rw [hsl]; simp only [GrowPar.scale, growTile]
  have hslrc : sl.rc = ⌈8 / a⌉₊ := by rw [hsl]; simp only [GrowPar.scale, growTile]
  have hpl : sl.p = Real.exp (-(100 * P)) := by rw [hsl, hP]; simp only [GrowPar.scale, growTile]
  have hΛl : sl.Λ = Real.exp (c.η * P) := by rw [hsl, hP]; simp only [GrowPar.scale, growTile]
  have hq1 : Real.exp u ≤ q := hq ▸ Nat.le_ceil _
  have hq2 : (q : ℝ) ≤ 2 * Real.exp u := by
    have := Nat.ceil_lt_add_one (Real.exp_pos u).le
    rw [hq]; linarith [Real.one_le_exp hu0.le]
  have hq0 : (0 : ℝ) < q := (Real.exp_pos _).trans_le hq1
  have hqone : (1 : ℝ) ≤ q := (Real.one_le_exp hu0.le).trans hq1
  have hpe : se.p = Real.exp (-P) := by
    have h : se.p = Real.exp (-edgeU se.M se.E ^ (9 / 10 : ℝ)) := by
      rw [hse]; simp only [edgeTile, edgeP]
    rw [h, heU]
  have hΛe : se.Λ = Real.exp (1 / 4 * P) := by
    have h : se.Λ = Real.exp (1 / 4 * edgeU se.M se.E ^ (9 / 10 : ℝ)) := by
      rw [hse]; simp only [edgeTile, edgeP]
    rw [h, heU]
  have hve : se.v = u := by
    have h : se.v = edgeU se.M se.E := by rw [hse]; simp only [edgeTile]
    rw [h, heU]
  have hae : se.a₀ = 20 := by rw [hse]; simp only [edgeTile]
  obtain ⟨cut, hcut⟩ : ∃ cut : ℝ, cut = u ^ (-C₀) := ⟨_, rfl⟩
  rw [← hcut] at hinc hst
  have hRe : se.R = u ^ 3 * cut := by
    have h : se.R = edgeU se.M se.E ^ 3 * edgeU se.M se.E ^ (-C₀) := by
      rw [hse]; simp only [edgeTile]
    rw [h, heU, hcut]
  have hcut0 : 0 < cut := hcut ▸ Real.rpow_pos_of_pos hu0 _
  -- the mixed tile
  have hsmall : se.p * se.Λ + sl.p * sl.Λ ≤ 1 / 2 := by
    have h1 : se.p * se.Λ ≤ 1 / 4 := by
      rw [hpe, hΛe]; exact quarter_le (by linarith only [hP0]) (by linarith only [e0])
    have h2 : sl.p * sl.Λ ≤ 1 / 4 := by
      rw [hpl, hΛl]
      exact quarter_le (by nlinarith only [hP0, hc.η_mem.2]) (by linarith only [e0])
    linarith only [h1, h2]
  have hrcl : sl.rc ≤ 8 * ⌈1 / a⌉₊ := by
    rw [hslrc]
    refine Nat.ceil_le.2 ?_
    have := Nat.le_ceil (1 / a)
    push_cast
    calc 8 / a = 8 * (1 / a) := by ring
      _ ≤ _ := by gcongr
  have hrce : se.rc ≤ 9 * q := by
    rw [show se.rc = ⌈8 * Real.sqrt se.M⌉₊ by rw [hse]; simp only [edgeTile], hMe]
    refine Nat.ceil_le.2 ?_
    rw [Real.sqrt_sq hq0.le]; push_cast; linarith only [hq0]
  have hTm := mixed_isTileLaw ht hte hν.prob hν.support hrcl hrce hsmall
  obtain ⟨sm, hsm⟩ : ∃ sm : TileScale, sm = se.mixed sl q := ⟨_, rfl⟩
  obtain ⟨tm, htm⟩ : ∃ tm : Tile 100 q, tm = te.mixed t ν := ⟨_, rfl⟩
  rw [← hsm, ← htm] at hTm
  have hsm' : sm = se.withLate sl.p sl.p sl.Λ (9 * q) := by
    rw [hsm]; simp only [TileScale.mixed]
  have htm' : tm = te.withLate (meshProj 100 ⌈1 / a⌉₊ q t.F₁)
      (meshProj 100 ⌈1 / a⌉₊ q (t.Fc ν)) := by
    rw [htm]; simp only [Tile.mixed]
  have hsmM : sm.M = se.M := by rw [hsm']; simp only [TileScale.withLate]
  have hsmE : sm.E = se.E := by rw [hsm']; simp only [TileScale.withLate]
  have hsmv : sm.v = se.v := by rw [hsm']; simp only [TileScale.withLate]
  have hsmp : sm.p = se.p := by rw [hsm']; simp only [TileScale.withLate]
  have hsmR : sm.R = se.R := by rw [hsm']; simp only [TileScale.withLate]
  have hsma : sm.a₀ = se.a₀ := by rw [hsm']; simp only [TileScale.withLate]
  have hsmp' : sm.p' = sl.p := by rw [hsm']; simp only [TileScale.withLate]
  have hsmσ' : sm.σ' = sl.p := by rw [hsm']; simp only [TileScale.withLate]
  have htmIn : tm.lateIn = meshProj 100 ⌈1 / a⌉₊ q t.F₁ := by
    rw [htm']; simp only [Tile.withLate]
  have htmOut : tm.lateOut = meshProj 100 ⌈1 / a⌉₊ q (t.Fc ν) := by
    rw [htm']; simp only [Tile.withLate]
  -- the scalar and the additive error of the change of the mesh
  have hC₁k : 15 * (C₁ * u * sl.p) ≤ θ := by
    rw [hpl]
    calc _ = 15 * C₁ * u * Real.exp (-(100 * P)) := by ring
      _ ≤ (15 * C₁ + 1) * u * Real.exp (-(100 * P)) := by gcongr; linarith
      _ ≤ θ := g3
  have hz0 : 0 ≤ C₁ * u * sl.p := by rw [hpl]; positivity
  have ha : (1 + C₁ * u * sl.p) ^ 4 ≤ 1 + θ := pow_four_le hz0 hC₁k hθ1
  have hw : W ^ (2 - 3 : ℝ) ≤ θ := by
    rw [show (2 - 3 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    refine le_trans ?_ g7
    rw [Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) W1
  have hlogW : x ≤ Real.log W := by rw [Real.le_log_iff_exp_le hW0]; exact W1
  have hlogW' : Real.log W ≤ 2 * x := by linarith only [log_two_exp hW0 W2, hx5]
  have hux : u ≤ x ^ 2 := by
    calc u = (u ^ (1 / 2 : ℝ)) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]; norm_num
      _ ≤ x ^ 2 := by gcongr
  have huW : u ≤ W := by
    refine le_trans ?_ (hu2.trans ((Real.exp_le_exp.2 ?_).trans W1))
    · nlinarith only [hu1]
    · linarith only [e3, hP0]
  -- (62.3)
  have h1 := Hm u a u hκ₁ ⌈1 / a⌉₊ q (recTiles u) sl sm t tm ν ha0 rfl (by linarith)
    (by
      have h2 : (q : ℝ) ≤ 1 / a := by
        rw [Real.le_log_iff_exp_le (by positivity)] at ha2
        refine le_trans (hq2.trans ?_) ha2
        calc 2 * Real.exp u ≤ Real.exp u * Real.exp u := by
              gcongr; linarith [Real.add_one_le_exp u]
          _ = Real.exp (u + u) := (Real.exp_add _ _).symm
          _ ≤ _ := Real.exp_le_exp.2 (by nlinarith only [hπ, hu0])
      rwa [le_div_iff₀ ha0] at h2)
    (hW ▸ huW)
    (by
      have h2 : u ≤ Real.log q := by
        rw [Real.le_log_iff_exp_le hq0]; exact hq1
      rw [← hW]
      calc B' * Real.log W ≤ |B'| * (2 * x) := by
            refine mul_le_mul (le_abs_self _) hlogW' (by linarith only [hx5, hlogW]) (abs_nonneg _)
        _ ≤ _ := by linarith only [h2, e7])
    (by
      rw [abs_of_pos hu0, ← hW]
      calc u ≤ x ^ 2 := hux
        _ ≤ _ := by gcongr; linarith only [hlogW])
    hslM hslE (hsmM.trans hMe) (hsmE.trans hEe) hslp' hrcl hsmp' hsmσ' ht hTm hν.prob
    hν.support htmIn htmOut
  -- the removal of the marked contacts of the early law
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = Real.exp (-(6 * u)) := ⟨_, rfl⟩
  have hτ0 : 0 < τ := hτ ▸ Real.exp_pos _
  have hτ1 : τ ≤ 1 := hτ ▸ Real.exp_le_one_iff.2 (by linarith only [hu0])
  have hpcut : 4 * sm.p ≤ cut := by
    rw [hsmp, hpe, hcut]; exact cut_le h10 e2
  have hu3 : u + 2 ≤ u ^ 3 := by nlinarith only [h10, mul_self_nonneg u]
  have hcutR : 4 * cut ≤ sm.R := by
    rw [hsmR, hRe]; gcongr; linarith only [hu3, h10]
  have hinc' : LocalIncident χ sm cut τ 1 (u ^ (-600 : ℝ)) (u ^ (604 : ℝ))
      (Real.exp (-u)) tm 1 := by
    rw [hsm, htm, hτ]
    exact mixed_incident (s := sl) (t := t) (ν := ν) hrce (hinc 1 le_rfl)
  have hv : sm.a₀ * sm.v = 20 * u := by rw [hsma, hsmv, hve, hae]
  have hL2 : Real.exp ((3 * 1 + 3) * u) ^ 2 * Real.exp (-(20 * u)) ≤ Real.exp (-u) := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    push_cast; linarith only [hu0]
  have hL0 : 1 ≤ Real.exp ((3 * 1 + 3) * u) := Real.one_le_exp (by positivity)
  have hL1 : 2 * Real.exp ((3 * 1 + 3) * u) * Real.exp (-(sm.a₀ * sm.v)) ≤ 1 := by
    rw [hv]
    have h2 : Real.exp (-u) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) (by linarith only [Real.add_one_le_exp u, h10])
    have h3 : Real.exp ((3 * 1 + 3) * u) * Real.exp (-(20 * u)) ≤
        Real.exp ((3 * 1 + 3) * u) ^ 2 * Real.exp (-(20 * u)) := by
      gcongr; nlinarith only [hL0]
    linarith only [h2, h3, hL2]
  have hσ1 : sm.σ' ≤ 1 := by
    rw [hsmσ', hpl]; exact Real.exp_le_one_iff.2 (by linarith only [hP0])
  have h2 := Hr 100 q (recTiles u) 1 sm tm cut τ 1 (u ^ (-600 : ℝ))
    (u ^ (604 : ℝ)) (Real.exp (-u)) u (Real.exp ((3 * 1 + 3) * u)) _ hTm hσ1 hpcut
    hcutR hτ0 hτ1 le_rfl (by positivity) (Real.exp_pos _).le hu0.le hL0 hL1 one_pos hinc'
    (Hc 100 q (recTiles u) sm _ tm hTm (Real.exp_pos _))
  have hmixp : 0 < sm.p := hTm.p_pos
  have hcs := cutShift_isCentralShift hχ hmixp hpcut hτ0 hτ1 le_rfl hcutR (n := 1)
  have h0 := startEnergy_mix (m := recTiles u) (n := 1) hχ hTm hcs.prob hcs.support hcut0 hτ0 hτ1
    le_rfl
  rw [h0, hv] at h2
  -- the errors of the removal
  have hcapv : C₄ * ((100 * recTiles u * q : ℕ) : ℝ) ^ 2 * Real.sqrt sm.M /
      Real.exp ((3 * 1 + 3) * u) ≤ 32 * C₄ * Real.exp (-u) := by
    have h3 := cap_le (A := 1) (Q := (q : ℝ)) (t := u) e1 hC₄ hW0.le hq0.le W2
      (by rw [one_mul]; exact hq2) hu0.le
    rw [hW, ← Nat.cast_mul, ← hMe, ← hsmM] at h3
    exact h3
  have htail : (totalShift χ cut sm.p τ 1).real {z | sm.R < |z|} ≤ 2 * Real.exp (-u) := by
    refine (totalShift_tail hχ hmixp hpcut hτ0 hτ1 le_rfl
      (by linarith only [hcutR, hcut0])).trans ?_
    gcongr
    have h3 : sm.R / cut = u ^ 3 := by
      rw [hsmR, hRe]; field_simp
    have h4 : 0.51 * sm.p / cut ≤ 1 := by
      rw [div_le_one hcut0]; linarith only [hpcut, hmixp]
    rw [h3]; linarith only [h4, hu3]
  have hratio : 0 ≤ sm.p / cut := by positivity
  have hr₂ := removal_error (c₀ := 1) (a := sm.p / cut) hu0.le le_rfl hW0.le W2 hC₂ hC₄
    hratio ((div_le_one hcut0).2 (by linarith only [hpcut, hmixp])) htail (by positivity)
    hcapv hL2 measureReal_nonneg (by positivity)
  have hr₂' : C₂ * (W ^ 4 * (sm.p / cut * (Real.exp (-u) + τ) +
      (totalShift χ cut sm.p τ 1).real {z | sm.R < |z|} +
      C₄ * ((100 * recTiles u * q : ℕ) : ℝ) ^ 2 * Real.sqrt sm.M / Real.exp ((3 * 1 + 3) * u) +
      Real.exp ((3 * 1 + 3) * u) ^ 2 * Real.exp (-(20 * u)))) ≤ θ := by
    refine le_trans ?_ (hr₂.trans (by simpa using g2))
    have h3 : τ ≤ Real.exp (-(1 * u)) := by
      rw [hτ]; exact Real.exp_le_exp.2 (by linarith only [hu0])
    gcongr
  have hr₁ : 4 * u * W ^ 4 * Real.exp (-u) ≤ θ := by
    refine le_trans ?_ g1
    calc 4 * u * W ^ 4 * Real.exp (-u)
        ≤ 4 * u * (2 * Real.exp x) ^ 4 * Real.exp (-u) := by
          gcongr
      _ = 64 * u * Real.exp x ^ 4 * Real.exp (-u) := by ring
      _ = _ := by rw [← Real.exp_natCast_mul]; norm_num
  -- (63.3)
  have hs18 : u⁻¹ ≤ c₁ := by
    have h3 := inv_anti₀ (by positivity) hc₁u
    simpa using h3
  have hside : W * q ≤ Real.exp (1500 * u) := by
    calc W * q ≤ 2 * Real.exp x * (2 * Real.exp u) := by gcongr
      _ = 4 * Real.exp (x + u) := by rw [Real.exp_add]; ring
      _ ≤ Real.exp (4 * u) * Real.exp (x + u) := by
          gcongr; linarith only [Real.add_one_le_exp (4 * u), hu1]
      _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith only [e1, hu0])
  have hy5 : 8 * Real.exp (48 * P / 8) ≤ Real.exp (48 * P) := by
    calc 8 * Real.exp (48 * P / 8) ≤ Real.exp (42 * P) * Real.exp (48 * P / 8) := by
          gcongr; linarith only [Real.add_one_le_exp (42 * P), e0]
      _ = _ := by rw [← Real.exp_add]; ring_nf
  have hW1' : Real.exp (48 * P) ≤ (100 * recTiles u : ℕ) := hW ▸ (Real.exp_le_exp.2 e3).trans W1
  have hm1' : Real.exp (48 * P) ≤ (100 * m₀ : ℕ) :=
    (Real.exp_le_exp.2 (by linarith only [e1, e3, hu0])).trans w1
  have hE8 : |se.E| ≤ 8 := by
    rw [hEe]; refine energy_le hqone ?_
    rw [abs_of_pos hu0]; linarith only [hq1, Real.add_one_le_exp u]
  obtain ⟨s1, s2⟩ := screen_le (t := u) (y := 48 * P) (η := 1 / 4) (Q := P) (D := max D₂ 0 + 1)
    (D₂ := D₂) h10 hP0 (by norm_num) (by gcongr; exact le_max_left _ _) hθ1 (by
      refine le_trans (le_of_eq ?_) g8
      rw [mul_assoc _ (Real.exp (5 / 2 * P)), ← Real.exp_add, Real.rpow_two]
      congr 2; ring)
  have hcs' : IsCentralShift 3 cut se.p se.R (cutShift χ cut sm.p τ 1 sm.R) := by
    rw [← hsmp, ← hsmR]; exact hcs
  have hTm' : (te.withLate (meshProj 100 ⌈1 / a⌉₊ q t.F₁)
      (meshProj 100 ⌈1 / a⌉₊ q (t.Fc ν))).IsTileLaw (se.withLate sl.p sl.p sl.Λ (9 * q)) := by
    rw [← htm', ← hsm']; exact hTm
  have h3 := Hl u (Real.exp (48 * P / 8)) hκ₂ hu2 q m₀ (recTiles u) (9 * q) se te
    (cutShift χ cut sm.p τ 1 sm.R) sl.p sl.p sl.Λ (meshProj 100 ⌈1 / a⌉₊ q t.F₁)
    (meshProj 100 ⌈1 / a⌉₊ q (t.Fc ν)) w2
    (by rw [Nat.cast_mul, ← hW]; exact hside)
    (by rw [hMe]; nlinarith only [hqone])
    (by
      rw [hMe]
      refine (mesh_sq_le (A := 1) hq0.le (by rw [one_mul]; exact hq2) hu1).trans ?_
      exact Real.exp_le_exp.2 (by linarith only [hu0]))
    hE8 (hy5.trans hm1') (hy5.trans hW1')
    (by
      rw [hpl, ← Real.exp_natCast_mul, ← Real.exp_add]
      refine le_trans ?_ (hθu.trans hs18)
      refine le_trans (Real.exp_le_exp.2 ?_) g5
      push_cast; linarith only [hP0])
    (by rw [← hsmσ']; exact hσ1) hte hpe' hTm' hcs'.prob hcs'.support
    (fun y z hyz => ((hst _ hcs').2.far (by exact_mod_cast s1) y z hyz).trans s2)
  have h3' := h3.1
  rw [← hsm', ← htm'] at h3'
  have h4 := (abs_le.1 h3').2
  have hη3 : locError 1 u (Real.exp (48 * P / 8)) sl.p (100 * m₀)
      (100 * recTiles u) ≤ 3 * θ := by
    rw [hpl]
    refine loc_le hm1' hW1' ?_ ?_ g6
    · refine le_trans (Real.exp_le_exp.2 ?_) g4; linarith only
    · rw [← Real.exp_add]
      refine le_trans (Real.exp_le_exp.2 ?_) g5; linarith only
  have h5 := (hst _ hcs').1
  rw [← hW] at h1 h2
  have hfin := step_combine (θ := θ) hθ0.le hθ1 (by positivity) hC₁.le hC₃.le
    (lateEnergy_nonneg sm tm _) h1
    (by rw [mul_assoc C₂] at h2; exact h2)
    ((sub_le_iff_le_add'.1 h4).trans (add_le_add h5 le_rfl))
    ha (factor_le h10) (Real.exp_pos _).le hr₁ hr₂' hη3 hw
  rw [← hK] at hfin
  refine growMean_final hK0 hCin hu1 hK1 ?_ hθu hfin
  rw [div_le_iff₀ hCin] at hK2; linarith only [hK2]

end AndersonEdge
