module

public import AndersonEdge.Shift.GrowMean

/-!
# The time-zero bounds at growing shifted energy

The bounds of §66.3 with the coefficient `3 C_in + 1`, `C_in` numerical, on every side from `W(u)`
to `e^{Cu}`.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge

open Anderson2D.Transmission Anderson2D.Variation
open Anderson2D.Sampling AndersonEdge.StepT Filter

/-- With no closed piece the state of an experiment is its initial matrix, for every value of the
shifts. -/
private theorem growStart_state_empty (e : Removal) (hn : 0 < e.ncp) (w : e.Ω)
    (y : Fin e.m → ℝ) : e.state w ∅ y = e.initial w := by
  have hncp : (e.ncp : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hc : e.closed ∅ = ∅ := by simp [Removal.closed]
  have h1 : physHam (e.ham w) (e.str w) (∅ : Finset e.Lab) (y ∘ e.lab) = e.ham w := by
    simp [physHam]
  have h2 : physAbsorb (e.str w) e.τ (∅ : Finset e.Lab) = e.str w := by
    funext x
    simp only [physAbsorb, copyT, copyBeta, openCount]
    simp
    field_simp
    ring
  unfold Removal.state Removal.initial physCopyState
  rw [hc, h1, h2]

/-- The entries of the time-zero matrix of a pure law are measurable up to a null set (§63.1
[ss:localize:1]). -/
private theorem growStart_units_aemeas {b q : ℕ} [NeZero b] [NeZero q] {s : TileScale}
    {t : Tile b q} {ν : Measure ℝ} {m : ℕ} [NeZero m] (h : t.IsTileLaw s) (hp : s.p' = 0)
    (hν : IsProbabilityMeasure ν) (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) (i j : Site (b * m)) :
    AEMeasurable (fun w => startUnits s t m w i j) (startLaw s t ν m) := by
  have hr : (tileRemoval (fun _ => 0) s 1 1 t ν m 1).IsRegular :=
    tileRemoval_isRegular h hν hR one_pos
  have h1 : Measurable fun w => (tileRemoval (fun _ => 0) s 1 1 t ν m 1).initial w i j := by
    have h2 := ((tileRemoval (fun _ => 0) s 1 1 t ν m 1).state_measurable ∅ i j).comp
      (measurable_id.prodMk measurable_const :
        Measurable fun w : (tileRemoval (fun _ => 0) s 1 1 t ν m 1).Ω =>
          (w, fun _ : Fin (tileRemoval (fun _ => 0) s 1 1 t ν m 1).m => (0 : ℝ)))
    refine (congrArg Measurable (funext fun w => ?_)).mp h2
    exact congrFun (congrFun (growStart_state_empty _ one_pos w _) i) j
  exact ⟨_, h1, (startUnits_ae h hp).mono fun w hw =>
    (congrFun (congrFun hw i) j).symm⟩

/-- The mean positive excess decreases in the level, on a probability space. -/
private theorem growStart_excess_mono {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ) {a b : ℝ}
    (hab : a ≤ b) : ∫ w, max (X w - b) 0 ∂μ ≤ ∫ w, max (X w - a) 0 ∂μ := by
  have hle : ∀ w, max (X w - b) 0 ≤ max (X w - a) 0 := fun w => by gcongr
  by_cases hi : Integrable (fun w => max (X w - a) 0) μ
  · exact integral_mono_of_nonneg (ae_of_all _ fun w => le_max_right _ _) hi (ae_of_all _ hle)
  · have hi' : ¬ Integrable (fun w => max (X w - b) 0) μ := fun h => hi <| by
      refine Integrable.mono' (h.add (integrable_const (b - a)))
        ((hX.sub aestronglyMeasurable_const).sup aestronglyMeasurable_const)
        (ae_of_all _ fun w => ?_)
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      refine max_le ?_ ?_
      · have := le_max_left (X w - b) 0
        simp only [Pi.add_apply]; linarith
      · have := le_max_right (X w - b) 0
        simp only [Pi.add_apply]; linarith
    rw [integral_undef hi, integral_undef hi']

/-- A pure law has the parameters of a mixed law whose second alternative has probability zero,
strength zero, density bound one and the same core radius (§63.1 [ss:localize:1]). -/
private theorem growStart_withLate_scale (s : TileScale) (hp : s.p' = 0) (hσ : s.σ' = 0)
    (hΛ : s.Λ' = 1) : s.withLate 0 0 1 s.rc = s := by
  cases s
  subst hp hσ hΛ
  simp only [TileScale.withLate]

/-- Replacing the densities of the second alternative of a tile by themselves does not change the
tile (§63.1 [ss:localize:1]). -/
private theorem growStart_withLate_tile {b q : ℕ} (t : Tile b q) :
    t.withLate t.lateIn t.lateOut = t := by
  cases t
  simp only [Tile.withLate]

/-- The time-zero bounds of §§66.2–66.3 for the late law: (44.4) [eq:A5] with the coefficient
`3 C_in + 1` and (44.3) [eq:A4], for every tile with the properties of §66.1, every central shift
law of the class and every side from `W = 100 ⌈e^{u^{0.91}}/100⌉` to `e^{Cu}`. `C_in` precedes all
other constants. -/
theorem grow_start {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) : ∃ Cin : ℝ, 0 < Cin ∧ ∀ A C : ℝ,
    2 * Real.pi + 1 ≤ A → 1 ≤ C → ∃ D₁ : ℝ, ∀ c : GrowPar, c.A = A → c.C = C → D₁ ≤ c.D →
      c.Valid → ∃ u₂ : ℝ, ∀ (a u : ℝ) [NeZero ⌈1 / a⌉₊], u₂ ≤ u → c.Mesh a u →
      ∀ t : Tile 100 ⌈1 / a⌉₊, c.Good χ a u t → ∀ ν : Measure ℝ,
      IsCentralShift 3 (c.cut u) (c.scale a u).p (c.scale a u).R ν →
      ∀ (m : ℕ) [NeZero m], recTiles u ≤ m → ((100 * m : ℕ) : ℝ) ≤ Real.exp (c.C * u) →
        startEnergy (c.scale a u) t ν m ≤ (3 * Cin + 1) * u ∧
        (⌈Real.exp u⌉₊ ≤ 100 * m → ∀ z : Site (100 * m),
          ∫ w, max (boxAvg (100 * m) ⌈Real.exp u⌉₊
            (siteEnergy (startUnits (c.scale a u) t m w)) z - (3 * Cin + 1) * u) 0
              ∂startLaw (c.scale a u) t ν m ≤ u ^ (-500 : ℝ)) ∧
        (((100 * m : ℕ) : ℝ) ^ 2)⁻¹ * ∫ w, fourthEnergy (startUnits (c.scale a u) t m w)
          ∂startLaw (c.scale a u) t ν m ≤ Real.exp (2 * u) := by
  -- The mean on `W(u)`, then (63.3) [disp:localize:3] for two sides of one pure law.
  obtain ⟨Cin, hCin, Hg⟩ := grow_mean hχ
  refine ⟨Cin, hCin, fun A C hA hC => ?_⟩
  have hπ := Real.pi_gt_three
  obtain ⟨D₂, C₃, c₁, κ₂, hC₃, hc₁, Hl⟩ := localize (C + 2 * A + 3) 1 (by linarith) one_pos
  refine ⟨max D₂ 0 + 1, fun c hcA hcC hcD hc => ?_⟩
  subst hcA hcC
  have hD2 : D₂ + 1 ≤ c.D := (by gcongr; exact le_max_left _ _ : D₂ + 1 ≤ _).trans hcD
  have hη := hc.η_mem
  obtain ⟨u₁, Hg⟩ := Hg c hc
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 6 * C₃ + 1 := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  have E0 : ∀ᶠ t : ℝ in atTop, 5 ≤ 1 * t ^ (9 / 10 : ℝ) := ev_const (by norm_num) 5 1 one_pos
  have E1 : ∀ᶠ t : ℝ in atTop, 1 * t ^ (91 / 100 : ℝ) ≤ 1 / 2 * t ^ (1 : ℝ) :=
    ev_rpow (by norm_num) 1 (1 / 2) (by norm_num)
  have E3 : ∀ᶠ t : ℝ in atTop, 2400 * t ^ (9 / 10 : ℝ) ≤ 1 * t ^ (91 / 100 : ℝ) :=
    ev_rpow (by norm_num) _ _ (by norm_num)
  have E6 : ∀ᶠ t : ℝ in atTop, 2 * Real.log t ≤ 300 * t ^ (9 / 10 : ℝ) :=
    ev_log (by norm_num) 2 _ (by norm_num)
  have G4 := ev_small (show (0 : ℝ) < 9 / 10 by norm_num) (by norm_num) K 0 3600 0 (by norm_num)
  have G5 := ev_small (show (0 : ℝ) < 9 / 10 by norm_num) (by norm_num) K 0 100 0 (by norm_num)
  have G6 := ev_small (show (0 : ℝ) < 1 by norm_num) one_pos K 0 1 0 one_pos
  have G7 := ev_small (show (9 / 10 : ℝ) < 1 by norm_num) one_pos K 900 1 0 one_pos
  have G8 := ev_small (show (0 : ℝ) < 9 / 10 by norm_num) (by norm_num)
    (20000 * (6 + |D₂|)) 0 50 2 (by norm_num)
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((((E0.and E1).and (E3.and E6)).and
    ((G4.and G5).and (G6.and (G7.and G8)))).and (eventually_ge_atTop (max (max κ₂ u₁) 10)))
  refine ⟨T, ?_⟩
  intro a u _ hu hmesh t ht ν hν m _ hWm hmC
  obtain ⟨⟨⟨⟨e0, e1⟩, e3, e6⟩, ⟨g4, g5⟩, g6, g7, g8⟩, eT⟩ := hT u hu
  simp only [max_le_iff] at eT
  obtain ⟨⟨hκ₂, hu₁⟩, h10⟩ := eT
  have hu0 : 0 < u := by linarith only [h10]
  have hu1 : 1 ≤ u := by linarith only [h10]
  have hstart := Hg a u hu₁ hmesh t ht.law ν hν
  obtain ⟨ha0, ha2, ha3⟩ := hmesh
  obtain ⟨sl, hsl⟩ : ∃ sl : TileScale, sl = c.scale a u := ⟨_, rfl⟩
  have htlaw : t.IsTileLaw sl := by rw [hsl]; exact ht.law
  have htscr := ht.screen
  rw [← hsl] at hstart hν htscr ⊢
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = u ^ (9 / 10 : ℝ) := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = u ^ (91 / 100 : ℝ) := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = u ^ (-500 : ℝ) := ⟨_, rfl⟩
  simp only [Real.rpow_one, Real.rpow_zero, one_mul, mul_one, Real.exp_zero]
    at e0 e1 e3 e6 g4 g5 g6 g7 g8
  simp only [← hP, ← hx, ← hθ] at e0 e1 e3 e6 g4 g5 g6 g7 g8 htscr ⊢
  have hP0 : 0 ≤ P := by linarith only [e0]
  have hPu : 2400 * P ≤ 1 / 2 * u := e3.trans e1
  have hx5 : 5 ≤ x := by linarith only [e3, e0]
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hθ1 : θ ≤ 1 := by rw [hθ]; exact Real.rpow_le_one_of_one_le_of_nonpos hu1 (by norm_num)
  have hu2 : u ^ 2 ≤ Real.exp (2400 * P / 8) := by
    rw [← Real.exp_log (show 0 < u ^ 2 by positivity), Real.log_pow]
    exact Real.exp_le_exp.2 (by push_cast; linarith only [e6])
  obtain ⟨W1, -⟩ := recTiles_range (κ := u) (hx ▸ hx5)
  rw [← hx] at W1
  have hWm' : ((100 * recTiles u : ℕ) : ℝ) ≤ (100 * m : ℕ) := by
    exact_mod_cast Nat.mul_le_mul_left 100 hWm
  have hW1' : Real.exp (2400 * P) ≤ (100 * recTiles u : ℕ) := (Real.exp_le_exp.2 e3).trans W1
  have hm1' := hW1'.trans hWm'
  -- the parameters of the late law
  have hslM : sl.M = (1 / a) ^ 2 := by
    rw [hsl]; simp only [GrowPar.scale, growTile]; rw [one_div, inv_pow]
  have hslE : sl.E = 4 + a ^ 2 * (Real.log (1 / a) / (2 * Real.pi) - u) := by
    rw [hsl]; simp only [GrowPar.scale, growTile, meshEnergy]
  have hslp' : sl.p' = 0 := by rw [hsl]; simp only [GrowPar.scale, growTile]
  have hslσ' : sl.σ' = 0 := by rw [hsl]; simp only [GrowPar.scale, growTile]
  have hslΛ' : sl.Λ' = 1 := by rw [hsl]; simp only [GrowPar.scale, growTile]
  -- the sites per unit
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = ⌈1 / a⌉₊ := ⟨_, rfl⟩
  have h1a : 1 / a ≤ Real.exp (c.A * u + 1) := by
    rw [← Real.log_le_iff_le_exp (by positivity)]; exact ha3
  have h1a' : 1 ≤ 1 / a := by
    rw [← Real.log_nonneg_iff (by positivity)]; exact le_trans (by positivity) ha2
  have hq2 : (q : ℝ) ≤ Real.exp ((c.A + 3) * u) := by
    have h2 := Nat.ceil_lt_add_one (show 0 ≤ 1 / a by positivity)
    rw [← hq] at h2
    calc (q : ℝ) ≤ 2 * (1 / a) := by linarith only [h2, h1a']
      _ ≤ Real.exp 1 * Real.exp (c.A * u + 1) := by
          gcongr; linarith only [Real.add_one_le_exp (1 : ℝ)]
      _ = Real.exp (1 + (c.A * u + 1)) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by linarith only [hu1])
  have hside : ((100 * m * q : ℕ) : ℝ) ≤ Real.exp ((c.C + 2 * c.A + 3) * u) := by
    rw [Nat.cast_mul]
    calc _ ≤ Real.exp (c.C * u) * Real.exp ((c.A + 3) * u) := by gcongr
      _ = Real.exp (c.C * u + (c.A + 3) * u) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith only [hA, hπ, hu0])
  have hside' : ((100 * recTiles u * q : ℕ) : ℝ) ≤ Real.exp ((c.C + 2 * c.A + 3) * u) := by
    refine le_trans ?_ hside
    exact_mod_cast Nat.mul_le_mul_right q (Nat.mul_le_mul_left 100 hWm)
  have hE8 : |sl.E| ≤ 8 := by
    have hl2 : Real.log (1 / a) ≤ 1 / a := (Real.log_le_sub_one_of_pos (by positivity)).trans
      (by linarith)
    have hl0 : 0 ≤ Real.log (1 / a) := Real.log_nonneg h1a'
    have h2 : Real.log (1 / a) / (2 * Real.pi) ≤ Real.log (1 / a) := div_le_self hl0 (by linarith)
    have h3 : 0 ≤ Real.log (1 / a) / (2 * Real.pi) := by positivity
    have h4 : u ≤ Real.log (1 / a) := by nlinarith only [ha2, hπ, hu0]
    have h5 : |Real.log (1 / a) / (2 * Real.pi) - u| ≤ 1 / a := by
      rw [abs_le]; constructor <;> linarith
    have h6 : a ≤ 1 := by rwa [le_div_iff₀ ha0, one_mul] at h1a'
    rw [hslE]
    calc |4 + a ^ 2 * (Real.log (1 / a) / (2 * Real.pi) - u)|
        ≤ |(4 : ℝ)| + |a ^ 2 * (Real.log (1 / a) / (2 * Real.pi) - u)| := abs_add_le _ _
      _ = 4 + a ^ 2 * |Real.log (1 / a) / (2 * Real.pi) - u| := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < a ^ 2)]; norm_num
      _ ≤ 4 + a ^ 2 * (1 / a) := by gcongr
      _ = 4 + a := by field_simp
      _ ≤ 8 := by linarith
  have hy5 : 8 * Real.exp (2400 * P / 8) ≤ Real.exp (2400 * P) := by
    calc 8 * Real.exp (2400 * P / 8) ≤ Real.exp (2100 * P) * Real.exp (2400 * P / 8) := by
          gcongr; linarith only [Real.add_one_le_exp (2100 * P), e0]
      _ = _ := by rw [← Real.exp_add]; ring_nf
  obtain ⟨s1, s2⟩ := screen_le (t := u) (y := 2400 * P) (η := c.η) (Q := 100 * P) (D := c.D)
    (D₂ := D₂) h10 (by positivity) (by linarith only [hη.2]) hD2 hθ1 (by
      refine le_trans (le_of_eq ?_) g8
      rw [mul_assoc _ (Real.exp (5 / 2 * (100 * P))), ← Real.exp_add, Real.rpow_two]
      congr 2; ring)
  have hWC : ((100 * recTiles u : ℕ) : ℝ) ≤ Real.exp (c.C * u) := hWm'.trans hmC
  have hlate : (t.withLate t.lateIn t.lateOut).IsTileLaw (sl.withLate 0 0 1 sl.rc) := by
    rw [growStart_withLate_tile, growStart_withLate_scale sl hslp' hslσ' hslΛ']
    exact htlaw
  subst hq
  have h3 := Hl u (Real.exp (2400 * P / 8)) hκ₂ hu2 ⌈1 / a⌉₊ (recTiles u) m sl.rc sl t ν 0 0 1
    t.lateIn t.lateOut hside' hside (by rw [hslM]; nlinarith only [h1a'])
    (by
      rw [hslM]
      calc (1 / a) ^ 2 ≤ Real.exp (c.A * u + 1) ^ 2 := by gcongr
        _ = Real.exp (2 * (c.A * u + 1)) := by rw [← Real.exp_natCast_mul]; norm_num
        _ ≤ _ := Real.exp_le_exp.2 (by nlinarith only [hC, hu1]))
    hE8 (hy5.trans hW1') (hy5.trans hm1') (by rw [mul_zero]; exact hc₁.le) zero_le_one htlaw
    hslp' hlate hν.prob hν.support
    (fun y z hyz => ((htscr ν hν (recTiles u) hWC).far (by exact_mod_cast s1) y z hyz).trans s2)
  simp only [growStart_withLate_scale sl hslp' hslσ' hslΛ', growStart_withLate_tile] at h3
  have hloc : locError 1 u (Real.exp (2400 * P / 8)) 0 (100 * recTiles u) (100 * m) ≤
      3 * (θ / K) := by
    have h4 : locError 1 u (Real.exp (2400 * P / 8)) (Real.exp (-(1300 * P))) (100 * recTiles u)
        (100 * m) ≤ 3 * (θ / K) := by
      refine loc_le hW1' hm1' ?_ ?_ ?_
      · rw [le_div_iff₀' hK0]; refine le_trans (le_of_eq ?_) g4; ring_nf
      · rw [le_div_iff₀' hK0, ← Real.exp_add]; refine le_trans (le_of_eq ?_) g5; ring_nf
      · rw [le_div_iff₀' hK0]; exact g6
    refine le_trans ?_ h4
    unfold locError
    gcongr
    positivity
  have hθK : θ / K * K = θ := div_mul_cancel₀ _ hK0.ne'
  have hθK0 : 0 < θ / K := by positivity
  have hmean : startEnergy sl t ν m ≤ (3 * Cin + 1) * u := by
    have h4 := (abs_le.1 h3.1).2
    have h5 : C₃ * locError 1 u (Real.exp (2400 * P / 8)) 0 (100 * recTiles u) (100 * m) ≤ θ := by
      calc _ ≤ C₃ * (3 * (θ / K)) := by gcongr
        _ ≤ θ / K * K := by rw [hK]; rw [hK] at hθK0; nlinarith only [hθK0, hC₃]
        _ = θ := hθK
    linarith only [h4, h5, hθ1, hu1, hstart]
  refine ⟨hmean, fun hl z => ?_, ?_⟩
  · have : IsProbabilityMeasure (startLaw sl t ν m) := by
      have h7 : IsProbabilityMeasure (t.law sl ν) :=
        Tile.law_isProbability htlaw hν.prob hν.support
      unfold startLaw; infer_instance
    have hl1 : Real.exp u ≤ ⌈Real.exp u⌉₊ := Nat.le_ceil _
    have h4 := h3.2 ⌈Real.exp u⌉₊ z
      ((Real.exp_le_exp.2 (by linarith only [hPu, hP0, hu0])).trans hl1) hl
    have hX : AEStronglyMeasurable (fun w => boxAvg (100 * m) ⌈Real.exp u⌉₊
        (siteEnergy (startUnits sl t m w)) z) (startLaw sl t ν m) := by
      refine AEMeasurable.aestronglyMeasurable ?_
      unfold boxAvg siteEnergy scatW
      refine AEMeasurable.const_mul (Finset.aemeasurable_fun_sum _ fun i _ =>
        Finset.aemeasurable_fun_sum _ fun j _ => ?_) _
      refine AEMeasurable.mul_const ?_ _
      exact (((growStart_units_aemeas htlaw hslp' hν.prob hν.support i j).sub_const
        _).norm).pow_const 2
    refine (growStart_excess_mono hX (a := startEnergy sl t ν (recTiles u)) ?_).trans
      (h4.trans ?_)
    · linarith only [hstart, hu0]
    · have h5 : Real.exp (2400 * P / 8) ^ 3 / (⌈Real.exp u⌉₊ : ℝ) ≤ θ / K := by
        rw [div_le_iff₀ (by positivity)]
        calc Real.exp (2400 * P / 8) ^ 3 = Real.exp (900 * P) * Real.exp (-u) * Real.exp u := by
              rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
              congr 1; push_cast; ring
          _ ≤ θ / K * ⌈Real.exp u⌉₊ := by
              gcongr
              rw [le_div_iff₀' hK0]
              refine le_trans (le_of_eq ?_) g7; ring
      calc _ ≤ C₃ * (3 * (θ / K) + θ / K) := by gcongr
        _ ≤ θ / K * K := by rw [hK]; rw [hK] at hθK0; nlinarith only [hθK0, hC₃]
        _ = θ := hθK
  · refine (LayerScreen.fourth_le htlaw hν.prob hν.support (htscr ν hν m hmC)).trans ?_
    calc 64 * Real.exp ((8 + c.η) * (100 * P))
        ≤ Real.exp (13 * P) * Real.exp ((8 + c.η) * (100 * P)) := by
          gcongr; linarith only [Real.add_one_le_exp (13 * P), e0]
      _ = Real.exp (13 * P + (8 + c.η) * (100 * P)) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith only [hPu, hP0, hu0, hη.2])

end AndersonEdge
