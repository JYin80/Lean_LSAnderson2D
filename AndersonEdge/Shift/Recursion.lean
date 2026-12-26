module

public import AndersonEdge.Shift.NearTile
public import AndersonEdge.Shift.Side
public import AndersonEdge.Shift.StepTools
public import AndersonEdge.Shift.Localize
public import AndersonEdge.Shift.MeshCompare
public import AndersonEdge.Shift.MeshProj
public import AndersonEdge.Shift.ScreenMain
public import AndersonEdge.Removal.Caps

/-!
# The recursion of the time-zero energy at bounded shifted energy

(64.1) [disp:recursion:1], (64.4) [disp:recursion:4] and (64.5) [disp:recursion:5] for every tile
with the properties of §§60–61 and every central shift law of the class. The bound at a level is
carried by an explicit majorant; no supremum over the class occurs.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

noncomputable section

namespace AndersonEdge

open Anderson2D.Transmission Anderson2D.Variation

namespace NearPar

/-- There is a tile with the properties of §§60–61 at every level `k ≥ k₀` and `|u| ≤ U`. -/
def Inhabited (c : NearPar) (χ : ℝ → ℝ) (U k₀ : ℝ) : Prop :=
  ∀ k u : ℝ, k₀ ≤ k → |u| ≤ U → ∃ t, c.Good χ k u t

/-- `F(k) ≤ B` at the level `k`, for all `|u| ≤ U`, every tile with the properties of §§60–61 and
every central shift law of the class. -/
def Bound (c : NearPar) (χ : ℝ → ℝ) (U k B : ℝ) : Prop :=
  ∀ u : ℝ, |u| ≤ U → ∀ t : Tile 100 (meshInv c.A k), c.Good χ k u t → ∀ ν : Measure ℝ,
    IsCentralShift 3 (c.cut k) (c.scale k u).p (c.scale k u).R ν →
      startEnergy (c.scale k u) t ν (recTiles k) ≤ B

end NearPar

open Filter Anderson2D.Sampling StepT

/-! ### The fields of the parameters -/

section Fields

variable (c : NearPar) (k u : ℝ) (s' s : TileScale) (q' : ℕ)

/-- The inverse variance of §60. -/
private theorem recursion_scale_M : (c.scale k u).M = (meshInv c.A k : ℝ) ^ 2 := by
  simp only [NearPar.scale, nearTile]

/-- The energy of §60. -/
private theorem recursion_scale_E :
    (c.scale k u).E = meshEnergy (meshInv c.A k : ℝ)⁻¹ u := by
  simp only [NearPar.scale, nearTile]

/-- The chart parameter of §60. -/
private theorem recursion_scale_v : (c.scale k u).v = k ^ 2 := by
  simp only [NearPar.scale, nearTile]

/-- The mark probability of §60. -/
private theorem recursion_scale_p : (c.scale k u).p = Real.exp (-k ^ (9 / 10 : ℝ)) := by
  simp only [NearPar.scale, nearTile]

/-- The density bound of §60. -/
private theorem recursion_scale_Λ : (c.scale k u).Λ = Real.exp (k ^ (17 / 20 : ℝ)) := by
  simp only [NearPar.scale, nearTile]

/-- The range of the central shift of §60. -/
private theorem recursion_scale_R : (c.scale k u).R = k ^ 3 * c.cut k := by
  simp only [NearPar.scale, nearTile, NearPar.cut]

/-- The accuracy of the central map of §60. -/
private theorem recursion_scale_a₀ : (c.scale k u).a₀ = c.a₀ := by
  simp only [NearPar.scale, nearTile]

/-- The law of §60 has no second alternative. -/
private theorem recursion_scale_late : (c.scale k u).p' = 0 := by
  simp only [NearPar.scale, nearTile]

/-- The second alternative of §60 has no strength. -/
private theorem recursion_scale_σ : (c.scale k u).σ' = 0 := by
  simp only [NearPar.scale, nearTile]

/-- The radius of the core of §60. -/
private theorem recursion_scale_rc : (c.scale k u).rc = 8 * meshInv c.A k := by
  simp only [NearPar.scale, nearTile]

/-- The mixed parameters keep the inverse variance, (64.2) [disp:recursion:2]. -/
private theorem recursion_mixed_M : (s'.mixed s q').M = s'.M := by
  simp only [TileScale.mixed, TileScale.withLate]

/-- The mixed parameters keep the energy, (64.2) [disp:recursion:2]. -/
private theorem recursion_mixed_E : (s'.mixed s q').E = s'.E := by
  simp only [TileScale.mixed, TileScale.withLate]

/-- The mixed parameters keep the chart parameter, (64.2) [disp:recursion:2]. -/
private theorem recursion_mixed_v : (s'.mixed s q').v = s'.v := by
  simp only [TileScale.mixed, TileScale.withLate]

/-- The mixed parameters keep the mark probability, (64.2) [disp:recursion:2]. -/
private theorem recursion_mixed_p : (s'.mixed s q').p = s'.p := by
  simp only [TileScale.mixed, TileScale.withLate]

/-- The mixed parameters keep the range of the shift, (64.2) [disp:recursion:2]. -/
private theorem recursion_mixed_R : (s'.mixed s q').R = s'.R := by
  simp only [TileScale.mixed, TileScale.withLate]

/-- The mixed parameters keep the accuracy of the central map, (64.2) [disp:recursion:2]. -/
private theorem recursion_mixed_a₀ : (s'.mixed s q').a₀ = s'.a₀ := by
  simp only [TileScale.mixed, TileScale.withLate]

/-- The probability of the second alternative of (64.2) [disp:recursion:2]. -/
private theorem recursion_mixed_late : (s'.mixed s q').p' = s.p := by
  simp only [TileScale.mixed, TileScale.withLate]

/-- The strength of the second alternative of (64.2) [disp:recursion:2]. -/
private theorem recursion_mixed_σ : (s'.mixed s q').σ' = s.p := by
  simp only [TileScale.mixed, TileScale.withLate]

/-- The input density of the second alternative of (64.2) [disp:recursion:2]. -/
private theorem recursion_mixed_lateIn {q q' : ℕ} [NeZero q'] (t' : Tile 100 q')
    (t : Tile 100 q) (ν : Measure ℝ) :
    (t'.mixed t ν).lateIn = meshProj 100 q q' t.F₁ := by
  simp only [Tile.mixed, Tile.withLate]

/-- The completed density of the second alternative of (64.2) [disp:recursion:2]. -/
private theorem recursion_mixed_lateOut {q q' : ℕ} [NeZero q'] (t' : Tile 100 q')
    (t : Tile 100 q) (ν : Measure ℝ) :
    (t'.mixed t ν).lateOut = meshProj 100 q q' (t.Fc ν) := by
  simp only [Tile.mixed, Tile.withLate]

/-- Replacing the second alternative by itself changes no parameter. -/
private theorem recursion_withLate_self (s : TileScale) :
    s.withLate s.p' s.σ' s.Λ' s.rc = s := by
  cases s
  simp only [TileScale.withLate]

/-- Replacing the densities of the second alternative by themselves changes no tile. -/
private theorem recursion_tile_self {b q : ℕ} (t : Tile b q) :
    t.withLate t.lateIn t.lateOut = t := by
  cases t
  simp only [Tile.withLate]

end Fields

/-! ### Measurability at time zero -/

/-- The state before every closure is the initial matrix. -/
private theorem recursion_state_empty (e : Removal) (hn : 0 < e.ncp) (w : e.Ω)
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

/-- The entries of the time-zero matrix of a pure law are measurable up to a null set. -/
private theorem recursion_units_aemeas {b q : ℕ} [NeZero b] [NeZero q] {s : TileScale}
    {t : Tile b q} {ν : Measure ℝ} {m : ℕ} [NeZero m] (h : t.IsTileLaw s) (hp : s.p' = 0)
    (hν : IsProbabilityMeasure ν) (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) (i j : Site (b * m)) :
    AEMeasurable (fun w => startUnits s t m w i j) (startLaw s t ν m) := by
  set e := tileRemoval (fun _ => 0) s 1 1 t ν m 1 with he
  have hr : e.IsRegular := tileRemoval_isRegular h hν hR one_pos
  have h1 : Measurable fun w : e.Ω => e.initial w i j := by
    have h2 := (e.state_measurable ∅ i j).comp (measurable_id.prodMk measurable_const :
      Measurable fun w : e.Ω => (w, fun _ : Fin e.m => (0 : ℝ)))
    refine (congrArg Measurable (funext fun w => ?_)).mp h2
    exact congrArg (fun S : Matrix (Site e.N) (Site e.N) ℂ => S i j)
      (recursion_state_empty e one_pos w _)
  exact ⟨_, h1, (startUnits_ae h hp).mono fun w hw =>
    (congrArg (fun S : Matrix (Site (b * m)) (Site (b * m)) ℂ => S i j) hw).symm⟩

/-- The mean positive excess decreases in the level, on a probability space. -/
private theorem recursion_excess_mono {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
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

/-! ### The three statements -/


/-- (64.1) [disp:recursion:1] with `t = k^{0.95}`: a bound at the level `t` gives a bound at the
level `k`. The additive exponent `D` of the tile must exceed a number that depends on `A` and `C`,
by the localization at each level. -/
theorem startEnergy_step {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (A C : ℝ) (hA : 0 < A) (hC : 1 ≤ C) :
    ∃ D₁ : ℝ, ∀ (c : NearPar) (U k₀ : ℝ), c.A = A → c.C = C → D₁ ≤ c.D → c.Valid →
      c.Inhabited χ U k₀ → ∃ Cr k₁ : ℝ, 0 < Cr ∧ ∀ k B : ℝ, k₁ ≤ k ^ (19 / 20 : ℝ) → 0 ≤ B →
        c.Bound χ U (k ^ (19 / 20 : ℝ)) B →
        c.Bound χ U k ((1 + Cr * (k ^ (19 / 20 : ℝ)) ^ (-500 : ℝ)) * B +
          Cr * (k ^ (19 / 20 : ℝ)) ^ (-500 : ℝ)) := by
  obtain ⟨C₁, B', κ₁, hC₁, Hm⟩ := start_mesh_compare (A + 1) 3 (by linarith)
  obtain ⟨D₂, C₃, c₁, κ₂, hC₃, hc₁, Hl⟩ := localize (2 * A + 3) 1 (by linarith) one_pos
  obtain ⟨C₄, hC₄, Hc⟩ := late_cap
  obtain ⟨C₂, hC₂, Hr⟩ := early_removal hχ
  refine ⟨max D₂ 0 + 1, fun c U k₀ hcA hcC hcD hc hin => ?_⟩
  subst hcA hcC
  have hD2 : D₂ + 1 ≤ c.D := (by gcongr; exact le_max_left _ _ : D₂ + 1 ≤ _).trans hcD
  have hD1 : 1 ≤ c.D := by linarith [le_max_right D₂ 0]
  have hCs := hc.Cs_pos
  have ha₀ := hc.a₀_gt
  have hη := hc.η_mem
  set c₀ : ℝ := min c.Cs 1 with hc₀
  have hc₀0 : 0 < c₀ := lt_min hCs one_pos
  -- the eventual facts in the coarse size `t`
  have E0 : ∀ᶠ t : ℝ in atTop, 5 ≤ 1 * t ^ (91 / 100 : ℝ) := ev_const (by norm_num) 5 1 one_pos
  have E1 : ∀ᶠ t : ℝ in atTop, 1 * t ^ (91 / 95 : ℝ) ≤ 1 / 2 * t ^ (1 : ℝ) :=
    ev_rpow (by norm_num) 1 (1 / 2) (by norm_num)
  have E2 : ∀ᶠ t : ℝ in atTop, (|c.C₀| + 2) * Real.log t ≤ 1 * t ^ (9 / 10 : ℝ) :=
    ev_log (by norm_num) _ 1 one_pos
  have E3 : ∀ᶠ t : ℝ in atTop, 1 * t ^ (17 / 20 : ℝ) ≤ 1 / 2 * t ^ (9 / 10 : ℝ) :=
    ev_rpow (by norm_num) 1 _ (by norm_num)
  have E4 : ∀ᶠ t : ℝ in atTop, 1 * t ^ (17 / 19 : ℝ) ≤ 1 / 2 * t ^ (18 / 19 : ℝ) :=
    ev_rpow (by norm_num) 1 _ (by norm_num)
  have E5 : ∀ᶠ t : ℝ in atTop, 4 ≤ 1 * t ^ (9 / 10 : ℝ) := ev_const (by norm_num) _ 1 one_pos
  have G1 := ev_small (show (91 / 95 : ℝ) < 1 by norm_num) one_pos 64 4 1 1 one_pos
  have G2 := ev_small (show (91 / 95 : ℝ) < 1 by norm_num) one_pos (C₂ * (16 * (5 + 32 * C₄))) 4 c₀
    0 hc₀0
  have G3 := ev_small (show (0 : ℝ) < 18 / 19 by norm_num) (by norm_num) (15 * C₁ + 1) 0 1 2 one_pos
  have G4 := ev_small (show (0 : ℝ) < 91 / 100 by norm_num) (by norm_num) 1 0 (3 / 2) 0
    (by norm_num)
  have G5 := ev_small (show (91 / 100 : ℝ) < 18 / 19 by norm_num) (by norm_num) 1 (1 / 2) 1 0
    one_pos
  have G6 := ev_small (show (0 : ℝ) < 1 by norm_num) one_pos 1 0 1 0 one_pos
  have G7 := ev_small (show (0 : ℝ) < 91 / 95 by norm_num) (by norm_num) 1 0 1 0 one_pos
  have G8 := ev_small (show (9 / 10 : ℝ) < 91 / 100 by norm_num) (by norm_num)
    (20000 * (6 + |D₂|)) (5 / 2) (1 / 8) 2 (by norm_num)
  have E6 : ∀ᶠ t : ℝ in atTop, 2 * Real.log t ≤ 1 / 8 * t ^ (91 / 100 : ℝ) :=
    ev_log (by norm_num) 2 _ (by norm_num)
  have E7 : ∀ᶠ t : ℝ in atTop, |B'| * 2 * t ^ (91 / 95 : ℝ) ≤ c.A * t ^ (1 : ℝ) :=
    ev_rpow (by norm_num) _ c.A hA
  have E8 : ∀ᶠ t : ℝ in atTop, U ≤ 1 * t ^ (91 / 95 : ℝ) := ev_const (by norm_num) _ 1 one_pos
  obtain ⟨T, hT⟩ := eventually_atTop.1 (((((E0.and E1).and (E2.and E3)).and ((E4.and E5).and
    (G1.and G2))).and (((G3.and G4).and (G5.and G6)).and ((G7.and G8).and (E6.and E7)))).and
      (E8.and (eventually_ge_atTop (max (max (max κ₁ κ₂) (max k₀ 10))
        (max (6 * c.A + 7) (max (1 / c₁) (U / c.A)))))))
  refine ⟨9 + 12 * C₃ + C₁, max T 1, by positivity, fun k B hk hB hBt u hu tk htk ν hν => ?_⟩
  -- the two sizes
  have hk0 : 0 < k := by
    have h1 : 0 < k ^ (19 / 20 : ℝ) := by linarith [(le_max_right T 1).trans hk]
    rcases lt_trichotomy k 0 with h | h | h
    · exfalso
      rw [Real.rpow_def_of_neg h] at h1
      have h2 : Real.cos (19 / 20 * Real.pi) ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [Real.pi_pos])
          (by linarith [Real.pi_pos])
      nlinarith [Real.exp_pos (Real.log k * (19 / 20))]
    · rw [h, Real.zero_rpow (by norm_num)] at h1; exact absurd h1 (lt_irrefl _)
    · exact h
  set t : ℝ := k ^ (19 / 20 : ℝ) with ht
  obtain ⟨⟨⟨⟨⟨e0, e1⟩, e2, e3⟩, ⟨e4, e5⟩, g1, g2⟩, ⟨⟨g3, g4⟩, g5, g6⟩, ⟨g7, g8⟩, e6, e7⟩,
    e8, eT⟩ :=
    hT t ((le_max_left _ _).trans hk)
  simp only [max_le_iff] at eT
  obtain ⟨⟨⟨hκ₁, hκ₂⟩, hk₀, h10⟩, h6A, hc₁t, hUt⟩ := eT
  have ht0 : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hkt : k = t ^ (20 / 19 : ℝ) := by rw [ht, ← Real.rpow_mul hk0.le]; norm_num
  have hkp (a : ℝ) : k ^ a = t ^ (20 / 19 * a) := by rw [hkt, ← Real.rpow_mul ht0.le]
  have hk91 : k ^ (91 / 100 : ℝ) = t ^ (91 / 95 : ℝ) := by rw [hkp]; norm_num
  have hk90 : k ^ (9 / 10 : ℝ) = t ^ (18 / 19 : ℝ) := by rw [hkp]; norm_num
  have hk85 : k ^ (17 / 20 : ℝ) = t ^ (17 / 19 : ℝ) := by rw [hkp]; norm_num
  have htk1 : t ≤ k := by
    rw [hkt]; exact Real.self_le_rpow_of_one_le ht1 (by norm_num)
  have hk2 : k ≤ t ^ 2 := by
    rw [hkt, ← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
  have hyx : t ^ (91 / 100 : ℝ) ≤ t ^ (91 / 95 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
  set θ : ℝ := t ^ (-500 : ℝ) with hθ
  set x : ℝ := t ^ (91 / 95 : ℝ) with hx
  set y : ℝ := t ^ (91 / 100 : ℝ) with hy
  simp only [Real.rpow_one, Real.rpow_zero, one_mul, mul_one, Real.exp_zero] at *
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht1 (by norm_num)
  have ht2 : t ^ 2 ≤ Real.exp (y / 8) := by
    rw [← Real.exp_log (show 0 < t ^ 2 by positivity), Real.log_pow]
    exact Real.exp_le_exp.2 (by push_cast; linarith)
  -- the two sides and the two meshes
  obtain ⟨w1, w2⟩ := recTiles_range (κ := t) (by linarith)
  obtain ⟨W1, W2⟩ := recTiles_range (κ := k) (by rw [hk91]; linarith)
  rw [hk91] at W1 W2
  set W₀ : ℝ := ((100 * recTiles t : ℕ) : ℝ) with hW₀
  set W : ℝ := ((100 * recTiles k : ℕ) : ℝ) with hW
  obtain ⟨q1, q2⟩ := meshInv_range (A := c.A) (k := t) (by positivity)
  obtain ⟨r1, r2⟩ := meshInv_range (A := c.A) (k := k) (by positivity)
  have hW0 : 0 < W := (Real.exp_pos _).trans_le W1
  have hW₀0 : 0 < W₀ := (Real.exp_pos _).trans_le w1
  have hq'0 : (0 : ℝ) < meshInv c.A t := (Real.exp_pos _).trans_le q1
  have hq0 : (0 : ℝ) < meshInv c.A k := (Real.exp_pos _).trans_le r1
  -- the tile of the coarse level and the mixed tile
  obtain ⟨tt, htt⟩ := hin t u hk₀ hu
  have hsk : (c.scale k u).p = Real.exp (-t ^ (18 / 19 : ℝ)) := by
    rw [recursion_scale_p, hk90]
  have hst : (c.scale t u).p = Real.exp (-t ^ (9 / 10 : ℝ)) := recursion_scale_p c t u
  have hx90 : t ^ (9 / 10 : ℝ) ≤ t ^ (18 / 19 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
  have hsmall : (c.scale t u).p * (c.scale t u).Λ + (c.scale k u).p * (c.scale k u).Λ ≤ 1 / 2 := by
    have h1 : (c.scale t u).p * (c.scale t u).Λ ≤ 1 / 4 := by
      rw [recursion_scale_p, recursion_scale_Λ]; exact quarter_le e3 e5
    have h2 : (c.scale k u).p * (c.scale k u).Λ ≤ 1 / 4 := by
      rw [recursion_scale_p, recursion_scale_Λ, hk90, hk85]; exact quarter_le e4 (e5.trans hx90)
    linarith
  have hrc : (c.scale t u).rc ≤ 9 * meshInv c.A t := by rw [recursion_scale_rc]; omega
  have hTm := mixed_isTileLaw htk.law htt.law hν.prob hν.support (recursion_scale_rc c k u).le
    hrc hsmall
  set sm : TileScale := (c.scale t u).mixed (c.scale k u) (meshInv c.A t) with hsm
  set tm : Tile 100 (meshInv c.A t) := tt.mixed tk ν with htm
  -- the fields of the mixed parameters
  have smM : sm.M = (meshInv c.A t : ℝ) ^ 2 := by rw [hsm, recursion_mixed_M, recursion_scale_M]
  have smp : sm.p = Real.exp (-t ^ (9 / 10 : ℝ)) := by rw [hsm, recursion_mixed_p, hst]
  have smR : sm.R = t ^ 3 * c.cut t := by rw [hsm, recursion_mixed_R, recursion_scale_R]
  have hv : sm.a₀ * sm.v = c.a₀ * t ^ 2 := by
    rw [hsm, recursion_mixed_a₀, recursion_mixed_v, recursion_scale_a₀, recursion_scale_v]
  have smσ : sm.σ' = (c.scale k u).p := recursion_mixed_σ _ _ _
  -- the scalar and the additive error of the change of the mesh
  have hp0 : 0 < (c.scale k u).p := htk.law.p_pos
  have hC₁k : 15 * (C₁ * k * (c.scale k u).p) ≤ θ := by
    have h1 : (15 * C₁) * t ^ (2 : ℝ) * Real.exp (-t ^ (18 / 19 : ℝ)) ≤ θ := by
      refine le_trans ?_ g3; gcongr; linarith
    rw [hsk]
    calc _ = 15 * C₁ * k * Real.exp (-t ^ (18 / 19 : ℝ)) := by ring
      _ ≤ 15 * C₁ * t ^ 2 * Real.exp (-t ^ (18 / 19 : ℝ)) := by gcongr
      _ ≤ θ := by simpa using h1
  have hz0 : 0 ≤ C₁ * k * (c.scale k u).p := by positivity
  have ha : (1 + C₁ * k * (c.scale k u).p) ^ 4 ≤ 1 + θ := pow_four_le hz0 hC₁k hθ1
  have hw : W ^ (2 - 3 : ℝ) ≤ θ := by
    rw [show (2 - 3 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    refine le_trans ?_ g7
    rw [Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) W1
  -- (62.3)
  have hlogW : x ≤ Real.log W := by rw [Real.le_log_iff_exp_le hW0]; exact W1
  have hx5 : 5 ≤ x := e0.trans hyx
  have hlogW' : Real.log W ≤ 2 * x := by linarith only [log_two_exp hW0 W2, hx5]
  have h1 := Hm k ((meshInv c.A k : ℝ)⁻¹) u (hκ₁.trans htk1) (meshInv c.A k) (meshInv c.A t)
    (recTiles k) (c.scale k u) sm tk tm ν (by positivity) (by simp)
    (by
      rw [one_div, inv_inv]
      linarith only [log_two_exp hq0 r2, htk1, ht1])
    (by
      rw [← div_eq_mul_inv, div_le_one hq0]
      exact_mod_cast Nat.ceil_mono (Real.exp_le_exp.2 (by gcongr)))
    (by
      refine le_trans (hk2.trans (ht2.trans ?_)) W1
      exact Real.exp_le_exp.2 (by linarith only [hyx, e0]))
    (by
      have h2 : c.A * t ≤ Real.log (meshInv c.A t) := by
        rw [Real.le_log_iff_exp_le hq'0]; exact q1
      calc B' * Real.log W ≤ |B'| * (2 * x) := by
            refine mul_le_mul (le_abs_self _) hlogW' (by linarith only [hx5, hlogW]) (abs_nonneg _)
        _ ≤ _ := by linarith only [h2, e7])
    (by
      exact abs_le_sq (hu.trans e8) (by linarith only [hx5]) hlogW)
    (by rw [recursion_scale_M, inv_pow, inv_inv]) (recursion_scale_E c k u) smM
    (by rw [hsm, recursion_mixed_E, recursion_scale_E]) (recursion_scale_late c k u)
    (recursion_scale_rc c k u).le (recursion_mixed_late _ _ _) smσ htk.law hTm hν.prob hν.support
    (recursion_mixed_lateIn _ _ _) (recursion_mixed_lateOut _ _ _)
  -- the removal of the marked contacts of the coarse level
  set τ : ℝ := Real.exp (-(c₀ * t)) with hτ
  have hτ0 : 0 < τ := Real.exp_pos _
  have hτ1 : τ ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith only [hc₀0, ht0])
  have hcut0 : 0 < c.cut t := by unfold NearPar.cut; positivity
  have hpcut : 4 * sm.p ≤ c.cut t := by rw [smp]; exact cut_le h10 e2
  have ht3 : t + 2 ≤ t ^ 3 := by nlinarith only [h10, mul_self_nonneg t]
  have hcutR : 4 * c.cut t ≤ sm.R := by
    rw [smR]
    gcongr
    linarith only [ht3, h10]
  have hinc := mixed_incident (s := c.scale k u) (t := tk) (ν := ν) hrc
    (htt.incident τ (Real.exp_le_exp.2 (by nlinarith only [min_le_left c.Cs 1, ht0, hc₀])) hτ1 1
      le_rfl)
  have hL2 : Real.exp ((3 * c.A + 3) * t) ^ 2 * Real.exp (-(c.a₀ * t ^ 2)) ≤ Real.exp (-t) := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    push_cast
    have h2 : (6 * c.A + 7) * t ≤ 1 * t ^ 2 := by nlinarith only [h6A, ht0]
    have h3 : 1 * t ^ 2 ≤ c.a₀ * t ^ 2 := by gcongr
    linarith only [h2, h3]
  have hL0 : 1 ≤ Real.exp ((3 * c.A + 3) * t) := Real.one_le_exp (by positivity)
  have hL1 : 2 * Real.exp ((3 * c.A + 3) * t) * Real.exp (-(sm.a₀ * sm.v)) ≤ 1 := by
    rw [hv]
    have h2 : Real.exp (-t) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) (by linarith only [Real.add_one_le_exp t, h10])
    have h3 : Real.exp ((3 * c.A + 3) * t) * Real.exp (-(c.a₀ * t ^ 2)) ≤
        Real.exp ((3 * c.A + 3) * t) ^ 2 * Real.exp (-(c.a₀ * t ^ 2)) := by
      gcongr; nlinarith only [hL0]
    linarith only [h2, h3, hL2]
  have hσ1 : sm.σ' ≤ 1 := by
    rw [smσ, hsk]; exact Real.exp_le_one_iff.2 (by linarith only [e5, hx90])
  have h2 := Hr 100 (meshInv c.A t) (recTiles k) 1 sm tm (c.cut t) τ c.ξ (t ^ (-600 : ℝ))
    (t ^ (604 : ℝ)) (Real.exp (-(c.D * t))) t (Real.exp ((3 * c.A + 3) * t)) _ hTm hσ1 hpcut
    hcutR hτ0 hτ1 le_rfl (by positivity) (Real.exp_pos _).le ht0.le hL0 hL1 hc.ξ_pos hinc
    (Hc 100 (meshInv c.A t) (recTiles k) sm _ tm hTm (Real.exp_pos _))
  have hmixp : 0 < sm.p := hTm.p_pos
  have hcs := cutShift_isCentralShift hχ hmixp hpcut hτ0 hτ1 le_rfl hcutR (n := 1)
  have h0 := startEnergy_mix (m := recTiles k) (n := 1) hχ hTm hcs.prob hcs.support hcut0
    hτ0 hτ1 le_rfl
  rw [h0, hv] at h2
  -- the errors of the removal
  have hcapv : C₄ * ((100 * recTiles k * meshInv c.A t : ℕ) : ℝ) ^ 2 * Real.sqrt sm.M /
      Real.exp ((3 * c.A + 3) * t) ≤ 32 * C₄ * Real.exp (-t) := by
    have h3 := cap_le (A := c.A) e1 hC₄ hW0.le hq'0.le W2 q2 ht0.le
    rwa [hW, ← Nat.cast_mul, ← smM] at h3
  have htail : (totalShift χ (c.cut t) sm.p τ 1).real {z | sm.R < |z|} ≤ 2 * Real.exp (-t) := by
    refine (totalShift_tail hχ hmixp hpcut hτ0 hτ1 le_rfl
      (by linarith only [hcutR, hcut0])).trans ?_
    gcongr
    have h3 : sm.R / c.cut t = t ^ 3 := by
      rw [smR]; field_simp
    have h4 : 0.51 * sm.p / c.cut t ≤ 1 := by
      rw [div_le_one hcut0]; linarith only [hpcut, hmixp]
    rw [h3]; linarith only [h4, ht3]
  have hr₂ := removal_error (a := sm.p / c.cut t) ht0.le (min_le_right c.Cs 1) hW0.le W2 hC₂ hC₄
    (by positivity) ((div_le_one hcut0).2 (by linarith only [hpcut, hmixp])) htail (by positivity)
    hcapv hL2 measureReal_nonneg (by positivity)
  have hr₂' := hr₂.trans g2
  have hr₁ : 4 * t * W ^ 4 * Real.exp (-(c.D * t)) ≤ θ := by
    refine le_trans ?_ g1
    calc 4 * t * W ^ 4 * Real.exp (-(c.D * t))
        ≤ 4 * t * (2 * Real.exp x) ^ 4 * Real.exp (-t) := by
          gcongr; nlinarith only [hD1, ht0]
      _ = 64 * t * Real.exp x ^ 4 * Real.exp (-t) := by ring
      _ = _ := by rw [← Real.exp_natCast_mul]; norm_num
  -- (63.3)
  have hs18 : t ^ (-1 : ℝ) ≤ c₁ := by
    rw [Real.rpow_neg_one]
    have h3 := inv_anti₀ (by positivity) hc₁t
    simpa using h3
  have hside : ∀ {V z : ℝ}, 0 ≤ V → V ≤ 2 * Real.exp z → z ≤ t →
      V * meshInv c.A t ≤ Real.exp ((2 * c.A + 3) * t) := by
    intro V z hV hVz hz
    calc V * meshInv c.A t ≤ 2 * Real.exp z * (2 * Real.exp (c.A * t)) := by gcongr
      _ = 4 * Real.exp (z + c.A * t) := by rw [Real.exp_add]; ring
      _ ≤ Real.exp (2 * t) * Real.exp (z + c.A * t) := by
          gcongr; linarith only [Real.add_one_le_exp (2 * t), h10]
      _ ≤ _ := by
          rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
          have := mul_pos hc.A_pos ht0
          linarith only [this, hz]
  have hy5 : 8 * Real.exp (y / 8) ≤ Real.exp y := by
    have h3 : Real.exp (y / 8) * 8 ≤ Real.exp (y / 8) * Real.exp (7 / 8 * y) := by
      gcongr
      have h4 : Real.exp 4 ≤ Real.exp (7 / 8 * y) := Real.exp_le_exp.2 (by linarith only [e0])
      have h5 : (8 : ℝ) ≤ Real.exp 4 := by
        have : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_natCast_mul]; norm_num
        rw [this]
        calc (8 : ℝ) ≤ 2 ^ 4 := by norm_num
          _ ≤ _ := by gcongr; linarith [Real.exp_one_gt_d9]
      linarith only [h4, h5]
    rw [← Real.exp_add, show y / 8 + 7 / 8 * y = y by ring] at h3
    linarith only [h3]
  have hx0 : x ≤ t := by linarith only [e1, ht0]
  have hq1 : (1 : ℝ) ≤ meshInv c.A t := (Real.one_le_exp (by positivity)).trans q1
  have hE8 : |(c.scale t u).E| ≤ 8 := by
    rw [recursion_scale_E]
    refine energy_le hq1 ?_
    rw [div_le_iff₀ hc.A_pos] at hUt
    linarith only [hu, hUt, q1, Real.add_one_le_exp (c.A * t)]
  obtain ⟨s1, s2⟩ := screen_le (η := c.η) (Q := t ^ (9 / 10 : ℝ)) h10 (by positivity) hη.2 hD2 hθ1
    (by simpa using g8)
  have hTm' : (tt.withLate (meshProj 100 _ _ tk.F₁) (meshProj 100 _ _ (tk.Fc ν))).IsTileLaw
      ((c.scale t u).withLate (c.scale k u).p (c.scale k u).p (c.scale k u).Λ
        (9 * meshInv c.A t)) := by
    rw [hsm, htm] at hTm; unfold Tile.mixed TileScale.mixed at hTm; exact hTm
  have hcs' : IsCentralShift 3 (c.cut t) (c.scale t u).p (c.scale t u).R
      (cutShift χ (c.cut t) sm.p τ 1 sm.R) := by
    rw [hsm, recursion_mixed_p, recursion_mixed_R] at hcs ⊢; exact hcs
  have h3 := Hl t (Real.exp (y / 8)) hκ₂ ht2 (meshInv c.A t) (recTiles t) (recTiles k)
    (9 * meshInv c.A t) (c.scale t u) tt (cutShift χ (c.cut t) sm.p τ 1 sm.R) (c.scale k u).p
    (c.scale k u).p (c.scale k u).Λ (meshProj 100 _ _ tk.F₁) (meshProj 100 _ _ (tk.Fc ν))
    (by rw [Nat.cast_mul]; exact hside hW₀0.le w2 (hyx.trans hx0))
    (by rw [Nat.cast_mul]; exact hside hW0.le W2 hx0)
    (by rw [recursion_scale_M]; nlinarith only [hq1])
    (by
      rw [recursion_scale_M]
      exact mesh_sq_le hq'0.le q2 (by linarith only [h10]))
    hE8 (hy5.trans w1) (hy5.trans ((Real.exp_le_exp.2 hyx).trans W1))
    (by
      rw [hsk, ← Real.exp_natCast_mul, show ((4 : ℕ) : ℝ) * (y / 8) = 1 / 2 * y by push_cast; ring]
      refine (g5.trans ?_).trans hs18
      exact Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num))
    (by rw [← smσ]; exact hσ1) htt.law (recursion_scale_late c t u) hTm' hcs.prob hcs'.support
    (fun a b hab => (LayerScreen.far (htt.screen _ hcs' (recTiles t) (by
      refine w2.trans (two_exp_le (y := y) (by linarith only [hyx, e1]) h10 hc.C_ge)))
      (by exact_mod_cast s1) a b hab).trans s2)
  have h4 : startEnergy sm tm (cutShift χ (c.cut t) sm.p τ 1 sm.R) (recTiles k) -
      startEnergy (c.scale t u) tt (cutShift χ (c.cut t) sm.p τ 1 sm.R) (recTiles t) ≤
      C₃ * locError 1 t (Real.exp (y / 8)) (c.scale k u).p (100 * recTiles t)
        (100 * recTiles k) := by
    rw [hsm, htm]; unfold Tile.mixed TileScale.mixed; exact (abs_le.1 h3.1).2
  have hη3 : locError 1 t (Real.exp (y / 8)) (c.scale k u).p (100 * recTiles t)
      (100 * recTiles k) ≤ 3 * θ := by
    rw [hsk]
    exact loc_le w1 ((Real.exp_le_exp.2 hyx).trans W1) g4 g5 g6
  have h5 : startEnergy (c.scale t u) tt (cutShift χ (c.cut t) sm.p τ 1 sm.R) (recTiles t) ≤ B :=
    hBt u hu tt htt _ hcs'
  have hfin := step_combine (θ := θ) hθ0.le hθ1 hB hC₁.le hC₃.le (lateEnergy_nonneg sm tm _) h1
    (by rw [mul_assoc C₂] at h2; exact h2) (by linarith only [h4, h5]) ha (factor_le h10)
    (Real.exp_pos _).le hr₁ hr₂' hη3 hw
  exact hfin

/-- (64.4) [disp:recursion:4] with the majorant `B (2 - 1/k)`: iteration of (64.1)
[disp:recursion:1] down to a bounded level, where the energy is bounded by unitarity. -/
theorem recursion_bound {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (A C : ℝ) (hA : 0 < A) (hC : 1 ≤ C) :
    ∃ D₁ : ℝ, ∀ (c : NearPar) (U k₀ : ℝ), c.A = A → c.C = C → D₁ ≤ c.D → c.Valid →
      c.Inhabited χ U k₀ → ∃ B k₁ : ℝ, 0 < B ∧ 1 ≤ k₁ ∧ ∀ k : ℝ, k₁ ≤ k →
        c.Bound χ U k (B * (2 - 1 / k)) := by
  obtain ⟨D₁, H1⟩ := startEnergy_step hχ A C hA hC
  refine ⟨D₁, fun c U k₀ hcA hcC hcD hc hin => ?_⟩
  obtain ⟨Cr, k₁, hCr, H1⟩ := H1 c U k₀ hcA hcC hcD hc hin
  -- the threshold for the level `t`
  set k₂ : ℝ := max (max k₁ (2 ^ (20 : ℕ))) (6 * Cr) with hk₂
  have hk₂a : k₁ ≤ k₂ := (le_max_left _ _).trans (le_max_left _ _)
  have hk₂b : (2 : ℝ) ^ (20 : ℕ) ≤ k₂ := (le_max_right _ _).trans (le_max_left _ _)
  have hk₂c : 6 * Cr ≤ k₂ := le_max_right _ _
  have hk₂1 : (1 : ℝ) ≤ k₂ := le_trans (by norm_num) hk₂b
  have hk₂0 : 0 < k₂ := by linarith
  set κ : ℝ := k₂ ^ (20 / 19 : ℝ) with hκ
  set B : ℝ := max 1 (((100 * recTiles κ : ℕ) : ℝ) ^ 2) with hB
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB0 : 0 < B := by linarith
  have hκ1 : k₂ ≤ κ := by
    calc k₂ = k₂ ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hk₂1 (by norm_num)
  refine ⟨B, k₂, hB0, hk₂1, ?_⟩
  -- the base: every level up to `κ`
  have hbase : ∀ k : ℝ, k₂ ≤ k → k ≤ κ → c.Bound χ U k (B * (2 - 1 / k)) := by
    intro k hk hkκ u _ t ht ν hν
    have hk0 : 0 < k := by linarith
    have h1 := startEnergy_le ht.law hν.prob hν.support (m := recTiles k)
    have h2 : ((100 * recTiles k : ℕ) : ℝ) ^ 2 ≤ B := by
      refine le_trans ?_ (le_max_right _ _)
      gcongr
      unfold recTiles
      gcongr
    have h3 : 1 / k ≤ 1 := by rw [div_le_one hk0]; linarith
    calc _ ≤ B * 1 := by rw [mul_one]; exact h1.trans h2
      _ ≤ _ := by gcongr; linarith
  -- the step
  have hstep : ∀ k : ℝ, κ ≤ k → c.Bound χ U (k ^ (19 / 20 : ℝ))
      (B * (2 - 1 / k ^ (19 / 20 : ℝ))) → c.Bound χ U k (B * (2 - 1 / k)) := by
    intro k hk hb
    have hk1 : 1 ≤ k := by linarith
    have hk0 : 0 < k := by linarith
    set t := k ^ (19 / 20 : ℝ) with ht
    have ht2 : k₂ ≤ t := by
      calc k₂ = κ ^ (19 / 20 : ℝ) := by
            rw [hκ, ← Real.rpow_mul hk₂0.le]; norm_num
        _ ≤ _ := Real.rpow_le_rpow (by linarith) hk (by norm_num)
    have ht0 : 0 < t := by linarith
    have ht1 : 1 ≤ t := by linarith
    have hkt : k = t ^ (20 / 19 : ℝ) := by
      rw [ht, ← Real.rpow_mul hk0.le]; norm_num
    -- `k ≥ 2 t`
    have h2t : 2 * t ≤ k := by
      have h1 : (2 : ℝ) ≤ t ^ (1 / 19 : ℝ) := by
        calc (2 : ℝ) = ((2 : ℝ) ^ (19 : ℝ)) ^ (1 / 19 : ℝ) := by
              rw [← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ _ := by
              refine Real.rpow_le_rpow (by positivity) (le_trans ?_ (hk₂b.trans ht2)) (by norm_num)
              rw [show (19 : ℝ) = ((19 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
              norm_num
      calc 2 * t ≤ t ^ (1 / 19 : ℝ) * t := by gcongr
        _ = t ^ (1 / 19 : ℝ) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = k := by rw [← Real.rpow_add ht0, hkt]; norm_num
    have hr : Cr * t ^ (-500 : ℝ) ≤ 1 / (6 * t) := by
      have h1 : t ^ (-500 : ℝ) ≤ t ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
      have h2 : t ^ (-2 : ℝ) = 1 / t ^ 2 := by
        rw [Real.rpow_neg ht0.le, one_div]; norm_num
      calc Cr * t ^ (-500 : ℝ) ≤ Cr * (1 / t ^ 2) := by rw [← h2]; gcongr
        _ ≤ (t / 6) * (1 / t ^ 2) := by gcongr; linarith
        _ = _ := by field_simp
    have h1t : 1 / t ≤ 1 := by rw [div_le_one ht0]; exact ht1
    have h0t : 0 < 1 / t := by positivity
    have hnn : 0 ≤ B * (2 - 1 / t) := by apply mul_nonneg hB0.le; linarith
    have hs := H1 k _ (hk₂a.trans ht2) hnn hb
    intro u hu tl htl ν hν
    refine (hs u hu tl htl ν hν).trans ?_
    have hkk : 1 / k ≤ 1 / (2 * t) := one_div_le_one_div_of_le (by positivity) h2t
    have hX0 : 0 ≤ Cr * t ^ (-500 : ℝ) := by positivity
    set X := Cr * t ^ (-500 : ℝ) with hX
    have e1 : 1 / (2 * t) = (1 / t) / 2 := by field_simp
    have e2 : 1 / (6 * t) = (1 / t) / 6 := by field_simp
    rw [e1] at hkk; rw [e2] at hr
    set z := 1 / t with hz
    have h3 : X * (B * (2 - z)) + X ≤ B * (z / 2) := by
      calc X * (B * (2 - z)) + X ≤ X * (B * 2) + X * B := by
            gcongr
            · linarith
            · nlinarith
        _ = 3 * B * X := by ring
        _ ≤ 3 * B * (z / 6) := by gcongr
        _ = _ := by ring
    nlinarith
  -- the iteration
  have hiter : ∀ n : ℕ, ∀ k : ℝ, k₂ ≤ k → k ≤ κ ^ ((20 / 19 : ℝ) ^ n) →
      c.Bound χ U k (B * (2 - 1 / k)) := by
    intro n
    induction n with
    | zero => intro k h1 h2; exact hbase k h1 (by simpa using h2)
    | succ n ih =>
      intro k h1 h2
      rcases le_total k κ with h | h
      · exact hbase k h1 h
      · refine hstep k h (ih _ ?_ ?_)
        · calc k₂ = κ ^ (19 / 20 : ℝ) := by
                rw [hκ, ← Real.rpow_mul hk₂0.le]; norm_num
            _ ≤ _ := Real.rpow_le_rpow (by linarith) h (by norm_num)
        · calc k ^ (19 / 20 : ℝ) ≤ (κ ^ ((20 / 19 : ℝ) ^ (n + 1))) ^ (19 / 20 : ℝ) :=
                Real.rpow_le_rpow (by linarith) h2 (by norm_num)
            _ = _ := by
                rw [← Real.rpow_mul (by linarith)]
                refine congrArg (fun z : ℝ => κ ^ z) ?_
                rw [pow_succ]; ring
  intro k hk
  have hκ2 : 1 < κ := lt_of_lt_of_le (lt_of_lt_of_le (by norm_num) hk₂b) hκ1
  have ht : Tendsto (fun n : ℕ => κ ^ ((20 / 19 : ℝ) ^ n)) atTop atTop :=
    (tendsto_rpow_atTop_of_base_gt_one κ hκ2).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  obtain ⟨n, hn⟩ := (ht.eventually_ge_atTop k).exists
  exact hiter n k hk hn

/-- (64.5) [disp:recursion:5] and the fourth moment, for every tile with the properties of §§60–61,
every central shift law of the class and every side from `W(k)` to `e^{Ck}`, with both coefficients
equal to one. Only the threshold on `k` depends on the constants. -/
theorem near_start {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (A C : ℝ) (hA : 0 < A) (hC : 1 ≤ C) :
    ∃ D₁ : ℝ, ∀ (c : NearPar) (U k₀ : ℝ), c.A = A → c.C = C → D₁ ≤ c.D → c.Valid →
      c.Inhabited χ U k₀ → ∃ k₂ : ℝ, ∀ k u : ℝ, k₂ ≤ k → |u| ≤ U →
      ∀ t : Tile 100 (meshInv c.A k), c.Good χ k u t → ∀ ν : Measure ℝ,
      IsCentralShift 3 (c.cut k) (c.scale k u).p (c.scale k u).R ν →
      ∀ (m : ℕ) [NeZero m], recTiles k ≤ m → ((100 * m : ℕ) : ℝ) ≤ Real.exp (c.C * k) →
        startEnergy (c.scale k u) t ν m ≤ k ∧
        (⌈Real.exp k⌉₊ ≤ 100 * m → ∀ z : Site (100 * m),
          ∫ w, max (boxAvg (100 * m) ⌈Real.exp k⌉₊
            (siteEnergy (startUnits (c.scale k u) t m w)) z - k) 0
              ∂startLaw (c.scale k u) t ν m ≤ k ^ (-500 : ℝ)) ∧
        (((100 * m : ℕ) : ℝ) ^ 2)⁻¹ * ∫ w, fourthEnergy (startUnits (c.scale k u) t m w)
          ∂startLaw (c.scale k u) t ν m ≤ Real.exp (2 * k) := by
  obtain ⟨D₁, Hb⟩ := recursion_bound hχ A C hA hC
  obtain ⟨D₂, C₃, c₁, κ₂, hC₃, hc₁, Hl⟩ := localize (2 * A + C + 2) 1 (by linarith) one_pos
  refine ⟨max D₁ (D₂ + 1), fun c U k₀ hcA hcC hcD hc hin => ?_⟩
  obtain ⟨B, k₁, hB, -, Hk⟩ := Hb c U k₀ hcA hcC ((le_max_left _ _).trans hcD) hc hin
  subst hcA hcC
  have hD2 : D₂ + 1 ≤ c.D := (le_max_right _ _).trans hcD
  have hη := hc.η_mem
  set K := 4 * C₃ + 1 with hK
  have hK0 : 0 < K := by positivity
  -- the eventual facts in the size `k`
  have E0 : ∀ᶠ t : ℝ in atTop, 5 ≤ 1 * t ^ (9 / 10 : ℝ) := ev_const (by norm_num) 5 1 one_pos
  have E1 : ∀ᶠ t : ℝ in atTop, 1 * t ^ (91 / 100 : ℝ) ≤ 1 / 2 * t ^ (1 : ℝ) :=
    ev_rpow (by norm_num) 1 (1 / 2) (by norm_num)
  have E2 : ∀ᶠ t : ℝ in atTop, 22 * t ^ (9 / 10 : ℝ) ≤ 1 * t ^ (91 / 100 : ℝ) :=
    ev_rpow (by norm_num) _ _ (by norm_num)
  have E6 : ∀ᶠ t : ℝ in atTop, 2 * Real.log t ≤ 1 / 8 * t ^ (91 / 100 : ℝ) :=
    ev_log (by norm_num) 2 _ (by norm_num)
  have G4 := ev_small (show (0 : ℝ) < 91 / 100 by norm_num) (by norm_num) K 0 (3 / 2) 0
    (by norm_num)
  have G6 := ev_small (show (0 : ℝ) < 1 by norm_num) one_pos K 0 1 0 one_pos
  have G7 := ev_small (show (91 / 100 : ℝ) < 1 by norm_num) one_pos K (3 / 8) 1 0 one_pos
  have G8 := ev_small (show (9 / 10 : ℝ) < 91 / 100 by norm_num) (by norm_num)
    (20000 * (6 + |D₂|)) (5 / 2) (1 / 8) 2 (by norm_num)
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((((E0.and E1).and (E2.and E6)).and
    ((G4.and G6).and (G7.and G8))).and (eventually_ge_atTop
      (max (max (max κ₂ k₁) (max 10 (2 * B + 1))) (U / c.A))))
  refine ⟨T, fun k u hk hu t ht ν hν m _ hWm hmC => ?_⟩
  obtain ⟨⟨⟨⟨e0, e1⟩, e2, e6⟩, ⟨g4, g6⟩, g7, g8⟩, eT⟩ := hT k hk
  simp only [max_le_iff] at eT
  obtain ⟨⟨⟨hκ₂, hk₁⟩, h10, hBk⟩, hUk⟩ := eT
  have hk0 : 0 < k := by linarith only [h10]
  have hk1 : 1 ≤ k := by linarith only [h10]
  have hrec : startEnergy (c.scale k u) t ν (recTiles k) ≤ 2 * B := by
    refine (Hk k hk₁ u hu t ht ν hν).trans ?_
    have h1 : 0 ≤ 1 / k := by positivity
    nlinarith only [h1, hB]
  set P : ℝ := k ^ (9 / 10 : ℝ) with hP
  set x : ℝ := k ^ (91 / 100 : ℝ) with hx
  set θ : ℝ := k ^ (-500 : ℝ) with hθ
  simp only [Real.rpow_one, Real.rpow_zero, one_mul, mul_one, Real.exp_zero]
    at e0 e1 e2 e6 g4 g6 g7 g8
  have hP0 : 0 ≤ P := by linarith only [e0]
  have hx5 : 5 ≤ x := by linarith only [e2, e0]
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hk1 (by norm_num)
  have hk2 : k ^ 2 ≤ Real.exp (x / 8) := by
    rw [← Real.exp_log (show 0 < k ^ 2 by positivity), Real.log_pow]
    exact Real.exp_le_exp.2 (by push_cast; linarith only [e6])
  -- the two sides and the mesh
  obtain ⟨W1, -⟩ := recTiles_range (κ := k) hx5
  have hWm' : ((100 * recTiles k : ℕ) : ℝ) ≤ (100 * m : ℕ) := by
    exact_mod_cast Nat.mul_le_mul_left 100 hWm
  have hm1 := W1.trans hWm'
  have hWC := hWm'.trans hmC
  have hAk : 0 < c.A * k := mul_pos hc.A_pos hk0
  obtain ⟨q1, q2⟩ := meshInv_range (A := c.A) (k := k) hAk.le
  have hq1 : (1 : ℝ) ≤ meshInv c.A k := (Real.one_le_exp hAk.le).trans q1
  have hside : ∀ {V : ℝ}, 0 ≤ V → V ≤ Real.exp (c.C * k) →
      V * meshInv c.A k ≤ Real.exp ((2 * c.A + c.C + 2) * k) := by
    intro V hV hVC
    calc V * meshInv c.A k ≤ Real.exp (c.C * k) * (2 * Real.exp (c.A * k)) := by gcongr
      _ ≤ Real.exp (c.C * k) * (Real.exp k * Real.exp (c.A * k)) := by
          gcongr; linarith only [Real.add_one_le_exp k, h10]
      _ = Real.exp (c.C * k + (k + c.A * k)) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.2 (by linarith only [hAk, hk0])
  have hE8 : |(c.scale k u).E| ≤ 8 := by
    rw [recursion_scale_E]
    refine energy_le hq1 ?_
    rw [div_le_iff₀ hc.A_pos] at hUk
    linarith only [hu, hUk, q1, Real.add_one_le_exp (c.A * k)]
  have hy5 : 8 * Real.exp (x / 8) ≤ Real.exp x := by
    have h4 : (8 : ℝ) ≤ Real.exp (7 / 8 * x) := by
      have h5 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 7 / 8 * x by linarith only [hx5])
      nlinarith only [h5, hx5]
    calc 8 * Real.exp (x / 8) ≤ Real.exp (7 / 8 * x) * Real.exp (x / 8) := by gcongr
      _ = _ := by rw [← Real.exp_add]; ring_nf
  obtain ⟨s1, s2⟩ := screen_le (t := k) (y := x) (η := c.η) (Q := P) (D := c.D) (D₂ := D₂) h10
    hP0 hη.2 hD2 hθ1 (by simpa using g8)
  -- (63.3) [disp:localize:3] on two sides of one pure law
  have h3 := Hl k (Real.exp (x / 8)) hκ₂ hk2 (meshInv c.A k) (recTiles k) m (c.scale k u).rc
    (c.scale k u) t ν (c.scale k u).p' (c.scale k u).σ' (c.scale k u).Λ' t.lateIn t.lateOut
    (by rw [Nat.cast_mul]; exact hside (Nat.cast_nonneg _) hWC)
    (by rw [Nat.cast_mul]; exact hside (Nat.cast_nonneg _) hmC)
    (by rw [recursion_scale_M]; nlinarith only [hq1])
    (by
      rw [recursion_scale_M]
      refine (mesh_sq_le (Nat.cast_nonneg _) q2 hk1).trans (Real.exp_le_exp.2 ?_)
      nlinarith only [hC, hk0])
    hE8 (hy5.trans W1) (hy5.trans hm1)
    (by rw [recursion_scale_late, mul_zero]; exact hc₁.le)
    (by rw [recursion_scale_σ]; exact zero_le_one) ht.law (recursion_scale_late c k u)
    (by rw [recursion_withLate_self, recursion_tile_self]; exact ht.law) hν.prob hν.support
    (fun y z hyz => ((ht.screen ν hν (recTiles k) hWC).far (by exact_mod_cast s1) y z hyz).trans
      s2)
  rw [recursion_withLate_self, recursion_tile_self, recursion_scale_late] at h3
  obtain ⟨h3a, h3b⟩ := h3
  have hloc : locError 1 k (Real.exp (x / 8)) 0 (100 * recTiles k) (100 * m) ≤ 3 * (θ / K) := by
    refine le_trans ?_ (loc_le (z := k + x / 2) W1 hm1 (y := x) (t := k) ?_ ?_ ?_)
    · unfold locError
      gcongr
      exact (Real.exp_pos _).le
    · rw [le_div_iff₀' hK0]; exact g4
    · rw [le_div_iff₀' hK0, ← Real.exp_add]
      refine le_trans (le_of_eq ?_) g6
      ring_nf
    · rw [le_div_iff₀' hK0]; exact g6
  have hθK : θ / K * K = θ := div_mul_cancel₀ _ hK0.ne'
  have hθK0 : 0 < θ / K := by positivity
  refine ⟨?_, fun hl z => ?_, ?_⟩
  · have h4 := (abs_le.1 h3a).2
    have h5 : C₃ * locError 1 k (Real.exp (x / 8)) 0 (100 * recTiles k) (100 * m) ≤ θ := by
      calc _ ≤ C₃ * (3 * (θ / K)) := by gcongr
        _ ≤ θ / K * K := by rw [hK]; nlinarith only [hθK0, hC₃]
        _ = θ := hθK
    linarith only [h4, h5, hθ1, hrec, hBk]
  · have : IsProbabilityMeasure (startLaw (c.scale k u) t ν m) := by
      have h7 : IsProbabilityMeasure (t.law (c.scale k u) ν) :=
        Tile.law_isProbability ht.law hν.prob hν.support
      unfold startLaw; infer_instance
    have hl1 : Real.exp k ≤ ⌈Real.exp k⌉₊ := Nat.le_ceil _
    have h4 := h3b ⌈Real.exp k⌉₊ z
      ((Real.exp_le_exp.2 (by linarith only [e1, hk0, hx5])).trans hl1) hl
    have hX : AEStronglyMeasurable (fun w => boxAvg (100 * m) ⌈Real.exp k⌉₊
        (siteEnergy (startUnits (c.scale k u) t m w)) z) (startLaw (c.scale k u) t ν m) := by
      refine AEMeasurable.aestronglyMeasurable ?_
      unfold boxAvg siteEnergy scatW
      refine AEMeasurable.const_mul (Finset.aemeasurable_fun_sum _ fun i _ =>
        Finset.aemeasurable_fun_sum _ fun j _ => ?_) _
      refine AEMeasurable.mul_const ?_ _
      exact (((recursion_units_aemeas ht.law (recursion_scale_late c k u) hν.prob hν.support
        i j).sub_const _).norm).pow_const 2
    refine (recursion_excess_mono hX
      (a := startEnergy (c.scale k u) t ν (recTiles k)) ?_).trans (h4.trans ?_)
    · linarith only [hrec, hBk]
    · have h5 : Real.exp (x / 8) ^ 3 / (⌈Real.exp k⌉₊ : ℝ) ≤ θ / K := by
        rw [div_le_iff₀ (by positivity)]
        calc Real.exp (x / 8) ^ 3 = Real.exp (3 / 8 * x) * Real.exp (-k) * Real.exp k := by
              rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
              refine congrArg Real.exp ?_
              push_cast; ring
          _ ≤ θ / K * ⌈Real.exp k⌉₊ := by
              gcongr
              rw [le_div_iff₀' hK0]
              refine le_trans (le_of_eq ?_) g7; ring
      calc _ ≤ C₃ * (3 * (θ / K) + θ / K) := by gcongr
        _ ≤ θ / K * K := by rw [hK]; nlinarith only [hθK0, hC₃]
        _ = θ := hθK
  · refine (LayerScreen.fourth_le ht.law hν.prob hν.support (ht.screen ν hν m hmC)).trans ?_
    calc 64 * Real.exp ((8 + c.η) * P)
        ≤ Real.exp (13 * P) * Real.exp ((8 + c.η) * P) := by
          gcongr; linarith only [Real.add_one_le_exp (13 * P), e0]
      _ = Real.exp (13 * P + (8 + c.η) * P) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith only [e1, e2, hP0, hk0, hη.2])

end AndersonEdge
