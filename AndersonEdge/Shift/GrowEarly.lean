module

public import AndersonEdge.Removal.Initial
public import AndersonEdge.Shift.UnitChange

/-!
# The early law of the late comparison

The law of §44 at the mesh `1/q`, `q = ⌈e^u⌉`, and the shifted energy `u`, as a tile of one hundred
units (§66.2): its start energy on its own side, its incident average and its screen.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge

open Anderson2D.Transmission

/-! ### The pure law on the torus of sites -/

section

open ProbabilityTheory Anderson2D.Variation Anderson2D.Sampling
open scoped ENNReal

variable {b q : ℕ} [NeZero b] [NeZero q]

/-- A pure tile law gives no contact of the second alternative, at all tiles at once. -/
private theorem growEarly_status_ae {s : TileScale} {t : Tile b q} (ν : Measure ℝ) (m : ℕ)
    [NeZero m] (h : t.IsTileLaw s) (hp : s.p' = 0) :
    ∀ᵐ w ∂startLaw s t ν m, ∀ c, (w c).1 ≠ 2 := by
  have := h.prior
  have : IsProbabilityMeasure t.present := ⟨h.mass⟩
  have : IsProbabilityMeasure (tileGauss (b * q)) := by unfold tileGauss; infer_instance
  have : IsFiniteMeasure ((tileGauss (b * q)).withDensity (t.absent s ν)) := by
    refine isFiniteMeasure_withDensity (ne_top_of_le_ne_top (b := 1) ENNReal.one_ne_top ?_)
    refine (lintegral_mono fun x => (tsub_le_self : t.absent s ν x ≤ 1)).trans ?_
    simp
  have : IsFiniteMeasure (ENNReal.ofReal s.p • t.present) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  have : IsFiniteMeasure (t.law s ν) := by
    unfold Tile.law
    rw [hp, ENNReal.ofReal_zero, zero_smul, Measure.prod_zero, add_zero]
    infer_instance
  have h1 : ∀ᵐ x ∂t.law s ν, x.1 ≠ 2 := by
    have h0 : ∀ (i : Fin 3) (μ : Measure (t.Lab × TileField (b * q))) [SFinite μ], i ≠ 2 →
        ∀ᵐ x ∂(Measure.dirac i).prod μ, x.1 ≠ 2 := fun i μ _ hi =>
      Measure.quasiMeasurePreserving_fst.ae ((ae_dirac_iff
        (measurableSet_singleton (2 : Fin 3)).compl).2 hi)
    unfold Tile.law
    rw [ae_add_measure_iff, ae_add_measure_iff, hp, ENNReal.ofReal_zero, zero_smul,
      Measure.prod_zero]
    exact ⟨⟨h0 1 _ (by decide), by simp⟩, h0 0 _ (by decide)⟩
  rw [ae_all_iff]
  intro c
  exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Site m => t.law s ν) (i := c)).eventually h1

variable {χ : ℝ → ℝ} {s : TileScale} {A τ : ℝ} {t : Tile b q} {ν : Measure ℝ} {m n : ℕ}
  [NeZero m]

/-- For a pure law the initial matrix on the torus of sites is the time-zero matrix. -/
private theorem growEarly_startSites_ae (h : t.IsTileLaw s) (hp : s.p' = 0) :
    ∀ᵐ w ∂startLaw s t ν m, (tileSites χ s A τ t ν m n).initial w = startSites s t m w := by
  refine (growEarly_status_ae ν m h hp).mono fun w hw => ?_
  have hstr : (fun c => if (w c).1 = 1 then s.p else 0) = startStr s w := funext fun c => by
    simp only [startStr, ite_eq_right (hw c)]
  have h0 : (tileSites χ s A τ t ν m n).initial w = scatMatrix (startHam s t m w)
      (atCentres b q m fun c => if (w c).1 = 1 then s.p else 0) s.E 0 := by
    simp only [Removal.initial, tileSites, startHam]
  exact h0.trans (congrArg (fun a => scatMatrix (startHam s t m w) (atCentres b q m a) s.E 0) hstr)

/-- At one site per unit the unit distance is the torus distance of sites. -/
private theorem growEarly_unitDist_one {P m : ℕ} (x y : Site (P * m * 1)) :
    unitDist x y = Anderson2D.torusDist x y := by
  have h : torusDist x y = Anderson2D.torusDist x y := by
    simp only [torusDist, cyclicDist, Anderson2D.torusDist, Anderson2D.cyclicDist]
  rw [unitDist, Nat.cast_one, div_one, h]

end

/-! ### The energy at the time zero -/

/-- With no closed piece the state is the matrix `S(0)`, for every value of the shifts. -/
private theorem growEarly_state_empty (e : Removal) (hn : 0 < e.ncp) (w : e.Ω)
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

/-- At the time zero the clock mixture of a state function that ignores the shifts is its value at
the empty set. -/
private theorem growEarly_clockMix_zero {m : ℕ} (ν : Fin m → Measure ℝ)
    (F : Finset (Fin m) → (Fin m → ℝ) → ℝ) {c : ℝ} (hF : ∀ y, F ∅ y = c) :
    clockMix ν F 0 = c := by
  unfold clockMix
  rw [Finset.sum_eq_single ∅]
  · have : IsProbabilityMeasure (stateLaw ν ∅) := by
      unfold stateLaw
      simp only [Finset.notMem_empty, ite_false]
      infer_instance
    simp only [hF, integral_const, smul_eq_mul, probReal_univ, one_mul]
    simp [clockWeight]
  · intro A _ hA
    have : A.card ≠ 0 := by rwa [Ne, Finset.card_eq_zero]
    simp [clockWeight, this]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The energy at the time zero is the energy of `S(0)`. -/
private theorem growEarly_energy_zero (e : Removal) (hn : 0 < e.ncp) :
    e.energy 0 = ((e.N : ℝ) ^ 2)⁻¹ * ∫ w, transEnergy (e.initial w) ∂e.law := by
  have hmix : ∀ w, clockMix (fun _ => e.shift) (fun A y => transEnergy (e.state w A y)) 0 =
      transEnergy (e.initial w) := fun w =>
    growEarly_clockMix_zero _ _ fun y => congrArg transEnergy (growEarly_state_empty e hn w y)
  unfold Removal.energy Removal.mean
  simp only [hmix]

/-! ### The two statements -/

/-- The mesh of the early law of §66.2 has at least one site per unit. -/
instance growEarly_neZero (u : ℝ) : NeZero ⌈Real.exp u⌉₊ :=
  ⟨(Nat.ceil_pos.2 (Real.exp_pos u)).ne'⟩

/-- The screen of §51 [sec:screen] on the torus of sites gives the layer screen of a tile of `P`
units with one site per unit: for a pure law the two time-zero matrices agree almost surely. -/
theorem layerScreen_of_sites {χ : ℝ → ℝ} {P : ℕ} [NeZero P] {s : TileScale} {A τ h Pe η L₀ δ : ℝ}
    {t : Tile P 1} {ν : Measure ℝ} {m n : ℕ} [NeZero m] (ht : t.IsTileLaw s) (hp : s.p' = 0)
    (H : ScreenBounds (tileSites χ s A τ t ν m n) (Set.range (centreSite P 1 m)) P h Pe η L₀ δ) :
    LayerScreen s t ν m h Pe η δ := by
  have hae := growEarly_startSites_ae (χ := χ) (A := A) (τ := τ) (ν := ν) (m := m) (n := n) ht hp
  refine ⟨fun c => ?_, fun c k hk => ?_, fun x y k hk hxy => ?_⟩
  · refine le_trans (le_of_eq ?_) (H.moment _ ⟨c, rfl⟩)
    refine integral_congr_ae (hae.mono fun w hw => ?_)
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [growEarly_unitDist_one]
    exact congrArg (fun S : Matrix (Site (P * m * 1)) (Site (P * m * 1)) ℂ =>
      (h * (Anderson2D.torusDist (centreSite P 1 m c) y : ℝ)) ^ 4 *
        ‖(S - 1) y (centreSite P 1 m c)‖ ^ 2) hw.symm
  · refine le_trans (le_of_eq ?_) (H.layer _ ⟨c, rfl⟩ k hk)
    refine integral_congr_ae (hae.mono fun w hw => ?_)
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [growEarly_unitDist_one]
    refine if_congr (by exact_mod_cast Iff.rfl) ?_ rfl
    exact congrArg (fun S : Matrix (Site (P * m * 1)) (Site (P * m * 1)) ℂ =>
      ‖S y (centreSite P 1 m c)‖ ^ 2) hw.symm
  · rw [growEarly_unitDist_one] at hxy
    refine le_trans (le_of_eq ?_) (H.layer_probes x y k hk (by exact_mod_cast hxy))
    refine integral_congr_ae ((startProbe_ae ht hp x y).mono fun w hw => ?_)
    exact congrArg (fun G : Matrix (Site (P * m * 1)) (Site (P * m * 1)) ℂ => ‖G x y‖ ^ 2) hw

/-- `P ⌈X/P⌉` is between `X` and `2 X`. -/
private theorem growEarly_ceil_range {X : ℝ} {P : ℕ} (hP : 0 < P) (hX : (P : ℝ) ≤ X) :
    X ≤ (P * ⌈X / P⌉₊ : ℕ) ∧ ((P * ⌈X / P⌉₊ : ℕ) : ℝ) ≤ 2 * X := by
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have h0 : 0 ≤ X / P := div_nonneg (hP'.le.trans hX) hP'.le
  have h1 := Nat.le_ceil (X / P)
  have h2 := Nat.ceil_lt_add_one h0
  have h3 : (P : ℝ) * (X / P) = X := by field_simp
  push_cast
  constructor
  · nlinarith
  · nlinarith

/-- A larger additive error keeps the screen. -/
private theorem growEarly_layerScreen_mono {b q : ℕ} [NeZero b] [NeZero q] {s : TileScale}
    {t : Tile b q} {ν : Measure ℝ} {m : ℕ} [NeZero m] {h Pe η δ δ' : ℝ} (hδ : δ ≤ δ')
    (H : LayerScreen s t ν m h Pe η δ) : LayerScreen s t ν m h Pe η δ' :=
  ⟨H.moment, fun c k hk => (H.layer c k hk).trans (by linarith),
    fun x y k hk hxy => (H.probes x y k hk hxy).trans (by linarith)⟩

/-- The early law of §66.2 in units. `C_in` is the numerical constant of Proposition 27
[pr:initial];
it precedes the residual exponent `Cs`, the exponents `D`, `L` of the additive errors and the
accuracy `a₀`. There is a tile of one hundred units with `q = ⌈e^u⌉` sites per unit and a side of
`100 m₀` units, larger than `e^{400u}`, on which every central shift law of the class has start
energy at most `2.9 C_in u` and the screen with loss `e^{(2+η) u^{0.9}}` of one layer. -/
theorem early_unit_tile {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) : ∃ Cin : ℝ, 0 < Cin ∧
    ∀ Cs D L ξ η a₀ : ℝ, 6 ≤ Cs → 0 < ξ → 0 < η → η ≤ 1 / 2 → 1 < a₀ →
    ∃ Bch CΘ C₀ u₀ : ℝ, 0 < Bch ∧ 0 < C₀ ∧ ∀ u : ℝ, u₀ ≤ u →
    let q := ⌈Real.exp u⌉₊
    let s := edgeTile ((q : ℝ) ^ 2) (meshEnergy (q : ℝ)⁻¹ u) η a₀ Bch CΘ C₀
    edgeU s.M s.E = u ∧ ∃ (t : Tile 100 q) (m₀ : ℕ) (_ : NeZero m₀), t.IsTileLaw s ∧
      Real.exp (400 * u) ≤ (100 * m₀ : ℕ) ∧ ((100 * m₀ * q : ℕ) : ℝ) ≤ Real.exp (1500 * u) ∧
      (∀ n : ℕ, 1 ≤ n → LocalIncident χ s (u ^ (-C₀)) (Real.exp (-(Cs * u))) ξ (u ^ (-600 : ℝ))
        (u ^ (604 : ℝ)) (Real.exp (-(D * u))) t n) ∧
      ∀ ν : Measure ℝ, IsCentralShift 3 (u ^ (-C₀)) s.p s.R ν →
        startEnergy s t ν m₀ ≤ 2.9 * Cin * u ∧
          LayerScreen s t ν m₀ (Real.sqrt u) (u ^ (9 / 10 : ℝ)) η (Real.exp (-(L * u))) := by
  obtain ⟨d₀, Cin, Cbox, Cst, hd₀, -, hCin, -, -, H1⟩ := tile_initial hχ
  refine ⟨Cin, hCin, fun Cs D L ξ η a₀ hCs hξ hη hη' ha₀ => ?_⟩
  obtain ⟨Bch, CΘ, C₀, K₀, hBch, hC₀, H1⟩ := H1 1 500 Cs (|D| + 1) ξ (|L| + 1) η a₀ le_rfl
    (by norm_num) (by linarith) hξ hη hη' ha₀
  obtain ⟨u₁, H2⟩ := early_scales d₀ hd₀
  refine ⟨Bch, CΘ, C₀, max (max u₁ K₀) 1, hBch, hC₀, fun u hu => ?_⟩
  simp only [max_le_iff] at hu
  obtain ⟨⟨hu1, hu2⟩, hu3⟩ := hu
  have hu0 : 0 < u := by linarith
  intro q s
  obtain ⟨hM, hP, he, hE1, hE2, hK1, hK2⟩ := H2 u hu1
  refine ⟨he, ?_⟩
  set K := edgeScale ((q : ℝ) ^ 2) (meshEnergy (q : ℝ)⁻¹ u) with hKdef
  have hq0 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hq0' : (0 : ℝ) < q := by exact_mod_cast hq0
  have hq2 : (q : ℝ) ≤ 2 * Real.exp u := by
    have := Nat.ceil_lt_add_one (Real.exp_pos u).le
    linarith [Real.one_le_exp hu0.le]
  have hPX : ((100 * q : ℕ) : ℝ) ≤ Real.exp (500 * K) := by
    push_cast
    calc 100 * (q : ℝ) ≤ 200 * Real.exp u := by linarith
      _ ≤ Real.exp (400 * u) * Real.exp u := by
          gcongr; linarith [Real.add_one_le_exp (400 * u)]
      _ = Real.exp (400 * u + u) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  set m := ⌈Real.exp (500 * K) / (100 * q : ℕ)⌉₊ with hm
  have : NeZero m := ⟨(Nat.ceil_pos.2 (by positivity)).ne'⟩
  obtain ⟨n1, n2⟩ := growEarly_ceil_range (P := 100 * q) (by omega) hPX
  rw [← hm] at n1 n2
  obtain ⟨t, ht, H1⟩ := H1 _ _ hM hE1 hE2 (hu2.trans hK1) (100 * q) m hP rfl
  rw [he] at H1
  have hexp : ∀ x y : ℝ, y ≤ |x| →
      ((100 * q * m : ℕ) : ℝ) ^ (-(|x| + 1)) ≤ Real.exp (-(y * u)) := by
    intro x y hy
    have h0 := abs_nonneg x
    calc _ ≤ Real.exp (500 * K) ^ (-(|x| + 1)) :=
          Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) n1 (by linarith)
      _ = Real.exp (500 * K * -(|x| + 1)) := (Real.exp_mul _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_right hy hu0.le])
  have hτ1 : Real.exp (-(Cs * K)) ≤ Real.exp (-(Cs * u)) := Real.exp_le_exp.2 (by nlinarith)
  have hτ2 : Real.exp (-(Cs * u)) ≤ Real.exp (-(2 * (1 * K))) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hτ3 : Real.exp (-(Cs * u)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  obtain ⟨t', ht', hinc, hch⟩ := exists_unit_change s t ht
  have hA : 0 < u ^ (-C₀) := Real.rpow_pos_of_pos hu0 _
  refine ⟨t', m, inferInstance, ht', ?_, ?_, fun n hn => ?_, fun ν hν => ?_⟩
  · have h1 : Real.exp (400 * u) * q ≤ (100 * m : ℕ) * q := by
      calc Real.exp (400 * u) * q ≤ Real.exp (400 * u) * (2 * Real.exp u) := by gcongr
        _ ≤ Real.exp (400 * u) * (Real.exp u * Real.exp u) := by
            gcongr; linarith [Real.add_one_le_exp u]
        _ = Real.exp (400 * u + u + u) := by rw [Real.exp_add, Real.exp_add]; ring
        _ ≤ Real.exp (500 * K) := Real.exp_le_exp.2 (by linarith)
        _ ≤ _ := n1
        _ = _ := by push_cast; ring
    exact le_of_mul_le_mul_right h1 hq0'
  · calc ((100 * m * q : ℕ) : ℝ) = ((100 * q * m : ℕ) : ℝ) := by push_cast; ring
      _ ≤ 2 * Real.exp (500 * K) := n2
      _ ≤ Real.exp u * Real.exp (500 * K) := by gcongr; linarith [Real.add_one_le_exp u]
      _ = Real.exp (u + 500 * K) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  · refine hinc _ _ _ _ _ _ _ _ ?_
    exact LocalIncident.mono hχ ht hA (Real.exp_pos _) hτ3 hξ le_rfl le_rfl
      (hexp D D (le_abs_self D)) (H1 _ hτ1 hτ2 n hn).1
  · obtain ⟨h1, h2⟩ := (H1 _ hτ1 hτ2 1 le_rfl).2 ν hν
    obtain ⟨c1, c2⟩ := hch ν m
    refine ⟨?_, ?_⟩
    · rw [c1]
      have h3 := h1.start
      rw [growEarly_energy_zero _ (show 0 < 1 from one_pos)] at h3
      have hae := startUnits_ae (χ := χ) (A := u ^ (-C₀)) (τ := Real.exp (-(Cs * u))) (ν := ν)
        (m := m) (n := 1) ht rfl
      have h4 : startEnergy s t ν m ≤ Cin * K := by
        unfold startEnergy
        refine le_trans (le_of_eq ?_) h3
        exact congrArg _
          (integral_congr_ae (hae.mono fun w hw => congrArg transEnergy hw.symm))
      calc _ ≤ Cin * K := h4
        _ ≤ Cin * (2.9 * u) := by gcongr
        _ = _ := by ring
    · have h3 := c2 _ _ _ _ (layerScreen_of_sites ht rfl h2)
      have h4 : edgeMesh ((q : ℝ) ^ 2) (meshEnergy (q : ℝ)⁻¹ u) * q = Real.sqrt u := by
        unfold edgeMesh
        rw [he, Real.sqrt_div hu0.le, Real.sqrt_sq hq0'.le]
        field_simp
      have h5 : edgeP ((q : ℝ) ^ 2) (meshEnergy (q : ℝ)⁻¹ u) = u ^ (9 / 10 : ℝ) := by
        unfold edgeP; rw [he]
      rw [h4, h5] at h3
      exact growEarly_layerScreen_mono (hexp L L (le_abs_self L)) h3

end AndersonEdge
