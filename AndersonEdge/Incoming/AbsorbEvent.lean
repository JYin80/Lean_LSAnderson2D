module

public import AndersonEdge.Common.Entrance
public import AndersonEdge.Common.StartCurrent
public import AndersonEdge.Incoming.AbsorbTests
public import AndersonEdge.Incoming.EnergyGrid
public import AndersonEdge.Incoming.MarkMap

/-!
# The event of the current estimate

§53.2: on one grid of the physical path, the start bounds at the time `i` and the
tests at the absorbing point at all later nodes, outside probability `e^{−16T}`.
-/

@[expose] public section

open MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Native Anderson2D.Spatial
open AndersonEdge.Current

noncomputable section

namespace AndersonEdge.Incoming

/-- The correction is at most one, and the strengths lie in `[0, 1]`. -/
private theorem absorbEvent_markOK_bdd {L : ℕ} [NeZero L] {h P : ℝ} (hh1 : h ≤ 1) (hP : 0 ≤ P)
    {Φ : (Site L → ℝ) × (Site L → ℝ) → (Site L → ℝ) × (Site L → ℝ)} (H : MarkOK h P Φ) :
    ∀ w x, |(Φ w).1 x| ≤ 1 ∧ 0 ≤ (Φ w).2 x ∧ (Φ w).2 x ≤ 1 := by
  intro w x
  obtain ⟨κp, cg, -, hc⟩ := H.corr
  refine ⟨?_, (H.point w x).1, (H.point w x).2.trans (Real.exp_le_one_iff.2 (by linarith))⟩
  have h1 : (Φ w).1 x ^ 2 ≤ ∑ y with cg.cell y = cg.cell x, (Φ w).1 y ^ 2 :=
    Finset.single_le_sum (f := fun y => (Φ w).1 y ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_filter.2 ⟨Finset.mem_univ x, rfl⟩)
  calc |(Φ w).1 x| ≤ Real.sqrt (∑ y with cg.cell y = cg.cell x, (Φ w).1 y ^ 2) :=
        Real.abs_le_sqrt h1
    _ ≤ h * Real.exp (-(3 / 2 * P)) := hc w _
    _ ≤ 1 * 1 := by gcongr; exact Real.exp_le_one_iff.2 (by linarith)
    _ = 1 := one_mul 1

/-- The harmonic measure at `−i` of the complement of a large interval. -/
private theorem absorbEvent_harm_tail {R : ℝ} (hR : 0 < R) :
    harmLow {z | R < |z|} ≤ ENNReal.ofReal (1 / R) := by
  have hpi := Real.pi_gt_three
  have h1 : ∫⁻ x in Set.Ioi R, ENNReal.ofReal ((Real.pi * (1 + x ^ 2))⁻¹) ≤
      ENNReal.ofReal (1 / (3 * R)) := by
    have hi := integrableOn_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num) hR
    have h2 : ∫⁻ x in Set.Ioi R, ENNReal.ofReal (1 / 3 * x ^ (-2 : ℝ)) =
        ENNReal.ofReal (1 / (3 * R)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul _), integral_const_mul,
        integral_Ioi_rpow_of_lt (by norm_num) hR]
      · congr 1
        rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]; field_simp
      · refine (ae_restrict_mem measurableSet_Ioi).mono fun x hx => ?_
        have : 0 < x := hR.trans hx
        positivity
    rw [← h2]
    refine setLIntegral_mono' measurableSet_Ioi fun x hx => ENNReal.ofReal_le_ofReal ?_
    have hx0 : 0 < x := hR.trans hx
    rw [Real.rpow_neg hx0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      mul_inv, one_div]
    gcongr
    linarith
  have h2 : ∫⁻ x in Set.Iio (-R), ENNReal.ofReal ((Real.pi * (1 + x ^ 2))⁻¹) =
      ∫⁻ x in Set.Ioi R, ENNReal.ofReal ((Real.pi * (1 + x ^ 2))⁻¹) := by
    have h3 := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage
      (s := Set.Iio (-R)) (f := fun x => ENNReal.ofReal ((Real.pi * (1 + x ^ 2))⁻¹))
      measurableSet_Iio (by fun_prop)
    rw [← h3]
    have h4 : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Iio (-R) = Set.Ioi R := by ext; simp
    rw [h4]; simp
  have h5 : {z : ℝ | R < |z|} ⊆ Set.Ioi R ∪ Set.Iio (-R) := fun z hz => by
    rcases lt_abs.1 (show R < |z| from hz) with h | h
    · exact Or.inl h
    · exact Or.inr (show z < -R by linarith)
  refine (measure_mono h5).trans ((measure_union_le _ _).trans ?_)
  unfold harmLow
  rw [withDensity_apply _ measurableSet_Ioi, withDensity_apply _ measurableSet_Iio, h2]
  refine (add_le_add h1 h1).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← two_mul, mul_one_div, div_le_div_iff₀ (by positivity) hR]
  linarith

/-- Fubini and Markov for the bad parameters: outside a set of small probability the bad parameters
in the range lie in a measurable set of small harmonic measure. -/
private theorem absorbEvent_bad_set {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {R : ℝ} (hR : 1 < R) {r lam : ENNReal} (hl : lam ≠ 0)
    (hl' : lam ≠ ⊤) (S : Set (ℝ × Ω))
    (h : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ],
      (ρ.prod μ) S ≤ r + ρ {z | R < |z|}) :
    ∃ (W : Set Ω) (B : Ω → Set ℝ), μ W ≤ r / lam ∧ (∀ ω, MeasurableSet (B ω)) ∧
      (∀ ω, {z | R < |z|} ⊆ B ω) ∧ (∀ ω, ∀ z ∉ B ω, (z, ω) ∉ S) ∧
      ∀ ω ∉ W, harmLow (B ω) ≤ ENNReal.ofReal (1 / R) + lam := by
  have hRm : MeasurableSet {z : ℝ | R < |z|} := measurableSet_lt measurable_const measurable_norm
  have hc : harmLow {z : ℝ | R < |z|}ᶜ ≠ 0 := by
    intro h0
    have h1 := prob_add_prob_compl (μ := harmLow) hRm
    rw [h0, add_zero] at h1
    have h2 := absorbEvent_harm_tail (show 0 < R by linarith)
    rw [h1, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by positivity),
      le_div_iff₀ (by linarith)] at h2
    linarith
  set ρ := ProbabilityTheory.cond harmLow {z : ℝ | R < |z|}ᶜ with hρ
  have hpr : IsProbabilityMeasure ρ := ProbabilityTheory.cond_isProbabilityMeasure hc
  have h1 := h ρ
  have h2 : ρ {z | R < |z|} = 0 := by
    rw [hρ, ProbabilityTheory.cond_apply hRm.compl, Set.compl_inter_self, measure_empty, mul_zero]
  rw [h2, add_zero, ← measure_toMeasurable] at h1
  set S' := toMeasurable (ρ.prod μ) S with hS'
  have hS'm : MeasurableSet S' := measurableSet_toMeasurable _ _
  have hsec : ∀ ω, MeasurableSet {z | (z, ω) ∈ S'} := fun ω =>
    hS'm.preimage (measurable_id.prodMk measurable_const)
  refine ⟨{ω | lam ≤ ρ {z | (z, ω) ∈ S'}}, fun ω => {z | R < |z|} ∪ {z | (z, ω) ∈ S'}, ?_,
    fun ω => hRm.union (hsec ω), fun ω => Set.subset_union_left,
    fun ω z hz hzS => hz (Or.inr (subset_toMeasurable _ _ hzS)), ?_⟩
  · have hm : Measurable fun ω => ρ {z | (z, ω) ∈ S'} := measurable_measure_prodMk_right hS'm
    rw [ENNReal.le_div_iff_mul_le (Or.inl hl) (Or.inl hl'), mul_comm]
    refine (mul_meas_ge_le_lintegral hm lam).trans ?_
    rw [Measure.prod_apply_symm hS'm] at h1
    exact h1
  · intro ω hω
    have h3 : ρ {z | (z, ω) ∈ S'} ≤ lam := (not_le.1 hω).le
    have h4 : harmLow ({z | R < |z|}ᶜ ∩ {z | (z, ω) ∈ S'}) ≤ ρ {z | (z, ω) ∈ S'} := by
      rw [hρ, ProbabilityTheory.cond_apply hRm.compl]
      exact le_mul_of_one_le_left zero_le (ENNReal.one_le_inv.2 prob_le_one)
    calc harmLow ({z | R < |z|} ∪ {z | (z, ω) ∈ S'}) ≤
          harmLow ({z | R < |z|} ∪ ({z | R < |z|}ᶜ ∩ {z | (z, ω) ∈ S'})) := by
          refine measure_mono ?_
          rw [Set.union_inter_distrib_left, Set.union_compl_self, Set.univ_inter]
      _ ≤ _ := (measure_union_le _ _).trans
          (add_le_add (absorbEvent_harm_tail (by linarith)) (h4.trans h3))

/-- The last bound of the state is monotone. -/
private theorem absorbEvent_stateGood_cap {l : ℕ} [NeZero l] {p : GoodPar} {m₀ : ℂ}
    {e b b' : ℝ} {d : RespData l}
    (H : StateGood p m₀ e b d) (hb : b ≤ b') : StateGood p m₀ e b' d :=
  ⟨H.gap, H.emp, H.form, H.cells, H.moments, H.high, H.global, fun x z => (H.cap x z).trans hb⟩

/-- The tests are monotone in the envelope. -/
private theorem absorbEvent_edgeTests_env {L : ℕ} [NeZero L] {d : RespData L}
    {q env env' C₀ Cn : ℝ} {n : ℕ}
    {G : CellGrid L} (H : EdgeTests d q env C₀ Cn n G) (h : env ≤ env') :
    EdgeTests d q env' C₀ Cn n G :=
  ⟨H.1, fun a => ⟨(H.2.1 a).1, (H.2.1 a).2.trans h⟩, H.2.2⟩

/-- The potential zero at the start has probability one. -/
private theorem absorbEvent_seed_null {L n : ℕ} [NeZero L]
    {P : ∀ _ : Fin (n + 1), Measure (Site L → ℝ)}
    [∀ k, IsProbabilityMeasure (P k)] {k₀ : Fin (n + 1)} (h : P k₀ = Measure.dirac 0) :
    gridMeasure P {ω : GridSpace (Site L) n fun _ => Site L → ℝ | ω.1 k₀ ≠ 0} = 0 := by
  have : IsProbabilityMeasure (stdGauss (Site L)) := by unfold stdGauss; infer_instance
  have h1 := (measurePreserving_eval P k₀).comp (measurePreserving_fst (μ := Measure.pi P)
    (ν := (Measure.pi fun _ : Fin n => stdGauss (Site L)).prod (stdGauss (Site L))))
  have h2 := h1.measure_preimage (s := {0}ᶜ) (measurableSet_singleton _).compl.nullMeasurableSet
  rw [h] at h2
  have h3 : (Measure.dirac (0 : Site L → ℝ)) {0}ᶜ = 0 := by simp
  rw [h3] at h2
  exact h2

/-- The ranges of one time of the path. -/
private theorem absorbEvent_rows {l : ℕ} [NeZero l] {ε u h E : ℝ} (hε : ε ≤ 1 / 100)
    (hs : NatScale ε l u h E (upT u)) (hu : 100 ≤ u) {s : ℝ} (hs0 : 0 ≤ s) (hsT : s ≤ upT u) :
    (0 ≤ s - 2 * Real.log h ∧ s - 2 * Real.log h ≤ 20 * u) ∧ Real.log l ≤ 20 * u ∧ |E| ≤ 4 ∧
      1 ≤ ellAt u (s - 2 * Real.log h) ∧ ellAt u (s - 2 * Real.log h) ≤ l := by
  have hh := hs.base.mesh
  have hl0 : Real.log h ≤ 0 := Real.log_nonpos hh.1.le hh.2
  have hl8 : -Real.log h ≤ 8 * u := by
    have := hs.base.log_le
    rw [one_div, Real.log_inv] at this; linarith
  have hT : 0 ≤ upT u := by unfold upT; positivity
  have hTu : upT u ≤ u := hs.clock.trans (mul_le_of_le_one_left (by linarith) (by linarith))
  have hln : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
  have hexp : Real.exp ((s - 2 * Real.log h) / 2) = Real.exp (s / 2) * h⁻¹ := by
    rw [sub_div, Real.exp_sub, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
      Real.exp_log hh.1, div_eq_mul_inv]
  refine ⟨⟨by linarith, by linarith⟩, ?_, ?_, ?_, ?_⟩
  · have h1 := Real.log_le_log (by positivity [hh.1]) hs.side.2
    rw [Real.log_mul hh.1.ne' hln.ne', Real.log_exp] at h1
    linarith
  · have h1 := hs.base.energy
    rw [abs_le]; constructor <;> nlinarith [hh.1, hh.2]
  · unfold ellAt
    have := Real.one_le_exp (show 0 ≤ (s - 2 * Real.log h) / 2 by linarith)
    nlinarith
  · unfold ellAt
    rw [hexp, ← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ hh.1, mul_comm (l : ℝ)]
    refine le_trans ?_ hs.side.1
    calc u * Real.exp (s / 2) = Real.exp (Real.log u) * Real.exp (s / 2) := by
          rw [Real.exp_log (by linarith)]
      _ = Real.exp (Real.log u + s / 2) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith [hs.log_small])

/-- `e^{−P/8} + e^{−32T} ≤ e^{−P/16}` for `P = T/32`: the row of the bad set. -/
private theorem absorbEvent_half {T : ℝ} (hT : 512 ≤ T) :
    Real.exp (-(T / 32 / 8)) + Real.exp (-(32 * T)) ≤ Real.exp (-(T / 32 / 16)) := by
  have a1 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have a2 : Real.exp (-(T / 32 / 8)) ≤ Real.exp (-1) * Real.exp (-(T / 32 / 16)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have a3 : Real.exp (-(32 * T)) ≤ Real.exp (-1) * Real.exp (-(T / 32 / 16)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have a4 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) a1
  have a5 := Real.exp_pos (-(T / 32 / 16))
  nlinarith

/-- `e^{−64T} + 2e^{−32T} ≤ e^{−16T}`: the row of the exceptional events. -/
private theorem absorbEvent_sum {T : ℝ} (hT : 512 ≤ T) :
    Real.exp (-(64 * T)) + (Real.exp (-(32 * T)) + Real.exp (-(32 * T))) ≤
      Real.exp (-(16 * T)) := by
  have e1 : Real.exp (-(64 * T)) ≤ Real.exp (-2) * Real.exp (-(16 * T)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have e2 : Real.exp (-(32 * T)) ≤ Real.exp (-2) * Real.exp (-(16 * T)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have e3 : Real.exp (-2) ≤ 1 / 3 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by have := Real.add_one_le_exp (2 : ℝ); linarith)
  have e4 := Real.exp_pos (-(16 * T))
  nlinarith

/-- The potential with the correction is at most `e^{2u}`. -/
private theorem absorbEvent_potential {u a b : ℝ} (hu : 1 ≤ u) (ha : |a| ≤ Real.exp u)
    (hb : |b| ≤ 1) : |a + b| ≤ Real.exp (2 * u) := by
  have d : (2 : ℝ) ≤ Real.exp u := by have := Real.add_one_le_exp u; linarith
  calc |a + b| ≤ Real.exp u + 1 := (abs_add_le _ _).trans (add_le_add ha hb)
    _ ≤ Real.exp u * Real.exp u := by nlinarith
    _ = Real.exp (2 * u) := by rw [← Real.exp_add, two_mul]

/-- The times of the nodes lie between zero and the time of the last node. -/
private theorem absorbEvent_times {n : ℕ} (g : GridNodes n) (k : ℕ) :
    0 ≤ gridTime g k ∧ gridTime g k ≤ gridTime g n := by
  unfold gridTime
  refine ⟨?_, g.strictMono.monotone (Fin.mk_le_mk.2 (by simp))⟩
  rw [← g.time_zero]
  exact g.strictMono.monotone (Fin.zero_le _)

/-- The length `ℓ` at a node lies between one and the side. -/
private theorem absorbEvent_ell {L n : ℕ} [NeZero L] {ε u h E : ℝ} (hε : ε ≤ 1 / 100)
    (hs : NatScale ε L u h E (upT u)) (hu : 100 ≤ u) (g : GridNodes n)
    (hg : gridTime g n = upT u - 2 * Real.log h) (k : ℕ) :
    1 ≤ ellAt u (gridTime g k) ∧ ellAt u (gridTime g k) ≤ L := by
  have hT : 0 ≤ upT u := by unfold upT; positivity
  obtain ⟨-, -, -, -, b⟩ := absorbEvent_rows hε hs hu hT le_rfl
  obtain ⟨c1, c2⟩ := absorbEvent_times g k
  constructor
  · unfold ellAt
    have := Real.one_le_exp (show 0 ≤ gridTime g k / 2 by linarith)
    nlinarith
  · refine le_trans ?_ b
    rw [← hg]
    unfold ellAt
    gcongr

/-- The height `e^{−u²}` is at most `h²e^{−P}`, `P = T/32`. -/
private theorem absorbEvent_height {l : ℕ} {ε u h E : ℝ} (hε : ε ≤ 1 / 100)
    (hs : NatScale ε l u h E (upT u)) (hu : 100 ≤ u) :
    regEps u ≤ h ^ 2 * Real.exp (-(upT u / 32)) := by
  have hh := hs.base.mesh
  have hhu : Real.exp (-(8 * u)) ≤ h := by
    have b1 := hs.base.log_le
    rw [one_div, Real.log_inv] at b1
    rw [← Real.exp_log hh.1]
    exact Real.exp_le_exp.2 (by linarith)
  have hTu : upT u ≤ u := hs.clock.trans (mul_le_of_le_one_left (by linarith) (by linarith))
  calc regEps u ≤ Real.exp (-(8 * u)) ^ 2 * Real.exp (-(upT u / 32)) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add]
        exact Real.exp_le_exp.2 (by push_cast; nlinarith)
    _ ≤ _ := by gcongr

/-- For `m ≥ 72` the maximum in the sizes of the grid is `m + 4` at the numbers 60 and 74. -/
private theorem absorbEvent_max {m : ℝ} (hm : 72 ≤ m) :
    max (60 + 2 : ℝ) (m + 4) = max (74 + 2) (m + 4) := by
  rw [max_eq_right (by linarith), max_eq_right (by linarith)]

/-- §53.2: the event `𝒢_T` and the start bounds. The constants precede the
exponent `ε₀` of the envelope, the threshold, the tile and the map of the marks; the grid is chosen
after the map and after any prescribed `N₀`. The start event `A` is known at the node `i`. -/
theorem absorbing_event (hE : EdgeListsStmt) : ∃ d₀ C₀ Cn Ci : ℝ, 0 < d₀ ∧ 0 < C₀ ∧ 0 < Cn ∧
    0 ≤ Ci ∧ ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ 1 → ∃ ε AF : ℝ, 0 < ε ∧ 0 ≤ AF ∧
    ∀ (L : ℕ) [NeZero L] (u M dd h : ℝ), NatScale ε L u h (4 - dd) (upT u) →
      EdgeGrid u (upT u) M dd h → dd ≤ d₀ →
    ∀ Φ : (Site L → ℝ) × (Site L → ℝ) → (Site L → ℝ) × (Site L → ℝ), MarkOK h (upT u / 32) Φ →
    ∀ N₀ : ℝ, ∃ (n : ℕ) (g : GridNodes n) (k₀ k₁ : Fin (n + 1)) (Ng x : ℝ)
      (P : ∀ _ : Fin (n + 1), Measure (Site L → ℝ)) (_ : ∀ k, IsProbabilityMeasure (P k))
      (Gr : ℕ → CellGrid L) (A : Set (GridSpace (Site L) n fun _ => Site L → ℝ)),
      EnergyGrid u h g P k₀ k₁ ∧ GridSizes L (1 / u) g Ng x N₀ AF 60 ∧
      (∀ k, (Gr k).Comparable (1 / 2) 2 (ellAt u (gridTime g k))) ∧
      MeasurableSet[gridPast k₁] A ∧ (∀ ω ∈ A, ω.1 k₀ = 0) ∧
      (∀ ω ∈ A, ∀ f : Site L → ℝ, (∀ x y, |f x - f y| ≤ Anderson2D.torusDist x y) →
        ctEnergy (ctTwo 1 (regEps u) (ctHistStr 1 (1 / u) g k₀ k₁ Φ ω)
          (ctNode 1 (4 - dd) (regEps u) (1 / u) g k₀ k₁ Φ ω k₁)) f ≤ Ci * (u * (L : ℝ) ^ 2)) ∧
      (∀ ω ∈ A, ctJ 522 (ctNode 1 (4 - dd) (regEps u) (1 / u) g k₀ k₁ Φ ω k₁)
        (ctTwo 1 (regEps u) (ctHistStr 1 (1 / u) g k₀ k₁ Φ ω)
          (ctNode 1 (4 - dd) (regEps u) (1 / u) g k₀ k₁ Φ ω k₁)) ≤ Ci) ∧
      gridMeasure P (edgeGood 1 (4 - dd) (regEps u) (1 / u) g k₀ k₁ Φ A (7 / 8)
        (Real.exp (2 * (ε₀ * upT u))) C₀ Cn 542 Gr)ᶜ ≤
        ENNReal.ofReal (Real.exp (-(16 * upT u))) := by
  obtain ⟨⟨O, qi, ρ₀, low, ki, Ch⟩, pT, d₀, ⟨i1, i2, i3, i4, i5⟩, ⟨t1, t2, -, t4, t5⟩, hd₀, H1⟩ :=
    common_entrance hE 542
  subst i4
  obtain ⟨Ci, εs, hCi, hεs, H3⟩ := start_current O i1 ρ₀ low ⟨i2, i3⟩ 522 ki Ch
    ⟨by norm_num, le_trans (by norm_num) i5⟩
  obtain ⟨C₀, Cn, hC₀, hCn, H8⟩ := absorbing_tests pT t1 t2 t4 542 t5
  obtain ⟨εg, hεg, H6⟩ := grid_sup
  obtain ⟨uT, huT, H10⟩ := clock_rows 512
  refine ⟨d₀, C₀, Cn, Ci, hd₀, hC₀, hCn, hCi.le, fun ε₀ hε₀ hε₀' => ?_⟩
  obtain ⟨ε₁, hε₁0, hε₁s, hε₁'⟩ : ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ ≤ εs ∧ ε₁ ≤ ε₀ :=
    ⟨min ε₀ εs, lt_min hε₀ hεs, min_le_right _ _, min_le_left _ _⟩
  obtain ⟨u₁, H8⟩ := H8 ε₁ hε₁0 (hε₁'.trans hε₀')
  obtain ⟨Tm, εc, hεc, hTm, AF0, H1⟩ := H1 ε₁ hε₁0
  obtain ⟨N0, H1⟩ := H1 (max AF0 72) (le_max_left _ _)
  set V := max 100 (max u₁ uT) with hV
  have hV0 : 0 < V := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  set ε := min (min (1 / 100) (min εs εg)) (min εc V⁻¹) with hε
  have hε0 : 0 < ε := lt_min (lt_min (by norm_num) (lt_min hεs hεg)) (lt_min hεc (inv_pos.2 hV0))
  have he1 : ε ≤ 1 / 100 := (min_le_left _ _).trans (min_le_left _ _)
  have he2 : ε ≤ εs := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have he3 : ε ≤ εg := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have he4 : ε ≤ εc := (min_le_right _ _).trans (min_le_left _ _)
  have he5 : ε ≤ V⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε, max AF0 72, hε0, le_trans (by norm_num) (le_max_right _ _), ?_⟩
  intro L _ u M dd h hs hg hd Φ hΦ N₀
  have huV : V ≤ u := by
    refine le_trans ?_ hs.large
    rw [one_div, le_inv_comm₀ hV0 hε0]; exact he5
  have hu : 100 ≤ u := (le_max_left _ _).trans huV
  have hu1 : u₁ ≤ u := ((le_max_left _ _).trans (le_max_right _ _)).trans huV
  obtain ⟨hT512, -, -, -, -⟩ := H10 u (((le_max_right _ _).trans (le_max_right _ _)).trans huV)
  set T := upT u with hT
  have hT0 : 0 ≤ T := by linarith
  have hh := hs.base.mesh
  have hlog1 : 1 ≤ Real.log u := by
    rw [← Real.log_exp 1]
    refine Real.log_le_log (Real.exp_pos _) ?_
    have := Real.exp_one_lt_d9; linarith
  have hmT : 0 ≤ markT u ∧ markT u ≤ T :=
    ⟨div_nonneg hT0 (by linarith), div_le_self hT0 hlog1⟩
  obtain ⟨n, g, Ng, x, k₀, k₁, kw, P, hP, h1, h2⟩ :=
    energy_grid he1 hs hg hd (Tm u) (hTm u (by linarith)) (max N0 N₀) (max AF0 72)
  have hcg : CommonGrid (Ωs := fun _ => Site L → ℝ) L εc d₀ (max AF0 72) 74 N0 (Tm u) P u M dd h
      Ng x g k₀ kw := by
    obtain ⟨⟨a1, a2, a3, a4⟩, a5, a6, a7⟩ := h2
    exact ⟨⟨a1.mono hε0 he4 hT0, ⟨a2.1, a2.2.1, a2.2.2.1, (le_max_left _ _).trans a2.2.2.2.1,
      a2.2.2.2.2⟩, a3, a4⟩, a5, a6, a7⟩
  have hk₁n : (k₁ : ℕ) ≤ n := Nat.lt_succ_iff.1 k₁.isLt
  obtain ⟨F, m₀, e, hF, he, hm₀, hF2, hF3⟩ := H1 L n (fun _ => Site L → ℝ) P u M dd h Ng x g k₀ kw
    k₁ hcg hk₁n h1.mark
  have hpr : IsProbabilityMeasure (gridMeasure (ι := Site L) P) := by
    unfold gridMeasure stdGauss; infer_instance
  set μ := gridMeasure (ι := Site L) P with hμ
  have hFm : MeasurableSet F := gridPast_le _ _ hF
  have hMD := markData_of_ok hΦ u g k₀ k₁ h1.lt
  have h3 := hF3 _ _ hMD
  have hR1 : (1 : ℝ) < Real.exp (T / 32 / 8) := Real.one_lt_exp_iff.2 (by linarith)
  have hlam0 : ENNReal.ofReal (Real.exp (-(32 * T))) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact Real.exp_pos _
  obtain ⟨W, B, w1, w2, w3, w4, w5⟩ := absorbEvent_bad_set μ hR1 hlam0 ENNReal.ofReal_ne_top _
    (fun ρ _ => common_average P pT m₀ ε₁ (ε₁ * T) (by linarith) (4 - dd) g
      (Fin.le_iff_val_le_val.1 h1.lt.le) hMD hFm ρ fun z hz => le_add_self.trans (h3 z hz))
  have hBh : ∀ ω ∉ W, harmLow (B ω) ≤ ENNReal.ofReal (Real.exp (-(T / 32 / 16))) := by
    intro ω hω
    refine (w5 ω hω).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [one_div, ← Real.exp_neg]
    exact absorbEvent_half hT512
  have hW : μ W ≤ ENNReal.ofReal (Real.exp (-(32 * T))) := by
    refine w1.trans ?_
    rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith))
  have hgT : gridTime g n = T - 2 * Real.log h := by
    have := h1.last; unfold physTime at this; linarith
  have hgi : gridTime g k₁ = markT u - 2 * Real.log h := by
    have := h1.mark; unfold physTime at this; linarith
  have hell := absorbEvent_ell he1 hs hu g hgT
  have hall : ∀ k : ℕ, ∃ G : CellGrid L, G.Comparable (1 / 2) 2 (ellAt u (gridTime g k)) :=
    fun k => by
      obtain ⟨G, hG, -⟩ := cyclicGrid_exists L (hell k).1 (hell k).2
      exact ⟨G, hG⟩
  choose Gr hGr using hall
  have hδ : 0 < regEps u := Real.exp_pos _
  have hδ' := absorbEvent_height he1 hs hu
  have hnode : ∀ ω : GridSpace (Site L) n fun _ => Site L → ℝ, ω.1 k₀ = 0 → ∀ k : ℕ,
      ctNode 1 (4 - dd) (regEps u) (1 / u) g k₀ k₁ Φ ω k =
        ctRegState 1 (4 - dd) (regEps u) (1 / u) (gridTime g k) (nativeX g (1 / u) k₀ k ω +
          (Φ (ctHistVi 1 (1 / u) g k₀ k₁ ω, ω.1 k₁)).1) (ctHistStr 1 (1 / u) g k₀ k₁ Φ ω)
            (-Complex.I) := fun ω h0 k => by
    unfold ctNode; rw [hist_pot u g k₀ k₁ Φ ω h0 k]
  let A : Set (GridSpace (Site L) n fun _ => Site L → ℝ) := F ∩ {ω | ω.1 k₀ = 0}
  have hAm : MeasurableSet[gridPast k₁] A := by
    refine hF.inter ?_
    have b1 : Measurable[gridPast k₁] fun ω : GridSpace (Site L) n fun _ => Site L → ℝ =>
        ω.1 k₀ := by
      refine Measurable.mono (comap_measurable _) ?_ le_rfl
      exact le_sup_of_le_left (le_iSup₂_of_le k₀ (Fin.le_iff_val_le_val.1 h1.lt.le) le_rfl)
    exact b1 (measurableSet_singleton 0)
  obtain ⟨κp, cg, hcg1, hcg2⟩ := hΦ.corr
  have hstart : ∀ ω ∈ A, ∀ f : Site L → ℝ, (∀ x y, |f x - f y| ≤ Anderson2D.torusDist x y) →
      ctEnergy (ctTwo 1 (regEps u) (ctHistStr 1 (1 / u) g k₀ k₁ Φ ω)
          (ctNode 1 (4 - dd) (regEps u) (1 / u) g k₀ k₁ Φ ω k₁)) f ≤ Ci * (u * (L : ℝ) ^ 2) ∧
        ctJ 522 (ctNode 1 (4 - dd) (regEps u) (1 / u) g k₀ k₁ Φ ω k₁)
          (ctTwo 1 (regEps u) (ctHistStr 1 (1 / u) g k₀ k₁ Φ ω)
            (ctNode 1 (4 - dd) (regEps u) (1 / u) g k₀ k₁ Φ ω k₁)) ≤ Ci := by
    intro ω hω f hf
    obtain ⟨c1, c2, c3⟩ := hF2 ω hω.1
    rw [hnode ω hω.2 k₁, hgi]
    have hp : nodePt g u k₀ k₁ ω = (nativeX g (1 / u) k₀ k₁ ω, markT u - 2 * Real.log h) := by
      unfold nodePt; rw [hgi]
    rw [hp] at c1
    unfold nodeSt at c3
    rw [hp] at c3
    exact (H3 L u M dd h e (regEps u) κp m₀ (nativeX g (1 / u) k₀ k₁ ω)
      (Φ (ctHistVi 1 (1 / u) g k₀ k₁ ω, ω.1 k₁)).1 (ctHistStr 1 (1 / u) g k₀ k₁ Φ ω) cg f
      (hs.mono hε0 he2 hT0) hg c1 c2 (absorbEvent_stateGood_cap c3 (mul_le_mul_of_nonneg_right
        hε₁s hmT.1)) hcg1 (hcg2 _) (hΦ.point _) (hΦ.apart _) hδ hδ' hf).2
  refine ⟨n, g, k₀, k₁, Ng, x, P, hP, Gr, A, h1, ?_, hGr, hAm, fun ω hω => hω.2,
    fun ω hω f hf => (hstart ω hω f hf).1, fun ω hω => (hstart ω hω 0 (by simp)).2, ?_⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h2.grid.sizes
    refine ⟨a1, a2, a3, (le_max_right _ _).trans a4, a5, a6, a7, ?_, a9⟩
    rw [absorbEvent_max (le_max_right _ _)]
    exact a8
  · -- the exceptional set
    set U : Set (GridSpace (Site L) n fun _ => Site L → ℝ) := {ω | ∃ k ≤ n, (k₀ : ℕ) ≤ k ∧
      ∃ x, Real.exp u < |nativeX g (1 / u) k₀ k ω x|} with hU
    have hUm : μ U ≤ ENNReal.ofReal (Real.exp (-(32 * T))) :=
      H6 L n (fun _ => Site L → ℝ) P u h (4 - dd) g k₀ (hs.mono hε0 he3 hT0)
    have hFc : μ Fᶜ ≤ ENNReal.ofReal (Real.exp (-(64 * T))) :=
      le_self_add.trans (h3 0 (by rw [abs_zero]; positivity))
    have hsub : (edgeGood 1 (4 - dd) (regEps u) (1 / u) g k₀ k₁ Φ A (7 / 8)
        (Real.exp (2 * (ε₀ * T))) C₀ Cn 542 Gr)ᶜ ⊆ (Fᶜ ∪ {ω | ω.1 k₀ ≠ 0}) ∪ (U ∪ W) := by
      intro ω hω
      by_contra hc
      simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hc
      obtain ⟨⟨c1, c2⟩, c3, c4⟩ := hc
      have c2' : ω.1 k₀ = 0 := not_not.1 c2
      refine hω ⟨⟨c1, c2'⟩, fun k hk hkn => ?_⟩
      rw [hnode ω c2' k]
      set Δ := (Φ (ctHistVi 1 (1 / u) g k₀ k₁ ω, ω.1 k₁)).1 with hΔ
      set D := ctHistStr 1 (1 / u) g k₀ k₁ Φ ω with hD
      obtain ⟨b1, b2, b3, -, -⟩ := absorbEvent_rows he1 hs hu hT0 le_rfl
      have hk0 : (k₀ : ℕ) ≤ k := (Fin.le_iff_val_le_val.1 h1.lt.le).trans hk
      have hAS : AbsorbSet L u (4 - dd) (gridTime g k) (nativeX g (1 / u) k₀ k ω + Δ) D (B ω) := by
        refine ⟨by linarith, ⟨(absorbEvent_times g k).1, ?_⟩, b2, b3, fun y => ?_,
          fun y => ?_, w2 ω, hBh ω c4⟩
        · refine (absorbEvent_times g k).2.trans ?_
          rw [hgT]
          exact b1.2
        · have d1 : |nativeX g (1 / u) k₀ k ω y| ≤ Real.exp u := by
            by_contra hc; exact c3 ⟨k, hkn, hk0, y, not_le.1 hc⟩
          exact absorbEvent_potential (by linarith) d1 (absorbEvent_markOK_bdd hh.2
            (by positivity) hΦ (ctHistVi 1 (1 / u) g k₀ k₁ ω, ω.1 k₁) y).1
        · exact (absorbEvent_markOK_bdd hh.2 (by positivity) hΦ
            (ctHistVi 1 (1 / u) g k₀ k₁ ω, ω.1 k₁) y).2
      refine absorbEvent_edgeTests_env (H8 L u (4 - dd) (gridTime g k)
        (nativeX g (1 / u) k₀ k ω) Δ D (B ω) m₀ (Gr k) hu1 hAS (w3 ω) hm₀ (hGr k) (hell k).2
          fun z hz => ?_) (Real.exp_le_exp.2 (by gcongr))
      · have d1 := w4 ω z hz
        have d2 : MarkGood pT m₀ ε₁ (ε₁ * T) u (4 - dd) g k₀ k₁
            (fun ω => (Φ (ctHistVi 1 (1 / u) g k₀ k₁ ω, ω.1 k₁)).1)
              (fun ω => ctHistStr 1 (1 / u) g k₀ k₁ Φ ω) z ω := by
          by_contra hc; exact d1 ⟨c1, hc⟩
        exact d2 k hk hkn
    refine (measure_mono hsub).trans ?_
    refine (measure_union_le _ _).trans ?_
    refine (add_le_add ((measure_union_le _ _).trans
      (add_le_add hFc (absorbEvent_seed_null h1.seed).le))
      ((measure_union_le _ _).trans (add_le_add hUm hW))).trans ?_
    rw [add_zero, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    exact absorbEvent_sum hT512

end AndersonEdge.Incoming
