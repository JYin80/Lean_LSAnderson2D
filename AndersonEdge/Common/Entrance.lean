module

public import AndersonEdge.Common.MarkRun
public import AndersonEdge.Common.Runs

/-!
# A common entrance followed by a marked real interval

Proposition 22 [pr:common] with (25.1) [eq:G95].
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial

noncomputable section

namespace AndersonEdge

/-! ### Measurability in the parameter and the history -/

/-- The operator `H_s^z` of Proposition 22 [pr:common] without the native potential is real
symmetric. -/
private theorem entrance_mark_real {l n : ℕ} [NeZero l] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (Δ D : GridSpace (Site l) n Ωs → Site l → ℝ) (z : ℝ)
    (ω : GridSpace (Site l) n Ωs) : RealSym (markOp Δ D z ω) := by
  have hA : RealSym (Anderson2D.hopping l) := Probe.realSym_hopping
  unfold markOp
  refine ⟨hA.1.add (isHermitian_diagonal_of_self_adjoint _
    (funext fun x => Complex.conj_ofReal _)), fun x y => ?_⟩
  rw [Matrix.add_apply, Complex.add_im, hA.2, zero_add]
  by_cases hxy : x = y
  · rw [hxy, diagonal_apply_eq, Complex.ofReal_im]
  · rw [diagonal_apply_ne _ hxy, Complex.zero_im]

/-- The operator `H_s^z` of Proposition 22 [pr:common] is a measurable function of the pair
`(z, ω)`. -/
private theorem entrance_mark_meas {l n : ℕ} [NeZero l] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] {h P : ℝ} {im : ℕ}
    {Δ D : GridSpace (Site l) n Ωs → Site l → ℝ} (hM : MarkData h P im Δ D) :
    Measurable fun w : ℝ × GridSpace (Site l) n Ωs => markOp Δ D w.1 w.2 := by
  have hΔ : Measurable Δ := hM.meas.1.mono (gridPast_le im) le_rfl
  have hD : Measurable D := hM.meas.2.mono (gridPast_le im) le_rfl
  refine Measurable.of_eval_matrix _ fun x y => ?_
  simp only [markOp, Matrix.add_apply]
  refine measurable_const.add ?_
  by_cases hxy : x = y
  · subst hxy
    simp only [diagonal_apply_eq]
    exact Complex.measurable_ofReal.comp
      (((measurable_pi_apply x).comp (hΔ.comp measurable_snd)).add
        (measurable_fst.mul ((measurable_pi_apply x).comp (hD.comp measurable_snd))))
  · simp only [diagonal_apply_ne _ hxy]
    exact measurable_const

/-- The tests (A) [eq:gap] and (B) [eq:regular] of `H_s^z` at one node form a measurable condition
on the pair `(z, ω)`, Proposition 22 [pr:common]. -/
private theorem entrance_node_meas {l n : ℕ} [NeZero l] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (p : GoodPar) (m₀ : ℂ) (e b : ℝ) {u h P : ℝ} (hu : 0 < u)
    (E : ℝ) (g : GridNodes n) {n₀ im j : ℕ} (hn : n₀ ≤ j)
    {Δ D : GridSpace (Site l) n Ωs → Site l → ℝ} (hM : MarkData h P im Δ D) :
    MeasurableSet {w : ℝ × GridSpace (Site l) n Ωs |
      nodePt g u n₀ j w.2 ∈ rootDomain' (markOp Δ D w.1 w.2) E (1 / u) ∧
        StateGood p m₀ e b (nodeSt g u E n₀ (markOp Δ D w.1 w.2) j w.2)} := by
  have hpt : Measurable fun ω : GridSpace (Site l) n Ωs => nodePt g u n₀ j ω := by
    refine Measurable.prodMk (Measurable.of_eval fun x => ?_) measurable_const
    exact ((measurable_pi_apply x).comp
        ((Stage.stp_gridX_measurable g (1 / u) (le_refl j)).mono (gridPast_le j) le_rfl)).sub
      ((measurable_pi_apply x).comp
        ((Stage.stp_gridX_measurable g (1 / u) hn).mono (gridPast_le j) le_rfl))
  have hpt' : Measurable fun w : ℝ × GridSpace (Site l) n Ωs => nodePt g u n₀ j w.2 :=
    hpt.comp measurable_snd
  simp only [nodeSt]
  obtain ⟨hdom, hm, hβ, hG, hν⟩ := stateDat_meas (α := ℝ × GridSpace (Site l) n Ωs) (E := E)
    (γ := 1 / u) (H := fun w => markOp Δ D w.1 w.2) (pt := fun w => nodePt g u n₀ j w.2)
    (one_div_pos.2 hu) (entrance_mark_meas hM) (fun w => entrance_mark_real Δ D w.1 w.2) hpt'
  have h2 : MeasurableSet {w : ℝ × GridSpace (Site l) n Ωs | StateGood p m₀ e b
      (stateData' (markOp Δ D w.1 w.2) E (1 / u) (nodePt g u n₀ j w.2))} :=
    stateDat_good (α := ℝ × GridSpace (Site l) n Ωs)
      (d := fun w : ℝ × GridSpace (Site l) n Ωs =>
        stateData' (markOp Δ D w.1 w.2) E (1 / u) (nodePt g u n₀ j w.2)) hm hβ hG hν p m₀ e b
  exact MeasurableSet.inter hdom h2

/-- The failure of the continuation is a measurable event of the pair `(z, ω)`, after
Proposition 22 [pr:common]: so a bound for each `z` can be integrated over `z`. -/
theorem markGood_meas {l n : ℕ} [NeZero l] {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (p : GoodPar) (m₀ : ℂ) (e b : ℝ) {u h P : ℝ} (hu : 0 < u) (E : ℝ) (g : GridNodes n)
    {n₀ im : ℕ} (hn : n₀ ≤ im) {Δ D : GridSpace (Site l) n Ωs → Site l → ℝ}
    (hM : MarkData h P im Δ D) :
    MeasurableSet
      {w : ℝ × GridSpace (Site l) n Ωs | MarkGood p m₀ e b u E g n₀ im Δ D w.1 w.2} := by
  have e1 : {w : ℝ × GridSpace (Site l) n Ωs | MarkGood p m₀ e b u E g n₀ im Δ D w.1 w.2} =
      ⋂ (j : ℕ) (_ : im ≤ j) (_ : j ≤ n), {w : ℝ × GridSpace (Site l) n Ωs |
        nodePt g u n₀ j w.2 ∈ rootDomain' (markOp Δ D w.1 w.2) E (1 / u) ∧
          StateGood p m₀ e b (nodeSt g u E n₀ (markOp Δ D w.1 w.2) j w.2)} := by
    ext w
    simp only [MarkGood, GoodOn, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [e1]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun hj => MeasurableSet.iInter fun _ =>
    entrance_node_meas p m₀ e b hu E g (hn.trans hj) hM

/-! ### The entrance at `i` and the last interval -/

/-- The size conditions of the grid of Proposition 22 [pr:common] weaken as `ε` grows and `N₀`
decreases. -/
private theorem entrance_grid_mono {ε ε' : ℝ} (hε : 0 < ε) (he : ε ≤ ε') {l n : ℕ} [NeZero l]
    {u h E T Ng x N0 N0' AF Dt : ℝ} {g : GridNodes n} {n₀ : ℕ}
    (H : NodeGrid ε l u h E T Ng x N0 AF Dt g n₀) (h0 : N0' ≤ N0) (hT : 0 ≤ T) :
    NodeGrid ε' l u h E T Ng x N0' AF Dt g n₀ := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := H.sizes
  exact ⟨H.scale.mono hε he hT, ⟨g1, g2, g3, h0.trans g4, g5⟩, H.start, H.last⟩

/-- The order of the nodes of the grid of Proposition 22 [pr:common] is the order of their physical
times. -/
private theorem entrance_node_le {n : ℕ} (g : GridNodes n) {h : ℝ} {a b : ℕ} (ha : a ≤ n)
    (hab : physTime g h a ≤ physTime g h b) : a ≤ b := by
  by_contra hc
  have h1 : (⟨min b n, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (n + 1)) <
      ⟨min a n, Nat.lt_succ_of_le (min_le_right _ _)⟩ := by
    simp only [Fin.mk_lt_mk]
    omega
  have := g.strictMono h1
  unfold physTime gridTime at hab
  linarith

/-- The bound of the logarithm of the entries in (B) [eq:regular] weakens. -/
private theorem entrance_cap {l : ℕ} [NeZero l] {p : GoodPar} {m₀ : ℂ} {e b b' : ℝ}
    {d : RespData l} (h : StateGood p m₀ e b d) (hb : b ≤ b') : StateGood p m₀ e b' d :=
  { h with cap := fun x z => (h.cap x z).trans hb }

/-- Two failures `e^{−66T}` are at most `e^{−64T}` for `T ≥ 1`, (25.1) [eq:G95]. -/
private theorem entrance_two {T : ℝ} (hT : 1 ≤ T) :
    Real.exp (-(66 * T)) + Real.exp (-(66 * T)) ≤ Real.exp (-(64 * T)) := by
  have h1 : Real.exp (-(64 * T)) = Real.exp (2 * T) * Real.exp (-(66 * T)) := by
    rw [← Real.exp_add]; ring_nf
  have h2 : 2 ≤ Real.exp (2 * T) := by linarith [Real.add_one_le_exp (2 * T)]
  rw [h1, ← two_mul]
  exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le

/-- Proposition 22 [pr:common] with (25.1) [eq:G95]. For every order `o` and every `ε₀` there is one
event `F_i` in the enlarged past of the node `i = T/log u`, chosen before the correction, the
strengths and `z`. On it the native root has (A) [eq:gap], (B) [eq:regular] of an order at least `o`
and `log(2 + |G_i| + 1/y(i)) ≤ ε₀i`. For every adapted correction `Δ` and strengths `D` and every
real `z` with `|z| ≤ e^{P/8}` the sum of the two probabilities in (25.1) [eq:G95] is at most
`e^{−64T}`. The gaps are `3/4` at `i` and `13/16` on `[i, T]`; `hL` lies in `[e^{4T}, e^{6T}]`. -/
theorem common_entrance (hE : EdgeListsStmt) (o : ℕ) : ∃ (pi pT : GoodPar) (d₀ : ℝ),
    (pi.O.Holds ∧ 0 ∈ pi.low ∧ 60 ∈ pi.low ∧ pi.q = 3 / 4 ∧ o ≤ pi.k) ∧
    (pT.O.Holds ∧ 0 ∈ pT.low ∧ 60 ∈ pT.low ∧ pT.q = 13 / 16 ∧ o ≤ pT.k) ∧ 0 < d₀ ∧
    ∀ ε₀ : ℝ, 0 < ε₀ → ∃ (Tm : ℝ → Finset ℝ) (ε : ℝ), 0 < ε ∧
    (∀ u, 1 < u → ∀ s ∈ Tm u, 0 ≤ s ∧ s ≤ upT u) ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
      ∀ (l n : ℕ) [NeZero l] (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
        (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (u M dd h Ng x : ℝ)
        (g : GridNodes n) (n₀ kw im : ℕ),
      CommonGrid l ε d₀ AF 74 N0 (Tm u) P u M dd h Ng x g n₀ kw → im ≤ n →
      physTime g h im = markT u →
      ∃ (F : Set (GridSpace (Site l) n Ωs)) (m₀ : ℂ) (e : ℝ), MeasurableSet[gridPast im] F ∧
        (0 ≤ e ∧ e ≤ ε₀) ∧ (1 / 16 ≤ m₀.im ∧ m₀.im ≤ 1) ∧
        (∀ ω ∈ F, nodePt g u n₀ im ω ∈ rootDomain' (Anderson2D.hopping l) (4 - dd) (1 / u) ∧
          LocalGood h (u ^ (3 : ℝ)) 0 (u ^ (3 : ℝ)) (nativeX g (1 / u) n₀ im ω) ∧
          StateGood pi m₀ e (ε₀ * markT u) (nodeSt g u (4 - dd) n₀ (Anderson2D.hopping l) im ω)) ∧
        ∀ (Δ D : GridSpace (Site l) n Ωs → Site l → ℝ), MarkData h (upT u / 32) im Δ D →
          ∀ z : ℝ, |z| ≤ Real.exp (upT u / 32 / 8) →
            gridMeasure P Fᶜ + gridMeasure P (F ∩ {ω | ¬ MarkGood pT m₀ ε₀ (ε₀ * upT u) u (4 - dd) g
              n₀ im Δ D z ω}) ≤ ENNReal.ofReal (Real.exp (-(64 * upT u))) := by
  obtain ⟨O, ρ₀, d₀, low, hO, hρ, hd₀, hl, HN⟩ := native_entrance hE
  obtain ⟨O', hO', HM⟩ := marked_run O hO ρ₀ hρ low hl
  obtain ⟨k, hk, HM⟩ := HM o
  obtain ⟨ki, Ch, hki, HN⟩ := HN k
  obtain ⟨Ch', HM⟩ := HM ki Ch hki
  refine ⟨⟨O, 3 / 4, ρ₀, low, ki, Ch⟩, ⟨O', 13 / 16, ρ₀, low, k, Ch'⟩, d₀,
    ⟨hO, hl.1, hl.2.1, rfl, hk.trans hki⟩, ⟨hO', hl.1, hl.2.1, rfl, hk⟩, hd₀, fun ε₀ hε₀ => ?_⟩
  obtain ⟨ε₂, AF2, hε₂, HM⟩ := HM ε₀ hε₀
  obtain ⟨Tm, ε₁, hε₁, hTm, AF1, HN⟩ := HN (min ε₀ ε₂) (lt_min hε₀ hε₂)
  have hε : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
  refine ⟨Tm, min ε₁ ε₂, hε, hTm, max AF1 AF2, fun AF hAF => ?_⟩
  obtain ⟨N1, HN⟩ := HN AF ((le_max_left _ _).trans hAF)
  obtain ⟨N2, HM⟩ := HM AF ((le_max_right _ _).trans hAF)
  refine ⟨max N1 N2, fun l n _ Ωs _ P _ u M dd h Ng x g n₀ kw im hg him hi => ?_⟩
  have hu1 : 1 ≤ u := hg.grid.scale.base.size
  have hT32 : 32 ≤ upT u := by
    have := Real.one_le_rpow hu1 (show (0 : ℝ) ≤ 0.9 by norm_num)
    unfold upT
    linarith
  have hT0 : 0 ≤ upT u := by linarith
  have hi0 : 0 ≤ markT u := div_nonneg hT0 (Real.log_nonneg hu1)
  have hg1 : CommonGrid l ε₁ d₀ AF 74 N1 (Tm u) P u M dd h Ng x g n₀ kw :=
    ⟨entrance_grid_mono hε (min_le_left _ _) hg.grid (le_max_left _ _) hT0, hg.edge, hg.times,
      hg.seeds⟩
  have hg2 := entrance_grid_mono hε (min_le_right _ _) hg.grid (le_max_right N1 N2) hT0
  obtain ⟨F, m₀, e, hF, hPF, he0, he, hm, HF⟩ := HN l n Ωs P u M dd h Ng x g n₀ kw im hg1 him hi
  have hn : n₀ ≤ im := entrance_node_le g hg.grid.start.1 (by rw [hg.grid.start.2, hi]; exact hi0)
  refine ⟨F, m₀, e, hF, ⟨he0, he.trans (min_le_left _ _)⟩, hm, fun ω hω => ?_,
    fun Δ D hMk z hz => ?_⟩
  · obtain ⟨a, b, c⟩ := HF ω hω
    exact ⟨a, b, entrance_cap c (mul_le_mul_of_nonneg_right (min_le_left _ _) hi0)⟩
  · have h1 := HM l n Ωs P u M dd h Ng x e z m₀ g n₀ im F Δ D hg2 hg.edge.1 hn him hi hF he0
      (he.trans (min_le_right _ _)) hm (fun ω hω => by
        obtain ⟨a, b, c⟩ := HF ω hω
        exact ⟨a, b, entrance_cap c (mul_le_mul_of_nonneg_right (min_le_right _ _) hi0)⟩) hMk hz
    refine (add_le_add hPF h1).trans ?_
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal (entrance_two (by linarith))

/-! ### The integral over a law of the parameter -/

/-- The bound (25.1) [eq:G95] integrated over a law `ρ` of the real parameter, after
Proposition 22 [pr:common]: the premise is the bound for each `z` in the range, and the part of `ρ`
outside the range is added. -/
theorem common_average {l n : ℕ} [NeZero l] {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (p : GoodPar) (m₀ : ℂ) (e b : ℝ)
    {u h P₁ : ℝ} (hu : 0 < u) (E : ℝ) (g : GridNodes n) {n₀ im : ℕ} (hn : n₀ ≤ im)
    {Δ D : GridSpace (Site l) n Ωs → Site l → ℝ} (hM : MarkData h P₁ im Δ D)
    {F : Set (GridSpace (Site l) n Ωs)} (hF : MeasurableSet F) {r : ENNReal} (ρ : Measure ℝ)
    [IsProbabilityMeasure ρ] (hz : ∀ z : ℝ, |z| ≤ Real.exp (P₁ / 8) →
      gridMeasure P (F ∩ {ω | ¬ MarkGood p m₀ e b u E g n₀ im Δ D z ω}) ≤ r) :
    (ρ.prod (gridMeasure P)) {w | w.2 ∈ F ∧ ¬ MarkGood p m₀ e b u E g n₀ im Δ D w.1 w.2} ≤
      r + ρ {z | Real.exp (P₁ / 8) < |z|} := by
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) (n := n) P) := by
    unfold gridMeasure; infer_instance
  have hS : MeasurableSet {w : ℝ × GridSpace (Site l) n Ωs |
      w.2 ∈ F ∧ ¬ MarkGood p m₀ e b u E g n₀ im Δ D w.1 w.2} :=
    (measurable_snd hF).inter (markGood_meas p m₀ e b hu E g hn hM).compl
  have hout : MeasurableSet {z : ℝ | Real.exp (P₁ / 8) < |z|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have key : ∀ z : ℝ, gridMeasure P (Prod.mk z ⁻¹' {w : ℝ × GridSpace (Site l) n Ωs |
        w.2 ∈ F ∧ ¬ MarkGood p m₀ e b u E g n₀ im Δ D w.1 w.2}) ≤
      r + {z : ℝ | Real.exp (P₁ / 8) < |z|}.indicator 1 z := fun z => by
    by_cases hz' : |z| ≤ Real.exp (P₁ / 8)
    · exact (hz z hz').trans le_self_add
    · rw [Set.indicator_of_mem (s := {z : ℝ | Real.exp (P₁ / 8) < |z|}) (not_le.1 hz')]
      exact prob_le_one.trans le_add_self
  rw [Measure.prod_apply hS]
  refine (lintegral_mono key).trans_eq ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_indicator_one hout]

end AndersonEdge
