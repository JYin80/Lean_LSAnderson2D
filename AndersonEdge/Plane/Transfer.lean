module

public import AndersonEdge.Form.LocalForm
public import AndersonEdge.Plane.Total
public import AndersonEdge.Plane.Transport
public import AndersonEdge.Window.Schur

/-!
# Local marks on the plane

The second half of §6.1 [ext:5.1]: the spectral mass of a finite set, with a mark of the state and
of the configuration on that set, passes to the plane with an upper bound. The mark is lower
semicontinuous in the state and Borel in the configuration.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace AndersonEdge

/-- The local marks of §6.1 [ext:5.1]: they depend on the configuration and the state on the finite
set `B`, are Borel in both and lower semicontinuous in the state, homogeneous of degree two, and at
most a multiple of the mass on `B`. -/
structure LocalMark (B : Finset Plane) (g : (Plane → ℝ) → (Plane → ℂ) → ℝ≥0∞) : Prop where
  /-- Joint measurability. -/
  meas : Measurable fun p : (Plane → ℝ) × (Plane → ℂ) => g p.1 p.2
  /-- The mark is read on `B`. -/
  congr : ∀ ω ω' ψ ψ', (∀ x ∈ B, ω x = ω' x) → (∀ x ∈ B, ψ x = ψ' x) → g ω ψ = g ω' ψ'
  /-- Lower semicontinuity in the state. -/
  lsc : ∀ ω, LowerSemicontinuous (g ω)
  /-- Homogeneity of degree two; in particular the phase does not matter. -/
  smul : ∀ ω (c : ℂ) ψ, g ω (c • ψ) = ENNReal.ofReal (‖c‖ ^ 2) * g ω ψ
  /-- Bound by the mass on `B`. -/
  bound : ∃ C : ℝ≥0, ∀ ω ψ, g ω ψ ≤ C * ∑ x ∈ B, ‖ψ x‖ₑ ^ 2

/-- A local mark does not depend on the phase of the state. -/
private theorem transfer_phase {B : Finset Plane} {g : (Plane → ℝ) → (Plane → ℂ) → ℝ≥0∞}
    (hg : LocalMark B g) (ω : Plane → ℝ) (ψ : Plane → ℂ) {c : ℂ} (hc : ‖c‖ = 1) :
    g ω (c • ψ) = g ω ψ := by
  rw [hg.smul, hc, one_pow, ENNReal.ofReal_one, one_mul]

/-! ### Measures in the energy -/

/-- For a mark of the energy, the configuration and the state, the mean of the sum over the states
with energy in `J` is a measure in `J`, §6.1 [ext:5.1]. -/
theorem exists_planeMark_measure {M : ℝ} (hM : 0 < M) {m : ℝ → (Plane → ℝ) → (Plane → ℂ) → ℝ≥0∞}
    (hm : Measurable fun p : ℝ × (Plane → ℝ) × (Plane → ℂ) => m p.1 p.2.1 p.2.2)
    (hph : ∀ e ω ψ (c : ℂ), ‖c‖ = 1 → m e ω (c • ψ) = m e ω ψ) :
    ∃ Λ : Measure ℝ, ∀ J, MeasurableSet J →
      Λ J = ∫⁻ ω, planeSum M J (fun e ψ => m e ω ψ) ω ∂planeLaw := by
  have hind : ∀ (J : Set ℝ) (ω : Plane → ℝ), planeSum M J (fun e ψ => m e ω ψ) ω =
      ∑' e, J.indicator (fun e => ⨆ (ψ : Plane → ℂ) (_ : PlaneState M ω e ψ), m e ω ψ) e := by
    intro J ω
    refine tsum_congr fun e => ?_
    by_cases he : e ∈ J <;> simp [he]
  refine ⟨Measure.ofMeasurable
    (fun J _ => ∫⁻ ω, planeSum M J (fun e ψ => m e ω ψ) ω ∂planeLaw) ?_ ?_,
    fun J hJ => Measure.ofMeasurable_apply J hJ⟩
  · simp [hind]
  · intro f hf hd
    rw [← lintegral_tsum fun i => planeSum_mark_aemeasurable hM (hf i) hm hph]
    refine lintegral_congr fun ω => ?_
    simp only [hind]
    rw [tsum_comm]
    refine tsum_congr fun e => ?_
    by_cases he : ∃ i, e ∈ f i
    · obtain ⟨i, hi⟩ := he
      rw [Set.indicator_of_mem (Set.mem_iUnion.2 ⟨i, hi⟩), tsum_eq_single i fun j hj =>
        Set.indicator_of_notMem (fun h => Set.disjoint_left.1 (hd hj) h hi) _,
        Set.indicator_of_mem hi]
    · rw [Set.indicator_of_notMem fun h => he (Set.mem_iUnion.1 h)]
      exact (tsum_eq_zero_iff.2 fun i =>
        Set.indicator_of_notMem (fun h => he ⟨i, h⟩) _).symm

/-- A bounded nonempty open interval of energies is `Ioo` of its bounds. -/
private theorem transfer_component {s : Set ℝ} (ho : IsOpen s) (hp : IsConnected s) {c d : ℝ}
    (hs : s ⊆ Set.Ioo c d) : s = Set.Ioo (sInf s) (sSup s) := by
  have hb : BddBelow s := ⟨c, fun x hx => (hs hx).1.le⟩
  have ha : BddAbove s := ⟨d, fun x hx => (hs hx).2.le⟩
  refine Set.Subset.antisymm ?_ (hp.Ioo_csInf_csSup_subset hb ha)
  rw [← interior_Icc]
  exact interior_maximal (subset_Icc_csInf_csSup hb ha) ho

/-- An inequality of two measures on open intervals holds on bounded open sets, end of the first
paragraph of §6.1 [ext:5.1]. -/
private theorem transfer_open {Λ μ : Measure ℝ} {c d : ℝ}
    (h : ∀ a b : ℝ, a < b → Set.Ioo a b ⊆ Set.Ioo c d → Λ (Set.Ioo a b) ≤ μ (Set.Ioo a b))
    {O : Set ℝ} (hO : IsOpen O) (hs : O ⊆ Set.Ioo c d) : Λ O ≤ μ O := by
  set C : Set (Set ℝ) := (fun x => connectedComponentIn O x) '' O with hC
  have hopen : ∀ s ∈ C, IsOpen s := by
    rintro s ⟨x, -, rfl⟩
    exact hO.connectedComponentIn
  have hne : ∀ s ∈ C, s.Nonempty := by
    rintro s ⟨x, hx, rfl⟩
    exact ⟨x, mem_connectedComponentIn hx⟩
  have hdisj : C.PairwiseDisjoint id := by
    rintro s ⟨x, -, rfl⟩ t ⟨y, -, rfl⟩ hst
    by_contra hn
    obtain ⟨z, hz1, hz2⟩ := Set.not_disjoint_iff.1 hn
    exact hst ((connectedComponentIn_eq hz1).trans (connectedComponentIn_eq hz2).symm)
  have hcount : C.Countable := hdisj.countable_of_isOpen hopen hne
  have hU : O = ⋃₀ C := by
    refine Set.Subset.antisymm
      (fun x hx => ⟨_, ⟨x, hx, rfl⟩, mem_connectedComponentIn hx⟩) (Set.sUnion_subset ?_)
    rintro s ⟨x, -, rfl⟩
    exact connectedComponentIn_subset O x
  rw [hU, measure_sUnion hcount hdisj fun s hs => (hopen s hs).measurableSet,
    measure_sUnion hcount hdisj fun s hs => (hopen s hs).measurableSet]
  refine tsum_le_tsum fun s => ?_
  obtain ⟨s, hsC⟩ := s
  have hsub : s ⊆ Set.Ioo c d := by
    refine Set.Subset.trans ?_ hs
    rw [hU]
    exact Set.subset_sUnion_of_mem hsC
  have hpre : IsConnected s := by
    obtain ⟨x, hx, rfl⟩ := hsC
    exact isConnected_connectedComponentIn_iff.2 hx
  have he := transfer_component (hopen s hsC) hpre hsub
  obtain ⟨x, hx⟩ := hne s hsC
  have hx' : x ∈ Set.Ioo (sInf s) (sSup s) := by
    rw [← he]
    exact hx
  have := h (sInf s) (sSup s) (hx'.1.trans hx'.2) (by rw [← he]; exact hsub)
  rwa [← he] at this

/-- An inequality of two measures on the intervals of an open set `G` holds for all Borel subsets of
`G`, end of the first paragraph of §6.1 [ext:5.1]. -/
theorem measure_le_of_Ioo {Λ μ : Measure ℝ} {G : Set ℝ} (hG : IsOpen G)
    (hμ : ∀ K : Set ℝ, IsCompact K → K ⊆ G → μ K ≠ ∞)
    (h : ∀ a b : ℝ, a < b → Set.Icc a b ⊆ G → Λ (Set.Ioo a b) ≤ μ (Set.Ioo a b)) {J : Set ℝ}
    (hJG : J ⊆ G) (hJ : MeasurableSet J) : Λ J ≤ μ J := by
  -- the bound inside one interval with closure in `G`, by outer regularity of `μ` there
  have key : ∀ (c d : ℝ), Set.Icc c d ⊆ G → ∀ A ⊆ Set.Ioo c d, MeasurableSet A → Λ A ≤ μ A := by
    intro c d hcd A hA hAm
    set ν := μ.restrict (Set.Ioo c d) with hν
    have hfin : μ (Set.Ioo c d) ≠ ∞ :=
      ((measure_mono Set.Ioo_subset_Icc_self).trans_lt (hμ _ isCompact_Icc hcd).lt_top).ne
    have : IsFiniteMeasure ν := ⟨by rw [hν, Measure.restrict_apply_univ]; exact hfin.lt_top⟩
    have hνA : ν A = μ A := by
      rw [hν, Measure.restrict_apply hAm, Set.inter_eq_left.2 hA]
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨O, hAO, hO, hOν⟩ :=
      A.exists_isOpen_lt_add (μ := ν) (measure_ne_top ν A) (ENNReal.coe_pos.2 hε).ne'
    have hsub : O ∩ Set.Ioo c d ⊆ Set.Ioo c d := Set.inter_subset_right
    calc Λ A ≤ Λ (O ∩ Set.Ioo c d) := measure_mono (Set.subset_inter hAO hA)
      _ ≤ μ (O ∩ Set.Ioo c d) := transfer_open (fun a b hab hs => h a b hab
          (((isClosed_Icc.closure_subset_iff.2 (hs.trans Set.Ioo_subset_Icc_self)).trans
            hcd).trans' (closure_Ioo hab.ne).ge)) (hO.inter isOpen_Ioo) hsub
      _ = ν O := (Measure.restrict_apply hO.measurableSet).symm
      _ ≤ μ A + ε := by rw [← hνA]; exact hOν.le
  -- countably many such intervals cover `G`
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℚ × ℚ)
  set S : ℕ → Set ℝ := fun n =>
    {x | x ∈ Set.Ioo ((f n).1 : ℝ) (f n).2 ∧ Set.Icc ((f n).1 : ℝ) (f n).2 ⊆ G} with hS
  have hSm : ∀ n, MeasurableSet (S n) := fun n => measurableSet_Ioo.inter (MeasurableSet.const _)
  have hcover : G ⊆ ⋃ n, S n := by
    intro x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hG x hx
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show x - ε < x by linarith)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x < x + ε by linarith)
    obtain ⟨n, hn⟩ := hf (p, q)
    refine Set.mem_iUnion.2 ⟨n, ?_, ?_⟩
    · rw [hn]
      exact ⟨hp2, hq1⟩
    · rw [hn]
      intro y hy
      refine hball ?_
      rw [Real.ball_eq_Ioo]
      exact ⟨hp1.trans_le hy.1, hy.2.trans_lt hq2⟩
  have hJU : J = ⋃ n, J ∩ disjointed S n := by
    rw [← Set.inter_iUnion, iUnion_disjointed, Set.inter_eq_left.2 (hJG.trans hcover)]
  have hm : ∀ n, MeasurableSet (J ∩ disjointed S n) := fun n =>
    hJ.inter (MeasurableSet.disjointed hSm n)
  have hd : Pairwise (Function.onFun Disjoint fun n => J ∩ disjointed S n) := fun i j hij =>
    (disjoint_disjointed S hij).mono Set.inter_subset_right Set.inter_subset_right
  rw [hJU, measure_iUnion hd hm, measure_iUnion hd hm]
  refine tsum_le_tsum fun n => ?_
  by_cases hn : Set.Icc ((f n).1 : ℝ) (f n).2 ⊆ G
  · exact key _ _ hn _ (fun x hx => (disjointed_subset S n hx.2).1) (hm n)
  · have h0 : J ∩ disjointed S n = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx => hn (disjointed_subset S n hx.2).2
    rw [h0, measure_empty]
    exact bot_le

/-! ### One eigenvalue of one sample -/

/-- The mark near a fixed state: up to a multiple of the mass of the error on `B`, it is at least
`t |c|²` at `c ψ + r`, for `t` below the mark of `ψ`, §6.1 [ext:5.1]. -/
private theorem transfer_lower {B : Finset Plane} {g : (Plane → ℝ) → (Plane → ℂ) → ℝ≥0∞}
    (hg : LocalMark B g) (ω : Plane → ℝ) {ψ : Plane → ℂ} {t : ℝ≥0} (ht : (t : ℝ≥0∞) < g ω ψ) :
    ∃ K : ℝ≥0, ∀ (c : ℂ) (r : Plane → ℂ), (t : ℝ≥0∞) * ENNReal.ofReal (‖c‖ ^ 2) ≤
      g ω (c • ψ + r) + K * ENNReal.ofReal (∑ x ∈ B, ‖r x‖ ^ 2) := by
  classical
  let E : (B → ℂ) → Plane → ℂ := fun r x => ψ x + if h : x ∈ B then r ⟨x, h⟩ else 0
  have hE : Continuous E := by
    refine continuous_pi fun x => ?_
    by_cases h : x ∈ B
    · simp only [E, h, dite_true]
      fun_prop
    · simp only [E, h, dite_false]
      fun_prop
  have hE0 : E 0 = ψ := by
    funext x
    simp [E]
  have hev : ∀ᶠ r in 𝓝 (0 : B → ℂ), (t : ℝ≥0∞) < g ω (E r) :=
    hE.continuousAt.eventually (by rw [hE0]; exact hg.lsc ω ψ _ ht)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hδ2 : 0 < δ ^ 2 := by positivity
  refine ⟨t * (δ ^ 2)⁻¹.toNNReal, fun c r => ?_⟩
  set m := ∑ x ∈ B, ‖r x‖ ^ 2 with hm
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases lt_or_ge m (δ ^ 2 * ‖c‖ ^ 2) with hlt | hge
  · -- the error is small compared with `c`
    have hc : c ≠ 0 := by
      rintro rfl
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero] at hlt
      exact absurd hlt (not_lt.2 hm0)
    have hc0 := norm_pos_iff.2 hc
    have hsmall : dist (fun x : B => c⁻¹ * r x) 0 < δ := by
      refine (dist_pi_lt_iff hδ).2 fun x => ?_
      have h1 : ‖r x‖ ^ 2 < (δ * ‖c‖) ^ 2 := by
        rw [mul_pow]
        exact (Finset.single_le_sum (f := fun x => ‖r x‖ ^ 2) (fun _ _ => sq_nonneg _)
          x.property).trans_lt hlt
      have h2 := lt_of_pow_lt_pow_left₀ 2 (by positivity) h1
      rw [Pi.zero_apply, dist_zero_right, norm_mul, norm_inv, inv_mul_lt_iff₀ hc0, mul_comm]
      exact h2
    have h1 := hball hsmall
    have h2 : g ω (c • ψ + r) = g ω (c • E fun x : B => c⁻¹ * r x) := by
      refine hg.congr ω ω _ _ (fun _ _ => rfl) fun x hx => ?_
      simp only [E, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx, dite_true]
      field_simp
    rw [h2, hg.smul, mul_comm]
    exact le_add_right (mul_le_mul' le_rfl h1.le)
  · refine le_add_left ?_
    rw [ENNReal.coe_mul, mul_assoc]
    refine mul_le_mul' le_rfl ?_
    rw [← ENNReal.ofReal_eq_coe_nnreal (inv_nonneg.2 hδ2.le) |>.trans
      (congrArg _ (NNReal.eq (Real.coe_toNNReal _ (inv_nonneg.2 hδ2.le)).symm)),
      ← ENNReal.ofReal_mul (inv_nonneg.2 hδ2.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [inv_mul_eq_div, le_div_iff₀ hδ2, mul_comm]
    exact hge

/-- Continuous functions with values in `[0, 1]` that vanish off an open set `U` and decrease to the
indicator of a point of `U`. -/
private theorem transfer_tests {U : Set ℝ} (hU : IsOpen U) {e : ℝ} (he : e ∈ U) :
    ∃ φ : ℕ → BoundedContinuousFunction ℝ ℝ, (∀ m s, 0 ≤ φ m s ∧ φ m s ≤ 1) ∧
      (∀ m, ∀ s ∉ U, φ m s = 0) ∧
        ∀ s, Tendsto (fun m => φ m s) atTop (𝓝 (({e} : Set ℝ).indicator 1 s)) := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hU e he
  let d : ℕ → ℝ → ℝ := fun m s => max 0 (1 - (m + 1) * (dist s e / ρ))
  have hd : ∀ m s, 0 ≤ d m s ∧ d m s ≤ 1 := fun m s =>
    ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ (by positivity))⟩
  have hzero : ∀ (m : ℕ) (s : ℝ), 1 ≤ (m + 1) * (dist s e / ρ) → d m s = 0 := fun m s h =>
    max_eq_left (sub_nonpos.2 h)
  refine ⟨fun m => BoundedContinuousFunction.ofNormedAddCommGroup (d m) (by fun_prop) 1
    fun s => by rw [Real.norm_of_nonneg (hd m s).1]; exact (hd m s).2, hd, fun m s hs => ?_,
    fun s => ?_⟩
  · refine hzero m s ?_
    have h1 : 1 ≤ dist s e / ρ := by
      rw [le_div_iff₀ hρ, one_mul]
      exact not_lt.1 fun h => hs (hball h)
    nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  · by_cases hs : s = e
    · subst hs
      have : ∀ m, d m s = 1 := fun m => by simp [d]
      simp [this]
    · rw [Set.indicator_of_notMem (by simpa using hs)]
      have hpos : 0 < dist s e / ρ := div_pos (dist_pos.2 hs) hρ
      obtain ⟨N, hN⟩ := exists_nat_gt (dist s e / ρ)⁻¹
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with m hm
      refine (hzero m s ?_).symm
      have h1 : (N : ℝ) ≤ m := by exact_mod_cast hm
      rw [← div_le_iff₀ hpos, one_div]
      linarith

/-- The mass of a linear form in the states of the tori, in a continuous window, converges to a
quadratic form in the spectral measures of the plane, §6.1 [ext:5.1]. -/
private theorem transfer_quadratic {M : ℝ} {ω : Plane → ℝ} {v : ∀ n : ℕ, Site (n + 1) → ℝ}
    {U : ∀ n : ℕ, Matrix (Site (n + 1)) (Site (n + 1)) ℂ}
    (hU : ∀ n, simpleFrame M (Anderson2D.planeSquare (n + 1) ω 0) (v n) (U n)) (B : Finset Plane)
    (α : Plane → ℂ) (φ : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun n => ∑ j, φ (v n j) * ‖∑ x ∈ B, α x * pullOn (fun y => U n y j) x‖ ^ 2) atTop
      (𝓝 (∑ y ∈ B, ∑ x ∈ B, α y * star (α x) * (Anderson2D.spectralKernel M ω y x).integral
        (fun s => (φ s : ℂ)) (ContinuousLinearMap.mul ℝ ℂ)).re) := by
  let f : BoundedContinuousFunction ℝ ℂ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun s => (φ s : ℂ)) (by fun_prop) ‖φ‖
      fun s => by rw [Complex.norm_real]; exact φ.norm_coe_le_norm s
  have hlim := tendsto_finsetSum B fun y _ => tendsto_finsetSum B fun x _ =>
    (Anderson2D.construct_tendsto_frameIntegral M ω v U (fun n => (hU n).2.1)
      (fun n => (hU n).2.2) f x y).const_mul (α y * star (α x))
  refine ((Complex.continuous_re.tendsto _).comp hlim).congr fun n => ?_
  rw [Function.comp_apply, ← Complex.ofReal_re (∑ j, _)]
  refine congrArg Complex.re ?_
  simp only [Anderson2D.frameIntegral, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun y _ => Finset.sum_comm, Finset.sum_comm, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Anderson2D.atomEntry, map_mul]
  simp only [Complex.star_def]
  have h1 : f (v n j) = (φ (v n j) : ℂ) := rfl
  have h2 : ∀ x, U n (Anderson2D.torusSite (n + 1) x) j = pullOn (fun y => U n y j) x :=
    fun _ => rfl
  rw [h1, h2, h2]
  ring

/-- As the window shrinks to a simple eigenvalue the quadratic form tends to the square of the
linear form at the eigenvector, §6.1 [ext:5.1]. -/
private theorem transfer_atom {M : ℝ} {ω : Plane → ℝ} (hS : SimpleOn M ω Set.univ) {e : ℝ}
    {ψ : Plane → ℂ} (hψ : PlaneState M ω e ψ) {φ : ℕ → BoundedContinuousFunction ℝ ℝ}
    (hφ : ∀ m s, 0 ≤ φ m s ∧ φ m s ≤ 1)
    (hlim : ∀ s, Tendsto (fun m => φ m s) atTop (𝓝 (({e} : Set ℝ).indicator 1 s)))
    (B : Finset Plane) (α : Plane → ℂ) :
    Tendsto (fun m => (∑ y ∈ B, ∑ x ∈ B, α y * star (α x) *
        (Anderson2D.spectralKernel M ω y x).integral (fun s => (φ m s : ℂ))
          (ContinuousLinearMap.mul ℝ ℂ)).re) atTop (𝓝 (‖∑ x ∈ B, α x * ψ x‖ ^ 2)) := by
  have hint : ∀ y x : Plane, Tendsto (fun m => (Anderson2D.spectralKernel M ω y x).integral
      (fun s => (φ m s : ℂ)) (ContinuousLinearMap.mul ℝ ℂ)) atTop (𝓝 (ψ y * star (ψ x))) := by
    intro y x
    have : IsFiniteMeasure (Anderson2D.spectralKernel M ω y x).variation :=
      Anderson2D.ComplexMeasure.isFiniteMeasure_variation _
    have hval : (Anderson2D.spectralKernel M ω y x).integral
        (({e} : Set ℝ).indicator fun _ => (1 : ℂ)) (ContinuousLinearMap.mul ℝ ℂ) =
          ψ y * star (ψ x) := by
      rw [VectorMeasure.integral_indicator_const (1 : ℂ) (measurableSet_singleton e),
        Anderson2D.spectralKernel_atom_eq (fun e' _ => hS e' trivial) hψ.1 hψ.2]
      simp
    rw [← hval]
    refine VectorMeasure.tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
      (Eventually.of_forall fun m => by fun_prop)
      (Eventually.of_forall fun m => Eventually.of_forall fun s => ?_) (integrable_const _)
      (Eventually.of_forall fun s => ?_)
    · rw [Complex.norm_real, Real.norm_of_nonneg (hφ m s).1]
      exact (hφ m s).2
    · have h := (Complex.continuous_ofReal.tendsto _).comp (hlim s)
      have h1 : (({e} : Set ℝ).indicator (fun _ => (1 : ℂ)) s) =
          ((({e} : Set ℝ).indicator (1 : ℝ → ℝ) s : ℝ) : ℂ) := by
        by_cases hs : s ∈ ({e} : Set ℝ) <;> simp [hs]
      rw [h1]
      exact h
  have h := (Complex.continuous_re.tendsto _).comp (tendsto_finsetSum B fun y _ =>
    tendsto_finsetSum B fun x _ => (hint y x).const_mul (α y * star (α x)))
  have hsq : (∑ y ∈ B, ∑ x ∈ B, α y * star (α x) * (ψ y * star (ψ x))).re =
      ‖∑ x ∈ B, α x * ψ x‖ ^ 2 := by
    rw [← Complex.ofReal_re (‖∑ x ∈ B, α x * ψ x‖ ^ 2)]
    refine congrArg Complex.re ?_
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul]
    simp only [Complex.star_def]
    ring
  rw [← hsq]
  exact h

/-- A simple eigenvalue of the plane in an open set `U` of energies: its mark is at most the lower
limit of the sums over the states of the tori with energy in `U`, §6.1 [ext:5.1]. -/
private theorem transfer_energy {M : ℝ} {ω : Plane → ℝ} {v : ∀ n : ℕ, Site (n + 1) → ℝ}
    {U : ∀ n : ℕ, Matrix (Site (n + 1)) (Site (n + 1)) ℂ}
    (hU : ∀ n, simpleFrame M (Anderson2D.planeSquare (n + 1) ω 0) (v n) (U n))
    (hS : SimpleOn M ω Set.univ) {B : Finset Plane} {g : (Plane → ℝ) → (Plane → ℂ) → ℝ≥0∞}
    (hg : LocalMark B g) {W : Set ℝ} (hW : IsOpen W) {e : ℝ} (he : e ∈ W) {ψ : Plane → ℂ}
    (hψ : PlaneState M ω e ψ) :
    g ω ψ ≤ liminf (fun n : ℕ => torusSum M W (fun _ (ψ : Site (n + 1) → ℂ) => g ω (pullOn ψ))
      (Anderson2D.planeSquare (n + 1) ω 0)) atTop := by
  set T : ℕ → ℝ≥0∞ := fun n => torusSum M W
    (fun _ (ψ : Site (n + 1) → ℂ) => g ω (pullOn ψ)) (Anderson2D.planeSquare (n + 1) ω 0) with hT
  refine ENNReal.le_of_forall_nnreal_lt fun t ht => ?_
  obtain ⟨K, hK⟩ := transfer_lower hg ω ht
  obtain ⟨φ, hφ, hφ0, hφlim⟩ := transfer_tests hW he
  -- the state does not vanish on `B`
  set a : ℝ := ∑ x ∈ B, ‖ψ x‖ ^ 2 with ha
  have ha0 : a ≠ 0 := fun h0 => by
    obtain ⟨C, hC⟩ := hg.bound
    have h1 : ∑ x ∈ B, ‖ψ x‖ₑ ^ 2 = 0 := Finset.sum_eq_zero fun x hx => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h0 x hx
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), this, ENNReal.ofReal_zero]
    have h2 := ht.trans_le (hC ω ψ)
    rw [h1, mul_zero] at h2
    exact not_lt_bot h2
  -- the coefficient along `ψ` and the error at a site, as linear forms on `B`
  let α : Plane → ℂ := fun y => star (ψ y) / a
  let β : Plane → Plane → ℂ := fun x y => (if y = x then 1 else 0) - ψ x * α y
  have hβ : ∀ (χ : Plane → ℂ), ∀ x ∈ B,
      ∑ y ∈ B, β x y * χ y = χ x - (∑ y ∈ B, α y * χ y) * ψ x := fun χ x hx => by
    simp only [β, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', hx, ite_true, Finset.sum_mul]
    refine congrArg _ (Finset.sum_congr rfl fun y _ => by ring)
  have hαψ : ∑ y ∈ B, α y * ψ y = 1 := by
    have h1 : ∑ y ∈ B, α y * ψ y = (∑ y ∈ B, star (ψ y) * ψ y) / a := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun y _ => by simp only [α]; ring
    have h2 : ∑ y ∈ B, star (ψ y) * ψ y = (a : ℂ) := by
      rw [ha, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [h1, h2, div_self (Complex.ofReal_ne_zero.2 ha0)]
  let Q : (Plane → ℂ) → ℕ → ℕ → ℝ := fun γ m n =>
    ∑ j, φ m (v n j) * ‖∑ x ∈ B, γ x * pullOn (fun y => U n y j) x‖ ^ 2
  have hQ0 : ∀ γ m n, 0 ≤ Q γ m n := fun γ m n =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hφ m _).1 (sq_nonneg _)
  -- the inequality on one torus
  have hone : ∀ m n, (t : ℝ≥0∞) * ENNReal.ofReal (Q α m n) ≤
      T n + K * ENNReal.ofReal (∑ x ∈ B, Q (β x) m n) := by
    intro m n
    classical
    have hTn : T n = ∑ j, if v n j ∈ W then g ω (pullOn fun y => U n y j) else 0 :=
      torusSum_eq_frame (hU n) W fun _ ψ c hc => transfer_phase hg ω (pullOn ψ) hc
    have hswap : ∑ x ∈ B, Q (β x) m n = ∑ j, φ m (v n j) *
        ∑ x ∈ B, ‖∑ y ∈ B, β x y * pullOn (fun y => U n y j) y‖ ^ 2 := by
      simp only [Q, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hswap, hTn, ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (hφ m _).1 (sq_nonneg _),
      ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (hφ m _).1
        (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    set χ : Plane → ℂ := pullOn fun y => U n y j with hχ
    set c : ℂ := ∑ y ∈ B, α y * χ y with hc
    have h1 := hK c (χ - c • ψ)
    rw [add_sub_cancel] at h1
    have h2 : ∑ x ∈ B, ‖(χ - c • ψ) x‖ ^ 2 = ∑ x ∈ B, ‖∑ y ∈ B, β x y * χ y‖ ^ 2 :=
      Finset.sum_congr rfl fun x hx => by
        rw [hβ χ x hx, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [h2] at h1
    rw [ENNReal.ofReal_mul (hφ m _).1, ENNReal.ofReal_mul (hφ m _).1]
    calc (t : ℝ≥0∞) * (ENNReal.ofReal (φ m (v n j)) * ENNReal.ofReal (‖c‖ ^ 2))
        = ENNReal.ofReal (φ m (v n j)) * (t * ENNReal.ofReal (‖c‖ ^ 2)) := by ring
      _ ≤ ENNReal.ofReal (φ m (v n j)) * (g ω χ +
            K * ENNReal.ofReal (∑ x ∈ B, ‖∑ y ∈ B, β x y * χ y‖ ^ 2)) := mul_le_mul' le_rfl h1
      _ = ENNReal.ofReal (φ m (v n j)) * g ω χ + K * (ENNReal.ofReal (φ m (v n j)) *
            ENNReal.ofReal (∑ x ∈ B, ‖∑ y ∈ B, β x y * χ y‖ ^ 2)) := by ring
      _ ≤ _ := by
          refine add_le_add ?_ le_rfl
          by_cases hj : v n j ∈ W
          · rw [ite_eq_left hj]
            refine mul_le_of_le_one_left' ?_
            exact ENNReal.ofReal_le_one.2 (hφ m _).2
          · rw [ite_eq_right hj, hφ0 m _ hj, ENNReal.ofReal_zero, zero_mul]
  -- first the side of the torus, then the window
  choose q hq using fun (γ : Plane → ℂ) (m : ℕ) =>
    (⟨_, transfer_quadratic hU B γ (φ m), rfl⟩ : ∃ q : ℝ, Tendsto (Q γ m) atTop (𝓝 q) ∧
      q = (∑ y ∈ B, ∑ x ∈ B, γ y * star (γ x) * (Anderson2D.spectralKernel M ω y x).integral
        (fun s => (φ m s : ℂ)) (ContinuousLinearMap.mul ℝ ℂ)).re)
  have hqlim : ∀ γ, Tendsto (q γ) atTop (𝓝 (‖∑ x ∈ B, γ x * ψ x‖ ^ 2)) := fun γ =>
    (transfer_atom hS hψ hφ hφlim B γ).congr fun m => (hq γ m).2.symm
  have hstep : ∀ m, (t : ℝ≥0∞) * ENNReal.ofReal (q α m) -
      K * ENNReal.ofReal (∑ x ∈ B, q (β x) m) ≤ liminf T atTop := by
    intro m
    have h1 : Tendsto (fun n => (t : ℝ≥0∞) * ENNReal.ofReal (Q α m n)) atTop
        (𝓝 (t * ENNReal.ofReal (q α m))) :=
      ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal (hq α m).1) (Or.inr ENNReal.coe_ne_top)
    have h2 : Tendsto (fun n => (K : ℝ≥0∞) * ENNReal.ofReal (∑ x ∈ B, Q (β x) m n)) atTop
        (𝓝 (K * ENNReal.ofReal (∑ x ∈ B, q (β x) m))) :=
      ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal
        (tendsto_finsetSum B fun x _ => (hq (β x) m).1)) (Or.inr ENNReal.coe_ne_top)
    have h3 := ENNReal.Tendsto.sub h1 h2
      (Or.inl (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top))
    rw [← h3.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun n => tsub_le_iff_right.2 (hone m n))
  have h1 : Tendsto (fun m => (t : ℝ≥0∞) * ENNReal.ofReal (q α m)) atTop (𝓝 t) := by
    have h := ENNReal.Tendsto.const_mul (a := (t : ℝ≥0∞)) (ENNReal.tendsto_ofReal (hqlim α))
      (Or.inr ENNReal.coe_ne_top)
    rwa [hαψ, norm_one, one_pow, ENNReal.ofReal_one, mul_one] at h
  have h2 : Tendsto (fun m => (K : ℝ≥0∞) * ENNReal.ofReal (∑ x ∈ B, q (β x) m)) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (a := (K : ℝ≥0∞)) (ENNReal.tendsto_ofReal
      (tendsto_finsetSum B fun x _ => hqlim (β x))) (Or.inr ENNReal.coe_ne_top)
    have h0 : ∑ x ∈ B, ‖∑ y ∈ B, β x y * ψ y‖ ^ 2 = 0 := Finset.sum_eq_zero fun x hx => by
      rw [hβ ψ x hx, hαψ, one_mul, sub_self, norm_zero, zero_pow two_ne_zero]
    rwa [h0, ENNReal.ofReal_zero, mul_zero] at h
  have h3 := ENNReal.Tendsto.sub h1 h2 (Or.inl ENNReal.coe_ne_top)
  rw [tsub_zero] at h3
  exact le_of_tendsto h3 (Eventually.of_forall hstep)

/-! ### All eigenvalues of one sample -/

/-- The sums over the states with energy in finitely many disjoint parts of `I` add up to at most
the sum over the states with energy in `I`. -/
private theorem transfer_split {l : ℕ} [NeZero l] (M : ℝ) {I : Set ℝ} (s : Finset ℝ)
    {W : ℝ → Set ℝ} (hW : ∀ e ∈ s, W e ⊆ I) (hd : (s : Set ℝ).PairwiseDisjoint W)
    (g : ℝ → (Site l → ℂ) → ℝ≥0∞) (V : Site l → ℝ) :
    ∑ e ∈ s, torusSum M (W e) g V ≤ torusSum M I g V := by
  have hind : ∀ J : Set ℝ, torusSum M J g V =
      ∑' e, J.indicator (fun e => ⨆ (ψ : Site l → ℂ) (_ : TorusState M V e ψ), g e ψ) e := by
    intro J
    refine tsum_congr fun e => ?_
    by_cases he : e ∈ J <;> simp [he]
  simp only [hind]
  rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  refine tsum_le_tsum fun x => ?_
  by_cases hx : ∃ e ∈ s, x ∈ W e
  · obtain ⟨e, he, hxe⟩ := hx
    rw [Finset.sum_eq_single_of_mem e he fun e' he' hne => Set.indicator_of_notMem
      (fun h => Set.disjoint_left.1 (hd he' he hne) h hxe) _, Set.indicator_of_mem hxe,
      Set.indicator_of_mem (hW e he hxe)]
  · rw [Finset.sum_eq_zero fun e he => Set.indicator_of_notMem (fun h => hx ⟨e, he, h⟩) _]
    exact bot_le

/-- The lower limit of a finite sum is at least the sum of the lower limits. -/
private theorem transfer_liminf_sum (s : Finset ℝ) (f : ℝ → ℕ → ℝ≥0∞) :
    ∑ e ∈ s, liminf (f e) atTop ≤ liminf (fun n => ∑ e ∈ s, f e n) atTop := by
  have h := lintegral_liminf_le (μ := (Measure.count : Measure s)) (u := atTop)
    (f := fun n (e : s) => f e n) fun _ => Measurable.of_discrete
  simp only [lintegral_count] at h
  have h1 : ∀ n, ∑' e : s, f e n = ∑ e ∈ s, f e n := fun n => Finset.tsum_subtype s fun e => f e n
  rwa [Finset.tsum_subtype s fun e => liminf (f e) atTop, funext h1] at h

/-- For one sample with simple spectra the sum of a local mark over the states of the plane with
energy in an open set is at most the lower limit of the sums on the centred tori,
§6.1 [ext:5.1]. -/
private theorem transfer_sample {M : ℝ} {ω : Plane → ℝ}
    (hω : ∀ n : ℕ, ∃ (v : Site (n + 1) → ℝ) (U : Matrix (Site (n + 1)) (Site (n + 1)) ℂ),
      simpleFrame M (Anderson2D.planeSquare (n + 1) ω 0) v U)
    (hS : SimpleOn M ω Set.univ) {B : Finset Plane} {g : (Plane → ℝ) → (Plane → ℂ) → ℝ≥0∞}
    (hg : LocalMark B g) {I : Set ℝ} (hI : IsOpen I) :
    planeSum M I (fun _ ψ => g ω ψ) ω ≤ liminf (fun n : ℕ => torusSum M I
      (fun _ (ψ : Site (n + 1) → ℂ) => g ω (pullOn ψ))
        (Anderson2D.planeSquare (n + 1) ω 0)) atTop := by
  choose v U hU using hω
  rw [planeSum, tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  obtain ⟨W, hW, hd⟩ := s.finite_toSet.t2_separation
  calc ∑ e ∈ s, ⨆ (ψ : Plane → ℂ) (_ : e ∈ I ∧ PlaneState M ω e ψ), g ω ψ
      ≤ ∑ e ∈ s, liminf (fun n : ℕ => torusSum M (W e ∩ I)
          (fun _ (ψ : Site (n + 1) → ℂ) => g ω (pullOn ψ))
            (Anderson2D.planeSquare (n + 1) ω 0)) atTop :=
        Finset.sum_le_sum fun e _ => iSup₂_le fun ψ hψ =>
          transfer_energy hU hS hg ((hW e).2.inter hI) ⟨(hW e).1, hψ.1⟩ hψ.2
    _ ≤ _ := transfer_liminf_sum s _
    _ ≤ _ := liminf_le_liminf (Eventually.of_forall fun n =>
        transfer_split M s (fun _ _ => Set.inter_subset_right)
          (hd.mono fun _ => Set.inter_subset_left) _ _)

/-- On a finite set the centred periodic sample is the sample of the plane for all large sides. -/
private theorem transfer_pull (ω : Plane → ℝ) (B : Finset Plane) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ B, torusPull 0 (Anderson2D.planeSquare (n + 1) ω 0) x = ω x := by
  refine (Finset.eventually_all B).2 fun x _ => ?_
  filter_upwards [eventually_ge_atTop (2 * (x.1.natAbs + x.2.natAbs))] with n hn
  have h1 : (x.1 : ZMod (n + 1)).valMinAbs = x.1 :=
    (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by constructor <;> push_cast <;> omega⟩
  have h2 : (x.2 : ZMod (n + 1)).valMinAbs = x.2 :=
    (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by constructor <;> push_cast <;> omega⟩
  simp only [torusPull, Anderson2D.planeSquare, Prod.fst_zero, Prod.snd_zero, zero_add, h1, h2]

/-! ### The mean over the samples -/

/-- The transfer of a local mark, §6.1 [ext:5.1]: on an open set of energies the mean on the plane
is at most the lower limit of the means on the tori, where the mark is read periodically. -/
theorem local_mark_le_liminf {M : ℝ} (hM : 0 < M) {I : Set ℝ} (hI : IsOpen I) {B : Finset Plane}
    {g : (Plane → ℝ) → (Plane → ℂ) → ℝ≥0∞} (hg : LocalMark B g) :
    ∫⁻ ω, planeSum M I (fun _ ψ => g ω ψ) ω ∂planeLaw ≤
      liminf (fun l : ℕ => ∫⁻ V, torusSum M I
        (fun _ (ψ : Site (l + 1) → ℂ) => g (torusPull 0 V) (pullOn ψ)) V ∂noiseLaw (l + 1))
          atTop := by
  have hmp := fun n : ℕ => Anderson2D.measurePreserving_planeSquare (n + 1) 0
  set F : ∀ n : ℕ, (Site (n + 1) → ℝ) → ℝ≥0∞ := fun n V => torusSum M I
    (fun _ (ψ : Site (n + 1) → ℂ) => g (torusPull 0 V) (pullOn ψ)) V with hF
  have hFm : ∀ n, AEMeasurable (F n)
      (planeLaw.map fun ω => Anderson2D.planeSquare (n + 1) ω 0) := fun n => by
    have hpull : Measurable fun p : ℝ × (Site (n + 1) → ℝ) × (Site (n + 1) → ℂ) =>
        ((torusPull 0 p.2.1, pullOn p.2.2) : (Plane → ℝ) × (Plane → ℂ)) :=
      (measurable_pi_iff.2 fun x => (measurable_pi_apply _).comp
        (measurable_fst.comp measurable_snd)).prodMk
        (measurable_pi_iff.2 fun x => (measurable_pi_apply _).comp
          (measurable_snd.comp measurable_snd))
    have h := torusSum_mark_aemeasurable (l := n + 1) hM hI.measurableSet
      (m := fun _ V ψ => g (torusPull 0 V) (pullOn ψ)) (hg.meas.comp hpull)
      fun _ V ψ c hc => transfer_phase hg (torusPull 0 V) (pullOn ψ) hc
    rw [bridge_noiseLaw, ← (hmp n).map_eq] at h
    exact h
  have hmean : ∀ n, ∫⁻ V, F n V ∂noiseLaw (n + 1) =
      ∫⁻ ω, F n (Anderson2D.planeSquare (n + 1) ω 0) ∂planeLaw := fun n => by
    rw [bridge_noiseLaw, ← (hmp n).map_eq]
    exact lintegral_map' (hFm n) (hmp n).measurable.aemeasurable
  have hframe : ∀ᵐ ω ∂planeLaw, ∀ n : ℕ, ∃ (v : Site (n + 1) → ℝ)
      (U : Matrix (Site (n + 1)) (Site (n + 1)) ℂ),
        simpleFrame M (Anderson2D.planeSquare (n + 1) ω 0) v U :=
    ae_all_iff.2 fun n =>
      (hmp n).quasiMeasurePreserving.ae (Anderson2D.ae_exists_simpleFrame hM)
  rw [liminf_congr (Eventually.of_forall hmean)]
  refine le_trans (lintegral_mono_ae ?_) (lintegral_liminf_le' fun n =>
    (hFm n).comp_aemeasurable (hmp n).measurable.aemeasurable)
  filter_upwards [hframe, Anderson2D.ae_simpleOn_univ hM] with ω h1 h2
  refine (transfer_sample h1 h2 hg hI).trans_eq (liminf_congr ?_)
  filter_upwards [transfer_pull ω B] with n hn
  have hmark : (fun (_ : ℝ) (ψ : Site (n + 1) → ℂ) => g ω (pullOn ψ)) = fun _ ψ =>
      g (torusPull 0 (Anderson2D.planeSquare (n + 1) ω 0)) (pullOn ψ) := by
    funext _ ψ
    exact hg.congr _ _ _ _ (fun x hx => (hn x hx).symm) fun _ _ => rfl
  simp only [hF, hmark]

set_option linter.unusedVariables false in
/-- A density bound of a local mark on all large tori, for all Borel subsets of an open set of
energies, passes to the plane, §6.1 [ext:5.1]. -/
theorem local_mark_le {M : ℝ} (hM : 0 < M) {G : Set ℝ} (hG : IsOpen G) {B : Finset Plane}
    {g : (Plane → ℝ) → (Plane → ℂ) → ℝ≥0∞} (hg : LocalMark B g) {w : ℝ → ℝ≥0∞} (hw : Measurable w)
    (hloc : ∀ K : Set ℝ, IsCompact K → K ⊆ G → ∫⁻ e in K, w e ≠ ∞) (l₀ : ℕ)
    (h : ∀ (l : ℕ) [NeZero l], l₀ ≤ l → ∀ J ⊆ G, MeasurableSet J →
      ∫⁻ V, torusSum M J (fun _ (ψ : Site l → ℂ) => g (torusPull 0 V) (pullOn ψ)) V ∂noiseLaw l ≤
        ∫⁻ e in J, w e) {J : Set ℝ} (hJG : J ⊆ G) (hJ : MeasurableSet J) :
    ∫⁻ ω, planeSum M J (fun _ ψ => g ω ψ) ω ∂planeLaw ≤ ∫⁻ e in J, w e := by
  obtain ⟨Λ, hΛ⟩ := exists_planeMark_measure hM (m := fun _ ω ψ => g ω ψ)
    (hg.meas.comp measurable_snd) fun _ ω ψ _ hc => transfer_phase hg ω ψ hc
  have hμ : ∀ A, MeasurableSet A → volume.withDensity w A = ∫⁻ e in A, w e := fun A hA =>
    withDensity_apply _ hA
  rw [← hΛ J hJ, ← hμ J hJ]
  refine measure_le_of_Ioo hG (fun K hK hKG => ?_) (fun a b _ hab => ?_) hJG hJ
  · rw [hμ K hK.measurableSet]
    exact hloc K hK hKG
  · rw [hΛ _ measurableSet_Ioo, hμ _ measurableSet_Ioo]
    refine (local_mark_le_liminf hM isOpen_Ioo hg).trans ?_
    refine liminf_le_of_le (by isBoundedDefault) fun c hc => ?_
    obtain ⟨n, hn, hn0⟩ := (hc.and (eventually_ge_atTop l₀)).exists
    exact hn.trans (h (n + 1) (hn0.trans n.le_succ) _
      (Set.Ioo_subset_Icc_self.trans hab) measurableSet_Ioo)

end AndersonEdge
