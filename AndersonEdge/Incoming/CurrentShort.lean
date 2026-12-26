module

public import AndersonEdge.Current.EdgeStopped
public import AndersonEdge.Incoming.AbsorbEvent
public import AndersonEdge.Incoming.Compress

/-!
# The second moment of the current on the auxiliary square

(53.3) [eq:G108].
-/

@[expose] public section

open MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Native Anderson2D.Sampling

noncomputable section

namespace AndersonEdge.Incoming

/-- The correction is at most one, and the strengths lie in `[0, 1]`. -/
private theorem currentShort_markOK_bdd {L : ℕ} [NeZero L] {h P : ℝ} (hh1 : h ≤ 1) (hP : 0 ≤ P)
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

/-- The time at a node is the time of the grid. -/
private theorem currentShort_time {n : ℕ} (g : GridNodes n) (k : Fin (n + 1)) :
    gridTime g k = g.time k := by
  unfold gridTime
  exact congrArg g.time (Fin.ext (min_eq_left (Nat.lt_succ_iff.1 k.isLt)))

/-- The native field at a node is measurable. -/
private theorem currentShort_gridZ_meas {L n : ℕ} (g : GridNodes n) (γ : ℝ) (k : ℕ) :
    Measurable fun ω : GridSpace (Site L) n (fun _ => Site L → ℝ) => ctGridZ g γ ω k := by
  refine Measurable.of_eval fun x => ?_
  simp only [ctGridZ]
  refine Finset.measurable_sum _ fun m _ => measurable_const.mul ?_
  unfold drawAt
  split_ifs with hm
  · exact (measurable_pi_apply x).comp ((measurable_pi_apply _).comp
      (measurable_fst.comp measurable_snd))
  · exact measurable_const

/-- The potential and the strengths of the history are measurable. -/
private theorem currentShort_hist_meas {L n : ℕ} [NeZero L] (γ : ℝ) (g : GridNodes n)
    (k₀ k₁ : Fin (n + 1))
    {Φ : (Site L → ℝ) × (Site L → ℝ) → (Site L → ℝ) × (Site L → ℝ)} (hΦ : Measurable Φ) (k : ℕ) :
    Measurable fun ω : GridSpace (Site L) n (fun _ => Site L → ℝ) =>
      (ctHistPot 1 γ g k₀ k₁ Φ ω k, ctHistStr 1 γ g k₀ k₁ Φ ω) := by
  have hs : ∀ j : Fin (n + 1), Measurable fun ω : GridSpace (Site L) n (fun _ => Site L → ℝ) =>
      ω.1 j := fun j => (measurable_pi_apply j).comp measurable_fst
  have hVi : Measurable (ctHistVi (L := L) 1 γ g k₀ k₁) := by
    have h1 := (hs k₀).add
      (((currentShort_gridZ_meas (L := L) g γ k₁).sub
        (currentShort_gridZ_meas g γ k₀)).const_smul ((1 : ℝ)⁻¹))
    exact h1
  have hP : Measurable fun ω : GridSpace (Site L) n (fun _ => Site L → ℝ) =>
      Φ (ctHistVi 1 γ g k₀ k₁ ω, ω.1 k₁) := hΦ.comp (hVi.prodMk (hs k₁))
  have h1 := ((hVi.add hP.fst).add
    (((currentShort_gridZ_meas (L := L) g γ k).sub
      (currentShort_gridZ_meas g γ k₁)).const_smul ((1 : ℝ)⁻¹))).prodMk hP.snd
  exact h1

/-- The second moment of the point compression is integrable. -/
private theorem currentShort_allFull_int {L n : ℕ} [NeZero L] {E δ η γ : ℝ} (hδ : 0 < δ)
    (hη : 0 ≤ η) (g : GridNodes n) (k₀ k₁ : Fin (n + 1))
    {Φ : (Site L → ℝ) × (Site L → ℝ) → (Site L → ℝ) × (Site L → ℝ)} (hΦ : Measurable Φ)
    (h0 : ∀ w x, 0 ≤ (Φ w).2 x) (P : ∀ _ : Fin (n + 1), Measure (Site L → ℝ))
    [∀ k, IsProbabilityMeasure (P k)] (k : ℕ) :
    Integrable (fun ω => ∑ x, ∑ y, (Anderson2D.torusDist x y : ℝ) ^ 2 *
      ‖ctScat (torusHam L (ctHistPot 1 γ g k₀ k₁ Φ ω k))
        (ctHistStr 1 γ g k₀ k₁ Φ ω) E δ η y x‖ ^ 2) (gridMeasure P) := by
  have : IsProbabilityMeasure (gridMeasure (ι := Site L) P) := by
    unfold gridMeasure stdGauss; infer_instance
  have hQ := currentShort_hist_meas γ g k₀ k₁ hΦ k
  have h1 := (ctRoot_aemeas E δ η hδ hη ((gridMeasure P).map fun ω =>
    (ctHistPot 1 γ g k₀ k₁ Φ ω k, ctHistStr 1 γ g k₀ k₁ Φ ω)) (by
      have hms : MeasurableSet {w : (Site L → ℝ) × (Site L → ℝ) | ∃ x, w.2 x < 0} := by
        have : {w : (Site L → ℝ) × (Site L → ℝ) | ∃ x, w.2 x < 0} = ⋃ x, {w | w.2 x < 0} := by
          ext; simp
        rw [this]
        exact MeasurableSet.iUnion fun x => measurableSet_lt
          ((measurable_pi_apply x).comp measurable_snd) measurable_const
      rw [Measure.map_apply hQ hms]
      convert measure_empty (μ := gridMeasure P)
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_exists, not_lt]
      exact h0 _)).2
  have h2 := h1.comp_measurable hQ
  have h3 : ∀ x y, AEStronglyMeasurable (fun ω => ctScat (torusHam L (ctHistPot 1 γ g k₀ k₁ Φ ω k))
      (ctHistStr 1 γ g k₀ k₁ Φ ω) E δ η x y) (gridMeasure P) := fun x y =>
    (show Continuous fun A : Matrix (Site L) (Site L) ℂ => A x y from
      (continuous_apply y).comp (continuous_apply x)).comp_aestronglyMeasurable h2
  refine integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ =>
    Integrable.const_mul ?_ _
  refine Integrable.of_bound ((h3 y x).norm.pow 2) 9 (ae_of_all _ fun ω => ?_)
  have h0' : ∀ x, 0 ≤ ctHistStr 1 γ g k₀ k₁ Φ ω x := fun x => h0 _ x
  have h4 := ctScat_row_le (combesThomas_torusHam_symm (ctHistPot 1 γ g k₀ k₁ Φ ω k)) h0' E hδ hη y
  have h5 : ‖(ctScat (torusHam L (ctHistPot 1 γ g k₀ k₁ Φ ω k)) (ctHistStr 1 γ g k₀ k₁ Φ ω) E δ η -
      1) y x‖ ^ 2 ≤ 4 := by
    refine (Finset.single_le_sum (f := fun x => ‖(ctScat (torusHam L (ctHistPot 1 γ g k₀ k₁ Φ ω k))
      (ctHistStr 1 γ g k₀ k₁ Φ ω) E δ η - 1) y x‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ x)).trans (h4.trans ?_)
    split_ifs <;> norm_num
  have h6 : ‖(1 : Matrix (Site L) (Site L) ℂ) y x‖ ≤ 1 := by
    rw [Matrix.one_apply]; split_ifs <;> simp
  rw [Real.norm_of_nonneg (by positivity)]
  set S := ctScat (torusHam L (ctHistPot 1 γ g k₀ k₁ Φ ω k)) (ctHistStr 1 γ g k₀ k₁ Φ ω) E δ η
  have h7 : ‖S y x‖ ≤ ‖(S - 1) y x‖ + ‖(1 : Matrix (Site L) (Site L) ℂ) y x‖ := by
    have := norm_add_le ((S - 1) y x) ((1 : Matrix (Site L) (Site L) ℂ) y x)
    rwa [Matrix.sub_apply, sub_add_cancel] at this
  have h8 : ‖(S - 1) y x‖ ≤ 2 := by nlinarith [norm_nonneg ((S - 1) y x)]
  nlinarith [norm_nonneg (S y x)]

/-- (53.3) [eq:G108]: on an event of probability at least `1 − e^{−16T}` the second moment of the
point compression `S_f` at the absorbing point is at most `Cu` per site, for every map of the marks
with the bounds of §53.1. The constant `C` precedes the envelope, the size, the energy and the
marks. The envelope bounds the field and `1/y` at the last node. -/
theorem current_short (hE : EdgeListsStmt) : ∃ d₀ C : ℝ, 0 < d₀ ∧ 0 < C ∧
    ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ 1 → ∃ ε : ℝ, 0 < ε ∧
    ∀ (L : ℕ) [NeZero L] (u M dd h : ℝ), NatScale ε L u h (4 - dd) (upT u) →
      EdgeGrid u (upT u) M dd h → dd ≤ d₀ →
    ∀ Φ : (Site L → ℝ) × (Site L → ℝ) → (Site L → ℝ) × (Site L → ℝ), MarkOK h (upT u / 32) Φ →
    ∃ (n : ℕ) (g : GridNodes n) (k₀ k₁ : Fin (n + 1))
      (P : ∀ _ : Fin (n + 1), Measure (Site L → ℝ)) (_ : ∀ k, IsProbabilityMeasure (P k))
      (𝒢 : Set (GridSpace (Site L) n fun _ => Site L → ℝ)),
      EnergyGrid u h g P k₀ k₁ ∧ MeasurableSet 𝒢 ∧
      gridMeasure P 𝒢ᶜ ≤ ENNReal.ofReal (Real.exp (-(16 * upT u))) ∧
      (∀ ω ∈ 𝒢, ∀ x, 0 < (ctNode 1 (4 - dd) (regEps u) (1 / u) g k₀ k₁ Φ ω n).y x ∧
        ‖(ctNode 1 (4 - dd) (regEps u) (1 / u) g k₀ k₁ Φ ω n).ν x‖ +
          1 / (ctNode 1 (4 - dd) (regEps u) (1 / u) g k₀ k₁ Φ ω n).y x ≤
            Real.exp (2 * (ε₀ * upT u))) ∧
      ∫ ω in 𝒢, ∑ x, ∑ y, (Anderson2D.torusDist x y : ℝ) ^ 2 *
        ‖ctScat (torusHam L (ctHistPot 1 (1 / u) g k₀ k₁ Φ ω n))
          (ctHistStr 1 (1 / u) g k₀ k₁ Φ ω) (4 - dd) (regEps u)
          (remVar (1 / u) (gridTime g n)) y x‖ ^ 2 ∂gridMeasure P ≤ C * (u * (L : ℝ) ^ 2) := by
  obtain ⟨d₀, C₀, Cn, Ci, hd₀, hC₀, hCn, hCi, H1⟩ := absorbing_event hE
  obtain ⟨C, u₀, hC, H2⟩ :=
    Current.edge_stopped (7 / 8) 522 542 C₀ Cn (1 / 2) 2 Ci (by norm_num)
    ⟨⟨261, by norm_num⟩, by norm_num, by norm_num⟩ (by norm_num) ⟨hC₀, hCn⟩ (by norm_num) hCi
  refine ⟨d₀, 128 * C, hd₀, by positivity, fun ε₀ hε₀ hε₀' => ?_⟩
  obtain ⟨ε, AF, hε, hAF, H1⟩ := H1 ε₀ hε₀ hε₀'
  set ε' := min ε (min 1 (max 3 u₀)⁻¹) with hε'
  have hε'0 : 0 < ε' := lt_min hε (lt_min one_pos (inv_pos.2 (by positivity)))
  refine ⟨ε', hε'0, ?_⟩
  intro L _ u M dd h hs hg hd Φ hΦ
  have hu3 : max 3 u₀ ≤ u := by
    refine le_trans ?_ hs.large
    rw [one_div, le_inv_comm₀ (by positivity) hε'0]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hu : 3 ≤ u := (le_max_left _ _).trans hu3
  have hu0 : 0 < u := by linarith
  have hT : 0 ≤ upT u := by unfold upT; positivity
  have hlog : 0 < Real.log u := Real.log_pos (by linarith)
  have hi : 0 ≤ markT u := div_nonneg hT hlog.le
  have hTu : upT u ≤ u := hs.clock.trans (mul_le_of_le_one_left hu0.le
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hh0 := hs.base.mesh
  have hb := currentShort_markOK_bdd hh0.2 (by positivity) hΦ
  have hside : u ^ 2 * Real.exp (upT u - 2 * Real.log h) ≤ (L : ℝ) ^ 2 := by
    have h1 : u ^ 2 ≤ Real.exp (2 * upT u) := by
      calc u ^ 2 = Real.exp (Real.log u) ^ 2 := by rw [Real.exp_log hu0]
        _ = Real.exp (2 * Real.log u) := by rw [← Real.exp_natCast_mul]; norm_num
        _ ≤ _ := Real.exp_le_exp.2 (by
          have := hs.log_small.trans (mul_le_of_le_one_left hT
            ((min_le_right _ _).trans (min_le_left _ _)))
          linarith)
    have h2 : Real.exp (2 * Real.log h) = h ^ 2 := by
      rw [show (2 : ℝ) * Real.log h = ((2 : ℕ) : ℝ) * Real.log h by norm_num, Real.exp_natCast_mul,
        Real.exp_log hh0.1]
    have h3 : Real.exp (4 * upT u) ^ 2 ≤ (h * L) ^ 2 := by gcongr; exact hs.side.1
    rw [Real.exp_sub, h2, ← mul_div_assoc, div_le_iff₀ (by positivity [hh0.1])]
    calc u ^ 2 * Real.exp (upT u) ≤ Real.exp (2 * upT u) * Real.exp (upT u) := by gcongr
      _ ≤ Real.exp (4 * upT u) ^ 2 := by
          rw [← Real.exp_add, ← Real.exp_natCast_mul]
          exact Real.exp_le_exp.2 (by push_cast; linarith)
      _ ≤ _ := h3
      _ = _ := by ring
  have hreg : 0 < regEps u := Real.exp_pos _
  choose N₀ H2 using fun c : Fin 4 => H2 L (4 - dd) (regEps u) u (Real.exp (2 * (ε₀ * upT u))) 0
    (0 - 2 * Real.log h) (markT u - 2 * Real.log h) (upT u - 2 * Real.log h) AF hreg (by linarith)
    ((le_max_right _ _).trans hu3) hAF (by linarith) hside Φ hΦ.meas hb (Measure.dirac 0)
    (ctChordCoord L c) (ctChordCoord_lip c)
  obtain ⟨n, g, k₀, k₁, Ng, x, P, hP, Gr, A, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    H1 L u M dd h (hs.mono hε'0 (min_le_left _ _) hT) hg hd Φ hΦ (∑ c, |N₀ c|)
  have hst := h1.start
  have hmk := h1.mark
  have hla := h1.last
  unfold physTime at hst hmk hla
  rw [currentShort_time] at hst hmk
  have hla' : g.time (Fin.last n) = gridTime g n := by
    rw [← currentShort_time, Fin.val_last]
  have h9 : ∀ c, ∫ ω in Current.edgeGood 1 (4 - dd) (regEps u) (1 / u) g k₀ k₁ Φ A (7 / 8)
      (Real.exp (2 * (ε₀ * upT u))) C₀ Cn 542 Gr,
      ctEnergy (ctTwo 1 (regEps u) (ctHistStr 1 (1 / u) g k₀ k₁ Φ ω)
        (ctNode 1 (4 - dd) (regEps u) (1 / u) g k₀ k₁ Φ ω n)) (ctChordCoord L c)
          ∂(gridMeasure P) ≤ C * (u * (L : ℝ) ^ 2) := fun c =>
    H2 c n g k₀ k₁ Ng x P Gr A
      ⟨h2.1, h2.2.1, h2.2.2.1, ((le_abs_self _).trans (Finset.single_le_sum
        (f := fun c => |N₀ c|) (fun _ _ => abs_nonneg _) (Finset.mem_univ c))).trans h2.2.2.2.1,
        h2.2.2.2.2⟩ h1.lt (by linarith) (by linarith) (by rw [hla']; linarith) h1.seed h1.coin h3 h4
      (fun ω hω z => by rw [h5 ω hω]; simp) (fun ω hω => h6 ω hω _ (ctChordCoord_lip c)) h7
  have h10 := Current.scatter_of_stopped hreg hu0 g k₀ k₁ h1.lt Φ hΦ.meas
    (fun w x => (hb w x).2.1) P _ h9
  set S := Current.edgeGood 1 (4 - dd) (regEps u) (1 / u) g k₀ k₁ Φ A (7 / 8)
      (Real.exp (2 * (ε₀ * upT u))) C₀ Cn 542 Gr with hS
  have hsub : (toMeasurable (gridMeasure P) Sᶜ)ᶜ ⊆ S :=
    Set.compl_subset_comm.1 (subset_toMeasurable _ _)
  refine ⟨n, g, k₀, k₁, P, hP, (toMeasurable (gridMeasure P) Sᶜ)ᶜ, h1,
    (measurableSet_toMeasurable _ _).compl, ?_, ?_, ?_⟩
  · rw [compl_compl, measure_toMeasurable]; exact h8
  · intro ω hω x
    exact ((hsub hω).2 n (Nat.lt_succ_iff.1 k₁.isLt) le_rfl).2.1 x
  · refine le_trans (setIntegral_mono_set ?_ ?_ (Filter.Eventually.of_forall fun ω hω => hsub hω))
      (h10.trans (le_of_eq (by ring)))
    · have h11 := currentShort_allFull_int (E := 4 - dd) (γ := 1 / u) hreg
        (η := remVar (1 / u) (gridTime g n)) (by unfold remVar; positivity) g k₀ k₁ hΦ.meas
        (fun w x => (hb w x).2.1) P n
      exact h11.integrableOn
    · exact ae_of_all _ fun ω => Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by
        positivity

end AndersonEdge.Incoming
