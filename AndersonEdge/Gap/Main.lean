module

public import AndersonEdge.Gap.Average
public import AndersonEdge.Gap.Line

/-!
# The gap estimate

The gap fact of §69.2 [ss:limit:2] with a free error parameter `P ≥ R` and a deterministic diagonal,
in the form that is linear in the size of the gap, and its form for the states of the torus.
-/

@[expose] public section

open MeasureTheory
open ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-! ### The linear bound -/

private theorem gapMain_prob (l : ℕ) [NeZero l] : IsProbabilityMeasure (noiseLaw l) := by
  unfold noiseLaw; infer_instance

/-- Equal matrices have the same ordered eigenvalues. -/
private theorem gapMain_level_congr {n : Type*} [Fintype n] [DecidableEq n] {K K' : Matrix n n ℂ}
    (h : K = K') (hK : K.IsHermitian) (hK' : K'.IsHermitian) (i : ℕ) :
    level hK i = level hK' i := by
  subst h; rfl

/-- The powers of `P` in §69.2 [ss:limit:2], item 3: indices, side, blocks and one direction. -/
private theorem gapMain_rows {Cs Cb R P ε s : ℝ} (hCs : 0 < Cs) (hCb : 0 < Cb) (hR : 20 ≤ R)
    (hP : R ≤ P) (hε : 0 < ε) (hs0 : 0 ≤ s) (hs : s ≤ 4 * R) {N J i : ℝ} (hN0 : 0 ≤ N)
    (hN : N ≤ Cb * P ^ 8) (hJ : J ≤ 3 * Cs * P ^ 5) (hi0 : 0 ≤ i)
    (hi : i ≤ 3 * Cs * P ^ 5) :
    J * (s ^ 2 * (N * (16 * ε * (i * (300 * P ^ 3))))) ≤ 691200 * Cs ^ 2 * Cb * P ^ 23 * ε := by
  have hP0 : 0 < P := by linarith
  have hs' : s ^ 2 ≤ 16 * P ^ 2 := by nlinarith
  calc J * (s ^ 2 * (N * (16 * ε * (i * (300 * P ^ 3)))))
      ≤ (3 * Cs * P ^ 5) * ((16 * P ^ 2) * ((Cb * P ^ 8) *
          (16 * ε * ((3 * Cs * P ^ 5) * (300 * P ^ 3))))) := by gcongr
    _ = _ := by ring

/-- **The gap estimate, linear in the gap.** On the good event the probability of a gap at most `ε`
with lower end at most `R` is at most `C P²³ ε`, without an exceptional term, for the full and the
centred field, both signs of the bonds, and every deterministic real diagonal of norm at most `R`.
The end of §69.2 [ss:limit:2], item 3; used in this form at (70.3) [disp:conditional:3]. -/
theorem gap_linear : ∃ C : ℝ, 0 < C ∧ ∀ (h R P : ℝ) (l : ℕ) [NeZero l], GapRange h R P l →
    ∀ sg, IsEdgeSign sg → ∀ (c : Bool) (Z : Site l → ℝ), (∀ x, |Z x| ≤ R) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        noiseLaw l {V | PatchBound h P (residual c V) ∧
          LowGap (gapK_isHermitian sg h Z (residual c V)) R ε} ≤
            ENNReal.ofReal (C * P ^ 23 * ε) := by
  obtain ⟨Cb, hCb, hblocks⟩ := exists_blocks
  obtain ⟨Cs, hCs, hcount⟩ := specCount_patch
  refine ⟨691200 * Cs ^ 2 * Cb, by positivity, ?_⟩
  intro h R P l _ hR sg hsg c Z hZ ε hε hε1
  have := gapMain_prob l
  have hh := hR.h_pos
  have hR20 := hR.R_ge
  have hRP := hR.R_le
  have hP0 : 0 < P := by linarith
  have hl : (0 : ℝ) < l := by exact_mod_cast NeZero.pos l
  obtain ⟨𝓑, hB, hcard⟩ := hblocks h R P l hR
  set hK₀ : (scaledK sg h 0 (0 : Site l → ℝ)).IsHermitian := torusK_isHermitian _ _ _ _ _ with hK
  let W : (Site l → ℝ) → Site l → ℝ := fun U x => Z x - U x / h
  have hWc : Continuous W := by fun_prop
  have hlev : ∀ U i, level (gapK_isHermitian sg h Z U) i =
      level (addDiag_isHermitian hK₀ (W U)) i := fun U i =>
    gapMain_level_congr (gapK_eq sg hh Z U) _ _ i
  let a : Finset (Site l) → Site l → ℝ := fun B x => -(blockVec B x / h)
  set Y : ℝ := 3 * Cs * P ^ 5 with hY
  -- the cost of the block `B` at the index `i`
  let Φ : ℕ → Finset (Site l) → (Site l → ℝ) → ℝ≥0∞ := fun i B =>
    {U | gapAt hK₀ i (W U) ≤ ε}.indicator fun U => gapCost hK₀ i (a B) (W U)
  have hres : Continuous (residual c : (Site l → ℝ) → Site l → ℝ) :=
    (residual_add c 0 (e := 0) (by simp) 0).2
  have hΦm : ∀ i B, i + 1 < Fintype.card (Site l) → Measurable (Φ i B) := by
    intro i B hi
    obtain ⟨h1, h2⟩ := measurable_gapCost hK₀ hi (a B)
    refine (h2.comp hWc.measurable).indicator ?_
    have hg : Continuous (gapAt hK₀ i) :=
      ((h1 _ (by omega)).sub (continuous_const.mul (h1 _ (by omega)))).add (h1 _ (by omega))
    exact (isClosed_le (hg.comp hWc) continuous_const).measurableSet
  have hΦr : ∀ i B, i + 1 < Fintype.card (Site l) → Measurable fun V => Φ i B (residual c V) :=
    fun i B hi => (hΦm i B hi).comp hres.measurable
  -- one direction
  have hone : ∀ i, i + 1 < Fintype.card (Site l) → ∀ B ∈ 𝓑,
      ∫⁻ V, Φ i B (residual c V) ∂noiseLaw l ≤
        ENNReal.ofReal (16 * ε * ((i + 2 : ℕ) * (300 * P ^ 3))) := by
    intro i hi B hm
    obtain ⟨e1, e2, e3⟩ := blockVec_spec hR hB hm
    rw [noise_split_dir e1 (hΦr i B hi)]
    refine (lintegral_mono (g := fun _ => ENNReal.ofReal (16 * ε * ((i + 2 : ℕ) * (300 * P ^ 3))))
      fun V => ?_).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
    set κ := ∑ x, blockVec B x * V x
    have hW : ∀ t : ℝ, W (residual c (V + (t - κ) • blockVec B)) =
        W (residual c V - κ • blockVec B) + t • a B := by
      intro t
      rw [(residual_add c V e2 _).1]
      funext x
      simp only [W, a, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp; ring
    have h1 := lintegral_gapCost_le hK₀ hi (a B) (W (residual c V - κ • blockVec B))
      (α := 300 * P ^ 3) (fun x => by simpa only [a, abs_neg] using e3 x) hε
    refine le_trans (le_of_eq ?_) h1
    have hms : MeasurableSet {t : ℝ | gapAt hK₀ i (W (residual c V - κ • blockVec B) + t • a B) ≤
        ε} := by
      have q := measurable_gapCost hK₀ hi (a B)
      have hg : Continuous (gapAt hK₀ i) :=
        ((q.1 _ (by omega)).sub (continuous_const.mul (q.1 _ (by omega)))).add (q.1 _ (by omega))
      exact (isClosed_le (hg.comp (by fun_prop)) continuous_const).measurableSet
    rw [← lintegral_indicator hms]
    refine lintegral_congr fun t => ?_
    simp only [Φ, Set.indicator, Set.mem_ofPred_eq, hW]
  -- one index
  let E : ℕ → Set (Site l → ℝ) := fun i => {V | PatchBound h P (residual c V) ∧
    level (gapK_isHermitian sg h Z (residual c V)) (i + 1) ≤ R + 1 ∧
      gapAt hK₀ i (W (residual c V)) ≤ ε}
  have hE : ∀ i, i + 1 < Fintype.card (Site l) → ((i + 2 : ℕ) : ℝ) ≤ Y → noiseLaw l (E i) ≤
      ENNReal.ofReal ((l * h) ^ 2 * (𝓑.card * (16 * ε * (Y * (300 * P ^ 3))))) := by
    intro i hi hiY
    have hpt : ∀ V ∈ E i, (1 : ℝ≥0∞) ≤
        ENNReal.ofReal ((l * h) ^ 2) * ∑ B ∈ 𝓑, Φ i B (residual c V) := by
      intro V ⟨h1, h2, h3⟩
      set U := residual c V
      obtain ⟨f, g, hf, hg, hfg, ef, eg⟩ :=
        exists_real_pair (gapK_isHermitian sg h Z U) (gapK_im sg h Z U) hi
      have hle := level_mono (gapK_isHermitian sg h Z U) (Nat.le_succ i) hi
      have hs := block_signal hR hB hsg hZ h1 f g hf hg hfg (hle.trans h2) h2 ef eg
      rw [hlev, gapK_eq sg hh] at ef eg
      have hcost : ∀ B ∈ 𝓑, ENNReal.ofReal (pairSignal (a B) f g) ≤ Φ i B U := by
        intro B _
        have h4 : U ∈ {U | gapAt hK₀ i (W U) ≤ ε} := h3
        simp only [Φ, Set.indicator_of_mem h4]
        exact pairSignal_le_gapCost hK₀ hi (a B) (W U) f g hf hg hfg ef eg
      have hnn : ∀ B ∈ 𝓑, 0 ≤ pairSignal (a B) f g := fun B _ => by unfold pairSignal; positivity
      calc (1 : ℝ≥0∞) = ENNReal.ofReal ((l * h) ^ 2 * ((l * h) ^ 2)⁻¹) := by
            rw [mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one]
        _ ≤ ENNReal.ofReal ((l * h) ^ 2 * ∑ B ∈ 𝓑, pairSignal (a B) f g) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hs (by positivity))
        _ = ENNReal.ofReal ((l * h) ^ 2) * ∑ B ∈ 𝓑, ENNReal.ofReal (pairSignal (a B) f g) := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg hnn]
        _ ≤ _ := by gcongr with B hm; exact hcost B hm
    have hm : Measurable fun V => ENNReal.ofReal ((l * h) ^ 2) * ∑ B ∈ 𝓑, Φ i B (residual c V) :=
      (Finset.measurable_sum _ fun B _ => hΦr i B hi).const_mul _
    calc noiseLaw l (E i) ≤ noiseLaw l {V | 1 ≤ ENNReal.ofReal ((l * h) ^ 2) *
          ∑ B ∈ 𝓑, Φ i B (residual c V)} := measure_mono hpt
      _ ≤ ∫⁻ V, ENNReal.ofReal ((l * h) ^ 2) * ∑ B ∈ 𝓑, Φ i B (residual c V) ∂noiseLaw l := by
          have := mul_meas_ge_le_lintegral hm (μ := noiseLaw l) 1
          rwa [one_mul] at this
      _ = ENNReal.ofReal ((l * h) ^ 2) * ∑ B ∈ 𝓑, ∫⁻ V, Φ i B (residual c V) ∂noiseLaw l := by
          rw [lintegral_const_mul _ (Finset.measurable_sum _ fun B _ => hΦr i B hi),
            lintegral_finsetSum _ fun B _ => hΦr i B hi]
      _ ≤ ENNReal.ofReal ((l * h) ^ 2) *
            ∑ B ∈ 𝓑, ENNReal.ofReal (16 * ε * (Y * (300 * P ^ 3))) := by
          gcongr with B hm
          refine (hone i hi B hm).trans (ENNReal.ofReal_le_ofReal ?_)
          gcongr
      _ = _ := by
          have hY0 : 0 ≤ Y := by positivity
          rw [Finset.sum_const, nsmul_eq_mul,
            ENNReal.ofReal_mul (p := (l * h) ^ 2) (by positivity),
            ENNReal.ofReal_mul (p := (𝓑.card : ℝ)) (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  -- the union
  classical
  set J := ⌊Y⌋₊ with hJ
  have hY0 : 0 ≤ Y := by positivity
  let I := (Finset.range J).filter fun i => i + 1 < Fintype.card (Site l) ∧ ((i + 2 : ℕ) : ℝ) ≤ Y
  have hsub : {V | PatchBound h P (residual c V) ∧
      LowGap (gapK_isHermitian sg h Z (residual c V)) R ε} ⊆ ⋃ i ∈ I, E i := by
    intro V ⟨h1, h2⟩
    obtain ⟨i, hi, h3, h4⟩ := (lowGap_iff _ R hε.le).1 h2
    have h5 : level (gapK_isHermitian sg h Z (residual c V)) (i + 1) ≤ R + 1 := by
      unfold levelGap at h4; linarith
    have h6 := (level_le_iff _ hi (R + 1)).1 h5
    have h7 := hcount h R P l hR sg hsg Z _ hZ h1 (R + 1) (by linarith)
    have h8 : Cs * R ^ 2 * P ^ 2 * (1 + (R + 1) + R) ≤ Y := by
      calc Cs * R ^ 2 * P ^ 2 * (1 + (R + 1) + R) ≤ Cs * P ^ 2 * P ^ 2 * (3 * P) := by
            gcongr; linarith
        _ = Y := by rw [hY]; ring
    have h9 : ((i + 2 : ℕ) : ℝ) ≤ Y := by
      refine le_trans ?_ (h7.trans h8)
      exact_mod_cast h6
    refine Set.mem_biUnion (x := i) ?_ ⟨h1, h5, ?_⟩
    · refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, hi, h9⟩)
      have := Nat.le_floor h9
      omega
    · rw [gapAt_eq]
      unfold levelGap at h4 ⊢
      rwa [hlev, hlev] at h4
  calc noiseLaw l _ ≤ noiseLaw l (⋃ i ∈ I, E i) := measure_mono hsub
    _ ≤ ∑ i ∈ I, noiseLaw l (E i) := measure_biUnion_finset_le _ _
    _ ≤ ∑ i ∈ I, ENNReal.ofReal ((l * h) ^ 2 * (𝓑.card * (16 * ε * (Y * (300 * P ^ 3))))) :=
        Finset.sum_le_sum fun i hi => by
          obtain ⟨_, h1, h2⟩ := Finset.mem_filter.1 hi
          exact hE i h1 h2
    _ = ENNReal.ofReal (I.card * ((l * h) ^ 2 * (𝓑.card * (16 * ε * (Y * (300 * P ^ 3)))))) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hI : (I.card : ℝ) ≤ Y := by
          have : I.card ≤ J := (Finset.card_filter_le _ _).trans_eq (Finset.card_range J)
          exact (by exact_mod_cast this : (I.card : ℝ) ≤ J).trans (Nat.floor_le hY0)
        exact gapMain_rows hCs hCb hR20 hRP hε (by positivity) hR.side_le (Nat.cast_nonneg _) hcard
          hI hY0 le_rfl

/-! ### The gap fact -/

/-- **The gap fact of §69.2 [ss:limit:2]** with the free parameter `P ≥ R`: for every `D` there is
`a` such that all consecutive eigenvalues of `K + Z` with lower end at most `R` have distance more
than `P^{-a}`, outside probability `C P^{-D}`. With `P = e^{√R}` it is the statement of
§71.1 [ss:support:1]; `a` and `C` are chosen before `Z`. -/
theorem gap_fact (D : ℝ) : ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ (h R P : ℝ) (l : ℕ) [NeZero l],
    GapRange h R P l → ∀ sg, IsEdgeSign sg → ∀ (c : Bool) (Z : Site l → ℝ), (∀ x, |Z x| ≤ R) →
      noiseLaw l {V | LowGap (gapK_isHermitian sg h Z (residual c V)) R (P ^ (-a))} ≤
        ENNReal.ofReal (C * P ^ (-D)) := by
  obtain ⟨C₁, h1, hlin⟩ := gap_linear
  obtain ⟨C₂, h2, hprob⟩ := patchBound_prob D
  refine ⟨max D 0 + 23, C₂ + C₁, by positivity, by positivity, ?_⟩
  intro h R P l _ hR sg hsg c Z hZ
  have hP1 : 1 ≤ P := by linarith [hR.R_ge, hR.R_le]
  have hP0 : 0 < P := by linarith
  set ε := P ^ (-(max D 0 + 23)) with hε
  have hε0 : 0 < ε := Real.rpow_pos_of_pos hP0 _
  have hε1 : ε ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP1 (by linarith [le_max_right D 0])
  have hsub : {V | LowGap (gapK_isHermitian sg h Z (residual c V)) R ε} ⊆
      {V | ¬PatchBound h P (residual c V)} ∪ {V | PatchBound h P (residual c V) ∧
        LowGap (gapK_isHermitian sg h Z (residual c V)) R ε} := by
    intro V hV
    by_cases hb : PatchBound h P (residual c V)
    · exact Or.inr ⟨hb, hV⟩
    · exact Or.inl hb
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add (hprob h R P l hR c) (hlin h R P l hR sg hsg c Z hZ ε hε0 hε1)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : P ^ 23 * ε = P ^ (-max D 0) := by
    rw [hε, ← Real.rpow_natCast, ← Real.rpow_add hP0]
    exact congrArg (fun z : ℝ => P ^ z) (by push_cast; ring)
  have e2 : P ^ (-max D 0) ≤ P ^ (-D) :=
    Real.rpow_le_rpow_of_exponent_le hP1 (by linarith [le_max_left D 0])
  rw [mul_assoc C₁, e, add_mul]
  gcongr

end AndersonEdge
