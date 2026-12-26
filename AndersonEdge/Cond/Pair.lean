module

public import AndersonEdge.Cond.Shells
public import AndersonEdge.Gap.Main
public import AndersonEdge.Heat.Count

/-!
# The local pair bound

(70.3) [disp:conditional:3] with the numerical exponent `P = 34`, on every torus of scaled side
`a = l h ≥ 20`, at both edges, for every parity and `|u| ≤ a / 4`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- The law of the field on the torus is a probability, (2.2) [eq:model]. -/
private theorem pairLocal_isProb (l : ℕ) [NeZero l] : IsProbabilityMeasure (noiseLaw l) := by
  unfold noiseLaw
  infer_instance

/-- The ranges of the gap, patch, count and weight bounds at `R = P = a = l h`,
§69.2 [ss:limit:2]. -/
private theorem pairLocal_range {h : ℝ} {l : ℕ} (hh : 0 < h) (h1 : h ≤ 1) (ha : 20 ≤ l * h) :
    GapRange h (l * h) (l * h) l :=
  ⟨hh, h1, ha, le_rfl, by linarith, by linarith⟩

/-- The matrix `K` of the field without the deterministic diagonal, §70.1 [ss:conditional:1]. -/
private theorem pairLocal_gapK {l : ℕ} [NeZero l] (sg h : ℝ) (U : Site l → ℝ) :
    gapK sg h 0 U = torusK sg h (invDisorder h) (shiftedEdge h - h ^ 2 * 0) U := by
  have hz : (Matrix.diagonal fun x : Site l => (((0 : Site l → ℝ) x : ℝ) : ℂ)) = 0 := by
    ext x y
    simp [Matrix.diagonal_apply]
  unfold gapK addDiag
  rw [hz, add_zero]

/-- Equal matrices have the same weight of the counts, §70.1 [ss:conditional:1]. -/
private theorem pairLocal_weight_congr {n : Type*} [Fintype n] [DecidableEq n]
    {K K' : Matrix n n ℂ} (h : K = K') (hK : K.IsHermitian) (hK' : K'.IsHermitian) :
    opWeight hK = opWeight hK' := by
  subst h
  rfl

/-- The weight of the matrix without the deterministic diagonal, §70.1 [ss:conditional:1]. -/
private theorem pairLocal_weight {l : ℕ} [NeZero l] (sg h : ℝ) (U : Site l → ℝ) :
    opWeight (gapK_isHermitian sg h 0 U) =
      opWeight (torusK_isHermitian sg h (invDisorder h) (shiftedEdge h - h ^ 2 * 0) U) :=
  pairLocal_weight_congr (pairLocal_gapK sg h U) _ _

/-- The field and the field minus its mean depend continuously on the sample,
§70.1 [ss:conditional:1]. -/
private theorem pairLocal_residual_continuous {l : ℕ} [NeZero l] (c : Bool) :
    Continuous (residual c : (Site l → ℝ) → Site l → ℝ) := by
  cases c
  · exact continuous_id
  · unfold residual
    simp only [Bool.cond_true]
    unfold centreOn
    fun_prop

/-- The weight of the matrix of the (centered) field is continuous in the field,
§70.1 [ss:conditional:1]. -/
private theorem pairLocal_weight_continuous {l : ℕ} [NeZero l] (sg h : ℝ) (c : Bool) :
    Continuous fun V : Site l → ℝ => opWeight (gapK_isHermitian sg h 0 (residual c V)) := by
  refine opWeight_continuous _ ?_
  have e : (fun V : Site l → ℝ => gapK sg h 0 (residual c V)) =
      fun V => torusK sg h (invDisorder h) (shiftedEdge h - h ^ 2 * 0) (residual c V) :=
    funext fun V => pairLocal_gapK sg h _
  have hK : Continuous fun V : Site l → ℝ =>
      torusK sg h (invDisorder h) (shiftedEdge h - h ^ 2 * 0) V := by
    unfold torusK torusH
    fun_prop
  rw [e]
  exact hK.comp (pairLocal_residual_continuous c)

/-- Cauchy-Schwarz for a weight on an event, as used on the failure event in
§70.1 [ss:conditional:1]. -/
private theorem pairLocal_cauchy_schwarz {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ≥0∞} (hX : AEMeasurable X P) {B : Set Ω} (hB : MeasurableSet B) :
    ∫⁻ ω, B.indicator X ω ∂P ≤ (∫⁻ ω, X ω ^ 2 ∂P) ^ (1 / 2 : ℝ) * P B ^ (1 / 2 : ℝ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq P (p := 2) (q := 2)
    (by rw [Real.holderConjugate_iff]; norm_num) hX (g := B.indicator 1)
    (measurable_one.indicator hB).aemeasurable
  have e1 : ∫⁻ ω, (X * B.indicator (1 : Ω → ℝ≥0∞)) ω ∂P = ∫⁻ ω, B.indicator X ω ∂P := by
    refine lintegral_congr fun ω => ?_
    by_cases hω : ω ∈ B <;> simp [hω]
  have e2 : ∫⁻ ω, B.indicator (1 : Ω → ℝ≥0∞) ω ^ (2 : ℝ) ∂P = P B := by
    rw [← lintegral_indicator_one hB]
    refine lintegral_congr fun ω => ?_
    by_cases hω : ω ∈ B <;> simp [hω]
  rw [e1, e2] at h
  simpa using h

/-- A sum over the eigenvalues in a larger set of energies is larger, (2.4) [eq:intensity]. -/
private theorem pairLocal_sum_mono {l : ℕ} [NeZero l] {M : ℝ} {J J' : Set ℝ} (h : J ⊆ J')
    (g : ℝ → (Site l → ℂ) → ℝ≥0∞) (ω : Site l → ℝ) : torusSum M J g ω ≤ torusSum M J' g ω :=
  tsum_le_tsum fun _ => iSup_mono fun _ => iSup_mono' fun hψ => ⟨⟨h hψ.1, hψ.2⟩, le_rfl⟩

/-- The pairs with a gap at most `w` in the centered spectrum up to `a / 4 + 2`,
§70.1 [ss:conditional:1]: the probability `C a²³ w` of a small gap together with the good event
times the square of the count `C a⁵`, and the failure event of order `a^{-56}` by Cauchy-Schwarz. -/
theorem pair_good : ∃ C : ℝ, 0 < C ∧ ∀ (h : ℝ) (l : ℕ) [NeZero l], 0 < h → h ≤ 1 → 20 ≤ l * h →
    ∀ sg, IsEdgeSign sg → ∀ w : ℝ, 0 < w → w ≤ 1 →
      ∫⁻ V, gapPairs (gapK_isHermitian sg h 0 (residual true V)) (l * h / 4 + 2) w ∂noiseLaw l ≤
        ENNReal.ofReal (C * ((l * h) ^ 33 * w + (l * h) ^ (-21 : ℝ))) := by
  classical
  obtain ⟨C₁, h1, hlin⟩ := gap_linear
  obtain ⟨C₂, h2, hprob⟩ := patchBound_prob 56
  obtain ⟨C₃, h3, hcount⟩ := specCount_patch
  obtain ⟨C₄, hmom⟩ := opWeight_moment
  set c₄ := max (C₄ 4) 1 with hc₄
  have hc₄' : 0 < c₄ := by positivity
  refine ⟨9 * C₃ ^ 2 * C₁ + √c₄ * √C₂, by positivity, ?_⟩
  intro h l _ hh hh1 ha sg hsg w hw hw1
  have := pairLocal_isProb l
  set a := l * h with haa
  have ha0 : 0 < a := by linarith
  have hR := pairLocal_range hh hh1 ha
  rw [← haa] at hR
  -- the failure event of the patch bound
  set B : Set (Site l → ℝ) := {V | ¬PatchBound h a (residual true V)} with hB
  have hBm : MeasurableSet B :=
    (((patchBound_isClosed hh a).preimage (pairLocal_residual_continuous true)).measurableSet).compl
  have hWc := pairLocal_weight_continuous (l := l) sg h true
  set X : (Site l → ℝ) → ℝ≥0∞ := fun V =>
    ENNReal.ofReal ((opWeight (gapK_isHermitian sg h 0 (residual true V)) * a) ^ 2) with hX
  have hXm : Measurable X := by
    have : Continuous fun V : Site l → ℝ =>
        (opWeight (gapK_isHermitian sg h 0 (residual true V)) * a) ^ 2 := by fun_prop
    exact ENNReal.measurable_ofReal.comp this.measurable
  -- the good event with a small gap
  set S : Set (Site l → ℝ) := {V | PatchBound h a (residual true V) ∧
    LowGap (gapK_isHermitian sg h 0 (residual true V)) a w} with hS
  set A := ENNReal.ofReal ((3 * C₃ * a ^ 5) ^ 2) with hA
  have hpt : ∀ V, gapPairs (gapK_isHermitian sg h 0 (residual true V)) (a / 4 + 2) w ≤
      S.indicator (fun _ => A) V + B.indicator X V := by
    intro V
    unfold gapPairs
    split_ifs with hg
    · have hg' : LowGap (gapK_isHermitian sg h 0 (residual true V)) a w := by
        obtain ⟨i, j, k1, k2, k3⟩ := hg
        exact ⟨i, j, k1, by linarith, k3⟩
      by_cases hb : PatchBound h a (residual true V)
      · have hVS : V ∈ S := ⟨hb, hg'⟩
        rw [Set.indicator_of_mem hVS]
        refine le_add_right ?_
        rw [hA, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        gcongr
        refine (hcount h a a l hR sg hsg 0 _ (fun x => by simpa using ha0.le) hb (a / 4 + 2)
          (by positivity)).trans ?_
        calc C₃ * a ^ 2 * a ^ 2 * (1 + (a / 4 + 2) + a) ≤ C₃ * a ^ 2 * a ^ 2 * (3 * a) := by
              gcongr
              linarith
          _ = 3 * C₃ * a ^ 5 := by ring
      · have hVB : V ∈ B := hb
        rw [Set.indicator_of_mem hVB]
        refine le_add_left ?_
        simp only [hX]
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hW1 := (opWeight_spec (gapK_isHermitian sg h 0 (residual true V))).1
        gcongr
        refine ((opWeight_spec (gapK_isHermitian sg h 0 (residual true V))).2.1 (a / 4 + 2)
          (by positivity)).trans ?_
        gcongr
        linarith
    · exact zero_le
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_right _ (hXm.indicator hBm)]
  have k1 : ∫⁻ V, S.indicator (fun _ => A) V ∂noiseLaw l ≤
      ENNReal.ofReal (9 * C₃ ^ 2 * C₁ * (a ^ 33 * w)) := by
    refine (lintegral_indicator_const_le _ _).trans ?_
    refine (mul_le_mul_right (hlin h a a l hR sg hsg true 0 (fun x => by simpa using ha0.le) w hw
      hw1) A).trans ?_
    rw [hA, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  have k2 : ∫⁻ V, X V ^ 2 ∂noiseLaw l ≤ ENNReal.ofReal (c₄ * a ^ 12) := by
    have e : ∀ V, X V ^ 2 = ENNReal.ofReal (a ^ 4) * ENNReal.ofReal (opWeight
        (torusK_isHermitian sg h (invDisorder h) (shiftedEdge h - h ^ 2 * 0)
          (residual true V)) ^ 4) := by
      intro V
      have hW1 := (opWeight_spec (gapK_isHermitian sg h 0 (residual true V))).1
      simp only [hX]
      rw [← pairLocal_weight sg h (residual true V), ← ENNReal.ofReal_pow (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      exact congrArg ENNReal.ofReal (by ring)
    rw [lintegral_congr e, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right (hmom h a l hR sg hsg true 4) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc a ^ 4 * (C₄ 4 * a ^ (2 * 4)) = C₄ 4 * a ^ 12 := by ring
      _ ≤ c₄ * a ^ 12 := by
          gcongr
          exact le_max_left _ _
  have k3 : ∫⁻ V, B.indicator X V ∂noiseLaw l ≤
      ENNReal.ofReal (√c₄ * √C₂ * a ^ (-21 : ℝ)) := by
    refine (pairLocal_cauchy_schwarz hXm.aemeasurable hBm).trans ?_
    calc _ ≤ ENNReal.ofReal (c₄ * a ^ 12) ^ (1 / 2 : ℝ) *
          ENNReal.ofReal (C₂ * a ^ (-56 : ℝ)) ^ (1 / 2 : ℝ) := by
          gcongr
          exact hprob h a a l hR true
      _ = ENNReal.ofReal ((c₄ * a ^ 12) ^ (1 / 2 : ℝ) * (C₂ * a ^ (-56 : ℝ)) ^ (1 / 2 : ℝ)) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
            ENNReal.ofReal_mul (by positivity)]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have q1 : (a ^ 12) ^ (1 / 2 : ℝ) = a ^ (6 : ℝ) := by
            rw [← Real.rpow_natCast a 12, ← Real.rpow_mul ha0.le]
            norm_num
          have q2 : (a ^ (-56 : ℝ)) ^ (1 / 2 : ℝ) = a ^ (-28 : ℝ) := by
            rw [← Real.rpow_mul ha0.le]
            norm_num
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity), q1, q2, ← Real.sqrt_eq_rpow,
            ← Real.sqrt_eq_rpow]
          calc _ = √c₄ * √C₂ * a ^ (-22 : ℝ) := by
                rw [mul_mul_mul_comm, ← Real.rpow_add ha0]
                norm_num
            _ ≤ _ := by
                gcongr
                · linarith
                · norm_num
  refine (add_le_add k1 k3).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have p1 : 0 ≤ a ^ 33 * w := by positivity
  have p2 : 0 ≤ a ^ (-21 : ℝ) := by positivity
  have p3 : 0 ≤ √c₄ * √C₂ := by positivity
  have p4 : 0 ≤ 9 * C₃ ^ 2 * C₁ := by positivity
  nlinarith [mul_nonneg p3 p1, mul_nonneg p4 p2]

/-- "For `w ≥ 1` this follows from the polynomial count moments", §70.1 [ss:conditional:1]: the pair
mean of any set of levels up to `a / 4 + 1` is at most `C a⁶`. -/
theorem pair_long : ∃ C : ℝ, 0 < C ∧ ∀ (h : ℝ) (l : ℕ) [NeZero l], 0 < h → h ≤ 1 →
    20 ≤ l * h → ∀ sg, IsEdgeSign sg → ∀ I ⊆ Set.Iic (l * h / 4 + 1), MeasurableSet I →
      pairMean (noiseLaw l) (torusSum (invDisorder h) (branchSet sg h I) fun _ _ => 1) ≤
        ENNReal.ofReal (C * (l * h) ^ 6) := by
  obtain ⟨C, hC⟩ := torusSum_moment
  refine ⟨max (C 2) 1, by positivity, ?_⟩
  intro h l _ hh hh1 ha sg hsg I hI _
  set a := l * h with haa
  have ha0 : 0 < a := by linarith
  have hl : 2 * formLen h ≤ l := by
    have h1 : (formLen h : ℝ) ≤ 1 / h + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : 1 ≤ 1 / h := by
      rw [le_div_iff₀ hh]
      linarith
    have h3 : (20 : ℝ) / h ≤ l := by
      rw [div_le_iff₀ hh]
      exact ha
    have h4 : (20 : ℝ) / h = 20 * (1 / h) := by ring
    have : (2 * formLen h : ℝ) ≤ l := by linarith
    exact_mod_cast this
  have h0 := hC sg h hsg hh hh1 l hl (a / 4 + 1) (by positivity) 2
  have hsub : branchSet sg h I ⊆ {E | edgeCoord sg h E ≤ a / 4 + 1} := by
    intro E hE
    rw [mem_branchSet_iff hsg hh] at hE
    exact hI hE
  unfold pairMean
  refine le_trans (lintegral_mono fun ω => ?_) (h0.trans (ENNReal.ofReal_le_ofReal ?_))
  · refine (mul_le_mul' le_rfl tsub_le_self).trans ?_
    rw [← sq]
    exact pow_le_pow_left' (pairLocal_sum_mono hsub _ ω) 2
  · calc C 2 * ((1 + (a / 4 + 1)) * a ^ 2) ^ 2 ≤ max (C 2) 1 * ((1 + (a / 4 + 1)) * a ^ 2) ^ 2 := by
          gcongr
          exact le_max_left _ _
      _ ≤ max (C 2) 1 * (a * a ^ 2) ^ 2 := by
          gcongr
          linarith
      _ = _ := by ring

/-- **The local pair bound (70.3) [disp:conditional:3]**, `E n (n - 1) ≤ C (a^P w² + a⁻²⁰ w)` with
`P = 34` and `a = l h ≥ 20`, for the count `n` of the states in a Borel subset `I` of the interval
of length `w ≤ 2` and center `u`, `|u| ≤ a / 4`. The constant comes before the mesh, the period, the
sign and the window. -/
theorem pair_bound : ∃ C : ℝ, 0 < C ∧ ∀ (h : ℝ) (l : ℕ) [NeZero l], 0 < h → h ≤ 1 → 20 ≤ l * h →
    ∀ sg, IsEdgeSign sg → ∀ u w : ℝ, |u| ≤ l * h / 4 → 0 < w → w ≤ 2 →
      ∀ I ⊆ Set.Icc (u - w / 2) (u + w / 2), MeasurableSet I →
        pairMean (noiseLaw l) (torusSum (invDisorder h) (branchSet sg h I) fun _ _ => 1) ≤
          ENNReal.ofReal (C * ((l * h) ^ 34 * w ^ 2 + (l * h) ^ (-20 : ℝ) * w)) := by
  obtain ⟨C₁, h1, hshell⟩ := shellPairs_le.{0}
  obtain ⟨C₂, h2, hgood⟩ := pair_good
  obtain ⟨C₃, h3, hlong⟩ := pair_long
  obtain ⟨C₄, hmom⟩ := opWeight_moment
  set c₄ := max (C₄ 2) 1 with hc₄
  have hc₄' : 0 < c₄ := by positivity
  refine ⟨C₂ + C₁ * c₄ + C₃, by positivity, ?_⟩
  intro h l _ hh hh1 ha sg hsg u w hu hw hw2 I hI hIm
  set a := l * h with haa
  have ha0 : 0 < a := by linarith
  have hu' := abs_le.1 hu
  rcases le_or_gt 1 w with hw1 | hw1
  · -- windows of length at least one: the count moments
    refine (hlong h l hh hh1 ha sg hsg I (fun x hx => ?_) hIm).trans
      (ENNReal.ofReal_le_ofReal ?_)
    · have := (hI hx).2
      simp only [Set.mem_Iic]
      linarith
    · have e1 : a ^ 6 ≤ a ^ 34 * w ^ 2 := by
        calc a ^ 6 = a ^ 6 * 1 := (mul_one _).symm
          _ ≤ a ^ 34 * w ^ 2 := by
              gcongr
              · linarith
              · norm_num
              · nlinarith
      have e2 : 0 ≤ a ^ (-20 : ℝ) * w := by positivity
      calc C₃ * a ^ 6 ≤ C₃ * (a ^ 34 * w ^ 2 + a ^ (-20 : ℝ) * w) := by
            gcongr
            linarith
        _ ≤ _ := by
            gcongr
            nlinarith [mul_pos h1 hc₄']
  · -- windows shorter than one: the global scalar
    have hR := pairLocal_range hh hh1 ha
    rw [← haa] at hR
    refine (pairMean_split hsg hh hIm).trans ?_
    have hWc := pairLocal_weight_continuous (l := l) sg h true
    set Y : (Site l → ℝ) → ℝ≥0∞ := fun V => ENNReal.ofReal
      (C₁ * opWeight (gapK_isHermitian sg h 0 (residual true V)) ^ 2 * a ^ (-26 : ℝ)) with hY
    have hYm : Measurable Y := by
      have : Continuous fun V : Site l → ℝ =>
          C₁ * opWeight (gapK_isHermitian sg h 0 (residual true V)) ^ 2 * a ^ (-26 : ℝ) := by
        fun_prop
      exact ENNReal.measurable_ofReal.comp this.measurable
    have hpt : ∀ V, ∫⁻ g, (levelPairs (gapK_isHermitian sg h 0 (residual true V))
        {x | x - g / (l * h) ∈ I} : ℝ≥0∞) ∂gaussianReal 0 1 ≤ ENNReal.ofReal (a * w) *
          (gapPairs (gapK_isHermitian sg h 0 (residual true V)) (a / 4 + 2) w + Y V) := by
      intro V
      have hT : a / 4 + 2 = a / 4 + 1 + 1 := by ring
      refine (shell_pairs (gapK_isHermitian sg h 0 (residual true V)) (T := a / 4 + 1) ha0 hw.le
        (by linarith) hI).trans ?_
      rw [hT]
      gcongr
      exact hshell _ ha (by positivity) (by linarith)
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right _ hYm]
    have k2 : ∫⁻ V, Y V ∂noiseLaw l ≤ ENNReal.ofReal (C₁ * c₄ * a ^ (-21 : ℝ)) := by
      have e : ∀ V, Y V = ENNReal.ofReal (C₁ * a ^ (-26 : ℝ)) * ENNReal.ofReal (opWeight
          (torusK_isHermitian sg h (invDisorder h) (shiftedEdge h - h ^ 2 * 0)
            (residual true V)) ^ 2) := by
        intro V
        simp only [hY]
        rw [← pairLocal_weight sg h (residual true V), ← ENNReal.ofReal_mul (by positivity)]
        exact congrArg ENNReal.ofReal (by ring)
      rw [lintegral_congr e, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (mul_le_mul_right (hmom h a l hR sg hsg true 2) _).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have e4 : a ^ (-26 : ℝ) * a ^ 4 ≤ a ^ (-21 : ℝ) := by
        rw [← Real.rpow_natCast a 4, ← Real.rpow_add ha0]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      calc C₁ * a ^ (-26 : ℝ) * (C₄ 2 * a ^ (2 * 2)) = C₁ * C₄ 2 * (a ^ (-26 : ℝ) * a ^ 4) := by
            ring
        _ ≤ C₁ * c₄ * (a ^ (-26 : ℝ) * a ^ 4) := by
            gcongr
            exact le_max_left _ _
        _ ≤ _ := by gcongr
    refine (mul_le_mul_right (add_le_add (hgood h l hh hh1 ha sg hsg w hw hw1.le) k2) _).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e5 : a * a ^ (-21 : ℝ) = a ^ (-20 : ℝ) := by
      nth_rewrite 1 [← Real.rpow_one a]
      rw [← Real.rpow_add ha0]
      norm_num
    have p1 : 0 ≤ a ^ 34 * w ^ 2 := by positivity
    have p2 : 0 ≤ a ^ (-20 : ℝ) * w := by positivity
    calc a * w * (C₂ * (a ^ 33 * w + a ^ (-21 : ℝ)) + C₁ * c₄ * a ^ (-21 : ℝ))
        = C₂ * (a ^ 34 * w ^ 2 + (a * a ^ (-21 : ℝ)) * w) +
          C₁ * c₄ * ((a * a ^ (-21 : ℝ)) * w) := by ring
      _ ≤ _ := by
          rw [e5]
          have q : 0 < C₁ * c₄ := by positivity
          nlinarith [mul_nonneg q.le p1, mul_nonneg h3.le p1, mul_nonneg h3.le p2]

end AndersonEdge
