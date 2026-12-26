module

public import AndersonEdge.Cond.Lost
public import AndersonEdge.Cuts.Sign
public import AndersonEdge.Heat.Count

/-!
# The torus against independent squares

The comparison of §70.2 [ss:conditional:2] in the mean: the count `N` and the sums of the curve
tests on the torus of scaled side `s` against the same sums over the periodized squares of scaled
side `r ~ s^β`, with an error `C s^{-20 d} μ`, `d = β / 100`, (70.5) [disp:conditional:5].
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- The sum over the states of all periodized squares, `N' = ∑ n_i` for the mark one,
§70.2 [ss:conditional:2]. -/
def cellSum (m : ℕ) [NeZero m] (M : ℝ) (J : Set ℝ) (g : ℝ → (Site m → ℂ) → ℝ≥0∞)
    (ω : Site l → ℝ) : ℝ≥0∞ :=
  ∑ c : CellIndex l m, torusSum M J g (cellNoise m ω c)

/-! ### Sums over the squares -/

/-- Each square reads the noise law of its own torus, §70.2 [ss:conditional:2]. -/
private theorem compare_square {m : ℕ} [NeZero m] (c : CellIndex l m) :
    MeasurePreserving (fun ω : Site l → ℝ => cellNoise m ω c) (noiseLaw l) (noiseLaw m) := by
  have : IsProbabilityMeasure (noiseLaw m) := by unfold noiseLaw; infer_instance
  exact (measurePreserving_eval (fun _ : CellIndex l m => noiseLaw m) c).comp cellNoise_law

/-- There are `⌊l / m⌋²` squares, §70.2 [ss:conditional:2]. -/
private theorem compare_card (l m : ℕ) : Fintype.card (CellIndex l m) = (l / m) ^ 2 := by
  simp [CellIndex, sq]

/-- The mean of a sum over the squares of one function of the noise of a square,
§70.2 [ss:conditional:2]. -/
private theorem compare_cells {m : ℕ} [NeZero m] {f : (Site m → ℝ) → ℝ≥0∞}
    (hf : AEMeasurable f (noiseLaw m)) :
    AEMeasurable (fun ω : Site l → ℝ => ∑ c, f (cellNoise m ω c)) (noiseLaw l) ∧
      ∫⁻ ω : Site l → ℝ, ∑ c, f (cellNoise m ω c) ∂noiseLaw l =
        ((l / m : ℕ) : ℝ≥0∞) ^ 2 * ∫⁻ ω, f ω ∂noiseLaw m := by
  have h1 : ∀ c : CellIndex l m, AEMeasurable (fun ω : Site l → ℝ => f (cellNoise m ω c))
      (noiseLaw l) := fun c =>
    AEMeasurable.comp_quasiMeasurePreserving hf (compare_square c).quasiMeasurePreserving
  refine ⟨Finset.aemeasurable_fun_sum _ fun c _ => h1 c, ?_⟩
  rw [lintegral_finsetSum' _ fun c _ => h1 c]
  have h2 : ∀ c : CellIndex l m, ∫⁻ ω : Site l → ℝ, f (cellNoise m ω c) ∂noiseLaw l =
      ∫⁻ ω, f ω ∂noiseLaw m := fun c => by
    have h3 := compare_square c (l := l)
    conv_rhs => rw [← h3.map_eq]
    rw [lintegral_map' (by rw [h3.map_eq]; exact hf) h3.aemeasurable]
  rw [Finset.sum_congr rfl fun c _ => h2 c, Finset.sum_const, Finset.card_univ, compare_card,
    nsmul_eq_mul, Nat.cast_pow]

/-! ### The exponents -/

/-- **The errors of §70.2 [ss:conditional:2] as powers of `s`**, for `w > s⁻⁴⁴`, `d = β / 100`,
`H ≥ 75` and `D ≥ 4 H + 12`, against `s^{-20 d}` times the lower bound `s^{2 - d} w` of the mean:
the curves of matched pairs, the end collars, the states without a center, the strips, the collars
of the squares on the torus and on the squares, and the failure of the good event. -/
theorem compare_rows {s β H D w : ℝ} (hs : 1 ≤ s) (hβ : 0 < β) (hβ' : β < 1 / 152) (hH : 75 ≤ H)
    (hD : 4 * H + 12 ≤ D) (hw : s ^ (-44 : ℝ) < w) :
    s ^ (-H) * (s ^ (2 + β / 100) * w) ≤ s ^ (-(20 * (β / 100))) * (s ^ (2 - β / 100) * w) ∧
      s ^ (-H) * s ^ (2 + β / 100) ≤ s ^ (-(20 * (β / 100))) * (s ^ (2 - β / 100) * w) ∧
      (s ^ (-(2 * H + 4)))⁻¹ ^ 2 * s ^ 4 * s ^ (-D) * w ≤
        s ^ (-(20 * (β / 100))) * (s ^ (2 - β / 100) * w) ∧
      s ^ (β - 1) ≤ s ^ (-(20 * (β / 100))) ∧ s ^ (-(β / 2)) ≤ s ^ (-(20 * (β / 100))) ∧
      s ^ (-(β / 2)) * (s ^ (2 + β / 100) * w) ≤
        s ^ (-(20 * (β / 100))) * (s ^ (2 - β / 100) * w) ∧
      s ^ (-54 : ℝ) ≤ s ^ (-(20 * (β / 100))) * (s ^ (2 - β / 100) * w) := by
  have hs0 : 0 < s := by linarith
  have hw0 : 0 < w := (Real.rpow_pos_of_pos hs0 _).trans hw
  have mono : ∀ {x y : ℝ}, x ≤ y → s ^ x ≤ s ^ y := fun h =>
    Real.rpow_le_rpow_of_exponent_le hs h
  have fix : ∀ {x : ℝ}, x ≤ -(20 * (β / 100)) + (2 - β / 100) + -44 →
      s ^ x ≤ s ^ (-(20 * (β / 100))) * (s ^ (2 - β / 100) * w) := fun {x} h => by
    calc s ^ x ≤ s ^ (-(20 * (β / 100)) + (2 - β / 100) + -44) := mono h
      _ = s ^ (-(20 * (β / 100))) * (s ^ (2 - β / 100) * s ^ (-44 : ℝ)) := by
          rw [Real.rpow_add hs0, Real.rpow_add hs0, mul_assoc]
      _ ≤ _ := by gcongr
  have lin : ∀ {x y : ℝ}, x + y ≤ -(20 * (β / 100)) + (2 - β / 100) →
      s ^ x * (s ^ y * w) ≤ s ^ (-(20 * (β / 100))) * (s ^ (2 - β / 100) * w) := fun {x y} h => by
    rw [← mul_assoc, ← mul_assoc, ← Real.rpow_add hs0, ← Real.rpow_add hs0]
    exact mul_le_mul_of_nonneg_right (mono h) hw0.le
  refine ⟨lin (by linarith), ?_, ?_, mono (by linarith), mono (by linarith), lin (by linarith),
    fix (by linarith)⟩
  · rw [← Real.rpow_add hs0]; exact fix (by linarith)
  · have e : (s ^ (-(2 * H + 4)))⁻¹ ^ 2 * s ^ 4 * s ^ (-D) = s ^ ((4 * H + 12) + -D) := by
      rw [← Real.rpow_neg hs0.le, neg_neg, ← Real.rpow_natCast (s ^ (2 * H + 4)),
        ← Real.rpow_mul hs0.le, ← Real.rpow_natCast s, ← Real.rpow_add hs0, ← Real.rpow_add hs0]
      congr 1; push_cast; ring
    have := lin (x := 0) (y := (4 * H + 12) + -D) (by linarith)
    rw [Real.rpow_zero, one_mul] at this
    rw [e]; exact this

/-! ### The failure of the good event -/

/-- The disorder strength `h⁻²` is positive. -/
private theorem compare_disorder {h : ℝ} (hh : 0 < h) : 0 < invDisorder h := by
  unfold invDisorder; positivity

/-- A torus of scaled side at least `20` has at least two units on its side. -/
private theorem compare_side {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1) {m : ℕ} (hm : 20 ≤ m * h) :
    2 * formLen h ≤ m := by
  have h1 := Nat.ceil_lt_add_one (show 0 ≤ 1 / h by positivity)
  have h2 : 20 * (1 / h) ≤ m := by
    rw [mul_one_div, div_le_iff₀ hh]; exact hm
  have h3 : 1 ≤ 1 / h := by rw [le_div_iff₀ hh]; linarith
  have : ((2 * formLen h : ℕ) : ℝ) ≤ m := by
    unfold formLen; push_cast; linarith
  exact_mod_cast this

/-- A sum over the energies in `J` is at most the sum over a larger set. -/
private theorem compare_mono {M : ℝ} {J J' : Set ℝ} (h : J ⊆ J') (g : ℝ → (Site l → ℂ) → ℝ≥0∞)
    (ω : Site l → ℝ) : torusSum M J g ω ≤ torusSum M J' g ω :=
  tsum_le_tsum fun _ => iSup_mono fun _ => iSup_mono' fun hψ => ⟨⟨h hψ.1, hψ.2⟩, le_rfl⟩

/-- Cauchy–Schwarz on an event: "Cauchy--Schwarz makes the cost in counts `≤ s^{-P-20}`",
§70.2 [ss:conditional:2]. -/
private theorem compare_event {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ≥0∞}
    (hX : AEMeasurable X P) {B : Set Ω} (hB : MeasurableSet B) :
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

/-- The second moment of a count in a window below `a / 4`, `a = m h`: "all expected counts in unit
enlargements of `I` have polynomial second moments", §70.2 [ss:conditional:2]. -/
private theorem compare_second : ∃ C : ℝ, 0 < C ∧ ∀ (sg h u : ℝ) (m : ℕ) [NeZero m], IsEdgeSign sg →
    0 < h → h ≤ 1 → 20 ≤ m * h → |u| + 3 ≤ m * h / 4 → ∀ I ⊆ Set.Icc (u - 1) (u + 1),
      ∫⁻ ω, torusSum (l := m) (invDisorder h) (branchSet sg h I) (fun _ _ => 1) ω ^ 2 ∂noiseLaw m ≤
        ENNReal.ofReal (C * (m * h) ^ 6) := by
  obtain ⟨C, hC⟩ := torusSum_moment
  refine ⟨max (C 2) 1, by positivity, fun sg h u m _ hsg hh hh' hm hu I hI => ?_⟩
  have hsub : branchSet sg h I ⊆ {E | edgeCoord sg h E ≤ |u| + 1} := fun E hE => by
    have h1 := (hI ((mem_branchSet_iff hsg hh I E).1 hE)).2
    have : edgeCoord sg h E ≤ u + 1 := h1
    exact this.trans (by linarith [le_abs_self u])
  refine (lintegral_mono fun ω => pow_le_pow_left₀ zero_le
    (compare_mono hsub _ ω) 2).trans ((hC sg h hsg hh hh' m (compare_side hh hh' hm) _
    (by positivity) 2).trans (ENNReal.ofReal_le_ofReal ?_))
  have h0 : 0 < m * h := by linarith
  calc C 2 * ((1 + (|u| + 1)) * (m * h) ^ 2) ^ 2
      ≤ max (C 2) 1 * ((1 + (|u| + 1)) * (m * h) ^ 2) ^ 2 := by gcongr; exact le_max_left _ _
    _ ≤ max (C 2) 1 * ((m * h) * (m * h) ^ 2) ^ 2 := by
        have := abs_nonneg u
        gcongr; linarith
    _ = _ := by ring

/-- The square of a sum of two terms. -/
private theorem compare_sq_add (x y : ℝ≥0∞) : (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by
  have := ENNReal.rpow_add_le_mul_rpow_add_rpow x y (p := 2) (by norm_num)
  norm_num at this
  rw [← mul_add]; exact this

/-- The square of a finite sum. -/
private theorem compare_sq_sum {ι : Type*} (F : Finset ι) (f : ι → ℝ≥0∞) :
    (∑ i ∈ F, f i) ^ 2 ≤ F.card * ∑ i ∈ F, f i ^ 2 := by
  have := ENNReal.rpow_sum_le_const_mul_sum_rpow F f (p := 2) (by norm_num)
  norm_num at this
  exact this

omit [NeZero l] in
/-- The squares lie in the torus, so their areas add up to at most `s²`,
§70.2 [ss:conditional:2]. -/
private theorem compare_area {s h : ℝ} {m : ℕ} (hh : 0 < h) (hs : s = l * h) :
    ((l / m : ℕ) : ℝ) ^ 2 * (m * h) ^ 2 ≤ s ^ 2 := by
  have h1 : ((l / m : ℕ) : ℝ) * m ≤ l := by exact_mod_cast Nat.div_mul_le_self l m
  rw [hs, ← mul_pow, ← mul_assoc]
  gcongr

/-- The failure of the good event on the torus or on one of the squares, with all states counted:
"choose the failure power first, so Cauchy--Schwarz makes the cost in counts `≤ s^{-P-20}`",
`P + 20 = 54`, §70.2 [ss:conditional:2]. The gap exponent `a` comes first. -/
theorem failure_mean : ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ (β D d sg h u : ℝ) (l : ℕ) [NeZero l]
    [NeZero (boxPeriod β h l)], IsEdgeSign sg → SampleInputs β D d sg h u l → β ≤ 1 →
    ∀ I ⊆ Set.Icc (u - 1) (u + 1), MeasurableSet I → ∃ B : Set (Site l → ℝ), MeasurableSet B ∧
      (∀ ω ∉ B, TorusGood sg h (l * h) (l * h) a (sg • ω) ∧ ∀ c, TorusGood sg h
        (boxPeriod β h l * h) (l * h) a (sg • cellNoise (boxPeriod β h l) ω c)) ∧
      ∫⁻ ω, B.indicator (fun ω => torusSum (invDisorder h) (branchSet sg h I) (fun _ _ => 1) ω +
          cellSum (boxPeriod β h l) (invDisorder h) (branchSet sg h I) (fun _ _ => 1) ω) ω
          ∂noiseLaw l ≤ ENNReal.ofReal (C * (l * h) ^ (-54 : ℝ)) := by
  classical
  obtain ⟨a, Cg, ha, hCg, HG⟩ := torusGood_prob 116
  obtain ⟨C₂, hC₂, HM⟩ := compare_second
  refine ⟨a, √(4 * C₂) * √Cg, ha, by positivity, ?_⟩
  intro β D d sg h u l _ _ hsg S hβ I hI hIm
  have hh := S.big.range.h_pos
  have hh1 := S.big.range.h_le
  have hM := compare_disorder hh
  have hJ := (measurableSet_branchSet_iff hsg hh I).2 hIm
  set m := boxPeriod β h l with hm
  set s := l * h with hs
  set r := m * h with hr
  set M := invDisorder h with hMd
  set J := branchSet sg h I with hJd
  set K : ℝ := ((l / m : ℕ) : ℝ) ^ 2 with hK
  have hs20 : 20 ≤ s := S.big.range.R_ge
  have hr20 : 20 ≤ r := S.box.range.R_ge
  have hs0 : 0 < s := by linarith
  have hr0 : 0 < r := by linarith
  have hrs : r ≤ s := S.box.range.R_le
  have hKr : K * r ^ 2 ≤ s ^ 2 := compare_area hh hs
  have hK0 : 0 ≤ K := by positivity
  have hK1 : 1 + K ≤ s ^ 2 := by
    have h1 : K * 400 ≤ K * r ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hK0
    nlinarith
  have sgn : ∀ {k : ℕ} [NeZero k], MeasurePreserving (fun ω : Site k → ℝ => sg • ω) (noiseLaw k)
      (noiseLaw k) := fun {k} _ => noiseLaw_sign hsg
  set A₀ : Set (Site l → ℝ) := {ω | ¬TorusGood sg h s s a (sg • ω)} with hA₀
  set A₁ : CellIndex l m → Set (Site l → ℝ) :=
    fun c => {ω | ¬TorusGood sg h r s a (sg • cellNoise m ω c)} with hA₁
  set A := A₀ ∪ ⋃ c, A₁ c with hA
  set B := toMeasurable (noiseLaw l) A with hB
  have e0 : 0 ≤ Cg * s ^ (-116 : ℝ) := by positivity
  have p0 : noiseLaw l A₀ ≤ ENNReal.ofReal (Cg * s ^ (-116 : ℝ)) := by
    refine le_trans ?_ (HG h s s l S.big.range sg hsg)
    have := Measure.le_map_apply (sgn (k := l)).aemeasurable {U | ¬TorusGood sg h s s a U}
    rwa [(sgn (k := l)).map_eq] at this
  have p1 : ∀ c, noiseLaw l (A₁ c) ≤ ENNReal.ofReal (Cg * s ^ (-116 : ℝ)) := fun c => by
    refine le_trans ?_ (HG h r s m S.box.range sg hsg)
    have h3 := (sgn (k := m)).comp (compare_square c (l := l))
    have := Measure.le_map_apply h3.aemeasurable {U | ¬TorusGood sg h r s a U}
    rwa [h3.map_eq] at this
  have pB : noiseLaw l B ≤ ENNReal.ofReal (Cg * s ^ (-114 : ℝ)) := by
    rw [hB, measure_toMeasurable]
    calc noiseLaw l A ≤ noiseLaw l A₀ + ∑ c, noiseLaw l (A₁ c) :=
          (measure_union_le _ _).trans (add_le_add_right (measure_iUnion_fintype_le _ _) _)
      _ ≤ ENNReal.ofReal (Cg * s ^ (-116 : ℝ)) + ∑ _c : CellIndex l m,
            ENNReal.ofReal (Cg * s ^ (-116 : ℝ)) :=
          add_le_add p0 (Finset.sum_le_sum fun c _ => p1 c)
      _ = ENNReal.ofReal ((1 + K) * (Cg * s ^ (-116 : ℝ))) := by
          rw [Finset.sum_const, Finset.card_univ, compare_card, nsmul_eq_mul, add_mul, one_mul,
            ENNReal.ofReal_add e0 (by positivity), ENNReal.ofReal_mul hK0, hK]
          congr 2
          rw [← Nat.cast_pow, ENNReal.ofReal_natCast]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc (1 + K) * (Cg * s ^ (-116 : ℝ)) ≤ s ^ 2 * (Cg * s ^ (-116 : ℝ)) := by gcongr
            _ = Cg * (s ^ 2 * s ^ (-116 : ℝ)) := by ring
            _ = _ := by rw [← Real.rpow_natCast s 2, ← Real.rpow_add hs0]; norm_num
  set n : (Site l → ℝ) → ℝ≥0∞ := torusSum M J (fun _ _ => 1) with hn
  set n' : (Site l → ℝ) → ℝ≥0∞ := cellSum m M J (fun _ _ => 1) with hn'
  have mn : AEMeasurable n (noiseLaw l) := (torusCount_isCount hM hJ).meas
  have mc : AEMeasurable (torusSum (l := m) M J fun _ _ => 1) (noiseLaw m) :=
    (torusCount_isCount hM hJ).meas
  have mn' : AEMeasurable n' (noiseLaw l) := (compare_cells mc).1
  have m2 : ∫⁻ ω, (n ω + n' ω) ^ 2 ∂noiseLaw l ≤ ENNReal.ofReal (4 * C₂ * s ^ 6) := by
    have t1 : ∫⁻ ω, n ω ^ 2 ∂noiseLaw l ≤ ENNReal.ofReal (C₂ * s ^ 6) :=
      HM sg h u l hsg hh hh1 hs20 S.big.level I hI
    have t2 : ∫⁻ ω, n' ω ^ 2 ∂noiseLaw l ≤ ENNReal.ofReal (C₂ * s ^ 6) := by
      have k1 := compare_cells (l := l) (mc.pow_const 2)
      calc _ ≤ ∫⁻ ω, ENNReal.ofReal K * ∑ c, torusSum (l := m) M J (fun _ _ => 1)
              (cellNoise m ω c) ^ 2 ∂noiseLaw l := by
            refine lintegral_mono fun ω => (compare_sq_sum _ _).trans (le_of_eq ?_)
            rw [Finset.card_univ, compare_card, hK, ← Nat.cast_pow, ENNReal.ofReal_natCast]
        _ = ENNReal.ofReal K * (((l / m : ℕ) : ℝ≥0∞) ^ 2 * ∫⁻ ω, torusSum (l := m) M J
              (fun _ _ => 1) ω ^ 2 ∂noiseLaw m) := by rw [lintegral_const_mul'' _ k1.1, k1.2]
        _ ≤ ENNReal.ofReal K * (ENNReal.ofReal K * ENNReal.ofReal (C₂ * r ^ 6)) := by
            gcongr
            · rw [hK, ← Nat.cast_pow, ← Nat.cast_pow, ENNReal.ofReal_natCast]
            · exact HM sg h u m hsg hh hh1 hr20 S.box.level I hI
        _ = ENNReal.ofReal (C₂ * ((K * r ^ 2) ^ 2 * r ^ 2)) := by
            rw [← ENNReal.ofReal_mul hK0, ← ENNReal.ofReal_mul hK0]; congr 1; ring
        _ ≤ ENNReal.ofReal (C₂ * ((s ^ 2) ^ 2 * s ^ 2)) := by gcongr
        _ = _ := by congr 1; ring
    calc _ ≤ ∫⁻ ω, (2 * n ω ^ 2 + 2 * n' ω ^ 2) ∂noiseLaw l :=
          lintegral_mono fun ω => compare_sq_add _ _
      _ = 2 * ∫⁻ ω, n ω ^ 2 ∂noiseLaw l + 2 * ∫⁻ ω, n' ω ^ 2 ∂noiseLaw l := by
          have q : AEMeasurable (fun ω => 2 * n' ω ^ 2) (noiseLaw l) :=
            (mn'.pow_const 2).const_mul _
          rw [lintegral_add_right' _ q, lintegral_const_mul'' _ (mn.pow_const 2),
            lintegral_const_mul'' _ (mn'.pow_const 2)]
      _ ≤ 2 * ENNReal.ofReal (C₂ * s ^ 6) + 2 * ENNReal.ofReal (C₂ * s ^ 6) := by gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  refine ⟨B, measurableSet_toMeasurable _ _, fun ω hω => ?_, ?_⟩
  · have h1 : ω ∉ A := fun h => hω (subset_toMeasurable _ _ h)
    simp only [hA, Set.mem_union, not_or, Set.mem_iUnion, not_exists] at h1
    exact ⟨not_not.1 h1.1, fun c => not_not.1 (h1.2 c)⟩
  · refine (compare_event (mn.add mn') (measurableSet_toMeasurable _ _)).trans ?_
    calc _ ≤ ENNReal.ofReal (4 * C₂ * s ^ 6) ^ (1 / 2 : ℝ) *
          ENNReal.ofReal (Cg * s ^ (-114 : ℝ)) ^ (1 / 2 : ℝ) := by
          gcongr
          exact m2
      _ = ENNReal.ofReal (√(4 * C₂) * √Cg * s ^ (-54 : ℝ)) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have e1 : (4 * C₂ * s ^ 6) ^ (1 / 2 : ℝ) = √(4 * C₂) * s ^ (3 : ℝ) := by
            rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity),
              show s ^ 6 = (s ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]
            norm_num
          have e2 : (Cg * s ^ (-114 : ℝ)) ^ (1 / 2 : ℝ) = √Cg * s ^ (-57 : ℝ) := by
            rw [Real.mul_rpow hCg.le (by positivity), ← Real.sqrt_eq_rpow, ← Real.rpow_mul hs0.le]
            norm_num
          rw [e1, e2, mul_mul_mul_comm, ← Real.rpow_add hs0]
          norm_num

/-! ### The comparison -/

/-- A bound by `x y`, with `y` below the mean `μ`, is a bound by `x μ`. -/
private theorem compare_mul_mean {x y : ℝ} {μ : ℝ≥0∞} (h : ENNReal.ofReal y ≤ μ) (hx : 0 ≤ x)
    {z c : ℝ} (hc : 0 ≤ c) (hz : z ≤ c * (x * y)) :
    ENNReal.ofReal z ≤ ENNReal.ofReal c * (ENNReal.ofReal x * μ) := by
  calc ENNReal.ofReal z ≤ ENNReal.ofReal (c * (x * y)) := ENNReal.ofReal_le_ofReal hz
    _ = ENNReal.ofReal c * (ENNReal.ofReal x * ENNReal.ofReal y) := by
        rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_mul hx]
    _ ≤ _ := by gcongr

/-- The sum of two multiples of `q μ`. -/
private theorem compare_lin {μ q : ℝ≥0∞} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ENNReal.ofReal a * (q * μ) + ENNReal.ofReal b * (q * μ) = ENNReal.ofReal (a + b) * (q * μ) := by
  rw [ENNReal.ofReal_add ha hb, add_mul]

/-- A power of order at most `-2` of a number at least `20` is at most `1 / 400`. -/
private theorem compare_small {P H : ℝ} (hP : 20 ≤ P) (hH : 2 ≤ H) : P ^ (-H) ≤ 1 / 400 := by
  have hP0 : 0 < P := by linarith
  calc P ^ (-H) ≤ P ^ (-(2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ = (P ^ 2)⁻¹ := by rw [Real.rpow_neg hP0.le, Real.rpow_two]
    _ ≤ (20 ^ 2)⁻¹ := by gcongr
    _ = _ := by norm_num

/-- A patch of scaled side one has `⌈1 / h⌉` sites on its side. -/
private theorem compare_scale (h : ℝ) : scaleLen h 1 = formLen h := by
  simp [scaleLen]

/-- The depth `3 b` of a link is at least one site. -/
private theorem compare_depth {h b : ℝ} (hh : 0 < h) (hh' : h ≤ 1) (hb : 1 ≤ b) :
    1 ≤ linkDepth h b := by
  unfold linkDepth
  refine Nat.le_floor ?_
  rw [Nat.cast_one, le_div_iff₀ hh]
  linarith

/-- **The comparison with independent squares, (70.5) [disp:conditional:5]**, for a window with
`s⁻⁴⁴ < w ≤ 2`. One function `U` of the sample with mean at most `C s^{-20 d} μ` bounds, for every
sample, the number of unmatched states of the torus and of the squares, all states outside the good
event, and the difference of the sums of every curve test between zero and one, so also of the
counts. The gap exponent `a`, the order `H ≥ a + 2` of the matching and the correlator order `D₀`
come before `β`; `s₀` and `C` come after `β` and `D`. -/
theorem count_compare : ∃ a H D₀ : ℝ, 0 < a ∧ a + 2 ≤ H ∧ 10 ≤ H ∧ ∀ β D : ℝ, 0 < β →
    β < 1 / 152 → D₀ ≤ D → ∃ s₀ C : ℝ, 20 ≤ s₀ ∧ 0 < C ∧ ∀ (sg h u : ℝ) (l : ℕ) [NeZero l]
    [NeZero (boxPeriod β h l)], IsEdgeSign sg → s₀ ≤ l * h →
    SampleInputs β D (β / 100) sg h u l → ∀ (w : ℝ) (I : Set ℝ), (l * h) ^ (-44 : ℝ) < w → w ≤ 2 →
    Set.Ioo (u - w / 2) (u + w / 2) ⊆ I → I ⊆ Set.Icc (u - w / 2) (u + w / 2) → MeasurableSet I →
      ∃ U : (Site l → ℝ) → ℝ≥0∞, AEMeasurable U (noiseLaw l) ∧ ∫⁻ ω, U ω ∂noiseLaw l ≤
          ENNReal.ofReal (C * (l * h) ^ (-(20 * (β / 100)))) * stateMean l sg h I ∧ ∀ ω,
        torusSum (invDisorder h) (branchSet sg h I) (unmatchedMark sg h ((l * h) ^ (β / 2))
              ((l * h) ^ (-H)) ((l * h) ^ (-(2 * H + 4))) I (fun (_ : Unit) x
              (c : CellIndex l (boxPeriod β h l)) i =>
                DeepSite (linkDepth h ((l * h) ^ (β / 2))) i ∧ x = cellSite c i) ()) ω +
            ∑ c, torusSum (invDisorder h) (branchSet sg h I) (unmatchedMark sg h
              ((l * h) ^ (β / 2)) ((l * h) ^ (-H)) ((l * h) ^ (-(2 * H + 4))) I
              (fun (c : CellIndex l (boxPeriod β h l)) i (_ : Unit) x =>
                DeepSite (linkDepth h ((l * h) ^ (β / 2))) i ∧ x = cellSite c i) c)
              (cellNoise (boxPeriod β h l) ω c) ≤ U ω ∧
        ((TorusGood sg h (l * h) (l * h) a (sg • ω) ∧ ∀ c, TorusGood sg h (boxPeriod β h l * h)
              (l * h) a (sg • cellNoise (boxPeriod β h l) ω c)) ∨
          torusSum (invDisorder h) (branchSet sg h I) (fun _ _ => 1) ω +
            cellSum (boxPeriod β h l) (invDisorder h) (branchSet sg h I) (fun _ _ => 1) ω ≤ U ω) ∧
        ∀ G : Curve → ℝ, IsBLTest G → (∀ F, 0 ≤ G F) →
          torusSum (invDisorder h) (branchSet sg h I)
              (fun _ ψ => ENNReal.ofReal (G (torusCurve h ψ))) ω ≤
            cellSum (boxPeriod β h l) (invDisorder h) (branchSet sg h I)
              (fun _ ψ => ENNReal.ofReal (G (torusCurve h ψ))) ω + U ω ∧
          cellSum (boxPeriod β h l) (invDisorder h) (branchSet sg h I)
              (fun _ ψ => ENNReal.ofReal (G (torusCurve h ψ))) ω ≤
            torusSum (invDisorder h) (branchSet sg h I)
              (fun _ ψ => ENNReal.ofReal (G (torusCurve h ψ))) ω + U ω := by
  classical
  obtain ⟨P₀, hP₀, HM⟩ := matched_sum
  obtain ⟨a, Cf, ha, hCf, HF⟩ := failure_mean
  set H := max (a + 2) 75 with hH
  have hH75 : 75 ≤ H := le_max_right _ _
  have hHa : a + 2 ≤ H := le_max_left _ _
  refine ⟨a, H, 4 * H + 12, ha, hHa, by linarith, ?_⟩
  intro β D hβ hβ' hD
  refine ⟨max P₀ ((21 : ℝ) ^ (2 / β)), 1388 + Cf, hP₀.trans (le_max_left _ _), by positivity, ?_⟩
  intro sg h u l _ _ hsg hs₀ S w I hw hw2 hI hI' hIm
  set s := l * h with hs
  set m := boxPeriod β h l with hm
  set r := m * h with hr
  set b := s ^ (β / 2) with hb
  set d := β / 100 with hd
  set q := s ^ (-(20 * d)) with hq
  set κ := s ^ (-H) with hκ
  set τ := s ^ (-(2 * H + 4)) with hτ
  set M := invDisorder h with hMd
  set J := branchSet sg h I with hJd
  set μ := stateMean l sg h I with hμ
  set ρ := linkDepth h b + nearRadius h b with hρ
  have hh := S.big.range.h_pos
  have hh1 := S.big.range.h_le
  have hh20 := S.mesh
  have hM := compare_disorder hh
  have hJ := (measurableSet_branchSet_iff hsg hh I).2 hIm
  have hs20 : 20 ≤ s := S.big.range.R_ge
  have hr20 : 20 ≤ r := S.box.range.R_ge
  have hs0 : 0 < s := by linarith
  have hs1 : 1 ≤ s := by linarith
  have hr0 : 0 < r := by linarith
  have hrs : r ≤ s := S.box.range.R_le
  have hw0 : 0 < w := (Real.rpow_pos_of_pos hs0 _).trans hw
  have hκ0 : 0 < κ := Real.rpow_pos_of_pos hs0 _
  have hκ1 : κ ≤ 1 / 400 := compare_small hs20 (by linarith)
  have hτ0 : 0 < τ := Real.rpow_pos_of_pos hs0 _
  have hτ1 : τ ≤ 1 / 2 := (compare_small hs20 (by linarith)).trans (by norm_num)
  have hq0 : 0 < q := Real.rpow_pos_of_pos hs0 _
  have hPs : P₀ ≤ s := (le_max_left _ _).trans hs₀
  have hb21 : 21 ≤ b := by
    calc (21 : ℝ) = (21 ^ (2 / β)) ^ (β / 2) := by
          rw [← Real.rpow_mul (by norm_num), show 2 / β * (β / 2) = 1 by field_simp, Real.rpow_one]
      _ ≤ b := Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hs₀) (by linarith)
  have hroom : 6 * b + h ≤ r := S.room
  have hvol : volume I ≤ ENNReal.ofReal w := by
    refine (measure_mono hI').trans ?_
    rw [Real.volume_Icc]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hvol' : ENNReal.ofReal w ≤ volume I := by
    refine le_trans ?_ (measure_mono hI)
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hI1 : I ⊆ Set.Icc (u - 1) (u + 1) :=
    hI'.trans (Set.Icc_subset_Icc (by linarith) (by linarith))
  have hI2 : I ⊆ Set.Icc (u - 2) (u + 2) :=
    hI1.trans (Set.Icc_subset_Icc (by linarith) (by linarith))
  obtain ⟨R1, R2, R3, R4, R5, R6, R7⟩ := compare_rows hs1 hβ hβ' hH75 hD hw
  rw [← hd, ← hq] at R1 R2 R3 R4 R5 R6 R7
  have hlow : ENNReal.ofReal (s ^ (2 - d) * w) ≤ μ := by
    refine le_trans ?_ (stateMean_bounds hsg S hI2 hIm).1
    rw [ENNReal.ofReal_mul (by positivity)]
    gcongr
  have y0 : 0 ≤ s ^ (2 - d) * w := by positivity
  -- the number of squares
  set K : ℝ := ((l / m : ℕ) : ℝ) ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  have hKr : K * r ^ 2 ≤ s ^ 2 := compare_area hh hs
  have hKe : ((l / m : ℕ) : ℝ≥0∞) ^ 2 = ENNReal.ofReal K := by
    rw [hK, ← Nat.cast_pow, ← Nat.cast_pow, ENNReal.ofReal_natCast]
  -- the depths
  have hρh : ρ * h ≤ 4 * b := by
    have h1 : (linkDepth h b : ℝ) ≤ 3 * b / h := Nat.floor_le (by positivity)
    have h2 : (nearRadius h b : ℝ) ≤ b / 10 / h := Nat.floor_le (by positivity)
    rw [hρ]; push_cast
    calc ((linkDepth h b : ℝ) + nearRadius h b) * h ≤ (3 * b / h + b / 10 / h) * h := by gcongr
      _ = 3 * b + b / 10 := by field_simp
      _ ≤ _ := by linarith
  have hbr : b / r ≤ 2 * s ^ (-(β / 2)) := by
    rw [div_le_iff₀ hr0]
    have h1 : s ^ β / 2 ≤ r := S.box_ge
    calc b = 2 * s ^ (-(β / 2)) * (s ^ β / 2) := by
          rw [show 2 * s ^ (-(β / 2)) * (s ^ β / 2) = s ^ (-(β / 2)) * s ^ β by ring,
            ← Real.rpow_add hs0, hb]
          congr 1; ring
      _ ≤ _ := by gcongr
  have hsm : (ρ : ℝ) / m ≤ 8 * s ^ (-(β / 2)) := by
    calc (ρ : ℝ) / m = ρ * h / r := by rw [hr]; field_simp
      _ ≤ 4 * b / r := by gcongr
      _ = 4 * (b / r) := by ring
      _ ≤ 4 * (2 * s ^ (-(β / 2))) := by gcongr
      _ = _ := by ring
  have hml : (m : ℝ) / l ≤ s ^ (β - 1) := by
    calc (m : ℝ) / l = r / s := by rw [hr, hs]; field_simp
      _ ≤ s ^ β / s := by gcongr; exact S.box_le
      _ = _ := by rw [Real.rpow_sub hs0, Real.rpow_one]
  have m0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have l0 : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
  have hmle : m ≤ l := by
    have : (m : ℝ) ≤ l := by
      refine le_of_mul_le_mul_right ?_ hh
      exact hrs
    exact_mod_cast this
  have hρ1 : 1 ≤ linkDepth h b := compare_depth hh hh1 (by linarith)
  -- the functions
  set S₁ := straySites l m ρ with hS₁
  set S₂ := shallowSites m ρ with hS₂
  set n : (Site l → ℝ) → ℝ≥0∞ := torusSum M J (fun _ _ => 1) with hn
  set n' : (Site l → ℝ) → ℝ≥0∞ := cellSum m M J (fun _ _ => 1) with hn'
  set Jc := branchSet sg h (endCollar u w κ) with hJc
  have hJcm : MeasurableSet Jc := (measurableSet_branchSet_iff hsg hh _).2
    (measurableSet_Icc.union measurableSet_Icc)
  set c₁ : (Site l → ℝ) → ℝ≥0∞ := torusSum M Jc (fun _ _ => 1) with hc₁
  set c₂ : (Site l → ℝ) → ℝ≥0∞ := cellSum m M Jc (fun _ _ => 1) with hc₂
  set t₁ : (Site l → ℝ) → ℝ≥0∞ := torusSum M J (fun _ => lostMark h b τ S₁) with ht₁
  set t₂ : (Site l → ℝ) → ℝ≥0∞ := cellSum m M J (fun _ => lostMark h b τ S₂) with ht₂
  obtain ⟨B, hBm, hBg, hBi⟩ := HF β D d sg h u l hsg S (by linarith) I hI1 hIm
  have mn : AEMeasurable n (noiseLaw l) := (torusCount_isCount hM hJ).meas
  have mnm : AEMeasurable (torusSum (l := m) M J fun _ _ => 1) (noiseLaw m) :=
    (torusCount_isCount hM hJ).meas
  have mc₁ : AEMeasurable c₁ (noiseLaw l) := (torusCount_isCount hM hJcm).meas
  have mcm : AEMeasurable (torusSum (l := m) M Jc fun _ _ => 1) (noiseLaw m) :=
    (torusCount_isCount hM hJcm).meas
  obtain ⟨mn', en'⟩ := compare_cells (l := l) mnm
  obtain ⟨mc₂, ec₂⟩ := compare_cells (l := l) mcm
  obtain ⟨mt₁, et₁⟩ := lost_mean (τ := τ) hsg S.big hs0.le hI2 hIm S₁
  obtain ⟨mtm, etm⟩ := lost_mean (τ := τ) hsg S.box hs0.le hI2 hIm S₂
  obtain ⟨mt₂, et₂⟩ := compare_cells (l := l) mtm
  -- means over the squares
  have hμm : stateMean m sg h I ≤ ENNReal.ofReal (r ^ 2 * s ^ d * w) := by
    refine (boxMean_le hsg S.box hI2 hIm).trans ?_
    rw [ENNReal.ofReal_mul (p := r ^ 2 * s ^ d) (by positivity)]
    gcongr
  have sd : s ^ (2 + d) = s ^ 2 * s ^ d := by rw [Real.rpow_add hs0, Real.rpow_two]
  have i₁ : ∫⁻ ω, n ω ∂noiseLaw l = μ := by rw [hn, hμ, stateMean]
  have i₂ : ∫⁻ ω, n' ω ∂noiseLaw l ≤ ENNReal.ofReal (s ^ (2 + d) * w) := by
    calc _ = ENNReal.ofReal K * stateMean m sg h I := by rw [← hKe]; exact en'
      _ ≤ ENNReal.ofReal K * ENNReal.ofReal (r ^ 2 * s ^ d * w) := by gcongr
      _ = ENNReal.ofReal (K * r ^ 2 * (s ^ d * w)) := by
          rw [← ENNReal.ofReal_mul hK0]; congr 1; ring
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc K * r ^ 2 * (s ^ d * w) ≤ s ^ 2 * (s ^ d * w) := by gcongr
            _ = _ := by rw [sd]; ring
  have i₃ : ∫⁻ ω, c₁ ω ∂noiseLaw l ≤ ENNReal.ofReal (2 * (κ * s ^ (2 + d))) := by
    refine (endCollar_mean hsg S.big hw0.le hw2 hκ0.le (by linarith)).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [sd]; ring
  have i₄ : ∫⁻ ω, c₂ ω ∂noiseLaw l ≤ ENNReal.ofReal (2 * (κ * s ^ (2 + d))) := by
    calc _ = ENNReal.ofReal K * stateMean m sg h (endCollar u w κ) := by rw [← hKe]; exact ec₂
      _ ≤ ENNReal.ofReal K * (ENNReal.ofReal (r ^ 2 * s ^ d) * ENNReal.ofReal (2 * κ)) := by
          gcongr; exact endCollar_mean hsg S.box hw0.le hw2 hκ0.le (by linarith)
      _ = ENNReal.ofReal (K * r ^ 2 * (s ^ d * (2 * κ))) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hK0]; congr 1; ring
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc K * r ^ 2 * (s ^ d * (2 * κ)) ≤ s ^ 2 * (s ^ d * (2 * κ)) := by gcongr
            _ = _ := by rw [sd]; ring
  have i₅ : ∫⁻ ω, t₁ ω ∂noiseLaw l ≤ ENNReal.ofReal 693 * (ENNReal.ofReal q * μ) := by
    refine et₁.trans ?_
    rw [show (693 : ℝ) = 625 + 68 by norm_num, ← compare_lin (by norm_num) (by norm_num)]
    apply add_le_add
    · calc _ ≤ ENNReal.ofReal (τ⁻¹ ^ 2 * (625 * s ^ 4) * s ^ (-D)) * ENNReal.ofReal w := by gcongr
        _ = ENNReal.ofReal (τ⁻¹ ^ 2 * (625 * s ^ 4) * s ^ (-D) * w) :=
            (ENNReal.ofReal_mul (by positivity)).symm
        _ ≤ _ := compare_mul_mean hlow hq0.le (by norm_num) (by
            calc τ⁻¹ ^ 2 * (625 * s ^ 4) * s ^ (-D) * w =
                  625 * (τ⁻¹ ^ 2 * s ^ 4 * s ^ (-D) * w) := by ring
              _ ≤ _ := by gcongr)
    · rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      have h1 := stray_card (l := l) (m := m) ρ
      calc 2 * (S₁.card : ℝ) / l ^ 2 = 2 * (S₁.card / l ^ 2) := by ring
        _ ≤ 2 * (2 * (m : ℝ) / l + 4 * (ρ : ℝ) / m) := by
            gcongr; rw [div_le_iff₀ (by positivity)]; exact h1
        _ = 4 * ((m : ℝ) / l) + 8 * ((ρ : ℝ) / m) := by ring
        _ ≤ 4 * q + 8 * (8 * q) := by
            gcongr
            · exact hml.trans R4
            · exact hsm.trans (by gcongr)
        _ = _ := by ring
  have i₆ : ∫⁻ ω, t₂ ω ∂noiseLaw l ≤ ENNReal.ofReal 689 * (ENNReal.ofReal q * μ) := by
    have h0 : ∫⁻ ω, t₂ ω ∂noiseLaw l = ENNReal.ofReal K *
        ∫⁻ ω, torusSum (l := m) M J (fun _ => lostMark h b τ S₂) ω ∂noiseLaw m := by
      rw [← hKe]; exact et₂
    rw [h0, show (689 : ℝ) = 625 + 64 by norm_num, ← compare_lin (by norm_num) (by norm_num)]
    refine (mul_le_mul_right etm _).trans ?_
    rw [mul_add]
    apply add_le_add
    · calc _ ≤ ENNReal.ofReal K * (ENNReal.ofReal (τ⁻¹ ^ 2 * (625 * r ^ 4) * s ^ (-D)) *
              ENNReal.ofReal w) := by gcongr
        _ = ENNReal.ofReal (K * (τ⁻¹ ^ 2 * (625 * r ^ 4) * s ^ (-D) * w)) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hK0]
        _ ≤ _ := compare_mul_mean hlow hq0.le (by norm_num) (by
            calc K * (τ⁻¹ ^ 2 * (625 * r ^ 4) * s ^ (-D) * w) =
                  625 * (τ⁻¹ ^ 2 * (K * r ^ 2 * r ^ 2) * s ^ (-D) * w) := by ring
              _ ≤ 625 * (τ⁻¹ ^ 2 * (s ^ 2 * s ^ 2) * s ^ (-D) * w) := by gcongr
              _ = 625 * (τ⁻¹ ^ 2 * s ^ 4 * s ^ (-D) * w) := by ring
              _ ≤ _ := by gcongr)
    · have h1 : (S₂.card : ℝ) ≤ 4 * ρ * m := by exact_mod_cast shallow_card m ρ
      calc _ ≤ ENNReal.ofReal K * (ENNReal.ofReal (64 * s ^ (-(β / 2))) *
              ENNReal.ofReal (r ^ 2 * s ^ d * w)) := by
            gcongr
            calc 2 * (S₂.card : ℝ) / m ^ 2 ≤ 2 * (4 * ρ * m) / m ^ 2 := by gcongr
              _ = 8 * ((ρ : ℝ) / m) := by field_simp; ring
              _ ≤ 8 * (8 * s ^ (-(β / 2))) := by gcongr
              _ = _ := by ring
        _ = ENNReal.ofReal (K * r ^ 2 * (64 * s ^ (-(β / 2)) * (s ^ d * w))) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hK0]; congr 1; ring
        _ ≤ _ := compare_mul_mean hlow hq0.le (by norm_num) (by
            calc K * r ^ 2 * (64 * s ^ (-(β / 2)) * (s ^ d * w)) ≤
                  s ^ 2 * (64 * s ^ (-(β / 2)) * (s ^ d * w)) := by gcongr
              _ = 64 * (s ^ (-(β / 2)) * (s ^ (2 + d) * w)) := by rw [sd]; ring
              _ ≤ _ := by gcongr)
  have mB : AEMeasurable (B.indicator fun ω => n ω + n' ω) (noiseLaw l) :=
    (mn.add mn').indicator hBm
  have mn'' : AEMeasurable n' (noiseLaw l) := mn'
  have mc₂' : AEMeasurable c₂ (noiseLaw l) := mc₂
  have mt₂' : AEMeasurable t₂ (noiseLaw l) := mt₂
  have mnn : AEMeasurable (fun ω => n ω + n' ω) (noiseLaw l) := mn.add mn'
  have mcc : AEMeasurable (fun ω => c₁ ω + c₂ ω) (noiseLaw l) := mc₁.add mc₂
  have mtt : AEMeasurable (fun ω => t₁ ω + t₂ ω) (noiseLaw l) := mt₁.add mt₂
  -- the majorant
  refine ⟨fun ω => ENNReal.ofReal κ * (n ω + n' ω) + (c₁ ω + c₂ ω) + (t₁ ω + t₂ ω) +
    B.indicator (fun ω => n ω + n' ω) ω, ?_, ?_, ?_⟩
  · exact ((((mn.add mn').const_mul _).add (mc₁.add mc₂)).add (mt₁.add mt₂)).add mB
  · rw [lintegral_add_right' _ mB, lintegral_add_right' _ mtt,
      lintegral_add_right' _ mcc, lintegral_const_mul'' _ mnn,
      lintegral_add_right' _ mn'', lintegral_add_right' _ mc₂', lintegral_add_right' _ mt₂']
    have e : ENNReal.ofReal ((1388 + Cf) * q) * μ =
        ENNReal.ofReal 2 * (ENNReal.ofReal q * μ) + ENNReal.ofReal 4 * (ENNReal.ofReal q * μ) +
          ENNReal.ofReal 1382 * (ENNReal.ofReal q * μ) +
            ENNReal.ofReal Cf * (ENNReal.ofReal q * μ) := by
      rw [compare_lin (by norm_num) (by norm_num), compare_lin (by norm_num) (by norm_num),
        compare_lin (by norm_num) hCf.le, ENNReal.ofReal_mul (by positivity), mul_assoc]
      norm_num
    rw [e]
    refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
    · rw [i₁, mul_add, show (2 : ℝ) = 1 + 1 by norm_num, ← compare_lin zero_le_one zero_le_one]
      apply add_le_add
      · rw [ENNReal.ofReal_one, one_mul]
        gcongr
        exact Real.rpow_le_rpow_of_exponent_le hs1 (by linarith)
      · refine (mul_le_mul_right i₂ _).trans ?_
        rw [← ENNReal.ofReal_mul hκ0.le]
        exact compare_mul_mean hlow hq0.le zero_le_one (by rw [one_mul]; exact R1)
    · rw [show (4 : ℝ) = 2 + 2 by norm_num, ← compare_lin (by norm_num) (by norm_num)]
      have k : ENNReal.ofReal (2 * (κ * s ^ (2 + d))) ≤ ENNReal.ofReal 2 * (ENNReal.ofReal q * μ) :=
        compare_mul_mean hlow hq0.le (by norm_num) (by gcongr)
      exact add_le_add (i₃.trans k) (i₄.trans k)
    · rw [show (1382 : ℝ) = 693 + 689 by norm_num, ← compare_lin (by norm_num) (by norm_num)]
      exact add_le_add i₅ i₆
    · exact hBi.trans (compare_mul_mean hlow hq0.le hCf.le (by gcongr))
  · intro ω
    dsimp only
    set Q₁ : Unit → Site l → CellIndex l m → Site m → Prop :=
      fun _ x c i => DeepSite (linkDepth h b) i ∧ x = cellSite c i with hQ₁
    set Q₂ : CellIndex l m → Site m → Unit → Site l → Prop :=
      fun c i _ x => DeepSite (linkDepth h b) i ∧ x = cellSite c i with hQ₂
    have a1 : torusSum M J (unmatchedMark sg h b κ τ I Q₁ ()) ω ≤ c₁ ω + t₁ ω := by
      refine unmatched_le hsg hh hh20 hb21 ?_ hτ0 hτ1 hI hI' () (fun x hx => ?_) ω
      · rw [compare_scale]; exact compare_side hh hh1 hs20
      · refine (unlinked_ball hρ1).1 x fun ⟨c, i, h1, h2⟩ => hx ⟨c, i, h1, h2⟩
    have a2 : ∑ c, torusSum M J (unmatchedMark sg h b κ τ I Q₂ c) (cellNoise m ω c) ≤
        c₂ ω + t₂ ω := by
      rw [hc₂, ht₂]; unfold cellSum
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun c _ => ?_
      refine unmatched_le hsg hh hh20 hb21 ?_ hτ0 hτ1 hI hI' c (fun i hi => ?_) _
      · rw [compare_scale]; exact compare_side hh hh1 hr20
      · exact (unlinked_ball (l := m) hρ1).2 i fun h1 => hi ⟨(), _, h1, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · calc _ ≤ (c₁ ω + t₁ ω) + (c₂ ω + t₂ ω) := add_le_add a1 a2
        _ = (c₁ ω + c₂ ω) + (t₁ ω + t₂ ω) := by ring
        _ ≤ _ := by rw [add_assoc (ENNReal.ofReal κ * _)]; exact le_add_self.trans le_self_add
    · by_cases hω : ω ∈ B
      · right; rw [Set.indicator_of_mem hω]; exact le_add_self
      · exact Or.inl (hBg ω hω)
    · intro G hG hG0
      have hG1 : ∀ {k : ℕ} [NeZero k] (ψ : Site k → ℂ),
          ENNReal.ofReal (G (torusCurve h ψ)) ≤ 1 := fun ψ =>
        ENNReal.ofReal_le_one.2 ((le_abs_self _).trans (hG.bound _))
      have mono : ∀ {k : ℕ} [NeZero k] (ω : Site k → ℝ), torusSum M J (fun _ ψ =>
          ENNReal.ofReal (G (torusCurve h ψ))) ω ≤ torusSum M J (fun _ _ => 1) ω := fun ω =>
        tsum_le_tsum fun e => iSup₂_mono fun ψ _ => hG1 ψ
      by_cases hω : ω ∈ B
      · rw [Set.indicator_of_mem hω]
        constructor
        · calc _ ≤ n ω := mono ω
            _ ≤ n ω + n' ω := le_self_add
            _ ≤ _ := le_add_self.trans le_add_self
        · calc _ ≤ n' ω := Finset.sum_le_sum fun c _ => mono _
            _ ≤ n ω + n' ω := le_add_self
            _ ≤ _ := le_add_self.trans le_add_self
      · obtain ⟨g1, g2⟩ := hBg ω hω
        have hrg₁ : MatchRange h b a H l m := ⟨hh, hh20, by linarith, ha.le, hHa,
          hroom.trans hrs, hroom⟩
        have hrg₂ : MatchRange h b a H m l := ⟨hh, hh20, by linarith, ha.le, hHa, hroom,
          hroom.trans hrs⟩
        obtain ⟨L1, L2⟩ := siteLink_cell hh hh20 (by linarith : 5 ≤ b) (m := m) ω
        have lv := S.box.level
        rw [← hr] at lv
        have hv : ∀ v ∈ I, v ≤ s ∧ v + 1 ≤ r := fun v hv => by
          have := (hI1 hv).2; have := le_abs_self u; constructor <;> linarith
        have b1 := HM h b s a H l m hrg₁ hPs sg hsg Unit (CellIndex l m) (fun _ => ω)
          (cellNoise m ω) Q₁ L1 s r (fun _ => g1) g2 I
          (fun v h1 => ⟨(hv v h1).1, (hv v h1).2.trans hrs, (hv v h1).2⟩) G hG hG0
        have b2 := HM h b s a H m l hrg₂ hPs sg hsg (CellIndex l m) Unit (cellNoise m ω)
          (fun _ => ω) Q₂ L2 r s g2 (fun _ => g1) I
          (fun v h1 => ⟨(hv v h1).1, (hv v h1).2, (hv v h1).2.trans hrs⟩) G hG hG0
        simp only [Finset.univ_unique, Finset.sum_singleton] at b1 b2
        constructor
        · refine b1.trans ?_
          rw [add_assoc]
          refine add_le_add_right ?_ _
          calc _ ≤ ENNReal.ofReal κ * (n ω + n' ω) + (c₁ ω + t₁ ω) :=
                add_le_add (mul_le_mul_right le_self_add _) a1
            _ ≤ ENNReal.ofReal κ * (n ω + n' ω) + ((c₁ ω + c₂ ω) + (t₁ ω + t₂ ω)) := by
                gcongr <;> exact le_self_add
            _ ≤ _ := by rw [← add_assoc]; exact le_self_add
        · refine b2.trans ?_
          rw [add_assoc]
          refine add_le_add_right ?_ _
          calc _ ≤ ENNReal.ofReal κ * (n ω + n' ω) + (c₂ ω + t₂ ω) :=
                add_le_add (mul_le_mul_right le_add_self _) a2
            _ ≤ ENNReal.ofReal κ * (n ω + n' ω) + ((c₁ ω + c₂ ω) + (t₁ ω + t₂ ω)) := by
                gcongr <;> exact le_add_self
            _ ≤ _ := by rw [← add_assoc]; exact le_self_add

end AndersonEdge
