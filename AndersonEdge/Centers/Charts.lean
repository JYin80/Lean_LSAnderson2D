module

public import AndersonEdge.Centers.Scales
public import AndersonEdge.Centers.Squares
public import AndersonEdge.Chart.Interface
public import AndersonEdge.Chart.Main

/-!
# The charts of the late times

§36.1 [inw:30.1]: Proposition 23 [pr:chart] with the precision `U = e^{10L}` and the parameter `M'`
of a late time, with one fixed sketch for each late time, and the angle of the change from the time
`i` to a late time.
-/

@[expose] public section

open MeasureTheory Matrix Anderson2D.Grid
open AndersonEdge.Lower AndersonEdge.Chart

noncomputable section

namespace AndersonEdge

/-- Proposition 23 [pr:chart] on the square of `32N + 1` sites on a side, with the precision `U`,
the parameters `M` and `d`, the discard exponent `D`, and a fixed sketch `Y` with small failure of
the retained set and of the test (29.3) [eq:P28] for a standard Gaussian field. -/
structure CenterChart (a₀ C C₁ Cp D U M d : ℝ) (N r : ℕ) where
  /-- The inner domain. -/
  Dom : Set ((Sq (32 * N + 1) → ℝ) × (Bd (32 * N + 1) × Fin r → ℝ))
  /-- The retained set. -/
  Ret : Set ((Sq (32 * N + 1) → ℝ) × (Bd (32 * N + 1) × Fin r → ℝ))
  /-- The additional test. -/
  Sk : Set ((Sq (32 * N + 1) → ℝ) × (Bd (32 * N + 1) × Fin r → ℝ))
  /-- The field. -/
  b : (Sq (32 * N + 1) → ℝ) × (Bd (32 * N + 1) × Fin r → ℝ) → Sq (32 * N + 1) → ℝ
  /-- The flow. -/
  Φ : ℝ → (Sq (32 * N + 1) → ℝ) × (Bd (32 * N + 1) × Fin r → ℝ) → Sq (32 * N + 1) → ℝ
  /-- The time. -/
  τ : ℝ → (Sq (32 * N + 1) → ℝ) × (Bd (32 * N + 1) × Fin r → ℝ) → ℝ
  /-- The log Jacobian. -/
  J : ℝ → (Sq (32 * N + 1) → ℝ) × (Bd (32 * N + 1) × Fin r → ℝ) → ℝ
  /-- The complex domain. -/
  DomC : (Bd (32 * N + 1) × Fin r → ℝ) → Set (Sq (32 * N + 1) → ℂ)
  /-- The extended field. -/
  bC : (Bd (32 * N + 1) × Fin r → ℝ) → (Sq (32 * N + 1) → ℂ) → Sq (32 * N + 1) → ℂ
  /-- The inverse map. -/
  Ψ : ℝ → (Bd (32 * N + 1) × Fin r → ℝ) → (Sq (32 * N + 1) → ℂ) → Sq (32 * N + 1) → ℂ
  /-- Its log Jacobian. -/
  Λ : ℝ → (Bd (32 * N + 1) × Fin r → ℝ) → (Sq (32 * N + 1) → ℂ) → ℂ
  /-- The first part of Proposition 23 [pr:chart]. -/
  map : ChartMap U C C₁ D (sqCtr N) (stdGauss (Bd (32 * N + 1) × Fin r)) Dom Ret b Φ τ J
  /-- The second part of Proposition 23 [pr:chart]. -/
  cplx : ChartComplex U C C₁ Dom Ret b Φ τ J DomC bC Ψ Λ
  /-- The third part of Proposition 23 [pr:chart]. -/
  resp : ChartFine U C a₀ Cp M d (sqCtr N) (stdGauss (Bd (32 * N + 1) × Fin r)) Dom Sk Φ τ DomC
  /-- The fixed sketch. -/
  Y : Bd (32 * N + 1) × Fin r → ℝ
  /-- The discard at the fixed sketch. -/
  ret_fail : stdGauss (Sq (32 * N + 1)) {X | (X, Y) ∉ Ret} ≤ ENNReal.ofReal (3 * U ^ (-D))
  /-- The failure of the additional test at the fixed sketch. -/
  test_fail : stdGauss (Sq (32 * N + 1)) {X | (X, Y) ∉ Sk} ≤
    ENNReal.ofReal (3 * (Cp * Real.exp (-(accA a₀ * U))))

/-! ### Scales and probabilities -/

/-- The order of the scales (30.2) [eq:D3] with a constant `K ≥ 1`: for large `u` both `K` and
`K log u` are at most `L`, and `KL` is at most each of `i`, `H₀` and `J₀`. -/
private theorem charts_rows (K : ℝ) (hK : 1 ≤ K) : ∃ u₀ : ℝ, 2 ≤ u₀ ∧ ∀ u : ℝ, u₀ ≤ u →
    K ≤ listCost u ∧ K * Real.log u ≤ listCost u ∧ K * listCost u ≤ insertTime u ∧
      K * listCost u ≤ sizeCut u ∧ K * listCost u ≤ varCost u := by
  have hK0 : 0 < K := by linarith
  obtain ⟨v, hv⟩ := scaleOrder_eventually 0 (inv_pos.2 hK0)
  refine ⟨max v 2, le_max_right _ _, fun u hu => ?_⟩
  have S := hv u ((le_max_left _ _).trans hu)
  have r1 := S.insert_list
  have r2 := S.list_insert
  have r3 := S.list_size
  have r4 := S.size_var
  rw [pow_zero, one_mul, ← div_eq_inv_mul, le_div_iff₀' hK0] at r1 r2 r3 r4
  have hl := S.one_le_log
  have hs := mul_nonneg hK0.le (Real.sqrt_nonneg (insertTime u))
  have hl' := mul_le_mul_of_nonneg_left hl hK0.le
  have hH : 0 ≤ sizeCut u := Real.rpow_nonneg S.size_pos.le _
  have hH' := mul_le_mul_of_nonneg_right hK hH
  exact ⟨by linarith, by linarith, r2, r3, by linarith⟩

/-- A real power of `U = e^{10L}`, §36.1 [inw:30.1]. -/
private theorem charts_rpow (u x : ℝ) : precU u ^ x = Real.exp (10 * listCost u * x) :=
  (Real.exp_mul _ _).symm

/-- The precision `U = e^{10L}` is at least `2u` and at least `L`, §36.1 [inw:30.1]. -/
private theorem charts_precU {u : ℝ} (hu : 0 < u) (hL : 1 ≤ listCost u)
    (hl : Real.log u ≤ listCost u) : 2 * u ≤ precU u ∧ listCost u ≤ precU u := by
  constructor
  · calc 2 * u ≤ Real.exp 1 * Real.exp (Real.log u) := by
          rw [Real.exp_log hu]
          exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 1]) hu.le
      _ ≤ precU u := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.2 (by linarith)
  · unfold precU
    linarith [Real.add_one_le_exp (10 * listCost u)]

/-- The local parameter of a late time is between `u/h²` and `2u/h²`, §36.1 [inw:30.1]. -/
private theorem charts_lateM {u h t : ℝ} (hu : 0 < u) (hh : 0 < h) (ht : 1 ≤ t) :
    u / h ^ 2 ≤ lateM u h t ∧ lateM u h t ≤ 2 * u / h ^ 2 := by
  have h2 : 0 < h ^ 2 := pow_pos hh 2
  have e1 : Real.exp (-t) ≤ 1 / 2 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le two_pos (by linarith [Real.add_one_le_exp t])
  have e2 := Real.exp_pos (-t)
  have e3 : h ^ 2 * (1 / 2) ≤ h ^ 2 * (1 - Real.exp (-t)) :=
    mul_le_mul_of_nonneg_left (by linarith) h2.le
  have e4 : h ^ 2 * (1 - Real.exp (-t)) ≤ h ^ 2 := mul_le_of_le_one_right h2.le (by linarith)
  unfold lateM
  constructor
  · exact div_le_div_of_nonneg_left hu.le (by linarith) e4
  · calc u / (h ^ 2 * (1 - Real.exp (-t))) ≤ u / (h ^ 2 * (1 / 2)) :=
          div_le_div_of_nonneg_left hu.le (by linarith) e3
      _ = 2 * u / h ^ 2 := by
          field_simp

/-- The square root of the local parameter is at least `e^{H₀}` if `h ≤ e^{−H₀}`, §36.1
[inw:30.1]. -/
private theorem charts_root {u h H M : ℝ} (hu : 1 ≤ u) (hh : 0 < h) (hs : h ≤ Real.exp (-H))
    (hM : u / h ^ 2 ≤ M) : Real.exp H ≤ √M := by
  refine Real.le_sqrt_of_sq_le (le_trans ?_ hM)
  rw [le_div_iff₀ (pow_pos hh 2), ← mul_pow]
  have h1 : Real.exp H * h ≤ 1 := by
    calc _ ≤ Real.exp H * Real.exp (-H) := mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  exact (pow_le_one₀ (mul_nonneg (Real.exp_pos _).le hh.le) h1).trans hu

/-- The standard Gaussian law is a probability law. -/
private theorem charts_gauss (σ : Type) [Fintype σ] : IsProbabilityMeasure (stdGauss σ) := by
  unfold stdGauss
  infer_instance

/-- Markov's inequality with the factor `3`: a function of mean at most `a` exceeds `3a` with
probability at most `1/3`, also for `a = 0`. -/
private theorem charts_markov {β : Type} [MeasurableSpace β] {ρ : Measure β}
    [IsProbabilityMeasure ρ] {f : β → ENNReal} (hf : Measurable f) {a : ENNReal}
    (ha : ∫⁻ y, f y ∂ρ ≤ a) : ρ {y | 3 * a < f y} ≤ 3⁻¹ := by
  rcases eq_or_ne a 0 with rfl | h0
  · have h1 : ∀ᵐ y ∂ρ, f y = 0 := (lintegral_eq_zero_iff hf).1 (nonpos_iff_eq_zero.1 ha)
    have h2 : ρ {y | 3 * 0 < f y} = 0 := by
      refine measure_mono_null (fun y (hy : 3 * 0 < f y) => ?_) (ae_iff.1 h1)
      rw [mul_zero] at hy
      exact hy.ne'
    rw [h2]
    exact zero_le
  rcases eq_or_ne a ⊤ with rfl | h1
  · simp
  have h2 : ρ {y | 3 * a < f y} ≤ ρ {y | 3 * a ≤ f y} :=
    measure_mono fun y (hy : 3 * a < f y) => hy.le
  have h3 := (mul_meas_ge_le_lintegral (μ := ρ) hf (3 * a)).trans ha
  have h4 : a * (ρ {y | 3 * a ≤ f y} * 3) ≤ a * 1 := by
    calc _ = 3 * a * ρ {y | 3 * a ≤ f y} := by ring
      _ ≤ a * 1 := by rwa [mul_one]
  exact h2.trans (ENNReal.le_inv_iff_mul_le.2 ((ENNReal.mul_le_mul_iff_right h0 h1).1 h4))

/-- The new part in the change from the time `r` to a later time has a size of at most `e^{−r/2}`,
§39.1 [inw:33.1]. -/
private theorem charts_amp {r t : ℝ} (hr : 0 ≤ r) (ht : r < t) :
    newAmp r t ≤ Real.exp (-r / 2) := by
  have e1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have e2 : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  refine Real.sqrt_le_iff.2 ⟨(Real.exp_pos _).le, ?_⟩
  have e3 : Real.exp (-r / 2) ^ 2 = Real.exp (-r) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [e3, div_le_iff₀ (by linarith)]
  linarith [mul_le_mul_of_nonneg_right e2 (Real.exp_pos (-t)).le]

/-! ### The charts -/

/-- The rank of the sketch in Proposition 23 [pr:chart]. -/
def sketchRank (Cr U : ℝ) (N : ℕ) : ℕ := min ⌈Cr * U ^ 3⌉₊ (4 * (32 * N + 1))

/-- The size conditions of Proposition 23 [pr:chart] at `(U, M')`, §36.1 [inw:30.1], for the mesh
`h ≤ e^{−H₀}` and all late times `t ≥ 1` at once; the threshold `U₀` of the chart is any number. -/
theorem chart_par (B Cr U₀ : ℝ) (hB : 0 ≤ B) : ∃ u₀ : ℝ, 2 ≤ u₀ ∧ ∀ u h d t : ℝ, u₀ ≤ u → 0 < h →
    h ≤ Real.exp (-sizeCut u) → 1 + Real.log (1 / h) ≤ 8 * u → |d| ≤ h ^ 2 → 1 ≤ t →
      ChartPar B Cr U₀ (precU u) (lateM u h t) d (locN B u h t) (32 * locN B u h t + 1)
        (sketchRank Cr (precU u) (locN B u h t)) := by
  obtain ⟨u₀, h2, H⟩ := charts_rows (|U₀| + 12000240 * B + 1)
    (by linarith [abs_nonneg U₀])
  refine ⟨u₀, h2, fun u h d t hu hh hs hl hd ht => ?_⟩
  obtain ⟨r1, r2, -, r4, -⟩ := H u hu
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hU₀ := abs_nonneg U₀
  have hL : 1 ≤ listCost u := by linarith
  have hlog : Real.log u ≤ listCost u :=
    (le_mul_of_one_le_left (Real.log_nonneg hu1) (by linarith)).trans r2
  obtain ⟨p1, p2⟩ := charts_precU hu0 hL hlog
  obtain ⟨m1, m2⟩ := charts_lateM hu0 hh ht
  have hh2 : 0 < h ^ 2 := pow_pos hh 2
  have hM1 : 1 ≤ lateM u h t := by
    refine le_trans ?_ m1
    rw [le_div_iff₀ hh2, one_mul]
    have : h ≤ 1 := hs.trans (Real.exp_le_one_iff.2 (neg_nonpos.2
      (Real.rpow_nonneg hu0.le _)))
    exact (pow_le_one₀ hh.le this).trans hu1
  refine ⟨by linarith [le_abs_self U₀], hM1, ?_, ?_, rfl, ?_, by omega, by omega, rfl⟩
  · -- the logarithm of the local parameter
    have e1 : Real.log (2 * u / h ^ 2) = Real.log (2 * u) + 2 * Real.log (1 / h) := by
      rw [Real.log_div (by positivity) hh2.ne', Real.log_pow, one_div, Real.log_inv]
      push_cast
      ring
    have e2 := Real.log_le_log (by linarith) m2
    have e3 := Real.log_le_sub_one_of_pos (show 0 < 2 * u by linarith)
    linarith
  · -- the distance to the edge
    calc |d| * lateM u h t ≤ h ^ 2 * (2 * u / h ^ 2) :=
          mul_le_mul hd m2 (by linarith) hh2.le
      _ = 2 * u := by field_simp
      _ ≤ 2 * precU u := by linarith
  · -- the fine mesh
    have k1 := charts_root hu1 hh hs m1
    have k2 : 1 ≤ precU u ^ (1200000 * B) := by
      rw [charts_rpow]
      exact Real.one_le_exp (by positivity)
    have k3 : 2 * precU u ^ (1200000 * B) ≤ √(lateM u h t) * precU u ^ (-(24 * B)) := by
      calc 2 * precU u ^ (1200000 * B)
          ≤ Real.exp (listCost u) * precU u ^ (1200000 * B) :=
            mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (listCost u)])
              (by linarith)
        _ ≤ Real.exp (sizeCut u) * precU u ^ (-(24 * B)) := by
            rw [charts_rpow, charts_rpow, ← Real.exp_add, ← Real.exp_add]
            refine Real.exp_le_exp.2 ?_
            linarith [mul_nonneg hU₀ (show 0 ≤ listCost u by linarith)]
        _ ≤ _ := mul_le_mul_of_nonneg_right k1 (Real.rpow_nonneg (Real.exp_pos _).le _)
    have k4 := Nat.sub_one_lt_floor (√(lateM u h t) * precU u ^ (-(24 * B)))
    unfold locN
    linarith

/-- One sketch serves two tests: if two sets of pairs fail with probabilities `a` and `b` under a
product law, some `y` has sections that fail with probabilities at most `3a` and `3b`. -/
theorem sketch_fix {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    (ρ : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] {R S : Set (α × β)}
    (hR : MeasurableSet R) (hS : MeasurableSet S) {a b : ENNReal} (ha : (μ.prod ρ) Rᶜ ≤ a)
    (hb : (μ.prod ρ) Sᶜ ≤ b) :
    ∃ y, μ {x | (x, y) ∉ R} ≤ 3 * a ∧ μ {x | (x, y) ∉ S} ≤ 3 * b := by
  rw [Measure.prod_apply_symm hR.compl] at ha
  rw [Measure.prod_apply_symm hS.compl] at hb
  have h1 := charts_markov (measurable_measure_prodMk_right hR.compl) ha
  have h2 := charts_markov (measurable_measure_prodMk_right hS.compl) hb
  have h3 : (3 : ENNReal)⁻¹ + 3⁻¹ < 1 := by
    rw [← ENNReal.toReal_lt_toReal (by simp) (by simp), ENNReal.toReal_add (by simp) (by simp)]
    norm_num
  by_contra hne
  push Not at hne
  have h4 := ((measure_union_le (μ := ρ) _ _).trans (add_le_add h1 h2)).trans_lt h3
  have h5 : {y | 3 * a < μ ((fun x => (x, y)) ⁻¹' Rᶜ)} ∪
      {y | 3 * b < μ ((fun x => (x, y)) ⁻¹' Sᶜ)} = Set.univ := by
    refine Set.eq_univ_of_forall fun y => ?_
    by_cases hy : 3 * a < μ ((fun x => (x, y)) ⁻¹' Rᶜ)
    · exact Or.inl hy
    · exact Or.inr (hne y (not_lt.1 hy))
  rw [h5, measure_univ] at h4
  exact lt_irrefl _ h4

/-- The charts of all late times with fixed sketches, §36.1 [inw:30.1]. The lattice power `B` and
the constants of Proposition 23 [pr:chart] come from `a₀` and the discard exponent, before `u₀`. -/
theorem center_charts (a₀ D B₂ : ℝ) (ha : 1 < a₀) (hD : 0 < D) :
    ∃ B C C₁ Cr Cp : ℝ, 3 ≤ B ∧ B₂ ≤ B ∧ 0 < Cr ∧
    ∃ u₀ : ℝ, 2 ≤ u₀ ∧ ∀ u h d t : ℝ, u₀ ≤ u → 0 < h → h ≤ Real.exp (-sizeCut u) →
      1 + Real.log (1 / h) ≤ 8 * u → |d| ≤ h ^ 2 → 1 ≤ t →
        Nonempty (CenterChart a₀ C C₁ Cp D (precU u) (lateM u h t) d (locN B u h t)
          (sketchRank Cr (precU u) (locN B u h t))) := by
  obtain ⟨B₁, h1⟩ := pr_chart a₀ ha
  obtain ⟨B, hB₁, hB₃, hB₂⟩ : ∃ B : ℝ, B₁ ≤ B ∧ 3 ≤ B ∧ B₂ ≤ B :=
    ⟨max (max B₁ 3) B₂, (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _), le_max_right _ _⟩
  obtain ⟨C, C₁, Cr, Cp, U₀, hCr, h2⟩ := h1 B D hB₁ hD
  obtain ⟨u₀, hu₀, h3⟩ := chart_par B Cr U₀ (by linarith)
  refine ⟨B, C, C₁, Cr, Cp, hB₃, hB₂, hCr, u₀, hu₀, fun u h d t hu hh hs hl hd ht => ?_⟩
  have hP := h3 u h d t hu hh hs hl hd ht
  generalize sketchRank Cr (precU u) (locN B u h t) = r at hP ⊢
  generalize locN B u h t = N at hP ⊢
  obtain ⟨Dom, Ret, Sk, b, Φ, τ, J, DomC, bC, Ψ, Λ, m1, m2, m3⟩ :=
    h2 _ _ _ _ _ _ hP (sqCtr N) (sqPt_ctr (0 : Anderson2D.Site 1) N).2
  have := charts_gauss (Sq (32 * N + 1))
  have := charts_gauss (Bd (32 * N + 1) × Fin r)
  obtain ⟨Y, y1, y2⟩ := sketch_fix _ _ m1.meas_ret m3.meas_test m1.discard m3.test_prob
  have e : ∀ x : ℝ, (3 : ENNReal) * ENNReal.ofReal x = ENNReal.ofReal (3 * x) := fun x => by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  rw [e] at y1 y2
  exact ⟨⟨Dom, Ret, Sk, b, Φ, τ, J, DomC, bC, Ψ, Λ, m1, m2, m3, Y, y1, y2⟩⟩

/-- The angle of the change from the time `r` near `i` to a late time, §39.1 [inw:33.1], is in the
range of the first rotation of (29.6) [eq:P31], and the times `3σ` are in the domain of the flow,
for every fixed `C₁` and `C`. -/
theorem chart_angle (C C₁ : ℝ) : ∃ u₀ : ℝ, 2 ≤ u₀ ∧ ∀ u : ℝ, u₀ ≤ u →
    3 * varDev u ≤ precU u ^ (-C) ∧ ∀ r t : ℝ, |r - insertTime u| ≤ 1 → r < t →
      ∃ α : ℝ, |α| ≤ (precU u ^ (-C₁)) ^ 2 ∧ Real.sin α = newAmp r t ∧
        Real.cos α = √(1 - newAmp r t ^ 2) := by
  have hC := abs_nonneg C
  have hC₁ := abs_nonneg C₁
  obtain ⟨u₀, h2, H⟩ := charts_rows (40 * |C₁| + 10 * |C| + 5) (by linarith)
  refine ⟨u₀, h2, fun u hu => ?_⟩
  obtain ⟨r1, -, r3, -, r5⟩ := H u hu
  have hL : 5 ≤ listCost u := by linarith
  have hL0 : 0 ≤ listCost u := by linarith
  have a1 := mul_nonneg hC hL0
  have a2 := mul_nonneg hC₁ hL0
  have a3 := mul_le_mul_of_nonneg_right (le_abs_self C) hL0
  have a4 := mul_le_mul_of_nonneg_right (le_abs_self C₁) hL0
  constructor
  · -- the times `3σ`
    rw [charts_rpow]
    calc 3 * varDev u ≤ Real.exp (listCost u) * Real.exp (-varCost u) :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (listCost u)])
            (Real.exp_pos _).le
      _ ≤ _ := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.2 (by linarith)
  · intro r t hr ht
    have hr' := (abs_le.1 hr).1
    have hr0 : 0 ≤ r := by linarith
    have hs0 : 0 ≤ newAmp r t := Real.sqrt_nonneg _
    have hs1 := charts_amp hr0 ht
    have hs2 : newAmp r t ≤ 1 := hs1.trans (Real.exp_le_one_iff.2 (by linarith))
    have hα0 : 0 ≤ Real.arcsin (newAmp r t) := Real.arcsin_nonneg.2 hs0
    have hsin := Real.sin_arcsin (by linarith) hs2
    refine ⟨Real.arcsin (newAmp r t), ?_, hsin, Real.cos_arcsin _⟩
    have b1 := Real.mul_le_sin hα0 (Real.arcsin_le_pi_div_two _)
    rw [hsin, div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos] at b1
    have b2 := mul_le_mul_of_nonneg_left Real.pi_le_four hs0
    have b3 : (precU u ^ (-C₁)) ^ 2 = Real.exp (-(20 * (C₁ * listCost u))) := by
      rw [charts_rpow, ← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    rw [abs_of_nonneg hα0, b3]
    calc Real.arcsin (newAmp r t) ≤ 2 * newAmp r t := by linarith
      _ ≤ Real.exp 1 * Real.exp (-r / 2) :=
          mul_le_mul (by linarith [Real.add_one_le_exp 1]) hs1 hs0 (Real.exp_pos _).le
      _ ≤ _ := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.2 (by linarith)

end AndersonEdge
