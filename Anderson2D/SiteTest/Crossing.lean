module

public import Anderson2D.SiteTest.Closure
public import Anderson2D.SiteTest.Entropy
public import Anderson2D.Grid.NoCrossing
public import Anderson2D.Grid.Param
public import Anderson2D.Grid.Trunc
public import Anderson2D.Flow.StopRun

/-!
# The crossing bound on the node grid

(7.4) on the frozen node sequence, conditional on the past at the start node: the six scalar
ratios cross their thresholds only with small probability, up to the grid failure `24e^{−N_g/2}`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Warm

noncomputable section

namespace Anderson2D.Probe

section Crossing

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type*} [∀ k, MeasurableSpace (Ωs k)]

/-- The frozen state at node `k₀ + j` of the frozen sequence. -/
def nodeState (E γ : ℝ) (g : GridNodes n) (guard : ℕ → Set (Site l → ℝ)) (x : ℝ) (k₀ : ℕ)
    (z₀ : GridSpace (Site l) n Ωs → Site l → ℝ) (ω : GridSpace (Site l) n Ωs) (j : ℕ) :
    RespData l :=
  stateData E γ ((frozenSeq g γ guard x k₀ z₀ ω j).2, gridTime g (k₀ + j))

end Crossing

/-- The frozen state at node `k₀ + j` of the frozen sequence for the base `H₀(ω)` and the
guard `guard (H₀(ω))`, both functions of the history. -/
def nodeState' {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type*}
    [∀ k, MeasurableSpace (Ωs k)]
    (H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ) (E γ : ℝ) (g : GridNodes n)
    (guard : Matrix (Site l) (Site l) ℂ → ℕ → Set (Site l → ℝ)) (x : ℝ) (k₀ : ℕ)
    (z₀ : GridSpace (Site l) n Ωs → Site l → ℝ) (ω : GridSpace (Site l) n Ωs) (j : ℕ) :
    RespData l :=
  stateData' (H0 ω) E γ ((frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω j).2, gridTime g (k₀ + j))

/-- The step caps of a functional `F(s, Z)` between the nodes `s ≤ s'` at `Z`: `C³` caps at
`s'` on the step ball, the time Taylor bound, the Laplacian and the gradient increments. -/
def StepCaps {ι : Type*} [Fintype ι] (F : ℝ → (ι → ℝ) → ℝ) (s s' : ℝ) (Z : ι → ℝ)
    (r K : ℝ) : Prop :=
  DerivCap (F s') Z r K ∧
    |F s' Z - F s Z - (s' - s) * deriv (fun t => F t Z) s| ≤ K * (s' - s) ^ 2 ∧
    |laplacianAt (F s') Z - laplacianAt (F s) Z| ≤ K * (s' - s) ∧
    ‖fderiv ℝ (F s') Z - fderiv ℝ (F s) Z‖ ≤ K * (s' - s)

/-! ### Node times and step variances -/

section GridFacts

variable {n : ℕ}

/-- The node times increase with the index. -/
private theorem crossing_time_mono (g : GridNodes n) {i j : ℕ} (hij : i ≤ j) :
    gridTime g i ≤ gridTime g j := by
  unfold gridTime
  exact g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n hij))

/-- The node times are nonnegative. -/
private theorem crossing_time_nonneg (g : GridNodes n) (i : ℕ) : 0 ≤ gridTime g i := by
  have h0 : gridTime g 0 = 0 := by
    have e : (⟨min 0 n, Nat.lt_succ_of_le (min_le_right 0 n)⟩ : Fin (n + 1)) = 0 :=
      Fin.ext (by simp)
    unfold gridTime
    rw [e, g.time_zero]
  rw [← h0]
  exact crossing_time_mono g (Nat.zero_le i)

/-- Up to the last node, the node time on `ℕ` is the node time. -/
private theorem crossing_time_of_le (g : GridNodes n) {m : ℕ} (hm : m ≤ n) :
    gridTime g m = g.time ⟨m, Nat.lt_succ_of_le hm⟩ := by
  unfold gridTime
  congr 1
  exact Fin.ext (min_eq_left hm)

/-- After the last node, the node time is constant. -/
private theorem crossing_time_of_ge (g : GridNodes n) {m : ℕ} (hm : n ≤ m) :
    gridTime g m = gridTime g n := by
  unfold gridTime
  congr 1
  exact Fin.ext (by simp [min_eq_right hm])

/-- The step variance is `β_{s_k} − β_{s_{k+1}}`. -/
private theorem crossing_stepVarN_eq (g : GridNodes n) (γ : ℝ) {k : ℕ} (hk : k < n) :
    g.stepVarN γ k = remVar γ (gridTime g k) - remVar γ (gridTime g (k + 1)) := by
  rw [GridNodes.stepVarN, dite_eq_left hk, GridNodes.stepVar, crossing_time_of_le g hk.le,
    crossing_time_of_le g hk]
  rfl

/-- After the last step, the step variance vanishes. -/
private theorem crossing_stepVarN_ge (g : GridNodes n) (γ : ℝ) {k : ℕ} (hk : n ≤ k) :
    g.stepVarN γ k = 0 := by
  rw [GridNodes.stepVarN, dite_eq_right (not_lt.2 hk)]

/-- A step is at most the mesh. -/
private theorem crossing_step_le_mesh (g : GridNodes n) (k : ℕ) :
    gridTime g (k + 1) - gridTime g k ≤ max g.mesh 0 := by
  by_cases hk : k < n
  · rw [crossing_time_of_le g hk, crossing_time_of_le g hk.le]
    refine le_trans ?_ (le_max_left _ _)
    exact le_ciSup (Finite.bddAbove_range
      (fun i : Fin n => g.time i.succ - g.time i.castSucc)) ⟨k, hk⟩
  · rw [crossing_time_of_ge g (not_lt.1 hk), crossing_time_of_ge g (by omega), sub_self]
    exact le_max_right _ _

/-- The step bounds `0 ≤ v_k ≤ β_{s_k}Δ_k`, `|β_{s_k}Δ_k − v_k| ≤ β_{s_k}Δ_k²` for `Δ_k ≤ 1`,
`β_{s_k} ≤ γ`. -/
private theorem crossing_stepVar_bounds (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ) (k : ℕ)
    (hΔ : gridTime g (k + 1) - gridTime g k ≤ 1) :
    0 ≤ g.stepVarN γ k ∧
      g.stepVarN γ k ≤ remVar γ (gridTime g k) * (gridTime g (k + 1) - gridTime g k) ∧
      |remVar γ (gridTime g k) * (gridTime g (k + 1) - gridTime g k) - g.stepVarN γ k| ≤
        remVar γ (gridTime g k) * (gridTime g (k + 1) - gridTime g k) ^ 2 ∧
      remVar γ (gridTime g k) ≤ γ := by
  set s := gridTime g k
  set Δ := gridTime g (k + 1) - gridTime g k with hΔdef
  have hΔ0 : 0 ≤ Δ := sub_nonneg.2 (crossing_time_mono g (Nat.le_succ k))
  have hs0 : 0 ≤ s := crossing_time_nonneg g k
  have hβ : remVar γ s ≤ γ := by
    unfold remVar
    have : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    nlinarith
  have hβ0 : 0 ≤ remVar γ s := (mul_pos hγ (Real.exp_pos _)).le
  by_cases hk : k < n
  · have hv : g.stepVarN γ k = remVar γ s * (1 - Real.exp (-Δ)) := by
      rw [crossing_stepVarN_eq g γ hk]
      have : gridTime g (k + 1) = s + Δ := by rw [hΔdef]; ring
      rw [this]
      unfold remVar
      rw [show -(s + Δ) = -s + -Δ by ring, Real.exp_add]
      ring
    have h1 : Real.exp (-Δ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h2 := Real.add_one_le_exp (-Δ)
    have h3 := Real.abs_exp_sub_one_sub_id_le (x := -Δ) (by rw [abs_neg, abs_of_nonneg hΔ0]; exact hΔ)
    refine ⟨?_, ?_, ?_, hβ⟩
    · rw [hv]; exact mul_nonneg hβ0 (by linarith)
    · rw [hv]; exact mul_le_mul_of_nonneg_left (by linarith) hβ0
    · rw [hv, show remVar γ s * Δ - remVar γ s * (1 - Real.exp (-Δ)) =
          remVar γ s * (Real.exp (-Δ) - 1 - -Δ) by ring, abs_mul, abs_of_nonneg hβ0]
      refine mul_le_mul_of_nonneg_left ?_ hβ0
      simpa using h3
  · have hΔz : Δ = 0 := by
      rw [hΔdef, crossing_time_of_ge g (not_lt.1 hk), crossing_time_of_ge g (by omega), sub_self]
    rw [crossing_stepVarN_ge g γ (not_lt.1 hk), hΔz]
    simp [hβ]

end GridFacts

/-! ### One frozen step -/

section Step

variable {ι : Type*} [Fintype ι] {n : ℕ} {Ωs : Fin (n + 1) → Type*}
  [∀ k, MeasurableSpace (Ωs k)]

/-- First-order Taylor remainder along a segment on which `f` is `C²` with `‖D²f‖ ≤ K`. -/
private theorem crossing_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (K : ℝ) (x y : E)
    (hc : ∀ u ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f (x + u • y))
    (hK : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ 2 f (x + u • y)‖ ≤ K) :
    |f (x + y) - f x - fderiv ℝ f x y| ≤ K * ‖y‖ ^ 2 / 2 := by
  set g : ℝ → ℝ := fun u => f (x + u • y) with hg
  set g' : ℝ → ℝ := fun u => fderiv ℝ f (x + u • y) y with hg'
  have hline : ∀ u : ℝ, HasDerivAt (fun u : ℝ => x + u • y) y u := fun u => by
    simpa using ((hasDerivAt_id u).smul_const y).const_add x
  have hd1 : ∀ u ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' u) u := fun u hu =>
    ((hc u hu).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt u (hline u)
  have hd2 : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt g' (fderiv ℝ (fderiv ℝ f) (x + u • y) y y) u := by
    intro u hu
    have h1 : DifferentiableAt ℝ (fderiv ℝ f) (x + u • y) :=
      ((hc u hu).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    exact (ContinuousLinearMap.apply ℝ ℝ y).hasFDerivAt.comp_hasDerivAt u
      (h1.hasFDerivAt.comp_hasDerivAt u (hline u))
  have hbound : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fderiv ℝ f) (x + u • y) y y‖ ≤ K * ‖y‖ ^ 2 := by
    intro u hu
    have h1 := (iteratedFDeriv ℝ 2 f (x + u • y)).le_opNorm (fun _ => y)
    rw [iteratedFDeriv_two_apply] at h1
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (hK u hu) (by positivity))
  have hg'le : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖g' u - g' 0‖ ≤ K * ‖y‖ ^ 2 * u := by
    intro u hu
    have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (hd2 t ht).hasDerivWithinAt) hbound (Set.left_mem_Icc.2 zero_le_one) hu
    rwa [sub_zero, Real.norm_of_nonneg hu.1] at h
  have hφ : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun u => g u - g 0 - u * g' 0) (g' u - g' 0) u := fun u hu =>
    (((hd1 u hu).sub_const (g 0)).sub ((hasDerivAt_id u).mul_const (g' 0))).congr_deriv
      (by ring)
  have hB : ∀ u : ℝ, HasDerivAt (fun u : ℝ => K * ‖y‖ ^ 2 * u ^ 2 / 2) (K * ‖y‖ ^ 2 * u) u :=
    fun u => (((hasDerivAt_pow 2 u).const_mul (K * ‖y‖ ^ 2)).div_const 2).congr_deriv
      (by push_cast; ring)
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := fun u => g u - g 0 - u * g' 0) (a := 0) (b := 1)
    (fun u hu => (hφ u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hφ u (Set.Ico_subset_Icc_self hu)).hasDerivWithinAt)
    (by simp) hB (fun u hu => hg'le u (Set.Ico_subset_Icc_self hu))
    (Set.right_mem_Icc.2 zero_le_one)
  simpa [hg, hg', Real.norm_eq_abs] using h

/-- A draw in the box of half-width `x`, scaled by `√v`, has sup norm at most `√v · x`. -/
private theorem crossing_norm_le (v : ℝ) {x : ℝ} (hx : 0 ≤ x) {w : ι → ℝ}
    (hw : ∀ y, |w y| ≤ x) : ‖Real.sqrt v • w‖ ≤ Real.sqrt v * x := by
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg v)]
  refine mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hx).2 fun y => ?_)
    (Real.sqrt_nonneg v)
  rw [Real.norm_eq_abs]
  exact hw y

/-- Under `DerivCap` on the step ball, the step remainder is at most `Kvx²/2` for a draw in the
box. -/
private theorem crossing_remainder {F : (ι → ℝ) → ℝ} {Z : ι → ℝ} {v x K : ℝ} (hv : 0 ≤ v)
    (hx : 0 ≤ x) (hF : DerivCap F Z (Real.sqrt v * x) K) {w : ι → ℝ} (hw : ∀ y, |w y| ≤ x) :
    |F (Z + Real.sqrt v • w) - F Z - Real.sqrt v * fderiv ℝ F Z w| ≤ K * v * x ^ 2 / 2 := by
  have hn := crossing_norm_le v hx hw
  have hseg : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      Z + u • (Real.sqrt v • w) ∈ Metric.closedBall Z (Real.sqrt v * x) := fun u hu => by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hu.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hu.2).trans hn
  have hK0 : 0 ≤ K := (norm_nonneg _).trans ((hF Z (Metric.mem_closedBall_self
    (mul_nonneg (Real.sqrt_nonneg v) hx))).2 1 (by simp))
  have h := crossing_segment F K Z (Real.sqrt v • w)
    (fun u hu => ((hF _ (hseg u hu)).1).of_le (by norm_num))
    (fun u hu => (hF _ (hseg u hu)).2 2 (by simp))
  rw [map_smul, smul_eq_mul] at h
  refine h.trans ?_
  have h2 : ‖Real.sqrt v • w‖ ^ 2 ≤ v * x ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt hv]
  have := mul_le_mul_of_nonneg_left h2 hK0
  linarith

/-- `DerivCap` bounds the first derivative at the center. -/
private theorem crossing_fderiv_le {F : (ι → ℝ) → ℝ} {Z : ι → ℝ} {r K : ℝ} (hr : 0 ≤ r)
    (hF : DerivCap F Z r K) : ‖fderiv ℝ F Z‖ ≤ K := by
  rw [← norm_iteratedFDeriv_one]
  exact (hF Z (Metric.mem_closedBall_self hr)).2 1 (by simp)

open scoped Classical in
/-- `DerivCap` bounds the Laplacian at the center by `|ι|K`. -/
private theorem crossing_lap_le {F : (ι → ℝ) → ℝ} {Z : ι → ℝ} {r K : ℝ} (hr : 0 ≤ r)
    (hF : DerivCap F Z r K) : |laplacianAt F Z| ≤ Fintype.card ι * K := by
  unfold laplacianAt
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ y : ι, |iteratedFDeriv ℝ 2 F Z (fun _ => Pi.single y 1)| ≤ K := fun y => by
    have h1 := (iteratedFDeriv ℝ 2 F Z).le_opNorm (fun _ => Pi.single y 1)
    have h0 : ‖(Pi.single y (1 : ℝ) : ι → ℝ)‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun z => ?_
      by_cases h : z = y
      · subst h; simp
      · simp [h]
    have h2 : ∏ _i : Fin 2, ‖(Pi.single y (1 : ℝ) : ι → ℝ)‖ ≤ 1 := by
      rw [Fin.prod_univ_two]
      nlinarith [norm_nonneg (Pi.single y (1 : ℝ) : ι → ℝ)]
    have h3 := (hF Z (Metric.mem_closedBall_self hr)).2 2 (by simp)
    rw [← Real.norm_eq_abs]
    refine h1.trans ?_
    calc ‖iteratedFDeriv ℝ 2 F Z‖ * ∏ i : Fin 2, ‖(fun _ => (Pi.single y 1 : ι → ℝ)) i‖
        ≤ K * 1 := mul_le_mul h3 h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _)
          ((norm_nonneg _).trans h3)
      _ = K := mul_one K
  calc ∑ y, |iteratedFDeriv ℝ 2 F Z (fun _ => Pi.single y 1)| ≤ ∑ _y : ι, K :=
        Finset.sum_le_sum fun y _ => this y
    _ = Fintype.card ι * K := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The standard Gaussian law on `ℝ^ι` is a probability measure. -/
private theorem crossing_stdGauss_prob : IsProbabilityMeasure (stdGauss ι) := by
  unfold stdGauss; infer_instance

/-- The box indicator is Borel. -/
private theorem crossing_boxInd_measurable (x : ℝ) : Measurable (boxInd (ι := ι) x) := by
  have hS : MeasurableSet {w : ι → ℝ | ∀ y, |w y| ≤ x} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun y =>
      measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply y)) measurable_const
  unfold boxInd
  exact Measurable.ite hS measurable_const measurable_const

/-- The box-truncated linear part has Gaussian mean zero. -/
private theorem crossing_box_mean (x : ℝ) (c : ι → ℝ) :
    ∫ w, boxInd x w * ∑ y, c y * w y ∂stdGauss ι = 0 := by
  have := crossing_stdGauss_prob (ι := ι)
  have hneg : MeasurePreserving (fun w : ι → ℝ => -w) (stdGauss ι) (stdGauss ι) := by
    have h1 : MeasurePreserving (fun t : ℝ => -t) (gaussianReal 0 1) (gaussianReal 0 1) :=
      ⟨measurable_neg, by rw [gaussianReal_map_neg, neg_zero]⟩
    exact measurePreserving_pi _ _ fun _ => h1
  have hemb : MeasurableEmbedding (fun w : ι → ℝ => -w) :=
    (MeasurableEquiv.neg (ι → ℝ)).measurableEmbedding
  have hodd : ∀ w : ι → ℝ, boxInd x (-w) * ∑ y, c y * (-w) y = -(boxInd x w * ∑ y, c y * w y) := by
    intro w
    have hb : boxInd x (-w) = boxInd x w := by
      unfold boxInd
      simp only [Pi.neg_apply, abs_neg]
    rw [hb]
    simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  have h := hneg.integral_comp hemb (fun w => boxInd x w * ∑ y, c y * w y)
  simp only [hodd, integral_neg] at h
  linarith

omit [Fintype ι] in
/-- The draw of step `k` is measurable for the past at node `k + 1`. -/
private theorem crossing_measurable_drawAt (k : ℕ) :
    Measurable[gridPast (k + 1)] (fun ω : GridSpace ι n Ωs => drawAt ω k) := by
  let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast (k + 1)
  by_cases h : k < n
  · simp only [drawAt, dite_eq_left h]
    exact Measurable.of_comap_le
      (le_sup_of_le_right (le_iSup₂_of_le (⟨k, h⟩ : Fin n) (Nat.lt_succ_self k) le_rfl))
  · simp only [drawAt, dite_eq_right h]
    exact measurable_const

/-- Freezing one step: for a past-measurable `Y` and a Borel `f` bounded along `Y`, the centered
value
`f(Y, g_k) − ∫ f(Y, w) dγ(w)` has conditional mean zero given the past at node `k`. -/
private theorem crossing_condZero (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (k : Fin n) {β : Type*} [MeasurableSpace β] (Y : GridSpace ι n Ωs → β)
    (hY : Measurable[gridPast k] Y) (f : β → (ι → ℝ) → ℝ) (hf : Measurable (Function.uncurry f))
    (C : ℝ) (hC : ∀ ω w, |f (Y ω) w| ≤ C) :
    (gridMeasure P)[fun ω => f (Y ω) (ω.2.1 k) - ∫ w, f (Y ω) w ∂stdGauss ι | gridPast k] =ᵐ[gridMeasure P] 0 := by
  have := crossing_stdGauss_prob (ι := ι)
  have : IsProbabilityMeasure (gridMeasure (ι := ι) P) := by unfold gridMeasure; infer_instance
  have hm := gridPast_le (ι := ι) (n := n) (Ωs := Ωs) k
  have hG : Measurable fun ω : GridSpace ι n Ωs => ω.2.1 k :=
    (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)
  have hint1 : Integrable (fun ω => f (Y ω) (ω.2.1 k)) (gridMeasure P) := by
    refine Integrable.of_bound (hf.comp ((hY.mono hm le_rfl).prodMk hG)).aestronglyMeasurable C
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs]
    exact hC _ _
  have hFm : StronglyMeasurable[gridPast k] fun ω => ∫ w, f (Y ω) w ∂stdGauss ι :=
    (hf.stronglyMeasurable.integral_prod_right' (ν := stdGauss ι)).comp_measurable hY
  have hint2 : Integrable (fun ω => ∫ w, f (Y ω) w ∂stdGauss ι) (gridMeasure P) := by
    refine Integrable.of_bound (hFm.mono hm).aestronglyMeasurable C (ae_of_all _ fun ω => ?_)
    refine (norm_integral_le_of_norm_le_const (C := C) (ae_of_all _ fun w => ?_)).trans
      (by simp)
    rw [Real.norm_eq_abs]; exact hC _ _
  have h1 := grid_freeze P k Y hY f hf hint1
  have h2 := condExp_of_stronglyMeasurable hm hFm hint2
  filter_upwards [condExp_sub hint1 hint2 (gridPast k), h1] with ω hω h1ω
  change (gridMeasure P)[(fun ω => f (Y ω) (ω.2.1 k)) -
    fun ω => ∫ w, f (Y ω) w ∂stdGauss ι | gridPast k] ω = 0
  rw [hω, Pi.sub_apply, h1ω, h2, sub_self]

/-- A continuous linear functional on `ℝ^ι` is `w ↦ ∑_y L(e_y)w_y`. -/
private theorem crossing_lin_sum [DecidableEq ι] (L : (ι → ℝ) →L[ℝ] ℝ) (w : ι → ℝ) :
    L w = ∑ y, L (Pi.single y 1) * w y := by
  conv_lhs => rw [← Finset.univ_sum_single w]
  rw [map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [show (Pi.single y (w y) : ι → ℝ) = w y • Pi.single y 1 by
    rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]

/-- The box `{|w_y| ≤ x}` is Borel. -/
private theorem crossing_box_meas (x : ℝ) : MeasurableSet {w : ι → ℝ | ∀ y, |w y| ≤ x} := by
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun y =>
    measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply y)) measurable_const

/-- The centered step of `e^u F'` minus the linear part `L₀`, at a draw `w`: at most
`e^uKvx²/2 + √v x((e^u − 1)K + KΔ)` when `‖DF'(Z) − L₀‖ ≤ KΔ`. -/
private theorem crossing_stepR [DecidableEq ι] {F' : (ι → ℝ) → ℝ} {Z : ι → ℝ} {v x K eu Δ : ℝ}
    (hv : 0 ≤ v) (hx : 0 ≤ x) (heu : 1 ≤ eu) (hcap : DerivCap F' Z (Real.sqrt v * x) K)
    (L0 : (ι → ℝ) →L[ℝ] ℝ) (hL : ‖fderiv ℝ F' Z - L0‖ ≤ K * Δ) (w : ι → ℝ) :
    |eu * ((if ∀ y, |w y| ≤ x then F' (Z + Real.sqrt v • w) else F' Z) - F' Z) -
        boxInd x w * Real.sqrt v * ∑ y, L0 (Pi.single y 1) * w y| ≤
      eu * K * v * x ^ 2 / 2 + Real.sqrt v * x * ((eu - 1) * K + K * Δ) := by
  have hr : 0 ≤ Real.sqrt v * x := mul_nonneg (Real.sqrt_nonneg v) hx
  have hK0 : 0 ≤ K := (norm_nonneg _).trans ((hcap Z (Metric.mem_closedBall_self hr)).2 1
    (by simp))
  have hD := crossing_fderiv_le hr hcap
  have hKΔ : 0 ≤ K * Δ := (norm_nonneg _).trans hL
  by_cases hw : ∀ y, |w y| ≤ x
  · rw [ite_eq_left hw, show boxInd x w = 1 from ite_eq_left hw, one_mul, ← crossing_lin_sum]
    have h1 := crossing_remainder hv hx hcap hw
    set D := fderiv ℝ F' Z
    have hwn : ‖w‖ ≤ x := (pi_norm_le_iff_of_nonneg hx).2 fun y => by
      rw [Real.norm_eq_abs]; exact hw y
    have h2 : |eu * D w - L0 w| ≤ ((eu - 1) * K + K * Δ) * x := by
      have e : eu * D w - L0 w = ((eu - 1) • D + (D - L0)) w := by
        simp only [add_apply, smul_apply, sub_apply, smul_eq_mul]
        ring
      rw [e, ← Real.norm_eq_abs]
      refine ((ContinuousLinearMap.le_opNorm _ w)).trans ?_
      refine mul_le_mul ?_ hwn (norm_nonneg _) (by nlinarith)
      refine (norm_add_le _ _).trans (add_le_add ?_ hL)
      rw [norm_smul, Real.norm_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_left hD (by linarith)
    have e2 : eu * (F' (Z + Real.sqrt v • w) - F' Z) - Real.sqrt v * L0 w =
        eu * (F' (Z + Real.sqrt v • w) - F' Z - Real.sqrt v * D w) +
          Real.sqrt v * (eu * D w - L0 w) := by ring
    rw [e2]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ eu)]
      have := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ eu)
      linarith
    · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg v)]
      have := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg v)
      linarith
  · rw [ite_eq_right hw, show boxInd x w = 0 from ite_eq_right hw, sub_self, mul_zero, zero_mul, zero_mul,
      sub_zero, abs_zero]
    have : 0 ≤ (eu - 1) * K + K * Δ := add_nonneg (mul_nonneg (by linarith) hK0) hKΔ
    have : 0 ≤ eu * K * v * x ^ 2 / 2 := by
      have := mul_nonneg (mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ eu) hK0) hv)
        (sq_nonneg x)
      linarith
    positivity

/-- The Gaussian mean of the centered step of `e^u F'` minus a linear part is at most
`e^u((v/2)ΔF'(Z) + K·taylorErr)`. -/
private theorem crossing_stepR_int [DecidableEq ι] {F' : (ι → ℝ) → ℝ} {Z : ι → ℝ}
    {v x K eu : ℝ} (hv : 0 ≤ v) (hx : 1 ≤ x) (heu : 0 ≤ eu) (hFm : Measurable F')
    (hcap : DerivCap F' Z (Real.sqrt v * x) K) (a : ι → ℝ) :
    ∫ w, (eu * ((if ∀ y, |w y| ≤ x then F' (Z + Real.sqrt v • w) else F' Z) - F' Z) -
        boxInd x w * Real.sqrt v * ∑ y, a y * w y) ∂stdGauss ι ≤
      eu * (v / 2 * laplacianAt F' Z + K * taylorErr (Fintype.card ι) v x) := by
  have := crossing_stdGauss_prob (ι := ι)
  have hx0 : 0 ≤ x := by linarith
  have hr : 0 ≤ Real.sqrt v * x := mul_nonneg (Real.sqrt_nonneg v) hx0
  have hK0 : 0 ≤ K := (norm_nonneg _).trans ((hcap Z (Metric.mem_closedBall_self hr)).2 1
    (by simp))
  have hbox := crossing_box_meas (ι := ι) x
  have hfm : Measurable fun w : ι → ℝ =>
      if ∀ y, |w y| ≤ x then F' (Z + Real.sqrt v • w) else F' Z :=
    Measurable.ite hbox (hFm.comp (by fun_prop)) measurable_const
  -- the frozen increment is bounded
  have hb1 : ∀ w : ι → ℝ, |(if ∀ y, |w y| ≤ x then F' (Z + Real.sqrt v • w) else F' Z) - F' Z| ≤
      K * v * x ^ 2 / 2 + Real.sqrt v * (K * x) := by
    intro w
    by_cases hw : ∀ y, |w y| ≤ x
    · rw [ite_eq_left hw]
      have h1 := crossing_remainder hv hx0 hcap hw
      have hwn : ‖w‖ ≤ x := (pi_norm_le_iff_of_nonneg hx0).2 fun y => by
        rw [Real.norm_eq_abs]; exact hw y
      have h2 : |fderiv ℝ F' Z w| ≤ K * x := by
        rw [← Real.norm_eq_abs]
        exact (ContinuousLinearMap.le_opNorm _ w).trans
          (mul_le_mul (crossing_fderiv_le hr hcap) hwn (norm_nonneg _) hK0)
      have e : F' (Z + Real.sqrt v • w) - F' Z = (F' (Z + Real.sqrt v • w) - F' Z -
          Real.sqrt v * fderiv ℝ F' Z w) + Real.sqrt v * fderiv ℝ F' Z w := by ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add h1 ?_)
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg v)]
      exact mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg v)
    · rw [ite_eq_right hw, sub_self, abs_zero]
      have := mul_nonneg (mul_nonneg hK0 hv) (sq_nonneg x)
      have := mul_nonneg (Real.sqrt_nonneg v) (mul_nonneg hK0 hx0)
      linarith
  have hi1 : Integrable (fun w : ι → ℝ =>
      eu * ((if ∀ y, |w y| ≤ x then F' (Z + Real.sqrt v • w) else F' Z) - F' Z)) (stdGauss ι) :=
    ((Integrable.of_bound (hfm.sub measurable_const).aestronglyMeasurable _
      (ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact hb1 w))).const_mul eu
  have hlin : Measurable fun w : ι → ℝ => boxInd x w * ∑ y, a y * w y :=
    (crossing_boxInd_measurable x).mul
      (Finset.measurable_sum _ fun y _ => measurable_const.mul (measurable_pi_apply y))
  have hi2 : Integrable (fun w : ι → ℝ => boxInd x w * Real.sqrt v * ∑ y, a y * w y)
      (stdGauss ι) := by
    have hb : ∀ w : ι → ℝ, |boxInd x w * ∑ y, a y * w y| ≤ ∑ y, |a y| * x := by
      intro w
      by_cases hw : ∀ y, |w y| ≤ x
      · rw [show boxInd x w = 1 from ite_eq_left hw, one_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hw y) (abs_nonneg _)
      · rw [show boxInd x w = 0 from ite_eq_right hw, zero_mul, abs_zero]
        exact Finset.sum_nonneg fun y _ => mul_nonneg (abs_nonneg _) hx0
    have h := (Integrable.of_bound (μ := stdGauss ι) hlin.aestronglyMeasurable _
      (ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact hb w)).const_mul (Real.sqrt v)
    refine h.congr (ae_of_all _ fun w => ?_)
    simp only
    ring
  rw [integral_sub hi1 hi2]
  have hz : ∫ w, boxInd x w * Real.sqrt v * ∑ y, a y * w y ∂stdGauss ι = 0 := by
    have e : (fun w : ι → ℝ => boxInd x w * Real.sqrt v * ∑ y, a y * w y) =
        fun w => Real.sqrt v * (boxInd x w * ∑ y, a y * w y) := funext fun w => by ring
    rw [e, integral_const_mul, crossing_box_mean, mul_zero]
  rw [hz, sub_zero, integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ heu
  -- the frozen Gaussian step
  set U : Set (ι → ℝ) := {z | ContDiffAt ℝ 3 F' z} with hU
  have hUo : IsOpen U := isOpen_iff_mem_nhds.2 fun z hz => hz.eventually (by simp)
  have hFU : ContDiffOn ℝ 3 F' U := fun z hz => hz.contDiffWithinAt
  have hball : Metric.closedBall Z (Real.sqrt v * x) ⊆ U := fun z hz => (hcap z hz).1
  have hT := gaussStep_taylor hUo hFU Z hv hx hball fun z hz => (hcap z hz).2
  have hint : Integrable (fun w : ι → ℝ =>
      if ∀ y, |w y| ≤ x then F' (Z + Real.sqrt v • w) else F' Z) (stdGauss ι) := by
    refine (Integrable.of_bound hfm.aestronglyMeasurable (K * v * x ^ 2 / 2 +
      Real.sqrt v * (K * x) + |F' Z|) (ae_of_all _ fun w => ?_))
    rw [Real.norm_eq_abs]
    have := hb1 w
    have := abs_sub_abs_le_abs_sub (if ∀ y, |w y| ≤ x then F' (Z + Real.sqrt v • w) else F' Z)
      (F' Z)
    linarith
  rw [integral_sub hint (integrable_const (μ := stdGauss ι) (F' Z)), integral_const,
    probReal_univ, one_smul]
  have key : ∫ w, (if ∀ y, |w y| ≤ x then F' (Z + Real.sqrt v • w) else F' Z) ∂stdGauss ι -
      F' Z - v / 2 * laplacianAt F' Z ≤ K * taylorErr (Fintype.card ι) v x := by
    convert (abs_le.1 hT).2 using 4
    funext w
    by_cases hw : ∀ y, |w y| ≤ x
    · rw [ite_eq_left hw, ite_eq_left (show w ∈ gaussFreezeSet x from hw)]
    · rw [ite_eq_right hw, ite_eq_right (show w ∉ gaussFreezeSet x from hw)]
  linarith

open Filter Topology in
/-- A partial derivative of a jointly Borel family, on a measurable set where it exists, is
measurable (limit of difference quotients). -/
private theorem crossing_meas_grad {κ Ω : Type*} [DecidableEq ι] [MeasurableSpace κ] (m : MeasurableSpace Ω)
    (Φ : κ → (ι → ℝ) → ℝ) (hΦ : Measurable fun q : κ × (ι → ℝ) => Φ q.1 q.2)
    (ζ : Ω → κ) (Z : Ω → ι → ℝ) (hζ : Measurable[m] ζ) (hZ : Measurable[m] Z) (C : Set Ω)
    (hC : MeasurableSet[m] C) (hd : ∀ ω ∈ C, DifferentiableAt ℝ (Φ (ζ ω)) (Z ω)) (y : ι) :
    Measurable[m] (C.indicator fun ω => fderiv ℝ (Φ (ζ ω)) (Z ω) (Pi.single y 1)) := by
  let _ : MeasurableSpace Ω := m
  set g : ℕ → Ω → ℝ := fun N => C.indicator fun ω => ((N : ℝ) + 1) *
    (Φ (ζ ω) (Z ω + (1 / ((N : ℝ) + 1)) • Pi.single y 1) - Φ (ζ ω) (Z ω)) with hg
  refine measurable_of_tendsto_metrizable (f := g) (fun N => ?_) (tendsto_pi_nhds.2 fun ω => ?_)
  · refine Measurable.indicator ?_ hC
    exact measurable_const.mul ((hΦ.comp (hζ.prodMk (hZ.add measurable_const))).sub
      (hΦ.comp (hζ.prodMk hZ)))
  · by_cases hω : ω ∈ C
    · simp only [hg, Set.indicator_of_mem hω]
      have hD : HasDerivAt (fun t : ℝ => Φ (ζ ω) (Z ω + t • Pi.single y 1))
          (fderiv ℝ (Φ (ζ ω)) (Z ω) (Pi.single y 1)) 0 := by
        have hl : HasDerivAt (fun t : ℝ => Z ω + t • (Pi.single y 1 : ι → ℝ))
            (Pi.single y 1) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
            (Pi.single y (1 : ℝ) : ι → ℝ)).const_add (Z ω)
        exact (hd ω hω).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
      have hs := hD.tendsto_slope_zero
      have ht : Tendsto (fun N : ℕ => 1 / ((N : ℝ) + 1)) atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
          Eventually.of_forall fun N => by
            simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; positivity⟩
      refine (hs.comp ht).congr fun N => ?_
      simp only [Function.comp_apply, zero_add, smul_eq_mul, one_div, inv_inv, zero_smul, add_zero]
    · simp only [hg, Set.indicator_of_notMem hω]
      exact tendsto_const_nhds

end Step

/-! ### The step budget -/

/-- The drift error of one step: the frozen mean `φ`, the time Taylor bound and the Laplacian
increment give `φ + e^uF' − F − Δ(κF + D + (β/2)L)` at most the step budget. -/
private theorem crossing_step_ee (F F' D L L' Δ v β K d κ j φ TE : ℝ)
    (hT : |F' - F - Δ * D| ≤ K * Δ ^ 2) (hLL : |L' - L| ≤ K * Δ) (hL' : |L'| ≤ d * K)
    (hΔ0 : 0 ≤ Δ) (hv0 : 0 ≤ v) (hvβ : |β * Δ - v| ≤ β * Δ ^ 2) (hβ0 : 0 ≤ β) (hκ : 0 ≤ κ)
    (hF : F < 1) (hD : D + β / 2 * L ≤ j / 8)
    (hφ : φ ≤ Real.exp (κ * Δ) * (v / 2 * L' + K * TE)) :
    φ + (Real.exp (κ * Δ) * F' - F) - Δ * (κ * F + D + β / 2 * L) ≤
      Real.exp (κ * Δ) * K * TE + (Real.exp (κ * Δ) - 1) * (v / 2) * (d * K) + v / 2 * (K * Δ) +
        β * Δ ^ 2 / 2 * (d * K + K * Δ) +
        (Real.exp (κ * Δ) - 1 - κ * Δ) * (1 + Δ * (j / 8 + β / 2 * (d * K + K * Δ)) + K * Δ ^ 2) +
        κ * Δ * (Δ * (j / 8 + β / 2 * (d * K + K * Δ))) + κ * Δ * (K * Δ ^ 2) + K * Δ ^ 2 := by
  set eu := Real.exp (κ * Δ)
  set u := κ * Δ
  set Dm := j / 8 + β / 2 * (d * K + K * Δ)
  have hu : 0 ≤ u := mul_nonneg hκ hΔ0
  have heu1 : u + 1 ≤ eu := Real.add_one_le_exp u
  have hL : |L| ≤ d * K + K * Δ := by
    have := abs_sub_abs_le_abs_sub L' L
    rw [abs_sub_comm L' L] at hLL
    have h2 := abs_sub_abs_le_abs_sub L L'
    linarith
  have hDm : D ≤ Dm := by
    have h1 : -(β / 2 * L) ≤ β / 2 * |L| := by
      have := neg_abs_le L
      nlinarith
    have h2 : β / 2 * |L| ≤ β / 2 * (d * K + K * Δ) := mul_le_mul_of_nonneg_left hL (by linarith)
    simp only [Dm]
    linarith
  have hT' := abs_le.1 hT
  have hF'up : F' ≤ 1 + Δ * Dm + K * Δ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hDm hΔ0
    linarith
  have e1 : (eu - 1) * (v / 2) * L' ≤ (eu - 1) * (v / 2) * (d * K) :=
    mul_le_mul_of_nonneg_left ((le_abs_self L').trans hL') (by nlinarith)
  have e2 : v / 2 * (L' - L) ≤ v / 2 * (K * Δ) :=
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans hLL) (by linarith)
  have e3 : (v - β * Δ) / 2 * L ≤ β * Δ ^ 2 / 2 * (d * K + K * Δ) := by
    have h1 : (v - β * Δ) / 2 * L ≤ |v - β * Δ| / 2 * |L| := by
      refine (le_abs_self _).trans (le_of_eq ?_)
      rw [abs_mul, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    have h2 : |v - β * Δ| / 2 * |L| ≤ β * Δ ^ 2 / 2 * |L| := by
      rw [abs_sub_comm] at hvβ
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have h3 : β * Δ ^ 2 / 2 * |L| ≤ β * Δ ^ 2 / 2 * (d * K + K * Δ) :=
      mul_le_mul_of_nonneg_left hL (by positivity)
    linarith
  have e4 : (eu - 1 - u) * F' ≤ (eu - 1 - u) * (1 + Δ * Dm + K * Δ ^ 2) :=
    mul_le_mul_of_nonneg_left hF'up (by linarith)
  have e5 : u * (F' - F) ≤ u * (Δ * Dm) + u * (K * Δ ^ 2) := by
    have h1 : F' - F ≤ Δ * Dm + K * Δ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hDm hΔ0
      linarith
    have := mul_le_mul_of_nonneg_left h1 hu
    linarith
  have e6 : eu * (v / 2 * L' + K * TE) = eu * K * TE + (eu - 1) * (v / 2) * L' + v / 2 * L' := by
    ring
  have key : φ + (eu * F' - F) - Δ * (κ * F + D + β / 2 * L) ≤
      eu * K * TE + (eu - 1) * (v / 2) * L' + v / 2 * (L' - L) + (v - β * Δ) / 2 * L +
        (eu - 1 - u) * F' + u * (F' - F) + (F' - F - Δ * D) := by
    have : Δ * (κ * F) = u * F := by simp only [u]; ring
    nlinarith
  linarith

/-! ### The ratios: measurability and smoothness -/

section Ratios

variable {l : ℕ} [NeZero l]

/-- At a state of the root domain of `H₀ + diag Z` the root field is a positive root. -/
private theorem crossing_posRoot {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) {E γ : ℝ}
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E γ) :
    IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) (rootField' H0 E γ p) := by
  obtain ⟨ν, q, hν⟩ := hp
  exact (rootField_eq' hH hν hγ).2 ▸ hν.1

/-- The output in orientation `o` is Borel in the base, the probe and the potential at a fixed
time. -/
private theorem crossing_meas_out (E γ s : ℝ) (hγ : 0 < γ) (o : Bool) :
    Measurable fun q : ({M : Matrix (Site l) (Site l) ℂ // RealSym M} × (Site l → ℂ)) ×
        (Site l → ℝ) => probeOut o (stateData' q.1.1.1 E γ (q.2, s)) q.1.2 := by
  obtain ⟨-, hr0, hG0⟩ := rootField_smooth' (l := l) E γ hγ
  have hφ : Measurable fun q : ({M : Matrix (Site l) (Site l) ℂ // RealSym M} ×
      (Site l → ℂ)) × (Site l → ℝ) => (q.1.1, (q.2, s)) :=
    (measurable_fst.comp measurable_fst).prodMk (measurable_snd.prodMk measurable_const)
  have hG : Measurable fun q : ({M : Matrix (Site l) (Site l) ℂ // RealSym M} ×
      (Site l → ℂ)) × (Site l → ℝ) => stateG' q.1.1.1 E γ (q.2, s) := by
    have h := hG0.comp hφ
    exact h
  have hr : Measurable fun q : ({M : Matrix (Site l) (Site l) ℂ // RealSym M} ×
      (Site l → ℂ)) × (Site l → ℝ) => rootField' q.1.1.1 E γ (q.2, s) := by
    have h := hr0.comp hφ
    exact h
  have hGe : ∀ a b, Measurable fun q : ({M : Matrix (Site l) (Site l) ℂ // RealSym M} ×
      (Site l → ℂ)) × (Site l → ℝ) => stateG' q.1.1.1 E γ (q.2, s) a b :=
    fun a b => (measurable_pi_apply b).comp ((measurable_pi_apply a).comp hG)
  have hre : ∀ a, Measurable fun q : ({M : Matrix (Site l) (Site l) ℂ // RealSym M} ×
      (Site l → ℂ)) × (Site l → ℝ) => rootField' q.1.1.1 E γ (q.2, s) a :=
    fun a => (measurable_pi_apply a).comp hr
  have hζ : ∀ a, Measurable fun q : ({M : Matrix (Site l) (Site l) ℂ // RealSym M} ×
      (Site l → ℂ)) × (Site l → ℝ) => q.1.2 a :=
    fun a => (measurable_pi_apply a).comp (measurable_snd.comp measurable_fst)
  refine measurable_pi_iff.2 fun x => ?_
  cases o
  · simp only [probeOut, Bool.false_eq_true, ite_false, probeZhat, Matrix.mulVec, dotProduct,
      conjTranspose_apply, RespData.h, RespData.y, stateData']
    fun_prop
  · simp only [probeOut, ite_true, probeZ, Matrix.mulVec, dotProduct, RespData.h, RespData.y,
      stateData']
    fun_prop

/-- The masses are Borel in the base and the potential at a fixed time. -/
private theorem crossing_meas_mass (E γ s : ℝ) (hγ : 0 < γ) :
    Measurable fun q : ({M : Matrix (Site l) (Site l) ℂ // RealSym M} × (Site l → ℂ)) ×
        (Site l → ℝ) => (stateData' q.1.1.1 E γ (q.2, s)).mass := by
  obtain ⟨-, hr0, -⟩ := rootField_smooth' (l := l) E γ hγ
  have hφ : Measurable fun q : ({M : Matrix (Site l) (Site l) ℂ // RealSym M} ×
      (Site l → ℂ)) × (Site l → ℝ) => (q.1.1, (q.2, s)) :=
    (measurable_fst.comp measurable_fst).prodMk (measurable_snd.prodMk measurable_const)
  have hr : Measurable fun q : ({M : Matrix (Site l) (Site l) ℂ // RealSym M} ×
      (Site l → ℂ)) × (Site l → ℝ) => rootField' q.1.1.1 E γ (q.2, s) := by
    have h := hr0.comp hφ
    exact h
  refine measurable_pi_iff.2 fun x => ?_
  simp only [RespData.mass, RespData.h, RespData.y, stateData']
  have := (measurable_pi_apply x).comp hr
  fun_prop

/-- The scaled distance `ρ_ab = dist(a, b)·√h` at a state. -/
private theorem crossing_rhoEq (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ)
    (p : (Site l → ℝ) × ℝ) :
    (stateData' H0 E γ p).rho =
      fun a b => (torusDist a b : ℝ) * Real.sqrt (remVar γ p.2 / (1 / γ)) := by
  funext a b
  simp only [RespData.rho, RespData.h, stateData']

/-- The scaled distance to `B` does not depend on the potential or the base. -/
private theorem crossing_rhoSet_const (H0 : Matrix (Site l) (Site l) ℂ) (E γ s : ℝ)
    (B : Finset (Site l)) (Z : Site l → ℝ) :
    rhoSet (stateData' H0 E γ (Z, s)) B = rhoSet (stateData' 0 E γ (0, s)) B := by
  funext x
  unfold rhoSet
  rw [crossing_rhoEq, crossing_rhoEq]

/-- `Y₀` of (7.3) is Borel in the base, the probe and the potential at a fixed time. -/
private theorem crossing_meas_Y0 (E γ H f s : ℝ) (hγ : 0 < γ) (B : Finset (Site l)) (o : Bool) :
    Measurable fun q : ({M : Matrix (Site l) (Site l) ℂ // RealSym M} × (Site l → ℂ)) ×
        (Site l → ℝ) => Y0Fun' q.1.1.1 E γ H f B q.1.2 o s q.2 := by
  have hz := crossing_meas_out (l := l) E γ s hγ o
  have hm := crossing_meas_mass (l := l) E γ s hγ
  have e : (fun q : ({M : Matrix (Site l) (Site l) ℂ // RealSym M} × (Site l → ℂ)) ×
      (Site l → ℝ) => Y0Fun' q.1.1.1 E γ H f B q.1.2 o s q.2) = fun q =>
      ((∑ x, (fun _ => (1 : ℝ)) x ^ 4 *
          ‖probeOut o (stateData' q.1.1.1 E γ (q.2, s)) q.1.2 x‖ ^ 4 /
          (stateData' q.1.1.1 E γ (q.2, s)).mass x) +
        ∑ x, (fun x => (Real.exp ((s - f) / 4) * rhoSet (stateData' 0 E γ (0, s)) B x) ^ 30) x ^ 4 *
          ‖probeOut o (stateData' q.1.1.1 E γ (q.2, s)) q.1.2 x‖ ^ 4 /
          (stateData' q.1.1.1 E γ (q.2, s)).mass x) /
        (H * (∑ x, ‖probeOut o (stateData' q.1.1.1 E γ (q.2, s)) q.1.2 x‖ ^ 2) ^ 2) := by
    funext q
    simp only [Y0Fun', ratioY0, probeF, sqSum, crossing_rhoSet_const q.1.1.1 E γ s B q.2]
  rw [e]
  have hz' : ∀ x, Measurable fun q : ({M : Matrix (Site l) (Site l) ℂ // RealSym M} ×
      (Site l → ℂ)) × (Site l → ℝ) =>
      probeOut o (stateData' q.1.1.1 E γ (q.2, s)) q.1.2 x :=
    fun x => (measurable_pi_apply x).comp hz
  have hm' : ∀ x, Measurable fun q : ({M : Matrix (Site l) (Site l) ℂ // RealSym M} ×
      (Site l → ℂ)) × (Site l → ℝ) => (stateData' q.1.1.1 E γ (q.2, s)).mass x :=
    fun x => (measurable_pi_apply x).comp hm
  fun_prop

/-- `Y_m` of (7.3) with a constant weight value is Borel in the base, the probe and the
potential. -/
private theorem crossing_meas_Ym (E γ f c s : ℝ) (m : ℕ) (hγ : 0 < γ) (B : Finset (Site l))
    (o : Bool) :
    Measurable fun q : ({M : Matrix (Site l) (Site l) ℂ // RealSym M} × (Site l → ℂ)) ×
        (Site l → ℝ) => YmFun' q.1.1.1 E γ f c m B q.1.2 o s q.2 := by
  have hz := crossing_meas_out (l := l) E γ s hγ o
  have hm := crossing_meas_mass (l := l) E γ s hγ
  have e : (fun q : ({M : Matrix (Site l) (Site l) ℂ // RealSym M} × (Site l → ℂ)) ×
      (Site l → ℝ) => YmFun' q.1.1.1 E γ f c m B q.1.2 o s q.2) = fun q =>
      (∑ x, (fun x => (c * Real.exp ((s - f) / 4) * rhoSet (stateData' 0 E γ (0, s)) B x) ^ m) x ^ 4 *
          ‖probeOut o (stateData' q.1.1.1 E γ (q.2, s)) q.1.2 x‖ ^ 4 /
          (stateData' q.1.1.1 E γ (q.2, s)).mass x) /
        (∑ x, ‖probeOut o (stateData' q.1.1.1 E γ (q.2, s)) q.1.2 x‖ ^ 2) ^ 2 := by
    funext q
    simp only [YmFun', ratioYm, probeF, sqSum, crossing_rhoSet_const q.1.1.1 E γ s B q.2]
  rw [e]
  have hz' : ∀ x, Measurable fun q : ({M : Matrix (Site l) (Site l) ℂ // RealSym M} ×
      (Site l → ℂ)) × (Site l → ℝ) =>
      probeOut o (stateData' q.1.1.1 E γ (q.2, s)) q.1.2 x :=
    fun x => (measurable_pi_apply x).comp hz
  have hm' : ∀ x, Measurable fun q : ({M : Matrix (Site l) (Site l) ℂ // RealSym M} ×
      (Site l → ℂ)) × (Site l → ℝ) => (stateData' q.1.1.1 E γ (q.2, s)).mass x :=
    fun x => (measurable_pi_apply x).comp hm
  fun_prop

/-- The scaled distance to `B` is `dist(x, B)·γe^{−s/2}`. -/
private theorem crossing_rhoSet_formula (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ) (hγ : 0 < γ)
    (p : (Site l → ℝ) × ℝ) (B : Finset (Site l)) (x : Site l) :
    rhoSet (stateData' H0 E γ p) B x =
      (if h : B.Nonempty then B.inf' h (fun b => (torusDist x b : ℝ)) else 0) *
        (γ * Real.exp (-(p.2 / 2))) := by
  have hs : Real.sqrt (remVar γ p.2 / (1 / γ)) = γ * Real.exp (-(p.2 / 2)) := by
    have e : remVar γ p.2 / (1 / γ) = (γ * Real.exp (-(p.2 / 2))) ^ 2 := by
      unfold remVar
      rw [mul_pow, ← Real.exp_natCast_mul]
      field_simp
      ring_nf
    rw [e, Real.sqrt_sq (by positivity)]
  unfold rhoSet
  rw [crossing_rhoEq]
  simp only [hs]
  split_ifs with hB
  · rw [Finset.apply_inf'_eq_inf'_comp hB (fun t => t * (γ * Real.exp (-(p.2 / 2))))
      fun a b => min_mul_of_nonneg _ _ (by positivity)]
    rfl
  · simp

/-- The masses are positive on the root domain of `H₀ + diag Z`. -/
private theorem crossing_mass_pos {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) (E γ : ℝ)
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E γ) (x : Site l) :
    0 < (stateData' H0 E γ p).mass x := by
  have hy : 0 < (rootField' H0 E γ p x).im := (crossing_posRoot hH hγ hp).2.2 x
  have : (stateData' H0 E γ p).mass x =
      remVar γ p.2 / (1 / γ) * (rootField' H0 E γ p x).im ^ 2 := by
    simp only [RespData.mass, RespData.h, RespData.y, stateData']
  rw [this]
  unfold remVar
  positivity

/-- The outputs are `C²` at a state of the root domain of `H₀ + diag Z`. -/
private theorem crossing_out_smooth {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    (E γ : ℝ) (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E γ)
    (ζ : Site l → ℂ) (o : Bool) (x : Site l) :
    ContDiffAt ℝ 2 (fun p' => probeOut o (stateData' H0 E γ p') ζ x) p := by
  obtain ⟨-, -, -, -, h1, h2⟩ := stateData_contDiff' hH hγ hp ζ x x
  cases o
  · simpa [probeOut] using h2
  · simpa [probeOut] using h1

/-- `|w|⁴` and `|w|²` are `C²` along a `C²` complex function. -/
private theorem crossing_norm4_smooth {p : (Site l → ℝ) × ℝ} {w : (Site l → ℝ) × ℝ → ℂ}
    (hw : ContDiffAt ℝ 2 w p) :
    ContDiffAt ℝ 2 (fun p' => ‖w p'‖ ^ 4) p ∧ ContDiffAt ℝ 2 (fun p' => ‖w p'‖ ^ 2) p := by
  have hre : ContDiffAt ℝ 2 (fun p' => (w p').re) p := Complex.reCLM.contDiff.contDiffAt.comp p hw
  have him : ContDiffAt ℝ 2 (fun p' => (w p').im) p := Complex.imCLM.contDiff.contDiffAt.comp p hw
  have e2 : (fun p' => ‖w p'‖ ^ 2) = fun p' => (w p').re ^ 2 + (w p').im ^ 2 := by
    funext p'
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have e4 : (fun p' => ‖w p'‖ ^ 4) = fun p' => ((w p').re ^ 2 + (w p').im ^ 2) ^ 2 := by
    funext p'
    rw [show ‖w p'‖ ^ 4 = (‖w p'‖ ^ 2) ^ 2 by ring, Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [e2, e4]
  exact ⟨((hre.pow 2).add (him.pow 2)).pow 2, (hre.pow 2).add (him.pow 2)⟩

/-- `F_v` and `R` are `C²` at a state of the root domain of `H₀ + diag Z` for a smooth
multiplier `v(s)`. -/
private theorem crossing_probeF_smooth {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    (E γ : ℝ) (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E γ)
    (ζ : Site l → ℂ) (o : Bool) (V : ℝ → Site l → ℝ) (hV : ∀ x, ContDiff ℝ 2 fun s => V s x) :
    ContDiffAt ℝ 2 (fun p' => probeF (stateData' H0 E γ p') (V p'.2)
      (probeOut o (stateData' H0 E γ p') ζ)) p ∧
    ContDiffAt ℝ 2 (fun p' => sqSum (probeOut o (stateData' H0 E γ p') ζ)) p := by
  constructor
  · unfold probeF
    refine ContDiffAt.sum fun x _ => ?_
    have hmass := (stateData_contDiff' hH hγ hp ζ x x).2.2.1
    have hVx : ContDiffAt ℝ 2 (fun p' : (Site l → ℝ) × ℝ => V p'.2 x) p :=
      ((hV x).comp contDiff_snd).contDiffAt
    exact ((hVx.pow 4).mul (crossing_norm4_smooth
      (crossing_out_smooth hH E γ hγ hp ζ o x)).1).div hmass
      (crossing_mass_pos hH E γ hγ hp x).ne'
  · unfold sqSum
    exact ContDiffAt.sum fun x _ =>
      (crossing_norm4_smooth (crossing_out_smooth hH E γ hγ hp ζ o x)).2

/-- For a real `C²` functional, `Re 𝓛F = ∂_sF + (β/2)ΔF`. -/
private theorem crossing_gen_re {γ : ℝ} {F : (Site l → ℝ) × ℝ → ℝ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) :
    (gen γ (fun p' => ((F p' : ℝ) : ℂ)) p).re =
      deriv (fun s => F (p.1, s)) p.2 + remVar γ p.2 / 2 * laplacianAt (fun Z => F (Z, p.2)) p.1 := by
  have hs : HasDerivAt (fun s => F (p.1, s)) (deriv (fun s => F (p.1, s)) p.2) p.2 :=
    ((hF.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
      (by norm_num)).hasDerivAt
  have hZ : ContDiffAt ℝ 2 (fun Z => F (Z, p.2)) p.1 :=
    hF.comp p.1 (contDiffAt_id.prodMk contDiffAt_const)
  have hit : iteratedFDeriv ℝ 2 (fun Z => ((F (Z, p.2) : ℝ) : ℂ)) p.1 =
      Complex.ofRealCLM.compContinuousMultilinearMap
        (iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2)) p.1) :=
    Complex.ofRealCLM.iteratedFDeriv_comp_left hZ le_rfl
  simp only [gen]
  rw [hs.ofReal_comp.deriv, hit]
  simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
    Complex.ofRealCLM_apply, Complex.add_re, Complex.ofReal_re, Complex.re_sum,
    Complex.re_ofReal_mul]
  unfold laplacianAt
  congr 2
  refine Finset.sum_congr rfl fun y _ => ?_
  congr 1
  funext i z
  simp only [Pi.single_apply]
  congr

/-- For a real functional, `|n_jF|² = β(∂_jF)²`. -/
private theorem crossing_noise_eq {γ : ℝ} (hγ : 0 < γ) {F : (Site l → ℝ) × ℝ → ℝ} {p : (Site l → ℝ) × ℝ}
    (hF : DifferentiableAt ℝ (fun Z => F (Z, p.2)) p.1) (j : Site l) :
    ‖noiseCoef γ (fun p' => ((F p' : ℝ) : ℂ)) p j‖ ^ 2 =
      remVar γ p.2 * (fderiv ℝ (fun Z => F (Z, p.2)) p.1 (Pi.single j 1)) ^ 2 := by
  have h : fderiv ℝ (fun Z => ((F (Z, p.2) : ℝ) : ℂ)) p.1 =
      Complex.ofRealCLM.comp (fderiv ℝ (fun Z => F (Z, p.2)) p.1) :=
    (Complex.ofRealCLM.hasFDerivAt.comp p.1 hF.hasFDerivAt).fderiv
  simp only [noiseCoef]
  rw [h, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, ← Complex.ofReal_mul,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
    Real.sq_sqrt (show 0 ≤ remVar γ p.2 from (mul_pos hγ (Real.exp_pos _)).le)]

/-- `R > 0` in either orientation at a state of the root domain of `H₀ + diag Z` for a nonzero
probe. -/
private theorem crossing_sqSum_pos {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    (E γ : ℝ) (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E γ)
    {ζ : Site l → ℂ} (hζ : ζ ≠ 0) (o : Bool) :
    0 < sqSum (probeOut o (stateData' H0 E γ p) ζ) := by
  have h := closure_sqSum' hH hγ hp ζ
  cases o
  · simp only [probeOut, Bool.false_eq_true, ite_false]
    rw [h.1]; exact h.2 hζ
  · exact h.2 hζ

/-- `Y₀` of (7.3) is `C²` at a state of the root domain of `H₀ + diag Z`. -/
private theorem crossing_Y0_smooth {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    (E γ H f : ℝ) (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E γ)
    (B : Finset (Site l)) {ζ : Site l → ℂ} (hζ : ζ ≠ 0) (o : Bool) (hH0 : H ≠ 0) :
    ContDiffAt ℝ 2 (fun p' : (Site l → ℝ) × ℝ => Y0Fun' H0 E γ H f B ζ o p'.2 p'.1) p := by
  set c : Site l → ℝ := fun x => if h : B.Nonempty then B.inf' h (fun b => (torusDist x b : ℝ))
    else 0
  have e : (fun p' : (Site l → ℝ) × ℝ => Y0Fun' H0 E γ H f B ζ o p'.2 p'.1) = fun p' =>
      (probeF (stateData' H0 E γ p') (fun _ => 1) (probeOut o (stateData' H0 E γ p') ζ) +
        probeF (stateData' H0 E γ p')
          ((fun s x => (Real.exp ((s - f) / 4) * (c x * (γ * Real.exp (-(s / 2))))) ^ 30) p'.2)
          (probeOut o (stateData' H0 E γ p') ζ)) /
        (H * sqSum (probeOut o (stateData' H0 E γ p') ζ) ^ 2) := by
    funext p'
    simp only [Y0Fun', ratioY0, Prod.mk.eta, crossing_rhoSet_formula H0 E γ hγ, c]
  rw [e]
  have h1 := crossing_probeF_smooth hH E γ hγ hp ζ o (fun _ _ => 1) fun x => contDiff_const
  have h2 := crossing_probeF_smooth hH E γ hγ hp ζ o
    (fun s x => (Real.exp ((s - f) / 4) * (c x * (γ * Real.exp (-(s / 2))))) ^ 30)
    fun x => by fun_prop
  exact (h1.1.add h2.1).div (contDiffAt_const.mul (h1.2.pow 2))
    (mul_ne_zero hH0 (pow_pos (crossing_sqSum_pos hH E γ hγ hp hζ o) 2).ne')

/-- `Y_m` of (7.3) with a constant weight value is `C²` at a state of the root domain of
`H₀ + diag Z`. -/
private theorem crossing_Ym_smooth {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    (E γ f c : ℝ) (m : ℕ) (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) (B : Finset (Site l)) {ζ : Site l → ℂ} (hζ : ζ ≠ 0)
    (o : Bool) :
    ContDiffAt ℝ 2 (fun p' : (Site l → ℝ) × ℝ => YmFun' H0 E γ f c m B ζ o p'.2 p'.1) p := by
  set c' : Site l → ℝ := fun x => if h : B.Nonempty then B.inf' h (fun b => (torusDist x b : ℝ))
    else 0
  have e : (fun p' : (Site l → ℝ) × ℝ => YmFun' H0 E γ f c m B ζ o p'.2 p'.1) = fun p' =>
      probeF (stateData' H0 E γ p')
          ((fun s x => (c * Real.exp ((s - f) / 4) * (c' x * (γ * Real.exp (-(s / 2))))) ^ m) p'.2)
          (probeOut o (stateData' H0 E γ p') ζ) /
        sqSum (probeOut o (stateData' H0 E γ p') ζ) ^ 2 := by
    funext p'
    simp only [YmFun', ratioYm, Prod.mk.eta, crossing_rhoSet_formula H0 E γ hγ, c']
  rw [e]
  have h2 := crossing_probeF_smooth hH E γ hγ hp ζ o
    (fun s x => (c * Real.exp ((s - f) / 4) * (c' x * (γ * Real.exp (-(s / 2))))) ^ m)
    fun x => by fun_prop
  exact h2.1.div (h2.2.pow 2) (pow_pos (crossing_sqSum_pos hH E γ hγ hp hζ o) 2).ne'

/-- The envelope `e^{m(s − s₀)/25}Y_m`, started at the time `s₀` of the point `(Z, s₀)`, has
`Re 𝓛 = (m/25)Y_m + Re 𝓛Y_m` there. -/
private theorem crossing_env_gen {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    (E γ f c : ℝ) (m : ℕ) (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) (B : Finset (Site l)) {ζ : Site l → ℂ} (hζ : ζ ≠ 0)
    (o : Bool) :
    (gen γ (fun p' => ((YmEnv' H0 E γ f c m B ζ o p.2 p'.2 p'.1 : ℝ) : ℂ)) p).re =
      m / 25 * YmFun' H0 E γ f c m B ζ o p.2 p.1 +
        (gen γ (fun p' => ((YmFun' H0 E γ f c m B ζ o p'.2 p'.1 : ℝ) : ℂ)) p).re := by
  have hY := crossing_Ym_smooth hH E γ f c m hγ hp B hζ o
  have hexp : ContDiffAt ℝ 2 (fun p' : (Site l → ℝ) × ℝ => Real.exp (m * (p'.2 - p.2) / 25)) p := by
    fun_prop
  have hE : ContDiffAt ℝ 2
      (fun p' : (Site l → ℝ) × ℝ => YmEnv' H0 E γ f c m B ζ o p.2 p'.2 p'.1) p :=
    hexp.mul hY
  rw [crossing_gen_re hE, crossing_gen_re hY]
  have hs : HasDerivAt (fun s => YmFun' H0 E γ f c m B ζ o s p.1)
      (deriv (fun s => YmFun' H0 E γ f c m B ζ o s p.1) p.2) p.2 := by
    have h := ((hY.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
      (by norm_num)).hasDerivAt
    exact h
  have hx : HasDerivAt (fun s => Real.exp (m * (s - p.2) / 25))
      (Real.exp (m * (p.2 - p.2) / 25) * (m / 25)) p.2 := by
    have := ((((hasDerivAt_id p.2).sub_const p.2).const_mul (m : ℝ)).div_const 25).exp
    simpa using this
  have hd : deriv (fun s => YmEnv' H0 E γ f c m B ζ o p.2 s p.1) p.2 =
      m / 25 * YmFun' H0 E γ f c m B ζ o p.2 p.1 +
        deriv (fun s => YmFun' H0 E γ f c m B ζ o s p.1) p.2 := by
    have := (hx.fun_mul hs).deriv
    simp only [sub_self, mul_zero, zero_div, Real.exp_zero, one_mul] at this
    simp only [YmEnv']
    rw [this]
  have hl : (fun Z => YmEnv' H0 E γ f c m B ζ o p.2 p.2 Z) =
      fun Z => YmFun' H0 E γ f c m B ζ o p.2 Z := by
    funext Z
    simp [YmEnv']
  rw [hd, hl]
  ring

end Ratios

/-! ### One ratio on the node grid -/

/-- The cap `2(e^uKvx²/2 + √v x((e^u − 1)K + KΔ))`, `u = κΔ`, of the centered step. -/
def crossing_ddc (K x κ Δ v : ℝ) : ℝ :=
  2 * (Real.exp (κ * Δ) * K * v * x ^ 2 / 2 +
    Real.sqrt v * x * ((Real.exp (κ * Δ) - 1) * K + K * Δ))

/-- The budget of the drift error of one step, `u = κΔ`. -/
def crossing_eeB (d K x κ j Δ v β : ℝ) : ℝ :=
  Real.exp (κ * Δ) * K * taylorErr d v x + (Real.exp (κ * Δ) - 1) * (v / 2) * (d * K) +
    v / 2 * (K * Δ) + β * Δ ^ 2 / 2 * (d * K + K * Δ) +
    (Real.exp (κ * Δ) - 1 - κ * Δ) * (1 + Δ * (j / 8 + β / 2 * (d * K + K * Δ)) + K * Δ ^ 2) +
    κ * Δ * (Δ * (j / 8 + β / 2 * (d * K + K * Δ))) + κ * Δ * (K * Δ ^ 2) + K * Δ ^ 2

/-- The cap of the centered step is nonnegative. -/
private theorem crossing_ddc_nonneg {K x κ Δ v : ℝ} (hK : 0 ≤ K) (hx : 0 ≤ x) (hκ : 0 ≤ κ)
    (hΔ : 0 ≤ Δ) (hv : 0 ≤ v) : 0 ≤ crossing_ddc K x κ Δ v := by
  have h1 : 1 ≤ Real.exp (κ * Δ) := Real.one_le_exp (mul_nonneg hκ hΔ)
  unfold crossing_ddc
  have : 0 ≤ (Real.exp (κ * Δ) - 1) * K + K * Δ :=
    add_nonneg (mul_nonneg (by linarith) hK) (mul_nonneg hK hΔ)
  have : 0 ≤ Real.exp (κ * Δ) * K * v * x ^ 2 / 2 := by
    have := mul_nonneg (mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ Real.exp (κ * Δ)) hK) hv)
      (sq_nonneg x)
    linarith
  have := mul_nonneg (mul_nonneg (Real.sqrt_nonneg v) hx) ‹0 ≤ (Real.exp (κ * Δ) - 1) * K + K * Δ›
  linarith

/-- The step budget is nonnegative. -/
private theorem crossing_eeB_nonneg {d K x κ j Δ v β : ℝ} (hd : 0 ≤ d) (hK : 0 ≤ K) (hx : 0 < x)
    (hκ : 0 ≤ κ) (hj : 0 ≤ j) (hΔ : 0 ≤ Δ) (hv : 0 ≤ v) (hβ : 0 ≤ β) :
    0 ≤ crossing_eeB d K x κ j Δ v β := by
  have hu : 0 ≤ κ * Δ := mul_nonneg hκ hΔ
  have h1 : κ * Δ + 1 ≤ Real.exp (κ * Δ) := Real.add_one_le_exp _
  have hTE : 0 ≤ taylorErr d v x := by
    unfold taylorErr gaussTail
    have : 0 ≤ d ^ (3 / 2 : ℝ) * v ^ (3 / 2 : ℝ) / 2 :=
      div_nonneg (mul_nonneg (Real.rpow_nonneg hd _) (Real.rpow_nonneg hv _)) zero_le_two
    have : 0 ≤ (Real.sqrt v / x + v / 2) * (d * (x + 1 + d) * Real.exp (-x ^ 2 / 2)) := by
      positivity
    linarith
  have hdK : 0 ≤ d * K + K * Δ := add_nonneg (mul_nonneg hd hK) (mul_nonneg hK hΔ)
  have hM : 0 ≤ j / 8 + β / 2 * (d * K + K * Δ) := by positivity
  unfold crossing_eeB
  have t1 : 0 ≤ Real.exp (κ * Δ) * K * taylorErr d v x := by positivity
  have t2 : 0 ≤ (Real.exp (κ * Δ) - 1) * (v / 2) * (d * K) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg hd hK)
  have t3 : 0 ≤ v / 2 * (K * Δ) := by positivity
  have t4 : 0 ≤ β * Δ ^ 2 / 2 * (d * K + K * Δ) := by positivity
  have t5 : 0 ≤ (Real.exp (κ * Δ) - 1 - κ * Δ) *
      (1 + Δ * (j / 8 + β / 2 * (d * K + K * Δ)) + K * Δ ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have t6 : 0 ≤ κ * Δ * (Δ * (j / 8 + β / 2 * (d * K + K * Δ))) := by positivity
  have t7 : 0 ≤ κ * Δ * (K * Δ ^ 2) := by positivity
  have t8 : 0 ≤ K * Δ ^ 2 := by positivity
  linarith

/-- One ratio on the node grid: the Taylor decomposition of `X_i = Φ_i(s_i, Z_i)` along a
frozen step sequence, with the noise integrand `∇Φ_i(s_i, Z_i)`, the frozen second-order
step as the martingale part, and the drift error as the error part, feeds the no-crossing
bound of §7.1.6. -/
private theorem crossing_one :
    ∃ N0 : ℝ, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
      (g : GridNodes n) (γ x Ng K j v κ span : ℝ) (k₀ kf : ℕ) (κ' : Type) [MeasurableSpace κ']
      (ζ : GridSpace ι n Ωs → κ') (Zs : GridSpace ι n Ωs → ℕ → ι → ℝ)
      (act : ℕ → Set (GridSpace ι n Ωs)) (Φ : ℕ → κ' → ℝ → (ι → ℝ) → ℝ)
      (τ : GridSpace ι n Ωs → ℕ) (A S : Set (GridSpace ι n Ωs)),
      0 < γ → 1 ≤ x → N0 ≤ Ng → (Fintype.card ι : ℝ) ≤ Ng → 1 ≤ j → 0 < v → 0 ≤ κ → 0 ≤ K →
      gridTime g n - gridTime g k₀ ≤ span →
      (∀ i, j * (gridTime g (k₀ + i + 1) - gridTime g (k₀ + i)) ≤ 1 / 8) →
      Measurable[gridPast k₀] ζ →
      (∀ i, Measurable[gridPast (k₀ + i)] fun ω => Zs ω i) →
      (∀ i, MeasurableSet[gridPast (k₀ + i)] (act i)) →
      (∀ i s, Measurable fun q : κ' × (ι → ℝ) => Φ i q.1 s q.2) →
      kf ≤ n → (∀ i, ∀ ω ∈ act i, k₀ + i < kf) →
      (∀ i, ∀ ω ∈ act i,
        StepCaps (Φ i (ζ ω)) (gridTime g (k₀ + i)) (gridTime g (k₀ + i + 1)) (Zs ω i)
          (Real.sqrt (g.stepVarN γ (k₀ + i)) * x) K ∧
        DifferentiableAt ℝ (Φ i (ζ ω) (gridTime g (k₀ + i))) (Zs ω i)) →
      (∀ i, MeasurableSet[gridPast (k₀ + i)] {ω | τ ω ≤ i}) → (∀ ω, k₀ + τ ω ≤ kf) →
      MeasurableSet[gridPast k₀] A →
      (∀ ω ∈ A, ∀ i < τ ω, ω ∈ act i ∧
        Zs ω (i + 1) = (if ∀ y, |drawAt ω (k₀ + i) y| ≤ x then
          Zs ω i + Real.sqrt (g.stepVarN γ (k₀ + i)) • drawAt ω (k₀ + i) else Zs ω i) ∧
        Φ (i + 1) (ζ ω) (gridTime g (k₀ + i + 1)) (Zs ω (i + 1)) ≤
          Real.exp (κ * (gridTime g (k₀ + i + 1) - gridTime g (k₀ + i))) *
            Φ i (ζ ω) (gridTime g (k₀ + i + 1)) (Zs ω (i + 1)) ∧
        g.stepVarN γ (k₀ + i) * ∑ y, fderiv ℝ (Φ i (ζ ω) (gridTime g (k₀ + i))) (Zs ω i)
            (Pi.single y 1) ^ 2 ≤ v * (gridTime g (k₀ + i + 1) - gridTime g (k₀ + i))) →
      (∀ ω ∈ A ∩ S, ∀ i < τ ω,
        deriv (fun t => Φ i (ζ ω) t (Zs ω i)) (gridTime g (k₀ + i)) +
            remVar γ (gridTime g (k₀ + i)) / 2 *
              laplacianAt (Φ i (ζ ω) (gridTime g (k₀ + i))) (Zs ω i) ≤ j / 8 ∧
        κ * Φ i (ζ ω) (gridTime g (k₀ + i)) (Zs ω i) +
            (deriv (fun t => Φ i (ζ ω) t (Zs ω i)) (gridTime g (k₀ + i)) +
            remVar γ (gridTime g (k₀ + i)) / 2 *
              laplacianAt (Φ i (ζ ω) (gridTime g (k₀ + i))) (Zs ω i)) ≤
          j / 2 * (1 / 4 - Φ i (ζ ω) (gridTime g (k₀ + i)) (Zs ω i))) →
      ∑ i ∈ Finset.range (kf - k₀), crossing_ddc K x κ
          (gridTime g (k₀ + i + 1) - gridTime g (k₀ + i)) (g.stepVarN γ (k₀ + i)) ^ 2 ≤
        Ng ^ (-7 : ℝ) →
      ∑ i ∈ Finset.range (kf - k₀), crossing_eeB (Fintype.card ι) K x κ j
          (gridTime g (k₀ + i + 1) - gridTime g (k₀ + i)) (g.stepVarN γ (k₀ + i))
          (remVar γ (gridTime g (k₀ + i))) ≤ Ng ^ (-3 : ℝ) →
      gridMeasure P (A ∩ S ∩ {ω | Φ 0 (ζ ω) (gridTime g (k₀ + 0)) (Zs ω 0) ≤ 1 / 8} ∩
          {ω | ∃ t ≤ τ ω, 1 ≤ Φ t (ζ ω) (gridTime g (k₀ + t)) (Zs ω t)}) ≤
        ENNReal.ofReal (2 * (1 + 2 * j * span) * Real.exp (-j / (512 * v)) +
          2 * Real.exp (-Ng / 2)) * gridMeasure P A := by
  obtain ⟨N1, hN1⟩ := ratio_noCrossing
  refine ⟨N1, ?_⟩
  intro ι _ _ n Ωs _ P _ g γ x Ng K j v κ span k₀ kf κ' _ ζ Zs act Φ τ A S hγ hx hN hcard hj hv
    hκ hK hspan hstep hζ hZm hact hΦm hkf hactkf hcap hτm hτkf hA hnode hdrift hddS heeS
  classical
  have hstd := crossing_stdGauss_prob (ι := ι)
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hΔ0 : ∀ i, 0 ≤ gridTime g (k₀ + i + 1) - gridTime g (k₀ + i) := fun i =>
    sub_nonneg.2 (crossing_time_mono g (Nat.le_succ _))
  have hΔ1 : ∀ i, gridTime g (k₀ + i + 1) - gridTime g (k₀ + i) ≤ 1 := fun i => by
    have := hstep i; have := hΔ0 i; nlinarith
  have hsv := fun i => crossing_stepVar_bounds g hγ (k₀ + i) (hΔ1 i)
  have hζi : ∀ i, Measurable[gridPast (k₀ + i)] ζ := fun i =>
    hζ.mono (gridPast_mono (Nat.le_add_right k₀ i)) le_rfl
  have heu1 : ∀ i, 1 ≤ Real.exp (κ * (gridTime g (k₀ + i + 1) - gridTime g (k₀ + i))) :=
    fun i => Real.one_le_exp (mul_nonneg hκ (hΔ0 i))
  -- the data of `ratio_noCrossing`
  let X : GridSpace ι n Ωs → ℕ → ℝ := fun ω i => Φ i (ζ ω) (gridTime g (k₀ + i)) (Zs ω i)
  let a : ℕ → GridSpace ι n Ωs → ι → ℝ := fun i ω y => (act i).indicator
    (fun ω => fderiv ℝ (Φ i (ζ ω) (gridTime g (k₀ + i))) (Zs ω i) (Pi.single y 1)) ω
  let Yv : ℕ → GridSpace ι n Ωs → ℝ × κ' × (ι → ℝ) × (ι → ℝ) := fun i ω =>
    ((act i).indicator 1 ω, ζ ω, Zs ω i, a i ω)
  let fR : ℕ → ℝ × κ' × (ι → ℝ) × (ι → ℝ) → (ι → ℝ) → ℝ := fun i q w =>
    q.1 * (Real.exp (κ * (gridTime g (k₀ + i + 1) - gridTime g (k₀ + i))) *
      ((if ∀ y, |w y| ≤ x then
        Φ i q.2.1 (gridTime g (k₀ + i + 1)) (q.2.2.1 + Real.sqrt (g.stepVarN γ (k₀ + i)) • w)
        else Φ i q.2.1 (gridTime g (k₀ + i + 1)) q.2.2.1) -
        Φ i q.2.1 (gridTime g (k₀ + i + 1)) q.2.2.1) -
      boxInd x w * Real.sqrt (g.stepVarN γ (k₀ + i)) * ∑ y, q.2.2.2 y * w y)
  let φ : ℕ → GridSpace ι n Ωs → ℝ := fun i ω => ∫ w, fR i (Yv i ω) w ∂stdGauss ι
  let dd : ℕ → GridSpace ι n Ωs → ℝ := fun i ω =>
    if h : k₀ + i < n then fR i (Yv i ω) (ω.2.1 ⟨k₀ + i, h⟩) - φ i ω else 0
  let dr : ℕ → GridSpace ι n Ωs → ℝ := fun i ω => κ * X ω i +
    (deriv (fun t => Φ i (ζ ω) t (Zs ω i)) (gridTime g (k₀ + i)) +
      remVar γ (gridTime g (k₀ + i)) / 2 *
        laplacianAt (Φ i (ζ ω) (gridTime g (k₀ + i))) (Zs ω i))
  let ee : ℕ → GridSpace ι n Ωs → ℝ := fun i ω => max 0 (φ i ω +
    Real.exp (κ * (gridTime g (k₀ + i + 1) - gridTime g (k₀ + i))) *
      Φ i (ζ ω) (gridTime g (k₀ + i + 1)) (Zs ω i) - X ω i -
    (gridTime g (k₀ + i + 1) - gridTime g (k₀ + i)) * dr i ω)
  let ddc : ℕ → ℝ := fun i => if k₀ + i < kf then crossing_ddc K x κ
    (gridTime g (k₀ + i + 1) - gridTime g (k₀ + i)) (g.stepVarN γ (k₀ + i)) else 0
  -- measurability
  have ham : ∀ i y, Measurable[gridPast (k₀ + i)] fun ω => a i ω y := fun i y =>
    crossing_meas_grad (gridPast (k₀ + i)) (fun q Z => Φ i q (gridTime g (k₀ + i)) Z)
      (hΦm i _) ζ (fun ω => Zs ω i) (hζi i) (hZm i) (act i) (hact i)
      (fun ω hω => (hcap i ω hω).2) y
  have hYv : ∀ i, Measurable[gridPast (k₀ + i)] (Yv i) := by
    intro i
    let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast (k₀ + i)
    have h0 : Measurable ((act i).indicator (1 : GridSpace ι n Ωs → ℝ)) :=
      measurable_const.indicator (hact i)
    exact h0.prodMk ((hζi i).prodMk ((hZm i).prodMk (measurable_pi_iff.2 fun y => ham i y)))
  have hfRm : ∀ i, Measurable (Function.uncurry (fR i)) := by
    intro i
    have hΦ' := hΦm i (gridTime g (k₀ + i + 1))
    have hp1 : Measurable fun p : (ℝ × κ' × (ι → ℝ) × (ι → ℝ)) × (ι → ℝ) => p.1.2.1 :=
      measurable_fst.comp (measurable_snd.comp measurable_fst)
    have hp2 : Measurable fun p : (ℝ × κ' × (ι → ℝ) × (ι → ℝ)) × (ι → ℝ) => p.1.2.2.1 :=
      measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
    have hp3 : Measurable fun p : (ℝ × κ' × (ι → ℝ) × (ι → ℝ)) × (ι → ℝ) => p.1.2.2.2 :=
      measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
    have h1 : Measurable fun p : (ℝ × κ' × (ι → ℝ) × (ι → ℝ)) × (ι → ℝ) =>
        Φ i p.1.2.1 (gridTime g (k₀ + i + 1))
          (p.1.2.2.1 + Real.sqrt (g.stepVarN γ (k₀ + i)) • p.2) :=
      have hp4 : Measurable fun p : (ℝ × κ' × (ι → ℝ) × (ι → ℝ)) × (ι → ℝ) =>
          p.1.2.2.1 + Real.sqrt (g.stepVarN γ (k₀ + i)) • p.2 := by fun_prop
      hΦ'.comp (hp1.prodMk hp4)
    have h2 : Measurable fun p : (ℝ × κ' × (ι → ℝ) × (ι → ℝ)) × (ι → ℝ) =>
        Φ i p.1.2.1 (gridTime g (k₀ + i + 1)) p.1.2.2.1 :=
      hΦ'.comp (hp1.prodMk hp2)
    have hb : MeasurableSet {p : (ℝ × κ' × (ι → ℝ) × (ι → ℝ)) × (ι → ℝ) |
        ∀ y, |p.2 y| ≤ x} := measurable_snd (crossing_box_meas x)
    have h3 : Measurable fun p : (ℝ × κ' × (ι → ℝ) × (ι → ℝ)) × (ι → ℝ) => boxInd x p.2 :=
      (crossing_boxInd_measurable x).comp measurable_snd
    have h4 : Measurable fun p : (ℝ × κ' × (ι → ℝ) × (ι → ℝ)) × (ι → ℝ) =>
        ∑ y, p.1.2.2.2 y * p.2 y :=
      Finset.measurable_sum _ fun y _ =>
        ((measurable_pi_apply y).comp hp3).mul ((measurable_pi_apply y).comp measurable_snd)
    exact (measurable_fst.comp measurable_fst).mul
      ((measurable_const.mul ((Measurable.ite hb h1 h2).sub h2)).sub
        ((h3.mul measurable_const).mul h4))
  -- the pointwise bound of the frozen step
  have hfRb : ∀ i ω w, |fR i (Yv i ω) w| ≤ crossing_ddc K x κ
      (gridTime g (k₀ + i + 1) - gridTime g (k₀ + i)) (g.stepVarN γ (k₀ + i)) / 2 := by
    intro i ω w
    by_cases hω : ω ∈ act i
    · have hc := hcap i ω hω
      have hb := crossing_stepR (hsv i).1 hx0 (heu1 i) hc.1.1
        (fderiv ℝ (Φ i (ζ ω) (gridTime g (k₀ + i))) (Zs ω i)) hc.1.2.2.2 w
      have e : fR i (Yv i ω) w = Real.exp (κ * (gridTime g (k₀ + i + 1) - gridTime g (k₀ + i))) *
          ((if ∀ y, |w y| ≤ x then Φ i (ζ ω) (gridTime g (k₀ + i + 1))
            (Zs ω i + Real.sqrt (g.stepVarN γ (k₀ + i)) • w)
            else Φ i (ζ ω) (gridTime g (k₀ + i + 1)) (Zs ω i)) -
            Φ i (ζ ω) (gridTime g (k₀ + i + 1)) (Zs ω i)) -
          boxInd x w * Real.sqrt (g.stepVarN γ (k₀ + i)) *
            ∑ y, fderiv ℝ (Φ i (ζ ω) (gridTime g (k₀ + i))) (Zs ω i) (Pi.single y 1) * w y := by
        simp only [fR, Yv, a, Set.indicator_of_mem hω, Pi.one_apply, one_mul]
      rw [e]
      unfold crossing_ddc
      linarith
    · have e : fR i (Yv i ω) w = 0 := by
        simp only [fR, Yv, Set.indicator_of_notMem hω, zero_mul]
      rw [e, abs_zero]
      have := crossing_ddc_nonneg hK hx0 hκ (hΔ0 i) (hsv i).1
      linarith
  have hφb : ∀ i ω, |φ i ω| ≤ crossing_ddc K x κ
      (gridTime g (k₀ + i + 1) - gridTime g (k₀ + i)) (g.stepVarN γ (k₀ + i)) / 2 := by
    intro i ω
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := crossing_ddc K x κ
      (gridTime g (k₀ + i + 1) - gridTime g (k₀ + i)) (g.stepVarN γ (k₀ + i)) / 2)
      (ae_of_all _ fun w => ?_)).trans (by simp)
    rw [Real.norm_eq_abs]
    exact hfRb i ω w
  have hX0 : ∀ i, Measurable[gridPast (k₀ + i)] fun ω => X ω i := fun i =>
    (hΦm i _).comp ((hζi i).prodMk (hZm i))
  have hτn : ∀ ω, k₀ + τ ω ≤ n := fun ω => (hτkf ω).trans hkf
  have hddm : ∀ i, Measurable[gridPast (k₀ + i + 1)] (dd i) := by
    intro i
    by_cases h : k₀ + i < n
    · have e : dd i = fun ω => fR i (Yv i ω) (ω.2.1 ⟨k₀ + i, h⟩) - φ i ω := by
        funext ω; simp only [dd, h, ↓reduceDIte]
      rw [e]
      have hle : gridPast (ι := ι) (n := n) (Ωs := Ωs) (k₀ + i) ≤ gridPast (k₀ + i + 1) :=
        gridPast_mono (Nat.le_succ _)
      have hw : Measurable[gridPast (k₀ + i + 1)] fun ω : GridSpace ι n Ωs =>
          ω.2.1 ⟨k₀ + i, h⟩ := by
        have h0 := crossing_measurable_drawAt (ι := ι) (n := n) (Ωs := Ωs) (k₀ + i)
        have e2 : (fun ω : GridSpace ι n Ωs => drawAt ω (k₀ + i)) =
            fun ω => ω.2.1 ⟨k₀ + i, h⟩ := by
          funext ω; simp only [drawAt, h, ↓reduceDIte]
        rwa [e2] at h0
      have h1 : Measurable[gridPast (k₀ + i + 1)] fun ω => fR i (Yv i ω) (ω.2.1 ⟨k₀ + i, h⟩) :=
        (hfRm i).comp (((hYv i).mono hle le_rfl).prodMk hw)
      have h2 : StronglyMeasurable[gridPast (k₀ + i)] fun ω => φ i ω :=
        ((hfRm i).stronglyMeasurable.integral_prod_right' (ν := stdGauss ι)).comp_measurable
          (hYv i)
      exact h1.sub (h2.measurable.mono hle le_rfl)
    · have e : dd i = fun _ => 0 := by funext ω; simp only [dd, h, ↓reduceDIte]
      rw [e]; exact measurable_const
  have hdd0 : ∀ i, (gridMeasure P)[dd i | gridPast (k₀ + i)] =ᵐ[gridMeasure P] 0 := by
    intro i
    by_cases h : k₀ + i < n
    · have e : dd i = fun ω => fR i (Yv i ω) (ω.2.1 ⟨k₀ + i, h⟩) -
          ∫ w, fR i (Yv i ω) w ∂stdGauss ι := by
        funext ω; simp only [dd, φ, h, ↓reduceDIte]
      rw [e]
      exact crossing_condZero P ⟨k₀ + i, h⟩ (Yv i) (hYv i) (fR i) (hfRm i) _ (hfRb i)
    · have e : dd i = 0 := by funext ω; simp only [dd, h, ↓reduceDIte, Pi.zero_apply]
      rw [e, condExp_zero]
  have hddb : ∀ i ω, |dd i ω| ≤ ddc i := by
    intro i ω
    by_cases hi : k₀ + i < kf
    · simp only [ddc, hi, ↓reduceIte]
      by_cases h : k₀ + i < n
      · simp only [dd, h, ↓reduceDIte]
        have := hfRb i ω (ω.2.1 ⟨k₀ + i, h⟩)
        have := hφb i ω
        have := abs_sub (fR i (Yv i ω) (ω.2.1 ⟨k₀ + i, h⟩)) (φ i ω)
        linarith
      · simp only [dd, h, ↓reduceDIte, abs_zero]
        exact crossing_ddc_nonneg hK hx0 hκ (hΔ0 i) (hsv i).1
    · have hω : ω ∉ act i := fun hω => hi (hactkf i ω hω)
      have e0 : ∀ w, fR i (Yv i ω) w = 0 := fun w => by
        simp only [fR, Yv, Set.indicator_of_notMem hω, zero_mul]
      have e1 : φ i ω = 0 := by simp only [φ, e0, integral_zero]
      simp only [ddc, hi, ↓reduceIte]
      by_cases h : k₀ + i < n
      · simp only [dd, h, ↓reduceDIte, e0, e1, sub_zero, abs_zero, le_refl]
      · simp only [dd, h, ↓reduceDIte, abs_zero, le_refl]
  have hddsum : ∑ i ∈ Finset.range n, ddc i ^ 2 ≤ Ng ^ (-7 : ℝ) := by
    have hsub : Finset.range (kf - k₀) ⊆ Finset.range n :=
      Finset.range_subset_range.2 (le_trans (Nat.sub_le _ _) hkf)
    rw [← Finset.sum_subset hsub fun i _ hi => by
      have : ¬ k₀ + i < kf := by
        intro h; exact hi (Finset.mem_range.2 (by omega))
      simp only [ddc, this, ↓reduceIte]; norm_num]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_)) hddS
    have : k₀ + i < kf := by have := Finset.mem_range.1 hi; omega
    simp only [ddc, this, ↓reduceIte]
  have hbr : ∀ ω ∈ A, ∀ i < τ ω, (∀ i' ≤ i, X ω i' < 1) →
      g.stepVarN γ (k₀ + i) * ∑ y, a i ω y ^ 2 ≤
        v * (gridTime g (k₀ + i + 1) - gridTime g (k₀ + i)) := by
    intro ω hω i hi _
    obtain ⟨hact', -, -, hb⟩ := hnode ω hω i hi
    simpa only [a, Set.indicator_of_mem hact'] using hb
  have hinc : ∀ ω ∈ A ∩ S, ∀ i < τ ω, (∀ i' ≤ i, X ω i' < 1) →
      X ω (i + 1) - X ω i ≤
          (gridTime g (k₀ + i + 1) - gridTime g (k₀ + i)) * dr i ω +
            boxInd x (drawAt ω (k₀ + i)) * Real.sqrt (g.stepVarN γ (k₀ + i)) *
              (∑ y, a i ω y * drawAt ω (k₀ + i) y) + dd i ω + ee i ω ∧
        dr i ω ≤ j / 2 * (1 / 4 - X ω i) := by
    intro ω hω i hi _
    obtain ⟨hact', hZ, hnext, -⟩ := hnode ω hω.1 i hi
    refine ⟨?_, (hdrift ω hω i hi).2⟩
    have hk : k₀ + i < n := lt_of_lt_of_le (hactkf i ω hact') hkf
    have hw : drawAt ω (k₀ + i) = ω.2.1 ⟨k₀ + i, hk⟩ := by simp only [drawAt, hk, ↓reduceDIte]
    have hdd : dd i ω = fR i (Yv i ω) (ω.2.1 ⟨k₀ + i, hk⟩) - φ i ω := by
      simp only [dd, hk, ↓reduceDIte]
    have e : fR i (Yv i ω) (ω.2.1 ⟨k₀ + i, hk⟩) =
        Real.exp (κ * (gridTime g (k₀ + i + 1) - gridTime g (k₀ + i))) *
          (Φ i (ζ ω) (gridTime g (k₀ + i + 1)) (Zs ω (i + 1)) -
            Φ i (ζ ω) (gridTime g (k₀ + i + 1)) (Zs ω i)) -
          boxInd x (drawAt ω (k₀ + i)) * Real.sqrt (g.stepVarN γ (k₀ + i)) *
            ∑ y, a i ω y * drawAt ω (k₀ + i) y := by
      rw [hZ, hw, apply_ite (Φ i (ζ ω) (gridTime g (k₀ + i + 1)))]
      simp only [fR, Yv, Set.indicator_of_mem hact', Pi.one_apply, one_mul]
    have hee := le_max_right 0 (φ i ω +
      Real.exp (κ * (gridTime g (k₀ + i + 1) - gridTime g (k₀ + i))) *
        Φ i (ζ ω) (gridTime g (k₀ + i + 1)) (Zs ω i) - X ω i -
      (gridTime g (k₀ + i + 1) - gridTime g (k₀ + i)) * dr i ω)
    change X ω (i + 1) - X ω i ≤ _ + _ + dd i ω + max 0 _
    rw [hdd, e]
    change Φ (i + 1) (ζ ω) (gridTime g (k₀ + (i + 1))) (Zs ω (i + 1)) - X ω i ≤ _
    have : gridTime g (k₀ + (i + 1)) = gridTime g (k₀ + i + 1) := by rw [Nat.add_assoc]
    rw [this]
    linarith
  have hee : ∀ ω ∈ A ∩ S, ∑ i ∈ Finset.range (τ ω),
      (if ∀ i' ≤ i, X ω i' < 1 then |ee i ω| else 0) ≤ Ng ^ (-3 : ℝ) := by
    intro ω hω
    have hB : ∀ i, 0 ≤ crossing_eeB (Fintype.card ι) K x κ j
        (gridTime g (k₀ + i + 1) - gridTime g (k₀ + i)) (g.stepVarN γ (k₀ + i))
        (remVar γ (gridTime g (k₀ + i))) := fun i =>
      crossing_eeB_nonneg (Nat.cast_nonneg _) hK (by linarith) hκ (by linarith) (hΔ0 i)
        (hsv i).1 (by unfold remVar; positivity)
    refine le_trans ?_ (le_trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.2 (show τ ω ≤ kf - k₀ by have := hτkf ω; omega))
      fun i _ _ => hB i) heeS)
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    split_ifs with hpr
    · obtain ⟨hact', -, -, -⟩ := hnode ω hω.1 i hi'
      have hc := hcap i ω hact'
      have hr : 0 ≤ Real.sqrt (g.stepVarN γ (k₀ + i)) * x :=
        mul_nonneg (Real.sqrt_nonneg _) hx0
      have hφ : φ i ω ≤ Real.exp (κ * (gridTime g (k₀ + i + 1) - gridTime g (k₀ + i))) *
          (g.stepVarN γ (k₀ + i) / 2 *
            laplacianAt (Φ i (ζ ω) (gridTime g (k₀ + i + 1))) (Zs ω i) +
            K * taylorErr (Fintype.card ι) (g.stepVarN γ (k₀ + i)) x) := by
        have hm : Measurable (Φ i (ζ ω) (gridTime g (k₀ + i + 1))) :=
          (hΦm i _).comp (measurable_const.prodMk measurable_id)
        have h := crossing_stepR_int (hsv i).1 hx
          (Real.exp_pos (κ * (gridTime g (k₀ + i + 1) - gridTime g (k₀ + i)))).le hm hc.1.1
          (fun y => fderiv ℝ (Φ i (ζ ω) (gridTime g (k₀ + i))) (Zs ω i) (Pi.single y 1))
        refine le_of_eq_of_le ?_ h
        refine integral_congr_ae (ae_of_all _ fun w => ?_)
        simp only [fR, Yv, a, Set.indicator_of_mem hact', Pi.one_apply, one_mul]
      have hs := crossing_step_ee (X ω i) (Φ i (ζ ω) (gridTime g (k₀ + i + 1)) (Zs ω i))
        (deriv (fun t => Φ i (ζ ω) t (Zs ω i)) (gridTime g (k₀ + i)))
        (laplacianAt (Φ i (ζ ω) (gridTime g (k₀ + i))) (Zs ω i))
        (laplacianAt (Φ i (ζ ω) (gridTime g (k₀ + i + 1))) (Zs ω i))
        (gridTime g (k₀ + i + 1) - gridTime g (k₀ + i)) (g.stepVarN γ (k₀ + i))
        (remVar γ (gridTime g (k₀ + i))) K (Fintype.card ι) κ j (φ i ω)
        (taylorErr (Fintype.card ι) (g.stepVarN γ (k₀ + i)) x) hc.1.2.1 hc.1.2.2.1
        (crossing_lap_le hr hc.1.1) (hΔ0 i) (hsv i).1 (hsv i).2.2.1
        (by unfold remVar; positivity) hκ (hpr i le_rfl) (hdrift ω hω i hi').1 hφ
      rw [abs_of_nonneg (le_max_left _ _)]
      refine max_le (hB i) ?_
      unfold crossing_eeB
      simp only [dr]
      linarith
    · exact hB i
  exact hN1 ι n Ωs P g γ x Ng j v span k₀ X τ dr dd ee a ddc A S hγ hx hN hcard
    (by linarith) hv hspan hstep hX0 ham hddm hdd0 hddb hddsum
    (fun i => hτm i) hτn hA hbr hinc hee

/-! ### The grid squeezed after the window end -/

section Squeeze

variable {n : ℕ}

/-- The node times of `g` up to `k_f`, then `s_{k_f} + ε(i − k_f)/(n + 1)`. -/
def crossing_sqTime (g : GridNodes n) (kf : ℕ) (ε : ℝ) (i : ℕ) : ℝ :=
  if i ≤ kf then gridTime g i else gridTime g kf + ε * ((i : ℝ) - kf) / (n + 1)

/-- The squeezed times after `k_f`. -/
private theorem crossing_sqTime_ge (g : GridNodes n) (kf : ℕ) (ε : ℝ) {i : ℕ} (hi : kf ≤ i) :
    crossing_sqTime g kf ε i = gridTime g kf + ε * ((i : ℝ) - kf) / (n + 1) := by
  unfold crossing_sqTime
  split_ifs with h
  · have : i = kf := le_antisymm h hi
    subst this; simp
  · rfl

/-- The grid `g` up to `k_f`, squeezed into `(s_{k_f}, s_{k_f} + ε]` after `k_f`. -/
def crossing_squeeze (g : GridNodes n) (kf : ℕ) (ε : ℝ) (hε : 0 < ε) : GridNodes n where
  time i := crossing_sqTime g kf ε i
  time_zero := by
    have h0 : gridTime g 0 = 0 := by
      have e : (⟨min 0 n, Nat.lt_succ_of_le (min_le_right 0 n)⟩ : Fin (n + 1)) = 0 :=
        Fin.ext (by simp)
      unfold gridTime
      rw [e, g.time_zero]
    simp [crossing_sqTime, h0]
  strictMono := by
    intro i j hij
    have hij' : (i : ℕ) < j := hij
    have hn : (0 : ℝ) < n + 1 := by positivity
    show crossing_sqTime g kf ε i < crossing_sqTime g kf ε j
    by_cases hj : (j : ℕ) ≤ kf
    · have hi : (i : ℕ) ≤ kf := le_trans hij'.le hj
      simp only [crossing_sqTime, hi, hj, ↓reduceIte]
      rw [crossing_time_of_le g (Nat.lt_succ_iff.1 i.2), crossing_time_of_le g
        (Nat.lt_succ_iff.1 j.2)]
      exact g.strictMono hij
    · have hj' : kf < (j : ℕ) := lt_of_not_ge hj
      rw [crossing_sqTime_ge g kf ε hj'.le]
      by_cases hi : (i : ℕ) ≤ kf
      · simp only [crossing_sqTime, hi, ↓reduceIte]
        have h1 : gridTime g i ≤ gridTime g kf := crossing_time_mono g hi
        have h2 : 0 < ε * ((j : ℝ) - kf) / (n + 1) := by
          have : (kf : ℝ) < j := by exact_mod_cast hj'
          have : 0 < (j : ℝ) - kf := by linarith
          positivity
        linarith
      · rw [crossing_sqTime_ge g kf ε (le_of_not_ge hi)]
        have : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast hij'
        have : ε * ((i : ℝ) - kf) < ε * ((j : ℝ) - kf) := by
          apply mul_lt_mul_of_pos_left _ hε; linarith
        have := div_lt_div_of_pos_right this hn
        linarith

/-- The squeezed grid agrees with `g` up to `k_f`. -/
private theorem crossing_squeeze_time (g : GridNodes n) {kf : ℕ} {ε : ℝ} (hε : 0 < ε) {m : ℕ}
    (hm : m ≤ kf) : gridTime (crossing_squeeze g kf ε hε) m = gridTime g m := by
  have h1 : min m n ≤ kf := le_trans (min_le_left _ _) hm
  change crossing_sqTime g kf ε (min m n) = _
  simp only [crossing_sqTime, h1, ↓reduceIte]
  unfold gridTime
  congr 1
  exact Fin.ext (by simp)

/-- The squeezed grid has the step variances of `g` before `k_f`. -/
private theorem crossing_squeeze_stepVarN (g : GridNodes n) {kf : ℕ} {ε : ℝ} (hε : 0 < ε)
    (γ : ℝ) {m : ℕ} (hm : m < kf) :
    (crossing_squeeze g kf ε hε).stepVarN γ m = g.stepVarN γ m := by
  by_cases h : m < n
  · rw [crossing_stepVarN_eq _ γ h, crossing_stepVarN_eq _ γ h, crossing_squeeze_time g hε hm.le,
      crossing_squeeze_time g hε (Nat.succ_le_of_lt hm)]
  · rw [crossing_stepVarN_ge _ γ (not_lt.1 h), crossing_stepVarN_ge _ γ (not_lt.1 h)]

/-- The squeezed steps after `k_f` are at most `ε`. -/
private theorem crossing_squeeze_step (g : GridNodes n) {kf : ℕ} {ε : ℝ} (hε : 0 < ε) {m : ℕ}
    (hm : kf ≤ m) :
    gridTime (crossing_squeeze g kf ε hε) (m + 1) - gridTime (crossing_squeeze g kf ε hε) m ≤ ε := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  by_cases h : m < n
  · have e1 : gridTime (crossing_squeeze g kf ε hε) (m + 1) =
        crossing_sqTime g kf ε (m + 1) := by
      change crossing_sqTime g kf ε (min (m + 1) n) = _
      rw [min_eq_left (Nat.succ_le_of_lt h)]
    have e2 : gridTime (crossing_squeeze g kf ε hε) m = crossing_sqTime g kf ε m := by
      change crossing_sqTime g kf ε (min m n) = _
      rw [min_eq_left h.le]
    rw [e1, e2, crossing_sqTime_ge g kf ε hm, crossing_sqTime_ge g kf ε (le_trans hm
      (Nat.le_succ m))]
    have e3 : gridTime g kf + ε * (((m + 1 : ℕ) : ℝ) - kf) / (n + 1) -
        (gridTime g kf + ε * ((m : ℝ) - kf) / (n + 1)) = ε / (n + 1) := by
      push_cast; field_simp; ring
    rw [e3]
    exact div_le_self hε.le (by linarith)
  · rw [crossing_time_of_ge _ (show n ≤ m + 1 by omega), crossing_time_of_ge _ (not_lt.1 h),
      sub_self]
    exact hε.le

/-- The squeezed grid ends within `ε` of `s_{k_f}`. -/
private theorem crossing_squeeze_end (g : GridNodes n) {kf : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hkf : kf ≤ n) :
    gridTime (crossing_squeeze g kf ε hε) n ≤ gridTime g kf + ε := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  change crossing_sqTime g kf ε (min n n) ≤ _
  rw [min_self, crossing_sqTime_ge g kf ε hkf]
  have h1 : ((n : ℝ) - kf) / (n + 1) ≤ 1 := by
    rw [div_le_one hn]
    have : (0 : ℝ) ≤ kf := Nat.cast_nonneg _
    linarith
  have h2 : ε * ((n : ℝ) - kf) / (n + 1) ≤ ε := by
    rw [mul_div_assoc]
    exact mul_le_of_le_one_right hε.le h1
  linarith

end Squeeze

/-! ### The ratios at a node -/

section Node

variable {l : ℕ} [NeZero l]

/-- The masses are nonnegative. -/
private theorem crossing_mass_nonneg (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ) (hγ : 0 < γ)
    (p : (Site l → ℝ) × ℝ) (x : Site l) : 0 ≤ (stateData' H0 E γ p).mass x := by
  simp only [RespData.mass, RespData.h, RespData.y, stateData', remVar]
  positivity

/-- `F_v ≥ 0` for nonnegative masses. -/
private theorem crossing_probeF_nonneg (d : RespData l) (hd : ∀ x, 0 ≤ d.mass x)
    (v : Site l → ℝ) (z : Site l → ℂ) : 0 ≤ probeF d v z :=
  Finset.sum_nonneg fun x _ => div_nonneg (by positivity) (hd x)

/-- `Y₀ ≥ 0` for `H > 0`. -/
private theorem crossing_Y0_nonneg (H0 : Matrix (Site l) (Site l) ℂ) (E γ H f : ℝ) (hγ : 0 < γ)
    (hH : 0 < H) (B : Finset (Site l)) (ζ : Site l → ℂ) (o : Bool) (s : ℝ) (Z : Site l → ℝ) :
    0 ≤ Y0Fun' H0 E γ H f B ζ o s Z := by
  unfold Y0Fun' ratioY0
  have := crossing_mass_nonneg H0 E γ hγ (Z, s)
  exact div_nonneg (add_nonneg (crossing_probeF_nonneg _ this _ _)
    (crossing_probeF_nonneg _ this _ _)) (by positivity)

/-- `Y_m ≥ 0`. -/
private theorem crossing_Ym_nonneg (H0 : Matrix (Site l) (Site l) ℂ) (E γ f c : ℝ) (m : ℕ)
    (hγ : 0 < γ) (B : Finset (Site l)) (ζ : Site l → ℂ) (o : Bool) (s : ℝ) (Z : Site l → ℝ) :
    0 ≤ YmFun' H0 E γ f c m B ζ o s Z := by
  unfold YmFun' ratioYm
  exact div_nonneg (crossing_probeF_nonneg _ (crossing_mass_nonneg H0 E γ hγ (Z, s)) _ _)
    (by positivity)

/-- `Y_m` scales as `c^{4m}` in the weight value. -/
private theorem crossing_Ym_scale (H0 : Matrix (Site l) (Site l) ℂ) (E γ f : ℝ) {c : ℝ}
    (hc : c ≠ 0) (c' : ℝ) (m : ℕ)
    (B : Finset (Site l)) (ζ : Site l → ℂ) (o : Bool) (s : ℝ) (Z : Site l → ℝ) :
    YmFun' H0 E γ f c' m B ζ o s Z = (c' / c) ^ (4 * m) * YmFun' H0 E γ f c m B ζ o s Z := by
  unfold YmFun' ratioYm probeF
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  have e : c' = c' / c * c := by field_simp
  conv_lhs => rw [e]
  ring

/-- The moving weight: `Y_m(c') ≤ e^{mΔ/25}Y_m(c)` for `0 ≤ c' ≤ ce^{Δ/100}`, `c > 0`. -/
private theorem crossing_Ym_move (H0 : Matrix (Site l) (Site l) ℂ) (E γ f : ℝ) (hγ : 0 < γ)
    {c c' Δ : ℝ} (hc : 0 < c)
    (hc' : 0 ≤ c') (hcc : c' ≤ c * Real.exp (Δ / 100)) (m : ℕ) (B : Finset (Site l))
    (ζ : Site l → ℂ) (o : Bool) (s : ℝ) (Z : Site l → ℝ) :
    YmFun' H0 E γ f c' m B ζ o s Z ≤ Real.exp (m / 25 * Δ) * YmFun' H0 E γ f c m B ζ o s Z := by
  rw [crossing_Ym_scale H0 E γ f hc.ne' c' m B ζ o s Z]
  refine mul_le_mul_of_nonneg_right ?_ (crossing_Ym_nonneg H0 E γ f c m hγ B ζ o s Z)
  have h1 : c' / c ≤ Real.exp (Δ / 100) := by rw [div_le_iff₀ hc]; linarith
  have h2 := pow_le_pow_left₀ (div_nonneg hc' hc.le) h1 (4 * m)
  rw [← Real.exp_natCast_mul] at h2
  refine h2.trans (le_of_eq (congrArg Real.exp ?_))
  push_cast; ring

/-- A hit at a state is a ratio of (7.3) at least one, in some orientation. -/
private theorem crossing_hit_iff (sc : Schedule) (H0 : Matrix (Site l) (Site l) ℂ)
    (E γ H f : ℝ) (B : Finset (Site l))
    (ζ : Site l → ℂ) (s : ℝ) (Z : Site l → ℝ) :
    Hit sc (stateData' H0 E γ (Z, s)) H s f B ζ ↔ ∃ o : Bool, 1 ≤ Y0Fun' H0 E γ H f B ζ o s Z ∨
      ∃ m ∈ sc.orders, 1 ≤ YmFun' H0 E γ f (sc.dw m s) m B ζ o s Z := by
  constructor
  · rintro ⟨z, hz, h⟩
    rcases hz with rfl | hz
    · exact ⟨true, h⟩
    · rw [Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨false, h⟩
  · rintro ⟨o, h⟩
    cases o
    · exact ⟨_, Set.mem_insert_of_mem _ rfl, h⟩
    · exact ⟨_, Set.mem_insert _ _, h⟩

/-- A good start bounds every ratio of (7.3) by `1/8`, in both orientations. -/
private theorem crossing_good (sc : Schedule) (H0 : Matrix (Site l) (Site l) ℂ) (E γ H f : ℝ)
    (B : Finset (Site l))
    (ζ : Site l → ℂ) (s : ℝ) (Z : Site l → ℝ)
    (h : GoodStart sc (stateData' H0 E γ (Z, s)) H s f B ζ) (o : Bool) :
    Y0Fun' H0 E γ H f B ζ o s Z ≤ 1 / 8 ∧
      ∀ m ∈ sc.orders, YmFun' H0 E γ f (sc.dw m s) m B ζ o s Z ≤ 1 / 8 := by
  cases o
  · exact h.2
  · exact h.1

/-- `J_k ≥ 0` at a state. -/
private theorem crossing_J_nonneg (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ) (hγ : 0 < γ)
    (p : (Site l → ℝ) × ℝ) (k : ℕ) :
    0 ≤ (stateData' H0 E γ p).J k := by
  refine Real.iSup_nonneg fun a => Finset.sum_nonneg fun b _ => ?_
  have hr : 0 ≤ (stateData' H0 E γ p).rho a b := by
    unfold RespData.rho; positivity
  exact mul_nonneg (mul_nonneg (crossing_mass_nonneg H0 E γ hγ p b) (pow_nonneg hr _))
    (sq_nonneg _)

/-- The drift of a `C²` ratio at a node: `Re 𝓛F ≤ b` gives `∂_sF + (β/2)ΔF ≤ b`. -/
private theorem crossing_drift {γ b : ℝ} {F : (Site l → ℝ) × ℝ → ℝ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) (h : (gen γ (fun p' => ((F p' : ℝ) : ℂ)) p).re ≤ b) :
    deriv (fun s => F (p.1, s)) p.2 + remVar γ p.2 / 2 *
      laplacianAt (fun Z => F (Z, p.2)) p.1 ≤ b := by
  rwa [crossing_gen_re hF] at h

/-- The bracket of a node step: `v·∑_y(∂_yF)² ≤ cΔ` from `∑_j |n_jF|² ≤ c` and
`v ≤ βΔ`. -/
private theorem crossing_bracket {γ c vS Δ : ℝ} (hγ : 0 < γ) {F : (Site l → ℝ) × ℝ → ℝ}
    {p : (Site l → ℝ) × ℝ} (hF : DifferentiableAt ℝ (fun Z => F (Z, p.2)) p.1)
    (h : ∑ j, ‖noiseCoef γ (fun p' => ((F p' : ℝ) : ℂ)) p j‖ ^ 2 ≤ c)
    (hv : vS ≤ remVar γ p.2 * Δ) (hΔ : 0 ≤ Δ) :
    vS * ∑ y, fderiv ℝ (fun Z => F (Z, p.2)) p.1 (Pi.single y 1) ^ 2 ≤ c * Δ := by
  simp only [crossing_noise_eq hγ hF] at h
  rw [← Finset.mul_sum] at h
  have hS : 0 ≤ ∑ y, fderiv ℝ (fun Z => F (Z, p.2)) p.1 (Pi.single y 1) ^ 2 :=
    Finset.sum_nonneg fun y _ => sq_nonneg _
  have h1 := mul_le_mul_of_nonneg_right hv hS
  have h2 := mul_le_mul_of_nonneg_right h hΔ
  nlinarith

/-- The slice `Z ↦ Y₀(s, Z)` is differentiable at a state of the root domain of `H₀ + diag Z`. -/
private theorem crossing_Y0_diff {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    (E γ H f : ℝ) (hγ : 0 < γ) {Z : Site l → ℝ} {s : ℝ}
    (hp : (Z, s) ∈ rootDomain' H0 E γ) (B : Finset (Site l)) {ζ : Site l → ℂ} (hζ : ζ ≠ 0)
    (o : Bool) (hH0 : H ≠ 0) : DifferentiableAt ℝ (Y0Fun' H0 E γ H f B ζ o s) Z := by
  have h := crossing_Y0_smooth hH E γ H f hγ hp B hζ o hH0
  have h2 : ContDiffAt ℝ 2 ((fun p' : (Site l → ℝ) × ℝ => Y0Fun' H0 E γ H f B ζ o p'.2 p'.1) ∘
      fun Z' : Site l → ℝ => (Z', s)) Z :=
    ContDiffAt.comp (g := fun p' : (Site l → ℝ) × ℝ => Y0Fun' H0 E γ H f B ζ o p'.2 p'.1)
      (f := fun Z' : Site l → ℝ => (Z', s)) Z h (contDiffAt_id.prodMk contDiffAt_const)
  exact h2.differentiableAt (by norm_num)

/-- The slice `Z ↦ Y_m(s, Z)` is differentiable at a state of the root domain of
`H₀ + diag Z`. -/
private theorem crossing_Ym_diff {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    (E γ f c : ℝ) (m : ℕ) (hγ : 0 < γ) {Z : Site l → ℝ} {s : ℝ}
    (hp : (Z, s) ∈ rootDomain' H0 E γ) (B : Finset (Site l)) {ζ : Site l → ℂ} (hζ : ζ ≠ 0)
    (o : Bool) : DifferentiableAt ℝ (YmFun' H0 E γ f c m B ζ o s) Z := by
  have h := crossing_Ym_smooth hH E γ f c m hγ hp B hζ o
  have h2 : ContDiffAt ℝ 2 ((fun p' : (Site l → ℝ) × ℝ => YmFun' H0 E γ f c m B ζ o p'.2 p'.1) ∘
      fun Z' : Site l → ℝ => (Z', s)) Z :=
    ContDiffAt.comp (g := fun p' : (Site l → ℝ) × ℝ => YmFun' H0 E γ f c m B ζ o p'.2 p'.1)
      (f := fun Z' : Site l → ℝ => (Z', s)) Z h (contDiffAt_id.prodMk contDiffAt_const)
  exact h2.differentiableAt (by norm_num)

/-- The drift of `Y₀` at a node from `Re 𝓛Y₀ ≤ b`. -/
private theorem crossing_Y0_drift {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    (E γ H f : ℝ) (hγ : 0 < γ) {Z : Site l → ℝ} {s : ℝ}
    (hp : (Z, s) ∈ rootDomain' H0 E γ) (B : Finset (Site l)) {ζ : Site l → ℂ} (hζ : ζ ≠ 0)
    (o : Bool) (hH0 : H ≠ 0) {b : ℝ}
    (h : (gen γ (fun p' => ((Y0Fun' H0 E γ H f B ζ o p'.2 p'.1 : ℝ) : ℂ)) (Z, s)).re ≤ b) :
    deriv (fun t => Y0Fun' H0 E γ H f B ζ o t Z) s +
      remVar γ s / 2 * laplacianAt (Y0Fun' H0 E γ H f B ζ o s) Z ≤ b :=
  crossing_drift (F := fun p' : (Site l → ℝ) × ℝ => Y0Fun' H0 E γ H f B ζ o p'.2 p'.1)
    (p := (Z, s)) (crossing_Y0_smooth hH E γ H f hγ hp B hζ o hH0) h

/-- The drift of `Y_m` and of its envelope at a node from the two bounds on `Re 𝓛`. -/
private theorem crossing_Ym_drift {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    (E γ f c : ℝ) (m : ℕ) (hγ : 0 < γ) {Z : Site l → ℝ} {s : ℝ}
    (hp : (Z, s) ∈ rootDomain' H0 E γ) (B : Finset (Site l)) {ζ : Site l → ℂ} (hζ : ζ ≠ 0)
    (o : Bool) {b b' : ℝ}
    (h : (gen γ (fun p' => ((YmFun' H0 E γ f c m B ζ o p'.2 p'.1 : ℝ) : ℂ)) (Z, s)).re ≤ b)
    (h' : (gen γ (fun p' => ((YmEnv' H0 E γ f c m B ζ o s p'.2 p'.1 : ℝ) : ℂ)) (Z, s)).re ≤ b') :
    deriv (fun t => YmFun' H0 E γ f c m B ζ o t Z) s +
        remVar γ s / 2 * laplacianAt (YmFun' H0 E γ f c m B ζ o s) Z ≤ b ∧
      (m : ℝ) / 25 * YmFun' H0 E γ f c m B ζ o s Z +
        (deriv (fun t => YmFun' H0 E γ f c m B ζ o t Z) s +
          remVar γ s / 2 * laplacianAt (YmFun' H0 E γ f c m B ζ o s) Z) ≤ b' := by
  have hs := crossing_Ym_smooth hH E γ f c m hγ hp B hζ o
  have e := crossing_gen_re (γ := γ)
    (F := fun p' : (Site l → ℝ) × ℝ => YmFun' H0 E γ f c m B ζ o p'.2 p'.1) (p := (Z, s)) hs
  have e' := crossing_env_gen hH E γ f c m hγ hp B hζ o
  refine ⟨?_, ?_⟩
  · rw [e] at h; exact h
  · rw [e', e] at h'; exact h'

/-- The bracket of a node step of `Y₀`. -/
private theorem crossing_Y0_br {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    (E γ H f : ℝ) (hγ : 0 < γ) {Z : Site l → ℝ} {s : ℝ}
    (hp : (Z, s) ∈ rootDomain' H0 E γ) (B : Finset (Site l)) {ζ : Site l → ℂ} (hζ : ζ ≠ 0)
    (o : Bool) (hH0 : H ≠ 0) {c vS Δ : ℝ}
    (h : ∑ j, ‖noiseCoef γ (fun p' => ((Y0Fun' H0 E γ H f B ζ o p'.2 p'.1 : ℝ) : ℂ)) (Z, s) j‖ ^ 2 ≤
      c) (hv : vS ≤ remVar γ s * Δ) (hΔ : 0 ≤ Δ) :
    vS * ∑ y, fderiv ℝ (Y0Fun' H0 E γ H f B ζ o s) Z (Pi.single y 1) ^ 2 ≤ c * Δ :=
  crossing_bracket (F := fun p' : (Site l → ℝ) × ℝ => Y0Fun' H0 E γ H f B ζ o p'.2 p'.1)
    (p := (Z, s)) hγ (crossing_Y0_diff hH E γ H f hγ hp B hζ o hH0) h hv hΔ

/-- The bracket of a node step of `Y_m`. -/
private theorem crossing_Ym_br {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    (E γ f c : ℝ) (m : ℕ) (hγ : 0 < γ) {Z : Site l → ℝ} {s : ℝ}
    (hp : (Z, s) ∈ rootDomain' H0 E γ) (B : Finset (Site l)) {ζ : Site l → ℂ} (hζ : ζ ≠ 0)
    (o : Bool) {c' vS Δ : ℝ}
    (h : ∑ j, ‖noiseCoef γ (fun p' => ((YmFun' H0 E γ f c m B ζ o p'.2 p'.1 : ℝ) : ℂ)) (Z, s) j‖ ^ 2 ≤
      c') (hv : vS ≤ remVar γ s * Δ) (hΔ : 0 ≤ Δ) :
    vS * ∑ y, fderiv ℝ (YmFun' H0 E γ f c m B ζ o s) Z (Pi.single y 1) ^ 2 ≤ c' * Δ :=
  crossing_bracket (F := fun p' : (Site l → ℝ) × ℝ => YmFun' H0 E γ f c m B ζ o p'.2 p'.1)
    (p := (Z, s)) hγ (crossing_Ym_diff hH E γ f c m hγ hp B hζ o) h hv hΔ

end Node

/-! ### The step sums on a fine grid -/

/-- `e^u ≤ 1 + 2u ≤ 2` and `e^u − 1 − u ≤ u²` for `0 ≤ u ≤ 1/2`. -/
private theorem crossing_exp_small {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1 / 2) :
    Real.exp u - 1 - u ≤ u ^ 2 ∧ Real.exp u - 1 ≤ 2 * u ∧ Real.exp u ≤ 2 := by
  have h := Real.abs_exp_sub_one_sub_id_le (x := u) (by rw [abs_of_nonneg h0]; linarith)
  have h' := (abs_le.1 h).2
  refine ⟨h', by nlinarith, by nlinarith⟩

/-- The cap of the centered step on a fine step: `≤ 4(1 + κ)KΔx²`. -/
private theorem crossing_ddc_le {K x κ Δ v : ℝ} (hK : 0 ≤ K) (hx : 1 ≤ x) (hκ : 0 ≤ κ)
    (hΔ : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) (hu : κ * Δ ≤ 1 / 2) (hv : 0 ≤ v) (hvΔ : v ≤ Δ) :
    crossing_ddc K x κ Δ v ≤ 4 * (1 + κ) * K * Δ * x ^ 2 := by
  obtain ⟨-, he1, he2⟩ := crossing_exp_small (mul_nonneg hκ hΔ) hu
  have hs : Real.sqrt v ≤ 1 := by
    rw [Real.sqrt_le_one]; linarith
  have hx2 : x ≤ x ^ 2 := by nlinarith
  have hE0 : 0 ≤ Real.exp (κ * Δ) - 1 := by
    have := Real.one_le_exp (mul_nonneg hκ hΔ); linarith
  unfold crossing_ddc
  have t1 : Real.exp (κ * Δ) * K * v * x ^ 2 / 2 ≤ K * Δ * x ^ 2 := by
    have : Real.exp (κ * Δ) * K * v ≤ 2 * K * Δ := by
      have := mul_le_mul he2 (mul_le_mul_of_nonneg_left hvΔ hK) (mul_nonneg hK hv) zero_le_two
      nlinarith
    nlinarith [sq_nonneg x]
  have t2 : Real.sqrt v * x * ((Real.exp (κ * Δ) - 1) * K + K * Δ) ≤
      x ^ 2 * ((2 * κ + 1) * K * Δ) := by
    have h1 : (Real.exp (κ * Δ) - 1) * K + K * Δ ≤ (2 * κ + 1) * K * Δ := by nlinarith
    have h2 : 0 ≤ (Real.exp (κ * Δ) - 1) * K + K * Δ := by positivity
    have h3 : Real.sqrt v * x ≤ x ^ 2 := by nlinarith [Real.sqrt_nonneg v]
    exact mul_le_mul h3 h1 h2 (sq_nonneg x)
  nlinarith

/-- The step budget on a fine step: `≤ Kd^{3/2}v^{3/2} + 3K·gaussTail + (1 + κ)²(3 + j)(d + 1)KΔ²`. -/
private theorem crossing_eeB_le {d K x κ j Δ v β : ℝ} (hd : 0 ≤ d) (hK : 1 ≤ K) (hx : 1 ≤ x)
    (hκ : 0 ≤ κ) (hj : 0 ≤ j) (hΔ : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) (hu : κ * Δ ≤ 1 / 2) (hv : 0 ≤ v)
    (hvΔ : v ≤ Δ) (hβ : 0 ≤ β) (hβ1 : β ≤ 1) :
    crossing_eeB d K x κ j Δ v β ≤ K * (d ^ (3 / 2 : ℝ) * v ^ (3 / 2 : ℝ)) +
      3 * K * gaussTail d x + (1 + κ) ^ 2 * (3 + j) * ((d + 1) * K) * Δ ^ 2 := by
  obtain ⟨he0, he1, he2⟩ := crossing_exp_small (mul_nonneg hκ hΔ) hu
  have hE0 : 0 ≤ Real.exp (κ * Δ) - 1 - κ * Δ := by
    have := Real.add_one_le_exp (κ * Δ); linarith
  have hK0 : 0 ≤ K := by linarith
  have hgT : 0 ≤ gaussTail d x := by unfold gaussTail; positivity
  have hs : Real.sqrt v ≤ 1 := by rw [Real.sqrt_le_one]; linarith
  have hsx : Real.sqrt v / x ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  have hTE : 0 ≤ taylorErr d v x := by
    unfold taylorErr
    have : 0 ≤ d ^ (3 / 2 : ℝ) * v ^ (3 / 2 : ℝ) / 2 :=
      div_nonneg (mul_nonneg (Real.rpow_nonneg hd _) (Real.rpow_nonneg hv _)) zero_le_two
    have : 0 ≤ (Real.sqrt v / x + v / 2) * gaussTail d x :=
      mul_nonneg (by positivity) hgT
    linarith
  have hT1 : Real.exp (κ * Δ) * K * taylorErr d v x ≤
      K * (d ^ (3 / 2 : ℝ) * v ^ (3 / 2 : ℝ)) + 3 * K * gaussTail d x := by
    have h1 : Real.exp (κ * Δ) * K * taylorErr d v x ≤ 2 * K * taylorErr d v x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he2 hK0) hTE
    have h2 : (Real.sqrt v / x + v / 2) * gaussTail d x ≤ 3 / 2 * gaussTail d x :=
      mul_le_mul_of_nonneg_right (by linarith) hgT
    have h3 : 2 * K * taylorErr d v x = K * (d ^ (3 / 2 : ℝ) * v ^ (3 / 2 : ℝ)) +
        2 * K * ((Real.sqrt v / x + v / 2) * gaussTail d x) := by unfold taylorErr; ring
    have h4 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 2 * K)
    linarith
  set D' := (d + 1) * K with hD'
  have hD1 : 1 ≤ D' := by nlinarith
  have hdK : d * K ≤ D' := by nlinarith
  have hdKΔ : d * K + K * Δ ≤ D' := by nlinarith
  have hKD : K ≤ D' := by nlinarith
  unfold crossing_eeB
  have t2 : (Real.exp (κ * Δ) - 1) * (v / 2) * (d * K) ≤ κ * D' * Δ ^ 2 := by
    have := mul_le_mul (mul_le_mul he1 (show v / 2 ≤ Δ / 2 by linarith) (by linarith)
      (by positivity)) hdK (by positivity) (by positivity)
    nlinarith
  have t3 : v / 2 * (K * Δ) ≤ D' * Δ ^ 2 / 2 := by
    have := mul_le_mul (show v / 2 ≤ Δ / 2 by linarith) (mul_le_mul_of_nonneg_right hKD hΔ)
      (by positivity) (by positivity)
    nlinarith
  have t4 : β * Δ ^ 2 / 2 * (d * K + K * Δ) ≤ D' * Δ ^ 2 / 2 := by
    have := mul_le_mul (show β * Δ ^ 2 / 2 ≤ Δ ^ 2 / 2 by nlinarith) hdKΔ (by positivity)
      (by positivity)
    nlinarith
  have hin : j / 8 + β / 2 * (d * K + K * Δ) ≤ j / 8 + D' / 2 := by
    have := mul_le_mul hβ1 hdKΔ (by positivity) zero_le_one
    nlinarith
  have hin0 : 0 ≤ j / 8 + β / 2 * (d * K + K * Δ) := by positivity
  have t5 : (Real.exp (κ * Δ) - 1 - κ * Δ) *
      (1 + Δ * (j / 8 + β / 2 * (d * K + K * Δ)) + K * Δ ^ 2) ≤ κ ^ 2 * (3 + j) * D' * Δ ^ 2 := by
    have h1 : 1 + Δ * (j / 8 + β / 2 * (d * K + K * Δ)) + K * Δ ^ 2 ≤ (3 + j) * D' := by
      have a1 : Δ * (j / 8 + β / 2 * (d * K + K * Δ)) ≤ j / 8 + D' / 2 := by
        have := mul_le_mul hΔ1 hin hin0 zero_le_one; linarith
      have a2 : K * Δ ^ 2 ≤ D' := by
        have : Δ ^ 2 ≤ 1 := by nlinarith
        nlinarith
      nlinarith
    have := mul_le_mul he0 h1 (by positivity) (by positivity)
    exact this.trans (le_of_eq (by ring))
  have t6 : κ * Δ * (Δ * (j / 8 + β / 2 * (d * K + K * Δ))) ≤ κ * (1 + j) * D' * Δ ^ 2 := by
    have hjD : j ≤ j * D' := le_mul_of_one_le_right hj hD1
    have h1 : j / 8 + D' / 2 ≤ (1 + j) * D' := by linarith
    have := mul_le_mul_of_nonneg_left (hin.trans h1) (show 0 ≤ κ * Δ * Δ by positivity)
    calc κ * Δ * (Δ * (j / 8 + β / 2 * (d * K + K * Δ)))
        = κ * Δ * Δ * (j / 8 + β / 2 * (d * K + K * Δ)) := by ring
      _ ≤ κ * Δ * Δ * ((1 + j) * D') := this
      _ = κ * (1 + j) * D' * Δ ^ 2 := by ring
  have t7 : κ * Δ * (K * Δ ^ 2) ≤ κ * D' * Δ ^ 2 := by
    have h1 : κ * Δ * (K * Δ ^ 2) = (κ * K * Δ ^ 2) * Δ := by ring
    have h2 : (κ * K * Δ ^ 2) * Δ ≤ κ * K * Δ ^ 2 :=
      mul_le_of_le_one_right (by positivity) hΔ1
    have h3 : κ * K * Δ ^ 2 ≤ κ * D' * Δ ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKD hκ) (sq_nonneg Δ)
    linarith
  have t8 : K * Δ ^ 2 ≤ D' * Δ ^ 2 := mul_le_mul_of_nonneg_right hKD (sq_nonneg Δ)
  have hsum : κ * D' * Δ ^ 2 + D' * Δ ^ 2 / 2 + D' * Δ ^ 2 / 2 + κ ^ 2 * (3 + j) * D' * Δ ^ 2 +
      κ * (1 + j) * D' * Δ ^ 2 + κ * D' * Δ ^ 2 + D' * Δ ^ 2 ≤
      (1 + κ) ^ 2 * (3 + j) * D' * Δ ^ 2 := by
    have hDΔ : 0 ≤ D' * Δ ^ 2 := by positivity
    have e : (1 + κ) ^ 2 * (3 + j) - (κ + 1 / 2 + 1 / 2 + κ ^ 2 * (3 + j) + κ * (1 + j) + κ + 1) =
        1 + j + 3 * κ + κ * j := by ring
    have h0 : 0 ≤ 1 + j + 3 * κ + κ * j := by positivity
    have := mul_le_mul_of_nonneg_left (show κ + 1 / 2 + 1 / 2 + κ ^ 2 * (3 + j) + κ * (1 + j) +
      κ + 1 ≤ (1 + κ) ^ 2 * (3 + j) by linarith) hDΔ
    calc _ = D' * Δ ^ 2 * (κ + 1 / 2 + 1 / 2 + κ ^ 2 * (3 + j) + κ * (1 + j) + κ + 1) := by ring
      _ ≤ D' * Δ ^ 2 * ((1 + κ) ^ 2 * (3 + j)) := this
      _ = _ := by ring
  linarith

/-- The truncation level makes the Gaussian tail small:
`e^{−x²/2} ≤ 1/(2nd·N_g^{A_F}N_g⁶)` for `x ≥ truncCap(d, n, N_g, A_F + 4)`. -/
private theorem crossing_tail {n dn : ℕ} {Ng AF x : ℝ} (hn : 1 ≤ n) (hdn : 1 ≤ dn) (hNg : 1 ≤ Ng)
    (htr : truncCap dn n Ng (AF + 4) ≤ x) :
    Real.exp (-x ^ 2 / 2) ≤ 1 / (2 * n * dn * (Ng ^ AF * Ng ^ 6)) := by
  have hNg0 : 0 < Ng := by linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd1 : (1 : ℝ) ≤ dn := by exact_mod_cast hdn
  have hl1 : 0 ≤ Real.log (2 * n * dn) := Real.log_nonneg (by nlinarith)
  have hl2 : 0 ≤ Real.log Ng := Real.log_nonneg hNg
  have hAF : 0 ≤ 2 * Real.log (2 * n * dn) + 2 * (AF + 4 + 2) * Real.log Ng ∨
      2 * Real.log (2 * n * dn) + 2 * (AF + 4 + 2) * Real.log Ng < 0 := le_or_gt _ _
  have hx2' : 2 * Real.log (2 * n * dn) + 2 * (AF + 4 + 2) * Real.log Ng ≤ x ^ 2 := by
    rcases hAF with ha0 | ha0
    · have hx0 : 0 ≤ x := le_trans (Real.sqrt_nonneg _) htr
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) htr 2
      rwa [Real.sq_sqrt ha0] at this
    · nlinarith [sq_nonneg x]
  have hpow : Ng ^ (AF + 6) = Ng ^ AF * Ng ^ 6 := by
    rw [Real.rpow_add hNg0, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have e : Real.exp (-Real.log (2 * n * dn) + -((AF + 6) * Real.log Ng)) =
      1 / (2 * n * dn * (Ng ^ AF * Ng ^ 6)) := by
    rw [Real.exp_add, Real.exp_neg, Real.exp_log (by positivity), ← hpow,
      Real.rpow_def_of_pos hNg0, Real.exp_neg, mul_comm (AF + 6)]
    ring
  rw [← e]
  exact Real.exp_le_exp.2 (by linarith)

/-- The Gaussian-tail part of the step budget: `3K·gaussTail(d, x) ≤ 9/(2nN_g⁵)`. -/
private theorem crossing_gtail {n dn : ℕ} {Ng K x : ℝ} (hn : 1 ≤ n) (hdn : 1 ≤ dn)
    (hNg : 1 ≤ Ng) (hK : 0 < K) (hxN : x ≤ Ng) (hdN : (dn : ℝ) ≤ Ng)
    (he : Real.exp (-x ^ 2 / 2) ≤ 1 / (2 * n * dn * (K * Ng ^ 6))) :
    3 * K * gaussTail dn x ≤ 9 / (2 * n * Ng ^ 5) := by
  have hn1 : (0 : ℝ) < n := by exact_mod_cast hn
  have hd1 : (0 : ℝ) < dn := by exact_mod_cast hdn
  have hNg0 : 0 < Ng := by linarith
  unfold gaussTail
  have h1 : (dn : ℝ) * (x + 1 + dn) ≤ dn * (3 * Ng) :=
    mul_le_mul_of_nonneg_left (by linarith) hd1.le
  have h2 : 3 * K * ((dn : ℝ) * (x + 1 + dn) * Real.exp (-x ^ 2 / 2)) ≤
      3 * K * ((dn : ℝ) * (3 * Ng) * (1 / (2 * n * dn * (K * Ng ^ 6)))) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul h1 he (Real.exp_pos _).le (by positivity)
  have e : 3 * K * ((dn : ℝ) * (3 * Ng) * (1 / (2 * n * dn * (K * Ng ^ 6)))) =
      9 / (2 * n * Ng ^ 5) := by field_simp; ring
  linarith

/-- The Taylor part of the step budget on a fine step: `K d^{3/2} v^{3/2} ≤ Δ/r^{14}` for
`v ≤ Δ ≤ 1/(K²r⁴⁰)`, `d ≤ r⁴`. -/
private theorem crossing_taylorPart {r K d v Δ : ℝ} (hr : 0 ≤ r) (hK : 0 < K) (hd : 0 ≤ d)
    (hdr : d ≤ r ^ 4) (hv : 0 ≤ v) (hvΔ : v ≤ Δ) (hΔ : Δ ≤ 1 / (K ^ 2 * r ^ 40)) (hr1 : 1 ≤ r) :
    K * (d ^ (3 / 2 : ℝ) * v ^ (3 / 2 : ℝ)) ≤ 1 / r ^ 14 * Δ := by
  have hrpos : 0 < r := by linarith
  have h32 : (r ^ 4) ^ (3 / 2 : ℝ) = r ^ 6 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr]
    norm_num
  have hd32 : d ^ (3 / 2 : ℝ) ≤ r ^ 6 := by
    rw [← h32]; exact Real.rpow_le_rpow hd hdr (by norm_num)
  have hv32 : v ^ (3 / 2 : ℝ) = v * Real.sqrt v := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' hv (by norm_num),
      Real.rpow_one, Real.sqrt_eq_rpow]
  have hsM : Real.sqrt (1 / (K ^ 2 * r ^ 40)) = 1 / (K * r ^ 20) := by
    rw [show 1 / (K ^ 2 * r ^ 40) = (1 / (K * r ^ 20)) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have hsv : Real.sqrt v ≤ 1 / (K * r ^ 20) := by
    rw [← hsM]; exact Real.sqrt_le_sqrt (hvΔ.trans hΔ)
  have hΔ0 : 0 ≤ Δ := hv.trans hvΔ
  have h1 : v ^ (3 / 2 : ℝ) ≤ Δ * (1 / (K * r ^ 20)) := by
    rw [hv32]; exact mul_le_mul hvΔ hsv (Real.sqrt_nonneg _) hΔ0
  have h2 : d ^ (3 / 2 : ℝ) * v ^ (3 / 2 : ℝ) ≤ r ^ 6 * (Δ * (1 / (K * r ^ 20))) :=
    mul_le_mul hd32 h1 (Real.rpow_nonneg hv _) (by positivity)
  have h3 := mul_le_mul_of_nonneg_left h2 hK.le
  have e : K * (r ^ 6 * (Δ * (1 / (K * r ^ 20)))) = 1 / r ^ 14 * Δ := by field_simp
  linarith

/-- The second-order part of the step budget on a fine step. -/
private theorem crossing_secondPart {r K d κ j C Δ : ℝ} (hr1 : 1 ≤ r) (hK : 1 ≤ K) (hd : 0 ≤ d)
    (hdr : d + 1 ≤ 2 * r ^ 4) (hκ : 0 ≤ κ) (hj : 0 ≤ j) (hC : (1 + κ) ^ 2 * (3 + j) ≤ C)
    (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ 1 / (K ^ 2 * r ^ 40)) :
    (1 + κ) ^ 2 * (3 + j) * ((d + 1) * K) * Δ ^ 2 ≤ 2 * C / r ^ 36 * Δ := by
  have hrpos : 0 < r := by linarith
  have hK0 : 0 < K := by linarith
  have h3 : K * Δ ≤ 1 / r ^ 40 := by
    have h := mul_le_mul_of_nonneg_left hΔ hK0.le
    have e : K * (1 / (K ^ 2 * r ^ 40)) = (1 / K) * (1 / r ^ 40) := by field_simp
    have h4 : (1 / K) * (1 / r ^ 40) ≤ 1 * (1 / r ^ 40) :=
      mul_le_mul_of_nonneg_right ((div_le_one hK0).2 hK) (by positivity)
    linarith
  have hC0 : 0 ≤ C := le_trans (by positivity) hC
  have hA : (1 + κ) ^ 2 * (3 + j) * (d + 1) ≤ C * (2 * r ^ 4) :=
    mul_le_mul hC hdr (by positivity) hC0
  have h5 : (1 + κ) ^ 2 * (3 + j) * (d + 1) * (K * Δ) ≤ C * (2 * r ^ 4) * (1 / r ^ 40) :=
    mul_le_mul hA h3 (by positivity) (by positivity)
  have h6 := mul_le_mul_of_nonneg_right h5 hΔ0
  have e1 : (1 + κ) ^ 2 * (3 + j) * ((d + 1) * K) * Δ ^ 2 =
      (1 + κ) ^ 2 * (3 + j) * (d + 1) * (K * Δ) * Δ := by ring
  have e2 : C * (2 * r ^ 4) * (1 / r ^ 40) * Δ = 2 * C / r ^ 36 * Δ := by field_simp
  linarith

/-- The sum of the squared caps on a fine grid: `∑ ddc² ≤ r^{−28}` for `N_g = r⁴`. -/
private theorem crossing_ddcSum {r K x κ span k : ℝ} {m : ℕ} {Δ v : ℕ → ℝ} (hr1 : 1 ≤ r)
    (hkr : 64 * (1 + k) ^ 2 ≤ r ^ 3) (hK : 1 ≤ K) (hx : 1 ≤ x) (hx2 : x ^ 2 ≤ r ^ 4)
    (hκ0 : 0 ≤ κ) (hκ : κ ≤ k)
    (hΔ : ∀ i, 0 ≤ Δ i ∧ Δ i ≤ 1 / (K ^ 2 * r ^ 40) ∧ 0 ≤ v i ∧ v i ≤ Δ i)
    (hΔ1 : ∀ i, Δ i ≤ 1) (hu : ∀ i, κ * Δ i ≤ 1 / 2)
    (hspan : ∑ i ∈ Finset.range m, Δ i ≤ span) (hspan4 : span ≤ 4 * r) :
    ∑ i ∈ Finset.range m, crossing_ddc K x κ (Δ i) (v i) ^ 2 ≤ 1 / r ^ 28 := by
  have hrpos : 0 < r := by linarith
  have hK0 : 0 < K := by linarith
  have hper : ∀ i, crossing_ddc K x κ (Δ i) (v i) ^ 2 ≤ 16 * (1 + k) ^ 2 / r ^ 32 * Δ i := by
    intro i
    obtain ⟨h0, hM', hv0, hvΔ⟩ := hΔ i
    have hc := crossing_ddc_le hK0.le hx hκ0 h0 (hΔ1 i) (hu i) hv0 hvΔ
    have hc0 := crossing_ddc_nonneg hK0.le (by linarith : (0 : ℝ) ≤ x) hκ0 h0 hv0
    have h1 := pow_le_pow_left₀ hc0 hc 2
    have hKΔ : K ^ 2 * Δ i ≤ 1 / r ^ 40 := by
      have h := mul_le_mul_of_nonneg_left hM' (sq_nonneg K)
      have e : K ^ 2 * (1 / (K ^ 2 * r ^ 40)) = 1 / r ^ 40 := by field_simp
      linarith
    have hx4 : (x ^ 2) ^ 2 ≤ r ^ 8 := by
      have := pow_le_pow_left₀ (sq_nonneg x) hx2 2
      have e : (r ^ 4) ^ 2 = r ^ 8 := by ring
      linarith
    have hκk : (1 + κ) ^ 2 ≤ (1 + k) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h2 : 16 * (1 + κ) ^ 2 * (K ^ 2 * Δ i) * (x ^ 2) ^ 2 ≤
        16 * (1 + k) ^ 2 * (1 / r ^ 40) * r ^ 8 := by
      have a1 : 16 * (1 + κ) ^ 2 ≤ 16 * (1 + k) ^ 2 := by linarith
      have a2 := mul_le_mul a1 hKΔ (by positivity) (by positivity)
      exact mul_le_mul a2 hx4 (by positivity) (by positivity)
    have h3 := mul_le_mul_of_nonneg_right h2 h0
    have e1 : (4 * (1 + κ) * K * Δ i * x ^ 2) ^ 2 =
        16 * (1 + κ) ^ 2 * (K ^ 2 * Δ i) * (x ^ 2) ^ 2 * Δ i := by ring
    have e2 : 16 * (1 + k) ^ 2 * (1 / r ^ 40) * r ^ 8 * Δ i = 16 * (1 + k) ^ 2 / r ^ 32 * Δ i := by
      field_simp
    linarith
  have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.range m) => hper i
  rw [← Finset.mul_sum] at hs
  have hc : 0 ≤ 16 * (1 + k) ^ 2 / r ^ 32 := by positivity
  have h1 := mul_le_mul_of_nonneg_left (hspan.trans hspan4) hc
  have h2 : 16 * (1 + k) ^ 2 / r ^ 32 * (4 * r) ≤ 1 / r ^ 28 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have e : 16 * (1 + k) ^ 2 * (4 * r) * r ^ 28 = (64 * (1 + k) ^ 2) * r ^ 29 := by ring
    have h3 := mul_le_mul_of_nonneg_right hkr (by positivity : (0 : ℝ) ≤ r ^ 29)
    have e2 : r ^ 3 * r ^ 29 = 1 * r ^ 32 := by ring
    linarith
  linarith

/-- The sum of the step budgets on a fine grid: `∑ budget ≤ r^{−12}` for `N_g = r⁴`. -/
private theorem crossing_eeSum {r K Ng AF x κ j span k : ℝ} {dn n m : ℕ} {Δ v β : ℕ → ℝ}
    (hr1 : 1 ≤ r) (hr4 : r ^ 4 = Ng) (hk : 12 ≤ r) (hkr : 24 * ((1 + k) ^ 2 * (3 + 4 * k)) ≤ r)
    (hK : K = Ng ^ AF) (hK1 : 1 ≤ K) (hx : 1 ≤ x) (hx2 : x ^ 2 ≤ Ng) (hdn1 : 1 ≤ dn)
    (hdn : (dn : ℝ) ≤ Ng) (hmn : m ≤ n) (htr : truncCap dn n Ng (AF + 4) ≤ x)
    (hκ0 : 0 ≤ κ) (hκ : κ ≤ k) (hj0 : 0 ≤ j) (hj : j ≤ 4 * k)
    (hΔ : ∀ i, 0 ≤ Δ i ∧ Δ i ≤ 1 / (K ^ 2 * r ^ 40) ∧ 0 ≤ v i ∧ v i ≤ Δ i ∧ 0 ≤ β i ∧ β i ≤ 1)
    (hΔ1 : ∀ i, Δ i ≤ 1) (hu : ∀ i, κ * Δ i ≤ 1 / 2)
    (hspan : ∑ i ∈ Finset.range m, Δ i ≤ span) (hspan4 : span ≤ 4 * r) :
    ∑ i ∈ Finset.range m, crossing_eeB dn K x κ j (Δ i) (v i) (β i) ≤ 1 / r ^ 12 := by
  have hrpos : 0 < r := by linarith
  have hK0 : 0 < K := by linarith
  have hr0 : 0 ≤ r := hrpos.le
  have hNg1 : 1 ≤ Ng := by rw [← hr4]; exact one_le_pow₀ hr1
  have hd0 : (0 : ℝ) ≤ dn := Nat.cast_nonneg _
  have hk0 : 0 ≤ k := hκ0.trans hκ
  set C : ℝ := (1 + k) ^ 2 * (3 + 4 * k) with hC
  have hxN : x ≤ Ng := le_trans (le_self_pow₀ hx (by norm_num : (2 : ℕ) ≠ 0)) hx2
  have hper : ∀ i < m, crossing_eeB dn K x κ j (Δ i) (v i) (β i) ≤
      (1 / r ^ 14 + 2 * C / r ^ 36) * Δ i + 9 / (2 * n * r ^ 20) := by
    intro i hi
    obtain ⟨h0, hM', hv0, hvΔ, hβ0, hβ1⟩ := hΔ i
    have hb := crossing_eeB_le hd0 hK1 hx hκ0 hj0 h0 (hΔ1 i) (hu i) hv0 hvΔ hβ0 hβ1
    have ha := crossing_taylorPart hr0 hK0 hd0 (by rw [hr4]; exact hdn) hv0 hvΔ hM' hr1
    have he := crossing_tail (show 1 ≤ n by omega) hdn1 hNg1 htr
    rw [← hK] at he
    have hb2 := crossing_gtail (show 1 ≤ n by omega) hdn1 hNg1 hK0 hxN hdn he
    have e : Ng ^ 5 = r ^ 20 := by rw [← hr4]; ring
    rw [e] at hb2
    have hCk : (1 + κ) ^ 2 * (3 + j) ≤ C :=
      mul_le_mul (pow_le_pow_left₀ (by linarith) (show 1 + κ ≤ 1 + k by linarith) 2)
        (by linarith) (by positivity) (by positivity)
    have hc := crossing_secondPart hr1 hK1 hd0 (by rw [hr4]; linarith) hκ0 hj0 hCk h0 hM'
    have e2 : (1 / r ^ 14 + 2 * C / r ^ 36) * Δ i = 1 / r ^ 14 * Δ i + 2 * C / r ^ 36 * Δ i := by
      ring
    linarith
  by_cases hm0 : m = 0
  · subst hm0; simp only [Finset.range_zero, Finset.sum_empty]; positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hs := Finset.sum_le_sum fun i (hi : i ∈ Finset.range m) => hper i (Finset.mem_range.1 hi)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hs
  have hc : 0 ≤ 1 / r ^ 14 + 2 * C / r ^ 36 := by positivity
  have h1 := mul_le_mul_of_nonneg_left (hspan.trans hspan4) hc
  have h2 : (m : ℝ) * (9 / (2 * n * r ^ 20)) ≤ n * (9 / (2 * n * r ^ 20)) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hmn) (by positivity)
  have e : (1 / r ^ 14 + 2 * C / r ^ 36) * (4 * r) + n * (9 / (2 * n * r ^ 20)) =
      (4 / r + 8 * C / r ^ 23 + 9 / (2 * r ^ 8)) * (1 / r ^ 12) := by
    field_simp; ring
  have h3 : 4 / r ≤ 1 / 3 := by
    rw [div_le_iff₀ hrpos]; linarith
  have h4 : 8 * C / r ^ 23 ≤ 1 / 3 := by
    rw [div_le_iff₀ (by positivity)]
    have : r ≤ r ^ 23 := le_self_pow₀ hr1 (by norm_num)
    linarith
  have h5 : 9 / (2 * r ^ 8) ≤ 1 / 3 := by
    rw [div_le_iff₀ (by positivity)]
    have : r ^ 2 ≤ r ^ 8 := pow_le_pow_right₀ hr1 (by norm_num)
    nlinarith
  have h6 : (4 / r + 8 * C / r ^ 23 + 9 / (2 * r ^ 8)) * (1 / r ^ 12) ≤ 1 * (1 / r ^ 12) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith

/-- The fourth root of `N_g ≥ R₀⁴` is at least `R₀`. -/
private theorem crossing_root {Ng R0 : ℝ} (hN : R0 ^ 4 ≤ Ng) :
    Real.sqrt (Real.sqrt Ng) ^ 4 = Ng ∧ R0 ≤ Real.sqrt (Real.sqrt Ng) := by
  have hNg0 : 0 ≤ Ng := le_trans (by positivity) hN
  have hr4 : Real.sqrt (Real.sqrt Ng) ^ 4 = Ng := by
    have h1 : Real.sqrt (Real.sqrt Ng) ^ 2 = Real.sqrt Ng := Real.sq_sqrt (Real.sqrt_nonneg _)
    calc Real.sqrt (Real.sqrt Ng) ^ 4 = (Real.sqrt (Real.sqrt Ng) ^ 2) ^ 2 := by ring
      _ = Ng := by rw [h1, Real.sq_sqrt hNg0]
  refine ⟨hr4, ?_⟩
  by_contra h
  have := pow_lt_pow_left₀ (lt_of_not_ge h) (Real.sqrt_nonneg _) (by norm_num : (4 : ℕ) ≠ 0)
  linarith

/-- `N_g^{−(2A_F + 10)} = 1/(K²r⁴⁰)` with `K = N_g^{A_F}`, `N_g = r⁴`. -/
private theorem crossing_meshPow {Ng AF r : ℝ} (hNg0 : 0 < Ng) (hr4 : r ^ 4 = Ng) :
    Ng ^ (-(2 * AF + 10)) = 1 / ((Ng ^ AF) ^ 2 * r ^ 40) := by
  have h10 : Ng ^ (10 : ℕ) = r ^ 40 := by rw [← hr4]; ring
  rw [Real.rpow_neg hNg0.le, Real.rpow_add hNg0, mul_comm 2 AF, Real.rpow_mul hNg0.le,
    Real.rpow_two, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, h10]
  ring

/-- `N_g^{−p} = 1/r^{4p}` with `N_g = r⁴`. -/
private theorem crossing_negPow {Ng r : ℝ} (hNg0 : 0 < Ng) (hr4 : r ^ 4 = Ng) (p : ℕ) :
    Ng ^ (-(p : ℝ)) = 1 / r ^ (4 * p) := by
  rw [Real.rpow_neg hNg0.le, Real.rpow_natCast, ← hr4, ← pow_mul]
  ring

/-- The step sums on a fine grid, for `N_g ≥ N₀(k)`: `∑ ddc² ≤ N_g^{−7}`,
`∑ budget ≤ N_g^{−3}`, and `4kδ_g ≤ 1/8`. -/
private theorem crossing_numerics (k : ℕ) :
    ∃ N0 : ℝ, 1 ≤ N0 ∧ ∀ (Ng AF x κ j span : ℝ) (dn n m : ℕ) (Δ v β : ℕ → ℝ),
      N0 ≤ Ng → 0 ≤ AF → 1 ≤ x → x ^ 2 ≤ Ng → 1 ≤ dn → (dn : ℝ) ≤ Ng → m ≤ n →
      truncCap dn n Ng (AF + 4) ≤ x →
      0 ≤ κ → κ ≤ k → 0 ≤ j → j ≤ 4 * k →
      (∀ i, 0 ≤ Δ i ∧ Δ i ≤ Ng ^ (-(2 * AF + 10)) ∧ 0 ≤ v i ∧ v i ≤ Δ i ∧ 0 ≤ β i ∧ β i ≤ 1) →
      ∑ i ∈ Finset.range m, Δ i ≤ span → span ≤ 1 + Real.log Ng →
      ∑ i ∈ Finset.range m, crossing_ddc (Ng ^ AF) x κ (Δ i) (v i) ^ 2 ≤ Ng ^ (-7 : ℝ) ∧
      ∑ i ∈ Finset.range m, crossing_eeB dn (Ng ^ AF) x κ j (Δ i) (v i) (β i) ≤
        Ng ^ (-3 : ℝ) ∧
      4 * k * Ng ^ (-(2 * AF + 10)) ≤ 1 / 8 ∧ ∀ i, κ * Δ i ≤ 1 / 2 := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hk1 : (1 : ℝ) ≤ 1 + k := by linarith
  set R0 : ℝ := 2000 * (1 + (k : ℝ)) ^ 5 with hR0
  have hp3 : 1 + (k : ℝ) ≤ (1 + k) ^ 3 := le_self_pow₀ hk1 (by norm_num)
  have hp35 : (1 + (k : ℝ)) ^ 3 ≤ (1 + k) ^ 5 := pow_le_pow_right₀ hk1 (by norm_num)
  have hp1 : 1 ≤ (1 + (k : ℝ)) ^ 3 := one_le_pow₀ hk1
  have hR1 : 2000 ≤ R0 := by nlinarith
  refine ⟨R0 ^ 4, one_le_pow₀ (by linarith), ?_⟩
  intro Ng AF x κ j span dn n m Δ v β hN hAF hx hx2 hdn1 hdn hmn htr hκ0 hκ hj0 hj hΔ hspan hlog
  obtain ⟨hr4, hR⟩ := crossing_root hN
  set r := Real.sqrt (Real.sqrt Ng) with hr_def
  have hr1 : 1 ≤ r := by linarith
  have hrpos : 0 < r := by linarith
  have hNg1 : 1 ≤ Ng := by rw [← hr4]; exact one_le_pow₀ hr1
  have hNg0 : 0 < Ng := by linarith
  have hkr : 96 * (1 + (k : ℝ)) ^ 3 ≤ r := by nlinarith
  set K := Ng ^ AF with hK_def
  have hK1 : 1 ≤ K := Real.one_le_rpow hNg1 hAF
  have hM := crossing_meshPow (AF := AF) hNg0 hr4
  rw [← hK_def] at hM
  have hspan4 : span ≤ 4 * r := by
    have h1 : Real.log Ng = 4 * Real.log r := by rw [← hr4, Real.log_pow]; norm_num
    have h2 := Real.log_le_sub_one_of_pos hrpos
    linarith
  have hMle : 1 / (K ^ 2 * r ^ 40) ≤ 1 / r ^ 40 := by
    apply one_div_le_one_div_of_le (by positivity)
    have : 1 ≤ K ^ 2 := one_le_pow₀ hK1
    have : 0 < r ^ 40 := by positivity
    nlinarith
  have hMr : 1 / r ^ 40 ≤ 1 / (32 * (1 + (k : ℝ))) := by
    apply one_div_le_one_div_of_le (by positivity)
    have : r ≤ r ^ 40 := le_self_pow₀ hr1 (by norm_num)
    linarith
  have hΔ' : ∀ i, Δ i ≤ 1 / (K ^ 2 * r ^ 40) := fun i => by rw [← hM]; exact (hΔ i).2.1
  have hstep : ∀ i, Δ i ≤ 1 / (32 * (1 + (k : ℝ))) := fun i => (hΔ' i).trans (hMle.trans hMr)
  have h32 : 1 / (32 * (1 + (k : ℝ))) ≤ 1 / 32 := by
    apply one_div_le_one_div_of_le (by norm_num); linarith
  have hΔ1 : ∀ i, Δ i ≤ 1 := fun i => by linarith [hstep i]
  have hu : ∀ i, κ * Δ i ≤ 1 / 2 := fun i => by
    have h1 : κ * Δ i ≤ (1 + k) * (1 / (32 * (1 + k))) :=
      mul_le_mul (by linarith) (hstep i) (hΔ i).1 (by linarith)
    have h2 : (1 + (k : ℝ)) * (1 / (32 * (1 + k))) = 1 / 32 := by field_simp
    linarith
  refine ⟨?_, ?_, ?_, hu⟩
  · have h7 := crossing_negPow hNg0 hr4 7
    push_cast at h7
    rw [h7]
    have hkr3 : 64 * (1 + (k : ℝ)) ^ 2 ≤ r ^ 3 := by
      have h1 : r ≤ r ^ 3 := le_self_pow₀ hr1 (by norm_num)
      have h2 : (1 + (k : ℝ)) ^ 2 ≤ (1 + k) ^ 3 := pow_le_pow_right₀ hk1 (by norm_num)
      linarith
    exact crossing_ddcSum hr1 hkr3 hK1 hx (by rw [hr4]; exact hx2) hκ0 hκ
      (fun i => ⟨(hΔ i).1, hΔ' i, (hΔ i).2.2.1, (hΔ i).2.2.2.1⟩) hΔ1 hu hspan hspan4
  · have h3 := crossing_negPow hNg0 hr4 3
    push_cast at h3
    rw [h3]
    have hC : 24 * ((1 + (k : ℝ)) ^ 2 * (3 + 4 * k)) ≤ r := by
      have h1 : (3 + 4 * (k : ℝ)) ≤ 4 * (1 + k) := by linarith
      have h2 : (1 + (k : ℝ)) ^ 2 * (3 + 4 * k) ≤ (1 + k) ^ 2 * (4 * (1 + k)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have e : (1 + (k : ℝ)) ^ 2 * (4 * (1 + k)) = 4 * (1 + k) ^ 3 := by ring
      linarith
    exact crossing_eeSum hr1 hr4 (by linarith) hC hK_def hK1 hx hx2 hdn1 hdn hmn htr hκ0 hκ hj0
      hj (fun i => ⟨(hΔ i).1, hΔ' i, (hΔ i).2.2⟩) hΔ1 hu hspan hspan4
  · rw [hM]
    have h1 : 4 * (k : ℝ) * (1 / (K ^ 2 * r ^ 40)) ≤ 4 * k * (1 / (32 * (1 + k))) :=
      mul_le_mul_of_nonneg_left (hMle.trans hMr) (by positivity)
    have h3 : 4 * (k : ℝ) * (1 / (32 * (1 + k))) ≤ 1 / 8 := by
      rw [show 4 * (k : ℝ) * (1 / (32 * (1 + k))) = (k / (1 + k)) / 8 by field_simp; ring]
      have : (k : ℝ) / (1 + k) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    linarith

/-! ### One ratio along the frozen node sequence -/

section Frozen

open scoped Classical in
/-- One step of the frozen node sequence. -/
private theorem crossing_frozen_succ {ι : Type*} [Fintype ι] {n : ℕ} {Ωs : Fin (n + 1) → Type*}
    [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n) (γ : ℝ) (guard : ℕ → Set (ι → ℝ))
    (x : ℝ) (k₀ : ℕ) (z₀ : GridSpace ι n Ωs → ι → ℝ) (ω : GridSpace ι n Ωs)
    (m : ℕ) :
    frozenSeq g γ guard x k₀ z₀ ω (m + 1) =
      if (frozenSeq g γ guard x k₀ z₀ ω m).1 = true ∧
          (frozenSeq g γ guard x k₀ z₀ ω m).2 ∈ guard (k₀ + m) ∧
          ∀ y, |drawAt ω (k₀ + m) y| ≤ x then
        (true, (frozenSeq g γ guard x k₀ z₀ ω m).2 +
          Real.sqrt (g.stepVarN γ (k₀ + m)) • drawAt ω (k₀ + m))
      else (false, (frozenSeq g γ guard x k₀ z₀ ω m).2) := rfl

open scoped Classical in
/-- The frozen process whose guard depends on the history through a parameter `θ` measurable
for the past at the start node is adapted, and its active events are predictable. -/
private theorem crossing_adapted {ι : Type*} [Fintype ι] {n : ℕ} {Ωs : Fin (n + 1) → Type*}
    [∀ k, MeasurableSpace (Ωs k)] {Θ : Type*} [MeasurableSpace Θ] (g : GridNodes n) (γ : ℝ)
    (G : Θ → ℕ → Set (ι → ℝ)) (hG : ∀ k, MeasurableSet {p : Θ × (ι → ℝ) | p.2 ∈ G p.1 k})
    (x : ℝ) (k₀ : ℕ) (θ : GridSpace ι n Ωs → Θ) (hθ : Measurable[gridPast k₀] θ)
    (z₀ : GridSpace ι n Ωs → ι → ℝ) (hz₀ : Measurable[gridPast k₀] z₀) (m : ℕ) :
    Measurable[gridPast (k₀ + m)] (fun ω => (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).2) ∧
    MeasurableSet[gridPast (k₀ + m)] {ω | frozenActive g γ (G (θ ω)) x k₀ z₀ m ω} := by
  have hmem : ∀ j (Zj : GridSpace ι n Ωs → ι → ℝ), Measurable[gridPast (k₀ + j)] Zj →
      MeasurableSet[gridPast (k₀ + j)] {ω | Zj ω ∈ G (θ ω) (k₀ + j)} := fun j Zj hZj =>
    ((hθ.mono (gridPast_mono (Nat.le_add_right k₀ j)) le_rfl).prodMk hZj) (hG (k₀ + j))
  have key : Measurable[gridPast (k₀ + m)] (fun ω => (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).2) ∧
      MeasurableSet[gridPast (k₀ + m)]
        {ω | (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).1 = true} := by
    induction m with
    | zero => exact ⟨hz₀, @MeasurableSet.const _ (gridPast (k₀ + 0)) (true = true)⟩
    | succ m ih =>
      have hle : gridPast (ι := ι) (n := n) (Ωs := Ωs) (k₀ + m) ≤ gridPast (k₀ + (m + 1)) :=
        gridPast_mono (Nat.le_succ _)
      have hgm := hmem m _ ih.1
      let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast (k₀ + (m + 1))
      have hZ : Measurable (fun ω => (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).2) :=
        ih.1.mono hle le_rfl
      have hdraw : Measurable (fun ω : GridSpace ι n Ωs => drawAt ω (k₀ + m)) :=
        crossing_measurable_drawAt (k₀ + m)
      have hbox : MeasurableSet
          {ω : GridSpace ι n Ωs | ∀ y, |drawAt ω (k₀ + m) y| ≤ x} := by
        rw [Set.ofPred_forall]
        exact MeasurableSet.iInter fun y =>
          measurableSet_le (continuous_abs.measurable.comp ((measurable_pi_apply y).comp hdraw))
            measurable_const
      have hstep : MeasurableSet
          {ω : GridSpace ι n Ωs | (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).1 = true ∧
            (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).2 ∈ G (θ ω) (k₀ + m) ∧
            ∀ y, |drawAt ω (k₀ + m) y| ≤ x} :=
        (hle _ ih.2).inter ((hle _ hgm).inter hbox)
      have hval : (fun ω => (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω (m + 1)).2) = fun ω =>
          if (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).1 = true ∧
              (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).2 ∈ G (θ ω) (k₀ + m) ∧
              ∀ y, |drawAt ω (k₀ + m) y| ≤ x then
            (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).2 +
              Real.sqrt (g.stepVarN γ (k₀ + m)) • drawAt ω (k₀ + m)
          else (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).2 := by
        funext ω
        rw [crossing_frozen_succ]
        split_ifs <;> rfl
      have halive : {ω | (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω (m + 1)).1 = true} =
          {ω : GridSpace ι n Ωs | (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).1 = true ∧
            (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).2 ∈ G (θ ω) (k₀ + m) ∧
            ∀ y, |drawAt ω (k₀ + m) y| ≤ x} := by
        ext ω
        change (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω (m + 1)).1 = true ↔ _
        rw [crossing_frozen_succ]
        split_ifs with h
        · exact iff_of_true rfl h
        · exact iff_of_false id h
      refine ⟨?_, halive ▸ hstep⟩
      rw [hval]
      exact Measurable.ite hstep
        (hZ.add (hdraw.const_smul (Real.sqrt (g.stepVarN γ (k₀ + m))))) hZ
  exact ⟨key.1, key.2.inter (hmem m _ key.1)⟩

/-- One ratio along the frozen node sequence of `g` between `k₀` and `k_f`: the no-crossing
bound of §7.1.6 with the window `s_{k_f} − s_{k₀} + 1/(32k)`, for `N_g ≥ N₀(k, A_F)`. -/
private theorem crossing_frozen (k : ℕ) (hk : 1 ≤ k) (AF : ℝ) (hAF : 0 ≤ AF) :
    ∃ N0 : ℝ, ∀ (l : ℕ) [NeZero l] (γ : ℝ) (n : ℕ) (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
      (g : GridNodes n) (Ng x : ℝ) (k₀ kf : ℕ) (z₀ : GridSpace (Site l) n Ωs → Site l → ℝ)
      (κ' : Type) [MeasurableSpace κ'] (ζ : GridSpace (Site l) n Ωs → κ')
      (guard : κ' → ℕ → Set (Site l → ℝ))
      (τ : GridSpace (Site l) n Ωs → ℕ) (A S : Set (GridSpace (Site l) n Ωs))
      (Φ : ℕ → κ' → ℝ → (Site l → ℝ) → ℝ) (j v κ : ℝ),
      0 < γ → γ ≤ 1 → N0 ≤ Ng → (l : ℝ) ^ 2 ≤ Ng → g.MeshCond Ng (2 * AF + 10) → 1 ≤ x →
      truncCap (Fintype.card (Site l)) n Ng (AF + 4) ≤ x → x ^ 2 ≤ Ng → k₀ ≤ kf → kf ≤ n →
      gridTime g kf - gridTime g k₀ ≤ 1 + Real.log ((l : ℝ) ^ 2) →
      1 ≤ j → j ≤ 4 * k → 0 < v → 0 ≤ κ → κ ≤ k →
      Measurable[gridPast k₀] z₀ → Measurable[gridPast k₀] ζ →
      (∀ k, MeasurableSet {p : κ' × (Site l → ℝ) | p.2 ∈ guard p.1 k}) →
      (∀ i s, Measurable fun q : κ' × (Site l → ℝ) => Φ i q.1 s q.2) →
      (∀ i ω, (frozenSeq g γ (guard (ζ ω)) x k₀ z₀ ω i).1 = true →
        (frozenSeq g γ (guard (ζ ω)) x k₀ z₀ ω i).2 ∈ guard (ζ ω) (k₀ + i) → k₀ + i < kf →
        StepCaps (Φ i (ζ ω)) (gridTime g (k₀ + i)) (gridTime g (k₀ + i + 1))
            (frozenSeq g γ (guard (ζ ω)) x k₀ z₀ ω i).2 (Real.sqrt (g.stepVarN γ (k₀ + i)) * x)
            (Ng ^ AF) ∧
          DifferentiableAt ℝ (Φ i (ζ ω) (gridTime g (k₀ + i)))
            (frozenSeq g γ (guard (ζ ω)) x k₀ z₀ ω i).2) →
      (∀ i, MeasurableSet[gridPast (k₀ + i)] {ω | τ ω ≤ i}) → (∀ ω, k₀ + τ ω ≤ kf) →
      MeasurableSet[gridPast k₀] A →
      (∀ ω ∈ A, ∀ i < τ ω, (frozenSeq g γ (guard (ζ ω)) x k₀ z₀ ω i).1 = true ∧
        (frozenSeq g γ (guard (ζ ω)) x k₀ z₀ ω i).2 ∈ guard (ζ ω) (k₀ + i) ∧
        Φ (i + 1) (ζ ω) (gridTime g (k₀ + i + 1)) (frozenSeq g γ (guard (ζ ω)) x k₀ z₀ ω (i + 1)).2 ≤
          Real.exp (κ * (gridTime g (k₀ + i + 1) - gridTime g (k₀ + i))) *
            Φ i (ζ ω) (gridTime g (k₀ + i + 1)) (frozenSeq g γ (guard (ζ ω)) x k₀ z₀ ω (i + 1)).2 ∧
        g.stepVarN γ (k₀ + i) * ∑ y, fderiv ℝ (Φ i (ζ ω) (gridTime g (k₀ + i)))
            (frozenSeq g γ (guard (ζ ω)) x k₀ z₀ ω i).2 (Pi.single y 1) ^ 2 ≤
          v * (gridTime g (k₀ + i + 1) - gridTime g (k₀ + i))) →
      (∀ ω ∈ A ∩ S, ∀ i < τ ω,
        deriv (fun t => Φ i (ζ ω) t (frozenSeq g γ (guard (ζ ω)) x k₀ z₀ ω i).2) (gridTime g (k₀ + i)) +
            remVar γ (gridTime g (k₀ + i)) / 2 *
              laplacianAt (Φ i (ζ ω) (gridTime g (k₀ + i))) (frozenSeq g γ (guard (ζ ω)) x k₀ z₀ ω i).2 ≤
          j / 8 ∧
        κ * Φ i (ζ ω) (gridTime g (k₀ + i)) (frozenSeq g γ (guard (ζ ω)) x k₀ z₀ ω i).2 +
            (deriv (fun t => Φ i (ζ ω) t (frozenSeq g γ (guard (ζ ω)) x k₀ z₀ ω i).2)
              (gridTime g (k₀ + i)) +
            remVar γ (gridTime g (k₀ + i)) / 2 *
              laplacianAt (Φ i (ζ ω) (gridTime g (k₀ + i))) (frozenSeq g γ (guard (ζ ω)) x k₀ z₀ ω i).2) ≤
          j / 2 * (1 / 4 - Φ i (ζ ω) (gridTime g (k₀ + i)) (frozenSeq g γ (guard (ζ ω)) x k₀ z₀ ω i).2)) →
      gridMeasure P (A ∩ S ∩
          {ω | Φ 0 (ζ ω) (gridTime g k₀) (frozenSeq g γ (guard (ζ ω)) x k₀ z₀ ω 0).2 ≤ 1 / 8} ∩
          {ω | ∃ t ≤ τ ω, 1 ≤ Φ t (ζ ω) (gridTime g (k₀ + t))
            (frozenSeq g γ (guard (ζ ω)) x k₀ z₀ ω t).2}) ≤
        ENNReal.ofReal (2 * (1 + 2 * j * (gridTime g kf - gridTime g k₀ + 1 / (32 * k))) *
            Real.exp (-j / (512 * v)) + 2 * Real.exp (-Ng / 2)) * gridMeasure P A := by
  obtain ⟨N1, hN1⟩ := crossing_one
  obtain ⟨N2, hN2pos, hN2⟩ := crossing_numerics k
  refine ⟨max N1 N2, ?_⟩
  intro l _ γ n Ωs _ P _ g Ng x k₀ kf z₀ κ' _ ζ guard τ A S Φ j v κ hγ hγ1 hN hl hmesh hx htr hx2 hk₀
    hkf hspan hj1 hj4 hv hκ0 hκk hz₀ hζ hguard hΦm hcap hτm hτkf hA hnode hdrift
  classical
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hNg1 : 1 ≤ Ng := le_trans hN2pos (le_trans (le_max_right _ _) hN)
  have hNg0 : 0 < Ng := by linarith
  set ε : ℝ := 1 / (32 * k) with hε_def
  have hε : 0 < ε := by positivity
  set g' := crossing_squeeze g kf ε hε with hg'
  set K := Ng ^ AF with hK
  set Zs : GridSpace (Site l) n Ωs → ℕ → Site l → ℝ := fun ω i =>
    (frozenSeq g γ (guard (ζ ω)) x k₀ z₀ ω i).2 with hZs
  set act : ℕ → Set (GridSpace (Site l) n Ωs) := fun i => {ω |
    (frozenSeq g γ (guard (ζ ω)) x k₀ z₀ ω i).1 = true ∧
      (frozenSeq g γ (guard (ζ ω)) x k₀ z₀ ω i).2 ∈ guard (ζ ω) (k₀ + i) ∧ k₀ + i < kf} with hact
  have hT : ∀ m ≤ kf, gridTime g' m = gridTime g m := fun m hm => crossing_squeeze_time g hε hm
  have hV : ∀ m < kf, g'.stepVarN γ m = g.stepVarN γ m := fun m hm =>
    crossing_squeeze_stepVarN g hε γ hm
  have hcard : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
    rw [Fintype.card_prod, ZMod.card]; push_cast; ring
  have hcard1 : 1 ≤ Fintype.card (Site l) := Fintype.card_pos
  -- the step data of `g` before `k_f`
  have hmeshle : ∀ i, gridTime g (k₀ + i + 1) - gridTime g (k₀ + i) ≤ Ng ^ (-(2 * AF + 10)) :=
    fun i => (crossing_step_le_mesh g (k₀ + i)).trans (max_le hmesh (Real.rpow_nonneg hNg0.le _))
  have hM1 : Ng ^ (-(2 * AF + 10)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hNg1 (by linarith)
  have hsv := fun i => crossing_stepVar_bounds g hγ (k₀ + i) ((hmeshle i).trans hM1)
  have hΔ0 : ∀ i, 0 ≤ gridTime g (k₀ + i + 1) - gridTime g (k₀ + i) := fun i =>
    sub_nonneg.2 (crossing_time_mono g (Nat.le_succ _))
  have hβ : ∀ i, 0 ≤ remVar γ (gridTime g (k₀ + i)) := fun i => by unfold remVar; positivity
  have hdata : ∀ i, 0 ≤ gridTime g (k₀ + i + 1) - gridTime g (k₀ + i) ∧
      gridTime g (k₀ + i + 1) - gridTime g (k₀ + i) ≤ Ng ^ (-(2 * AF + 10)) ∧
      0 ≤ g.stepVarN γ (k₀ + i) ∧
      g.stepVarN γ (k₀ + i) ≤ gridTime g (k₀ + i + 1) - gridTime g (k₀ + i) ∧
      0 ≤ remVar γ (gridTime g (k₀ + i)) ∧ remVar γ (gridTime g (k₀ + i)) ≤ 1 := by
    intro i
    obtain ⟨h1, h2, -, h4⟩ := hsv i
    refine ⟨hΔ0 i, hmeshle i, h1, ?_, hβ i, h4.trans hγ1⟩
    have := mul_le_mul_of_nonneg_right (h4.trans hγ1) (hΔ0 i)
    linarith
  have htel : ∑ i ∈ Finset.range (kf - k₀), (gridTime g (k₀ + i + 1) - gridTime g (k₀ + i)) =
      gridTime g kf - gridTime g k₀ := by
    have h := Finset.sum_range_sub (fun i => gridTime g (k₀ + i)) (kf - k₀)
    simp only [Nat.add_zero] at h
    rw [show k₀ + (kf - k₀) = kf by omega] at h
    exact h
  have hspan' : gridTime g kf - gridTime g k₀ ≤ 1 + Real.log Ng := by
    have : Real.log ((l : ℝ) ^ 2) ≤ Real.log Ng :=
      Real.log_le_log (by
        have : (1 : ℝ) ≤ l := by exact_mod_cast NeZero.one_le
        positivity) hl
    linarith
  obtain ⟨hD, hEe, hst, -⟩ := hN2 Ng AF x κ j (gridTime g kf - gridTime g k₀)
    (Fintype.card (Site l)) n (kf - k₀) (fun i => gridTime g (k₀ + i + 1) - gridTime g (k₀ + i))
    (fun i => g.stepVarN γ (k₀ + i)) (fun i => remVar γ (gridTime g (k₀ + i)))
    (le_trans (le_max_right _ _) hN) hAF hx hx2 hcard1 (by rw [hcard]; exact hl)
    (by omega) htr hκ0 hκk (by linarith) hj4 hdata htel.le hspan'
  -- rewriting along the squeezed grid
  have hTi : ∀ i, k₀ + i < kf → gridTime g' (k₀ + i) = gridTime g (k₀ + i) ∧
      gridTime g' (k₀ + i + 1) = gridTime g (k₀ + i + 1) ∧
      g'.stepVarN γ (k₀ + i) = g.stepVarN γ (k₀ + i) := fun i hi =>
    ⟨hT _ hi.le, hT _ hi, hV _ hi⟩
  have h := hN1 (Site l) n Ωs P g' γ x Ng K j v κ (gridTime g kf - gridTime g k₀ + ε) k₀ kf
    κ' ζ Zs act Φ τ A S hγ hx (le_trans (le_max_left _ _) hN)
    (by rw [hcard]; exact hl) hj1 hv hκ0 (Real.rpow_nonneg hNg0.le _) ?_ ?_ hζ
    (fun i => (crossing_adapted g γ guard hguard x k₀ ζ hζ z₀ hz₀ i).1) ?_ hΦm hkf
    (fun i ω hω => hω.2.2) ?_ hτm hτkf hA ?_ ?_ ?_ ?_
  · -- the conclusion along `g`
    refine le_of_eq_of_le ?_ h
    congr 2
    · ext ω
      simp only [Nat.add_zero, hT k₀ hk₀, Zs]
    · ext ω
      simp only [Set.mem_ofPred_eq, Zs]
      refine exists_congr fun t => and_congr_right fun ht => ?_
      rw [hT _ (le_trans (by omega) (hτkf ω))]
  · rw [hT k₀ hk₀]
    have := crossing_squeeze_end g hε hkf
    linarith
  · intro i
    by_cases hi : k₀ + i < kf
    · obtain ⟨h1, h2, -⟩ := hTi i hi
      rw [h1, h2]
      have := mul_le_mul hj4 (hmeshle i) (hΔ0 i) (by positivity)
      linarith
    · have := crossing_squeeze_step g hε (show kf ≤ k₀ + i by omega)
      have h0 : 0 ≤ gridTime g' (k₀ + i + 1) - gridTime g' (k₀ + i) :=
        sub_nonneg.2 (crossing_time_mono g' (Nat.le_succ _))
      have h1 := mul_le_mul hj4 this h0 (by positivity)
      have e : 4 * (k : ℝ) * ε = 1 / 8 := by rw [hε_def]; field_simp; ring
      linarith
  · intro i
    have h1 := (crossing_adapted g γ guard hguard x k₀ ζ hζ z₀ hz₀ i).2
    have e : act i = {ω | frozenActive g γ (guard (ζ ω)) x k₀ z₀ i ω} ∩ {_ω | k₀ + i < kf} := by
      ext ω; simp only [act, frozenActive, Set.mem_ofPred_eq, Set.mem_inter_iff, and_assoc]
    rw [e]
    exact h1.inter (MeasurableSet.const _)
  · intro i ω hω
    obtain ⟨h1, h2, h3⟩ := hTi i hω.2.2
    rw [h1, h2, h3]
    exact hcap i ω hω.1 hω.2.1 hω.2.2
  · intro ω hω i hi
    have hik : k₀ + i < kf := lt_of_lt_of_le (by omega) (hτkf ω)
    obtain ⟨h1, h2, h3⟩ := hTi i hik
    obtain ⟨ha, hg, hnext, hbr⟩ := hnode ω hω i hi
    refine ⟨⟨ha, hg, hik⟩, ?_, ?_, ?_⟩
    · simp only [Zs]
      rw [crossing_frozen_succ, h3]
      by_cases hb : ∀ y, |drawAt ω (k₀ + i) y| ≤ x
      · rw [ite_eq_left ⟨ha, hg, hb⟩, ite_eq_left hb]
      · rw [ite_eq_right (fun h => hb h.2.2), ite_eq_right hb]
    · rw [h1, h2]; exact hnext
    · rw [h1, h2, h3]; exact hbr
  · intro ω hω i hi
    have hik : k₀ + i < kf := lt_of_lt_of_le (by omega) (hτkf ω)
    obtain ⟨h1, -, -⟩ := hTi i hik
    rw [h1]
    exact hdrift ω hω i hi
  · refine le_trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_)) hD
    obtain ⟨h1, h2, h3⟩ := hTi i (by have := Finset.mem_range.1 hi; omega)
    rw [h1, h2, h3]
  · refine le_trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_)) hEe
    obtain ⟨h1, h2, h3⟩ := hTi i (by have := Finset.mem_range.1 hi; omega)
    rw [h1, h2, h3]

end Frozen

/-! ### The joint stop, the union bound and the exponents -/

/-- The joint stop `τ' = min(τ, first hit)`: adapted, at most `τ`, no hit before it, and a hit
at it whenever there is a hit at or before `τ` (§7.1.6). -/
private theorem crossing_stop {ι : Type*} [Fintype ι] {n : ℕ} {Ωs : Fin (n + 1) → Type*}
    [∀ k, MeasurableSpace (Ωs k)] (k₀ : ℕ) (τ : GridSpace ι n Ωs → ℕ)
    (hit : ℕ → GridSpace ι n Ωs → Prop)
    (hτ : ∀ i, MeasurableSet[gridPast (k₀ + i)] {ω | τ ω ≤ i})
    (hhit : ∀ t, MeasurableSet[gridPast (k₀ + t)] {ω | hit t ω}) :
    ∃ τ' : GridSpace ι n Ωs → ℕ, (∀ ω, τ' ω ≤ τ ω) ∧
      (∀ i, MeasurableSet[gridPast (k₀ + i)] {ω | τ' ω ≤ i}) ∧
      (∀ ω, ∀ i < τ' ω, ¬ hit i ω) ∧
      (∀ ω, (∃ t ≤ τ ω, hit t ω) → hit (τ' ω) ω) := by
  classical
  refine ⟨fun ω => if h : ∃ t ≤ τ ω, hit t ω then Nat.find h else τ ω, ?_, ?_, ?_, ?_⟩
  · intro ω
    dsimp only
    split_ifs with h
    · exact (Nat.find_spec h).1
    · exact le_rfl
  · intro i
    have e : {ω | (if h : ∃ t ≤ τ ω, hit t ω then Nat.find h else τ ω) ≤ i} =
        {ω | τ ω ≤ i} ∪ ⋃ t : Fin (i + 1), {ω | hit t ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion]
      split_ifs with h
      · constructor
        · intro hle
          exact Or.inr ⟨⟨Nat.find h, Nat.lt_succ_of_le hle⟩, (Nat.find_spec h).2⟩
        · rintro (hτi | ⟨t, ht⟩)
          · exact le_trans (Nat.find_spec h).1 hτi
          · by_cases htτ : (t : ℕ) ≤ τ ω
            · exact le_trans (Nat.find_min' h ⟨htτ, ht⟩) (Nat.lt_succ_iff.1 t.2)
            · exact le_trans (Nat.find_spec h).1
                (le_trans (le_of_lt (lt_of_not_ge htτ)) (Nat.lt_succ_iff.1 t.2))
      · constructor
        · exact Or.inl
        · rintro (hτi | ⟨t, ht⟩)
          · exact hτi
          · have : τ ω < t := lt_of_not_ge fun htτ => h ⟨t, htτ, ht⟩
            exact le_trans this.le (Nat.lt_succ_iff.1 t.2)
    rw [e]
    refine (hτ i).union (MeasurableSet.iUnion fun t => ?_)
    exact gridPast_mono (Nat.add_le_add_left (Nat.lt_succ_iff.1 t.2) k₀) _ (hhit t)
  · intro ω i hi hhi
    simp only at hi
    split_ifs at hi with h
    · exact Nat.find_min h hi ⟨le_trans hi.le (Nat.find_spec h).1, hhi⟩
    · exact h ⟨i, hi.le, hhi⟩
  · intro ω h
    simp only [h, ↓reduceDIte]
    exact (Nat.find_spec h).2

section Assemble

variable {l : ℕ} [NeZero l]

/-- A hit at the frozen state for the base `θ(ω)` is measurable for the past at the node. -/
private theorem crossing_hit_meas (sc : Schedule) (E γ H f s : ℝ) (hγ : 0 < γ)
    (B : Finset (Site l)) {Ω : Type*} (m : MeasurableSpace Ω)
    (θ : Ω → {M : Matrix (Site l) (Site l) ℂ // RealSym M}) (ζ : Ω → Site l → ℂ)
    (Z : Ω → Site l → ℝ) (hθ : Measurable[m] θ) (hζ : Measurable[m] ζ) (hZ : Measurable[m] Z) :
    MeasurableSet[m] {ω | Hit sc (stateData' (θ ω).1 E γ (Z ω, s)) H s f B (ζ ω)} := by
  have e : {ω | Hit sc (stateData' (θ ω).1 E γ (Z ω, s)) H s f B (ζ ω)} =
      {ω | ∃ o : Bool, 1 ≤ Y0Fun' (θ ω).1 E γ H f B (ζ ω) o s (Z ω) ∨
        ∃ q ∈ sc.orders, 1 ≤ YmFun' (θ ω).1 E γ f (sc.dw q s) q B (ζ ω) o s (Z ω)} := by
    ext ω
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    exact crossing_hit_iff sc (θ ω).1 E γ H f B (ζ ω) s (Z ω)
  let _ : MeasurableSpace Ω := m
  have hp : Measurable[m] fun ω => ((θ ω, ζ ω), Z ω) := (hθ.prodMk hζ).prodMk hZ
  have h0 : ∀ o : Bool, Measurable[m] fun ω => Y0Fun' (θ ω).1 E γ H f B (ζ ω) o s (Z ω) :=
    fun o =>
    Measurable.comp (g := fun q : ({M : Matrix (Site l) (Site l) ℂ // RealSym M} ×
        (Site l → ℂ)) × (Site l → ℝ) => Y0Fun' q.1.1.1 E γ H f B q.1.2 o s q.2)
      (f := fun ω => ((θ ω, ζ ω), Z ω)) (crossing_meas_Y0 E γ H f s hγ B o) hp
  have h1 : ∀ (o : Bool) (q : ℕ), Measurable[m] fun ω =>
      YmFun' (θ ω).1 E γ f (sc.dw q s) q B (ζ ω) o s (Z ω) := fun o q =>
    Measurable.comp (g := fun r : ({M : Matrix (Site l) (Site l) ℂ // RealSym M} ×
        (Site l → ℂ)) × (Site l → ℝ) => YmFun' r.1.1.1 E γ f (sc.dw q s) q B r.1.2 o s r.2)
      (f := fun ω => ((θ ω, ζ ω), Z ω)) (crossing_meas_Ym E γ f (sc.dw q s) s q hγ B o) hp
  rw [e, Set.ofPred_exists]
  refine MeasurableSet.iUnion fun o => ?_
  rw [Set.ofPred_or, Set.ofPred_exists]
  refine MeasurableSet.union (measurableSet_le measurable_const (h0 o))
    (MeasurableSet.iUnion fun q => ?_)
  rw [Set.ofPred_and]
  exact (MeasurableSet.const _).inter (measurableSet_le measurable_const (h1 o q))

/-- The scaled distance from the probe support bound: `dist ≤ C₀𝔪e^{f/2}` gives
`ρ_ab ≤ C₀e^{(f − s)/2}`. -/
private theorem crossing_rho_le (H0 : Matrix (Site l) (Site l) ℂ) (E γ C₀ f : ℝ) (hγ : 0 < γ)
    (p : (Site l → ℝ) × ℝ)
    (a b : Site l) (h : (torusDist a b : ℝ) ≤ C₀ * (1 / γ) * Real.exp (f / 2)) :
    (stateData' H0 E γ p).rho a b ≤ C₀ * Real.exp ((f - p.2) / 2) := by
  rw [crossing_rhoEq]
  have hs : Real.sqrt (remVar γ p.2 / (1 / γ)) = γ * Real.exp (-(p.2 / 2)) := by
    rw [show remVar γ p.2 / (1 / γ) = (γ * Real.exp (-(p.2 / 2))) ^ 2 by
      unfold remVar
      rw [mul_pow, ← Real.exp_natCast_mul]
      field_simp
      ring_nf]
    exact Real.sqrt_sq (by positivity)
  rw [hs]
  have h1 := mul_le_mul_of_nonneg_right h (show 0 ≤ γ * Real.exp (-(p.2 / 2)) by positivity)
  refine h1.trans (le_of_eq ?_)
  rw [show (f - p.2) / 2 = f / 2 + -(p.2 / 2) by ring, Real.exp_add]
  field_simp

end Assemble

/-- The union bound over the six ratios and two orientations. -/
private theorem crossing_union {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Ev A : Set Ω)
    (orders : Finset ℕ) (E0 : Bool → Set Ω) (Em : ℕ → Bool → Set Ω) (c0 : ℝ) (cm : ℕ → ℝ)
    (hc0 : 0 ≤ c0) (hcm : ∀ m, 0 ≤ cm m)
    (hcov : Ev ⊆ ⋃ o : Bool, (E0 o ∪ ⋃ m ∈ orders, Em m o))
    (h0 : ∀ o, μ (E0 o) ≤ ENNReal.ofReal c0 * μ A)
    (hm : ∀ m ∈ orders, ∀ o, μ (Em m o) ≤ ENNReal.ofReal (cm m) * μ A) :
    μ Ev ≤ ENNReal.ofReal (2 * (c0 + ∑ m ∈ orders, cm m)) * μ A := by
  have hF : ∀ o, μ (E0 o ∪ ⋃ m ∈ orders, Em m o) ≤
      ENNReal.ofReal (c0 + ∑ m ∈ orders, cm m) * μ A := by
    intro o
    refine (measure_union_le _ _).trans ?_
    have h1 : μ (⋃ m ∈ orders, Em m o) ≤ ∑ m ∈ orders, ENNReal.ofReal (cm m) * μ A :=
      (measure_biUnion_finset_le orders fun m => Em m o).trans
        (Finset.sum_le_sum fun m hmo => hm m hmo o)
    rw [ENNReal.ofReal_add hc0 (Finset.sum_nonneg fun m _ => hcm m),
      ENNReal.ofReal_sum_of_nonneg fun m _ => hcm m, add_mul, Finset.sum_mul]
    exact add_le_add (h0 o) h1
  calc μ Ev ≤ μ (⋃ o : Bool, (E0 o ∪ ⋃ m ∈ orders, Em m o)) := measure_mono hcov
    _ ≤ ∑ o : Bool, μ (E0 o ∪ ⋃ m ∈ orders, Em m o) := measure_iUnion_fintype_le μ _
    _ ≤ ∑ _o : Bool, ENNReal.ofReal (c0 + ∑ m ∈ orders, cm m) * μ A :=
        Finset.sum_le_sum fun o _ => hF o
    _ = ENNReal.ofReal (2 * (c0 + ∑ m ∈ orders, cm m)) * μ A := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool,
          ENNReal.ofReal_mul (by norm_num), nsmul_eq_mul, mul_assoc]
        norm_num

/-- The budget of (7.4): two orientations of `Y₀` and of `Y_m`, `m ∈ 𝓜 ⊆ {k, 4k}`, each with the
window `span + 1/(32k)`, give at most `48(1 + k·span)e^{−T} + 12·2e^{−N_g/2}`. -/
private theorem crossing_budget (k : ℕ) (hk : 1 ≤ k) (orders : Finset ℕ)
    (ho : orders ⊆ {k, 4 * k}) {span T Ng e0 : ℝ} (em : ℕ → ℝ) (hspan : 0 ≤ span)
    (he0 : e0 ≤ Real.exp (-T)) (hem : ∀ m ∈ orders, em m ≤ Real.exp (-T)) :
    2 * ((2 * (1 + 2 * 1 * (span + 1 / (32 * k))) * e0 + 2 * Real.exp (-Ng / 2)) +
      ∑ m ∈ orders, (2 * (1 + 2 * (m : ℝ) * (span + 1 / (32 * k))) * em m +
        2 * Real.exp (-Ng / 2))) ≤
      48 * (1 + k * span) * Real.exp (-T) + 12 * (2 * Real.exp (-Ng / 2)) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set s' := span + 1 / (32 * (k : ℝ)) with hs'
  have hs'0 : 0 ≤ s' := by positivity
  set E := Real.exp (-T)
  set e := Real.exp (-Ng / 2)
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have he : 0 ≤ e := (Real.exp_pos _).le
  have h0 : 2 * (1 + 2 * 1 * s') * e0 ≤ 2 * (1 + 2 * 1 * s') * E :=
    mul_le_mul_of_nonneg_left he0 (by positivity)
  have hsum : ∑ m ∈ orders, (2 * (1 + 2 * (m : ℝ) * s') * em m + 2 * e) ≤
      ∑ m ∈ ({k, 4 * k} : Finset ℕ), (2 * (1 + 2 * (m : ℝ) * s') * E + 2 * e) := by
    refine (Finset.sum_le_sum fun m hmo => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg ho fun m _ _ => by positivity)
    have := mul_le_mul_of_nonneg_left (hem m hmo) (show 0 ≤ 2 * (1 + 2 * (m : ℝ) * s') by
      positivity)
    linarith
  have hne : k ≠ 4 * k := by omega
  rw [Finset.sum_pair hne] at hsum
  push_cast at hsum
  have hks : (8 + 40 * (k : ℝ)) * (1 / (32 * k)) ≤ 2 := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
  have h8 : (8 + 40 * (k : ℝ)) * span ≤ 48 * k * span := by
    apply mul_le_mul_of_nonneg_right _ hspan; linarith
  have key : 2 * ((2 * (1 + 2 * 1 * s') * E + 2 * e) +
      ((2 * (1 + 2 * (k : ℝ) * s') * E + 2 * e) + (2 * (1 + 2 * (4 * k) * s') * E + 2 * e))) =
      (12 + (8 + 40 * (k : ℝ)) * span + (8 + 40 * (k : ℝ)) * (1 / (32 * k))) * E + 12 * e := by
    rw [hs']; ring
  have hfin : (12 + (8 + 40 * (k : ℝ)) * span + (8 + 40 * (k : ℝ)) * (1 / (32 * k))) * E ≤
      48 * (1 + k * span) * E := mul_le_mul_of_nonneg_right (by nlinarith) hE
  nlinarith

/-- The exponent of `Y₀`: `1/(512 C A^{4+60d/k}γ) ≥ k𝔪/(204800B₀²L²)` once
`A^{0.095} ≥ kC/(400B₀²λ²)`, `k ≥ 600` (row E2). -/
private theorem crossing_expY0 {k : ℕ} (hk : 600 ≤ k) {Cst B₀ lam A γ : ℝ} (hC : 0 < Cst)
    (hB : 1 ≤ B₀) (hl : 0 < lam) (hA1 : 1 ≤ A) (hγ : 0 < γ)
    (hAk : k * Cst / (400 * B₀ ^ 2 * lam ^ 2) ≤ A ^ (19 / 200 : ℝ)) :
    Real.exp (-1 / (512 * (Cst * A ^ (4 + 60 * dExp / k) * γ))) ≤
      Real.exp (-(k * (1 / γ)) / (204800 * B₀ ^ 2 * (lam * A ^ (2 + dExp)) ^ 2)) := by
  have hk0 : (600 : ℝ) ≤ k := by exact_mod_cast hk
  have hA0 : 0 < A := by linarith
  set P := A ^ (4 + 60 * dExp / k) with hP
  set Q := A ^ ((1 : ℝ) / 10 - 3 / k) with hQ
  have hP0 : 0 < P := Real.rpow_pos_of_pos hA0 _
  have hPQ : (A ^ (2 + dExp)) ^ 2 = P * Q := by
    rw [hP, hQ, ← Real.rpow_add hA0, ← Real.rpow_natCast, ← Real.rpow_mul hA0.le]
    congr 1
    unfold dExp
    field_simp
    ring
  have hQ' : A ^ (19 / 200 : ℝ) ≤ Q := by
    apply Real.rpow_le_rpow_of_exponent_le hA1
    have : (3 : ℝ) / k ≤ 1 / 200 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hQy : k * Cst / (400 * B₀ ^ 2 * lam ^ 2) ≤ Q := hAk.trans hQ'
  apply Real.exp_le_exp.2
  rw [mul_pow, hPQ]
  have hB0 : 0 < B₀ := by linarith
  have hq : k * Cst ≤ 400 * B₀ ^ 2 * lam ^ 2 * Q := by
    rwa [div_le_iff₀' (by positivity)] at hQy
  rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
  have : k * (1 / γ) * (512 * (Cst * P * γ)) = 512 * P * (k * Cst) := by
    field_simp
  rw [this]
  have h2 := mul_le_mul_of_nonneg_left hq (show 0 ≤ 512 * P by positivity)
  nlinarith

/-- The exponent of `Y_m`: `m/(512·100B₀²L²γ) ≥ k𝔪/(204800B₀²L²)` for `m ≥ k`
(row E1). -/
private theorem crossing_expYm {k m : ℕ} (hkm : k ≤ m) {B₀ L γ : ℝ} (hB : 1 ≤ B₀) (hL : 0 < L)
    (hγ : 0 < γ) :
    Real.exp (-(m : ℝ) / (512 * (100 * B₀ ^ 2 * L ^ 2 * γ))) ≤
      Real.exp (-(k * (1 / γ)) / (204800 * B₀ ^ 2 * L ^ 2)) := by
  have hB0 : 0 < B₀ := by linarith
  have hkm' : (k : ℝ) ≤ m := by exact_mod_cast hkm
  apply Real.exp_le_exp.2
  rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
  have e1 : k * (1 / γ) * (512 * (100 * B₀ ^ 2 * L ^ 2 * γ)) = 51200 * B₀ ^ 2 * L ^ 2 * k := by
    field_simp; ring
  rw [e1]
  have : 0 ≤ B₀ ^ 2 * L ^ 2 := by positivity
  nlinarith

/-- (7.4) on the node grid, conditional on the past at `k₀`, for a base
`H₀(ω)` real symmetric and measurable for the past at `k₀` (§9.1.1) and a guard
family `guard H₀`, jointly measurable and inside `respGuardSet' H₀ … 8`; `D₆₀`, `B₀`, `η₀`,
`A_min`, `γ₀` before `𝒜`, `N₀` before `H₀`. -/
theorem probe_crossing' (q₀ KJ K60 KV KI κm κp C₀ : ℝ) (hq : 0 ≤ q₀ ∧ q₀ < 1)
    (hKJ : 1 ≤ KJ) (hκ : 0 < κm ∧ κm ≤ κp) :
    ∃ D60 : ℝ, 0 < D60 ∧ ∀ H : ℝ, 10 ^ 14 * (1 + KJ + (1 + D60 ^ 2) * K60) ≤ H →
    ∃ B₀ : ℝ, 1 ≤ B₀ ∧ ∀ k : ℕ, 600 ≤ k →
    ∃ η₀ : ℕ → ℝ, (∀ m, 0 < η₀ m) ∧ ∀ δ lamOp : ℝ, 0 < δ → 0 < lamOp → lamOp ≤ 1 →
    ∃ Amin₀ γ₀ : ℝ, 0 < γ₀ ∧ ∀ (sc : Schedule) (Amin : ℝ), sc.Valid δ Amin → sc.k = k →
      sc.lamOp = lamOp → Amin₀ ≤ Amin → ∀ Ac : ℝ, 1 ≤ Ac → ∀ AF : ℝ, 0 ≤ AF →
    ∃ N0 : ℝ, ∀ (l : ℕ) [NeZero l] (E γ : ℝ) (n : ℕ) (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
      (g : GridNodes n) (Ng x : ℝ) (k₀ kf : ℕ) (z₀ : GridSpace (Site l) n Ωs → Site l → ℝ)
      (H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ)
      (ξ : GridSpace (Site l) n Ωs → Site l → ℂ) (B : Finset (Site l))
      (guard : Matrix (Site l) (Site l) ℂ → ℕ → Set (Site l → ℝ)) (G : ℕ → Spatial.CellGrid l)
      (τ : GridSpace (Site l) n Ωs → ℕ) (ℰ A : Set (GridSpace (Site l) n Ωs)),
      0 < γ → γ ≤ 1 → N0 ≤ Ng → (l : ℝ) ^ 2 ≤ Ng → g.MeshCond Ng (2 * AF + 10) → 1 ≤ x →
      truncCap (Fintype.card (Site l)) n Ng (AF + 4) ≤ x → x ^ 2 ≤ Ng → k₀ ≤ kf → kf ≤ n →
      gridTime g kf - gridTime g k₀ ≤ 1 + Real.log ((l : ℝ) ^ 2) →
      γ * sc.A (gridTime g k₀) ^ (2 * (2 + dExp)) ≤ γ₀ →
      Measurable[gridPast k₀] z₀ → Measurable[gridPast k₀] H0 → (∀ ω, RealSym (H0 ω)) →
      (∀ a, Measurable[gridPast k₀] fun ω => ξ ω a) →
      (∀ ω, ξ ω ≠ 0) → (∀ ω, ∀ a ∉ B, ξ ω a = 0) → B.Nonempty →
      (∀ a ∈ B, ∀ b ∈ B, (torusDist a b : ℝ) ≤ C₀ * (1 / γ) * Real.exp (gridTime g kf / 2)) →
      (∀ ω k, guard (H0 ω) k ⊆ respGuardSet' (H0 ω) E γ q₀ KJ Ac KV KI ((l : ℝ) ^ 2) 8 g k) →
      (∀ k, MeasurableSet {p : {M : Matrix (Site l) (Site l) ℂ // RealSym M} × (Site l → ℝ) |
        p.2 ∈ guard p.1.1 k}) →
      (∀ j, MeasurableSet[gridPast (k₀ + j)] {ω | τ ω ≤ j}) → (∀ ω, k₀ + τ ω ≤ kf) →
      MeasurableSet[gridPast k₀] A →
      (∀ ω ∈ A, ∀ j < τ ω, (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω j).1 = true ∧
        (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω j).2 ∈ guard (H0 ω) (k₀ + j) ∧
        (nodeState' H0 E γ g guard x k₀ z₀ ω j).J 60 ≤ K60 ∧
        (G j).Comparable κm κp (1 / Real.sqrt (nodeState' H0 E γ g guard x k₀ z₀ ω j).h) ∧
        MatrixBounds sc (nodeState' H0 E γ g guard x k₀ z₀ ω j) (gridTime g (k₀ + j)) (G j)) →
      (∀ ω ∈ ℰ, ∀ j < τ ω,
        EtaBound sc (nodeState' H0 E γ g guard x k₀ z₀ ω j) (gridTime g (k₀ + j)) η₀) →
      (∀ ω (k : ℕ) (ζ : Site l → ℂ) (o : Bool), ζ ≠ 0 → ∀ Z ∈ guard (H0 ω) k,
        StepCaps (Y0Fun' (H0 ω) E γ H (gridTime g kf) B ζ o) (gridTime g k)
            (gridTime g (k + 1)) Z (Real.sqrt (g.stepVarN γ k) * x) (Ng ^ AF) ∧
        ∀ m ∈ sc.orders, ∀ c : ℝ, 0 < c → c ≤ max δ 1 →
          StepCaps (YmFun' (H0 ω) E γ (gridTime g kf) c m B ζ o) (gridTime g k)
            (gridTime g (k + 1)) Z (Real.sqrt (g.stepVarN γ k) * x) (Ng ^ AF)) →
      gridMeasure P (A ∩ ℰ ∩ {ω | GoodStart sc (nodeState' H0 E γ g guard x k₀ z₀ ω 0) H
          (gridTime g k₀) (gridTime g kf) B (ξ ω) ∧ ∃ t ≤ τ ω,
            Hit sc (nodeState' H0 E γ g guard x k₀ z₀ ω t) H (gridTime g (k₀ + t))
              (gridTime g kf) B (ξ ω)}) ≤
        ENNReal.ofReal (48 * (1 + k * (gridTime g kf - gridTime g k₀)) *
            Real.exp (-(k * (1 / γ)) / (204800 * B₀ ^ 2 * sc.Lfun (gridTime g k₀) ^ 2)) +
          12 * (2 * Real.exp (-Ng / 2))) * gridMeasure P A := by
  refine ⟨closureD60, ?_, fun H hH => ?_⟩
  · unfold closureD60
    apply Real.rpow_pos_of_pos
    have : (2 : ℝ) ^ (-(1 / 59 : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    linarith
  by_cases hH0 : 0 < H
  swap
  · -- `H ≤ 0` forces `K₆₀ < 0`: no node item holds, the event is empty
    have hK60 : K60 < 0 := by
      by_contra hc
      have h1 : 0 ≤ (1 + closureD60 ^ 2) * K60 := mul_nonneg (by positivity) (not_lt.1 hc)
      have h2 : (0 : ℝ) < 10 ^ 14 * (1 + KJ + (1 + closureD60 ^ 2) * K60) := by positivity
      linarith
    refine ⟨1, le_rfl, fun k _ => ⟨fun _ => 1, fun _ => one_pos, fun δ lamOp _ _ _ =>
      ⟨0, 1, one_pos, fun sc Amin _ _ _ _ Ac _ AF _ => ⟨0, ?_⟩⟩⟩⟩
    intro l _ E γ n Ωs _ P _ g Ng x k₀ kf z₀ H0 ξ B guard G τ ℰ A hγ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ hnode _ _
    have hempty : A ∩ ℰ ∩ {ω | GoodStart sc (nodeState' H0 E γ g guard x k₀ z₀ ω 0) H
        (gridTime g k₀) (gridTime g kf) B (ξ ω) ∧ ∃ t ≤ τ ω,
          Hit sc (nodeState' H0 E γ g guard x k₀ z₀ ω t) H (gridTime g (k₀ + t))
            (gridTime g kf) B (ξ ω)} = ∅ := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨hA, -⟩, hgood, t, ht, hhit⟩
      by_cases hτ0 : τ ω = 0
      · have ht0 : t = 0 := by omega
        subst ht0
        obtain ⟨o, ho⟩ := (crossing_hit_iff sc (H0 ω) E γ H (gridTime g kf) B (ξ ω)
          (gridTime g k₀) (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω 0).2).1 hhit
        have hg := crossing_good sc (H0 ω) E γ H (gridTime g kf) B (ξ ω) (gridTime g k₀)
          (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω 0).2 hgood o
        rcases ho with h1 | ⟨m, hm, h1⟩
        · linarith [hg.1]
        · linarith [hg.2 m hm]
      · have h1 := (hnode ω hA 0 (Nat.pos_of_ne_zero hτ0)).2.2.1
        have h0 : 0 ≤ (nodeState' H0 E γ g guard x k₀ z₀ ω 0).J 60 :=
          crossing_J_nonneg (H0 ω) E γ hγ _ 60
        linarith
    rw [hempty, measure_empty]
    exact zero_le
  -- `H > 0`: the constants of the closures
  obtain ⟨B₀, hB₀, hBr⟩ := closure_bracket' q₀ KJ K60 KV KI H κm κp C₀ hq hκ hH0
  refine ⟨B₀, hB₀, fun k hk => ⟨fun m => closureEta H (max m 1), fun m => ?_, ?_⟩⟩
  · unfold closureEta
    have : (1 : ℝ) ≤ ((max m 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right m 1
    positivity
  intro δ lamOp hδ hl0 hl1
  obtain ⟨Am1, γ1, hγ1, hD0⟩ := closure_driftY0' q₀ KJ K60 KV KI κm κp C₀ H hq hKJ hκ hH k δ
    lamOp hk hδ hl0 hl1
  obtain ⟨Am2, γ2, hγ2, hDm⟩ := closure_driftYm' q₀ KJ K60 KV KI κm κp C₀ H hq hKJ hκ hH0 k δ
    lamOp hk hδ hl0 hl1
  obtain ⟨Cst, Am3, hCst, hBk⟩ := hBr k δ lamOp hk hδ hl0 hl1
  set Am4 : ℝ := (k * Cst / (400 * B₀ ^ 2 * lamOp ^ 2)) ^ (200 / 19 : ℝ) with hAm4
  refine ⟨max (max Am1 Am2) (max Am3 (max Am4 1)), min γ1 γ2, lt_min hγ1 hγ2, ?_⟩
  intro sc Amin hsc hsk hsl hAmin Ac hAc AF hAF
  obtain ⟨N1, hN1⟩ := crossing_frozen k (by omega) AF hAF
  refine ⟨max N1 1, ?_⟩
  intro l _ E γ n Ωs _ P _ g Ng x k₀ kf z₀ H0 ξ B guard G τ ℰ A hγ hγ1' hN hl hmesh hx htr hx2 hk₀
    hkf hspan hthr hz₀ hH0m hsym hξm hξ0 _ hBne hdiam hguard hguardm hτm hτkf hAm hnode hEta hcaps
  classical
  have hsc' := hsc
  obtain ⟨-, hord, -, hdwk, hdw01, hdwmono, -, hAanti, -, hAmin1, hAge, -, -⟩ := hsc'
  rw [hsk] at hord hdwk hdw01 hdwmono
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast le_trans (by norm_num) hk
  have hNg1 : 1 ≤ Ng := le_trans (le_max_right _ _) hN
  have hN1' : N1 ≤ Ng := le_trans (le_max_left _ _) hN
  have hA1s : ∀ s, 1 ≤ sc.A s := fun s => hAmin1.trans (hAge s)
  have hAmin' : ∀ M, M ≤ max (max Am1 Am2) (max Am3 (max Am4 1)) → M ≤ Amin := fun M h =>
    h.trans hAmin
  have hξmeas : Measurable[gridPast k₀] ξ := by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k₀
    exact measurable_pi_iff.2 hξm
  -- the base as a point of the space of real symmetric matrices, and the joint parameter
  set θ : GridSpace (Site l) n Ωs → {M : Matrix (Site l) (Site l) ℂ // RealSym M} :=
    fun ω => ⟨H0 ω, hsym ω⟩ with hθdef
  have hθm : Measurable[gridPast k₀] θ := by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k₀
    exact hH0m.subtype_mk
  set ζ' : GridSpace (Site l) n Ωs →
      {M : Matrix (Site l) (Site l) ℂ // RealSym M} × (Site l → ℂ) := fun ω => (θ ω, ξ ω)
    with hζ'def
  have hζm : Measurable[gridPast k₀] ζ' := by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k₀
    exact hθm.prodMk hξmeas
  set guard' : {M : Matrix (Site l) (Site l) ℂ // RealSym M} × (Site l → ℂ) →
      ℕ → Set (Site l → ℝ) := fun q => guard q.1.1 with hguard'def
  have hguardm' : ∀ k, MeasurableSet {p : ({M : Matrix (Site l) (Site l) ℂ // RealSym M} ×
      (Site l → ℂ)) × (Site l → ℝ) | p.2 ∈ guard' p.1 k} := fun k =>
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd) (hguardm k)
  have hZad : ∀ i, Measurable[gridPast (k₀ + i)]
      fun ω => (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω i).2 :=
    fun i => (crossing_adapted g γ guard' hguardm' x k₀ ζ' hζm z₀ hz₀ i).1
  -- the joint stop
  have hhitm : ∀ t, MeasurableSet[gridPast (k₀ + t)]
      {ω | Hit sc (nodeState' H0 E γ g guard x k₀ z₀ ω t) H (gridTime g (k₀ + t))
        (gridTime g kf) B (ξ ω)} := fun t =>
    crossing_hit_meas sc E γ H (gridTime g kf) (gridTime g (k₀ + t)) hγ B (gridPast (k₀ + t)) θ ξ
      (fun ω => (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω t).2)
      (hθm.mono (gridPast_mono (Nat.le_add_right _ _)) le_rfl)
      (hξmeas.mono (gridPast_mono (Nat.le_add_right _ _)) le_rfl) (hZad t)
  obtain ⟨τ', hτ'τ, hτ'm, hτ'no, hτ'hit⟩ := crossing_stop k₀ τ (fun t ω =>
    Hit sc (nodeState' H0 E γ g guard x k₀ z₀ ω t) H (gridTime g (k₀ + t)) (gridTime g kf) B
      (ξ ω)) hτm hhitm
  have hτ'kf : ∀ ω, k₀ + τ' ω ≤ kf := fun ω => le_trans (by have := hτ'τ ω; omega) (hτkf ω)
  -- the steps
  have hΔ0 : ∀ i, 0 ≤ gridTime g (k₀ + i + 1) - gridTime g (k₀ + i) := fun i =>
    sub_nonneg.2 (crossing_time_mono g (Nat.le_succ _))
  have hΔ1 : ∀ i, gridTime g (k₀ + i + 1) - gridTime g (k₀ + i) ≤ 1 := fun i =>
    (crossing_step_le_mesh g (k₀ + i)).trans (max_le (hmesh.trans
      (Real.rpow_le_one_of_one_le_of_nonpos hNg1 (by linarith))) zero_le_one)
  -- the closure hypotheses at a node before the joint stop
  have hcl : ∀ ω ∈ A, ∀ i < τ' ω,
      ((frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω i).2, gridTime g (k₀ + i)) ∈
        rootDomain' (H0 ω) E γ ∧
      gridTime g (k₀ + i) ≤ gridTime g kf ∧
      RespGuard (stateData' (H0 ω) E γ ((frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω i).2, gridTime g (k₀ + i)))
        q₀ KJ Ac KV KI 8 ∧
      (∀ a ∈ B, ∀ b ∈ B, (stateData' (H0 ω) E γ ((frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω i).2,
        gridTime g (k₀ + i))).rho a b ≤
          C₀ * Real.exp ((gridTime g kf - gridTime g (k₀ + i)) / 2)) ∧
      γ * sc.A (gridTime g (k₀ + i)) ^ (2 * (2 + dExp)) ≤ min γ1 γ2 ∧
      (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω i).1 = true ∧
      (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω i).2 ∈ guard (H0 ω) (k₀ + i) ∧
      (stateData' (H0 ω) E γ ((frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω i).2, gridTime g (k₀ + i))).J 60 ≤ K60 ∧
      (G i).Comparable κm κp (1 / Real.sqrt (stateData' (H0 ω) E γ ((frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω i).2,
        gridTime g (k₀ + i))).h) ∧
      MatrixBounds sc (stateData' (H0 ω) E γ ((frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω i).2, gridTime g (k₀ + i)))
        (gridTime g (k₀ + i)) (G i) ∧
      ¬ Hit sc (stateData' (H0 ω) E γ ((frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω i).2, gridTime g (k₀ + i))) H
        (gridTime g (k₀ + i)) (gridTime g kf) B (ξ ω) := by
    intro ω hω i hi
    have hiτ : i < τ ω := lt_of_lt_of_le hi (hτ'τ ω)
    obtain ⟨hal, hgd, hJ, hcomp, hMB⟩ := hnode ω hω i hiτ
    obtain ⟨hdom, hRG, -⟩ := hguard ω (k₀ + i) hgd
    have hik : k₀ + i ≤ kf := le_trans (by omega) (hτ'kf ω)
    have hA1 : sc.A (gridTime g (k₀ + i)) ≤ sc.A (gridTime g k₀) :=
      hAanti (crossing_time_mono g (Nat.le_add_right k₀ i))
    have hpow := Real.rpow_le_rpow (le_trans zero_le_one (hA1s _)) hA1
      (show (0 : ℝ) ≤ 2 * (2 + dExp) by unfold dExp; norm_num)
    exact ⟨hdom, crossing_time_mono g hik, hRG, fun a ha b hb =>
      crossing_rho_le (H0 ω) E γ C₀ (gridTime g kf) hγ _ a b (hdiam a ha b hb),
      (mul_le_mul_of_nonneg_left hpow hγ.le).trans hthr, hal, hgd, hJ, hcomp, hMB,
      hτ'no ω i hi⟩
  set span' := gridTime g kf - gridTime g k₀ + 1 / (32 * (k : ℝ)) with hspan'
  set v0 : ℝ := Cst * sc.A (gridTime g k₀) ^ (4 + 60 * dExp / k) * γ with hv0
  have hv0pos : 0 < v0 := by
    have := Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (hA1s (gridTime g k₀)))
      (4 + 60 * dExp / k)
    positivity
  set Lm : ℝ := sc.Lfun (gridTime g k₀) with hLm
  have hLpos : 0 < Lm := by
    rw [hLm, Schedule.Lfun, hsl]
    have := Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (hA1s (gridTime g k₀))) (2 + dExp)
    positivity
  set vm : ℝ := 100 * B₀ ^ 2 * Lm ^ 2 * γ with hvm
  have hvmpos : 0 < vm := by positivity
  -- `Y₀` in orientation `o`
  have hY0 : ∀ o : Bool, gridMeasure P (A ∩ ℰ ∩
      {ω | Y0Fun' (H0 ω) E γ H (gridTime g kf) B (ξ ω) o (gridTime g k₀)
        (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω 0).2 ≤ 1 / 8} ∩
      {ω | ∃ t ≤ τ' ω, 1 ≤ Y0Fun' (H0 ω) E γ H (gridTime g kf) B (ξ ω) o (gridTime g (k₀ + t))
        (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω t).2}) ≤
      ENNReal.ofReal (2 * (1 + 2 * 1 * span') * Real.exp (-1 / (512 * v0)) +
        2 * Real.exp (-Ng / 2)) * gridMeasure P A := by
    intro o
    refine hN1 l γ n Ωs P g Ng x k₀ kf z₀ _ ζ' guard' τ' A ℰ
      (fun _ q => Y0Fun' q.1.1 E γ H (gridTime g kf) B q.2 o) 1 v0 0 hγ hγ1' hN1' hl hmesh hx htr
      hx2 hk₀ hkf hspan le_rfl (by linarith) hv0pos le_rfl (Nat.cast_nonneg _) hz₀ hζm hguardm'
      (fun i s => crossing_meas_Y0 E γ H (gridTime g kf) s hγ B o) ?_ hτ'm hτ'kf hAm ?_ ?_
    · intro i ω _ hgd _
      obtain ⟨hdom, -, -⟩ := hguard ω (k₀ + i) hgd
      exact ⟨(hcaps ω (k₀ + i) (ξ ω) o (hξ0 ω) _ hgd).1,
        crossing_Y0_diff (hsym ω) E γ H (gridTime g kf) hγ hdom B (hξ0 ω) o hH0.ne'⟩
    · intro ω hω i hi
      obtain ⟨hdom, hpf, hRG, hdm, -, hal, hgd, hJ, hcomp, hMB, hnh⟩ := hcl ω hω i hi
      refine ⟨hal, hgd, ?_, ?_⟩
      · rw [zero_mul, Real.exp_zero, one_mul]
      · have hb := (hBk sc Amin hsc hsk hsl (hAmin' Am3 (le_max_of_le_right (le_max_left _ _)))
          Ac l (H0 ω) E γ (gridTime g kf) _ (G i) B (ξ ω) o (hsym ω) hγ hdom hpf hRG hJ hcomp hMB
          hBne hdm (hξ0 ω) hnh).1
        have hsv := crossing_stepVar_bounds g hγ (k₀ + i) (hΔ1 i)
        have h1 := crossing_Y0_br (hsym ω) E γ H (gridTime g kf) hγ hdom B (hξ0 ω) o hH0.ne' hb
          hsv.2.1 (hΔ0 i)
        refine h1.trans (mul_le_mul_of_nonneg_right ?_ (hΔ0 i))
        have hA1 : sc.A (gridTime g (k₀ + i)) ≤ sc.A (gridTime g k₀) :=
          hAanti (crossing_time_mono g (Nat.le_add_right k₀ i))
        have hpow := Real.rpow_le_rpow (le_trans zero_le_one (hA1s _)) hA1
          (show (0 : ℝ) ≤ 4 + 60 * dExp / k by unfold dExp; positivity)
        rw [hv0]
        gcongr
    · intro ω hω i hi
      obtain ⟨hdom, hpf, hRG, hdm, hth, -, -, hJ, hcomp, hMB, hnh⟩ := hcl ω hω.1 i hi
      have hg := hD0 sc Amin hsc hsk hsl (hAmin' Am1 (le_max_of_le_left (le_max_left _ _))) Ac l
        (H0 ω) E γ (gridTime g kf) _ (G i) B (ξ ω) o (hsym ω) hγ hdom hpf hRG hJ hcomp hMB hBne
        hdm (hξ0 ω) hnh (hth.trans (min_le_left _ _))
      have hd := crossing_Y0_drift (hsym ω) E γ H (gridTime g kf) hγ hdom B (hξ0 ω) o hH0.ne' hg
      have hX := crossing_Y0_nonneg (H0 ω) E γ H (gridTime g kf) hγ hH0 B (ξ ω) o
        (gridTime g (k₀ + i)) (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω i).2
      constructor <;> linarith
  -- the orders and the moving weights
  have hmo : ∀ m ∈ sc.orders, m = k ∨ m = 4 * k := by
    intro m hm
    rcases hord with h | h <;> rw [h] at hm
    · exact Or.inl (Finset.mem_singleton.1 hm)
    · simpa using hm
  have hdwpos : ∀ m ∈ sc.orders, ∀ s, 0 < sc.dw m s ∧ sc.dw m s ≤ max δ 1 := by
    intro m hm s
    by_cases hmk : m = k
    · subst hmk; rw [hdwk s]; exact ⟨hδ, le_max_left _ _⟩
    · obtain ⟨h1, h2⟩ := hdw01 m hm hmk s
      exact ⟨h1, h2.trans (le_max_right _ _)⟩
  have hdwstep : ∀ m ∈ sc.orders, ∀ s t, s ≤ t →
      sc.dw m t ≤ sc.dw m s * Real.exp ((t - s) / 100) := by
    intro m hm s t hst
    by_cases hmk : m = k
    · subst hmk
      rw [hdwk s, hdwk t]
      exact le_mul_of_one_le_right hδ.le (Real.one_le_exp (by linarith))
    · exact (hdwmono m hm hmk s t hst).2
  have hLle : ∀ i, sc.Lfun (gridTime g (k₀ + i)) ^ 2 ≤ Lm ^ 2 := by
    intro i
    have hA1 : sc.A (gridTime g (k₀ + i)) ≤ sc.A (gridTime g k₀) :=
      hAanti (crossing_time_mono g (Nat.le_add_right k₀ i))
    have hpow := Real.rpow_le_rpow (le_trans zero_le_one (hA1s _)) hA1
      (show (0 : ℝ) ≤ 2 + dExp by unfold dExp; norm_num)
    have h0 : 0 ≤ sc.Lfun (gridTime g (k₀ + i)) := by
      rw [Schedule.Lfun, hsl]
      have := Real.rpow_nonneg (le_trans zero_le_one (hA1s (gridTime g (k₀ + i)))) (2 + dExp)
      positivity
    refine pow_le_pow_left₀ h0 ?_ 2
    rw [hLm, Schedule.Lfun, Schedule.Lfun]
    exact mul_le_mul_of_nonneg_left hpow (by rw [hsl]; exact hl0.le)
  -- `Y_m` in orientation `o`
  have hYm : ∀ m ∈ sc.orders, ∀ o : Bool, gridMeasure P (A ∩ ℰ ∩
      {ω | YmFun' (H0 ω) E γ (gridTime g kf) (sc.dw m (gridTime g (k₀ + 0))) m B (ξ ω) o (gridTime g k₀)
        (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω 0).2 ≤ 1 / 8} ∩
      {ω | ∃ t ≤ τ' ω, 1 ≤ YmFun' (H0 ω) E γ (gridTime g kf) (sc.dw m (gridTime g (k₀ + t))) m B (ξ ω) o
        (gridTime g (k₀ + t)) (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω t).2}) ≤
      ENNReal.ofReal (2 * (1 + 2 * (m : ℝ) * span') * Real.exp (-(m : ℝ) / (512 * vm)) +
        2 * Real.exp (-Ng / 2)) * gridMeasure P A := by
    intro m hm o
    have hm1 : (1 : ℝ) ≤ m := by
      rcases hmo m hm with rfl | rfl <;> push_cast <;> linarith
    have hm4 : (m : ℝ) ≤ 4 * k := by
      rcases hmo m hm with rfl | rfl <;> push_cast <;> linarith
    have hmk : k ≤ m := by rcases hmo m hm with rfl | rfl <;> omega
    refine hN1 l γ n Ωs P g Ng x k₀ kf z₀ _ ζ' guard' τ' A ℰ
      (fun i q => YmFun' q.1.1 E γ (gridTime g kf) (sc.dw m (gridTime g (k₀ + i))) m B q.2 o) m
      vm (m / 25) hγ hγ1' hN1' hl hmesh hx htr hx2 hk₀ hkf hspan hm1 hm4 hvmpos (by positivity)
      (by linarith) hz₀ hζm hguardm'
      (fun i s => crossing_meas_Ym E γ (gridTime g kf) _ s m hγ B o) ?_ hτ'm hτ'kf hAm ?_ ?_
    · intro i ω _ hgd _
      obtain ⟨hdom, -, -⟩ := hguard ω (k₀ + i) hgd
      exact ⟨(hcaps ω (k₀ + i) (ξ ω) o (hξ0 ω) _ hgd).2 m hm _ (hdwpos m hm _).1
        (hdwpos m hm _).2,
        crossing_Ym_diff (hsym ω) E γ (gridTime g kf) _ m hγ hdom B (hξ0 ω) o⟩
    · intro ω hω i hi
      obtain ⟨hdom, hpf, hRG, hdm, -, hal, hgd, hJ, hcomp, hMB, hnh⟩ := hcl ω hω i hi
      refine ⟨hal, hgd, ?_, ?_⟩
      · have hst : gridTime g (k₀ + i) ≤ gridTime g (k₀ + i + 1) :=
          crossing_time_mono g (Nat.le_succ _)
        have := crossing_Ym_move (H0 ω) E γ (gridTime g kf) hγ
          (hdwpos m hm (gridTime g (k₀ + i))).1
          (hdwpos m hm (gridTime g (k₀ + i + 1))).1.le (hdwstep m hm _ _ hst) m B (ξ ω) o
          (gridTime g (k₀ + i + 1)) (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω (i + 1)).2
        exact this
      · have hb := ((hBk sc Amin hsc hsk hsl (hAmin' Am3 (le_max_of_le_right (le_max_left _ _)))
          Ac l (H0 ω) E γ (gridTime g kf) _ (G i) B (ξ ω) o (hsym ω) hγ hdom hpf hRG hJ hcomp hMB
          hBne hdm (hξ0 ω) hnh).2 m hm).1
        have hsv := crossing_stepVar_bounds g hγ (k₀ + i) (hΔ1 i)
        have h1 := crossing_Ym_br (hsym ω) E γ (gridTime g kf) _ m hγ hdom B (hξ0 ω) o hb hsv.2.1
          (hΔ0 i)
        refine h1.trans (mul_le_mul_of_nonneg_right ?_ (hΔ0 i))
        rw [hvm]
        have := hLle i
        gcongr
    · intro ω hω i hi
      obtain ⟨hdom, hpf, hRG, hdm, hth, -, -, hJ, hcomp, hMB, hnh⟩ := hcl ω hω.1 i hi
      have hiτ : i < τ ω := lt_of_lt_of_le hi (hτ'τ ω)
      have hη : ∀ m' ∈ sc.orders, 0 ≤ closureEta H (max m' 1) ∧
          closureEta H (max m' 1) ≤ closureEta H m' := by
        intro m' hm'
        have hm'1 : 1 ≤ m' := by rcases hmo m' hm' with rfl | rfl <;> omega
        rw [max_eq_left hm'1]
        refine ⟨?_, le_rfl⟩
        unfold closureEta
        positivity
      obtain ⟨hg, hg'⟩ := hDm sc Amin hsc hsk hsl (hAmin' Am2 (le_max_of_le_left (le_max_right _ _)))
        Ac l (H0 ω) E γ (gridTime g kf) _ (G i) B (ξ ω) o (fun m' => closureEta H (max m' 1))
        (hsym ω) hγ hdom hpf hRG hJ hcomp hMB (hEta ω hω.2 i hiτ) hη hBne hdm (hξ0 ω) hnh
        (hth.trans (min_le_right _ _)) m hm
      obtain ⟨hd, hd'⟩ := crossing_Ym_drift (hsym ω) E γ (gridTime g kf) _ m hγ hdom B (hξ0 ω) o
        hg hg'
      have hX := crossing_Ym_nonneg (H0 ω) E γ (gridTime g kf) (sc.dw m (gridTime g (k₀ + i))) m
        hγ B (ξ ω) o (gridTime g (k₀ + i)) (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω i).2
      have hm0 : (0 : ℝ) ≤ m := by positivity
      constructor
      · nlinarith
      · nlinarith
  -- the union over the ratios and the budget
  set T : ℝ := k * (1 / γ) / (204800 * B₀ ^ 2 * Lm ^ 2) with hT
  have hTe : Real.exp (-T) = Real.exp (-(k * (1 / γ)) / (204800 * B₀ ^ 2 * Lm ^ 2)) := by
    rw [hT, neg_div]
  have he0 : Real.exp (-1 / (512 * v0)) ≤ Real.exp (-T) := by
    rw [hTe, hLm, Schedule.Lfun, hsl]
    have hy0 : 0 ≤ k * Cst / (400 * B₀ ^ 2 * lamOp ^ 2) := by positivity
    have hAk : k * Cst / (400 * B₀ ^ 2 * lamOp ^ 2) ≤ sc.A (gridTime g k₀) ^ (19 / 200 : ℝ) := by
      have h4 : Am4 ≤ sc.A (gridTime g k₀) :=
        (hAmin' Am4 (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))).trans (hAge _)
      have h5 := Real.rpow_le_rpow (by rw [hAm4]; positivity) h4
        (show (0 : ℝ) ≤ 19 / 200 by norm_num)
      rwa [hAm4, ← Real.rpow_mul hy0, show (200 / 19 : ℝ) * (19 / 200) = 1 by norm_num,
        Real.rpow_one] at h5
    exact crossing_expY0 hk hCst hB₀ hl0 (hA1s _) hγ hAk
  have hem : ∀ m ∈ sc.orders, Real.exp (-(m : ℝ) / (512 * vm)) ≤ Real.exp (-T) := by
    intro m hm
    have hmk : k ≤ m := by rcases hmo m hm with rfl | rfl <;> omega
    rw [hTe]
    exact crossing_expYm hmk hB₀ hLpos hγ
  have hcov : A ∩ ℰ ∩ {ω | GoodStart sc (nodeState' H0 E γ g guard x k₀ z₀ ω 0) H
      (gridTime g k₀) (gridTime g kf) B (ξ ω) ∧ ∃ t ≤ τ ω,
        Hit sc (nodeState' H0 E γ g guard x k₀ z₀ ω t) H (gridTime g (k₀ + t))
          (gridTime g kf) B (ξ ω)} ⊆ ⋃ o : Bool,
      ((A ∩ ℰ ∩
        {ω | Y0Fun' (H0 ω) E γ H (gridTime g kf) B (ξ ω) o (gridTime g k₀)
          (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω 0).2 ≤ 1 / 8} ∩
        {ω | ∃ t ≤ τ' ω, 1 ≤ Y0Fun' (H0 ω) E γ H (gridTime g kf) B (ξ ω) o (gridTime g (k₀ + t))
          (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω t).2}) ∪ ⋃ m ∈ sc.orders,
      (A ∩ ℰ ∩
        {ω | YmFun' (H0 ω) E γ (gridTime g kf) (sc.dw m (gridTime g (k₀ + 0))) m B (ξ ω) o
          (gridTime g k₀) (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω 0).2 ≤ 1 / 8} ∩
        {ω | ∃ t ≤ τ' ω, 1 ≤ YmFun' (H0 ω) E γ (gridTime g kf) (sc.dw m (gridTime g (k₀ + t))) m B
          (ξ ω) o (gridTime g (k₀ + t)) (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω t).2})) := by
    rintro ω ⟨hAE, hgood, hex⟩
    have hhit := hτ'hit ω hex
    obtain ⟨o, ho⟩ := (crossing_hit_iff sc (H0 ω) E γ H (gridTime g kf) B (ξ ω)
      (gridTime g (k₀ + τ' ω)) (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω (τ' ω)).2).1 hhit
    have hg := crossing_good sc (H0 ω) E γ H (gridTime g kf) B (ξ ω) (gridTime g k₀)
      (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω 0).2 hgood o
    refine Set.mem_iUnion.2 ⟨o, ?_⟩
    rcases ho with h1 | ⟨m, hm, h1⟩
    · exact Or.inl ⟨⟨hAE, hg.1⟩, τ' ω, le_rfl, h1⟩
    · refine Or.inr (Set.mem_biUnion hm ⟨⟨hAE, hg.2 m hm⟩, τ' ω, le_rfl, h1⟩)
  have hspan0 : 0 ≤ gridTime g kf - gridTime g k₀ := sub_nonneg.2 (crossing_time_mono g hk₀)
  have hspan'0 : 0 ≤ span' := by rw [hspan']; positivity
  have hc0 : 0 ≤ 2 * (1 + 2 * 1 * span') * Real.exp (-1 / (512 * v0)) +
      2 * Real.exp (-Ng / 2) := by
    have := Real.exp_pos (-1 / (512 * v0))
    have := Real.exp_pos (-Ng / 2)
    positivity
  have hcm : ∀ m : ℕ, 0 ≤ 2 * (1 + 2 * (m : ℝ) * span') * Real.exp (-(m : ℝ) / (512 * vm)) +
      2 * Real.exp (-Ng / 2) := by
    intro m
    have := Real.exp_pos (-(m : ℝ) / (512 * vm))
    have := Real.exp_pos (-Ng / 2)
    positivity
  have hU := crossing_union (gridMeasure P) _ A sc.orders _ _ _ _ hc0 hcm hcov hY0 hYm
  refine hU.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le)
  have hsub : sc.orders ⊆ {k, 4 * k} := by
    rcases hord with h | h
    · rw [h]; exact Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)
    · rw [h]
  have hb := crossing_budget k (by omega) sc.orders hsub (Ng := Ng) _ hspan0 he0 hem
  rw [← hTe]
  exact hb

/-- (7.4) on the node grid, conditional on the past at `k₀`: guard inside
`respGuardSet … 8`, threshold `γA(a)^{2(2+d)} ≤ γ₀`, comparable grids with `0 < κ₋ ≤ κ₊`,
step caps of the six ratios at every node, window at most `1 + log V`, grid failure
`24e^{−N_g/2}`. -/
theorem probe_crossing (q₀ KJ K60 KV KI Ac κm κp C₀ : ℝ) (hq : 0 ≤ q₀ ∧ q₀ < 1)
    (hKJ : 1 ≤ KJ) (hA : 1 ≤ Ac) (hκ : 0 < κm ∧ κm ≤ κp) :
    ∃ D60 : ℝ, 0 < D60 ∧ ∀ H : ℝ, 10 ^ 14 * (1 + KJ + (1 + D60 ^ 2) * K60) ≤ H →
    ∃ B₀ : ℝ, 1 ≤ B₀ ∧ ∀ k : ℕ, 600 ≤ k →
    ∃ η₀ : ℕ → ℝ, (∀ m, 0 < η₀ m) ∧ ∀ δ lamOp : ℝ, 0 < δ → 0 < lamOp → lamOp ≤ 1 →
    ∃ Amin₀ γ₀ : ℝ, 0 < γ₀ ∧ ∀ (sc : Schedule) (Amin : ℝ), sc.Valid δ Amin → sc.k = k →
      sc.lamOp = lamOp → Amin₀ ≤ Amin → ∀ AF : ℝ, 0 ≤ AF →
    ∃ N0 : ℝ, ∀ (l : ℕ) [NeZero l] (E γ : ℝ) (n : ℕ) (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
      (g : GridNodes n) (Ng x : ℝ) (k₀ kf : ℕ) (z₀ : GridSpace (Site l) n Ωs → Site l → ℝ)
      (ξ : GridSpace (Site l) n Ωs → Site l → ℂ) (B : Finset (Site l))
      (guard : ℕ → Set (Site l → ℝ)) (G : ℕ → Spatial.CellGrid l)
      (τ : GridSpace (Site l) n Ωs → ℕ) (ℰ A : Set (GridSpace (Site l) n Ωs)),
      0 < γ → γ ≤ 1 → N0 ≤ Ng → (l : ℝ) ^ 2 ≤ Ng → g.MeshCond Ng (2 * AF + 10) → 1 ≤ x →
      truncCap (Fintype.card (Site l)) n Ng (AF + 4) ≤ x → x ^ 2 ≤ Ng → k₀ ≤ kf → kf ≤ n →
      gridTime g kf - gridTime g k₀ ≤ 1 + Real.log ((l : ℝ) ^ 2) →
      γ * sc.A (gridTime g k₀) ^ (2 * (2 + dExp)) ≤ γ₀ →
      Measurable[gridPast k₀] z₀ → (∀ a, Measurable[gridPast k₀] fun ω => ξ ω a) →
      (∀ ω, ξ ω ≠ 0) → (∀ ω, ∀ a ∉ B, ξ ω a = 0) → B.Nonempty →
      (∀ a ∈ B, ∀ b ∈ B, (torusDist a b : ℝ) ≤ C₀ * (1 / γ) * Real.exp (gridTime g kf / 2)) →
      (∀ k, guard k ⊆ respGuardSet E γ q₀ KJ Ac KV KI ((l : ℝ) ^ 2) 8 g k) →
      (∀ k, MeasurableSet (guard k)) →
      (∀ j, MeasurableSet[gridPast (k₀ + j)] {ω | τ ω ≤ j}) → (∀ ω, k₀ + τ ω ≤ kf) →
      MeasurableSet[gridPast k₀] A →
      (∀ ω ∈ A, ∀ j < τ ω, (frozenSeq g γ guard x k₀ z₀ ω j).1 = true ∧
        (frozenSeq g γ guard x k₀ z₀ ω j).2 ∈ guard (k₀ + j) ∧
        (nodeState E γ g guard x k₀ z₀ ω j).J 60 ≤ K60 ∧
        (G j).Comparable κm κp (1 / Real.sqrt (nodeState E γ g guard x k₀ z₀ ω j).h) ∧
        MatrixBounds sc (nodeState E γ g guard x k₀ z₀ ω j) (gridTime g (k₀ + j)) (G j)) →
      (∀ ω ∈ ℰ, ∀ j < τ ω,
        EtaBound sc (nodeState E γ g guard x k₀ z₀ ω j) (gridTime g (k₀ + j)) η₀) →
      (∀ (k : ℕ) (ζ : Site l → ℂ) (o : Bool), ζ ≠ 0 → ∀ Z ∈ guard k,
        StepCaps (Y0Fun E γ H (gridTime g kf) B ζ o) (gridTime g k) (gridTime g (k + 1)) Z
            (Real.sqrt (g.stepVarN γ k) * x) (Ng ^ AF) ∧
        ∀ m ∈ sc.orders, ∀ c : ℝ, 0 < c → c ≤ max δ 1 →
          StepCaps (YmFun E γ (gridTime g kf) c m B ζ o) (gridTime g k) (gridTime g (k + 1)) Z
            (Real.sqrt (g.stepVarN γ k) * x) (Ng ^ AF)) →
      gridMeasure P (A ∩ ℰ ∩ {ω | GoodStart sc (nodeState E γ g guard x k₀ z₀ ω 0) H
          (gridTime g k₀) (gridTime g kf) B (ξ ω) ∧ ∃ t ≤ τ ω,
            Hit sc (nodeState E γ g guard x k₀ z₀ ω t) H (gridTime g (k₀ + t))
              (gridTime g kf) B (ξ ω)}) ≤
        ENNReal.ofReal (48 * (1 + k * (gridTime g kf - gridTime g k₀)) *
            Real.exp (-(k * (1 / γ)) / (204800 * B₀ ^ 2 * sc.Lfun (gridTime g k₀) ^ 2)) +
          12 * (2 * Real.exp (-Ng / 2))) * gridMeasure P A := by
  obtain ⟨D60, hD, h1⟩ := probe_crossing' q₀ KJ K60 KV KI κm κp C₀ hq hKJ hκ
  refine ⟨D60, hD, fun H hH => ?_⟩
  obtain ⟨B₀, hB, h2⟩ := h1 H hH
  refine ⟨B₀, hB, fun k hk => ?_⟩
  obtain ⟨η₀, hη, h3⟩ := h2 k hk
  refine ⟨η₀, hη, fun δ lamOp hδ hl0 hl1 => ?_⟩
  obtain ⟨Amin₀, γ₀, hγ₀, h4⟩ := h3 δ lamOp hδ hl0 hl1
  refine ⟨Amin₀, γ₀, hγ₀, fun sc Amin a1 a2 a3 a4 AF hAF => ?_⟩
  obtain ⟨N0, h5⟩ := h4 sc Amin a1 a2 a3 a4 Ac hA AF hAF
  refine ⟨N0, ?_⟩
  intro l _ E γ n Ωs _ P _ g Ng x k₀ kf z₀ ξ B guard G τ ℰ A e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
    e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24 e25 e26
  exact h5 l E γ n Ωs P g Ng x k₀ kf z₀ (fun _ => hopping l) ξ B (fun _ => guard) G τ ℰ A
    e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 measurable_const (fun _ => realSym_hopping) e14
    e15 e16 e17 e18 (fun _ k => e19 k) (fun k => measurable_snd (e20 k)) e21 e22 e23 e24 e25
    (fun _ => e26)

/-! ### The side-2 guard state -/

/-- (7.4) on the node grid as in `probe_crossing'`, with `N₀` chosen after `𝒜`, `A_F` and before
the schedule, which enters only through `Valid δ A_min`, `k` and `λ_op`. -/
theorem probe_crossing'' (q₀ KJ K60 KV KI κm κp C₀ : ℝ) (hq : 0 ≤ q₀ ∧ q₀ < 1)
    (hKJ : 1 ≤ KJ) (hκ : 0 < κm ∧ κm ≤ κp) :
    ∃ D60 : ℝ, 0 < D60 ∧ ∀ H : ℝ, 10 ^ 14 * (1 + KJ + (1 + D60 ^ 2) * K60) ≤ H →
    ∃ B₀ : ℝ, 1 ≤ B₀ ∧ ∀ k : ℕ, 600 ≤ k →
    ∃ η₀ : ℕ → ℝ, (∀ m, 0 < η₀ m) ∧ ∀ δ lamOp : ℝ, 0 < δ → 0 < lamOp → lamOp ≤ 1 →
    ∃ Amin₀ γ₀ : ℝ, 0 < γ₀ ∧ ∀ Ac : ℝ, 1 ≤ Ac → ∀ AF : ℝ, 0 ≤ AF →
    ∃ N0 : ℝ, ∀ (sc : Schedule) (Amin : ℝ), sc.Valid δ Amin → sc.k = k →
      sc.lamOp = lamOp → Amin₀ ≤ Amin →
      ∀ (l : ℕ) [NeZero l] (E γ : ℝ) (n : ℕ) (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
      (g : GridNodes n) (Ng x : ℝ) (k₀ kf : ℕ) (z₀ : GridSpace (Site l) n Ωs → Site l → ℝ)
      (H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ)
      (ξ : GridSpace (Site l) n Ωs → Site l → ℂ) (B : Finset (Site l))
      (guard : Matrix (Site l) (Site l) ℂ → ℕ → Set (Site l → ℝ)) (G : ℕ → Spatial.CellGrid l)
      (τ : GridSpace (Site l) n Ωs → ℕ) (ℰ A : Set (GridSpace (Site l) n Ωs)),
      0 < γ → γ ≤ 1 → N0 ≤ Ng → (l : ℝ) ^ 2 ≤ Ng → g.MeshCond Ng (2 * AF + 10) → 1 ≤ x →
      truncCap (Fintype.card (Site l)) n Ng (AF + 4) ≤ x → x ^ 2 ≤ Ng → k₀ ≤ kf → kf ≤ n →
      gridTime g kf - gridTime g k₀ ≤ 1 + Real.log ((l : ℝ) ^ 2) →
      γ * sc.A (gridTime g k₀) ^ (2 * (2 + dExp)) ≤ γ₀ →
      Measurable[gridPast k₀] z₀ → Measurable[gridPast k₀] H0 → (∀ ω, RealSym (H0 ω)) →
      (∀ a, Measurable[gridPast k₀] fun ω => ξ ω a) →
      (∀ ω, ξ ω ≠ 0) → (∀ ω, ∀ a ∉ B, ξ ω a = 0) → B.Nonempty →
      (∀ a ∈ B, ∀ b ∈ B, (torusDist a b : ℝ) ≤ C₀ * (1 / γ) * Real.exp (gridTime g kf / 2)) →
      (∀ ω k, guard (H0 ω) k ⊆ respGuardSet' (H0 ω) E γ q₀ KJ Ac KV KI ((l : ℝ) ^ 2) 8 g k) →
      (∀ k, MeasurableSet {p : {M : Matrix (Site l) (Site l) ℂ // RealSym M} × (Site l → ℝ) |
        p.2 ∈ guard p.1.1 k}) →
      (∀ j, MeasurableSet[gridPast (k₀ + j)] {ω | τ ω ≤ j}) → (∀ ω, k₀ + τ ω ≤ kf) →
      MeasurableSet[gridPast k₀] A →
      (∀ ω ∈ A, ∀ j < τ ω, (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω j).1 = true ∧
        (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω j).2 ∈ guard (H0 ω) (k₀ + j) ∧
        (nodeState' H0 E γ g guard x k₀ z₀ ω j).J 60 ≤ K60 ∧
        (G j).Comparable κm κp (1 / Real.sqrt (nodeState' H0 E γ g guard x k₀ z₀ ω j).h) ∧
        MatrixBounds sc (nodeState' H0 E γ g guard x k₀ z₀ ω j) (gridTime g (k₀ + j)) (G j)) →
      (∀ ω ∈ ℰ, ∀ j < τ ω,
        EtaBound sc (nodeState' H0 E γ g guard x k₀ z₀ ω j) (gridTime g (k₀ + j)) η₀) →
      (∀ ω (k : ℕ) (ζ : Site l → ℂ) (o : Bool), ζ ≠ 0 → ∀ Z ∈ guard (H0 ω) k,
        StepCaps (Y0Fun' (H0 ω) E γ H (gridTime g kf) B ζ o) (gridTime g k)
            (gridTime g (k + 1)) Z (Real.sqrt (g.stepVarN γ k) * x) (Ng ^ AF) ∧
        ∀ m ∈ sc.orders, ∀ c : ℝ, 0 < c → c ≤ max δ 1 →
          StepCaps (YmFun' (H0 ω) E γ (gridTime g kf) c m B ζ o) (gridTime g k)
            (gridTime g (k + 1)) Z (Real.sqrt (g.stepVarN γ k) * x) (Ng ^ AF)) →
      gridMeasure P (A ∩ ℰ ∩ {ω | GoodStart sc (nodeState' H0 E γ g guard x k₀ z₀ ω 0) H
          (gridTime g k₀) (gridTime g kf) B (ξ ω) ∧ ∃ t ≤ τ ω,
            Hit sc (nodeState' H0 E γ g guard x k₀ z₀ ω t) H (gridTime g (k₀ + t))
              (gridTime g kf) B (ξ ω)}) ≤
        ENNReal.ofReal (48 * (1 + k * (gridTime g kf - gridTime g k₀)) *
            Real.exp (-(k * (1 / γ)) / (204800 * B₀ ^ 2 * sc.Lfun (gridTime g k₀) ^ 2)) +
          12 * (2 * Real.exp (-Ng / 2))) * gridMeasure P A := by
  refine ⟨closureD60, ?_, fun H hH => ?_⟩
  · unfold closureD60
    apply Real.rpow_pos_of_pos
    have : (2 : ℝ) ^ (-(1 / 59 : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    linarith
  by_cases hH0 : 0 < H
  swap
  · -- `H ≤ 0` forces `K₆₀ < 0`: no node item holds, the event is empty
    have hK60 : K60 < 0 := by
      by_contra hc
      have h1 : 0 ≤ (1 + closureD60 ^ 2) * K60 := mul_nonneg (by positivity) (not_lt.1 hc)
      have h2 : (0 : ℝ) < 10 ^ 14 * (1 + KJ + (1 + closureD60 ^ 2) * K60) := by positivity
      linarith
    refine ⟨1, le_rfl, fun k _ => ⟨fun _ => 1, fun _ => one_pos, fun δ lamOp _ _ _ =>
      ⟨0, 1, one_pos, fun Ac _ AF _ => ⟨0, fun sc Amin _ _ _ _ => ?_⟩⟩⟩⟩
    intro l _ E γ n Ωs _ P _ g Ng x k₀ kf z₀ H0 ξ B guard G τ ℰ A hγ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ hnode _ _
    have hempty : A ∩ ℰ ∩ {ω | GoodStart sc (nodeState' H0 E γ g guard x k₀ z₀ ω 0) H
        (gridTime g k₀) (gridTime g kf) B (ξ ω) ∧ ∃ t ≤ τ ω,
          Hit sc (nodeState' H0 E γ g guard x k₀ z₀ ω t) H (gridTime g (k₀ + t))
            (gridTime g kf) B (ξ ω)} = ∅ := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨hA, -⟩, hgood, t, ht, hhit⟩
      by_cases hτ0 : τ ω = 0
      · have ht0 : t = 0 := by omega
        subst ht0
        obtain ⟨o, ho⟩ := (crossing_hit_iff sc (H0 ω) E γ H (gridTime g kf) B (ξ ω)
          (gridTime g k₀) (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω 0).2).1 hhit
        have hg := crossing_good sc (H0 ω) E γ H (gridTime g kf) B (ξ ω) (gridTime g k₀)
          (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω 0).2 hgood o
        rcases ho with h1 | ⟨m, hm, h1⟩
        · linarith [hg.1]
        · linarith [hg.2 m hm]
      · have h1 := (hnode ω hA 0 (Nat.pos_of_ne_zero hτ0)).2.2.1
        have h0 : 0 ≤ (nodeState' H0 E γ g guard x k₀ z₀ ω 0).J 60 :=
          crossing_J_nonneg (H0 ω) E γ hγ _ 60
        linarith
    rw [hempty, measure_empty]
    exact zero_le
  -- `H > 0`: the constants of the closures
  obtain ⟨B₀, hB₀, hBr⟩ := closure_bracket' q₀ KJ K60 KV KI H κm κp C₀ hq hκ hH0
  refine ⟨B₀, hB₀, fun k hk => ⟨fun m => closureEta H (max m 1), fun m => ?_, ?_⟩⟩
  · unfold closureEta
    have : (1 : ℝ) ≤ ((max m 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right m 1
    positivity
  intro δ lamOp hδ hl0 hl1
  obtain ⟨Am1, γ1, hγ1, hD0⟩ := closure_driftY0' q₀ KJ K60 KV KI κm κp C₀ H hq hKJ hκ hH k δ
    lamOp hk hδ hl0 hl1
  obtain ⟨Am2, γ2, hγ2, hDm⟩ := closure_driftYm' q₀ KJ K60 KV KI κm κp C₀ H hq hKJ hκ hH0 k δ
    lamOp hk hδ hl0 hl1
  obtain ⟨Cst, Am3, hCst, hBk⟩ := hBr k δ lamOp hk hδ hl0 hl1
  set Am4 : ℝ := (k * Cst / (400 * B₀ ^ 2 * lamOp ^ 2)) ^ (200 / 19 : ℝ) with hAm4
  refine ⟨max (max Am1 Am2) (max Am3 (max Am4 1)), min γ1 γ2, lt_min hγ1 hγ2, ?_⟩
  intro Ac hAc AF hAF
  obtain ⟨N1, hN1⟩ := crossing_frozen k (by omega) AF hAF
  refine ⟨max N1 1, ?_⟩
  intro sc Amin hsc hsk hsl hAmin l _ E γ n Ωs _ P _ g Ng x k₀ kf z₀ H0 ξ B guard G τ ℰ A hγ hγ1'
    hN hl hmesh hx htr hx2 hk₀ hkf hspan hthr hz₀ hH0m hsym hξm hξ0 _ hBne hdiam hguard hguardm hτm
    hτkf hAm hnode hEta hcaps
  classical
  have hsc' := hsc
  obtain ⟨-, hord, -, hdwk, hdw01, hdwmono, -, hAanti, -, hAmin1, hAge, -, -⟩ := hsc'
  rw [hsk] at hord hdwk hdw01 hdwmono
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast le_trans (by norm_num) hk
  have hNg1 : 1 ≤ Ng := le_trans (le_max_right _ _) hN
  have hN1' : N1 ≤ Ng := le_trans (le_max_left _ _) hN
  have hA1s : ∀ s, 1 ≤ sc.A s := fun s => hAmin1.trans (hAge s)
  have hAmin' : ∀ M, M ≤ max (max Am1 Am2) (max Am3 (max Am4 1)) → M ≤ Amin := fun M h =>
    h.trans hAmin
  have hξmeas : Measurable[gridPast k₀] ξ := by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k₀
    exact measurable_pi_iff.2 hξm
  -- the base as a point of the space of real symmetric matrices, and the joint parameter
  set θ : GridSpace (Site l) n Ωs → {M : Matrix (Site l) (Site l) ℂ // RealSym M} :=
    fun ω => ⟨H0 ω, hsym ω⟩ with hθdef
  have hθm : Measurable[gridPast k₀] θ := by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k₀
    exact hH0m.subtype_mk
  set ζ' : GridSpace (Site l) n Ωs →
      {M : Matrix (Site l) (Site l) ℂ // RealSym M} × (Site l → ℂ) := fun ω => (θ ω, ξ ω)
    with hζ'def
  have hζm : Measurable[gridPast k₀] ζ' := by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k₀
    exact hθm.prodMk hξmeas
  set guard' : {M : Matrix (Site l) (Site l) ℂ // RealSym M} × (Site l → ℂ) →
      ℕ → Set (Site l → ℝ) := fun q => guard q.1.1 with hguard'def
  have hguardm' : ∀ k, MeasurableSet {p : ({M : Matrix (Site l) (Site l) ℂ // RealSym M} ×
      (Site l → ℂ)) × (Site l → ℝ) | p.2 ∈ guard' p.1 k} := fun k =>
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd) (hguardm k)
  have hZad : ∀ i, Measurable[gridPast (k₀ + i)]
      fun ω => (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω i).2 :=
    fun i => (crossing_adapted g γ guard' hguardm' x k₀ ζ' hζm z₀ hz₀ i).1
  -- the joint stop
  have hhitm : ∀ t, MeasurableSet[gridPast (k₀ + t)]
      {ω | Hit sc (nodeState' H0 E γ g guard x k₀ z₀ ω t) H (gridTime g (k₀ + t))
        (gridTime g kf) B (ξ ω)} := fun t =>
    crossing_hit_meas sc E γ H (gridTime g kf) (gridTime g (k₀ + t)) hγ B (gridPast (k₀ + t)) θ ξ
      (fun ω => (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω t).2)
      (hθm.mono (gridPast_mono (Nat.le_add_right _ _)) le_rfl)
      (hξmeas.mono (gridPast_mono (Nat.le_add_right _ _)) le_rfl) (hZad t)
  obtain ⟨τ', hτ'τ, hτ'm, hτ'no, hτ'hit⟩ := crossing_stop k₀ τ (fun t ω =>
    Hit sc (nodeState' H0 E γ g guard x k₀ z₀ ω t) H (gridTime g (k₀ + t)) (gridTime g kf) B
      (ξ ω)) hτm hhitm
  have hτ'kf : ∀ ω, k₀ + τ' ω ≤ kf := fun ω => le_trans (by have := hτ'τ ω; omega) (hτkf ω)
  -- the steps
  have hΔ0 : ∀ i, 0 ≤ gridTime g (k₀ + i + 1) - gridTime g (k₀ + i) := fun i =>
    sub_nonneg.2 (crossing_time_mono g (Nat.le_succ _))
  have hΔ1 : ∀ i, gridTime g (k₀ + i + 1) - gridTime g (k₀ + i) ≤ 1 := fun i =>
    (crossing_step_le_mesh g (k₀ + i)).trans (max_le (hmesh.trans
      (Real.rpow_le_one_of_one_le_of_nonpos hNg1 (by linarith))) zero_le_one)
  -- the closure hypotheses at a node before the joint stop
  have hcl : ∀ ω ∈ A, ∀ i < τ' ω,
      ((frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω i).2, gridTime g (k₀ + i)) ∈
        rootDomain' (H0 ω) E γ ∧
      gridTime g (k₀ + i) ≤ gridTime g kf ∧
      RespGuard (stateData' (H0 ω) E γ ((frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω i).2, gridTime g (k₀ + i)))
        q₀ KJ Ac KV KI 8 ∧
      (∀ a ∈ B, ∀ b ∈ B, (stateData' (H0 ω) E γ ((frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω i).2,
        gridTime g (k₀ + i))).rho a b ≤
          C₀ * Real.exp ((gridTime g kf - gridTime g (k₀ + i)) / 2)) ∧
      γ * sc.A (gridTime g (k₀ + i)) ^ (2 * (2 + dExp)) ≤ min γ1 γ2 ∧
      (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω i).1 = true ∧
      (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω i).2 ∈ guard (H0 ω) (k₀ + i) ∧
      (stateData' (H0 ω) E γ ((frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω i).2, gridTime g (k₀ + i))).J 60 ≤ K60 ∧
      (G i).Comparable κm κp (1 / Real.sqrt (stateData' (H0 ω) E γ ((frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω i).2,
        gridTime g (k₀ + i))).h) ∧
      MatrixBounds sc (stateData' (H0 ω) E γ ((frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω i).2, gridTime g (k₀ + i)))
        (gridTime g (k₀ + i)) (G i) ∧
      ¬ Hit sc (stateData' (H0 ω) E γ ((frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω i).2, gridTime g (k₀ + i))) H
        (gridTime g (k₀ + i)) (gridTime g kf) B (ξ ω) := by
    intro ω hω i hi
    have hiτ : i < τ ω := lt_of_lt_of_le hi (hτ'τ ω)
    obtain ⟨hal, hgd, hJ, hcomp, hMB⟩ := hnode ω hω i hiτ
    obtain ⟨hdom, hRG, -⟩ := hguard ω (k₀ + i) hgd
    have hik : k₀ + i ≤ kf := le_trans (by omega) (hτ'kf ω)
    have hA1 : sc.A (gridTime g (k₀ + i)) ≤ sc.A (gridTime g k₀) :=
      hAanti (crossing_time_mono g (Nat.le_add_right k₀ i))
    have hpow := Real.rpow_le_rpow (le_trans zero_le_one (hA1s _)) hA1
      (show (0 : ℝ) ≤ 2 * (2 + dExp) by unfold dExp; norm_num)
    exact ⟨hdom, crossing_time_mono g hik, hRG, fun a ha b hb =>
      crossing_rho_le (H0 ω) E γ C₀ (gridTime g kf) hγ _ a b (hdiam a ha b hb),
      (mul_le_mul_of_nonneg_left hpow hγ.le).trans hthr, hal, hgd, hJ, hcomp, hMB,
      hτ'no ω i hi⟩
  set span' := gridTime g kf - gridTime g k₀ + 1 / (32 * (k : ℝ)) with hspan'
  set v0 : ℝ := Cst * sc.A (gridTime g k₀) ^ (4 + 60 * dExp / k) * γ with hv0
  have hv0pos : 0 < v0 := by
    have := Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (hA1s (gridTime g k₀)))
      (4 + 60 * dExp / k)
    positivity
  set Lm : ℝ := sc.Lfun (gridTime g k₀) with hLm
  have hLpos : 0 < Lm := by
    rw [hLm, Schedule.Lfun, hsl]
    have := Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (hA1s (gridTime g k₀))) (2 + dExp)
    positivity
  set vm : ℝ := 100 * B₀ ^ 2 * Lm ^ 2 * γ with hvm
  have hvmpos : 0 < vm := by positivity
  -- `Y₀` in orientation `o`
  have hY0 : ∀ o : Bool, gridMeasure P (A ∩ ℰ ∩
      {ω | Y0Fun' (H0 ω) E γ H (gridTime g kf) B (ξ ω) o (gridTime g k₀)
        (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω 0).2 ≤ 1 / 8} ∩
      {ω | ∃ t ≤ τ' ω, 1 ≤ Y0Fun' (H0 ω) E γ H (gridTime g kf) B (ξ ω) o (gridTime g (k₀ + t))
        (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω t).2}) ≤
      ENNReal.ofReal (2 * (1 + 2 * 1 * span') * Real.exp (-1 / (512 * v0)) +
        2 * Real.exp (-Ng / 2)) * gridMeasure P A := by
    intro o
    refine hN1 l γ n Ωs P g Ng x k₀ kf z₀ _ ζ' guard' τ' A ℰ
      (fun _ q => Y0Fun' q.1.1 E γ H (gridTime g kf) B q.2 o) 1 v0 0 hγ hγ1' hN1' hl hmesh hx htr
      hx2 hk₀ hkf hspan le_rfl (by linarith) hv0pos le_rfl (Nat.cast_nonneg _) hz₀ hζm hguardm'
      (fun i s => crossing_meas_Y0 E γ H (gridTime g kf) s hγ B o) ?_ hτ'm hτ'kf hAm ?_ ?_
    · intro i ω _ hgd _
      obtain ⟨hdom, -, -⟩ := hguard ω (k₀ + i) hgd
      exact ⟨(hcaps ω (k₀ + i) (ξ ω) o (hξ0 ω) _ hgd).1,
        crossing_Y0_diff (hsym ω) E γ H (gridTime g kf) hγ hdom B (hξ0 ω) o hH0.ne'⟩
    · intro ω hω i hi
      obtain ⟨hdom, hpf, hRG, hdm, -, hal, hgd, hJ, hcomp, hMB, hnh⟩ := hcl ω hω i hi
      refine ⟨hal, hgd, ?_, ?_⟩
      · rw [zero_mul, Real.exp_zero, one_mul]
      · have hb := (hBk sc Amin hsc hsk hsl (hAmin' Am3 (le_max_of_le_right (le_max_left _ _)))
          Ac l (H0 ω) E γ (gridTime g kf) _ (G i) B (ξ ω) o (hsym ω) hγ hdom hpf hRG hJ hcomp hMB
          hBne hdm (hξ0 ω) hnh).1
        have hsv := crossing_stepVar_bounds g hγ (k₀ + i) (hΔ1 i)
        have h1 := crossing_Y0_br (hsym ω) E γ H (gridTime g kf) hγ hdom B (hξ0 ω) o hH0.ne' hb
          hsv.2.1 (hΔ0 i)
        refine h1.trans (mul_le_mul_of_nonneg_right ?_ (hΔ0 i))
        have hA1 : sc.A (gridTime g (k₀ + i)) ≤ sc.A (gridTime g k₀) :=
          hAanti (crossing_time_mono g (Nat.le_add_right k₀ i))
        have hpow := Real.rpow_le_rpow (le_trans zero_le_one (hA1s _)) hA1
          (show (0 : ℝ) ≤ 4 + 60 * dExp / k by unfold dExp; positivity)
        rw [hv0]
        gcongr
    · intro ω hω i hi
      obtain ⟨hdom, hpf, hRG, hdm, hth, -, -, hJ, hcomp, hMB, hnh⟩ := hcl ω hω.1 i hi
      have hg := hD0 sc Amin hsc hsk hsl (hAmin' Am1 (le_max_of_le_left (le_max_left _ _))) Ac l
        (H0 ω) E γ (gridTime g kf) _ (G i) B (ξ ω) o (hsym ω) hγ hdom hpf hRG hJ hcomp hMB hBne
        hdm (hξ0 ω) hnh (hth.trans (min_le_left _ _))
      have hd := crossing_Y0_drift (hsym ω) E γ H (gridTime g kf) hγ hdom B (hξ0 ω) o hH0.ne' hg
      have hX := crossing_Y0_nonneg (H0 ω) E γ H (gridTime g kf) hγ hH0 B (ξ ω) o
        (gridTime g (k₀ + i)) (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω i).2
      constructor <;> linarith
  -- the orders and the moving weights
  have hmo : ∀ m ∈ sc.orders, m = k ∨ m = 4 * k := by
    intro m hm
    rcases hord with h | h <;> rw [h] at hm
    · exact Or.inl (Finset.mem_singleton.1 hm)
    · simpa using hm
  have hdwpos : ∀ m ∈ sc.orders, ∀ s, 0 < sc.dw m s ∧ sc.dw m s ≤ max δ 1 := by
    intro m hm s
    by_cases hmk : m = k
    · subst hmk; rw [hdwk s]; exact ⟨hδ, le_max_left _ _⟩
    · obtain ⟨h1, h2⟩ := hdw01 m hm hmk s
      exact ⟨h1, h2.trans (le_max_right _ _)⟩
  have hdwstep : ∀ m ∈ sc.orders, ∀ s t, s ≤ t →
      sc.dw m t ≤ sc.dw m s * Real.exp ((t - s) / 100) := by
    intro m hm s t hst
    by_cases hmk : m = k
    · subst hmk
      rw [hdwk s, hdwk t]
      exact le_mul_of_one_le_right hδ.le (Real.one_le_exp (by linarith))
    · exact (hdwmono m hm hmk s t hst).2
  have hLle : ∀ i, sc.Lfun (gridTime g (k₀ + i)) ^ 2 ≤ Lm ^ 2 := by
    intro i
    have hA1 : sc.A (gridTime g (k₀ + i)) ≤ sc.A (gridTime g k₀) :=
      hAanti (crossing_time_mono g (Nat.le_add_right k₀ i))
    have hpow := Real.rpow_le_rpow (le_trans zero_le_one (hA1s _)) hA1
      (show (0 : ℝ) ≤ 2 + dExp by unfold dExp; norm_num)
    have h0 : 0 ≤ sc.Lfun (gridTime g (k₀ + i)) := by
      rw [Schedule.Lfun, hsl]
      have := Real.rpow_nonneg (le_trans zero_le_one (hA1s (gridTime g (k₀ + i)))) (2 + dExp)
      positivity
    refine pow_le_pow_left₀ h0 ?_ 2
    rw [hLm, Schedule.Lfun, Schedule.Lfun]
    exact mul_le_mul_of_nonneg_left hpow (by rw [hsl]; exact hl0.le)
  -- `Y_m` in orientation `o`
  have hYm : ∀ m ∈ sc.orders, ∀ o : Bool, gridMeasure P (A ∩ ℰ ∩
      {ω | YmFun' (H0 ω) E γ (gridTime g kf) (sc.dw m (gridTime g (k₀ + 0))) m B (ξ ω) o (gridTime g k₀)
        (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω 0).2 ≤ 1 / 8} ∩
      {ω | ∃ t ≤ τ' ω, 1 ≤ YmFun' (H0 ω) E γ (gridTime g kf) (sc.dw m (gridTime g (k₀ + t))) m B (ξ ω) o
        (gridTime g (k₀ + t)) (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω t).2}) ≤
      ENNReal.ofReal (2 * (1 + 2 * (m : ℝ) * span') * Real.exp (-(m : ℝ) / (512 * vm)) +
        2 * Real.exp (-Ng / 2)) * gridMeasure P A := by
    intro m hm o
    have hm1 : (1 : ℝ) ≤ m := by
      rcases hmo m hm with rfl | rfl <;> push_cast <;> linarith
    have hm4 : (m : ℝ) ≤ 4 * k := by
      rcases hmo m hm with rfl | rfl <;> push_cast <;> linarith
    have hmk : k ≤ m := by rcases hmo m hm with rfl | rfl <;> omega
    refine hN1 l γ n Ωs P g Ng x k₀ kf z₀ _ ζ' guard' τ' A ℰ
      (fun i q => YmFun' q.1.1 E γ (gridTime g kf) (sc.dw m (gridTime g (k₀ + i))) m B q.2 o) m
      vm (m / 25) hγ hγ1' hN1' hl hmesh hx htr hx2 hk₀ hkf hspan hm1 hm4 hvmpos (by positivity)
      (by linarith) hz₀ hζm hguardm'
      (fun i s => crossing_meas_Ym E γ (gridTime g kf) _ s m hγ B o) ?_ hτ'm hτ'kf hAm ?_ ?_
    · intro i ω _ hgd _
      obtain ⟨hdom, -, -⟩ := hguard ω (k₀ + i) hgd
      exact ⟨(hcaps ω (k₀ + i) (ξ ω) o (hξ0 ω) _ hgd).2 m hm _ (hdwpos m hm _).1
        (hdwpos m hm _).2,
        crossing_Ym_diff (hsym ω) E γ (gridTime g kf) _ m hγ hdom B (hξ0 ω) o⟩
    · intro ω hω i hi
      obtain ⟨hdom, hpf, hRG, hdm, -, hal, hgd, hJ, hcomp, hMB, hnh⟩ := hcl ω hω i hi
      refine ⟨hal, hgd, ?_, ?_⟩
      · have hst : gridTime g (k₀ + i) ≤ gridTime g (k₀ + i + 1) :=
          crossing_time_mono g (Nat.le_succ _)
        have := crossing_Ym_move (H0 ω) E γ (gridTime g kf) hγ
          (hdwpos m hm (gridTime g (k₀ + i))).1
          (hdwpos m hm (gridTime g (k₀ + i + 1))).1.le (hdwstep m hm _ _ hst) m B (ξ ω) o
          (gridTime g (k₀ + i + 1)) (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω (i + 1)).2
        exact this
      · have hb := ((hBk sc Amin hsc hsk hsl (hAmin' Am3 (le_max_of_le_right (le_max_left _ _)))
          Ac l (H0 ω) E γ (gridTime g kf) _ (G i) B (ξ ω) o (hsym ω) hγ hdom hpf hRG hJ hcomp hMB
          hBne hdm (hξ0 ω) hnh).2 m hm).1
        have hsv := crossing_stepVar_bounds g hγ (k₀ + i) (hΔ1 i)
        have h1 := crossing_Ym_br (hsym ω) E γ (gridTime g kf) _ m hγ hdom B (hξ0 ω) o hb hsv.2.1
          (hΔ0 i)
        refine h1.trans (mul_le_mul_of_nonneg_right ?_ (hΔ0 i))
        rw [hvm]
        have := hLle i
        gcongr
    · intro ω hω i hi
      obtain ⟨hdom, hpf, hRG, hdm, hth, -, -, hJ, hcomp, hMB, hnh⟩ := hcl ω hω.1 i hi
      have hiτ : i < τ ω := lt_of_lt_of_le hi (hτ'τ ω)
      have hη : ∀ m' ∈ sc.orders, 0 ≤ closureEta H (max m' 1) ∧
          closureEta H (max m' 1) ≤ closureEta H m' := by
        intro m' hm'
        have hm'1 : 1 ≤ m' := by rcases hmo m' hm' with rfl | rfl <;> omega
        rw [max_eq_left hm'1]
        refine ⟨?_, le_rfl⟩
        unfold closureEta
        positivity
      obtain ⟨hg, hg'⟩ := hDm sc Amin hsc hsk hsl (hAmin' Am2 (le_max_of_le_left (le_max_right _ _)))
        Ac l (H0 ω) E γ (gridTime g kf) _ (G i) B (ξ ω) o (fun m' => closureEta H (max m' 1))
        (hsym ω) hγ hdom hpf hRG hJ hcomp hMB (hEta ω hω.2 i hiτ) hη hBne hdm (hξ0 ω) hnh
        (hth.trans (min_le_right _ _)) m hm
      obtain ⟨hd, hd'⟩ := crossing_Ym_drift (hsym ω) E γ (gridTime g kf) _ m hγ hdom B (hξ0 ω) o
        hg hg'
      have hX := crossing_Ym_nonneg (H0 ω) E γ (gridTime g kf) (sc.dw m (gridTime g (k₀ + i))) m
        hγ B (ξ ω) o (gridTime g (k₀ + i)) (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω i).2
      have hm0 : (0 : ℝ) ≤ m := by positivity
      constructor
      · nlinarith
      · nlinarith
  -- the union over the ratios and the budget
  set T : ℝ := k * (1 / γ) / (204800 * B₀ ^ 2 * Lm ^ 2) with hT
  have hTe : Real.exp (-T) = Real.exp (-(k * (1 / γ)) / (204800 * B₀ ^ 2 * Lm ^ 2)) := by
    rw [hT, neg_div]
  have he0 : Real.exp (-1 / (512 * v0)) ≤ Real.exp (-T) := by
    rw [hTe, hLm, Schedule.Lfun, hsl]
    have hy0 : 0 ≤ k * Cst / (400 * B₀ ^ 2 * lamOp ^ 2) := by positivity
    have hAk : k * Cst / (400 * B₀ ^ 2 * lamOp ^ 2) ≤ sc.A (gridTime g k₀) ^ (19 / 200 : ℝ) := by
      have h4 : Am4 ≤ sc.A (gridTime g k₀) :=
        (hAmin' Am4 (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))).trans (hAge _)
      have h5 := Real.rpow_le_rpow (by rw [hAm4]; positivity) h4
        (show (0 : ℝ) ≤ 19 / 200 by norm_num)
      rwa [hAm4, ← Real.rpow_mul hy0, show (200 / 19 : ℝ) * (19 / 200) = 1 by norm_num,
        Real.rpow_one] at h5
    exact crossing_expY0 hk hCst hB₀ hl0 (hA1s _) hγ hAk
  have hem : ∀ m ∈ sc.orders, Real.exp (-(m : ℝ) / (512 * vm)) ≤ Real.exp (-T) := by
    intro m hm
    have hmk : k ≤ m := by rcases hmo m hm with rfl | rfl <;> omega
    rw [hTe]
    exact crossing_expYm hmk hB₀ hLpos hγ
  have hcov : A ∩ ℰ ∩ {ω | GoodStart sc (nodeState' H0 E γ g guard x k₀ z₀ ω 0) H
      (gridTime g k₀) (gridTime g kf) B (ξ ω) ∧ ∃ t ≤ τ ω,
        Hit sc (nodeState' H0 E γ g guard x k₀ z₀ ω t) H (gridTime g (k₀ + t))
          (gridTime g kf) B (ξ ω)} ⊆ ⋃ o : Bool,
      ((A ∩ ℰ ∩
        {ω | Y0Fun' (H0 ω) E γ H (gridTime g kf) B (ξ ω) o (gridTime g k₀)
          (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω 0).2 ≤ 1 / 8} ∩
        {ω | ∃ t ≤ τ' ω, 1 ≤ Y0Fun' (H0 ω) E γ H (gridTime g kf) B (ξ ω) o (gridTime g (k₀ + t))
          (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω t).2}) ∪ ⋃ m ∈ sc.orders,
      (A ∩ ℰ ∩
        {ω | YmFun' (H0 ω) E γ (gridTime g kf) (sc.dw m (gridTime g (k₀ + 0))) m B (ξ ω) o
          (gridTime g k₀) (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω 0).2 ≤ 1 / 8} ∩
        {ω | ∃ t ≤ τ' ω, 1 ≤ YmFun' (H0 ω) E γ (gridTime g kf) (sc.dw m (gridTime g (k₀ + t))) m B
          (ξ ω) o (gridTime g (k₀ + t)) (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω t).2})) := by
    rintro ω ⟨hAE, hgood, hex⟩
    have hhit := hτ'hit ω hex
    obtain ⟨o, ho⟩ := (crossing_hit_iff sc (H0 ω) E γ H (gridTime g kf) B (ξ ω)
      (gridTime g (k₀ + τ' ω)) (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω (τ' ω)).2).1 hhit
    have hg := crossing_good sc (H0 ω) E γ H (gridTime g kf) B (ξ ω) (gridTime g k₀)
      (frozenSeq g γ (guard (H0 ω)) x k₀ z₀ ω 0).2 hgood o
    refine Set.mem_iUnion.2 ⟨o, ?_⟩
    rcases ho with h1 | ⟨m, hm, h1⟩
    · exact Or.inl ⟨⟨hAE, hg.1⟩, τ' ω, le_rfl, h1⟩
    · refine Or.inr (Set.mem_biUnion hm ⟨⟨hAE, hg.2 m hm⟩, τ' ω, le_rfl, h1⟩)
  have hspan0 : 0 ≤ gridTime g kf - gridTime g k₀ := sub_nonneg.2 (crossing_time_mono g hk₀)
  have hspan'0 : 0 ≤ span' := by rw [hspan']; positivity
  have hc0 : 0 ≤ 2 * (1 + 2 * 1 * span') * Real.exp (-1 / (512 * v0)) +
      2 * Real.exp (-Ng / 2) := by
    have := Real.exp_pos (-1 / (512 * v0))
    have := Real.exp_pos (-Ng / 2)
    positivity
  have hcm : ∀ m : ℕ, 0 ≤ 2 * (1 + 2 * (m : ℝ) * span') * Real.exp (-(m : ℝ) / (512 * vm)) +
      2 * Real.exp (-Ng / 2) := by
    intro m
    have := Real.exp_pos (-(m : ℝ) / (512 * vm))
    have := Real.exp_pos (-Ng / 2)
    positivity
  have hU := crossing_union (gridMeasure P) _ A sc.orders _ _ _ _ hc0 hcm hcov hY0 hYm
  refine hU.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le)
  have hsub : sc.orders ⊆ {k, 4 * k} := by
    rcases hord with h | h
    · rw [h]; exact Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)
    · rw [h]
  have hb := crossing_budget k (by omega) sc.orders hsub (Ng := Ng) _ hspan0 he0 hem
  rw [← hTe]
  exact hb

end Anderson2D.Probe
