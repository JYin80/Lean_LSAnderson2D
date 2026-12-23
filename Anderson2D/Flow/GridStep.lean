module

public import Anderson2D.Grid.Frozen
public import Anderson2D.Grid.Taylor
public import Anderson2D.Grid.Freeze

/-!
# One step of the frozen process

Node times on `ℕ`; on an active step with a bounded draw, the increment of an observable minus
its linear part is of second order, and its conditional mean is `(v_k/2)ΔF` up to the one-step
Taylor error; shrinking the guard does not change the frozen sequence before its first exit.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D.Grid

noncomputable section

namespace Anderson2D.Flow

variable {n : ℕ} {Ωs : Fin (n + 1) → Type*} [∀ k, MeasurableSpace (Ωs k)]

/-- Node time on `ℕ` (the last node after `n`). -/
def gridTime (g : GridNodes n) (k : ℕ) : ℝ := g.time ⟨min k n, Nat.lt_succ_of_le (min_le_right k n)⟩

/-! ### One step of the frozen sequence -/

open scoped Classical in
omit [∀ k, MeasurableSpace (Ωs k)] in
/-- One step of the frozen process. -/
private theorem gridStep_frozen_succ {ι : Type*} [Fintype ι] (g : GridNodes n) (γ : ℝ)
    (guard : ℕ → Set (ι → ℝ)) (x : ℝ) (k₀ : ℕ) (z₀ : GridSpace ι n Ωs → ι → ℝ)
    (ω : GridSpace ι n Ωs) (m : ℕ) :
    frozenSeq g γ guard x k₀ z₀ ω (m + 1) =
      if (frozenSeq g γ guard x k₀ z₀ ω m).1 = true ∧
          (frozenSeq g γ guard x k₀ z₀ ω m).2 ∈ guard (k₀ + m) ∧
          ∀ y, |drawAt ω (k₀ + m) y| ≤ x then
        (true, (frozenSeq g γ guard x k₀ z₀ ω m).2 +
          Real.sqrt (g.stepVarN γ (k₀ + m)) • drawAt ω (k₀ + m))
      else (false, (frozenSeq g γ guard x k₀ z₀ ω m).2) :=
  rfl

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- On an active step whose draw is in the box, the value moves by `√v_k` times the draw. -/
private theorem gridStep_move {ι : Type*} [Fintype ι] (g : GridNodes n) (γ : ℝ)
    (guard : ℕ → Set (ι → ℝ)) (x : ℝ) (k₀ : ℕ) (z₀ : GridSpace ι n Ωs → ι → ℝ)
    (ω : GridSpace ι n Ωs) (m : ℕ) (hact : frozenActive g γ guard x k₀ z₀ m ω)
    (hbox : ∀ y, |drawAt ω (k₀ + m) y| ≤ x) :
    (frozenSeq g γ guard x k₀ z₀ ω (m + 1)).2 = (frozenSeq g γ guard x k₀ z₀ ω m).2 +
      Real.sqrt (g.stepVarN γ (k₀ + m)) • drawAt ω (k₀ + m) := by
  rw [gridStep_frozen_succ, ite_eq_left ⟨hact.1, hact.2, hbox⟩]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- Off the active event, or when the draw leaves the box, the value does not move. -/
private theorem gridStep_stay {ι : Type*} [Fintype ι] (g : GridNodes n) (γ : ℝ)
    (guard : ℕ → Set (ι → ℝ)) (x : ℝ) (k₀ : ℕ) (z₀ : GridSpace ι n Ωs → ι → ℝ)
    (ω : GridSpace ι n Ωs) (m : ℕ)
    (h : ¬ (frozenActive g γ guard x k₀ z₀ m ω ∧ ∀ y, |drawAt ω (k₀ + m) y| ≤ x)) :
    (frozenSeq g γ guard x k₀ z₀ ω (m + 1)).2 = (frozenSeq g γ guard x k₀ z₀ ω m).2 := by
  rw [gridStep_frozen_succ, ite_eq_right fun h' => h ⟨⟨h'.1, h'.2.1⟩, h'.2.2⟩]

/-! ### Bounds for one step -/

/-- The step variance is nonnegative at `γ ≥ 0`. -/
private theorem gridStep_stepVarN_nonneg (g : GridNodes n) {γ : ℝ} (hγ : 0 ≤ γ) (k : ℕ) :
    0 ≤ g.stepVarN γ k := by
  unfold GridNodes.stepVarN
  split_ifs with h
  · have ht := g.strictMono (Fin.castSucc_lt_succ (i := (⟨k, h⟩ : Fin n)))
    unfold GridNodes.stepVar remVar
    exact sub_nonneg.2 (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ht.le)) hγ)
  · exact le_rfl

/-- A draw in the box of half-width `x`, scaled by `√v`, has sup norm at most `√v · x`. -/
private theorem gridStep_norm_le {ι : Type*} [Fintype ι] (v : ℝ) {x : ℝ} (hx : 0 ≤ x)
    {w : ι → ℝ} (hw : ∀ y, |w y| ≤ x) : ‖Real.sqrt v • w‖ ≤ Real.sqrt v * x := by
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg v)]
  refine mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hx).2 fun y => ?_)
    (Real.sqrt_nonneg v)
  rw [Real.norm_eq_abs]
  exact hw y

/-- The segment from `b` to `b + √v • w`, with `w` in the box, stays in the closed ball of radius
`√v · x`. -/
private theorem gridStep_mem_ball {ι : Type*} [Fintype ι] (b : ι → ℝ) (v : ℝ) {x u : ℝ}
    (hx : 0 ≤ x) (hu : u ∈ Set.Icc (0 : ℝ) 1) {w : ι → ℝ} (hw : ∀ y, |w y| ≤ x) :
    b + u • (Real.sqrt v • w) ∈ Metric.closedBall b (Real.sqrt v * x) := by
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg hu.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hu.2).trans (gridStep_norm_le v hx hw)

/-- First-order Taylor remainder for a `C²` function on an open set containing the segment
`[x, x + y]`, with `‖D²f‖ ≤ K` on the segment. -/
private theorem gridStep_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (s : Set E) (hso : IsOpen s) (hf : ContDiffOn ℝ 2 f s) (K : ℝ) (x y : E)
    (hseg : ∀ u ∈ Set.Icc (0 : ℝ) 1, x + u • y ∈ s)
    (hK : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ 2 f (x + u • y)‖ ≤ K) :
    |f (x + y) - f x - fderiv ℝ f x y| ≤ K * ‖y‖ ^ 2 / 2 := by
  set g : ℝ → ℝ := fun u => f (x + u • y) with hg
  set g' : ℝ → ℝ := fun u => fderiv ℝ f (x + u • y) y with hg'
  have hline : ∀ u : ℝ, HasDerivAt (fun u : ℝ => x + u • y) y u := fun u => by
    simpa using ((hasDerivAt_id u).smul_const y).const_add x
  have hd1 : ∀ u ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' u) u := fun u hu =>
    (((hf.differentiableOn (by norm_num)).differentiableAt
      (hso.mem_nhds (hseg u hu))).hasFDerivAt).comp_hasDerivAt u (hline u)
  have hd2 : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt g' (fderiv ℝ (fderiv ℝ f) (x + u • y) y y) u := by
    intro u hu
    have h1 : DifferentiableAt ℝ (fderiv ℝ f) (x + u • y) :=
      ((hf.contDiffAt (hso.mem_nhds (hseg u hu))).fderiv_right (m := 1)
        (by norm_num)).differentiableAt (by norm_num)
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

/-- Mean value bound: on a closed ball inside `U` where `‖DF‖ ≤ K`, `|F(y) − F(b)| ≤ K r`. -/
private theorem gridStep_incr_le {ι : Type*} [Fintype ι] {F : (ι → ℝ) → ℝ} {U : Set (ι → ℝ)}
    (hU : IsOpen U) (hF : ContDiffOn ℝ 3 F U) {b y : ι → ℝ} {r K : ℝ}
    (hball : Metric.closedBall b r ⊆ U)
    (hK : ∀ z ∈ Metric.closedBall b r, ∀ i ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ i F z‖ ≤ K)
    (hy : y ∈ Metric.closedBall b r) : |F y - F b| ≤ K * r := by
  have hr : 0 ≤ r := dist_nonneg.trans (Metric.mem_closedBall.1 hy)
  have hb : b ∈ Metric.closedBall b r := Metric.mem_closedBall_self hr
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK b hb 1 (by simp))
  have hd : ∀ z ∈ Metric.closedBall b r, DifferentiableAt ℝ F z := fun z hz =>
    (hF.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds (hball hz))
  have hD : ∀ z ∈ Metric.closedBall b r, ‖fderiv ℝ F z‖ ≤ K := fun z hz => by
    rw [← norm_iteratedFDeriv_one]
    exact hK z hz 1 (by simp)
  have h := (convex_closedBall b r).norm_image_sub_le_of_norm_fderiv_le hd hD hb hy
  rw [Real.norm_eq_abs, ← dist_eq_norm] at h
  exact h.trans (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.1 hy) hK0)

/-- The one-step Taylor error is nonnegative. -/
private theorem gridStep_taylorErr_nonneg (d : ℕ) {v x : ℝ} (hv : 0 ≤ v) (hx : 0 ≤ x) :
    0 ≤ taylorErr d v x := by
  unfold taylorErr gaussTail
  have h1 := Real.rpow_nonneg hv (3 / 2)
  have h2 := Real.rpow_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) (3 / 2)
  positivity

/-! ### The pathwise step -/

/-- On an active step whose draw is at most `x`, the increment minus
its linear part is at most `K v_k x²/2`. -/
theorem resp_step_pathwise {ι : Type*} [Fintype ι] (g : GridNodes n) {γ : ℝ} (hγ : 0 ≤ γ)
    (guard : ℕ → Set (ι → ℝ)) {x K : ℝ} (hx : 0 ≤ x) (k₀ : ℕ)
    (z₀ : GridSpace ι n Ωs → ι → ℝ) (F : ℕ → (ι → ℝ) → ℝ) (U : ℕ → Set (ι → ℝ))
    (hU : ∀ k, IsOpen (U k)) (hF : ∀ k, ContDiffOn ℝ 2 (F k) (U k)) (j : ℕ)
    (hball : ∀ z ∈ guard (k₀ + j),
      Metric.closedBall z (Real.sqrt (g.stepVarN γ (k₀ + j)) * x) ⊆ U (k₀ + j + 1))
    (hK : ∀ z ∈ guard (k₀ + j),
      ∀ z' ∈ Metric.closedBall z (Real.sqrt (g.stepVarN γ (k₀ + j)) * x),
        ‖iteratedFDeriv ℝ 2 (F (k₀ + j + 1)) z'‖ ≤ K)
    (ω : GridSpace ι n Ωs) (hact : frozenActive g γ guard x k₀ z₀ j ω)
    (hdraw : ∀ y, |drawAt ω (k₀ + j) y| ≤ x) :
    |F (k₀ + j + 1) (frozenSeq g γ guard x k₀ z₀ ω (j + 1)).2 -
        F (k₀ + j + 1) (frozenSeq g γ guard x k₀ z₀ ω j).2 -
        Real.sqrt (g.stepVarN γ (k₀ + j)) *
          fderiv ℝ (F (k₀ + j + 1)) (frozenSeq g γ guard x k₀ z₀ ω j).2 (drawAt ω (k₀ + j))| ≤
      K * g.stepVarN γ (k₀ + j) * x ^ 2 / 2 := by
  have hv : 0 ≤ g.stepVarN γ (k₀ + j) := gridStep_stepVarN_nonneg g hγ _
  have hZg : (frozenSeq g γ guard x k₀ z₀ ω j).2 ∈ guard (k₀ + j) := hact.2
  rw [gridStep_move g γ guard x k₀ z₀ ω j hact hdraw, ← smul_eq_mul, ← map_smul]
  set Z := (frozenSeq g γ guard x k₀ z₀ ω j).2
  set v := g.stepVarN γ (k₀ + j)
  have hnorm : ‖Real.sqrt v • drawAt ω (k₀ + j)‖ ≤ Real.sqrt v * x :=
    gridStep_norm_le v hx hdraw
  have hseg : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      Z + u • (Real.sqrt v • drawAt ω (k₀ + j)) ∈ Metric.closedBall Z (Real.sqrt v * x) :=
    fun u hu => gridStep_mem_ball Z v hx hu hdraw
  have hK0 : 0 ≤ K := (norm_nonneg _).trans
    (hK Z hZg Z (Metric.mem_closedBall_self (mul_nonneg (Real.sqrt_nonneg v) hx)))
  refine (gridStep_segment (F (k₀ + j + 1)) (U (k₀ + j + 1)) (hU _) (hF _) K Z
    (Real.sqrt v • drawAt ω (k₀ + j)) (fun u hu => hball Z hZg (hseg u hu))
    (fun u hu => hK Z hZg _ (hseg u hu))).trans ?_
  have h2 : ‖Real.sqrt v • drawAt ω (k₀ + j)‖ ^ 2 ≤ v * x ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt hv]
  linarith [mul_le_mul_of_nonneg_left h2 hK0]

/-! ### The conditional step -/

open scoped Classical in
/-- Conditioning on the past at node `k`: for a past-measurable base point `Z` and a past event
`A` on which the ball conditions hold at `Z`, the conditional mean of the frozen increment `D`
is `(v/2) ΔF(Z)` on `A` up to `K · taylorErr(|ι|, v, x)`. -/
private theorem gridStep_cond {ι : Type*} [Fintype ι] (P : ∀ k, Measure (Ωs k))
    [∀ k, IsProbabilityMeasure (P k)] (k : Fin n) (Z : GridSpace ι n Ωs → ι → ℝ)
    (hZ : Measurable[gridPast k] Z) (A : Set (GridSpace ι n Ωs)) (hA : MeasurableSet[gridPast k] A)
    {F : (ι → ℝ) → ℝ} (hFm : Measurable F) {U : Set (ι → ℝ)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 3 F U) {v x K : ℝ} (hv : 0 ≤ v) (hx : 1 ≤ x) (hK0 : 0 ≤ K)
    (hball : ∀ ω ∈ A, Metric.closedBall (Z ω) (Real.sqrt v * x) ⊆ U)
    (hK : ∀ ω ∈ A, ∀ z ∈ Metric.closedBall (Z ω) (Real.sqrt v * x), ∀ i ∈ Finset.Icc 1 3,
      ‖iteratedFDeriv ℝ i F z‖ ≤ K)
    (D : GridSpace ι n Ωs → ℝ)
    (hD : ∀ ω, D ω = A.indicator (fun _ => (1 : ℝ)) ω *
      ((if ω.2.1 k ∈ gaussFreezeSet x then F (Z ω + Real.sqrt v • ω.2.1 k) else F (Z ω)) -
        F (Z ω))) :
    ∀ᵐ ω ∂gridMeasure P, ω ∈ A →
      |(gridMeasure P)[D | gridPast k] ω - v / 2 * laplacianAt F (Z ω)| ≤
        K * taylorErr (Fintype.card ι) v x := by
  have : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := ι) P) := by unfold gridMeasure; infer_instance
  have hx0 : 0 ≤ x := by linarith
  set f : ℝ × (ι → ℝ) → (ι → ℝ) → ℝ := fun p w => p.1 *
    ((if w ∈ gaussFreezeSet x then F (p.2 + Real.sqrt v • w) else F p.2) - F p.2) with hfdef
  set Y : GridSpace ι n Ωs → ℝ × (ι → ℝ) :=
    fun ω => (A.indicator (fun _ => (1 : ℝ)) ω, Z ω) with hYdef
  have hDf : D = fun ω => f (Y ω) (ω.2.1 k) := funext hD
  have hY : Measurable[gridPast k] Y := by
    let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast k
    exact (measurable_const.indicator hA).prodMk hZ
  have hfreeze : MeasurableSet (gaussFreezeSet (ι := ι) x) := by
    have e : gaussFreezeSet (ι := ι) x = ⋂ y, {w | |w y| ≤ x} := by
      ext w
      simp [gaussFreezeSet]
    rw [e]
    exact MeasurableSet.iInter fun y =>
      measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply y)) measurable_const
  have hf : Measurable (Function.uncurry f) := by
    have h1 : Measurable fun q : (ℝ × (ι → ℝ)) × (ι → ℝ) =>
        F (q.1.2 + Real.sqrt v • q.2) := hFm.comp (by fun_prop)
    have h2 : Measurable fun q : (ℝ × (ι → ℝ)) × (ι → ℝ) => F q.1.2 := hFm.comp (by fun_prop)
    have h3 : Measurable fun q : (ℝ × (ι → ℝ)) × (ι → ℝ) =>
        if q.2 ∈ gaussFreezeSet x then F (q.1.2 + Real.sqrt v • q.2) else F q.1.2 :=
      Measurable.ite (hfreeze.preimage measurable_snd) h1 h2
    exact (measurable_fst.comp measurable_fst).mul (h3.sub h2)
  -- on `A` the one-step increment is bounded by `K √v x`, at every draw
  have hstep : ∀ ω ∈ A, ∀ w : ι → ℝ,
      |(if w ∈ gaussFreezeSet x then F (Z ω + Real.sqrt v • w) else F (Z ω)) - F (Z ω)| ≤
        K * (Real.sqrt v * x) := by
    intro ω hω w
    split_ifs with hw
    · have hmem := gridStep_mem_ball (Z ω) v hx0 (Set.right_mem_Icc.2 zero_le_one) hw
      rw [one_smul] at hmem
      exact gridStep_incr_le hU hF (hball ω hω) (hK ω hω) hmem
    · rw [sub_self, abs_zero]
      exact mul_nonneg hK0 (mul_nonneg (Real.sqrt_nonneg v) hx0)
  have hint : Integrable (fun ω => f (Y ω) (ω.2.1 k)) (gridMeasure P) := by
    have hG : Measurable fun ω : GridSpace ι n Ωs => ω.2.1 k :=
      (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)
    refine Integrable.of_bound
      (hf.comp ((hY.mono (gridPast_le _) le_rfl).prodMk hG)).aestronglyMeasurable
      (K * (Real.sqrt v * x)) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs]
    by_cases hω : ω ∈ A
    · simp only [hfdef, hYdef, Set.indicator_of_mem hω, one_mul]
      exact hstep ω hω _
    · simp only [hfdef, hYdef, Set.indicator_of_notMem hω, zero_mul, abs_zero]
      exact mul_nonneg hK0 (mul_nonneg (Real.sqrt_nonneg v) hx0)
  have hce := grid_freeze P k Y hY f hf hint
  rw [hDf]
  filter_upwards [hce] with ω hω hmem
  rw [hω]
  have hYω : ∀ w, f (Y ω) w =
      (if w ∈ gaussFreezeSet x then F (Z ω + Real.sqrt v • w) else F (Z ω)) - F (Z ω) := fun w => by
    simp only [hfdef, hYdef, Set.indicator_of_mem hmem, one_mul]
  have hint2 : Integrable
      (fun w => if w ∈ gaussFreezeSet x then F (Z ω + Real.sqrt v • w) else F (Z ω))
      (stdGauss ι) := by
    refine Integrable.of_bound (Measurable.ite hfreeze (hFm.comp (by fun_prop))
      measurable_const).aestronglyMeasurable (K * (Real.sqrt v * x) + |F (Z ω)|)
      (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs]
    exact (sub_le_iff_le_add.1 (abs_sub_abs_le_abs_sub _ _)).trans
      (add_le_add (hstep ω hmem w) le_rfl)
  rw [integral_congr_ae (ae_of_all _ hYω), integral_sub hint2 (integrable_const _), integral_const,
    probReal_univ, one_smul]
  exact gaussStep_taylor hU hF (Z ω) hv hx (hball ω hmem) (hK ω hmem)

/-- On an active step the conditional mean of the increment is
`(v_k/2)ΔF_{k+1}(Z_j)` up to `K · taylorErr(|ι|, v_k, x)` (`gaussStep_taylor` with
`grid_freeze`). -/
theorem resp_step_condMean {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ∀ k, Measure (Ωs k))
    [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ)
    (guard : ℕ → Set (ι → ℝ)) (hguard : ∀ k, MeasurableSet (guard k)) {x K : ℝ} (hx : 1 ≤ x)
    (hK0 : 0 ≤ K) (k₀ : ℕ) (z₀ : GridSpace ι n Ωs → ι → ℝ) (hz₀ : Measurable[gridPast k₀] z₀)
    (F : ℕ → (ι → ℝ) → ℝ) (hFm : ∀ k, Measurable (F k)) (U : ℕ → Set (ι → ℝ))
    (hU : ∀ k, IsOpen (U k)) (hF : ∀ k, ContDiffOn ℝ 3 (F k) (U k)) (j : ℕ)
    (hball : ∀ z ∈ guard (k₀ + j),
      Metric.closedBall z (Real.sqrt (g.stepVarN γ (k₀ + j)) * x) ⊆ U (k₀ + j + 1))
    (hK : ∀ z ∈ guard (k₀ + j),
      ∀ z' ∈ Metric.closedBall z (Real.sqrt (g.stepVarN γ (k₀ + j)) * x), ∀ i ∈ Finset.Icc 1 3,
        ‖iteratedFDeriv ℝ i (F (k₀ + j + 1)) z'‖ ≤ K) :
    ∀ᵐ ω ∂gridMeasure P, frozenActive g γ guard x k₀ z₀ j ω →
      |(gridMeasure P)[fun ω' => F (k₀ + j + 1) (frozenSeq g γ guard x k₀ z₀ ω' (j + 1)).2 -
          F (k₀ + j + 1) (frozenSeq g γ guard x k₀ z₀ ω' j).2 | gridPast (k₀ + j)] ω -
        g.stepVarN γ (k₀ + j) / 2 *
          laplacianAt (F (k₀ + j + 1)) (frozenSeq g γ guard x k₀ z₀ ω j).2| ≤
      K * taylorErr (Fintype.card ι) (g.stepVarN γ (k₀ + j)) x := by
  classical
  have hx0 : 0 ≤ x := by linarith
  have hv : 0 ≤ g.stepVarN γ (k₀ + j) := gridStep_stepVarN_nonneg g hγ.le _
  by_cases h : k₀ + j < n
  · obtain ⟨hZ, hA⟩ := frozenSeq_adapted g γ guard hguard x k₀ z₀ hz₀ j
    refine gridStep_cond P ⟨k₀ + j, h⟩ (fun ω => (frozenSeq g γ guard x k₀ z₀ ω j).2) hZ
      {ω | frozenActive g γ guard x k₀ z₀ j ω} hA (hFm _) (hU _) (hF _) hv hx hK0
      (fun ω hω => hball _ hω.2) (fun ω hω => hK _ hω.2) _ fun ω => ?_
    have hd : drawAt ω (k₀ + j) = ω.2.1 ⟨k₀ + j, h⟩ := dite_eq_left h
    by_cases hact : frozenActive g γ guard x k₀ z₀ j ω
    · rw [Set.indicator_of_mem (show ω ∈ {ω | frozenActive g γ guard x k₀ z₀ j ω} from hact),
        one_mul]
      by_cases hbox : ∀ y, |drawAt ω (k₀ + j) y| ≤ x
      · rw [gridStep_move g γ guard x k₀ z₀ ω j hact hbox, ite_eq_left, hd]
        exact hd ▸ hbox
      · rw [gridStep_stay g γ guard x k₀ z₀ ω j fun h' => hbox h'.2, ite_eq_right]
        exact hd ▸ hbox
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | frozenActive g γ guard x k₀ z₀ j ω} from hact),
        zero_mul, gridStep_stay g γ guard x k₀ z₀ ω j fun h' => hact h'.1, sub_self]
  · have hv0 : g.stepVarN γ (k₀ + j) = 0 := by rw [GridNodes.stepVarN, dite_eq_right h]
    have hinc : (fun ω' => F (k₀ + j + 1) (frozenSeq g γ guard x k₀ z₀ ω' (j + 1)).2 -
        F (k₀ + j + 1) (frozenSeq g γ guard x k₀ z₀ ω' j).2) = 0 := by
      funext ω'
      have hstay : (frozenSeq g γ guard x k₀ z₀ ω' (j + 1)).2 =
          (frozenSeq g γ guard x k₀ z₀ ω' j).2 := by
        by_cases hm : frozenActive g γ guard x k₀ z₀ j ω' ∧ ∀ y, |drawAt ω' (k₀ + j) y| ≤ x
        · rw [gridStep_move g γ guard x k₀ z₀ ω' j hm.1 hm.2, hv0, Real.sqrt_zero, zero_smul,
            add_zero]
        · exact gridStep_stay g γ guard x k₀ z₀ ω' j hm
      rw [hstay, sub_self, Pi.zero_apply]
    refine Filter.Eventually.of_forall fun ω _ => ?_
    rw [hinc, condExp_zero, Pi.zero_apply, hv0, zero_div, zero_mul, sub_self, abs_zero]
    exact mul_nonneg hK0 (gridStep_taylorErr_nonneg _ le_rfl hx0)

/-! ### Guard monotonicity -/

/-- A smaller guard gives the same frozen sequence up to its first exit. -/
theorem frozenSeq_guard_mono {ι : Type*} [Fintype ι] (g : GridNodes n) (γ : ℝ)
    (guard guard' : ℕ → Set (ι → ℝ)) (hsub : ∀ k, guard' k ⊆ guard k) (x : ℝ) (k₀ : ℕ)
    (z₀ : GridSpace ι n Ωs → ι → ℝ) (ω : GridSpace ι n Ωs) (m : ℕ)
    (hin : ∀ t < m, (frozenSeq g γ guard' x k₀ z₀ ω t).2 ∈ guard' (k₀ + t)) :
    frozenSeq g γ guard' x k₀ z₀ ω m = frozenSeq g γ guard x k₀ z₀ ω m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have heq := ih fun t ht => hin t (Nat.lt_succ_of_lt ht)
    have hmem := hin m (Nat.lt_succ_self m)
    rw [gridStep_frozen_succ, gridStep_frozen_succ, ← heq]
    simp only [hmem, hsub _ hmem, true_and]

end Anderson2D.Flow
