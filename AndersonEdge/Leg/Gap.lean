module

public import AndersonEdge.Leg.Record
public import Anderson2D.Flow.BaseGapMaximal
public import AndersonEdge.Leg.Bracket
public import AndersonEdge.Leg.TraceMax

/-!
# The analytic gap

(15.7) [eq:analytic-short]: the bound of `‖Q_s‖` along the interval, and the deterministic
consequences for the stop and for one interval of fixed length.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Warm

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l] {n : ℕ}

/-! ### Measurability of a family of inequalities -/

/-- A condition `f a x ≤ g a x` for all `x` in a separable space, measurable in `a` and
continuous in `x`, cuts out a measurable set. -/
private theorem gap_forall_measurable {α X : Type*} [MeasurableSpace α] [TopologicalSpace X]
    [TopologicalSpace.SeparableSpace X] (f g : α → X → ℝ) (hf : ∀ x, Measurable fun a => f a x)
    (hg : ∀ x, Measurable fun a => g a x) (hfc : ∀ a, Continuous (f a))
    (hgc : ∀ a, Continuous (g a)) : MeasurableSet {a | ∀ x, f a x ≤ g a x} := by
  obtain ⟨S, hS, hd⟩ := TopologicalSpace.exists_countable_dense X
  have e : {a | ∀ x, f a x ≤ g a x} = ⋂ x ∈ S, {a | f a x ≤ g a x} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun h x _ => h x, fun h x => ?_⟩
    have hC : IsClosed {x | f a x ≤ g a x} := isClosed_le (hfc a) (hgc a)
    have hsub : closure S ⊆ {x | f a x ≤ g a x} := closure_minimal (fun x hx => h x hx) hC
    rw [hd.closure_eq] at hsub
    exact hsub (Set.mem_univ x)
  rw [e]
  exact MeasurableSet.biInter hS fun x _ => measurableSet_le (hf x) (hg x)

/-! ### Node times and step variances -/

/-- Node times are nonnegative. -/
private theorem gap_time_nonneg (g : GridNodes n) (k : ℕ) : 0 ≤ gridTime g k := by
  have h := bgm_time_mono g (Nat.zero_le k)
  have h0 : gridTime g 0 = 0 := by
    unfold gridTime
    simpa using g.time_zero
  linarith

/-- The step variance is the drop of `β = γ e^{−s}` over the step, on all of `ℕ`. -/
private theorem gap_stepVar_eq (g : GridNodes n) (γ : ℝ) (k : ℕ) :
    g.stepVarN γ k = remVar γ (gridTime g k) - remVar γ (gridTime g (k + 1)) := by
  unfold GridNodes.stepVarN
  split_ifs with h
  · unfold GridNodes.stepVar gridTime
    congr 3
    · ext
      simp [min_eq_left h.le]
    · ext
      simp [min_eq_left (Nat.succ_le_of_lt h)]
  · have h1 : gridTime g k = gridTime g (k + 1) := by
      unfold gridTime
      congr 2
      omega
    rw [h1, sub_self]

/-- `Σ_{k ∈ [a, b)} v_k ≤ γ`. -/
private theorem gap_sum_stepVar (g : GridNodes n) {γ : ℝ} (hγ : 0 ≤ γ) {a b : ℕ}
    (hab : a ≤ b) : ∑ k ∈ Finset.Ico a b, g.stepVarN γ k ≤ γ := by
  have e : ∑ k ∈ Finset.Ico a b, g.stepVarN γ k =
      (-remVar γ (gridTime g b)) - (-remVar γ (gridTime g a)) := by
    rw [← Finset.sum_Ico_sub (fun k => -remVar γ (gridTime g k)) hab]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [gap_stepVar_eq]
    ring
  rw [e]
  have h1 : 0 ≤ remVar γ (gridTime g b) := mul_nonneg hγ (Real.exp_pos _).le
  have h2 : remVar γ (gridTime g a) ≤ γ := by
    unfold remVar
    have := Real.exp_le_one_iff.2 (neg_nonpos.2 (gap_time_nonneg g a))
    nlinarith
  linarith

/-- `v_k / β_{k+1} ≤ 3 (s_{k+1} − s_k)` for steps of length at most `1/2`. -/
private theorem gap_stepVar_div (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ) (k : ℕ)
    (h1 : gridTime g (k + 1) - gridTime g k ≤ 1 / 2) :
    g.stepVarN γ k / remVar γ (gridTime g (k + 1)) ≤ 3 * (gridTime g (k + 1) - gridTime g k) := by
  have hβ : 0 < remVar γ (gridTime g (k + 1)) := mul_pos hγ (Real.exp_pos _)
  rw [div_le_iff₀ hβ, gap_stepVar_eq]
  set s := gridTime g k
  set s' := gridTime g (k + 1)
  have hmono : s ≤ s' := bgm_time_mono g (Nat.le_succ k)
  unfold remVar
  have he : Real.exp (-s) = Real.exp (-s') * Real.exp (s' - s) := by
    rw [← Real.exp_add]; ring_nf
  rw [he]
  have h2 : Real.exp (s' - s) ≤ 1 + (s' - s) * Real.exp (s' - s) := by
    have := Real.add_one_le_exp (-(s' - s))
    have h3 : Real.exp (-(s' - s)) * Real.exp (s' - s) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (s' - s)]
  have h4 : Real.exp (s' - s) ≤ 3 := by
    have h5 := Real.add_one_le_exp (-(s' - s))
    have h3 : Real.exp (-(s' - s)) * Real.exp (s' - s) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (s' - s)]
  have h6 : 0 < γ * Real.exp (-s') := mul_pos hγ (Real.exp_pos _)
  have h7 : (s' - s) * Real.exp (s' - s) ≤ (s' - s) * 3 :=
    mul_le_mul_of_nonneg_left h4 (by linarith)
  nlinarith

/-! ### The frozen process and the box indicator -/

section Frozen

variable {ι : Type} [Fintype ι] {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

open scoped Classical in
omit [∀ k, MeasurableSpace (Ωs k)] in
/-- One step of the frozen process. -/
private theorem gap_succ (g : GridNodes n) (γ : ℝ) (G : ℕ → Set (ι → ℝ)) (x : ℝ) (k₀ : ℕ)
    (z₀ : GridSpace ι n Ωs → ι → ℝ) (ω : GridSpace ι n Ωs) (m : ℕ) :
    frozenSeq g γ G x k₀ z₀ ω (m + 1) =
      if (frozenSeq g γ G x k₀ z₀ ω m).1 = true ∧
          (frozenSeq g γ G x k₀ z₀ ω m).2 ∈ G (k₀ + m) ∧
          ∀ y, |drawAt ω (k₀ + m) y| ≤ x then
        (true, (frozenSeq g γ G x k₀ z₀ ω m).2 +
          Real.sqrt (g.stepVarN γ (k₀ + m)) • drawAt ω (k₀ + m))
      else (false, (frozenSeq g γ G x k₀ z₀ ω m).2) :=
  rfl

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- An active step with a bounded draw moves the frozen process. -/
private theorem gap_move (g : GridNodes n) (γ : ℝ) (G : ℕ → Set (ι → ℝ)) (x : ℝ) (k₀ : ℕ)
    (z₀ : GridSpace ι n Ωs → ι → ℝ) (ω : GridSpace ι n Ωs) (m : ℕ)
    (hact : frozenActive g γ G x k₀ z₀ m ω) (hbox : ∀ y, |drawAt ω (k₀ + m) y| ≤ x) :
    frozenSeq g γ G x k₀ z₀ ω (m + 1) = (true, (frozenSeq g γ G x k₀ z₀ ω m).2 +
      Real.sqrt (g.stepVarN γ (k₀ + m)) • drawAt ω (k₀ + m)) := by
  rw [gap_succ, ite_eq_left ⟨hact.1, hact.2, hbox⟩]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- Otherwise the frozen process stays and dies. -/
private theorem gap_stay (g : GridNodes n) (γ : ℝ) (G : ℕ → Set (ι → ℝ)) (x : ℝ) (k₀ : ℕ)
    (z₀ : GridSpace ι n Ωs → ι → ℝ) (ω : GridSpace ι n Ωs) (m : ℕ)
    (h : ¬(frozenActive g γ G x k₀ z₀ m ω ∧ ∀ y, |drawAt ω (k₀ + m) y| ≤ x)) :
    frozenSeq g γ G x k₀ z₀ ω (m + 1) = (false, (frozenSeq g γ G x k₀ z₀ ω m).2) := by
  rw [gap_succ, ite_eq_right fun h' => h ⟨⟨h'.1, h'.2.1⟩, h'.2.2⟩]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- Alive at `j`: every earlier step was active with a bounded draw. -/
private theorem gap_alive (g : GridNodes n) (γ : ℝ) (G : ℕ → Set (ι → ℝ)) (x : ℝ) (k₀ : ℕ)
    (z₀ : GridSpace ι n Ωs → ι → ℝ) (ω : GridSpace ι n Ωs) (j : ℕ)
    (h : (frozenSeq g γ G x k₀ z₀ ω j).1 = true) :
    ∀ t < j, frozenActive g γ G x k₀ z₀ t ω ∧ ∀ y, |drawAt ω (k₀ + t) y| ≤ x := by
  induction j with
  | zero => intro t ht; omega
  | succ j ih =>
    have hj : frozenActive g γ G x k₀ z₀ j ω ∧ ∀ y, |drawAt ω (k₀ + j) y| ≤ x := by
      by_contra hc
      rw [gap_stay g γ G x k₀ z₀ ω j hc] at h
      exact Bool.false_ne_true h
    intro t ht
    rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht | ht
    · exact ih hj.1.1 t ht
    · exact ht ▸ hj

omit [Fintype ι] in
/-- The draw of step `k` is measurable for the past at node `k + 1`. -/
private theorem gap_drawAt_meas (k : ℕ) :
    Measurable[gridPast (k + 1)] (fun ω : GridSpace ι n Ωs => drawAt ω k) := by
  let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast (k + 1)
  by_cases h : k < n
  · simp only [drawAt, dite_eq_left h]
    exact Measurable.of_comap_le
      (le_sup_of_le_right (le_iSup₂_of_le (⟨k, h⟩ : Fin n) (Nat.lt_succ_self k) le_rfl))
  · simp only [drawAt, dite_eq_right h]
    exact measurable_const

/-- The box indicator is Borel. -/
private theorem gap_boxInd_meas (x : ℝ) : Measurable (boxInd (ι := ι) x) := by
  have hS : MeasurableSet {w : ι → ℝ | ∀ y, |w y| ≤ x} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun y =>
      measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply y)) measurable_const
  unfold boxInd
  exact Measurable.ite hS measurable_const measurable_const

/-- A box-truncated coordinate of a standard Gaussian vector has mean `0`. -/
private theorem gap_integral_boxInd (x : ℝ) (y : ι) :
    ∫ w, boxInd x w * w y ∂stdGauss ι = 0 := by
  have hneg : MeasurePreserving (fun w : ι → ℝ => -w) (stdGauss ι) (stdGauss ι) := by
    have h1 : MeasurePreserving (fun t : ℝ => -t) (gaussianReal 0 1) (gaussianReal 0 1) :=
      ⟨measurable_neg, by rw [gaussianReal_map_neg, neg_zero]⟩
    exact measurePreserving_pi _ _ fun _ => h1
  have hemb : MeasurableEmbedding (fun w : ι → ℝ => -w) :=
    (MeasurableEquiv.neg (ι → ℝ)).measurableEmbedding
  have h := hneg.integral_comp hemb (fun w => boxInd x w * w y)
  have hb : ∀ w : ι → ℝ, boxInd x (-w) = boxInd x w := fun w => by simp [boxInd, abs_neg]
  simp only [hb, Pi.neg_apply, mul_neg, integral_neg] at h
  linarith

/-- A linear functional of a box-truncated Gaussian step has mean `0` given the past. -/
private theorem gap_lin_condExp (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (k : ℕ) (x c Kb : ℝ) (A : GridSpace ι n Ωs → ι → ℝ) (hA : Measurable[gridPast k] A)
    (hAb : ∀ ω y, |A ω y| ≤ Kb) :
    (gridMeasure P)[fun ω => boxInd x (drawAt ω k) * c * ∑ y, A ω y * drawAt ω k y |
      gridPast k] =ᵐ[gridMeasure P] 0 := by
  have : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := ι) P) := by unfold gridMeasure; infer_instance
  by_cases h : k < n
  · set f : (ι → ℝ) → (ι → ℝ) → ℝ := fun a w => boxInd x w * c * ∑ y, a y * w y with hf
    have hd : ∀ ω : GridSpace ι n Ωs, drawAt ω k = ω.2.1 ⟨k, h⟩ := fun ω => dite_eq_left h
    have hfm : Measurable (Function.uncurry f) := by
      refine (((gap_boxInd_meas x).comp measurable_snd).mul_const c).mul ?_
      exact Finset.measurable_sum _ fun y _ =>
        ((measurable_pi_apply y).comp measurable_fst).mul
          ((measurable_pi_apply y).comp measurable_snd)
    have hG : Measurable fun ω : GridSpace ι n Ωs => ω.2.1 ⟨k, h⟩ :=
      (measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)
    have hbd : ∀ ω, |f (A ω) (ω.2.1 ⟨k, h⟩)| ≤ |c| * ∑ y : ι, Kb * max x 0 := fun ω => by
      simp only [hf, boxInd]
      split_ifs with hb
      · rw [one_mul, abs_mul]
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun y _ => ?_)) (abs_nonneg _)
        rw [abs_mul]
        exact mul_le_mul (hAb ω y) ((hb y).trans (le_max_left _ _)) (abs_nonneg _)
          ((abs_nonneg _).trans (hAb ω y))
      · rw [zero_mul, zero_mul, abs_zero]
        refine mul_nonneg (abs_nonneg _)
          (Finset.sum_nonneg fun y _ => mul_nonneg ?_ (le_max_right _ _))
        exact (abs_nonneg _).trans (hAb ω y)
    have hint : Integrable (fun ω => f (A ω) (ω.2.1 ⟨k, h⟩)) (gridMeasure P) :=
      Integrable.of_bound
        (hfm.comp ((hA.mono (gridPast_le _) le_rfl).prodMk hG)).aestronglyMeasurable
        _ (ae_of_all _ fun ω => (Real.norm_eq_abs _).le.trans (hbd ω))
    have hce := grid_freeze P ⟨k, h⟩ A hA f hfm hint
    have e : (fun ω => boxInd x (drawAt ω k) * c * ∑ y, A ω y * drawAt ω k y) =
        fun ω => f (A ω) (ω.2.1 ⟨k, h⟩) := funext fun ω => by simp only [hf, hd]
    rw [e]
    refine hce.trans (ae_of_all _ fun ω => ?_)
    simp only [hf, Pi.zero_apply]
    have hint2 : ∀ y, Integrable (fun w : ι → ℝ => boxInd x w * w y) (stdGauss ι) := fun y => by
      refine Integrable.of_bound
        ((gap_boxInd_meas x).mul (measurable_pi_apply y)).aestronglyMeasurable
        (max x 0) (ae_of_all _ fun w => ?_)
      rw [Real.norm_eq_abs]
      unfold boxInd
      split_ifs with hb
      · rw [one_mul]; exact (hb y).trans (le_max_left _ _)
      · simp
    have e2 : (fun w : ι → ℝ => boxInd x w * c * ∑ y, A ω y * w y) =
        fun w => ∑ y, (c * A ω y) * (boxInd x w * w y) := funext fun w => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [e2, integral_finsetSum _ fun y _ => (hint2 y).const_mul _]
    exact Finset.sum_eq_zero fun y _ => by
      rw [integral_const_mul, gap_integral_boxInd, mul_zero]
  · have e : (fun ω : GridSpace ι n Ωs => boxInd x (drawAt ω k) * c * ∑ y, A ω y * drawAt ω k y) =
        fun ω => boxInd x (drawAt ω k) * c * 0 := funext fun ω => by
      simp [drawAt, dite_eq_right h]
    rw [e]
    simp only [mul_zero]
    rw [show (fun _ : GridSpace ι n Ωs => (0 : ℝ)) = 0 from rfl, condExp_zero]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- An active step with a bounded draw moves the value of the frozen process. -/
private theorem gap_move2 (g : GridNodes n) (γ : ℝ) (G : ℕ → Set (ι → ℝ)) (x : ℝ) (k₀ : ℕ)
    (z₀ : GridSpace ι n Ωs → ι → ℝ) (ω : GridSpace ι n Ωs) (m : ℕ)
    (hact : frozenActive g γ G x k₀ z₀ m ω) (hbox : ∀ y, |drawAt ω (k₀ + m) y| ≤ x) :
    (frozenSeq g γ G x k₀ z₀ ω (m + 1)).2 = (frozenSeq g γ G x k₀ z₀ ω m).2 +
      Real.sqrt (g.stepVarN γ (k₀ + m)) • drawAt ω (k₀ + m) := by
  rw [gap_move g γ G x k₀ z₀ ω m hact hbox]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- Otherwise the value of the frozen process stays. -/
private theorem gap_stay2 (g : GridNodes n) (γ : ℝ) (G : ℕ → Set (ι → ℝ)) (x : ℝ) (k₀ : ℕ)
    (z₀ : GridSpace ι n Ωs → ι → ℝ) (ω : GridSpace ι n Ωs) (m : ℕ)
    (h : ¬(frozenActive g γ G x k₀ z₀ m ω ∧ ∀ y, |drawAt ω (k₀ + m) y| ≤ x)) :
    (frozenSeq g γ G x k₀ z₀ ω (m + 1)).2 = (frozenSeq g γ G x k₀ z₀ ω m).2 := by
  rw [gap_stay g γ G x k₀ z₀ ω m h]

/-- A draw in the box of half-width `x`, scaled by `√v`, has sup norm at most `√v · x`. -/
private theorem gap_norm_le (v : ℝ) {x : ℝ} (hx : 0 ≤ x) {w : ι → ℝ} (hw : ∀ y, |w y| ≤ x) :
    ‖Real.sqrt v • w‖ ≤ Real.sqrt v * x := by
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg v)]
  refine mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hx).2 fun y => ?_)
    (Real.sqrt_nonneg v)
  rw [Real.norm_eq_abs]
  exact hw y

/-- The segment from `b` to `b + √v • w`, with `w` in the box, stays in the closed ball of radius
`√v · x`. -/
private theorem gap_mem_ball (b : ι → ℝ) (v : ℝ) {x u : ℝ} (hx : 0 ≤ x)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) {w : ι → ℝ} (hw : ∀ y, |w y| ≤ x) :
    b + u • (Real.sqrt v • w) ∈ Metric.closedBall b (Real.sqrt v * x) := by
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg hu.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hu.2).trans (gap_norm_le v hx hw)

/-- Mean value bound: on a closed ball inside `U` where `‖DF‖ ≤ K`, `|F(y) − F(b)| ≤ K r`. -/
private theorem gap_incr_le {F : (ι → ℝ) → ℝ} {U : Set (ι → ℝ)}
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

/-- A function `F(θ, Z)` that is Borel jointly, at measurable `θ` and `Z`, is measurable. -/
private theorem gap_meas2 {α Θ X : Type*} {mα : MeasurableSpace α} [MeasurableSpace Θ]
    [MeasurableSpace X] {F : Θ → X → ℝ} (hF : Measurable fun p : Θ × X => F p.1 p.2)
    {a : α → Θ} {b : α → X} (ha : Measurable a) (hb : Measurable b) :
    Measurable fun x => F (a x) (b x) :=
  hF.comp (ha.prodMk hb)

open scoped Classical in
/-- The frozen process whose guard depends on the history through a parameter `θ` measurable
for the past at the start node is adapted, and its active events are predictable. -/
private theorem gap_adapted {Θ : Type*} [MeasurableSpace Θ] (g : GridNodes n) (γ : ℝ)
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
        gap_drawAt_meas (k₀ + m)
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
        rw [gap_succ]
        split_ifs <;> rfl
      have halive : {ω | (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω (m + 1)).1 = true} =
          {ω : GridSpace ι n Ωs | (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).1 = true ∧
            (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).2 ∈ G (θ ω) (k₀ + m) ∧
            ∀ y, |drawAt ω (k₀ + m) y| ≤ x} := by
        ext ω
        change (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω (m + 1)).1 = true ↔ _
        rw [gap_succ]
        split_ifs with h
        · exact iff_of_true rfl h
        · exact iff_of_false id h
      refine ⟨?_, halive ▸ hstep⟩
      rw [hval]
      exact Measurable.ite hstep
        (hZ.add (hdraw.const_smul (Real.sqrt (g.stepVarN γ (k₀ + m))))) hZ
  exact ⟨key.1, key.2.inter (hmem m _ key.1)⟩

open scoped Classical in
/-- Conditioning on the past at node `k`, for an observable `F(θ, ·)` whose parameter `θ` is
measurable for the past: on a past event `A` on which the ball conditions hold at `Z`, the
conditional mean of the frozen increment `D` is `(v/2) ΔF(θ, Z)` on `A` up to
`K · taylorErr(|ι|, v, x)`. -/
private theorem gap_cond {Θ : Type*} [MeasurableSpace Θ] (P : ∀ k, Measure (Ωs k))
    [∀ k, IsProbabilityMeasure (P k)] (k : Fin n) (θ : GridSpace ι n Ωs → Θ)
    (hθ : Measurable[gridPast k] θ) (Z : GridSpace ι n Ωs → ι → ℝ)
    (hZ : Measurable[gridPast k] Z) (A : Set (GridSpace ι n Ωs))
    (hA : MeasurableSet[gridPast k] A) {F : Θ → (ι → ℝ) → ℝ}
    (hFm : Measurable fun p : Θ × (ι → ℝ) => F p.1 p.2) {U : Θ → Set (ι → ℝ)}
    (hU : ∀ t, IsOpen (U t)) (hF : ∀ t, ContDiffOn ℝ 3 (F t) (U t)) {v x K : ℝ} (hv : 0 ≤ v)
    (hx : 1 ≤ x) (hK0 : 0 ≤ K)
    (hball : ∀ ω ∈ A, Metric.closedBall (Z ω) (Real.sqrt v * x) ⊆ U (θ ω))
    (hK : ∀ ω ∈ A, ∀ z ∈ Metric.closedBall (Z ω) (Real.sqrt v * x), ∀ i ∈ Finset.Icc 1 3,
      ‖iteratedFDeriv ℝ i (F (θ ω)) z‖ ≤ K)
    (D : GridSpace ι n Ωs → ℝ)
    (hD : ∀ ω, D ω = A.indicator (fun _ => (1 : ℝ)) ω *
      ((if ω.2.1 k ∈ gaussFreezeSet x then F (θ ω) (Z ω + Real.sqrt v • ω.2.1 k)
        else F (θ ω) (Z ω)) - F (θ ω) (Z ω))) :
    ∀ᵐ ω ∂gridMeasure P, ω ∈ A →
      |(gridMeasure P)[D | gridPast k] ω - v / 2 * laplacianAt (F (θ ω)) (Z ω)| ≤
        K * taylorErr (Fintype.card ι) v x := by
  have : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := ι) P) := by unfold gridMeasure; infer_instance
  have hx0 : 0 ≤ x := by linarith
  have hFt : ∀ t, Measurable (F t) := fun t => gap_meas2 hFm measurable_const measurable_id
  set f : ℝ × Θ × (ι → ℝ) → (ι → ℝ) → ℝ := fun p w => p.1 *
    ((if w ∈ gaussFreezeSet x then F p.2.1 (p.2.2 + Real.sqrt v • w) else F p.2.1 p.2.2) -
      F p.2.1 p.2.2) with hfdef
  set Y : GridSpace ι n Ωs → ℝ × Θ × (ι → ℝ) :=
    fun ω => (A.indicator (fun _ => (1 : ℝ)) ω, θ ω, Z ω) with hYdef
  have hDf : D = fun ω => f (Y ω) (ω.2.1 k) := funext hD
  have hY : Measurable[gridPast k] Y := by
    let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast k
    exact (measurable_const.indicator hA).prodMk (hθ.prodMk hZ)
  have hfreeze : MeasurableSet (gaussFreezeSet (ι := ι) x) := by
    have e : gaussFreezeSet (ι := ι) x = ⋂ y, {w | |w y| ≤ x} := by
      ext w
      simp [gaussFreezeSet]
    rw [e]
    exact MeasurableSet.iInter fun y =>
      measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply y)) measurable_const
  have hf : Measurable (Function.uncurry f) := by
    have h1 : Measurable fun q : (ℝ × Θ × (ι → ℝ)) × (ι → ℝ) =>
        F q.1.2.1 (q.1.2.2 + Real.sqrt v • q.2) :=
      gap_meas2 hFm (by fun_prop) (by fun_prop)
    have h2 : Measurable fun q : (ℝ × Θ × (ι → ℝ)) × (ι → ℝ) => F q.1.2.1 q.1.2.2 :=
      gap_meas2 hFm (by fun_prop) (by fun_prop)
    have h3 : Measurable fun q : (ℝ × Θ × (ι → ℝ)) × (ι → ℝ) =>
        if q.2 ∈ gaussFreezeSet x then F q.1.2.1 (q.1.2.2 + Real.sqrt v • q.2)
        else F q.1.2.1 q.1.2.2 :=
      Measurable.ite (hfreeze.preimage measurable_snd) h1 h2
    exact (measurable_fst.comp measurable_fst).mul (h3.sub h2)
  -- on `A` the one-step increment is bounded by `K √v x`, at every draw
  have hstep : ∀ ω ∈ A, ∀ w : ι → ℝ,
      |(if w ∈ gaussFreezeSet x then F (θ ω) (Z ω + Real.sqrt v • w) else F (θ ω) (Z ω)) -
        F (θ ω) (Z ω)| ≤ K * (Real.sqrt v * x) := by
    intro ω hω w
    split_ifs with hw
    · have hmem := gap_mem_ball (Z ω) v hx0 (Set.right_mem_Icc.2 zero_le_one) hw
      rw [one_smul] at hmem
      exact gap_incr_le (hU _) (hF _) (hball ω hω) (hK ω hω) hmem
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
      (if w ∈ gaussFreezeSet x then F (θ ω) (Z ω + Real.sqrt v • w) else F (θ ω) (Z ω)) -
        F (θ ω) (Z ω) := fun w => by
    simp only [hfdef, hYdef, Set.indicator_of_mem hmem, one_mul]
  have hint2 : Integrable
      (fun w => if w ∈ gaussFreezeSet x then F (θ ω) (Z ω + Real.sqrt v • w) else F (θ ω) (Z ω))
      (stdGauss ι) := by
    refine Integrable.of_bound (Measurable.ite hfreeze ((hFt _).comp (by fun_prop))
      measurable_const).aestronglyMeasurable (K * (Real.sqrt v * x) + |F (θ ω) (Z ω)|)
      (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs]
    exact (sub_le_iff_le_add.1 (abs_sub_abs_le_abs_sub _ _)).trans
      (add_le_add (hstep ω hmem w) le_rfl)
  rw [integral_congr_ae (ae_of_all _ hYω), integral_sub hint2 (integrable_const _), integral_const,
    probReal_univ, one_smul]
  exact gaussStep_taylor (hU _) (hF _) (Z ω) hv hx (hball ω hmem) (hK ω hmem)

open scoped Classical in
/-- On an active step of the frozen process whose guard and observable depend on a parameter `θ`
measurable for the past at the start node, the conditional mean of the increment is
`(v_k/2)ΔF_{k+1}(θ, Z_j)` up to `K · taylorErr(|ι|, v_k, x)`. -/
private theorem gap_condMean {Θ : Type*} [MeasurableSpace Θ] (P : ∀ k, Measure (Ωs k))
    [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ)
    (G : Θ → ℕ → Set (ι → ℝ)) (hG : ∀ k, MeasurableSet {p : Θ × (ι → ℝ) | p.2 ∈ G p.1 k})
    {x K : ℝ} (hx : 1 ≤ x) (hK0 : 0 ≤ K) (k₀ : ℕ) (θ : GridSpace ι n Ωs → Θ)
    (hθ : Measurable[gridPast k₀] θ) (z₀ : GridSpace ι n Ωs → ι → ℝ)
    (hz₀ : Measurable[gridPast k₀] z₀) (F : Θ → ℕ → (ι → ℝ) → ℝ)
    (hFm : ∀ k, Measurable fun p : Θ × (ι → ℝ) => F p.1 k p.2) (U : Θ → ℕ → Set (ι → ℝ))
    (hU : ∀ t k, IsOpen (U t k)) (hF : ∀ t k, ContDiffOn ℝ 3 (F t k) (U t k)) (j : ℕ)
    (hball : ∀ ω, ∀ z ∈ G (θ ω) (k₀ + j),
      Metric.closedBall z (Real.sqrt (g.stepVarN γ (k₀ + j)) * x) ⊆ U (θ ω) (k₀ + j + 1))
    (hK : ∀ ω, ∀ z ∈ G (θ ω) (k₀ + j),
      ∀ z' ∈ Metric.closedBall z (Real.sqrt (g.stepVarN γ (k₀ + j)) * x), ∀ i ∈ Finset.Icc 1 3,
        ‖iteratedFDeriv ℝ i (F (θ ω) (k₀ + j + 1)) z'‖ ≤ K) :
    ∀ᵐ ω ∂gridMeasure P, frozenActive g γ (G (θ ω)) x k₀ z₀ j ω →
      |(gridMeasure P)[fun ω' =>
          F (θ ω') (k₀ + j + 1) (frozenSeq g γ (G (θ ω')) x k₀ z₀ ω' (j + 1)).2 -
          F (θ ω') (k₀ + j + 1) (frozenSeq g γ (G (θ ω')) x k₀ z₀ ω' j).2 | gridPast (k₀ + j)] ω -
        g.stepVarN γ (k₀ + j) / 2 *
          laplacianAt (F (θ ω) (k₀ + j + 1)) (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω j).2| ≤
      K * taylorErr (Fintype.card ι) (g.stepVarN γ (k₀ + j)) x := by
  have hx0 : 0 ≤ x := by linarith
  have hv : 0 ≤ g.stepVarN γ (k₀ + j) := (bgm_stepVar_le g hγ.le _).1
  by_cases h : k₀ + j < n
  · obtain ⟨hZ, hA⟩ := gap_adapted g γ G hG x k₀ θ hθ z₀ hz₀ j
    refine gap_cond P ⟨k₀ + j, h⟩ θ (hθ.mono (gridPast_mono (Nat.le_add_right k₀ j)) le_rfl)
      (fun ω => (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω j).2) hZ
      {ω | frozenActive g γ (G (θ ω)) x k₀ z₀ j ω} hA (F := fun t => F t (k₀ + j + 1)) (hFm _)
      (U := fun t => U t (k₀ + j + 1)) (fun t => hU t _) (fun t => hF t _) hv hx hK0
      (fun ω hω => hball ω _ hω.2) (fun ω hω => hK ω _ hω.2) _ fun ω => ?_
    have hd : drawAt ω (k₀ + j) = ω.2.1 ⟨k₀ + j, h⟩ := dite_eq_left h
    by_cases hact : frozenActive g γ (G (θ ω)) x k₀ z₀ j ω
    · rw [Set.indicator_of_mem
        (show ω ∈ {ω | frozenActive g γ (G (θ ω)) x k₀ z₀ j ω} from hact), one_mul]
      by_cases hbox : ∀ y, |drawAt ω (k₀ + j) y| ≤ x
      · rw [gap_move2 g γ (G (θ ω)) x k₀ z₀ ω j hact hbox, ite_eq_left, hd]
        exact hd ▸ hbox
      · rw [gap_stay2 g γ (G (θ ω)) x k₀ z₀ ω j fun h' => hbox h'.2, ite_eq_right]
        exact hd ▸ hbox
    · rw [Set.indicator_of_notMem
        (show ω ∉ {ω | frozenActive g γ (G (θ ω)) x k₀ z₀ j ω} from hact),
        zero_mul, gap_stay2 g γ (G (θ ω)) x k₀ z₀ ω j fun h' => hact h'.1, sub_self]
  · have hv0 : g.stepVarN γ (k₀ + j) = 0 := by rw [GridNodes.stepVarN, dite_eq_right h]
    have hinc : (fun ω' => F (θ ω') (k₀ + j + 1) (frozenSeq g γ (G (θ ω')) x k₀ z₀ ω' (j + 1)).2 -
        F (θ ω') (k₀ + j + 1) (frozenSeq g γ (G (θ ω')) x k₀ z₀ ω' j).2) = 0 := by
      funext ω'
      have hstay : (frozenSeq g γ (G (θ ω')) x k₀ z₀ ω' (j + 1)).2 =
          (frozenSeq g γ (G (θ ω')) x k₀ z₀ ω' j).2 := by
        by_cases hm : frozenActive g γ (G (θ ω')) x k₀ z₀ j ω' ∧
            ∀ y, |drawAt ω' (k₀ + j) y| ≤ x
        · rw [gap_move2 g γ (G (θ ω')) x k₀ z₀ ω' j hm.1 hm.2, hv0, Real.sqrt_zero, zero_smul,
            add_zero]
        · exact gap_stay2 g γ (G (θ ω')) x k₀ z₀ ω' j hm
      rw [hstay, sub_self, Pi.zero_apply]
    refine Filter.Eventually.of_forall fun ω _ => ?_
    rw [hinc, condExp_zero, Pi.zero_apply, hv0, zero_div, zero_mul, sub_self, abs_zero]
    refine mul_nonneg hK0 ?_
    unfold taylorErr gaussTail
    have h2 := Real.rpow_nonneg (Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ _) (3 / 2)
    have h1 := Real.rpow_nonneg (le_refl (0 : ℝ)) (3 / 2)
    positivity

/-- The partial derivative `∂_y F(θ, ·)` agrees, wherever `F(θ, ·)` is differentiable, with a
function that is Borel jointly in `(θ, Z)` (the lower limit of the difference quotients). -/
private theorem gap_fderiv_meas [DecidableEq ι] {Θ : Type*} [MeasurableSpace Θ]
    (F : Θ → (ι → ℝ) → ℝ)
    (hF : Measurable fun p : Θ × (ι → ℝ) => F p.1 p.2) (y : ι) :
    ∃ Φ : Θ × (ι → ℝ) → ℝ, Measurable Φ ∧ ∀ t Z, DifferentiableAt ℝ (F t) Z →
      Φ (t, Z) = fderiv ℝ (F t) Z (Pi.single y 1) := by
  classical
  refine ⟨fun p => Filter.liminf (fun i : ℕ => ((i : ℝ) + 1) *
    (F p.1 (p.2 + (1 / ((i : ℝ) + 1)) • (Pi.single y 1 : ι → ℝ)) - F p.1 p.2)) Filter.atTop,
    ?_, ?_⟩
  · refine Measurable.liminf fun i => measurable_const.mul ((gap_meas2 hF measurable_fst
      (by fun_prop)).sub hF)
  · intro t Z hd
    have hl : HasDerivAt (fun u : ℝ => Z + u • (Pi.single y 1 : ι → ℝ)) (Pi.single y 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single y 1 : ι → ℝ)).const_add Z
    have hd' : HasFDerivAt (F t) (fderiv ℝ (F t) Z)
        ((fun u : ℝ => Z + u • (Pi.single y 1 : ι → ℝ)) 0) := by
      simp only [zero_smul, add_zero]
      exact hd.hasFDerivAt
    have h1 := hd'.comp_hasDerivAt (0 : ℝ) hl
    have h2 := h1.tendsto_slope_zero
    have h3 : Filter.Tendsto (fun i : ℕ => 1 / ((i : ℝ) + 1)) Filter.atTop
        (nhdsWithin 0 {0}ᶜ) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Filter.Eventually.of_forall fun i =>
          (show (0 : ℝ) < 1 / ((i : ℝ) + 1) by positivity).ne'⟩
    have h4 := h2.comp h3
    dsimp only
    refine Filter.Tendsto.liminf_eq (h4.congr fun i => ?_)
    simp only [Function.comp_apply, zero_add, smul_eq_mul, one_div, inv_inv, zero_smul, add_zero]

/-- The complex partial derivative `∂_y f(θ, ·)` agrees, wherever `f(θ, ·)` is differentiable,
with a function that is Borel jointly in `(θ, Z)`. -/
private theorem gap_fderiv_measC [DecidableEq ι] {Θ : Type*} [MeasurableSpace Θ]
    (f : Θ → (ι → ℝ) → ℂ) (hf : Measurable fun p : Θ × (ι → ℝ) => f p.1 p.2) (y : ι) :
    ∃ Φ : Θ × (ι → ℝ) → ℂ, Measurable Φ ∧ ∀ t Z, DifferentiableAt ℝ (f t) Z →
      Φ (t, Z) = fderiv ℝ (f t) Z (Pi.single y 1) := by
  obtain ⟨Φr, hΦrm, hΦr⟩ := gap_fderiv_meas (fun t Z => (f t Z).re)
    (Complex.measurable_re.comp hf) y
  obtain ⟨Φi, hΦim, hΦi⟩ := gap_fderiv_meas (fun t Z => (f t Z).im)
    (Complex.measurable_im.comp hf) y
  refine ⟨fun p => (Φr p : ℂ) + (Φi p : ℂ) * Complex.I,
    (Complex.measurable_ofReal.comp hΦrm).add ((Complex.measurable_ofReal.comp hΦim).mul_const _),
    fun t Z hd => ?_⟩
  have hdr : DifferentiableAt ℝ (fun Z' => (f t Z').re) Z :=
    Complex.reCLM.differentiableAt.comp Z hd
  have hdi : DifferentiableAt ℝ (fun Z' => (f t Z').im) Z :=
    Complex.imCLM.differentiableAt.comp Z hd
  have hre : fderiv ℝ (fun Z' => (f t Z').re) Z (Pi.single y 1) =
      (fderiv ℝ (f t) Z (Pi.single y 1)).re := by
    have e : (fun Z' => (f t Z').re) = Complex.reCLM ∘ f t := rfl
    rw [e, fderiv_comp Z Complex.reCLM.differentiableAt hd, ContinuousLinearMap.fderiv]
    rfl
  have him : fderiv ℝ (fun Z' => (f t Z').im) Z (Pi.single y 1) =
      (fderiv ℝ (f t) Z (Pi.single y 1)).im := by
    have e : (fun Z' => (f t Z').im) = Complex.imCLM ∘ f t := rfl
    rw [e, fderiv_comp Z Complex.imCLM.differentiableAt hd, ContinuousLinearMap.fderiv]
    rfl
  dsimp only
  rw [hΦr t Z hdr, hΦi t Z hdi, hre, him]
  exact Complex.re_add_im _

end Frozen

section Clm

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A linear functional on `ι → ℝ` in coordinates. -/
private theorem gap_clm_apply (L : (ι → ℝ) →L[ℝ] ℝ) (ξ : ι → ℝ) :
    L ξ = ∑ y, L (Pi.single y 1) * ξ y := by
  have e : ξ = ∑ y, ξ y • (Pi.single y 1 : ι → ℝ) := by
    ext z
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [e]
  simp [map_sum, map_smul, mul_comm]

/-- A coordinate of a linear functional is at most its norm. -/
private theorem gap_clm_coord (L : (ι → ℝ) →L[ℝ] ℝ) (y : ι) : |L (Pi.single y 1)| ≤ ‖L‖ := by
  have h := L.le_opNorm (Pi.single y 1)
  rw [Pi.norm_single, norm_one, mul_one, Real.norm_eq_abs] at h
  exact h

/-- On a box `‖ξ‖_∞ ≤ x`, a linear functional is at most `‖L‖ x`. -/
private theorem gap_clm_box (L : (ι → ℝ) →L[ℝ] ℝ) {ξ : ι → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (hξ : ∀ y, |ξ y| ≤ x) : |∑ y, L (Pi.single y 1) * ξ y| ≤ ‖L‖ * x := by
  rw [← gap_clm_apply, ← Real.norm_eq_abs]
  refine (L.le_opNorm ξ).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact (pi_norm_le_iff_of_nonneg hx).2 fun y => by rw [Real.norm_eq_abs]; exact hξ y

end Clm

/-! ### Levels of matrices and the pathwise recursion -/

/-- The `ℓ²` norm of a vector of `Site l → ℂ`. -/
private theorem gap_l2_eq (u : Site l → ℂ) :
    ‖(WithLp.toLp 2 u : EuclideanSpace ℂ (Site l))‖ = Real.sqrt (∑ x, ‖u x‖ ^ 2) := by
  rw [EuclideanSpace.norm_eq]

/-- `AnalyticGap A s` in square-root form. -/
private theorem gap_lvl_iff {A : Matrix (Site l) (Site l) ℂ} {s : ℝ} (hs : 0 ≤ s) :
    AnalyticGap A s ↔ ∀ v : Site l → ℂ,
      Real.sqrt (∑ x, ‖(A *ᵥ v) x‖ ^ 2) ≤ s * Real.sqrt (∑ x, ‖v x‖ ^ 2) := by
  refine forall_congr' fun v => ?_
  have e : s * Real.sqrt (∑ x, ‖v x‖ ^ 2) = Real.sqrt (s ^ 2 * ∑ x, ‖v x‖ ^ 2) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs]
  rw [e, Real.sqrt_le_sqrt_iff (mul_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))]

/-- The gap level of a sum. -/
private theorem gap_lvl_add {A B : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hA : AnalyticGap A s) (hB : AnalyticGap B t) : AnalyticGap (A + B) (s + t) := by
  rw [gap_lvl_iff hs] at hA
  rw [gap_lvl_iff ht] at hB
  rw [gap_lvl_iff (add_nonneg hs ht)]
  intro v
  have h := norm_add_le (WithLp.toLp 2 (A *ᵥ v) : EuclideanSpace ℂ (Site l))
    (WithLp.toLp 2 (B *ᵥ v))
  rw [← WithLp.toLp_add, gap_l2_eq, gap_l2_eq, gap_l2_eq, ← add_mulVec] at h
  linarith [hA v, hB v]

/-- The gap level of a real multiple. -/
private theorem gap_lvl_smul {A : Matrix (Site l) (Site l) ℂ} {t : ℝ} (c : ℝ)
    (hA : AnalyticGap A t) : AnalyticGap (((c : ℝ) : ℂ) • A) (|c| * t) := fun v => by
  have e : ∀ x, ‖((((c : ℝ) : ℂ) • A) *ᵥ v) x‖ ^ 2 = c ^ 2 * ‖(A *ᵥ v) x‖ ^ 2 := fun x => by
    rw [smul_mulVec, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs]
  simp only [e, ← Finset.mul_sum]
  rw [mul_pow, sq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hA v) (sq_nonneg c)

/-- The gap level of a finite sum. -/
private theorem gap_lvl_sum {κ : Type*} (s : Finset κ) (A : κ → Matrix (Site l) (Site l) ℂ)
    (t : κ → ℝ) (ht : ∀ i ∈ s, 0 ≤ t i) (h : ∀ i ∈ s, AnalyticGap (A i) (t i)) :
    AnalyticGap (∑ i ∈ s, A i) (∑ i ∈ s, t i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro v
    simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact gap_lvl_add (ht i (Finset.mem_insert_self i s))
      (Finset.sum_nonneg fun j hj => ht j (Finset.mem_insert_of_mem hj))
      (h i (Finset.mem_insert_self i s))
      (ih (fun j hj => ht j (Finset.mem_insert_of_mem hj))
        fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- A matrix with entries at most `ε` has gap level `|Λ| ε`. -/
private theorem gap_lvl_entry {A : Matrix (Site l) (Site l) ℂ} {ε : ℝ}
    (h : ∀ a b, ‖A a b‖ ≤ ε) : AnalyticGap A (Fintype.card (Site l) * ε) := fun v => by
  have hrow : ∀ a, ‖(A *ᵥ v) a‖ ^ 2 ≤ Fintype.card (Site l) * ε ^ 2 * ∑ x, ‖v x‖ ^ 2 := fun a => by
    have h1 : ‖(A *ᵥ v) a‖ ≤ ∑ b, ‖A a b‖ * ‖v b‖ := by
      simp only [mulVec, dotProduct]
      exact (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun b _ => norm_mul _ _))
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun b => ‖A a b‖) fun b => ‖v b‖
    have h3 : ∑ b, ‖A a b‖ ^ 2 ≤ Fintype.card (Site l) * ε ^ 2 := by
      calc ∑ b, ‖A a b‖ ^ 2 ≤ ∑ _b : Site l, ε ^ 2 :=
            Finset.sum_le_sum fun b _ => pow_le_pow_left₀ (norm_nonneg _) (h a b) 2
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h0 : 0 ≤ ‖(A *ᵥ v) a‖ := norm_nonneg _
    calc ‖(A *ᵥ v) a‖ ^ 2 ≤ (∑ b, ‖A a b‖ * ‖v b‖) ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ ≤ (∑ b, ‖A a b‖ ^ 2) * ∑ b, ‖v b‖ ^ 2 := h2
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  calc ∑ a, ‖(A *ᵥ v) a‖ ^ 2 ≤ ∑ _a : Site l, Fintype.card (Site l) * ε ^ 2 * ∑ x, ‖v x‖ ^ 2 :=
        Finset.sum_le_sum fun a _ => hrow a
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

omit [NeZero l] in
/-- Unrolling the recursion `Q_{m+1} = e^{−(S_{m+1} − S_m)} Q_m + R_m`. -/
private theorem gap_unroll (S : ℕ → ℝ) (Q R : ℕ → Matrix (Site l) (Site l) ℂ) (J : ℕ)
    (h : ∀ m < J, Q (m + 1) = ((Real.exp (-(S (m + 1) - S m)) : ℝ) : ℂ) • Q m + R m) :
    Q J = ((Real.exp (-(S J - S 0)) : ℝ) : ℂ) • Q 0 +
      ∑ m ∈ Finset.range J, ((Real.exp (-(S J - S (m + 1))) : ℝ) : ℂ) • R m := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [h J (Nat.lt_succ_self J), ih fun m hm => h m (Nat.lt_succ_of_lt hm),
      Finset.sum_range_succ, smul_add, Finset.smul_sum, smul_smul]
    simp only [smul_smul, ← Complex.ofReal_mul, ← Real.exp_add, sub_self, neg_zero, Real.exp_zero,
      Complex.ofReal_one, one_smul]
    have e1 : -(S (J + 1) - S J) + -(S J - S 0) = -(S (J + 1) - S 0) := by ring
    have e2 : ∀ m, -(S (J + 1) - S J) + -(S J - S (m + 1)) = -(S (J + 1) - S (m + 1)) :=
      fun m => by ring
    simp only [e1, e2, add_assoc]

/-- The pathwise bound: unrolling the recursion, the gap level of `Q_J` is at most the
interpolated level plus the martingale, last-step, second-order and error contributions. -/
private theorem gap_path (S : ℕ → ℝ) (hS : Monotone S)
    (Q W L L' Y E : ℕ → Matrix (Site l) (Site l) ℂ) (J : ℕ) {q₀ X r ρ rY ε₀ : ℝ}
    (hq₀ : 0 ≤ q₀) (hX : 0 ≤ X) (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hrY : 0 ≤ rY) (hε : 0 ≤ ε₀)
    (hrec : ∀ m < J, Q (m + 1) = ((Real.exp (-(S (m + 1) - S m)) : ℝ) : ℂ) • Q m +
      ((1 - Real.exp (-(S (m + 1) - S m)) : ℝ) : ℂ) • W m + L m + Y m + E m)
    (hQ0 : AnalyticGap (Q 0) q₀) (hW : ∀ m < J, AnalyticGap (W m) X)
    (hL : AnalyticGap (∑ m ∈ Finset.range J,
      ((Real.exp (-(S J - S (m + 1))) : ℝ) : ℂ) • L' m) r)
    (hLL : ∀ m, m + 1 < J → L m = L' m) (hLL' : ∀ a b, ‖(L (J - 1) - L' (J - 1)) a b‖ ≤ ρ)
    (hY : ∀ k ≤ J, ∀ a b, ‖(∑ m ∈ Finset.range k, Y m) a b‖ ≤ rY)
    (hE : ∀ a b, ∑ m ∈ Finset.range J, ‖E m a b‖ ≤ ε₀) :
    AnalyticGap (Q J) (Real.exp (-(S J - S 0)) * q₀ + (1 - Real.exp (-(S J - S 0))) * X + r +
      Fintype.card (Site l) * ρ + Fintype.card (Site l) * (2 * rY) +
      Fintype.card (Site l) * ε₀) := by
  set w : ℕ → ℝ := fun m => Real.exp (-(S J - S (m + 1))) with hw
  have hw0 : ∀ m, 0 ≤ w m := fun m => (Real.exp_pos _).le
  have hwm : Monotone w := fun a b hab => Real.exp_le_exp.2 (by
    have := hS (Nat.succ_le_succ hab); linarith)
  have hw1 : ∀ m < J, w m ≤ 1 := fun m hm => Real.exp_le_one_iff.2 (by
    have := hS (Nat.succ_le_of_lt hm); linarith)
  have hu := gap_unroll S Q (fun m => ((1 - Real.exp (-(S (m + 1) - S m)) : ℝ) : ℂ) • W m +
    L m + Y m + E m) J (fun m hm => by rw [hrec m hm]; abel)
  have hsplit : Q J = ((Real.exp (-(S J - S 0)) : ℝ) : ℂ) • Q 0 +
      (∑ m ∈ Finset.range J, (((w m * (1 - Real.exp (-(S (m + 1) - S m))) : ℝ) : ℂ) • W m)) +
      (∑ m ∈ Finset.range J, ((w m : ℝ) : ℂ) • L' m) +
      (∑ m ∈ Finset.range J, ((w m : ℝ) : ℂ) • (L m - L' m)) +
      (∑ m ∈ Finset.range J, ((w m : ℝ) : ℂ) • Y m) +
      ∑ m ∈ Finset.range J, ((w m : ℝ) : ℂ) • E m := by
    rw [hu]
    simp only [add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Complex.ofReal_mul, mul_smul, hw]
    simp only [smul_add, smul_sub]
    abel
  rw [hsplit]
  set V : ℝ := (Fintype.card (Site l) : ℝ)
  have hV : 0 ≤ V := Nat.cast_nonneg _
  -- the initial term
  have h1 := gap_lvl_smul (Real.exp (-(S J - S 0))) hQ0
  rw [abs_of_pos (Real.exp_pos _)] at h1
  -- the drift term
  have htel : ∑ m ∈ Finset.range J, w m * (1 - Real.exp (-(S (m + 1) - S m))) =
      1 - Real.exp (-(S J - S 0)) := by
    have e : ∀ m, w m * (1 - Real.exp (-(S (m + 1) - S m))) =
        Real.exp (-(S J - S (m + 1))) - Real.exp (-(S J - S m)) := fun m => by
      simp only [hw, mul_sub, mul_one, ← Real.exp_add]
      ring_nf
    rw [Finset.sum_congr rfl fun m _ => e m, Finset.sum_range_sub
      (fun m => Real.exp (-(S J - S m)))]
    simp
  have h2 : AnalyticGap (∑ m ∈ Finset.range J,
      (((w m * (1 - Real.exp (-(S (m + 1) - S m))) : ℝ) : ℂ) • W m))
      ((1 - Real.exp (-(S J - S 0))) * X) := by
    have hc : ∀ m, 0 ≤ w m * (1 - Real.exp (-(S (m + 1) - S m))) := fun m =>
      mul_nonneg (hw0 m) (sub_nonneg.2 (Real.exp_le_one_iff.2 (by
        have := hS (Nat.le_succ m); linarith)))
    have h := gap_lvl_sum (Finset.range J) _ _
      (fun m _ => mul_nonneg (abs_nonneg _) hX)
      fun m hm => gap_lvl_smul (w m * (1 - Real.exp (-(S (m + 1) - S m))))
        (hW m (Finset.mem_range.1 hm))
    simp only [abs_of_nonneg (hc _), ← Finset.sum_mul, htel] at h
    exact h
  -- the last-step term
  have h4 : AnalyticGap (∑ m ∈ Finset.range J, ((w m : ℝ) : ℂ) • (L m - L' m)) (V * ρ) := by
    refine gap_lvl_entry fun a b => ?_
    rcases Nat.eq_zero_or_pos J with hJ | hJ
    · subst hJ; simp [hρ]
    · obtain ⟨J', rfl⟩ : ∃ J', J = J' + 1 := ⟨J - 1, by omega⟩
      rw [Finset.sum_range_succ, Finset.sum_eq_zero fun m hm => by
        rw [hLL m (by have := Finset.mem_range.1 hm; omega), sub_self, smul_zero], zero_add]
      have hw1' : w J' = 1 := by simp [hw]
      rw [hw1', Complex.ofReal_one, one_smul]
      simpa using hLL' a b
  -- the second-order term, by Abel summation
  have h5 : AnalyticGap (∑ m ∈ Finset.range J, ((w m : ℝ) : ℂ) • Y m) (V * (2 * rY)) := by
    refine gap_lvl_entry fun a b => ?_
    rcases Nat.eq_zero_or_pos J with hJ | hJ
    · subst hJ; simp [hrY]
    · have hA := (grid_duhamel).2 ℂ w (fun k => (∑ m ∈ Finset.range k, Y m) a b) J rY hJ
        (by simp) hw0 hwm fun k hk => hY k hk a b
      have e : (∑ m ∈ Finset.range J, ((w m : ℝ) : ℂ) • Y m) a b =
          ∑ k ∈ Finset.range J, w k • ((∑ m ∈ Finset.range (k + 1), Y m) a b -
            (∑ m ∈ Finset.range k, Y m) a b) := by
        rw [Matrix.sum_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_range_succ, Matrix.add_apply, add_sub_cancel_left, Matrix.smul_apply,
          Complex.real_smul, smul_eq_mul]
      rw [e]
      refine hA.trans ?_
      have := hw1 (J - 1) (by omega)
      nlinarith
  -- the error term
  have h6 : AnalyticGap (∑ m ∈ Finset.range J, ((w m : ℝ) : ℂ) • E m) (V * ε₀) := by
    refine gap_lvl_entry fun a b => ?_
    rw [Matrix.sum_apply]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun m hm => ?_).trans (hE a b))
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 m)]
    exact mul_le_of_le_one_left (norm_nonneg _) (hw1 m (Finset.mem_range.1 hm))
  have hq0' : 0 ≤ Real.exp (-(S J - S 0)) * q₀ := mul_nonneg (Real.exp_pos _).le hq₀
  have hX' : 0 ≤ (1 - Real.exp (-(S J - S 0))) * X := mul_nonneg (sub_nonneg.2
    (Real.exp_le_one_iff.2 (by have := hS (Nat.zero_le J); linarith))) hX
  exact gap_lvl_add (by positivity) (by positivity) (gap_lvl_add (by positivity)
    (by positivity) (gap_lvl_add (by positivity) (by positivity) (gap_lvl_add
      (by positivity) hr (gap_lvl_add hq0' hX' h1 h2) hL) h4) h5) h6

/-! ### One real coordinate -/

section Scalar

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ωs : Fin (n + 1) → Type}
  [∀ k, MeasurableSpace (Ωs k)]

open scoped Classical in
/-- For a real coordinate `F(θ, ·)` whose parameter `θ` is measurable for the past at the start
node, with `C³` bounds `K` along the frozen process, the step increment splits into the linear
part, a martingale increment `Y_{m+1} − Y_m` whose maximal partial sum exceeds `r_A` with
probability at most `2e^{−r_A²/(2(2K²x⁴γ²δ + 2η²))}` relative to an event of the past, and
the clipped conditional mean `c_m`, which is `v/2 ΔF` up to `K τ(d, v, x)`. -/
private theorem gap_scalar {Θ : Type*} [MeasurableSpace Θ] (P : ∀ k, Measure (Ωs k))
    [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ)
    (G : Θ → ℕ → Set (ι → ℝ)) (hG : ∀ k, MeasurableSet {p : Θ × (ι → ℝ) | p.2 ∈ G p.1 k})
    {x : ℝ} (hx : 1 ≤ x) (k₀ : ℕ) (θ : GridSpace ι n Ωs → Θ) (hθ : Measurable[gridPast k₀] θ)
    (z₀ : GridSpace ι n Ωs → ι → ℝ) (hz₀ : Measurable[gridPast k₀] z₀)
    (F : Θ → ℕ → (ι → ℝ) → ℝ) (hFm : ∀ k, Measurable fun p : Θ × (ι → ℝ) => F p.1 k p.2)
    {K δ rA η : ℝ} (hK : 0 ≤ K) (hδ : g.mesh ≤ δ) (hrA : 0 < rA) (hη : 0 < η)
    {Aev : Set (GridSpace ι n Ωs)} (hAev : MeasurableSet[gridPast k₀] Aev)
    (h3 : ∀ ω k, ∀ Z ∈ G (θ ω) k, ∀ Z' ∈ Metric.closedBall Z (Real.sqrt (g.stepVarN γ k) * x),
      ContDiffAt ℝ 3 (F (θ ω) (k + 1)) Z' ∧
        ∀ i ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ i (F (θ ω) (k + 1)) Z'‖ ≤ K) :
    ∃ Y c : ℕ → GridSpace ι n Ωs → ℝ, (∀ ω, Y 0 ω = 0) ∧
      gridMeasure P (Aev ∩ {ω | ∃ j ≤ n + 1, rA ≤ |Y j ω|}) ≤
        ENNReal.ofReal (2 * Real.exp (-rA ^ 2 /
          (2 * (2 * K ^ 2 * x ^ 4 * γ ^ 2 * δ + 2 * η ^ 2)))) * gridMeasure P Aev ∧
      ∀ᵐ ω ∂(gridMeasure P), ∀ m, frozenActive g γ (G (θ ω)) x k₀ z₀ m ω →
        (∀ y, |drawAt ω (k₀ + m) y| ≤ x) →
        F (θ ω) (k₀ + m + 1) (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω (m + 1)).2 -
            F (θ ω) (k₀ + m + 1) (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).2 =
          Real.sqrt (g.stepVarN γ (k₀ + m)) * fderiv ℝ (F (θ ω) (k₀ + m + 1))
            (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).2 (drawAt ω (k₀ + m)) + (Y (m + 1) ω - Y m ω) +
            c m ω ∧
        |c m ω - g.stepVarN γ (k₀ + m) / 2 *
          laplacianAt (F (θ ω) (k₀ + m + 1)) (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).2| ≤
            K * taylorErr (Fintype.card ι) (g.stepVarN γ (k₀ + m)) x := by
  have : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := ι) P) := by unfold gridMeasure; infer_instance
  set μ := gridMeasure (ι := ι) P with hμdef
  have hx0 : 0 ≤ x := by linarith
  have hδ0 : 0 ≤ δ := (bgm_step_le_mesh g n).trans hδ |>.trans' (by
    rw [sub_nonneg]; exact bgm_time_mono g (Nat.le_succ n))
  set d := Fintype.card ι with hd
  have hv : ∀ k, 0 ≤ g.stepVarN γ k ∧ g.stepVarN γ k ≤ γ * δ := fun k => by
    obtain ⟨h1, h2⟩ := bgm_stepVar_le g hγ.le k
    exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_left ((bgm_step_le_mesh g k).trans hδ) hγ.le)⟩
  have hΔ : ∀ k, 0 ≤ gridTime g (k + 1) - gridTime g k ∧ gridTime g (k + 1) - gridTime g k ≤ δ :=
    fun k => ⟨sub_nonneg.2 (bgm_time_mono g (Nat.le_succ k)),
      (bgm_step_le_mesh g k).trans hδ⟩
  -- the open sets where `F_k(t, ·)` is `C³`
  set U : Θ → ℕ → Set (ι → ℝ) := fun t k => {Z | ContDiffAt ℝ 3 (F t k) Z} with hUdef
  have hU : ∀ t k, IsOpen (U t k) := fun t k => isOpen_iff_mem_nhds.2 fun Z hZ =>
    (show ContDiffAt ℝ 3 (F t k) Z from hZ).eventually (by decide)
  have hF3 : ∀ t k, ContDiffOn ℝ 3 (F t k) (U t k) := fun t k Z hZ =>
    (show ContDiffAt ℝ 3 (F t k) Z from hZ).contDiffWithinAt
  have hball : ∀ ω m, ∀ z ∈ G (θ ω) (k₀ + m),
      Metric.closedBall z (Real.sqrt (g.stepVarN γ (k₀ + m)) * x) ⊆ U (θ ω) (k₀ + m + 1) :=
    fun ω m z hz z' hz' => (h3 ω _ z hz z' hz').1
  have hK1 : ∀ ω m, ∀ z ∈ G (θ ω) (k₀ + m), ‖fderiv ℝ (F (θ ω) (k₀ + m + 1)) z‖ ≤ K :=
    fun ω m z hz => by
      have := (h3 ω _ z hz z (Metric.mem_closedBall_self
        (mul_nonneg (Real.sqrt_nonneg _) hx0))).2 1 (by simp)
      rwa [norm_iteratedFDeriv_one] at this
  -- the process, its active events and the draws
  obtain ⟨Zs, hZs⟩ : ∃ Zs : ℕ → GridSpace ι n Ωs → ι → ℝ,
      Zs = fun m ω => (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).2 := ⟨_, rfl⟩
  have hZm : ∀ m, Measurable[gridPast (k₀ + m)] (Zs m) := fun m => by
    rw [hZs]; exact (gap_adapted g γ G hG x k₀ θ hθ z₀ hz₀ m).1
  have hAm : ∀ m, MeasurableSet[gridPast (k₀ + m)]
      {ω | frozenActive g γ (G (θ ω)) x k₀ z₀ m ω} :=
    fun m => (gap_adapted g γ G hG x k₀ θ hθ z₀ hz₀ m).2
  have hθm : ∀ m, Measurable[gridPast (k₀ + m)] θ := fun m =>
    hθ.mono (gridPast_mono (Nat.le_add_right k₀ m)) le_rfl
  have hactG : ∀ m ω, frozenActive g γ (G (θ ω)) x k₀ z₀ m ω → Zs m ω ∈ G (θ ω) (k₀ + m) :=
    fun m ω h => by rw [hZs]; exact h.2
  obtain ⟨A, hA⟩ : ∃ A : ℕ → GridSpace ι n Ωs → ι → ℝ, A = fun m ω y =>
      if frozenActive g γ (G (θ ω)) x k₀ z₀ m ω then
        fderiv ℝ (F (θ ω) (k₀ + m + 1)) (Zs m ω) (Pi.single y 1)
      else 0 := ⟨_, rfl⟩
  obtain ⟨Lin, hLin⟩ : ∃ Lin : ℕ → GridSpace ι n Ωs → ℝ, Lin = fun m ω =>
      boxInd x (drawAt ω (k₀ + m)) * Real.sqrt (g.stepVarN γ (k₀ + m)) *
        ∑ y, A m ω y * drawAt ω (k₀ + m) y := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ → GridSpace ι n Ωs → ℝ, D = fun m ω =>
      F (θ ω) (k₀ + m + 1) (Zs (m + 1) ω) - F (θ ω) (k₀ + m + 1) (Zs m ω) := ⟨_, rfl⟩
  have hAmeas : ∀ m, Measurable[gridPast (k₀ + m)] (A m) := fun m => by
    choose Φ hΦm hΦ using fun y => gap_fderiv_meas (fun t => F t (k₀ + m + 1)) (hFm _) y
    have e : A m = fun ω y => if frozenActive g γ (G (θ ω)) x k₀ z₀ m ω then
        Φ y (θ ω, Zs m ω) else 0 := by
      rw [hA]
      funext ω y
      by_cases hact : frozenActive g γ (G (θ ω)) x k₀ z₀ m ω
      · simp only [hact, ite_true]
        refine (hΦ y (θ ω) (Zs m ω) ?_).symm
        exact (h3 ω _ _ (hactG m ω hact) _ (Metric.mem_closedBall_self
          (mul_nonneg (Real.sqrt_nonneg _) hx0))).1.differentiableAt (by norm_num)
      · simp only [hact, ite_false]
    let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast (k₀ + m)
    rw [e]
    exact Measurable.of_eval fun y => Measurable.ite (hAm m)
      ((hΦm y).comp ((hθm m).prodMk (hZm m))) measurable_const
  have hpast : ∀ m, gridPast (ι := ι) (n := n) (Ωs := Ωs) (k₀ + m) ≤ gridPast (k₀ + m + 1) :=
    fun m => gridPast_mono (Nat.le_succ _)
  have hLinmeas : ∀ m, Measurable[gridPast (k₀ + m + 1)] (Lin m) := fun m => by
    let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast (k₀ + m + 1)
    have hdr : Measurable fun ω : GridSpace ι n Ωs => drawAt ω (k₀ + m) := gap_drawAt_meas _
    rw [hLin]
    exact (((gap_boxInd_meas x).comp hdr).mul_const _).mul (Finset.measurable_sum _ fun y _ =>
      ((measurable_pi_apply y).comp ((hAmeas m).mono (hpast m) le_rfl)).mul
        ((measurable_pi_apply y).comp hdr))
  have hDmeas : ∀ m, Measurable[gridPast (k₀ + m + 1)] (D m) := fun m => by
    rw [hD]
    exact (gap_meas2 (F := fun t Z => F t (k₀ + m + 1) Z) (hFm _) (hθm (m + 1)) (hZm (m + 1))).sub
      (gap_meas2 (F := fun t Z => F t (k₀ + m + 1) Z) (hFm _) (hθm (m + 1))
        ((hZm m).mono (hpast m) le_rfl))
  -- one step of the process
  have hmove : ∀ m ω, frozenActive g γ (G (θ ω)) x k₀ z₀ m ω → (∀ y, |drawAt ω (k₀ + m) y| ≤ x) →
      Zs (m + 1) ω = Zs m ω + Real.sqrt (g.stepVarN γ (k₀ + m)) • drawAt ω (k₀ + m) :=
    fun m ω h1 h2 => by rw [hZs]; simp only [gap_move g γ (G (θ ω)) x k₀ z₀ ω m h1 h2]
  have hstay : ∀ m ω, ¬(frozenActive g γ (G (θ ω)) x k₀ z₀ m ω ∧ ∀ y, |drawAt ω (k₀ + m) y| ≤ x) →
      Zs (m + 1) ω = Zs m ω :=
    fun m ω h => by rw [hZs]; simp only [gap_stay g γ (G (θ ω)) x k₀ z₀ ω m h]
  -- the linear parts are at most `√v K x`
  have hLinle : ∀ m ω, |Lin m ω| ≤ Real.sqrt (g.stepVarN γ (k₀ + m)) * K * x := fun m ω => by
    have h0 : 0 ≤ Real.sqrt (g.stepVarN γ (k₀ + m)) * K * x :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hK) hx0
    rw [hLin]
    simp only [boxInd]
    split_ifs with hb
    · by_cases hact : frozenActive g γ (G (θ ω)) x k₀ z₀ m ω
      · simp only [hA, hact, ite_true]
        rw [one_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
        exact (gap_clm_box _ hx0 hb).trans
          (mul_le_mul_of_nonneg_right (hK1 ω m _ (hactG m ω hact)) hx0)
      · simp only [hA, hact, ite_false, zero_mul, Finset.sum_const_zero, mul_zero, abs_zero]
        exact h0
    · rw [zero_mul, zero_mul, abs_zero]
      exact h0
  -- the nonlinear part `X = D − Lin` is at most `K v x²/2`
  have hXle : ∀ m ω, |D m ω - Lin m ω| ≤ K * g.stepVarN γ (k₀ + m) * x ^ 2 / 2 := fun m ω => by
    have h0 : 0 ≤ K * g.stepVarN γ (k₀ + m) * x ^ 2 / 2 := by
      have := (hv (k₀ + m)).1
      positivity
    by_cases hab : frozenActive g γ (G (θ ω)) x k₀ z₀ m ω ∧ ∀ y, |drawAt ω (k₀ + m) y| ≤ x
    · have hp := resp_step_pathwise g hγ.le (G (θ ω)) hx0 k₀ z₀ (F (θ ω)) (U (θ ω)) (hU (θ ω))
        (fun k => (hF3 (θ ω) k).of_le (by norm_num)) m (hball ω m)
        (fun z hz z' hz' => (h3 ω _ z hz z' hz').2 2 (by simp)) ω hab.1 hab.2
      have eL : Lin m ω = Real.sqrt (g.stepVarN γ (k₀ + m)) *
          fderiv ℝ (F (θ ω) (k₀ + m + 1)) (Zs m ω) (drawAt ω (k₀ + m)) := by
        rw [hLin]
        simp only [hA, hab.1, ite_true, boxInd, hab.2, implies_true, ite_true, one_mul]
        rw [gap_clm_apply (fderiv ℝ (F (θ ω) (k₀ + m + 1)) (Zs m ω))]
      rw [hD, eL]
      simp only [hZs] at hp ⊢
      exact hp
    · rw [hD]
      simp only
      rw [hstay m ω hab, sub_self, zero_sub, abs_neg]
      have e : Lin m ω = 0 := by
        rw [hLin]
        by_cases hb : ∀ y, |drawAt ω (k₀ + m) y| ≤ x
        · have hact : ¬frozenActive g γ (G (θ ω)) x k₀ z₀ m ω := fun h => hab ⟨h, hb⟩
          simp only [hA, hact, ite_false, zero_mul, Finset.sum_const_zero, mul_zero]
        · simp only [boxInd, hb, ite_false, zero_mul]
      rw [e, abs_zero]
      exact h0
  -- integrability
  have hXint : ∀ m, Integrable (fun ω => D m ω - Lin m ω) μ := fun m =>
    Integrable.of_bound ((((hDmeas m).sub (hLinmeas m)).mono (gridPast_le _)
      le_rfl).aestronglyMeasurable) _
      (ae_of_all _ fun ω => (Real.norm_eq_abs _).le.trans (hXle m ω))
  have hLinint : ∀ m, Integrable (Lin m) μ := fun m =>
    Integrable.of_bound (((hLinmeas m).mono (gridPast_le _) le_rfl).aestronglyMeasurable) _
      (ae_of_all _ fun ω => (Real.norm_eq_abs _).le.trans (hLinle m ω))
  have hDint : ∀ m, Integrable (D m) μ := fun m =>
    ((hXint m).add (hLinint m)).congr (ae_of_all _ fun ω => by simp)
  -- the clipped conditional mean of the nonlinear part
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℝ, b = fun m => K * g.stepVarN γ (k₀ + m) * x ^ 2 / 2 := ⟨_, rfl⟩
  have hb0 : ∀ m, 0 ≤ b m := fun m => by
    rw [hb]; have := (hv (k₀ + m)).1; positivity
  obtain ⟨c, hc⟩ : ∃ c : ℕ → GridSpace ι n Ωs → ℝ, c = fun m ω =>
      max (-b m) (min (b m) (μ[fun ω => D m ω - Lin m ω | gridPast (k₀ + m)] ω)) := ⟨_, rfl⟩
  have hcmeas : ∀ m, Measurable[gridPast (k₀ + m)] (c m) := fun m => by
    let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast (k₀ + m)
    rw [hc]
    exact measurable_const.max (measurable_const.min stronglyMeasurable_condExp.measurable)
  have hcle : ∀ m ω, |c m ω| ≤ b m := fun m ω => by
    rw [hc, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith [hb0 m]) (min_le_left _ _)⟩
  have hcint : ∀ m, Integrable (c m) μ := fun m =>
    Integrable.of_bound (((hcmeas m).mono (gridPast_le _) le_rfl).aestronglyMeasurable) _
      (ae_of_all _ fun ω => (Real.norm_eq_abs _).le.trans (hcle m ω))
  have hclip : ∀ m, c m =ᵐ[μ] μ[fun ω => D m ω - Lin m ω | gridPast (k₀ + m)] := fun m => by
    have h := ae_bdd_abs_condExp_of_ae_bdd_abs (m := gridPast (k₀ + m)) (μ := μ)
      (ae_of_all μ fun ω => (show |D m ω - Lin m ω| ≤ b m by rw [hb]; exact hXle m ω))
    filter_upwards [h] with ω hω
    rw [hc]
    have h1 := abs_le.1 hω
    simp only
    rw [min_eq_right h1.2, max_eq_right h1.1]
  have hAbd : ∀ m ω y, |A m ω y| ≤ K := fun m ω y => by
    rw [hA]
    simp only
    split_ifs with hact
    · exact (gap_clm_coord _ y).trans (hK1 ω m _ (hactG m ω hact))
    · rw [abs_zero]; exact hK
  have hLin0 : ∀ m, μ[Lin m | gridPast (k₀ + m)] =ᵐ[μ] 0 := fun m => by
    have h := gap_lin_condExp P (k₀ + m) x (Real.sqrt (g.stepVarN γ (k₀ + m))) K (A m)
      (hAmeas m) (hAbd m)
    rw [hLin]
    exact h
  have hXD : ∀ m, μ[fun ω => D m ω - Lin m ω | gridPast (k₀ + m)] =ᵐ[μ]
      μ[D m | gridPast (k₀ + m)] - μ[Lin m | gridPast (k₀ + m)] := fun m =>
    condExp_sub (hDint m) (hLinint m) _
  have hcond : ∀ m, ∀ᵐ ω ∂μ, frozenActive g γ (G (θ ω)) x k₀ z₀ m ω →
      |μ[D m | gridPast (k₀ + m)] ω - g.stepVarN γ (k₀ + m) / 2 *
        laplacianAt (F (θ ω) (k₀ + m + 1)) (Zs m ω)| ≤ K * taylorErr d (g.stepVarN γ (k₀ + m)) x :=
    fun m => by
      have h := gap_condMean P g hγ G hG hx hK k₀ θ hθ z₀ hz₀ F hFm U hU hF3 m
        (fun ω => hball ω m) (fun ω z hz z' hz' => (h3 ω _ z hz z' hz').2)
      have e : (fun ω' => F (θ ω') (k₀ + m + 1) (frozenSeq g γ (G (θ ω')) x k₀ z₀ ω' (m + 1)).2 -
          F (θ ω') (k₀ + m + 1) (frozenSeq g γ (G (θ ω')) x k₀ z₀ ω' m).2) = D m := by
        rw [hD, hZs]
      rw [e] at h
      rw [hZs]
      exact h
  have hAE : ∀ᵐ ω ∂μ, ∀ m, c m ω = μ[D m | gridPast (k₀ + m)] ω ∧
      (frozenActive g γ (G (θ ω)) x k₀ z₀ m ω →
        |μ[D m | gridPast (k₀ + m)] ω - g.stepVarN γ (k₀ + m) / 2 *
          laplacianAt (F (θ ω) (k₀ + m + 1)) (Zs m ω)| ≤
            K * taylorErr d (g.stepVarN γ (k₀ + m)) x) := by
    refine ae_all_iff.2 fun m => ?_
    filter_upwards [hclip m, hXD m, hLin0 m, hcond m] with ω h1 h2 h3 h4
    refine ⟨?_, h4⟩
    rw [h1, h2, Pi.sub_apply, h3, Pi.zero_apply, sub_zero]
  -- the Azuma martingale of the nonlinear parts
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → GridSpace ι n Ωs → ℝ,
      Y = fun j ω => ∑ t ∈ Finset.range j, ((D t ω - Lin t ω) - c t ω) := ⟨_, rfl⟩
  have hYsucc : ∀ j ω, Y (j + 1) ω - Y j ω = (D j ω - Lin j ω) - c j ω := fun j ω => by
    rw [hY]; simp only [Finset.sum_range_succ, add_sub_cancel_left]
  have hYmeas : ∀ j, Measurable[gridPast (k₀ + j)] (Y j) := fun j => by
    let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast (k₀ + j)
    rw [hY]
    refine Finset.measurable_sum _ fun t ht => ?_
    have htj : k₀ + t + 1 ≤ k₀ + j := by have := Finset.mem_range.1 ht; omega
    exact (((hDmeas t).sub (hLinmeas t)).mono (gridPast_mono htj) le_rfl).sub
      ((hcmeas t).mono (gridPast_mono (by omega)) le_rfl)
  obtain ⟨cA, hcA⟩ : ∃ cA : ℕ → ℝ,
      cA = fun t => K * g.stepVarN γ (k₀ + t) * x ^ 2 + (if t = 0 then η else 0) := ⟨_, rfl⟩
  have hinc : ∀ j ω, |Y (j + 1) ω - Y j ω| ≤ cA j := fun j ω => by
    rw [hYsucc]
    have h1 := hXle j ω
    have h2 := hcle j ω
    have h3 : |(D j ω - Lin j ω) - c j ω| ≤ K * g.stepVarN γ (k₀ + j) * x ^ 2 := by
      refine (abs_sub _ _).trans ?_
      rw [hb] at h2
      linarith
    rw [hcA]
    simp only
    split_ifs <;> linarith
  have hmart : ∀ j, μ[fun ω => Y (j + 1) ω - Y j ω | gridPast (k₀ + j)] =ᵐ[μ] 0 := fun j => by
    have e : (fun ω => Y (j + 1) ω - Y j ω) = (fun ω => D j ω - Lin j ω) - c j :=
      funext fun ω => by rw [hYsucc]; rfl
    rw [e]
    refine (condExp_sub (hXint j) (hcint j) _).trans ?_
    rw [condExp_of_stronglyMeasurable (gridPast_le _) (hcmeas j).stronglyMeasurable (hcint j)]
    filter_upwards [hclip j] with ω h
    rw [Pi.sub_apply, h, sub_self, Pi.zero_apply]
  have hazuma := grid_condAzuma ι n Ωs P k₀ (n + 1) Y cA Aev hYmeas
    (fun ω => by rw [hY]; simp) hinc hmart hAev rA hrA
  -- the bracket of the nonlinear increments
  have hsumv : ∀ N : ℕ, ∑ t ∈ Finset.range N, g.stepVarN γ (k₀ + t) ≤ γ := fun N => by
    have := gap_sum_stepVar g hγ.le (Nat.le_add_right k₀ N)
    rwa [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left] at this
  have hSc : ∑ t ∈ Finset.range (n + 1), cA t ^ 2 ≤
      2 * K ^ 2 * x ^ 4 * γ ^ 2 * δ + 2 * η ^ 2 := by
    have hterm : ∀ t ∈ Finset.range (n + 1), cA t ^ 2 ≤
        2 * K ^ 2 * x ^ 4 * (γ * δ) * g.stepVarN γ (k₀ + t) + 2 * (if t = 0 then η ^ 2 else 0) :=
      fun t _ => by
        rw [hcA]
        simp only
        have hv1 := hv (k₀ + t)
        have hsq : g.stepVarN γ (k₀ + t) ^ 2 ≤ (γ * δ) * g.stepVarN γ (k₀ + t) := by
          rw [sq]; exact mul_le_mul_of_nonneg_right hv1.2 hv1.1
        have hK2 : 0 ≤ K ^ 2 * x ^ 4 := by positivity
        split_ifs
        · nlinarith [sq_nonneg (K * g.stepVarN γ (k₀ + t) * x ^ 2 - η),
            mul_le_mul_of_nonneg_left hsq hK2]
        · nlinarith [mul_le_mul_of_nonneg_left hsq hK2]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite_eq']
    simp only [Finset.mem_range, Nat.zero_lt_succ, ite_true]
    have := mul_le_mul_of_nonneg_left (hsumv (n + 1))
      (show 0 ≤ 2 * K ^ 2 * x ^ 4 * (γ * δ) by positivity)
    nlinarith
  refine ⟨Y, c, fun ω => by rw [hY]; simp, ?_, ?_⟩
  · rw [← ofReal_measureReal (μ := μ) (measure_ne_top μ (Aev ∩ {ω | ∃ j ≤ n + 1, rA ≤ |Y j ω|})),
      ← ofReal_measureReal (μ := μ) (measure_ne_top μ Aev), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (hazuma.trans ?_)
    refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_two
    rw [neg_div, neg_div, neg_le_neg_iff]
    have hScpos : 0 < ∑ t ∈ Finset.range (n + 1), cA t ^ 2 := by
      have h0 : cA 0 ^ 2 ≤ ∑ t ∈ Finset.range (n + 1), cA t ^ 2 :=
        Finset.single_le_sum (f := fun t => cA t ^ 2) (fun t _ => sq_nonneg _)
          (Finset.mem_range.2 (Nat.zero_lt_succ n))
      have h1 : 0 < cA 0 := by
        rw [hcA]; simp only [ite_true]
        have : 0 ≤ K * g.stepVarN γ (k₀ + 0) * x ^ 2 := by
          have := (hv (k₀ + 0)).1; positivity
        linarith
      nlinarith
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith)
  · filter_upwards [hAE] with ω hω
    intro m hact hbox
    obtain ⟨hc1, hc2⟩ := hω m
    have eL : Lin m ω = Real.sqrt (g.stepVarN γ (k₀ + m)) *
        fderiv ℝ (F (θ ω) (k₀ + m + 1)) (Zs m ω) (drawAt ω (k₀ + m)) := by
      rw [hLin]
      simp only [hA, hact, ite_true, boxInd, hbox, implies_true, ite_true, one_mul]
      rw [gap_clm_apply (fderiv ℝ (F (θ ω) (k₀ + m + 1)) (Zs m ω))]
    have hYs := hYsucc m ω
    have hZ : ∀ j, (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω j).2 = Zs j ω := fun j => by rw [hZs]
    simp only [hZ]
    refine ⟨?_, ?_⟩
    · have eD : D m ω = F (θ ω) (k₀ + m + 1) (Zs (m + 1) ω) - F (θ ω) (k₀ + m + 1) (Zs m ω) := by
        rw [hD]
      rw [← eD, ← eL]
      linarith
    · rw [hc1]
      exact hc2 hact

end Scalar

/-! ### Tools for the matrix martingale -/

/-- The `C³` bounds pass to `L ∘ f` for a real functional `L` of norm at most `1`. -/
private theorem gap_comp3 {f : (Site l → ℝ) → ℂ} {Z : Site l → ℝ} {K : ℝ} (L : ℂ →L[ℝ] ℝ)
    (hL : ‖L‖ ≤ 1)
    (hf : ContDiffAt ℝ 3 f Z ∧ ∀ i ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ i f Z‖ ≤ K) :
    ContDiffAt ℝ 3 (L ∘ f) Z ∧ ∀ i ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ i (L ∘ f) Z‖ ≤ K := by
  refine ⟨L.contDiff.contDiffAt.comp Z hf.1, fun i hi => ?_⟩
  have hi3 : (i : WithTop ℕ∞) ≤ 3 := by
    have := (Finset.mem_Icc.1 hi).2
    exact_mod_cast this
  refine (L.norm_iteratedFDeriv_comp_left hf.1 hi3).trans ?_
  have h := hf.2 i hi
  have := norm_nonneg (iteratedFDeriv ℝ i f Z)
  nlinarith [norm_nonneg L]

/-- The derivative of `L ∘ f`. -/
private theorem gap_fderiv_comp {f : (Site l → ℝ) → ℂ} {Z : Site l → ℝ} (L : ℂ →L[ℝ] ℝ)
    (hf : DifferentiableAt ℝ f Z) (h : Site l → ℝ) :
    fderiv ℝ (L ∘ f) Z h = L (fderiv ℝ f Z h) := by
  rw [fderiv_comp Z L.differentiableAt hf, ContinuousLinearMap.fderiv]
  rfl

/-- A complex-valued linear functional on `Site l → ℝ` in coordinates. -/
private theorem gap_clmC (L : (Site l → ℝ) →L[ℝ] ℂ) (ξ : Site l → ℝ) :
    L ξ = ∑ y, ((ξ y : ℝ) : ℂ) * L (Pi.single y 1) := by
  classical
  have e : ξ = ∑ y, ξ y • (Pi.single y 1 : Site l → ℝ) := by
    ext z
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [e]
  rw [map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_smul, Complex.real_smul]

/-- The window sum `∑_{j ∈ [k₀, u)} e^{2(s_{j+1} − s_{k₀} − t)}(s_{j+1} − s_j) ≤ e²` for steps
at most `1/2` and `s_u ≤ s_{k₀} + t + 1`. -/
private theorem gap_window (g : GridNodes n) {k₀ u : ℕ} (hku : k₀ ≤ u) {t : ℝ}
    (hu : gridTime g u ≤ gridTime g k₀ + t + 1)
    (hΔ : ∀ j, 0 ≤ gridTime g (j + 1) - gridTime g j ∧ gridTime g (j + 1) - gridTime g j ≤ 1 / 2) :
    ∑ j ∈ Finset.Ico k₀ u, Real.exp (2 * (gridTime g (j + 1) - gridTime g k₀ - t)) *
      (gridTime g (j + 1) - gridTime g j) ≤ Real.exp 2 := by
  have hterm : ∀ j, Real.exp (2 * (gridTime g (j + 1) - gridTime g k₀ - t)) *
      (gridTime g (j + 1) - gridTime g j) ≤
        Real.exp (2 * (gridTime g (j + 1) - gridTime g k₀ - t)) -
          Real.exp (2 * (gridTime g j - gridTime g k₀ - t)) := fun j => by
    obtain ⟨h0, h1⟩ := hΔ j
    set Δ := gridTime g (j + 1) - gridTime g j
    have e : Real.exp (2 * (gridTime g j - gridTime g k₀ - t)) =
        Real.exp (2 * (gridTime g (j + 1) - gridTime g k₀ - t)) * Real.exp (-(2 * Δ)) := by
      rw [← Real.exp_add]; congr 1; simp only [Δ]; ring
    rw [e]
    have h2 : Δ ≤ 1 - Real.exp (-(2 * Δ)) := by
      have h3 := Real.add_one_le_exp (2 * Δ)
      have h4 : Real.exp (-(2 * Δ)) * Real.exp (2 * Δ) = 1 := by
        rw [← Real.exp_add]; simp
      have h5 := Real.exp_pos (-(2 * Δ))
      nlinarith
    have := Real.exp_pos (2 * (gridTime g (j + 1) - gridTime g k₀ - t))
    nlinarith
  refine (Finset.sum_le_sum fun j _ => hterm j).trans ?_
  rw [Finset.sum_Ico_sub (fun j => Real.exp (2 * (gridTime g j - gridTime g k₀ - t))) hku]
  have h1 : Real.exp (2 * (gridTime g u - gridTime g k₀ - t)) ≤ Real.exp 2 :=
    Real.exp_le_exp.2 (by linarith)
  have h2 := Real.exp_pos (2 * (gridTime g k₀ - gridTime g k₀ - t))
  linarith

/-- The bracket of a family `B` within `ε` entrywise of a family `B₁` with bracket `β₁`. -/
private theorem gap_bracket_shift (B B1 : Site l → Matrix (Site l) (Site l) ℂ) {β1 ε : ℝ}
    (hε : ∀ y a b, ‖B y a b - B1 y a b‖ ≤ ε)
    (h1 : ∀ w : Site l → ℂ, ∑ y, ∑ p, ‖(B1 y *ᵥ w) p‖ ^ 2 ≤ β1 * ∑ p, ‖w p‖ ^ 2)
    (w : Site l → ℂ) :
    ∑ y, ∑ p, ‖(B y *ᵥ w) p‖ ^ 2 ≤
      (2 * β1 + 2 * (Fintype.card (Site l) : ℝ) ^ 3 * ε ^ 2) * ∑ p, ‖w p‖ ^ 2 := by
  set V : ℝ := (Fintype.card (Site l) : ℝ)
  have hd : ∀ y, ∑ p, ‖((B y - B1 y) *ᵥ w) p‖ ^ 2 ≤ (V * ε) ^ 2 * ∑ p, ‖w p‖ ^ 2 := fun y =>
    gap_lvl_entry (A := B y - B1 y) (fun a b => by rw [Matrix.sub_apply]; exact hε y a b) w
  have hp : ∀ y p, ‖(B y *ᵥ w) p‖ ^ 2 ≤
      2 * ‖(B1 y *ᵥ w) p‖ ^ 2 + 2 * ‖((B y - B1 y) *ᵥ w) p‖ ^ 2 := fun y p => by
    have e : (B y *ᵥ w) p = (B1 y *ᵥ w) p + ((B y - B1 y) *ᵥ w) p := by
      rw [sub_mulVec, Pi.sub_apply]; ring
    rw [e]
    have := norm_add_le ((B1 y *ᵥ w) p) (((B y - B1 y) *ᵥ w) p)
    nlinarith [norm_nonneg ((B1 y *ᵥ w) p + ((B y - B1 y) *ᵥ w) p),
      sq_nonneg (‖(B1 y *ᵥ w) p‖ - ‖((B y - B1 y) *ᵥ w) p‖), norm_nonneg ((B1 y *ᵥ w) p),
      norm_nonneg (((B y - B1 y) *ᵥ w) p)]
  calc ∑ y, ∑ p, ‖(B y *ᵥ w) p‖ ^ 2
      ≤ ∑ y, ∑ p, (2 * ‖(B1 y *ᵥ w) p‖ ^ 2 + 2 * ‖((B y - B1 y) *ᵥ w) p‖ ^ 2) :=
        Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun p _ => hp y p
    _ = 2 * (∑ y, ∑ p, ‖(B1 y *ᵥ w) p‖ ^ 2) + 2 * ∑ y, ∑ p, ‖((B y - B1 y) *ᵥ w) p‖ ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ 2 * (β1 * ∑ p, ‖w p‖ ^ 2) + 2 * ∑ _y : Site l, (V * ε) ^ 2 * ∑ p, ‖w p‖ ^ 2 := by
        gcongr with y
        · exact h1 w
        · exact hd y
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-- The coordinates of the gradient move by at most `Kρ` on a ball of radius `ρ` where the
second derivative is at most `K`. -/
private theorem gap_grad_diff {f : (Site l → ℝ) → ℂ} {Z Z' : Site l → ℝ} {ρ K : ℝ}
    (h3 : ∀ Z'' ∈ Metric.closedBall Z ρ, ContDiffAt ℝ 3 f Z'' ∧
      ∀ i ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ i f Z''‖ ≤ K)
    (hZ' : ‖Z' - Z‖ ≤ ρ) (y : Site l) :
    ‖fderiv ℝ f Z (Pi.single y 1) - fderiv ℝ f Z' (Pi.single y 1)‖ ≤ K * ρ := by
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans hZ'
  have hmem0 : Z ∈ Metric.closedBall Z ρ := Metric.mem_closedBall_self hρ
  have hmem1 : Z' ∈ Metric.closedBall Z ρ := by
    rw [Metric.mem_closedBall, dist_eq_norm]; exact hZ'
  have hK : 0 ≤ K := (norm_nonneg _).trans ((h3 Z hmem0).2 1 (by simp))
  have hmv := (convex_closedBall Z ρ).norm_image_sub_le_of_norm_fderiv_le
    (f := fderiv ℝ f) (C := K)
    (fun z hz => ((h3 z hz).1.fderiv_right (m := 2) (by norm_num)).differentiableAt
      (by norm_num))
    (fun z hz => by
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
      exact (h3 z hz).2 2 (by simp)) hmem0 hmem1
  have e : fderiv ℝ f Z (Pi.single y 1) - fderiv ℝ f Z' (Pi.single y 1) =
      (fderiv ℝ f Z - fderiv ℝ f Z') (Pi.single y 1) := rfl
  rw [e]
  refine ((fderiv ℝ f Z - fderiv ℝ f Z').le_opNorm _).trans ?_
  rw [norm_sub_rev]
  have h1 : ‖(Pi.single y 1 : Site l → ℝ)‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun z => ?_
    by_cases h : z = y
    · subst h; simp
    · simp [h]
  calc ‖fderiv ℝ f Z' - fderiv ℝ f Z‖ * ‖(Pi.single y 1 : Site l → ℝ)‖
      ≤ (K * ‖Z' - Z‖) * 1 := mul_le_mul hmv h1 (norm_nonneg _) (by positivity)
    _ ≤ K * ρ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hZ' hK

/-- The rate of one step: with `v/β ≤ 3Δ` and `v ≤ γδ`, a bracket at most `2C/β + 2S³(K√v x)²`
gives `v` times it at most `(6C + 2S³K²x²γ²δ)Δ`. -/
private theorem gap_rate (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ) {C S K x δ : ℝ} (hC : 0 ≤ C)
    (hS : 0 ≤ S) {j : ℕ}
    (hΔ : gridTime g (j + 1) - gridTime g j ≤ 1 / 2) (hv : g.stepVarN γ j ≤ γ * δ) :
    g.stepVarN γ j * (2 * (C / remVar γ (gridTime g (j + 1))) +
      2 * S ^ 3 * (K * (Real.sqrt (g.stepVarN γ j) * x)) ^ 2) ≤
      (6 * C + 2 * S ^ 3 * K ^ 2 * x ^ 2 * γ ^ 2 * δ) * (gridTime g (j + 1) - gridTime g j) := by
  obtain ⟨hv0, hvΔ⟩ := bgm_stepVar_le g hγ.le j
  have hdiv := gap_stepVar_div g hγ j hΔ
  have hsq : (K * (Real.sqrt (g.stepVarN γ j) * x)) ^ 2 = K ^ 2 * x ^ 2 * g.stepVarN γ j := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hv0]; ring
  have h1 := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ 2 * C)
  have hvv : g.stepVarN γ j * g.stepVarN γ j ≤
      γ * δ * (γ * (gridTime g (j + 1) - gridTime g j)) :=
    mul_le_mul hv hvΔ hv0 (hv0.trans hv)
  have h2 := mul_le_mul_of_nonneg_left hvv (by positivity : 0 ≤ 2 * S ^ 3 * K ^ 2 * x ^ 2)
  rw [hsq]
  calc g.stepVarN γ j * (2 * (C / remVar γ (gridTime g (j + 1))) +
        2 * S ^ 3 * (K ^ 2 * x ^ 2 * g.stepVarN γ j))
      = 2 * C * (g.stepVarN γ j / remVar γ (gridTime g (j + 1))) +
        2 * S ^ 3 * K ^ 2 * x ^ 2 * (g.stepVarN γ j * g.stepVarN γ j) := by ring
    _ ≤ 2 * C * (3 * (gridTime g (j + 1) - gridTime g j)) + 2 * S ^ 3 * K ^ 2 * x ^ 2 *
        (γ * δ * (γ * (gridTime g (j + 1) - gridTime g j))) := add_le_add h1 h2
    _ = _ := by ring

/-- The sum of the squared entries of a family `B` within `ε` entrywise of a family `B₁`. -/
private theorem gap_trace_shift (B B1 : Site l → Matrix (Site l) (Site l) ℂ) {β1 ε : ℝ}
    (hε : ∀ y a b, ‖B y a b - B1 y a b‖ ≤ ε)
    (h1 : ∑ y, ∑ a, ∑ b, ‖B1 y a b‖ ^ 2 ≤ β1) :
    ∑ y, ∑ a, ∑ b, ‖B y a b‖ ^ 2 ≤ 2 * β1 + 2 * (Fintype.card (Site l) : ℝ) ^ 3 * ε ^ 2 := by
  have hp : ∀ y a b, ‖B y a b‖ ^ 2 ≤ 2 * ‖B1 y a b‖ ^ 2 + 2 * ε ^ 2 := fun y a b => by
    have h2 : ‖B y a b‖ ≤ ‖B1 y a b‖ + ε := by
      have := norm_add_le (B1 y a b) (B y a b - B1 y a b)
      rw [add_sub_cancel] at this
      linarith [hε y a b]
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    nlinarith [sq_nonneg (‖B1 y a b‖ - ε)]
  calc ∑ y, ∑ a, ∑ b, ‖B y a b‖ ^ 2
      ≤ ∑ y, ∑ a, ∑ b, (2 * ‖B1 y a b‖ ^ 2 + 2 * ε ^ 2) :=
        Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
          hp y a b
    _ = (2 * ∑ y, ∑ a, ∑ b, ‖B1 y a b‖ ^ 2) +
        2 * (Fintype.card (Site l) : ℝ) ^ 3 * ε ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
        ring
    _ ≤ _ := by linarith

/-! ### The core -/

section Core

variable {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

open scoped Classical in
/-- The core of (15.7) [eq:analytic-short] on a grid, with the guard and the observable depending on
the history through a parameter `θ` of the past at the start node: an operator-valued observable
`F_k(θ, Z)` with `C³` entries, whose drift is `e^{−Δs}`-mean-reverting towards a matrix `W` of level
`X` up to `E_dΔs²`, and whose gradient has bracket at most `B_g/β` for `F` and `F*` and trace of the
bracket at most `H_g/β` on the guard. Relative to an event `A` of the past on which `F` starts at
level `q₀`, at every reached node of elapsed time `t ≤ T` the level is at most
`e^{−t}q₀ + (1 − e^{−t})X + r` plus the last-step, second-order and Taylor terms. The failure is the
exponential inequality with the trace on `⌊T⌋ + 1` weighted sums and the Azuma tail of the real
coordinates. -/
private theorem gap_core {Θ : Type*} [MeasurableSpace Θ] (P : ∀ k, Measure (Ωs k))
    [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ)
    (G : Θ → ℕ → Set (Site l → ℝ))
    (hG : ∀ k, MeasurableSet {p : Θ × (Site l → ℝ) | p.2 ∈ G p.1 k}) {x : ℝ} (hx : 1 ≤ x)
    {k₀ : ℕ} (hk₀ : k₀ ≤ n) (θ : GridSpace (Site l) n Ωs → Θ) (hθ : Measurable[gridPast k₀] θ)
    (z₀ : GridSpace (Site l) n Ωs → Site l → ℝ) (hz₀ : Measurable[gridPast k₀] z₀)
    (F : Θ → ℕ → (Site l → ℝ) → Matrix (Site l) (Site l) ℂ)
    (hFm : ∀ k a b, Measurable fun p : Θ × (Site l → ℝ) => F p.1 k p.2 a b)
    {K δ Ed Bg Hg b H r rA lam η T q₀ X : ℝ}
    (hK : 0 ≤ K) (hδ : g.mesh ≤ δ) (hδ1 : δ ≤ 1 / 2) (hBg : 0 ≤ Bg) (hHg : 0 ≤ Hg) (hb0 : 0 ≤ b)
    (hH0 : 0 ≤ H) (hr : 0 < r) (hrA : 0 < rA) (hlam : 0 < lam) (hη : 0 < η) (hq₀ : 0 ≤ q₀)
    (hX : 0 ≤ X) (hEd : 0 ≤ Ed)
    (hb2 : 6 * Bg + 2 * (Fintype.card (Site l) : ℝ) ^ 3 * K ^ 2 * x ^ 2 * γ ^ 2 * δ ≤
      2 / Real.exp 2 * b)
    (hH2 : 6 * Hg + 2 * (Fintype.card (Site l) : ℝ) ^ 3 * K ^ 2 * x ^ 2 * γ ^ 2 * δ ≤
      2 / Real.exp 2 * H)
    {A : Set (GridSpace (Site l) n Ωs)} (hA : MeasurableSet[gridPast k₀] A)
    (h0 : ∀ ω ∈ A, AnalyticGap (F (θ ω) k₀ (z₀ ω)) q₀)
    (h3 : ∀ ω k a b, ∀ Z ∈ G (θ ω) k,
      ∀ Z' ∈ Metric.closedBall Z (Real.sqrt (g.stepVarN γ k) * x),
      ContDiffAt ℝ 3 (fun Z'' => F (θ ω) (k + 1) Z'' a b) Z' ∧
        ∀ i ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ i (fun Z'' => F (θ ω) (k + 1) Z'' a b) Z'‖ ≤ K)
    (hdrift : ∀ ω k, ∀ Z ∈ G (θ ω) k, ∃ W, AnalyticGap W X ∧ ∀ a b,
      ‖F (θ ω) (k + 1) Z a b - F (θ ω) k Z a b +
          (((g.stepVarN γ k / 2 *
              laplacianAt (fun Z'' => (F (θ ω) (k + 1) Z'' a b).re) Z : ℝ) : ℂ) +
            ((g.stepVarN γ k / 2 *
              laplacianAt (fun Z'' => (F (θ ω) (k + 1) Z'' a b).im) Z : ℝ) : ℂ) * Complex.I) -
          ((1 - Real.exp (-(gridTime g (k + 1) - gridTime g k)) : ℝ) : ℂ) *
            (W a b - F (θ ω) k Z a b)‖ ≤
        Ed * (gridTime g (k + 1) - gridTime g k) ^ 2)
    (hgrad : ∀ ω k, k₀ ≤ k → ∀ Z ∈ G (θ ω) (k + 1), (∀ w : Site l → ℂ,
      ∑ y, ∑ p, ‖((of fun a b => fderiv ℝ (fun Z'' => F (θ ω) (k + 1) Z'' a b) Z
          (Pi.single y 1)) *ᵥ w) p‖ ^ 2 ≤ Bg / remVar γ (gridTime g (k + 1)) * ∑ p, ‖w p‖ ^ 2 ∧
      ∑ y, ∑ p, ‖((of fun a b => fderiv ℝ (fun Z'' => F (θ ω) (k + 1) Z'' a b) Z
          (Pi.single y 1))ᴴ *ᵥ w) p‖ ^ 2 ≤
        Bg / remVar γ (gridTime g (k + 1)) * ∑ p, ‖w p‖ ^ 2) ∧
      ∑ y, ∑ a, ∑ b, ‖fderiv ℝ (fun Z'' => F (θ ω) (k + 1) Z'' a b) Z (Pi.single y 1)‖ ^ 2 ≤
        Hg / remVar γ (gridTime g (k + 1))) :
    gridMeasure P (A ∩ {ω | ∃ j : ℕ, k₀ + j ≤ n ∧ gridTime g (k₀ + j) ≤ gridTime g k₀ + T ∧
      (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω j).1 = true ∧
      ¬ AnalyticGap (F (θ ω) (k₀ + j) (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω j).2)
        (Real.exp (-(gridTime g (k₀ + j) - gridTime g k₀)) * q₀ +
          (1 - Real.exp (-(gridTime g (k₀ + j) - gridTime g k₀))) * X + r +
          (Fintype.card (Site l) : ℝ) * (Real.sqrt (γ * δ) * K * x) +
          (Fintype.card (Site l) : ℝ) * (2 * (2 * rA)) +
          (Fintype.card (Site l) : ℝ) * ∑ k ∈ Finset.Ico k₀ n,
            (2 * (K * taylorErr (Fintype.card (Site l)) (g.stepVarN γ k) x) +
              Ed * (gridTime g (k + 1) - gridTime g k) ^ 2))}) ≤
      ENNReal.ofReal (((⌊T⌋₊ + 1 : ℕ) : ℝ) * (lam ^ 2 * H * 2 * Real.exp (lam ^ 2 * b * 2 / 2) /
        (Real.cosh (lam * r) - 1)) +
      2 * (Fintype.card (Site l) : ℝ) ^ 2 * (2 * Real.exp (-rA ^ 2 /
        (2 * (2 * K ^ 2 * x ^ 4 * γ ^ 2 * δ + 2 * η ^ 2))))) * gridMeasure P A := by
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  set μ := gridMeasure (ι := Site l) P with hμdef
  set V : ℝ := (Fintype.card (Site l) : ℝ) with hVdef
  have hV0 : 0 ≤ V := Nat.cast_nonneg _
  have hx0 : 0 ≤ x := by linarith
  have hδ0 : 0 ≤ δ := (bgm_step_le_mesh g n).trans hδ |>.trans' (by
    rw [sub_nonneg]; exact bgm_time_mono g (Nat.le_succ n))
  have hv : ∀ k, 0 ≤ g.stepVarN γ k ∧ g.stepVarN γ k ≤ γ * δ := fun k => by
    obtain ⟨h1, h2⟩ := bgm_stepVar_le g hγ.le k
    exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_left ((bgm_step_le_mesh g k).trans hδ) hγ.le)⟩
  have hΔ : ∀ k, 0 ≤ gridTime g (k + 1) - gridTime g k ∧
      gridTime g (k + 1) - gridTime g k ≤ δ := fun k =>
    ⟨sub_nonneg.2 (bgm_time_mono g (Nat.le_succ k)), (bgm_step_le_mesh g k).trans hδ⟩
  -- the process
  obtain ⟨Zs, hZs⟩ : ∃ Zs : ℕ → GridSpace (Site l) n Ωs → Site l → ℝ,
      Zs = fun m ω => (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).2 := ⟨_, rfl⟩
  have hZm : ∀ m, Measurable[gridPast (k₀ + m)] (Zs m) := fun m => by
    rw [hZs]; exact (gap_adapted g γ G hG x k₀ θ hθ z₀ hz₀ m).1
  have hAm : ∀ m, MeasurableSet[gridPast (k₀ + m)]
      {ω | frozenActive g γ (G (θ ω)) x k₀ z₀ m ω} :=
    fun m => (gap_adapted g γ G hG x k₀ θ hθ z₀ hz₀ m).2
  have hθm : ∀ m, Measurable[gridPast (k₀ + m)] θ := fun m =>
    hθ.mono (gridPast_mono (Nat.le_add_right k₀ m)) le_rfl
  have hactG : ∀ m ω, frozenActive g γ (G (θ ω)) x k₀ z₀ m ω → Zs m ω ∈ G (θ ω) (k₀ + m) :=
    fun m ω h => by rw [hZs]; exact h.2
  have hmove : ∀ m ω, frozenActive g γ (G (θ ω)) x k₀ z₀ m ω → (∀ y, |drawAt ω (k₀ + m) y| ≤ x) →
      Zs (m + 1) ω = Zs m ω + Real.sqrt (g.stepVarN γ (k₀ + m)) • drawAt ω (k₀ + m) :=
    fun m ω h1 h2 => by rw [hZs]; simp only [gap_move g γ (G (θ ω)) x k₀ z₀ ω m h1 h2]
  -- the real coordinates and their second-order parts
  set Lc : Bool → ℂ →L[ℝ] ℝ := fun t => if t then Complex.reCLM else Complex.imCLM with hLc
  have hLc1 : ∀ t, ‖Lc t‖ ≤ 1 := fun t => by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
    cases t
    · simpa [hLc] using Complex.abs_im_le_norm z
    · simpa [hLc] using Complex.abs_re_le_norm z
  set Fr : Site l × Site l × Bool → Θ → ℕ → (Site l → ℝ) → ℝ :=
    fun e t k => Lc e.2.2 ∘ fun Z => F t k Z e.1 e.2.1 with hFr
  have hFrm : ∀ e k, Measurable fun p : Θ × (Site l → ℝ) => Fr e p.1 k p.2 := fun e k =>
    (Lc e.2.2).continuous.measurable.comp (hFm k e.1 e.2.1)
  have h3r : ∀ e ω k, ∀ Z ∈ G (θ ω) k,
      ∀ Z' ∈ Metric.closedBall Z (Real.sqrt (g.stepVarN γ k) * x),
      ContDiffAt ℝ 3 (Fr e (θ ω) (k + 1)) Z' ∧
        ∀ i ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ i (Fr e (θ ω) (k + 1)) Z'‖ ≤ K :=
    fun e ω k Z hZ Z' hZ' => gap_comp3 (Lc e.2.2) (hLc1 _) (h3 ω k e.1 e.2.1 Z hZ Z' hZ')
  choose Y c hY0 hYbad hYae using fun e => gap_scalar P g hγ G hG hx k₀ θ hθ z₀ hz₀ (Fr e)
    (hFrm e) hK hδ hrA hη hA (h3r e)
  -- the gradient matrices, their truncation, and the linear parts
  obtain ⟨DF, hDF⟩ : ∃ DF : ℕ → GridSpace (Site l) n Ωs → Site l → Matrix (Site l) (Site l) ℂ,
      DF = fun m ω y => if frozenActive g γ (G (θ ω)) x k₀ z₀ m ω then
        of fun a b => fderiv ℝ (fun Z'' => F (θ ω) (k₀ + m + 1) Z'' a b) (Zs m ω) (Pi.single y 1)
      else 0 := ⟨_, rfl⟩
  obtain ⟨bm, hbm⟩ : ∃ bm : ℕ → ℝ, bm = fun m =>
      2 * (Bg / remVar γ (gridTime g (k₀ + m + 1))) +
        2 * V ^ 3 * (K * (Real.sqrt (g.stepVarN γ (k₀ + m)) * x)) ^ 2 := ⟨_, rfl⟩
  obtain ⟨tm, htm⟩ : ∃ tm : ℕ → ℝ, tm = fun m =>
      2 * (Hg / remVar γ (gridTime g (k₀ + m + 1))) +
        2 * V ^ 3 * (K * (Real.sqrt (g.stepVarN γ (k₀ + m)) * x)) ^ 2 := ⟨_, rfl⟩
  obtain ⟨Cnd, hCnd⟩ : ∃ Cnd : ℕ → GridSpace (Site l) n Ωs → Prop, Cnd = fun m ω =>
      (∀ w : Site l → ℂ, ∑ y, ∑ p, ‖(DF m ω y *ᵥ w) p‖ ^ 2 ≤ bm m * ∑ p, ‖w p‖ ^ 2 ∧
        ∑ y, ∑ p, ‖((DF m ω y)ᴴ *ᵥ w) p‖ ^ 2 ≤ bm m * ∑ p, ‖w p‖ ^ 2) ∧
        ∑ y, ∑ a, ∑ b, ‖DF m ω y a b‖ ^ 2 ≤ tm m := ⟨_, rfl⟩
  obtain ⟨DF', hDF'⟩ : ∃ DF' : ℕ → GridSpace (Site l) n Ωs → Site l → Matrix (Site l) (Site l) ℂ,
      DF' = fun m ω y => if Cnd m ω then DF m ω y else 0 := ⟨_, rfl⟩
  obtain ⟨Lin, hLin⟩ : ∃ Lin : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ,
      Lin = fun m ω => ((boxInd x (drawAt ω (k₀ + m)) * Real.sqrt (g.stepVarN γ (k₀ + m)) : ℝ) :
        ℂ) • ∑ y, ((drawAt ω (k₀ + m) y : ℝ) : ℂ) • DF m ω y := ⟨_, rfl⟩
  obtain ⟨Lin', hLin'⟩ : ∃ Lin' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ,
      Lin' = fun m ω => ((boxInd x (drawAt ω (k₀ + m)) * Real.sqrt (g.stepVarN γ (k₀ + m)) : ℝ) :
        ℂ) • ∑ y, ((drawAt ω (k₀ + m) y : ℝ) : ℂ) • DF' m ω y := ⟨_, rfl⟩
  have hDFm : ∀ m y, Measurable[gridPast (k₀ + m)] fun ω => DF m ω y := fun m y => by
    have hent : ∀ a b, ∃ Φ : Θ × (Site l → ℝ) → ℂ, Measurable Φ ∧ ∀ t Z,
        DifferentiableAt ℝ (fun Z'' => F t (k₀ + m + 1) Z'' a b) Z →
        Φ (t, Z) = fderiv ℝ (fun Z'' => F t (k₀ + m + 1) Z'' a b) Z (Pi.single y 1) :=
      fun a b => gap_fderiv_measC (fun t Z'' => F t (k₀ + m + 1) Z'' a b) (hFm _ a b) y
    choose Φ hΦm hΦ using hent
    have e : (fun ω => DF m ω y) = fun ω => if frozenActive g γ (G (θ ω)) x k₀ z₀ m ω then
        of (fun a b => Φ a b (θ ω, Zs m ω)) else 0 := by
      funext ω
      rw [hDF]
      by_cases hact : frozenActive g γ (G (θ ω)) x k₀ z₀ m ω
      · simp only [hact, ite_true]
        ext a b
        rw [of_apply, of_apply]
        refine (hΦ a b (θ ω) (Zs m ω) ?_).symm
        exact (h3 ω _ a b _ (hactG m ω hact) _ (Metric.mem_closedBall_self
          (mul_nonneg (Real.sqrt_nonneg _) hx0))).1.differentiableAt (by norm_num)
      · simp only [hact, ite_false]
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k₀ + m)
    rw [e]
    refine Measurable.ite (hAm m) (Matrix.measurable_iff.2 fun a b => ?_) measurable_const
    simp only [of_apply]
    exact (hΦm a b).comp ((hθm m).prodMk (hZm m))
  have hmv : ∀ m y (w : Site l → ℂ) (p : Site l),
      Measurable[gridPast (k₀ + m)] (fun ω => (DF m ω y *ᵥ w) p) ∧
      Measurable[gridPast (k₀ + m)] (fun ω => ((DF m ω y)ᴴ *ᵥ w) p) := fun m y w p => by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k₀ + m)
    have h := hDFm m y
    simp only [mulVec, dotProduct, conjTranspose_apply]
    exact ⟨Finset.measurable_sum _ fun q _ => h.eval_matrix.mul_const _,
      Finset.measurable_sum _ fun q _ =>
        (Complex.continuous_conj.measurable.comp h.eval_matrix).mul_const _⟩
  have hCndm : ∀ m, MeasurableSet[gridPast (k₀ + m)] {ω | Cnd m ω} := fun m => by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k₀ + m)
    have e : {ω | Cnd m ω} =
        ({ω | ∀ w : Site l → ℂ, ∑ y, ∑ p, ‖(DF m ω y *ᵥ w) p‖ ^ 2 ≤ bm m * ∑ p, ‖w p‖ ^ 2} ∩
        {ω | ∀ w : Site l → ℂ, ∑ y, ∑ p, ‖((DF m ω y)ᴴ *ᵥ w) p‖ ^ 2 ≤
          bm m * ∑ p, ‖w p‖ ^ 2}) ∩
        {ω | ∑ y, ∑ a, ∑ b, ‖DF m ω y a b‖ ^ 2 ≤ tm m} := by
      ext ω
      simp only [hCnd, Set.mem_ofPred_eq, Set.mem_inter_iff, forall_and]
    rw [e]
    have hg : ∀ w : Site l → ℂ, Measurable fun _ : GridSpace (Site l) n Ωs =>
        bm m * ∑ p, ‖w p‖ ^ 2 := fun w => measurable_const
    have hgc : ∀ _ω : GridSpace (Site l) n Ωs, Continuous fun w : Site l → ℂ =>
        bm m * ∑ p, ‖w p‖ ^ 2 := fun _ => by fun_prop
    refine MeasurableSet.inter (MeasurableSet.inter
      (gap_forall_measurable _ _ (fun w => ?_) hg (fun ω => ?_) hgc)
      (gap_forall_measurable _ _ (fun w => ?_) hg (fun ω => ?_) hgc))
      (measurableSet_le (Finset.measurable_sum _ fun y _ => Finset.measurable_sum _ fun a _ =>
        Finset.measurable_sum _ fun b _ => ((hDFm m y).eval_matrix.norm).pow_const 2)
        measurable_const)
    · exact Finset.measurable_sum _ fun y _ => Finset.measurable_sum _ fun p _ =>
        ((hmv m y w p).1.norm).pow_const 2
    · exact continuous_finsetSum _ fun y _ => continuous_finsetSum _ fun p _ =>
        ((continuous_apply p).comp (Continuous.matrix_mulVec continuous_const
          continuous_id)).norm.pow 2
    · exact Finset.measurable_sum _ fun y _ => Finset.measurable_sum _ fun p _ =>
        ((hmv m y w p).2.norm).pow_const 2
    · exact continuous_finsetSum _ fun y _ => continuous_finsetSum _ fun p _ =>
        ((continuous_apply p).comp (Continuous.matrix_mulVec continuous_const
          continuous_id)).norm.pow 2
  have hDF'm : ∀ m y, Measurable[gridPast (k₀ + m)] fun ω => DF' m ω y := fun m y => by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k₀ + m)
    rw [hDF']
    exact Measurable.ite (hCndm m) (hDFm m y) measurable_const
  -- the unit time windows
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℕ,
      u = fun t : ℕ => Nat.findGreatest (fun k => gridTime g k ≤ gridTime g k₀ + (t : ℝ)) n :=
    ⟨_, rfl⟩
  have hP0 : ∀ t : ℕ, gridTime g k₀ ≤ gridTime g k₀ + t := fun t => by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  have hku : ∀ t, k₀ ≤ u t := fun t => by rw [hu]; exact Nat.le_findGreatest hk₀ (hP0 t)
  have hun : ∀ t, u t ≤ n := fun t => by rw [hu]; exact Nat.findGreatest_le n
  have huT : ∀ t : ℕ, gridTime g (u t) ≤ gridTime g k₀ + t := fun t => by
    rw [hu]
    exact Nat.findGreatest_spec (P := fun k => gridTime g k ≤ gridTime g k₀ + (t : ℝ)) hk₀
      (hP0 t)
  obtain ⟨Bt, hBt⟩ : ∃ Bt : ℕ → ℕ → Site l → GridSpace (Site l) n Ωs →
      Matrix (Site l) (Site l) ℂ, Bt = fun t j y ω => if k₀ ≤ j ∧ j < u (t + 1) then
        ((Real.exp (gridTime g (j + 1) - gridTime g k₀ - t) : ℝ) : ℂ) • DF' (j - k₀) ω y
      else 0 := ⟨_, rfl⟩
  have hBtm : ∀ t j y, Measurable[gridPast j] (Bt t j y) := fun t j y => by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast j
    rw [hBt]
    by_cases h : k₀ ≤ j ∧ j < u (t + 1)
    · simp only [h, and_self, ite_true]
      have hm := hDF'm (j - k₀) y
      rw [Nat.add_sub_cancel' h.1] at hm
      refine Matrix.measurable_iff.2 fun a b => ?_
      simp only [Matrix.smul_apply, smul_eq_mul]
      exact measurable_const.mul hm.eval_matrix
    · simp only [h, ite_false]
      exact measurable_const
  -- the brackets of the windows
  have hβp : ∀ j, 0 < remVar γ (gridTime g j) := fun j => mul_pos hγ (Real.exp_pos _)
  have hΔ12 : ∀ j, 0 ≤ gridTime g (j + 1) - gridTime g j ∧
      gridTime g (j + 1) - gridTime g j ≤ 1 / 2 := fun j => ⟨(hΔ j).1, (hΔ j).2.trans hδ1⟩
  have hbm0 : ∀ m, 0 ≤ bm m := fun m => by
    rw [hbm]; have := hβp (k₀ + m + 1); positivity
  have htm0 : ∀ m, 0 ≤ tm m := fun m => by
    rw [htm]; have := hβp (k₀ + m + 1); positivity
  have hDF'b : ∀ m ω, (∀ w : Site l → ℂ,
      ∑ y, ∑ p, ‖(DF' m ω y *ᵥ w) p‖ ^ 2 ≤ bm m * ∑ p, ‖w p‖ ^ 2 ∧
      ∑ y, ∑ p, ‖((DF' m ω y)ᴴ *ᵥ w) p‖ ^ 2 ≤ bm m * ∑ p, ‖w p‖ ^ 2) ∧
      ∑ y, ∑ a, ∑ b, ‖DF' m ω y a b‖ ^ 2 ≤ tm m := fun m ω => by
    by_cases hc : Cnd m ω
    · simp only [hDF', hc, ite_true]
      rw [hCnd] at hc
      exact hc
    · simp only [hDF', hc, ite_false, conjTranspose_zero, zero_mulVec, Pi.zero_apply,
        Matrix.zero_apply, norm_zero]
      norm_num
      exact ⟨fun w => mul_nonneg (hbm0 m) (Finset.sum_nonneg fun _ _ => sq_nonneg _), htm0 m⟩
  -- the clock of the window `t`
  obtain ⟨wt, hwt⟩ : ∃ wt : ℕ → ℕ → ℝ, wt = fun t j => if k₀ ≤ j ∧ j < u (t + 1) then
      2 / Real.exp 2 * (Real.exp (gridTime g (j + 1) - gridTime g k₀ - t) ^ 2 *
        (gridTime g (j + 1) - gridTime g j)) else 0 := ⟨_, rfl⟩
  have hwt0 : ∀ t j, 0 ≤ wt t j := fun t j => by
    rw [hwt]
    simp only
    split_ifs
    · have := (hΔ j).1
      positivity
    · exact le_rfl
  have hwtℓ : ∀ t, ∑ j ∈ Finset.Ico k₀ (u (t + 1)), wt t j ≤ 2 := fun t => by
    have hw := gap_window g (hku (t + 1)) (t := (t : ℝ)) (by
      have h2 := huT (t + 1); push_cast at h2; linarith) hΔ12
    have e : ∑ j ∈ Finset.Ico k₀ (u (t + 1)), wt t j = 2 / Real.exp 2 *
        ∑ j ∈ Finset.Ico k₀ (u (t + 1)), Real.exp (2 * (gridTime g (j + 1) - gridTime g k₀ - t)) *
          (gridTime g (j + 1) - gridTime g j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : k₀ ≤ j ∧ j < u (t + 1) := Finset.mem_Ico.1 hj
      simp only [hwt, hj', and_self, ite_true]
      rw [← Real.exp_natCast_mul]
      norm_num
    rw [e]
    refine (mul_le_mul_of_nonneg_left hw (by positivity)).trans (le_of_eq ?_)
    exact div_mul_cancel₀ _ (Real.exp_pos 2).ne'
  -- the rates on the step `j`
  have hratej : ∀ j, k₀ ≤ j → g.stepVarN γ j * bm (j - k₀) ≤
      2 / Real.exp 2 * b * (gridTime g (j + 1) - gridTime g j) ∧
      g.stepVarN γ j * tm (j - k₀) ≤
        2 / Real.exp 2 * H * (gridTime g (j + 1) - gridTime g j) := fun j hj => by
    have hkj : k₀ + (j - k₀) = j := Nat.add_sub_cancel' hj
    have hvj := (bgm_stepVar_le g hγ.le j).2
    simp only [hbm, htm, hkj]
    exact ⟨(gap_rate g hγ hBg (by positivity) (hΔ12 j).2 (hv j).2).trans
        (mul_le_mul_of_nonneg_right hb2 (hΔ j).1),
      (gap_rate g hγ hHg (by positivity) (hΔ12 j).2 (hv j).2).trans
        (mul_le_mul_of_nonneg_right hH2 (hΔ j).1)⟩
  have hsm : ∀ (c : ℝ) (M : Matrix (Site l) (Site l) ℂ) (w : Site l → ℂ),
      ∑ p, ‖((((c : ℝ) : ℂ) • M) *ᵥ w) p‖ ^ 2 = c ^ 2 * ∑ p, ‖(M *ᵥ w) p‖ ^ 2 ∧
      ∑ p, ‖((((c : ℝ) : ℂ) • M)ᴴ *ᵥ w) p‖ ^ 2 = c ^ 2 * ∑ p, ‖(Mᴴ *ᵥ w) p‖ ^ 2 :=
    fun c M w => by
      rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
      constructor <;>
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [smul_mulVec, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, mul_pow, sq_abs]
  have hcomb : ∀ {v S β E W B Δ : ℝ}, 0 ≤ v → S ≤ β * W → v * β ≤ 2 / Real.exp 2 * B * Δ →
      0 ≤ W → v * (E ^ 2 * S) ≤ B * (2 / Real.exp 2 * (E ^ 2 * Δ)) * W :=
    fun {v S β E W B Δ} hv0 hS hvβ hW => by
      calc v * (E ^ 2 * S) ≤ v * (E ^ 2 * (β * W)) := by gcongr
        _ = E ^ 2 * W * (v * β) := by ring
        _ ≤ E ^ 2 * W * (2 / Real.exp 2 * B * Δ) := by gcongr
        _ = _ := by ring
  -- the exponential inequality with the trace for the weighted sum of the window `t`
  have hdil : ∀ t : ℕ, μ (A ∩ {ω | ∃ k, k₀ ≤ k ∧ k ≤ u (t + 1) ∧ ¬ ∀ v : Site l → ℂ,
      ∑ p, ‖(gaussSum g γ x (Bt t) k₀ k ω *ᵥ v) p‖ ^ 2 ≤ r ^ 2 * ∑ p, ‖v p‖ ^ 2}) ≤
      ENNReal.ofReal (lam ^ 2 * H * 2 * Real.exp (lam ^ 2 * b * 2 / 2) /
        (Real.cosh (lam * r) - 1)) * μ A := fun t => by
    have hW0 : ∀ v : Site l → ℂ, 0 ≤ ∑ p, ‖v p‖ ^ 2 := fun v =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h := trace_maximal_windows P g (x := x) hγ (Bt t) (hBtm t) 1
      (fun i => if i = 0 then k₀ else u (t + 1))
      (monotone_nat_of_le_succ fun i => by
        simp only [Nat.succ_ne_zero, ite_false]
        split_ifs
        exacts [hku _, le_rfl]) (hun (t + 1)) hA (wt t) (hwt0 t) (b := b) (H := H) (ℓ := 2)
      (r := r) (lam := lam) hb0 hH0 hr hlam
      (fun j ω v hj => by
        have hj : k₀ ≤ j := hj
        rw [hBt, hwt]
        by_cases hc : k₀ ≤ j ∧ j < u (t + 1)
        · simp only [hc, and_self, ite_true]
          simp only [(hsm _ _ _).1, ← Finset.mul_sum]
          exact hcomb (hv j).1 ((hDF'b (j - k₀) ω).1 v).1 (hratej j hj).1 (hW0 v)
        · simp [hc])
      (fun j ω v hj => by
        have hj : k₀ ≤ j := hj
        rw [hBt, hwt]
        by_cases hc : k₀ ≤ j ∧ j < u (t + 1)
        · simp only [hc, and_self, ite_true]
          simp only [(hsm _ _ _).2, ← Finset.mul_sum]
          exact hcomb (hv j).1 ((hDF'b (j - k₀) ω).1 v).2 (hratej j hj).1 (hW0 v)
        · simp [hc])
      (fun j ω hj => by
        have hj : k₀ ≤ j := hj
        rw [hBt, hwt]
        by_cases hc : k₀ ≤ j ∧ j < u (t + 1)
        · simp only [hc, and_self, ite_true, Matrix.smul_apply, smul_eq_mul, norm_mul,
            Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum]
          have h1 := hcomb (E := Real.exp (gridTime g (j + 1) - gridTime g k₀ - t)) (hv j).1
            ((hDF'b (j - k₀) ω).2.trans (mul_one _).ge) (hratej j hj).2 zero_le_one
          rwa [mul_one] at h1
        · simp [hc])
      (fun i hi => by
        obtain rfl : i = 0 := by omega
        exact hwtℓ t)
    rw [Nat.cast_one, one_mul] at h
    refine (measure_mono ?_).trans h
    rintro ω ⟨hωA, k, h1, h2, h3⟩
    exact ⟨hωA, 0, Nat.zero_lt_one, k, h1, h2, h3⟩
  -- the bad events
  set B1 : Set (GridSpace (Site l) n Ωs) := ⋃ t ∈ Finset.range (⌊T⌋₊ + 1),
    A ∩ {ω | ∃ k, k₀ ≤ k ∧ k ≤ u (t + 1) ∧ ¬ ∀ v : Site l → ℂ,
      ∑ p, ‖(gaussSum g γ x (Bt t) k₀ k ω *ᵥ v) p‖ ^ 2 ≤ r ^ 2 * ∑ p, ‖v p‖ ^ 2} with hB1
  set B2 : Set (GridSpace (Site l) n Ωs) :=
    ⋃ e : Site l × Site l × Bool, A ∩ {ω | ∃ j ≤ n + 1, rA ≤ |Y e j ω|} with hB2
  set B3 : Set (GridSpace (Site l) n Ωs) := {ω | ¬ ∀ e : Site l × Site l × Bool, ∀ m,
    frozenActive g γ (G (θ ω)) x k₀ z₀ m ω → (∀ y, |drawAt ω (k₀ + m) y| ≤ x) →
      Fr e (θ ω) (k₀ + m + 1) (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω (m + 1)).2 -
          Fr e (θ ω) (k₀ + m + 1) (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).2 =
        Real.sqrt (g.stepVarN γ (k₀ + m)) * fderiv ℝ (Fr e (θ ω) (k₀ + m + 1))
          (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).2 (drawAt ω (k₀ + m)) + (Y e (m + 1) ω - Y e m ω) +
          c e m ω ∧
      |c e m ω - g.stepVarN γ (k₀ + m) / 2 *
        laplacianAt (Fr e (θ ω) (k₀ + m + 1)) (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).2| ≤
          K * taylorErr (Fintype.card (Site l)) (g.stepVarN γ (k₀ + m)) x} with hB3
  have hμB3 : μ B3 = 0 := ae_iff.1 (ae_all_iff.2 hYae)
  have hcosh : 0 ≤ Real.cosh (lam * r) - 1 := sub_nonneg.2 (Real.one_le_cosh _)
  have hq1 : 0 ≤ lam ^ 2 * H * 2 * Real.exp (lam ^ 2 * b * 2 / 2) / (Real.cosh (lam * r) - 1) := by
    positivity
  have hμB1 : μ B1 ≤ ENNReal.ofReal (((⌊T⌋₊ + 1 : ℕ) : ℝ) *
      (lam ^ 2 * H * 2 * Real.exp (lam ^ 2 * b * 2 / 2) / (Real.cosh (lam * r) - 1))) * μ A := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_sum fun t _ => hdil t).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    exact (mul_assoc _ _ _).ge
  have hμB2 : μ B2 ≤ ENNReal.ofReal (2 * V ^ 2 * (2 * Real.exp (-rA ^ 2 /
      (2 * (2 * K ^ 2 * x ^ 4 * γ ^ 2 * δ + 2 * η ^ 2))))) * μ A := by
    refine (measure_iUnion_fintype_le _ _).trans ?_
    refine (Finset.sum_le_sum fun e _ => hYbad e).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : ((Fintype.card (Site l × Site l × Bool) : ℕ) : ℝ) = 2 * V ^ 2 := by
      simp only [Fintype.card_prod, Fintype.card_bool, hVdef]
      push_cast
      ring
    rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hcard]
  have hfin : μ (B1 ∪ B2 ∪ B3) ≤ ENNReal.ofReal (((⌊T⌋₊ + 1 : ℕ) : ℝ) *
      (lam ^ 2 * H * 2 * Real.exp (lam ^ 2 * b * 2 / 2) / (Real.cosh (lam * r) - 1)) +
      2 * V ^ 2 * (2 * Real.exp (-rA ^ 2 /
        (2 * (2 * K ^ 2 * x ^ 4 * γ ^ 2 * δ + 2 * η ^ 2))))) * μ A := by
    refine (measure_union_le _ _).trans ?_
    rw [hμB3, add_zero, ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) hq1) (by positivity),
      add_mul]
    exact (measure_union_le _ _).trans (add_le_add hμB1 hμB2)
  refine le_trans (measure_mono fun ω hω => ?_) hfin
  obtain ⟨hωA, J, hJn, hJT, halive, hgap⟩ := hω
  by_contra hnot
  simp only [Set.mem_union, not_or] at hnot
  obtain ⟨⟨hω1, hω2⟩, hω3⟩ := hnot
  apply hgap
  -- the good event
  have hpath := gap_alive g γ (G (θ ω)) x k₀ z₀ ω J halive
  have hZj : ∀ m, (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).2 = Zs m ω := fun m => by rw [hZs]
  have hgood1 : ∀ t < ⌊T⌋₊ + 1, ∀ k, k₀ ≤ k → k ≤ u (t + 1) →
      AnalyticGap (gaussSum g γ x (Bt t) k₀ k ω) r := fun t ht k hk hku' => by
    by_contra h
    exact hω1 (Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 ht)) ⟨hωA, k, hk, hku', h⟩)
  have hgood2 : ∀ e, ∀ j ≤ n + 1, |Y e j ω| < rA := fun e j hj =>
    not_le.1 fun h => hω2 (Set.mem_iUnion.2 ⟨e, hωA, j, hj, h⟩)
  have hgood3 := not_not.1 hω3
  simp only [hZj] at hgood3
  rw [hZj]
  -- the pathwise recursion
  set W : ℕ → Matrix (Site l) (Site l) ℂ := fun m => if h : Zs m ω ∈ G (θ ω) (k₀ + m) then
    Classical.choose (hdrift ω (k₀ + m) (Zs m ω) h) else 0 with hWdef
  set Ym : ℕ → Matrix (Site l) (Site l) ℂ := fun m => of fun a b =>
    ((Y (a, b, true) (m + 1) ω - Y (a, b, true) m ω : ℝ) : ℂ) +
      ((Y (a, b, false) (m + 1) ω - Y (a, b, false) m ω : ℝ) : ℂ) * Complex.I with hYm
  set Q : ℕ → Matrix (Site l) (Site l) ℂ := fun m => F (θ ω) (k₀ + m) (Zs m ω) with hQ
  set Em : ℕ → Matrix (Site l) (Site l) ℂ := fun m => Q (m + 1) -
    (((Real.exp (-(gridTime g (k₀ + (m + 1)) - gridTime g (k₀ + m))) : ℝ) : ℂ) • Q m +
      ((1 - Real.exp (-(gridTime g (k₀ + (m + 1)) - gridTime g (k₀ + m))) : ℝ) : ℂ) • W m +
      Lin m ω + Ym m) with hEm
  have hQ0 : AnalyticGap (Q 0) q₀ := by
    have e : Zs 0 ω = z₀ ω := by rw [hZs]; rfl
    simp only [hQ, Nat.add_zero, e]
    exact h0 ω hωA
  have hW : ∀ m < J, AnalyticGap (W m) X := fun m hm => by
    have hG' := hactG m ω (hpath m hm).1
    simp only [hWdef, hG', dite_true]
    exact (Classical.choose_spec (hdrift ω (k₀ + m) (Zs m ω) hG')).1
  have hL : AnalyticGap (∑ m ∈ Finset.range J,
      ((Real.exp (-(gridTime g (k₀ + J) - gridTime g (k₀ + (m + 1)))) : ℝ) : ℂ) • Lin' m ω) r := by
    set t := ⌊gridTime g (k₀ + J) - gridTime g k₀⌋₊ with htdef
    have hτ0 : 0 ≤ gridTime g (k₀ + J) - gridTime g k₀ :=
      sub_nonneg.2 (bgm_time_mono g (Nat.le_add_right k₀ J))
    have htT : t < ⌊T⌋₊ + 1 := Nat.lt_succ_of_le (Nat.floor_le_floor (by
      linarith))
    have htle : (t : ℝ) ≤ gridTime g (k₀ + J) - gridTime g k₀ := Nat.floor_le hτ0
    have hJu : k₀ + J ≤ u (t + 1) := by
      rw [hu]
      refine Nat.le_findGreatest hJn ?_
      have := Nat.lt_floor_add_one (gridTime g (k₀ + J) - gridTime g k₀)
      push_cast
      linarith
    have hN := hgood1 t htT (k₀ + J) (Nat.le_add_right _ _) hJu
    have hs := gap_lvl_smul (Real.exp (-(gridTime g (k₀ + J) - gridTime g k₀ - t))) hN
    rw [abs_of_pos (Real.exp_pos _)] at hs
    have heq : ∑ m ∈ Finset.range J,
        ((Real.exp (-(gridTime g (k₀ + J) - gridTime g (k₀ + (m + 1)))) : ℝ) : ℂ) • Lin' m ω =
        ((Real.exp (-(gridTime g (k₀ + J) - gridTime g k₀ - t)) : ℝ) : ℂ) •
          gaussSum g γ x (Bt t) k₀ (k₀ + J) ω := by
      rw [gaussSum, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, Finset.smul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm' := Finset.mem_range.1 hm
      have hc : k₀ ≤ k₀ + m ∧ k₀ + m < u (t + 1) := ⟨Nat.le_add_right _ _, by omega⟩
      simp only [hBt, hc, and_self, ite_true, Nat.add_sub_cancel_left, smul_smul,
        Finset.smul_sum, hLin']
      refine Finset.sum_congr rfl fun y _ => ?_
      congr 1
      have hidx : k₀ + (m + 1) = k₀ + m + 1 := (Nat.add_assoc _ _ _).symm
      have he : Real.exp (-(gridTime g (k₀ + J) - gridTime g (k₀ + (m + 1)))) =
          Real.exp (-(gridTime g (k₀ + J) - gridTime g k₀ - t)) *
            Real.exp (gridTime g (k₀ + m + 1) - gridTime g k₀ - t) := by
        rw [← Real.exp_add, hidx]; congr 1; ring
      rw [he, Complex.ofReal_mul]
      ring
    rw [heq]
    refine bgm_gap_mono (by positivity) ?_ hs
    calc Real.exp (-(gridTime g (k₀ + J) - gridTime g k₀ - t)) * r ≤ 1 * r :=
          mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.2 (by linarith)) hr.le
      _ = r := one_mul r
  have hLL : ∀ m, m + 1 < J → Lin m ω = Lin' m ω := fun m hm => by
    have hp0 := hpath m (by omega)
    have hp1 := hpath (m + 1) hm
    have hZG := hactG m ω hp0.1
    have hZG1 : Zs (m + 1) ω ∈ G (θ ω) (k₀ + m + 1) := hactG (m + 1) ω hp1.1
    have hstep : ‖Zs (m + 1) ω - Zs m ω‖ ≤ Real.sqrt (g.stepVarN γ (k₀ + m)) * x := by
      rw [hZs]; exact frozenSeq_step_le g γ (G (θ ω)) hx0 k₀ z₀ ω m
    set B1 : Site l → Matrix (Site l) (Site l) ℂ := fun y => of fun a b =>
      fderiv ℝ (fun Z'' => F (θ ω) (k₀ + m + 1) Z'' a b) (Zs (m + 1) ω) (Pi.single y 1) with hB1def
    have hdiff : ∀ y a b, ‖DF m ω y a b - B1 y a b‖ ≤
        K * (Real.sqrt (g.stepVarN γ (k₀ + m)) * x) := fun y a b => by
      simp only [hDF, hp0.1, ite_true, of_apply, hB1def]
      exact gap_grad_diff (fun Z'' hZ'' => h3 ω (k₀ + m) a b (Zs m ω) hZG Z'' hZ'') hstep y
    obtain ⟨hg, hgt⟩ := hgrad ω (k₀ + m) (Nat.le_add_right _ _) (Zs (m + 1) ω) hZG1
    have hc : Cnd m ω := by
      rw [hCnd]
      refine ⟨fun w => ⟨?_, ?_⟩, ?_⟩
      · have := gap_bracket_shift (DF m ω) B1 hdiff (fun w => (hg w).1) w
        rw [hbm]
        exact this
      · have := gap_bracket_shift (fun y => (DF m ω y)ᴴ) (fun y => (B1 y)ᴴ)
          (fun y a b => by
            rw [conjTranspose_apply, conjTranspose_apply, ← star_sub, norm_star]
            exact hdiff y b a) (fun w => (hg w).2) w
        rw [hbm]
        exact this
      · have := gap_trace_shift (DF m ω) B1 hdiff hgt
        rw [htm]
        exact this
    simp only [hLin, hLin', hDF', hc, ite_true]
  have hLin'eq : ∀ m, Lin' m ω = Lin m ω ∨ Lin' m ω = 0 := fun m => by
    by_cases hc : Cnd m ω
    · left; simp only [hLin', hLin, hDF', hc, ite_true]
    · right; simp only [hLin', hDF', hc, ite_false, smul_zero, Finset.sum_const_zero]
  have hLinact : ∀ m a b, frozenActive g γ (G (θ ω)) x k₀ z₀ m ω →
      (∀ y, |drawAt ω (k₀ + m) y| ≤ x) →
      Lin m ω a b = ((Real.sqrt (g.stepVarN γ (k₀ + m)) : ℝ) : ℂ) *
        fderiv ℝ (fun Z'' => F (θ ω) (k₀ + m + 1) Z'' a b) (Zs m ω) (drawAt ω (k₀ + m)) :=
    fun m a b hact hbox => by
      simp only [hLin, hDF, hact, ite_true, boxInd, hbox, implies_true, one_mul,
        Matrix.smul_apply, Matrix.sum_apply, of_apply, smul_eq_mul]
      rw [gap_clmC]
  have hLinle : ∀ m a b, ‖Lin m ω a b‖ ≤ Real.sqrt (g.stepVarN γ (k₀ + m)) * K * x :=
    fun m a b => by
      have h0 : 0 ≤ Real.sqrt (g.stepVarN γ (k₀ + m)) * K * x := by positivity
      by_cases hab : frozenActive g γ (G (θ ω)) x k₀ z₀ m ω ∧ ∀ y, |drawAt ω (k₀ + m) y| ≤ x
      · rw [hLinact m a b hab.1 hab.2, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
        have hZG := hactG m ω hab.1
        have hK1 := (h3 ω (k₀ + m) a b (Zs m ω) hZG (Zs m ω)
          (Metric.mem_closedBall_self (by positivity))).2 1 (by simp)
        rw [norm_iteratedFDeriv_one] at hK1
        have hd : ‖drawAt ω (k₀ + m)‖ ≤ x :=
          (pi_norm_le_iff_of_nonneg hx0).2 fun y => (Real.norm_eq_abs _).le.trans (hab.2 y)
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul hK1 hd (norm_nonneg _) hK)
      · have e : Lin m ω a b = 0 := by
          by_cases hbox : ∀ y, |drawAt ω (k₀ + m) y| ≤ x
          · have hact : ¬frozenActive g γ (G (θ ω)) x k₀ z₀ m ω := fun h => hab ⟨h, hbox⟩
            simp [hLin, hDF, hact]
          · rw [hLin]
            simp only [boxInd, hbox, ite_false, zero_mul, Complex.ofReal_zero, zero_smul,
              Matrix.zero_apply]
        rw [e, norm_zero]
        exact h0
  have hLL' : ∀ a b, ‖(Lin (J - 1) ω - Lin' (J - 1) ω) a b‖ ≤ Real.sqrt (γ * δ) * K * x :=
    fun a b => by
      have h1 : Real.sqrt (g.stepVarN γ (k₀ + (J - 1))) * K * x ≤ Real.sqrt (γ * δ) * K * x :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (Real.sqrt_le_sqrt (hv _).2) hK) hx0
      rcases hLin'eq (J - 1) with h | h
      · rw [h, sub_self, Matrix.zero_apply, norm_zero]
        exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hK) hx0
      · rw [h, sub_zero]
        exact (hLinle (J - 1) a b).trans h1
  have hYb : ∀ k ≤ J, ∀ a b, ‖(∑ m ∈ Finset.range k, Ym m) a b‖ ≤ 2 * rA := fun k hk a b => by
    have e : (∑ m ∈ Finset.range k, Ym m) a b =
        ((Y (a, b, true) k ω : ℝ) : ℂ) + ((Y (a, b, false) k ω : ℝ) : ℂ) * Complex.I := by
      rw [Matrix.sum_apply]
      simp only [hYm, of_apply]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum, ← Complex.ofReal_sum,
        Finset.sum_range_sub (fun m => Y (a, b, true) m ω),
        Finset.sum_range_sub (fun m => Y (a, b, false) m ω), hY0, hY0, sub_zero, sub_zero]
    rw [e]
    have h1 := hgood2 (a, b, true) k (by omega)
    have h2 := hgood2 (a, b, false) k (by omega)
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    linarith
  have hE : ∀ a b, ∑ m ∈ Finset.range J, ‖Em m a b‖ ≤ ∑ k ∈ Finset.Ico k₀ n,
      (2 * (K * taylorErr (Fintype.card (Site l)) (g.stepVarN γ k) x) +
        Ed * (gridTime g (k + 1) - gridTime g k) ^ 2) := fun a b => by
    have hte : ∀ k, 0 ≤ taylorErr (Fintype.card (Site l)) (g.stepVarN γ k) x := fun k => by
      unfold taylorErr gaussTail
      have h1 := Real.rpow_nonneg (hv k).1 (3 / 2)
      have h2 := Real.rpow_nonneg (Nat.cast_nonneg (Fintype.card (Site l)) : (0 : ℝ) ≤ _) (3 / 2)
      have h3 := (hv k).1
      positivity
    have hf0 : ∀ k, 0 ≤ 2 * (K * taylorErr (Fintype.card (Site l)) (g.stepVarN γ k) x) +
        Ed * (gridTime g (k + 1) - gridTime g k) ^ 2 := fun k =>
      add_nonneg (mul_nonneg zero_le_two (mul_nonneg hK (hte k))) (mul_nonneg hEd (sq_nonneg _))
    have hm : ∀ m < J, ‖Em m a b‖ ≤ 2 * (K * taylorErr (Fintype.card (Site l))
        (g.stepVarN γ (k₀ + m)) x) + Ed * (gridTime g (k₀ + m + 1) - gridTime g (k₀ + m)) ^ 2 := by
      intro m hmJ
      obtain ⟨hact, hbox⟩ := hpath m hmJ
      have hZG := hactG m ω hact
      have hidx : k₀ + (m + 1) = k₀ + m + 1 := (Nat.add_assoc _ _ _).symm
      have hdr := (Classical.choose_spec (hdrift ω (k₀ + m) (Zs m ω) hZG)).2 a b
      have hWm : W m = Classical.choose (hdrift ω (k₀ + m) (Zs m ω) hZG) := by
        simp only [hWdef, hZG, dite_true]
      obtain ⟨sre, cre⟩ := hgood3 (a, b, true) m hact hbox
      obtain ⟨sim, cim⟩ := hgood3 (a, b, false) m hact hbox
      have hdiff : DifferentiableAt ℝ (fun Z'' => F (θ ω) (k₀ + m + 1) Z'' a b) (Zs m ω) :=
        ((h3 ω (k₀ + m) a b (Zs m ω) hZG (Zs m ω) (Metric.mem_closedBall_self
          (by positivity))).1).differentiableAt (by norm_num)
      have hFre : Fr (a, b, true) (θ ω) (k₀ + m + 1) =
          fun Z'' => (F (θ ω) (k₀ + m + 1) Z'' a b).re :=
        funext fun Z'' => by simp [hFr, hLc]
      have hFim : Fr (a, b, false) (θ ω) (k₀ + m + 1) =
          fun Z'' => (F (θ ω) (k₀ + m + 1) Z'' a b).im :=
        funext fun Z'' => by simp [hFr, hLc]
      have hdre : fderiv ℝ (Fr (a, b, true) (θ ω) (k₀ + m + 1)) (Zs m ω) (drawAt ω (k₀ + m)) =
          (fderiv ℝ (fun Z'' => F (θ ω) (k₀ + m + 1) Z'' a b) (Zs m ω) (drawAt ω (k₀ + m))).re := by
        simp only [hFr]
        rw [gap_fderiv_comp _ hdiff]
        simp [hLc]
      have hdim : fderiv ℝ (Fr (a, b, false) (θ ω) (k₀ + m + 1)) (Zs m ω) (drawAt ω (k₀ + m)) =
          (fderiv ℝ (fun Z'' => F (θ ω) (k₀ + m + 1) Z'' a b) (Zs m ω) (drawAt ω (k₀ + m))).im := by
        simp only [hFr]
        rw [gap_fderiv_comp _ hdiff]
        simp [hLc]
      rw [hdre, hFre] at sre
      rw [hdim, hFim] at sim
      rw [hFre] at cre
      rw [hFim] at cim
      simp only at sre sim
      set L := fderiv ℝ (fun Z'' => F (θ ω) (k₀ + m + 1) Z'' a b) (Zs m ω) (drawAt ω (k₀ + m))
      set sv := Real.sqrt (g.stepVarN γ (k₀ + m))
      have hD : F (θ ω) (k₀ + m + 1) (Zs (m + 1) ω) a b - F (θ ω) (k₀ + m + 1) (Zs m ω) a b =
          (sv : ℂ) * L + ((Y (a, b, true) (m + 1) ω - Y (a, b, true) m ω : ℝ) : ℂ) +
            ((Y (a, b, false) (m + 1) ω - Y (a, b, false) m ω : ℝ) : ℂ) * Complex.I +
            ((c (a, b, true) m ω : ℝ) : ℂ) + ((c (a, b, false) m ω : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext
        · simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, Complex.I_re, Complex.I_im]
          linarith
        · simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.I_re, Complex.I_im]
          linarith
      have hEe : Em m a b = (F (θ ω) (k₀ + m + 1) (Zs m ω) a b - F (θ ω) (k₀ + m) (Zs m ω) a b +
          (((g.stepVarN γ (k₀ + m) / 2 *
            laplacianAt (fun Z'' => (F (θ ω) (k₀ + m + 1) Z'' a b).re) (Zs m ω) : ℝ) : ℂ) +
            ((g.stepVarN γ (k₀ + m) / 2 *
              laplacianAt (fun Z'' => (F (θ ω) (k₀ + m + 1) Z'' a b).im) (Zs m ω) : ℝ) : ℂ) *
              Complex.I) -
          ((1 - Real.exp (-(gridTime g (k₀ + m + 1) - gridTime g (k₀ + m))) : ℝ) : ℂ) *
            (Classical.choose (hdrift ω (k₀ + m) (Zs m ω) hZG) a b -
              F (θ ω) (k₀ + m) (Zs m ω) a b)) +
          ((c (a, b, true) m ω - g.stepVarN γ (k₀ + m) / 2 *
            laplacianAt (fun Z'' => (F (θ ω) (k₀ + m + 1) Z'' a b).re) (Zs m ω) : ℝ) : ℂ) +
          ((c (a, b, false) m ω - g.stepVarN γ (k₀ + m) / 2 *
            laplacianAt (fun Z'' => (F (θ ω) (k₀ + m + 1) Z'' a b).im) (Zs m ω) : ℝ) : ℂ) *
            Complex.I := by
        simp only [hEm, hQ, hYm, ← hWm, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul, of_apply, hidx]
        rw [hLinact m a b hact hbox]
        push_cast at hD ⊢
        linear_combination hD
      rw [hEe]
      refine (norm_add_le _ _).trans ?_
      refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
      linarith
    calc ∑ m ∈ Finset.range J, ‖Em m a b‖
        ≤ ∑ m ∈ Finset.range J, (2 * (K * taylorErr (Fintype.card (Site l))
            (g.stepVarN γ (k₀ + m)) x) +
            Ed * (gridTime g (k₀ + m + 1) - gridTime g (k₀ + m)) ^ 2) :=
          Finset.sum_le_sum fun m hmr => hm m (Finset.mem_range.1 hmr)
      _ = ∑ k ∈ Finset.Ico k₀ (k₀ + J), (2 * (K * taylorErr (Fintype.card (Site l))
            (g.stepVarN γ k) x) + Ed * (gridTime g (k + 1) - gridTime g k) ^ 2) := by
          rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico le_rfl hJn)
          fun k _ _ => hf0 k
  have hε0 : 0 ≤ ∑ k ∈ Finset.Ico k₀ n,
      (2 * (K * taylorErr (Fintype.card (Site l)) (g.stepVarN γ k) x) +
        Ed * (gridTime g (k + 1) - gridTime g k) ^ 2) :=
    (Finset.sum_nonneg fun m _ => norm_nonneg _).trans (hE (Classical.arbitrary _)
      (Classical.arbitrary _)) |>.trans' (le_of_eq rfl)
  have hres := gap_path (fun m => gridTime g (k₀ + m))
    (fun a b hab => bgm_time_mono g (by omega)) Q W (fun m => Lin m ω) (fun m => Lin' m ω)
    Ym Em J hq₀ hX hr.le (by positivity) (by positivity) hε0
    (fun m _ => by simp only [hEm]; abel) hQ0 hW hL hLL hLL' hYb hE
  simp only [Nat.add_zero] at hres
  exact hres

end Core

/-! ### The gradient of `Q` at a state of the guard -/

/-- The total mass at the time `s`: every scaled distance is at most `L/ℓ_s ≤ L/ℓ_{s₀}`, so the mass
cap at `R = 2 + L/ℓ_{s₀}` contains all sites. -/
private theorem gap_mass (H0 : Matrix (Site l) (Site l) ℂ) (E : ℝ) {γ s s₀ KV : ℝ} (hγ : 0 < γ)
    (hs : s₀ ≤ s) (Z : Site l → ℝ) (hV : MassCap (stateData' H0 E γ (Z, s)) KV) :
    ∑ b, (stateData' H0 E γ (Z, s)).mass b ≤
      |KV| * (2 + l / Spatial.ellAt (1 / γ) s₀) ^ 2 := by
  have hℓ : ∀ v, 0 < Spatial.ellAt (1 / γ) v := fun v =>
    mul_pos (one_div_pos.2 hγ) (Real.exp_pos _)
  have hsq : Real.sqrt (stateData' H0 E γ (Z, s)).h = 1 / Spatial.ellAt (1 / γ) s := by
    have e : (stateData' H0 E γ (Z, s)).h = (1 / Spatial.ellAt (1 / γ) s) ^ 2 := by
      have e1 : Real.exp (s / 2) ^ 2 = Real.exp s := by
        rw [← Real.exp_natCast_mul]
        congr 1
        push_cast
        ring
      have e2 : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add]; simp
      simp only [stateData', RespData.h, remVar, Spatial.ellAt]
      rw [_root_.one_div_pow, mul_pow, e1]
      have := Real.exp_pos s
      field_simp
      linarith
    rw [e, Real.sqrt_sq (one_div_pos.2 (hℓ s)).le]
  have hmono : 1 / Spatial.ellAt (1 / γ) s ≤ 1 / Spatial.ellAt (1 / γ) s₀ := by
    refine one_div_le_one_div_of_le (hℓ s₀) ?_
    unfold Spatial.ellAt
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (one_div_pos.2 hγ).le
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hR0 : 0 ≤ (l : ℝ) / Spatial.ellAt (1 / γ) s₀ := div_nonneg hl0 (hℓ s₀).le
  have hd : ∀ a b : Site l, (torusDist a b : ℝ) ≤ l := fun a b => by
    have h1 : cyclicDist a.1 b.1 ≤ l := (min_le_left _ _).trans (ZMod.val_lt _).le
    have h2 : cyclicDist a.2 b.2 ≤ l := (min_le_left _ _).trans (ZMod.val_lt _).le
    exact_mod_cast max_le h1 h2
  have hρ : ∀ a b, (stateData' H0 E γ (Z, s)).rho a b ≤ 2 + l / Spatial.ellAt (1 / γ) s₀ :=
    fun a b => by
      unfold RespData.rho
      rw [hsq]
      have := mul_le_mul (hd a b) hmono (one_div_pos.2 (hℓ s)).le hl0
      rw [mul_one_div] at this ⊢
      rw [mul_one_div] at this
      linarith
  have h := hV (0, 0) (2 + l / Spatial.ellAt (1 / γ) s₀) (by linarith)
  simp only [hρ, ite_true] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self KV) (sq_nonneg _))

/-- §15.4 [sub:continuation-4]: at a state of the guard the gradient of `Q` has bracket at most
`Cγ/β` for `Q` and `Q*`, and the trace of the bracket is at most `C∑_ac_a/β`. -/
private theorem gap_grad (q J A KV KI : ℝ) (hq : 0 ≤ q ∧ q < 1) (hJ : 1 ≤ J) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ)
      (Z : Site l → ℝ) (s : ℝ), RealSym H0 → 0 < γ → γ ≤ 1 → (Z, s) ∈ rootDomain' H0 E γ →
      RespGuard (stateData' H0 E γ (Z, s)) q J A KV KI 40 →
      (∀ w : Site l → ℂ,
        ∑ y, ∑ p, ‖((of fun a b => fderiv ℝ (fun Z'' => analyticQ (stateG' H0 E γ (Z'', s))
          (remVar γ s) a b) Z (Pi.single y 1)) *ᵥ w) p‖ ^ 2 ≤
            C * γ / remVar γ s * ∑ p, ‖w p‖ ^ 2 ∧
        ∑ y, ∑ p, ‖((of fun a b => fderiv ℝ (fun Z'' => analyticQ (stateG' H0 E γ (Z'', s))
          (remVar γ s) a b) Z (Pi.single y 1))ᴴ *ᵥ w) p‖ ^ 2 ≤
            C * γ / remVar γ s * ∑ p, ‖w p‖ ^ 2) ∧
      ∑ y, ∑ a, ∑ b, ‖fderiv ℝ (fun Z'' => analyticQ (stateG' H0 E γ (Z'', s))
          (remVar γ s) a b) Z (Pi.single y 1)‖ ^ 2 ≤
        C * (∑ a, (stateData' H0 E γ (Z, s)).mass a) / remVar γ s := by
  obtain ⟨C, hC, h⟩ := bracket_Q q J A KV KI hq hJ hA
  refine ⟨C, hC, fun l _ H0 E γ Z s hH hγ hγ1 hp hg => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h l H0 E γ (Z, s) hH hγ hγ1 hp hg
  have hβ : 0 < remVar γ s := mul_pos hγ (Real.exp_pos _)
  obtain ⟨D, hD⟩ : ∃ D : Site l → Matrix (Site l) (Site l) ℂ, D = fun y => of fun a b =>
      fderiv ℝ (fun Z'' => analyticQ (stateG' H0 E γ (Z'', s)) (remVar γ s) a b) Z
        (Pi.single y 1) := ⟨_, rfl⟩
  have hN : ∀ y, (of fun a b => noiseCoef γ (fun p' => analyticQ (stateG' H0 E γ p')
      (remVar γ p'.2) a b) (Z, s) y) = ((Real.sqrt (remVar γ s) : ℝ) : ℂ) • D y := fun y => by
    ext a b
    simp only [hD, noiseCoef, of_apply, Matrix.smul_apply, smul_eq_mul]
  have hsc : ∀ z : ℂ, ‖((Real.sqrt (remVar γ s) : ℝ) : ℂ) * z‖ ^ 2 = remVar γ s * ‖z‖ ^ 2 :=
    fun z => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt hβ.le]
  simp only [hN] at h1 h2
  have h3' : ∑ y, ∑ a, ∑ b, ‖(((Real.sqrt (remVar γ s) : ℝ) : ℂ) • D y) a b‖ ^ 2 ≤
      C * ∑ a, (stateData' H0 E γ (Z, s)).mass a := by
    simp only [← hN]
    exact h3
  simp only [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, smul_mulVec,
    Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, hsc, ← Finset.mul_sum] at h1 h2 h3'
  have hdiv : ∀ {S T : ℝ}, remVar γ s * S ≤ T → S ≤ T / remVar γ s := fun {S T} h => by
    rw [le_div_iff₀ hβ]
    linarith
  subst hD
  refine ⟨fun w => ⟨?_, ?_⟩, hdiv h3'⟩
  · rw [div_mul_eq_mul_div]
    exact hdiv (h1 w)
  · rw [div_mul_eq_mul_div]
    exact hdiv (h2 w)

/-! ### Constants -/

/-- The Azuma tail of the `2V²` real coordinates is at most `e^{−Dp}/2` for `p ≤ 1 + log V`,
`V ≤ N` and `N^{D+2}e^{−N/128} < e^{−D}/8`. -/
private theorem gap_tail {V N D p Y : ℝ} (hV : 1 ≤ V) (hVN : V ≤ N) (hD : 0 < D)
    (hp : p ≤ 1 + Real.log V)
    (hN : N ^ (D + 2) * Real.exp (-(1 / 128) * N) < Real.exp (-D) / 8) (hY : N / 128 ≤ Y) :
    2 * V ^ 2 * (2 * Real.exp (-Y)) ≤ Real.exp (-(D * p)) / 2 := by
  have hV0 : 0 < V := by linarith
  have h1 : V ^ (D + 2) ≤ N ^ (D + 2) := Real.rpow_le_rpow hV0.le hVN (by linarith)
  have h2 : Real.exp (-Y) ≤ Real.exp (-(1 / 128) * N) := Real.exp_le_exp.2 (by linarith)
  have h3 : V ^ (D + 2) * Real.exp (-Y) ≤ Real.exp (-D) / 8 :=
    (mul_le_mul h1 h2 (Real.exp_pos _).le (Real.rpow_nonneg (by linarith) _)).trans hN.le
  have h4 : V ^ (D + 2) = Real.exp (Real.log V * D) * V ^ 2 := by
    rw [Real.rpow_add hV0, Real.rpow_def_of_pos hV0 D]
    norm_num
  have h5 : Real.exp (-D) * Real.exp (-(Real.log V * D)) ≤ Real.exp (-(D * p)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith [mul_le_mul_of_nonneg_left hp hD.le]
  have h6 : Real.exp (Real.log V * D) * Real.exp (-(Real.log V * D)) = 1 := by
    rw [← Real.exp_add]; simp
  rw [h4] at h3
  have h7 := Real.exp_pos (-(Real.log V * D))
  have h8 := mul_le_mul_of_nonneg_left h3 h7.le
  have e : Real.exp (-(Real.log V * D)) * (Real.exp (Real.log V * D) * V ^ 2 * Real.exp (-Y)) =
      V ^ 2 * Real.exp (-Y) := by
    linear_combination V ^ 2 * Real.exp (-Y) * h6
  rw [e] at h8
  linarith

/-- The sum of the failures: `⌊p⌋ + 1` weighted sums with `(p + 2)q₁ ≤ e^{−(D+1)p}` and the Azuma
tail give at most `e^{−Dp}`. -/
private theorem gap_prob {V N D p Y q₁ : ℝ} (hV : 1 ≤ V) (hVN : V ≤ N) (hD : 0 < D) (hp1 : 1 ≤ p)
    (hp : p ≤ 1 + Real.log V)
    (hN : N ^ (D + 2) * Real.exp (-(1 / 128) * N) < Real.exp (-D) / 8) (hY : N / 128 ≤ Y)
    (hq0 : 0 ≤ q₁) (hq : (p + 2) * q₁ ≤ Real.exp (-((D + 1) * p))) :
    ((⌊p⌋₊ + 1 : ℕ) : ℝ) * q₁ + 2 * V ^ 2 * (2 * Real.exp (-Y)) ≤ Real.exp (-(D * p)) := by
  have t2 := gap_tail hV hVN hD hp hN hY
  have hfl : ((⌊p⌋₊ + 1 : ℕ) : ℝ) ≤ p + 2 := by
    push_cast
    linarith [Nat.floor_le (by linarith : 0 ≤ p)]
  have t1 := (mul_le_mul_of_nonneg_right hfl hq0).trans hq
  have t3 : Real.exp (-((D + 1) * p)) ≤ Real.exp (-(D * p)) / 2 := by
    have e : Real.exp (-((D + 1) * p)) = Real.exp (-(D * p)) * Real.exp (-p) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h2 : Real.exp (-p) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp p])
    rw [e]
    nlinarith [Real.exp_pos (-(D * p))]
  linarith

/-- The comparison of the levels: the drift excess is at most `C√γ`, and the last step, the second
order and the Taylor errors are at most `√γ/2`. -/
private theorem gap_level {e qin q2 Cj m sγ V a rA S : ℝ} (he0 : 0 ≤ e) (hCj : 0 ≤ Cj)
    (hs0 : 0 ≤ sγ) (hrA : V * (2 * (2 * rA)) = sγ / 4) (herr : V * a + V * S ≤ sγ / 4) :
    e * qin + (1 - e) * (q2 + Cj * sγ) + m + V * a + V * (2 * (2 * rA)) + V * S ≤
      e * qin + (1 - e) * q2 + m + (Cj + 1) * sγ := by
  have h2 : 0 ≤ e * (Cj * sγ) := by positivity
  linarith

/-! ### The run -/

/-- (15.7) [eq:analytic-short] along a frozen run, relative to an event `A` of the past on which the
start level is `q₀`, with the parameters `b`, `H`, `m`, `λ` of the exponential inequality free. The
number `Λ` bounds `(2 + L/ℓ_i)²`. -/
private theorem gap_run (gp : GuardPar) (hgp : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac)
    (aH : ℝ) : ∃ C M : ℝ, 0 < C ∧ 0 < M ∧ ∃ AF1 : ℝ, ∀ AF : ℝ, AF1 ≤ AF → 0 ≤ AF → ∃ N1 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs) (Ng N0 D : ℝ),
      r.gp = gp → GridSizes l r.γ r.g Ng r.x N0 AF D → N1 ≤ Ng → r.BaseOK →
      (∀ ω, BaseMat (r.H0 ω) aH ((l : ℝ) ^ 2)) → |r.E| ≤ 4 → gridTime r.g n ≤ pVol l →
      Measurable[gridPast r.k₀] r.z₀ → r.k₀ ≤ n → ∀ A : Set (GridSpace (Site l) n Ωs),
      MeasurableSet[gridPast r.k₀] A → ∀ q₀ Λ b H m lam T : ℝ, 0 ≤ q₀ →
      (∀ ω ∈ A, OpNormLe (analyticQ (r.dat ω 0).G (r.dat ω 0).β) q₀) →
      (2 + l / Spatial.ellAt (1 / r.γ) (r.t 0)) ^ 2 ≤ Λ → 1 ≤ Λ → 0 ≤ b → 0 ≤ H → 0 < m →
      0 < lam → (6 * M + 24) * r.γ ≤ 2 / Real.exp 2 * b →
      (6 * M + 24) * Λ ≤ 2 / Real.exp 2 * H →
      gridMeasure P (A ∩ {ω | ∃ j : ℕ, r.k₀ + j ≤ n ∧ r.t j ≤ r.t 0 + T ∧ (r.st ω j).1 = true ∧
        ¬ OpNormLe (analyticQ (r.dat ω j).G (r.dat ω j).β)
          (Real.exp (-(r.t j - r.t 0)) * q₀ + (1 - Real.exp (-(r.t j - r.t 0))) * gp.q ^ 2 + m +
            C * Real.sqrt r.γ)}) ≤
        ENNReal.ofReal (((⌊T⌋₊ + 1 : ℕ) : ℝ) * (lam ^ 2 * H * 2 *
          Real.exp (lam ^ 2 * b * 2 / 2) / (Real.cosh (lam * m) - 1)) +
          2 * ((l : ℝ) ^ 2) ^ 2 * (2 * Real.exp (-(Ng / 128)))) * gridMeasure P A := by
  obtain ⟨hq0, hq1, hJ1, hA1⟩ := hgp
  obtain ⟨Cs, hCs, hfacts⟩ := bgm_facts gp.q gp.J gp.Ac gp.KV gp.K40 ⟨hq0, hq1⟩ hJ1
  obtain ⟨CQ, hCQ, hgradQ⟩ := gap_grad gp.q gp.J gp.Ac gp.KV gp.K40 ⟨hq0.le, hq1⟩ hJ1 hA1
  obtain ⟨M, hM⟩ : ∃ M, M = CQ * (1 + |gp.KV|) := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hM]; positivity
  have hMQ : CQ ≤ M := by
    rw [hM]
    exact le_mul_of_one_le_right hCQ.le (by linarith [abs_nonneg gp.KV])
  have hCj : 0 ≤ Cs * gp.J := by positivity
  obtain ⟨AF1, HQ⟩ := derivCaps_qGrid gp.q ⟨hq0.le, hq1⟩ aH
  refine ⟨Cs * gp.J + 1, M, by positivity, hM0, AF1, fun AF hAF hAF0 => ?_⟩
  obtain ⟨N1, HQ⟩ := HQ AF hAF
  refine ⟨max N1 (max 100 (gp.q + gp.q ^ 2 + Cs * gp.J)), ?_⟩
  intro l _ n Ωs _ P _ r Ng N0 D hgpe hsz hN hbase hnorm hE htime hz hk₀ A hA q₀ Λ b H m lam T hq₀
    h0 hR hΛ hb0 hH0 hm0 hlam0 hb2 hH2
  obtain ⟨hNg1, hmesh, hcapx⟩ := i9_probeSizes hsz
  obtain ⟨hγ, hγ1, hγl, -, hlN, -, hx, -, hxN⟩ := id hsz
  have hN100 : 100 ≤ Ng := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hE1N : gp.q + gp.q ^ 2 + Cs * gp.J ≤ Ng :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hNpos : 0 < Ng := by linarith
  have hx0 : 0 ≤ r.x := by linarith
  have hcV : ((Fintype.card (Site l) : ℕ) : ℝ) = (l : ℝ) ^ 2 := bgm_card
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
  have hV1 : 1 ≤ (l : ℝ) ^ 2 := one_le_pow₀ hl1
  have hd1 : 1 ≤ Fintype.card (Site l) := Fintype.card_pos
  have hK0 : 0 ≤ Ng ^ AF := Real.rpow_nonneg hNpos.le _
  have hKδ : (Ng ^ AF) ^ 2 * Ng ^ (-(2 * AF + 10)) = 1 / Ng ^ 10 := bgm_Kδ hNpos
  have hδ0 : 0 ≤ Ng ^ (-(2 * AF + 10)) := Real.rpow_nonneg hNpos.le _
  have hδ1 : Ng ^ (-(2 * AF + 10)) ≤ 1 / 2 := by
    have h1 : Ng ^ (-(2 * AF + 10)) ≤ Ng ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hNg1 (by linarith)
    rw [Real.rpow_neg_one, inv_eq_one_div] at h1
    exact h1.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hsγ1 : Real.sqrt r.γ ≤ 1 := Real.sqrt_le_one.2 hγ1
  have hsγ0 : 0 < Real.sqrt r.γ := Real.sqrt_pos.2 hγ
  have hspan := i9_logV r.g r.k₀ htime
  have hshift : 2 * (Fintype.card (Site l) : ℝ) ^ 3 * (Ng ^ AF) ^ 2 * r.x ^ 2 * r.γ ^ 2 *
      Ng ^ (-(2 * AF + 10)) ≤ 24 * r.γ := by
    have h1 := bgm_sigma hN100 hV1 hlN hxN hγ hγ1 hKδ (le_refl (4 * r.γ))
    rw [hcV]
    have he := Real.exp_pos 2
    refine le_of_mul_le_mul_left ?_ he
    nlinarith
  have hX0 : 0 ≤ gp.q ^ 2 + Cs * gp.J * Real.sqrt r.γ := by positivity
  -- the guard of order `40` with the parameters `gp`
  have hguard : ∀ ω k, ∀ Z ∈ r.guard ω k,
      (Z, gridTime r.g k) ∈ rootDomain' (r.H0 ω) r.E r.γ ∧
      RespGuard (stateData' (r.H0 ω) r.E r.γ (Z, gridTime r.g k)) gp.q gp.J gp.Ac gp.KV gp.K40 40 ∧
      RespGuard (stateData' (r.H0 ω) r.E r.γ (Z, gridTime r.g k)) gp.q gp.J gp.Ac gp.KV gp.K40 8 ∧
      Z ∈ respGuardSet' (r.H0 ω) r.E r.γ gp.q gp.J gp.Ac gp.KV gp.K40 ((l : ℝ) ^ 2) 40 r.g k := by
    intro ω k Z hZ
    unfold Run.guard at hZ
    rw [hgpe] at hZ
    exact ⟨hZ.1, hZ.2.1, (i9_guard_order (r.H0 ω) r.E r.γ gp.q gp.J gp.Ac gp.KV gp.K40 _ hγ r.g k
      hZ).2.1, hZ⟩
  have hcaps := fun ω k a b Z hZ => HQ l n r.g (r.H0 ω) r.E r.γ Ng r.x gp.J gp.Ac gp.KV gp.K40 40
    (hnorm ω) hE hγ hγ1 hγl ((le_max_left _ _).trans hN) hlN hmesh hxN htime k a b Z
    (hguard ω k Z hZ).2.2.2
  let Qf : GridSpace (Site l) n Ωs → ℕ → (Site l → ℝ) → Matrix (Site l) (Site l) ℂ :=
    fun ω k Z => analyticQ (stateG' (r.H0 ω) r.E r.γ (Z, gridTime r.g k))
      (remVar r.γ (gridTime r.g k))
  have hdrift : ∀ ω k, ∀ Z ∈ r.guard ω k, ∃ W,
      AnalyticGap W (gp.q ^ 2 + Cs * gp.J * Real.sqrt r.γ) ∧ ∀ a b,
      ‖Qf ω (k + 1) Z a b - Qf ω k Z a b +
          (((r.g.stepVarN r.γ k / 2 *
              laplacianAt (fun Z'' => (Qf ω (k + 1) Z'' a b).re) Z : ℝ) : ℂ) +
            ((r.g.stepVarN r.γ k / 2 *
              laplacianAt (fun Z'' => (Qf ω (k + 1) Z'' a b).im) Z : ℝ) : ℂ) * Complex.I) -
          ((1 - Real.exp (-(gridTime r.g (k + 1) - gridTime r.g k)) : ℝ) : ℂ) *
            (W a b - Qf ω k Z a b)‖ ≤
        ((3 * ((Fintype.card (Site l) : ℕ) : ℝ) + 5) * Ng ^ AF +
          ((gp.q ^ 2 + Cs * gp.J * Real.sqrt r.γ) + gp.q)) *
          (gridTime r.g (k + 1) - gridTime r.g k) ^ 2 := fun ω k Z hZ => by
    obtain ⟨hp, -, hg8, hZ'⟩ := hguard ω k Z hZ
    have hW := hfacts l (r.H0 ω) (hbase.2 ω) r.E r.γ Z (gridTime r.g k) hγ hγ1 hp hg8
    refine ⟨_, hW, fun a b => ?_⟩
    have hΔ1 : gridTime r.g (k + 1) - gridTime r.g k ≤ 1 :=
      ((bgm_step_le_mesh r.g k).trans hmesh).trans (by linarith)
    obtain ⟨h3Z, h2Z⟩ := hcaps ω k a b Z hZ
    have h3Z := h3Z Z (Metric.mem_closedBall_self (by positivity))
    refine (bgm_step (hbase.2 ω) hγ hγ1 r.g k hp hK0 hq0.le hX0 hg8.1 hW hΔ1 a b
      ⟨h3Z.1.of_le (by norm_num), h3Z.2 2 (by simp)⟩ h2Z).trans
      (le_of_eq (by ring))
  have hgrad : ∀ ω k, r.k₀ ≤ k → ∀ Z ∈ r.guard ω (k + 1), (∀ w : Site l → ℂ, _ ∧ _) ∧
      ∑ y, ∑ a, ∑ b, ‖fderiv ℝ (fun Z'' => analyticQ (stateG' (r.H0 ω) r.E r.γ
        (Z'', gridTime r.g (k + 1))) (remVar r.γ (gridTime r.g (k + 1))) a b) Z
          (Pi.single y 1)‖ ^ 2 ≤ M * Λ / remVar r.γ (gridTime r.g (k + 1)) :=
    fun ω k hk Z hZ => by
      obtain ⟨hp, hg40, -, -⟩ := hguard ω (k + 1) Z hZ
      obtain ⟨h1, h2⟩ := hgradQ l (r.H0 ω) r.E r.γ Z (gridTime r.g (k + 1)) (hbase.2 ω) hγ hγ1 hp
        hg40
      refine ⟨h1, h2.trans ?_⟩
      have hm := gap_mass (r.H0 ω) r.E hγ (bgm_time_mono r.g (by omega : r.k₀ + 0 ≤ k + 1)) Z
        hg40.2.2.2.2.1
      have hm' := hm.trans (mul_le_mul_of_nonneg_left hR (abs_nonneg gp.KV))
      refine div_le_div_of_nonneg_right ?_ (mul_pos hγ (Real.exp_pos _)).le
      refine (mul_le_mul_of_nonneg_left hm' hCQ.le).trans ?_
      rw [hM]
      have := mul_pos hCQ (one_pos.trans_le hΛ)
      linarith
  have hcore := gap_core (Θ := {H : Matrix (Site l) (Site l) ℂ // RealSym H}) P r.g hγ
    (fun (t : {H : Matrix (Site l) (Site l) ℂ // RealSym H}) (k : ℕ) =>
      respGuardSet' t.val r.E r.γ r.gp.q r.gp.J r.gp.Ac r.gp.KV r.gp.K40 ((l : ℝ) ^ 2) 40 r.g k)
    (fun k => stopRun_guard_measurable r.E r.γ hγ _ _ _ _ _ _ _ r.g k) hx hk₀
    (fun ω => (⟨r.H0 ω, hbase.2 ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}))
    hbase.1.subtype_mk r.z₀ hz
    (fun t k Z =>
      analyticQ (stateG' t.val r.E r.γ (Z, gridTime r.g k)) (remVar r.γ (gridTime r.g k)))
    (fun k a b => bgm_Q_meas hγ _ a b) (K := Ng ^ AF) (δ := Ng ^ (-(2 * AF + 10)))
    (Ed := (3 * ((Fintype.card (Site l) : ℕ) : ℝ) + 5) * Ng ^ AF +
      ((gp.q ^ 2 + Cs * gp.J * Real.sqrt r.γ) + gp.q))
    (Bg := CQ * r.γ) (Hg := M * Λ) (b := b) (H := H) (r := m)
    (rA := Real.sqrt r.γ / (16 * (l : ℝ) ^ 2)) (lam := lam) (η := Real.sqrt r.γ / Ng ^ 4) (T := T)
    (q₀ := q₀) (X := gp.q ^ 2 + Cs * gp.J * Real.sqrt r.γ)
    hK0 hmesh hδ1 (by positivity) (by positivity) hb0 hH0 hm0
    (by positivity) hlam0 (by positivity) hq₀ hX0 (by positivity)
    (by nlinarith [mul_le_mul_of_nonneg_right hMQ hγ.le]) (by nlinarith)
    hA h0 (fun ω k a b Z hZ => (hcaps ω k a b Z hZ).1) hdrift hgrad
  -- the leftover terms
  have hE2N : (gp.q ^ 2 + Cs * gp.J * Real.sqrt r.γ) + gp.q ≤ Ng := by
    have := mul_le_mul_of_nonneg_left hsγ1 hCj
    linarith
  have herr := bgm_err r.g hN100 hAF0 hγ hγ1 hd1 (by rw [hcV]; exact hlN)
    (by rw [hcV]; exact hγl) hx hxN hcapx hmesh (by rw [hcV]; exact hspan) hk₀ hE2N
  have hVrA : (Fintype.card (Site l) : ℝ) *
      (2 * (2 * (Real.sqrt r.γ / (16 * (l : ℝ) ^ 2)))) = Real.sqrt r.γ / 4 := by
    rw [hcV]
    field_simp
    ring
  refine (measure_mono ?_).trans (hcore.trans (mul_le_mul_left ?_ _))
  · rintro ω ⟨hωA, j, hj, hjT, halive, hbad⟩
    refine ⟨hωA, j, hj, hjT, halive, fun hg => hbad ?_⟩
    have hel : 0 ≤ gridTime r.g (r.k₀ + j) - gridTime r.g r.k₀ :=
      sub_nonneg.2 (bgm_time_mono r.g (Nat.le_add_right _ _))
    have h1 : Real.exp (-(gridTime r.g (r.k₀ + j) - gridTime r.g r.k₀)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by linarith)
    refine bgm_gap_mono ?_ (gap_level (Real.exp_pos _).le hCj hsγ0.le hVrA herr) hg
    have h2 : 0 ≤ (1 - Real.exp (-(gridTime r.g (r.k₀ + j) - gridTime r.g r.k₀))) *
        (gp.q ^ 2 + Cs * gp.J * Real.sqrt r.γ) := mul_nonneg (by linarith) hX0
    have h3 : 0 ≤ ∑ k ∈ Finset.Ico r.k₀ n,
        (2 * (Ng ^ AF * taylorErr (Fintype.card (Site l)) (r.g.stepVarN r.γ k) r.x) +
          ((3 * ((Fintype.card (Site l) : ℕ) : ℝ) + 5) * Ng ^ AF +
            ((gp.q ^ 2 + Cs * gp.J * Real.sqrt r.γ) + gp.q)) *
            (gridTime r.g (k + 1) - gridTime r.g k) ^ 2) :=
      Finset.sum_nonneg fun k _ => by
        have hte : 0 ≤ taylorErr (Fintype.card (Site l)) (r.g.stepVarN r.γ k) r.x := by
          have hv := (bgm_stepVar_le r.g hγ.le k).1
          unfold taylorErr gaussTail
          have h1 := Real.rpow_nonneg hv (3 / 2)
          have h2 := Real.rpow_nonneg (Nat.cast_nonneg (Fintype.card (Site l)) : (0 : ℝ) ≤ _)
            (3 / 2)
          positivity
        positivity
    refine add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (by positivity) h2) hm0.le)
      (by positivity)) (by positivity)) (mul_nonneg (Nat.cast_nonneg _) h3)
  · refine ENNReal.ofReal_le_ofReal (add_le_add le_rfl ?_)
    have hAz := bgm_az hN100 hV1 hlN hxN hγ hγ1 hKδ hδ0
    rw [hcV, neg_div]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (neg_le_neg hAz)) zero_le_two) (by positivity)

/-! ### The interval -/

/-- (15.7) [eq:analytic-short]: `‖Q_s‖ ≤ e^{−(s−i)}q_i + (1 − e^{−(s−i)})q² + C_D√(p/u)`, with the
trace of the bracket in place of the number of sites. -/
theorem leg_gap (c : LegLow) (hc : c.Ok) (gp : GuardPar)
    (hgp : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac) (hq : c.qin < gp.q) (η D : ℝ)
    (hη : 0 < η ∧ η ≤ 1 / 8) (hD : 0 < D) :
    ∃ CD : ℝ, 0 < CD ∧ LegFails c gp η D (fun _ _ _ _ _ _ _ => True) fun _ _ _ _ _ L ω j =>
      ¬ OpNormLe (analyticQ (L.dat ω j).G (L.dat ω j).β)
        (Real.exp (-L.el j) * c.qin + (1 - Real.exp (-L.el j)) * gp.q ^ 2 +
          CD * Real.sqrt (L.p / L.uSize)) := by
  have _ := hq
  have _ := hη
  have hqi := hc.gap.1
  have hCl := hc.lab
  obtain ⟨Cr, M, hCr, hM, AF1, hrun⟩ := gap_run gp hgp c.aH
  obtain ⟨C, hC⟩ : ∃ C, C = Real.exp 2 / 2 * (6 * M + 24) := ⟨_, rfl⟩
  have hC0 : 0 < C := by rw [hC]; positivity
  have hCe : 2 / Real.exp 2 * C = 6 * M + 24 := by
    rw [hC]
    have := Real.exp_pos 2
    field_simp
  obtain ⟨K, ε, hK, hε, hexp⟩ := trace_exponent (C := C) (Ctr := 2 * c.Clab) (D := D + 1) hC0
    (by linarith) (by linarith)
  refine ⟨K + Cr, by positivity, ε, hε, max AF1 0, fun AF hAF => ?_⟩
  obtain ⟨N1, hrun⟩ := hrun AF ((le_max_left _ _).trans hAF) ((le_max_right _ _).trans hAF)
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.1
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (D + 2) (1 / 128) (by norm_num)).eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < Real.exp (-D) / 8)))
  refine ⟨max N1 N2, fun l _ n Ωs _ P _ L τ h _ => ?_⟩
  obtain ⟨hγ, -, -, hN0, hlN, -, -, -, -⟩ := id h.adm.grid
  have hNt := hN2 L.Ng ((le_max_right _ _).trans hN0)
  have hp1 := h.adm.one_le_p
  have hp0 : 0 < L.p := by linarith
  have hu0 : 0 < L.uSize := one_div_pos.2 hγ
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
  have hV1 : 1 ≤ (l : ℝ) ^ 2 := one_le_pow₀ hl1
  have hsw : 0 < Real.sqrt (L.p / L.uSize) := Real.sqrt_pos.2 (by positivity)
  -- the trace of the bracket
  have hR : (2 + (l : ℝ) / Spatial.ellAt (1 / L.γ) (L.t 0)) ^ 2 ≤
      Real.exp (2 * c.Clab * L.p) := by
    have hR0 : 0 < 2 + (l : ℝ) / Spatial.ellAt (1 / L.γ) (L.t 0) := by
      have : 0 < Spatial.ellAt (1 / L.γ) (L.t 0) := mul_pos hu0 (Real.exp_pos _)
      positivity
    have h1 : 2 + (l : ℝ) / Spatial.ellAt (1 / L.γ) (L.t 0) ≤ Real.exp (c.Clab * L.p) :=
      (Real.log_le_iff_le_exp hR0).1 h.adm.side
    have h2 := pow_le_pow_left₀ hR0.le h1 2
    rw [← Real.exp_natCast_mul] at h2
    refine h2.trans (le_of_eq (congrArg Real.exp ?_))
    push_cast
    ring
  have hCu : C / L.uSize = C * L.γ := by
    unfold Leg.uSize
    rw [div_div_eq_mul_div, div_one]
  have hw : Real.sqrt L.γ ≤ Real.sqrt (L.p / L.uSize) := by
    refine Real.sqrt_le_sqrt ?_
    unfold Leg.uSize
    rw [div_div_eq_mul_div, div_one]
    exact le_mul_of_one_le_left hγ.le hp1
  obtain ⟨m, hm⟩ : ∃ m, m = K * Real.sqrt (L.p / L.uSize) := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; positivity
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = m / (2 * (C / L.uSize)) := ⟨_, rfl⟩
  have hlam0 : 0 < lam := by rw [hlam]; positivity
  have hq1 := hexp L.uSize L.p hp1 h.adm.p_small h.adm.log_small
  simp only [← hm, ← hlam] at hq1
  have hmain := hrun l n Ωs P L.toRun L.Ng _ D h.gp_eq h.adm.grid ((le_max_left _ _).trans hN0)
    h.adm.base h.adm.norm h.adm.energy h.adm.time h.adm.meas_z
    ((Nat.le_add_right _ _).trans h.adm.nodes) L.A h.adm.meas_A c.qin
    (Real.exp (2 * c.Clab * L.p)) (C / L.uSize) (C * Real.exp (2 * c.Clab * L.p)) m lam L.p hqi
    h.low.gap hR (Real.one_le_exp (by positivity)) (by positivity) (by positivity) hm0 hlam0
    (by rw [hCu, ← mul_assoc (2 / Real.exp 2), hCe])
    (by rw [← mul_assoc (2 / Real.exp 2), hCe])
  unfold CondFailP
  refine (measure_mono ?_).trans (hmain.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _))
  · rintro ω ⟨hωA, -, j, hjτ, halive, hbad⟩
    have hjT : j ≤ L.nT := hjτ.trans (h.le_nT ω)
    obtain ⟨hel0, -, hjp, -, -⟩ := (Leg.sizes hε L h.adm).2.2 j j le_rfl hjT
    unfold Leg.el at hel0 hjp hbad
    refine ⟨hωA, j, (Nat.add_le_add_left hjT _).trans h.adm.nodes, by linarith, halive,
      fun hg => hbad ?_⟩
    have h1 : Real.exp (-(L.t j - L.t 0)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h2 : 0 ≤ (1 - Real.exp (-(L.t j - L.t 0))) * gp.q ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    refine bgm_gap_mono (by positivity) ?_ hg
    rw [hm]
    have := mul_le_mul_of_nonneg_left hw hCr.le
    linarith
  · have hcosh : 0 ≤ Real.cosh (lam * m) - 1 := sub_nonneg.2 (Real.one_le_cosh _)
    exact gap_prob hV1 hlN hD hp1 h.adm.p_le hNt le_rfl (by positivity) hq1

/-! ### The level of (15.7) -/

/-- §15.4 [sub:continuation-4]: the right side of (15.7) [eq:analytic-short] is strictly below the
guard `q`, with the slack `min(q − q_i, q(1 − q))` before the error. -/
theorem gap_strict {qin q t e : ℝ} (hqin : 0 ≤ qin) (hq : qin < q ∧ q < 1) (ht : 0 ≤ t)
    (he : e < min (q - qin) (q * (1 - q))) :
    Real.exp (-t) * qin + (1 - Real.exp (-t)) * q ^ 2 + e < q := by
  have _ := hqin
  have _ := hq
  have h0 := Real.exp_pos (-t)
  have h1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h2 := mul_le_mul_of_nonneg_left (min_le_left (q - qin) (q * (1 - q))) h0.le
  have h3 := mul_le_mul_of_nonneg_left (min_le_right (q - qin) (q * (1 - q))) (sub_nonneg.2 h1)
  nlinarith

/-- (15.7) [eq:analytic-short] at `q_i = 1/16`, `q = 1/8`: the bound stays below `1/8`, and it is
below `1/16` after elapsed time one, if the error is at most `1/40`. -/
theorem gap_sixteenth {t e : ℝ} (ht : 0 ≤ t) (he : e ≤ 1 / 40) :
    Real.exp (-t) * (1 / 16) + (1 - Real.exp (-t)) * (1 / 8) ^ 2 + e < 1 / 8 ∧
      (1 ≤ t → Real.exp (-t) * (1 / 16) + (1 - Real.exp (-t)) * (1 / 8) ^ 2 + e < 1 / 16) := by
  have h1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  refine ⟨by linarith, fun ht1 => ?_⟩
  have h2 : Real.exp (-t) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
  have h3 := Real.exp_neg_one_lt_d9
  linarith

end AndersonEdge
