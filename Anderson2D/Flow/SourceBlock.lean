module

public import Anderson2D.Flow.SourceCaps

/-!
# The source stop and the block tests of the restricted sources

The violation event of the source stop on one reset block and its stopping property, the block
test of the tested source variables, and the oscillation test of the pairings `η*G'ξ`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Grid Anderson2D.Probe

noncomputable section

namespace Anderson2D.Flow

section Objects

variable {l : ℕ} [NeZero l]

/-- The violation event of the source stop on one reset block of §9.1.10 at relative
index `j`: the common stop `τ` is reached, or, from the reset index `jb` on, a full-sphere test at
`κ_s` or the metric comparison with the reset fails on the space `V`. -/
def srcStopBad {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (r : Run l n Ωs) (τ : GridSpace (Site l) n Ωs → ℕ) (Cκ sr : ℝ) (φ : Site l → ℝ) (m₀ : ℕ)
    (HN HF HA : ℕ → ℝ) (V : GridSpace (Site l) n Ωs → Submodule ℂ (Site l → ℂ)) (jb j : ℕ)
    (ω : GridSpace (Site l) n Ωs) : Prop :=
  τ ω ≤ j ∨ (jb ≤ j ∧ ¬ (SphereTests (r.dat ω j) (kappaReg Cκ sr (r.t j)) φ m₀ HN HF HA (V ω) ∧
    BlockComp (r.dat ω jb) (r.dat ω j) (kappaReg Cκ sr (r.t jb)) (kappaReg Cκ sr (r.t j)) (V ω)))

end Objects

/-! ## Node times and step variances -/

section Times

variable {n : ℕ}

/-- Node times are monotone on `ℕ`. -/
private theorem sbk_time_mono (g : GridNodes n) : Monotone (gridTime g) := fun _ _ hab =>
  g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n hab))

/-- Node times are strictly increasing up to the last node. -/
private theorem sbk_time_lt (g : GridNodes n) {a b : ℕ} (hab : a < b) (hb : b ≤ n) :
    gridTime g a < gridTime g b := by
  refine g.strictMono (Fin.mk_lt_mk.2 ?_)
  rw [min_eq_left (hab.le.trans hb), min_eq_left hb]
  exact hab

/-- Node times are nonnegative. -/
private theorem sbk_time_nonneg (g : GridNodes n) (k : ℕ) : 0 ≤ gridTime g k := by
  have h := sbk_time_mono g (Nat.zero_le k)
  have h0 : gridTime g 0 = 0 := by
    unfold gridTime
    simpa using g.time_zero
  linarith

/-- The step variance is the drop of `β = γ e^{−s}` over the step, on all of `ℕ`. -/
private theorem sbk_stepVar_eq (g : GridNodes n) (γ : ℝ) (k : ℕ) :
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

/-- A time step is at most the mesh. -/
private theorem sbk_step_le_mesh (g : GridNodes n) (k : ℕ) :
    gridTime g (k + 1) - gridTime g k ≤ g.mesh := by
  have hnn : 0 ≤ g.mesh := by
    unfold GridNodes.mesh
    exact Real.iSup_nonneg fun i => sub_nonneg.2 (g.strictMono.monotone Fin.castSucc_lt_succ.le)
  by_cases h : k < n
  · have e : gridTime g (k + 1) - gridTime g k =
        g.time (Fin.succ ⟨k, h⟩) - g.time (Fin.castSucc ⟨k, h⟩) := by
      unfold gridTime
      congr 2
      · ext
        simp [min_eq_left (Nat.succ_le_of_lt h)]
      · ext
        simp [min_eq_left h.le]
    rw [e]
    exact le_ciSup (Finite.bddAbove_range
      (fun i : Fin n => g.time i.succ - g.time i.castSucc)) ⟨k, h⟩
  · have h1 : gridTime g k = gridTime g (k + 1) := by
      unfold gridTime
      congr 2
      omega
    rw [h1, sub_self]
    exact hnn

/-- `0 ≤ v_k ≤ γ (s_{k+1} − s_k)`. -/
private theorem sbk_stepVar_le (g : GridNodes n) {γ : ℝ} (hγ : 0 ≤ γ) (k : ℕ) :
    0 ≤ g.stepVarN γ k ∧ g.stepVarN γ k ≤ γ * (gridTime g (k + 1) - gridTime g k) := by
  rw [sbk_stepVar_eq]
  have hmono := sbk_time_mono g (Nat.le_succ k)
  have h0 := sbk_time_nonneg g k
  set s := gridTime g k
  set s' := gridTime g (k + 1)
  have he : Real.exp (-s') = Real.exp (-s) * Real.exp (-(s' - s)) := by
    rw [← Real.exp_add]; ring_nf
  have h1 : Real.exp (-(s' - s)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h2 : 1 - (s' - s) ≤ Real.exp (-(s' - s)) := by
    linarith [Real.add_one_le_exp (-(s' - s))]
  have h3 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h4 : 0 < Real.exp (-s) := Real.exp_pos _
  unfold remVar
  rw [he]
  constructor
  · have : 0 ≤ Real.exp (-s) * (1 - Real.exp (-(s' - s))) := mul_nonneg h4.le (by linarith)
    nlinarith
  · have : Real.exp (-s) * (1 - Real.exp (-(s' - s))) ≤ 1 * (s' - s) :=
      mul_le_mul h3 (by linarith) (by linarith) zero_le_one
    nlinarith

/-- `Σ_{k ∈ [a, b)} (s_{k+1} − s_k) = s_b − s_a`. -/
private theorem sbk_sum_step (g : GridNodes n) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (gridTime g (k + 1) - gridTime g k) = gridTime g b - gridTime g a :=
  Finset.sum_Ico_sub (gridTime g) hab

/-- `Σ_{k ∈ [a, b)} v_k ≤ γ`. -/
private theorem sbk_sum_stepVar (g : GridNodes n) {γ : ℝ} (hγ : 0 ≤ γ) {a b : ℕ}
    (hab : a ≤ b) : ∑ k ∈ Finset.Ico a b, g.stepVarN γ k ≤ γ := by
  have e : ∑ k ∈ Finset.Ico a b, g.stepVarN γ k =
      (-remVar γ (gridTime g b)) - (-remVar γ (gridTime g a)) := by
    rw [← Finset.sum_Ico_sub (fun k => -remVar γ (gridTime g k)) hab]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [sbk_stepVar_eq]
    ring
  rw [e]
  have h1 : 0 ≤ remVar γ (gridTime g b) := mul_nonneg hγ (Real.exp_pos _).le
  have h2 : remVar γ (gridTime g a) ≤ γ := by
    unfold remVar
    have := Real.exp_le_one_iff.2 (neg_nonpos.2 (sbk_time_nonneg g a))
    nlinarith
  linarith

/-- `v_k / β_{k+1} ≤ (1 + δ)(s_{k+1} − s_k)` for steps of length at most `δ ≤ 1`. -/
private theorem sbk_stepVar_div (g : GridNodes n) {γ δ : ℝ} (hγ : 0 < γ) (k : ℕ)
    (h1 : gridTime g (k + 1) - gridTime g k ≤ δ) (hδ : δ ≤ 1) :
    g.stepVarN γ k / remVar γ (gridTime g (k + 1)) ≤
      (1 + δ) * (gridTime g (k + 1) - gridTime g k) := by
  have hβ : 0 < remVar γ (gridTime g (k + 1)) := mul_pos hγ (Real.exp_pos _)
  rw [div_le_iff₀ hβ, sbk_stepVar_eq]
  set s := gridTime g k
  set s' := gridTime g (k + 1)
  have hmono : s ≤ s' := sbk_time_mono g (Nat.le_succ k)
  have hΔ0 : 0 ≤ s' - s := by linarith
  unfold remVar
  have he : Real.exp (-s) = Real.exp (-s') * Real.exp (s' - s) := by
    rw [← Real.exp_add]; ring_nf
  rw [he]
  have hb := Real.abs_exp_sub_one_sub_id_le (x := s' - s)
    (by rw [abs_of_nonneg hΔ0]; linarith)
  have h2 : Real.exp (s' - s) - 1 ≤ (1 + δ) * (s' - s) := by
    have := (abs_le.1 hb).2
    nlinarith
  have h6 : 0 < γ * Real.exp (-s') := mul_pos hγ (Real.exp_pos _)
  nlinarith

end Times

/-! ## The frozen process and the box indicator -/

section Frozen

variable {n : ℕ} {ι : Type} [Fintype ι] {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

open scoped Classical in
omit [∀ k, MeasurableSpace (Ωs k)] in
/-- One step of the frozen process. -/
private theorem sbk_succ (g : GridNodes n) (γ : ℝ) (G : ℕ → Set (ι → ℝ)) (x : ℝ) (k₀ : ℕ)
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
private theorem sbk_move (g : GridNodes n) (γ : ℝ) (G : ℕ → Set (ι → ℝ)) (x : ℝ) (k₀ : ℕ)
    (z₀ : GridSpace ι n Ωs → ι → ℝ) (ω : GridSpace ι n Ωs) (m : ℕ)
    (hact : frozenActive g γ G x k₀ z₀ m ω) (hbox : ∀ y, |drawAt ω (k₀ + m) y| ≤ x) :
    frozenSeq g γ G x k₀ z₀ ω (m + 1) = (true, (frozenSeq g γ G x k₀ z₀ ω m).2 +
      Real.sqrt (g.stepVarN γ (k₀ + m)) • drawAt ω (k₀ + m)) := by
  rw [sbk_succ, ite_eq_left ⟨hact.1, hact.2, hbox⟩]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- Otherwise the frozen process stays and dies. -/
private theorem sbk_stay (g : GridNodes n) (γ : ℝ) (G : ℕ → Set (ι → ℝ)) (x : ℝ) (k₀ : ℕ)
    (z₀ : GridSpace ι n Ωs → ι → ℝ) (ω : GridSpace ι n Ωs) (m : ℕ)
    (h : ¬(frozenActive g γ G x k₀ z₀ m ω ∧ ∀ y, |drawAt ω (k₀ + m) y| ≤ x)) :
    frozenSeq g γ G x k₀ z₀ ω (m + 1) = (false, (frozenSeq g γ G x k₀ z₀ ω m).2) := by
  rw [sbk_succ, ite_eq_right fun h' => h ⟨⟨h'.1, h'.2.1⟩, h'.2.2⟩]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- Alive at `j`: every earlier step was active with a bounded draw. -/
private theorem sbk_alive (g : GridNodes n) (γ : ℝ) (G : ℕ → Set (ι → ℝ)) (x : ℝ) (k₀ : ℕ)
    (z₀ : GridSpace ι n Ωs → ι → ℝ) (ω : GridSpace ι n Ωs) (j : ℕ)
    (h : (frozenSeq g γ G x k₀ z₀ ω j).1 = true) :
    ∀ t < j, frozenActive g γ G x k₀ z₀ t ω ∧ ∀ y, |drawAt ω (k₀ + t) y| ≤ x := by
  induction j with
  | zero => intro t ht; omega
  | succ j ih =>
    have hj : frozenActive g γ G x k₀ z₀ j ω ∧ ∀ y, |drawAt ω (k₀ + j) y| ≤ x := by
      by_contra hc
      rw [sbk_stay g γ G x k₀ z₀ ω j hc] at h
      exact Bool.false_ne_true h
    intro t ht
    rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht | ht
    · exact ih hj.1.1 t ht
    · exact ht ▸ hj

omit [Fintype ι] in
/-- The draw of step `k` is measurable for the past at node `k + 1`. -/
private theorem sbk_drawAt_meas (k : ℕ) :
    Measurable[gridPast (k + 1)] (fun ω : GridSpace ι n Ωs => drawAt ω k) := by
  let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast (k + 1)
  by_cases h : k < n
  · simp only [drawAt, dite_eq_left h]
    exact Measurable.of_comap_le
      (le_sup_of_le_right (le_iSup₂_of_le (⟨k, h⟩ : Fin n) (Nat.lt_succ_self k) le_rfl))
  · simp only [drawAt, dite_eq_right h]
    exact measurable_const

/-- The box indicator is Borel. -/
private theorem sbk_boxInd_meas (x : ℝ) : Measurable (boxInd (ι := ι) x) := by
  have hS : MeasurableSet {w : ι → ℝ | ∀ y, |w y| ≤ x} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun y =>
      measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply y)) measurable_const
  unfold boxInd
  exact Measurable.ite hS measurable_const measurable_const

/-- A box-truncated coordinate of a standard Gaussian vector has mean `0`. -/
private theorem sbk_integral_boxInd (x : ℝ) (y : ι) :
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
private theorem sbk_lin_condExp (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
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
      refine (((sbk_boxInd_meas x).comp measurable_snd).mul_const c).mul ?_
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
        ((sbk_boxInd_meas x).mul (measurable_pi_apply y)).aestronglyMeasurable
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
      rw [integral_const_mul, sbk_integral_boxInd, mul_zero]
  · have e : (fun ω : GridSpace ι n Ωs => boxInd x (drawAt ω k) * c * ∑ y, A ω y * drawAt ω k y) =
        fun ω => boxInd x (drawAt ω k) * c * 0 := funext fun ω => by
      simp [drawAt, dite_eq_right h]
    rw [e]
    simp only [mul_zero]
    rw [show (fun _ : GridSpace ι n Ωs => (0 : ℝ)) = 0 from rfl, condExp_zero]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- An active step with a bounded draw moves the value of the frozen process. -/
private theorem sbk_move2 (g : GridNodes n) (γ : ℝ) (G : ℕ → Set (ι → ℝ)) (x : ℝ) (k₀ : ℕ)
    (z₀ : GridSpace ι n Ωs → ι → ℝ) (ω : GridSpace ι n Ωs) (m : ℕ)
    (hact : frozenActive g γ G x k₀ z₀ m ω) (hbox : ∀ y, |drawAt ω (k₀ + m) y| ≤ x) :
    (frozenSeq g γ G x k₀ z₀ ω (m + 1)).2 = (frozenSeq g γ G x k₀ z₀ ω m).2 +
      Real.sqrt (g.stepVarN γ (k₀ + m)) • drawAt ω (k₀ + m) := by
  rw [sbk_move g γ G x k₀ z₀ ω m hact hbox]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- Otherwise the value of the frozen process stays. -/
private theorem sbk_stay2 (g : GridNodes n) (γ : ℝ) (G : ℕ → Set (ι → ℝ)) (x : ℝ) (k₀ : ℕ)
    (z₀ : GridSpace ι n Ωs → ι → ℝ) (ω : GridSpace ι n Ωs) (m : ℕ)
    (h : ¬(frozenActive g γ G x k₀ z₀ m ω ∧ ∀ y, |drawAt ω (k₀ + m) y| ≤ x)) :
    (frozenSeq g γ G x k₀ z₀ ω (m + 1)).2 = (frozenSeq g γ G x k₀ z₀ ω m).2 := by
  rw [sbk_stay g γ G x k₀ z₀ ω m h]

/-- A draw in the box of half-width `x`, scaled by `√v`, has sup norm at most `√v · x`. -/
private theorem sbk_norm_le (v : ℝ) {x : ℝ} (hx : 0 ≤ x) {w : ι → ℝ} (hw : ∀ y, |w y| ≤ x) :
    ‖Real.sqrt v • w‖ ≤ Real.sqrt v * x := by
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg v)]
  refine mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hx).2 fun y => ?_)
    (Real.sqrt_nonneg v)
  rw [Real.norm_eq_abs]
  exact hw y

/-- The segment from `b` to `b + √v • w`, with `w` in the box, stays in the closed ball of radius
`√v · x`. -/
private theorem sbk_mem_ball (b : ι → ℝ) (v : ℝ) {x u : ℝ} (hx : 0 ≤ x)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) {w : ι → ℝ} (hw : ∀ y, |w y| ≤ x) :
    b + u • (Real.sqrt v • w) ∈ Metric.closedBall b (Real.sqrt v * x) := by
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg hu.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hu.2).trans (sbk_norm_le v hx hw)

/-- Mean value bound: on a closed ball inside `U` where `‖DF‖ ≤ K`, `|F(y) − F(b)| ≤ K r`. -/
private theorem sbk_incr_le {F : (ι → ℝ) → ℝ} {U : Set (ι → ℝ)}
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
private theorem sbk_meas2 {α Θ X : Type*} {mα : MeasurableSpace α} [MeasurableSpace Θ]
    [MeasurableSpace X] {F : Θ → X → ℝ} (hF : Measurable fun p : Θ × X => F p.1 p.2)
    {a : α → Θ} {b : α → X} (ha : Measurable a) (hb : Measurable b) :
    Measurable fun x => F (a x) (b x) :=
  hF.comp (ha.prodMk hb)

open scoped Classical in
/-- Conditioning on the past at node `k`, for an observable `F(θ, ·)` whose parameter `θ` is
measurable for the past: on a past event `A` on which the ball conditions hold at `Z`, the
conditional mean of the frozen increment `D` is `(v/2) ΔF(θ, Z)` on `A` up to
`K · taylorErr(|ι|, v, x)`. -/
private theorem sbk_cond {Θ : Type*} [MeasurableSpace Θ] (P : ∀ k, Measure (Ωs k))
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
  have hFt : ∀ t, Measurable (F t) := fun t => sbk_meas2 hFm measurable_const measurable_id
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
      sbk_meas2 hFm (by fun_prop) (by fun_prop)
    have h2 : Measurable fun q : (ℝ × Θ × (ι → ℝ)) × (ι → ℝ) => F q.1.2.1 q.1.2.2 :=
      sbk_meas2 hFm (by fun_prop) (by fun_prop)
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
    · have hmem := sbk_mem_ball (Z ω) v hx0 (Set.right_mem_Icc.2 zero_le_one) hw
      rw [one_smul] at hmem
      exact sbk_incr_le (hU _) (hF _) (hball ω hω) (hK ω hω) hmem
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

/-- The partial derivative `∂_y F(θ, ·)` agrees, wherever `F(θ, ·)` is differentiable, with a
function that is Borel jointly in `(θ, Z)` (the lower limit of the difference quotients). -/
private theorem sbk_fderiv_meas [DecidableEq ι] {Θ : Type*} [MeasurableSpace Θ]
    (F : Θ → (ι → ℝ) → ℝ)
    (hF : Measurable fun p : Θ × (ι → ℝ) => F p.1 p.2) (y : ι) :
    ∃ Φ : Θ × (ι → ℝ) → ℝ, Measurable Φ ∧ ∀ t Z, DifferentiableAt ℝ (F t) Z →
      Φ (t, Z) = fderiv ℝ (F t) Z (Pi.single y 1) := by
  classical
  refine ⟨fun p => Filter.liminf (fun i : ℕ => ((i : ℝ) + 1) *
    (F p.1 (p.2 + (1 / ((i : ℝ) + 1)) • (Pi.single y 1 : ι → ℝ)) - F p.1 p.2)) Filter.atTop,
    ?_, ?_⟩
  · refine Measurable.liminf fun i => measurable_const.mul ((sbk_meas2 hF measurable_fst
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

end Frozen

section Linear

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A linear functional on `ι → ℝ` in coordinates. -/
private theorem sbk_clm_apply (L : (ι → ℝ) →L[ℝ] ℝ) (ξ : ι → ℝ) :
    L ξ = ∑ y, L (Pi.single y 1) * ξ y := by
  have e : ξ = ∑ y, ξ y • (Pi.single y 1 : ι → ℝ) := by
    ext z
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [e]
  simp [map_sum, map_smul, mul_comm]

/-- A coordinate of a linear functional is at most its norm. -/
private theorem sbk_clm_coord (L : (ι → ℝ) →L[ℝ] ℝ) (y : ι) : |L (Pi.single y 1)| ≤ ‖L‖ := by
  have h := L.le_opNorm (Pi.single y 1)
  rw [Pi.norm_single, norm_one, mul_one, Real.norm_eq_abs] at h
  exact h

/-- On a box `‖ξ‖_∞ ≤ x`, a linear functional is at most `‖L‖ x`. -/
private theorem sbk_clm_box (L : (ι → ℝ) →L[ℝ] ℝ) {ξ : ι → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (hξ : ∀ y, |ξ y| ≤ x) : |∑ y, L (Pi.single y 1) * ξ y| ≤ ‖L‖ * x := by
  rw [← sbk_clm_apply, ← Real.norm_eq_abs]
  refine (L.le_opNorm ξ).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact (pi_norm_le_iff_of_nonneg hx).2 fun y => by rw [Real.norm_eq_abs]; exact hξ y

end Linear

/-! ## The run: adaptedness and the conditional mean of one step -/

section RunTools

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The frozen run with the history-dependent guard is adapted: the state at relative index `m`
and its alive and active events are measurable at node `k₀ + m`. -/
private theorem sbk_st (r : Run l n Ωs) (hγ : 0 < r.γ) (hbase : r.BaseOK)
    (hz : Measurable[gridPast r.k₀] r.z₀) (m : ℕ) :
    Measurable[gridPast (r.k₀ + m)] (fun ω => (r.st ω m).2) ∧
      MeasurableSet[gridPast (r.k₀ + m)] {ω | (r.st ω m).1 = true} ∧
      MeasurableSet[gridPast (r.k₀ + m)] {ω | frozenActive r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ m ω} :=
          by
  classical
  have hguard : ∀ k, MeasurableSet {q : {H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      (Site l → ℝ) | q.2 ∈ respGuardSet' q.1.1 r.E r.γ r.gp.q r.gp.J r.gp.Ac r.gp.KV r.gp.K40
        ((l : ℝ) ^ 2) 40 r.g k} := fun k =>
    stopRun_guard_measurable _ _ hγ _ _ _ _ _ _ _ _ k
  have hH : ∀ m, Measurable[gridPast (r.k₀ + m)] fun ω =>
      (⟨r.H0 ω, hbase.2 ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}) := fun m =>
    (hbase.1.mono (gridPast_mono (by omega)) le_rfl).subtype_mk
  have key : Measurable[gridPast (r.k₀ + m)] (fun ω => (r.st ω m).2) ∧
      MeasurableSet[gridPast (r.k₀ + m)] {ω | (r.st ω m).1 = true} := by
    induction m with
    | zero => exact ⟨hz, @MeasurableSet.const _ (gridPast (r.k₀ + 0)) (true = true)⟩
    | succ m ih =>
      have hle : gridPast (ι := Site l) (n := n) (Ωs := Ωs) (r.k₀ + m) ≤
          gridPast (r.k₀ + (m + 1)) := gridPast_mono (Nat.le_succ _)
      let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + (m + 1))
      have hZ : Measurable (fun ω => (r.st ω m).2) := ih.1.mono hle le_rfl
      have hdraw : Measurable (fun ω : GridSpace (Site l) n Ωs => drawAt ω (r.k₀ + m)) :=
        sbk_drawAt_meas (r.k₀ + m)
      have hbox : MeasurableSet
          {ω : GridSpace (Site l) n Ωs | ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x} := by
        rw [Set.ofPred_forall]
        exact MeasurableSet.iInter fun y =>
          measurableSet_le (continuous_abs.measurable.comp ((measurable_pi_apply y).comp hdraw))
            measurable_const
      have hgd : MeasurableSet {ω | (r.st ω m).2 ∈ r.guard ω (r.k₀ + m)} :=
        ((hH (m + 1)).prodMk hZ) (hguard (r.k₀ + m))
      have hstep : MeasurableSet {ω | (r.st ω m).1 = true ∧
          (r.st ω m).2 ∈ r.guard ω (r.k₀ + m) ∧ ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x} :=
        (hle _ ih.2).inter (hgd.inter hbox)
      have hval : (fun ω => (r.st ω (m + 1)).2) = fun ω =>
          if (r.st ω m).1 = true ∧ (r.st ω m).2 ∈ r.guard ω (r.k₀ + m) ∧
              ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x then
            (r.st ω m).2 + Real.sqrt (r.g.stepVarN r.γ (r.k₀ + m)) • drawAt ω (r.k₀ + m)
          else (r.st ω m).2 := by
        funext ω
        exact apply_ite Prod.snd _ _ _
      have halive : {ω | (r.st ω (m + 1)).1 = true} =
          {ω | (r.st ω m).1 = true ∧ (r.st ω m).2 ∈ r.guard ω (r.k₀ + m) ∧
            ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Run.st, frozenSeq]
        split_ifs with h
        · exact iff_of_true rfl h
        · exact iff_of_false (by simp) h
      refine ⟨?_, halive ▸ hstep⟩
      rw [hval]
      exact Measurable.ite hstep
        (hZ.add (hdraw.const_smul (Real.sqrt (r.g.stepVarN r.γ (r.k₀ + m))))) hZ
  have hg : MeasurableSet[gridPast (r.k₀ + m)] {ω | (r.st ω m).2 ∈ r.guard ω (r.k₀ + m)} :=
    ((hH m).prodMk key.1) (hguard (r.k₀ + m))
  exact ⟨key.1, key.2, key.2.inter hg⟩

open scoped Classical in
/-- On an active step of the run, for an observable `F(θ, ·)` whose parameter `θ` is measurable
for the past at the node of the step, the conditional mean of the increment is `(v_k/2)ΔF_{k+1}`
up to `K · taylorErr(|ι|, v_k, x)`. -/
private theorem sbk_condMean {Θ : Type*} [MeasurableSpace Θ] (P : ∀ k, Measure (Ωs k))
    [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs) (hγ : 0 < r.γ) (hbase : r.BaseOK)
    (hz : Measurable[gridPast r.k₀] r.z₀) {K : ℝ} (hx : 1 ≤ r.x) (hK0 : 0 ≤ K)
    (θ : GridSpace (Site l) n Ωs → Θ) (j : ℕ) (hθ : Measurable[gridPast (r.k₀ + j)] θ)
    (F : Θ → ℕ → (Site l → ℝ) → ℝ)
    (hFm : ∀ k, Measurable fun p : Θ × (Site l → ℝ) => F p.1 k p.2)
    (U : Θ → ℕ → Set (Site l → ℝ)) (hU : ∀ t k, IsOpen (U t k))
    (hF : ∀ t k, ContDiffOn ℝ 3 (F t k) (U t k))
    (hball : ∀ ω, ∀ z ∈ r.guard ω (r.k₀ + j),
      Metric.closedBall z (Real.sqrt (r.g.stepVarN r.γ (r.k₀ + j)) * r.x) ⊆
        U (θ ω) (r.k₀ + j + 1))
    (hK : ∀ ω, ∀ z ∈ r.guard ω (r.k₀ + j),
      ∀ z' ∈ Metric.closedBall z (Real.sqrt (r.g.stepVarN r.γ (r.k₀ + j)) * r.x),
        ∀ i ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ i (F (θ ω) (r.k₀ + j + 1)) z'‖ ≤ K) :
    ∀ᵐ ω ∂gridMeasure P, frozenActive r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ j ω →
      |(gridMeasure P)[fun ω' => F (θ ω') (r.k₀ + j + 1) (r.st ω' (j + 1)).2 -
          F (θ ω') (r.k₀ + j + 1) (r.st ω' j).2 | gridPast (r.k₀ + j)] ω -
        r.g.stepVarN r.γ (r.k₀ + j) / 2 *
          laplacianAt (F (θ ω) (r.k₀ + j + 1)) (r.st ω j).2| ≤
      K * taylorErr (Fintype.card (Site l)) (r.g.stepVarN r.γ (r.k₀ + j)) r.x := by
  have hx0 : 0 ≤ r.x := by linarith
  have hv : 0 ≤ r.g.stepVarN r.γ (r.k₀ + j) := (sbk_stepVar_le r.g hγ.le _).1
  by_cases h : r.k₀ + j < n
  · obtain ⟨hZ, -, hA⟩ := sbk_st r hγ hbase hz j
    refine sbk_cond P ⟨r.k₀ + j, h⟩ θ hθ (fun ω => (r.st ω j).2) hZ
      {ω | frozenActive r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ j ω} hA
      (F := fun t => F t (r.k₀ + j + 1)) (hFm _)
      (U := fun t => U t (r.k₀ + j + 1)) (fun t => hU t _) (fun t => hF t _) hv hx hK0
      (fun ω hω => hball ω _ hω.2) (fun ω hω => hK ω _ hω.2) _ fun ω => ?_
    have hd : drawAt ω (r.k₀ + j) = ω.2.1 ⟨r.k₀ + j, h⟩ := dite_eq_left h
    by_cases hact : frozenActive r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ j ω
    · rw [Set.indicator_of_mem
        (show ω ∈ {ω | frozenActive r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ j ω} from hact), one_mul]
      by_cases hbox : ∀ y, |drawAt ω (r.k₀ + j) y| ≤ r.x
      · change F (θ ω) (r.k₀ + j + 1)
            (frozenSeq r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ ω (j + 1)).2 -
          F (θ ω) (r.k₀ + j + 1) (frozenSeq r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ ω j).2 = _
        rw [sbk_move2 r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ ω j hact hbox, ite_eq_left, hd]
        · rfl
        exact hd ▸ hbox
      · change F (θ ω) (r.k₀ + j + 1)
            (frozenSeq r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ ω (j + 1)).2 -
          F (θ ω) (r.k₀ + j + 1) (frozenSeq r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ ω j).2 = _
        rw [sbk_stay2 r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ ω j fun h' => hbox h'.2, ite_eq_right]
        · rfl
        exact hd ▸ hbox
    · rw [Set.indicator_of_notMem
        (show ω ∉ {ω | frozenActive r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ j ω} from hact), zero_mul]
      change F (θ ω) (r.k₀ + j + 1)
            (frozenSeq r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ ω (j + 1)).2 -
          F (θ ω) (r.k₀ + j + 1) (frozenSeq r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ ω j).2 = _
      rw [sbk_stay2 r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ ω j fun h' => hact h'.1, sub_self]
  · have hv0 : r.g.stepVarN r.γ (r.k₀ + j) = 0 := by rw [GridNodes.stepVarN, dite_eq_right h]
    have hinc : (fun ω' => F (θ ω') (r.k₀ + j + 1) (r.st ω' (j + 1)).2 -
        F (θ ω') (r.k₀ + j + 1) (r.st ω' j).2) = 0 := by
      funext ω'
      have hstay : (r.st ω' (j + 1)).2 = (r.st ω' j).2 := by
        by_cases hm : frozenActive r.g r.γ (r.guard ω') r.x r.k₀ r.z₀ j ω' ∧
            ∀ y, |drawAt ω' (r.k₀ + j) y| ≤ r.x
        · change (frozenSeq r.g r.γ (r.guard ω') r.x r.k₀ r.z₀ ω' (j + 1)).2 = _
          rw [sbk_move2 r.g r.γ (r.guard ω') r.x r.k₀ r.z₀ ω' j hm.1 hm.2, hv0, Real.sqrt_zero,
            zero_smul, add_zero]
          rfl
        · exact sbk_stay2 r.g r.γ (r.guard ω') r.x r.k₀ r.z₀ ω' j hm
      rw [hstay, sub_self, Pi.zero_apply]
    refine Filter.Eventually.of_forall fun ω _ => ?_
    rw [hinc, condExp_zero, Pi.zero_apply, hv0, zero_div, zero_mul, sub_self, abs_zero]
    refine mul_nonneg hK0 ?_
    unfold taylorErr gaussTail
    have h2 := Real.rpow_nonneg (Nat.cast_nonneg (Fintype.card (Site l)) : (0 : ℝ) ≤ _) (3 / 2)
    have h1 := Real.rpow_nonneg (le_refl (0 : ℝ)) (3 / 2)
    positivity

end RunTools

/-! ## The leftover terms and the one-step drift -/

section Err

variable {l : ℕ} [NeZero l] {n : ℕ}

open scoped Classical in
/-- `|ΔF(Z)| ≤ d ‖D²F(Z)‖`. -/
private theorem sbk_lap_le {ι : Type} [Fintype ι] (F : (ι → ℝ) → ℝ)
    (Z : ι → ℝ) : |laplacianAt F Z| ≤ Fintype.card ι * ‖iteratedFDeriv ℝ 2 F Z‖ := by
  unfold laplacianAt
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h : ∀ y ∈ (Finset.univ : Finset ι),
      |iteratedFDeriv ℝ 2 F Z (fun _ => Pi.single y 1)| ≤ ‖iteratedFDeriv ℝ 2 F Z‖ := by
    intro y _
    rw [← Real.norm_eq_abs]
    refine ((iteratedFDeriv ℝ 2 F Z).le_opNorm _).trans ?_
    refine mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      fun _ _ => ?_)
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun z => ?_
    rw [Pi.single_apply]
    split_ifs <;> simp
  refine (Finset.sum_le_sum h).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- `|v_k − β_k Δs_k| ≤ Δs_k²` for `γ ≤ 1` and `Δs_k ≤ 1`. -/
private theorem sbk_vβ (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (k : ℕ)
    (hΔ1 : gridTime g (k + 1) - gridTime g k ≤ 1) :
    |g.stepVarN γ k - remVar γ (gridTime g k) * (gridTime g (k + 1) - gridTime g k)| ≤
      (gridTime g (k + 1) - gridTime g k) ^ 2 := by
  have hΔ0 : 0 ≤ gridTime g (k + 1) - gridTime g k :=
    sub_nonneg.2 (sbk_time_mono g (Nat.le_succ k))
  have hx : Real.exp (-gridTime g (k + 1)) =
      Real.exp (-gridTime g k) * Real.exp (-(gridTime g (k + 1) - gridTime g k)) := by
    rw [← Real.exp_add]; congr 1; ring
  have e : g.stepVarN γ k - remVar γ (gridTime g k) * (gridTime g (k + 1) - gridTime g k) =
      -(γ * Real.exp (-gridTime g k)) * (Real.exp (-(gridTime g (k + 1) - gridTime g k)) - 1 -
        -(gridTime g (k + 1) - gridTime g k)) := by
    rw [sbk_stepVar_eq]
    unfold remVar
    rw [hx]
    ring
  rw [e, abs_mul, abs_neg, abs_of_pos (by positivity)]
  have h1 := Real.abs_exp_sub_one_sub_id_le (x := -(gridTime g (k + 1) - gridTime g k))
    (by rw [abs_neg, abs_of_nonneg hΔ0]; exact hΔ1)
  rw [neg_sq] at h1
  have h2 : γ * Real.exp (-gridTime g k) ≤ 1 := by
    have := Real.exp_le_one_iff.2 (neg_nonpos.2 (sbk_time_nonneg g k))
    nlinarith [Real.exp_pos (-gridTime g k)]
  calc γ * Real.exp (-gridTime g k) * |Real.exp (-(gridTime g (k + 1) - gridTime g k)) - 1 -
        -(gridTime g (k + 1) - gridTime g k)| ≤ 1 * (gridTime g (k + 1) - gridTime g k) ^ 2 :=
        mul_le_mul h2 h1 (abs_nonneg _) zero_le_one
    _ = _ := one_mul _

/-- `truncCap` is monotone in the order. -/
private theorem sbk_truncCap_mono (d n : ℕ) {N D D' : ℝ} (hN : 1 ≤ N) (h : D ≤ D') :
    truncCap d n N D ≤ truncCap d n N D' := by
  unfold truncCap
  refine Real.sqrt_le_sqrt ?_
  have := Real.log_nonneg hN
  nlinarith

/-- The torus of side `l` has `l²` sites. -/
private theorem sbk_card : ((Fintype.card (Site l) : ℕ) : ℝ) = (l : ℝ) ^ 2 := by
  rw [Fintype.card_prod, ZMod.card]
  push_cast
  ring
/-- The leftover terms of the one-step bounds (last step, Taylor errors, second-order time
errors) are at most `8/N_g³` once `N_g ≥ 4`. -/
private theorem sbk_err (g : GridNodes n) {γ x N A : ℝ} {d k₀ : ℕ} (hN : 4 ≤ N)
    (hA : 0 ≤ A) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hd1 : 1 ≤ d) (hdN : (d : ℝ) ≤ N)
    (hx : 1 ≤ x) (hxN : x ^ 2 ≤ N)
    (hcap : truncCap d n N (A + 4) ≤ x) (hmesh : g.mesh ≤ N ^ (-(2 * A + 10)))
    (hT : gridTime g n - gridTime g k₀ ≤ 1 + Real.log d) (hk₀ : k₀ ≤ n) :
    Real.sqrt (γ * N ^ (-(2 * A + 10))) * N ^ A * x +
        ∑ k ∈ Finset.Ico k₀ n, (N ^ A * taylorErr d (g.stepVarN γ k) x +
          3 * d * N ^ A * (gridTime g (k + 1) - gridTime g k) ^ 2) ≤
      8 / N ^ 3 := by
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  set K := N ^ A with hKdef
  set ε := N ^ (-(A + 5)) with hεdef
  have hK1 : 1 ≤ K := Real.one_le_rpow hN1 hA
  have hε0 : 0 < ε := Real.rpow_pos_of_pos hN0 _
  have hδ : N ^ (-(2 * A + 10)) = ε ^ 2 := by
    rw [hεdef, sq, ← Real.rpow_add hN0]
    ring_nf
  have hKε : K * ε = 1 / N ^ 5 := by
    rw [hKdef, hεdef, ← Real.rpow_add hN0, show A + -(A + 5) = -((5 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg hN0.le, Real.rpow_natCast, one_div]
  have hε1 : ε ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
  have hx0 : 0 ≤ x := by linarith
  have hxN' : x ≤ N := by nlinarith
  have hd0 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hstep : ∀ k, 0 ≤ g.stepVarN γ k ∧ g.stepVarN γ k ≤ ε ^ 2 ∧
      0 ≤ gridTime g (k + 1) - gridTime g k ∧ gridTime g (k + 1) - gridTime g k ≤ ε ^ 2 := by
    intro k
    obtain ⟨h1, h2⟩ := sbk_stepVar_le g hγ.le k
    have h3 := (sbk_step_le_mesh g k).trans hmesh
    rw [hδ] at h3
    have h4 : 0 ≤ gridTime g (k + 1) - gridTime g k :=
      sub_nonneg.2 (sbk_time_mono g (Nat.le_succ k))
    refine ⟨h1, ?_, h4, h3⟩
    calc g.stepVarN γ k ≤ γ * (gridTime g (k + 1) - gridTime g k) := h2
      _ ≤ 1 * ε ^ 2 := mul_le_mul hγ1 h3 h4 zero_le_one
      _ = ε ^ 2 := one_mul _
  -- the last step
  have hE1 : Real.sqrt (γ * N ^ (-(2 * A + 10))) * K * x ≤ 1 / N ^ 4 := by
    have h1 : Real.sqrt (γ * N ^ (-(2 * A + 10))) ≤ ε := by
      rw [hδ, Real.sqrt_le_left hε0.le]
      nlinarith [sq_nonneg ε]
    calc Real.sqrt (γ * N ^ (-(2 * A + 10))) * K * x ≤ ε * K * x :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by linarith)) hx0
      _ = x / N ^ 5 := by rw [mul_comm ε, hKε]; ring
      _ ≤ N / N ^ 5 := div_le_div_of_nonneg_right hxN' (by positivity)
      _ = 1 / N ^ 4 := by field_simp
  -- the summed errors
  have hE2 : ∑ k ∈ Finset.Ico k₀ n, (K * taylorErr d (g.stepVarN γ k) x +
      3 * d * K * (gridTime g (k + 1) - gridTime g k) ^ 2) ≤ 7 / N ^ 3 := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      have : k₀ = 0 := by omega
      subst this
      simp only [Finset.Ico_self, Finset.sum_empty]
      positivity
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h2nd : 0 < 2 * (n : ℝ) * d := by positivity
    -- the Gaussian tail at the cap
    have hgt : Real.exp (-x ^ 2 / 2) ≤ 1 / (2 * n * d) := by
      have hlog0 : 0 ≤ Real.log (2 * n * d) := Real.log_nonneg (by nlinarith)
      have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN1
      have ht : 0 ≤ 2 * Real.log (2 * n * d) + 2 * (A + 4 + 2) * Real.log N := by positivity
      have hx2 : 2 * Real.log (2 * n * d) + 2 * (A + 4 + 2) * Real.log N ≤ x ^ 2 := by
        have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hcap 2
        rwa [Real.sq_sqrt ht] at h
      have h1 : -x ^ 2 / 2 ≤ -Real.log (2 * n * d) := by nlinarith
      calc Real.exp (-x ^ 2 / 2) ≤ Real.exp (-Real.log (2 * n * d)) := Real.exp_le_exp.2 h1
        _ = 1 / (2 * n * d) := by rw [Real.exp_neg, Real.exp_log h2nd, one_div]
    have hterm : ∀ k ∈ Finset.Ico k₀ n, K * taylorErr d (g.stepVarN γ k) x +
        3 * d * K * (gridTime g (k + 1) - gridTime g k) ^ 2 ≤
          (d : ℝ) ^ 2 * g.stepVarN γ k / (2 * N ^ 5) + 3 * N / (n * N ^ 5) +
            3 * d * (gridTime g (k + 1) - gridTime g k) / N ^ 5 := fun k _ => by
      obtain ⟨hv0, hvε, hΔ0, hΔε⟩ := hstep k
      set v := g.stepVarN γ k
      set Δ := gridTime g (k + 1) - gridTime g k
      have hsv : Real.sqrt v ≤ ε := by
        rw [Real.sqrt_le_left hε0.le]; exact hvε
      have hv32 : v ^ (3 / 2 : ℝ) ≤ v * ε := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' hv0 (by norm_num),
          Real.rpow_one, ← Real.sqrt_eq_rpow]
        exact mul_le_mul_of_nonneg_left hsv hv0
      have hd32 : (d : ℝ) ^ (3 / 2 : ℝ) ≤ (d : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hd0 (by norm_num)
      have hgT : 0 ≤ gaussTail d x := by unfold gaussTail; positivity
      have hgT2 : gaussTail d x ≤ (d : ℝ) * (3 * N) * (1 / (2 * n * d)) := by
        unfold gaussTail
        refine mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hgt
          (Real.exp_pos _).le (by positivity)
      have hc : Real.sqrt v / x + v / 2 ≤ 2 * ε := by
        have h1 : Real.sqrt v / x ≤ Real.sqrt v := div_le_self (Real.sqrt_nonneg _) hx
        nlinarith
      have hT1 : taylorErr d v x ≤ (d : ℝ) ^ 2 * (v * ε) / 2 +
          2 * ε * ((d : ℝ) * (3 * N) * (1 / (2 * n * d))) := by
        unfold taylorErr
        have h1 : (d : ℝ) ^ (3 / 2 : ℝ) * v ^ (3 / 2 : ℝ) ≤ (d : ℝ) ^ 2 * (v * ε) :=
          mul_le_mul hd32 hv32 (Real.rpow_nonneg hv0 _) (by positivity)
        have h2 : (Real.sqrt v / x + v / 2) * gaussTail d x ≤
            2 * ε * ((d : ℝ) * (3 * N) * (1 / (2 * n * d))) :=
          mul_le_mul hc hgT2 hgT (by positivity)
        linarith
      have hT2 : 3 * d * K * Δ ^ 2 ≤ 3 * d * Δ / N ^ 5 := by
        have h1 : Δ ^ 2 ≤ ε ^ 2 * Δ := by rw [sq]; exact mul_le_mul_of_nonneg_right hΔε hΔ0
        have h2 : K * ε ^ 2 ≤ 1 / N ^ 5 := by
          rw [sq, ← mul_assoc, hKε]
          exact mul_le_of_le_one_right (by positivity) hε1
        calc 3 * d * K * Δ ^ 2 ≤ 3 * d * K * (ε ^ 2 * Δ) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 3 * d * Δ * (K * ε ^ 2) := by ring
          _ ≤ 3 * d * Δ * (1 / N ^ 5) := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = 3 * d * Δ / N ^ 5 := by ring
      have hT1' : K * taylorErr d v x ≤ (d : ℝ) ^ 2 * v / (2 * N ^ 5) + 3 * N / (n * N ^ 5) := by
        have e : K * ((d : ℝ) ^ 2 * (v * ε) / 2 + 2 * ε * ((d : ℝ) * (3 * N) * (1 / (2 * n * d)))) =
            (K * ε) * ((d : ℝ) ^ 2 * v / 2 + 3 * N / n) := by
          field_simp
        calc K * taylorErr d v x ≤ K * ((d : ℝ) ^ 2 * (v * ε) / 2 +
              2 * ε * ((d : ℝ) * (3 * N) * (1 / (2 * n * d)))) :=
              mul_le_mul_of_nonneg_left hT1 (by linarith)
          _ = _ := by rw [e, hKε]; field_simp
      linarith
    have h1 : ∑ k ∈ Finset.Ico k₀ n, g.stepVarN γ k ≤ 1 :=
      (sbk_sum_stepVar g hγ.le hk₀).trans hγ1
    have h0 : 0 ≤ ∑ k ∈ Finset.Ico k₀ n, g.stepVarN γ k :=
      Finset.sum_nonneg fun k _ => (hstep k).1
    have h2 : (((n - k₀ : ℕ) : ℝ)) ≤ n := by exact_mod_cast Nat.sub_le n k₀
    have h3 : 1 + Real.log d ≤ d := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < d)]
    have hN5 : 0 < N ^ 5 := by positivity
    have S1 : ∑ k ∈ Finset.Ico k₀ n, (d : ℝ) ^ 2 * g.stepVarN γ k / (2 * N ^ 5) ≤
        1 / (2 * N ^ 3) := by
      rw [← Finset.sum_div, ← Finset.mul_sum]
      have hd2 : (d : ℝ) ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ (by linarith) hdN 2
      calc ((d : ℝ) ^ 2 * ∑ k ∈ Finset.Ico k₀ n, g.stepVarN γ k) / (2 * N ^ 5)
          ≤ N ^ 2 * 1 / (2 * N ^ 5) :=
            div_le_div_of_nonneg_right (mul_le_mul hd2 h1 h0 (by positivity)) (by positivity)
        _ = 1 / (2 * N ^ 3) := by field_simp
    have S2 : ∑ k ∈ Finset.Ico k₀ n, 3 * N / (n * N ^ 5) ≤ 1 / N ^ 3 := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      calc (((n - k₀ : ℕ) : ℝ)) * (3 * N / (n * N ^ 5)) ≤ n * (3 * N / (n * N ^ 5)) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = 3 / N ^ 4 := by field_simp
        _ ≤ 1 / N ^ 3 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [pow_pos hN0 3]
    have S3 : ∑ k ∈ Finset.Ico k₀ n, 3 * d * (gridTime g (k + 1) - gridTime g k) / N ^ 5 ≤
        3 / N ^ 3 := by
      rw [← Finset.sum_div, ← Finset.mul_sum, sbk_sum_step g hk₀]
      have h4 : gridTime g n - gridTime g k₀ ≤ N := by linarith
      have h5 : 0 ≤ gridTime g n - gridTime g k₀ := sub_nonneg.2 (sbk_time_mono g hk₀)
      calc 3 * d * (gridTime g n - gridTime g k₀) / N ^ 5 ≤ 3 * N * N / N ^ 5 :=
            div_le_div_of_nonneg_right (mul_le_mul (by linarith) h4 h5 (by positivity))
              (by positivity)
        _ = 3 / N ^ 3 := by field_simp
    calc ∑ k ∈ Finset.Ico k₀ n, (K * taylorErr d (g.stepVarN γ k) x +
          3 * d * K * (gridTime g (k + 1) - gridTime g k) ^ 2)
        ≤ ∑ k ∈ Finset.Ico k₀ n, ((d : ℝ) ^ 2 * g.stepVarN γ k / (2 * N ^ 5) +
            3 * N / (n * N ^ 5) + 3 * d * (gridTime g (k + 1) - gridTime g k) / N ^ 5) :=
          Finset.sum_le_sum hterm
      _ = (∑ k ∈ Finset.Ico k₀ n, (d : ℝ) ^ 2 * g.stepVarN γ k / (2 * N ^ 5)) +
            (∑ k ∈ Finset.Ico k₀ n, 3 * N / (n * N ^ 5)) +
            ∑ k ∈ Finset.Ico k₀ n, 3 * d * (gridTime g (k + 1) - gridTime g k) / N ^ 5 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ ≤ 1 / (2 * N ^ 3) + 1 / N ^ 3 + 3 / N ^ 3 := add_le_add (add_le_add S1 S2) S3
      _ ≤ 7 / N ^ 3 := by
          have : 0 < N ^ 3 := by positivity
          rw [div_add_div _ _ (by positivity) this.ne', div_add_div _ _ (by positivity) this.ne',
            div_le_div_iff₀ (by positivity) this]
          nlinarith [pow_pos hN0 6]
  have hN4 : 1 / N ^ 4 ≤ 1 / N ^ 3 := one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ hN1 (by norm_num))
  have e8 : 7 / N ^ 3 + 1 / N ^ 3 = 8 / N ^ 3 := by ring
  linarith [hE1, hE2]

end Err

/-! ## Measurability and continuity of the tested variables -/

section State

variable {l : ℕ} [NeZero l]

/-- `ξ*Mξ` is real for a Hermitian `M`. -/
private theorem sbk_im_herm {M : Matrix (Site l) (Site l) ℂ} (hM : M.IsHermitian)
    (ξ : Site l → ℂ) : (star ξ ⬝ᵥ (M *ᵥ ξ)).im = 0 := by
  have := hM.im_star_dotProduct_mulVec_self ξ
  rwa [RCLike.im_to_complex] at this

/-- `R_s(ξ) ≥ 0` at every state, for `γ > 0` and a real symmetric base matrix: on the domain by
the Ward identity of §9.1.9, and off it `G'` is Hermitian. -/
private theorem sbk_srcR_nonneg {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) {E γ : ℝ}
    (hγ : 0 < γ) (p : (Site l → ℝ) × ℝ) (ξ : Site l → ℂ) :
    0 ≤ srcR (stateData' H0 E γ p) ξ := by
  classical
  by_cases hp : p ∈ rootDomain' H0 E γ
  · exact (srcR_ward (Z := p.1) (s := p.2) hH hγ hp 0 0 false ξ 0 le_rfl).2.1
  · have h0 : rootField' H0 E γ p = 0 := by unfold rootField'; exact dite_eq_right hp
    have h1 : (fieldPencil (respHam' H0 p.1) E (remVar γ p.2) 0).IsHermitian := by
      have hz : (diagonal (0 : Site l → ℂ)) = 0 := by ext i j; simp [diagonal]
      unfold fieldPencil respHam'
      rw [hz, smul_zero, sub_zero]
      refine (hH.1.add (isHermitian_diagonal_of_self_adjoint _
        (funext fun x => Complex.conj_ofReal (p.1 x)))).sub ?_
      exact isHermitian_one.smul (Complex.conj_ofReal E)
    have h2 : (stateG' H0 E γ p).IsHermitian := by
      unfold stateG'; rw [h0]; exact h1.inv
    have h3 : (gPr (stateData' H0 E γ p)).IsHermitian :=
      h2.smul (Complex.conj_ofReal _)
    unfold srcR
    rw [sbk_im_herm h3 ξ]

/-- `B_s(ξ) > 0` for `ξ ≠ 0` when `R_s ≥ 0` and `κ > 0`. -/
private theorem sbk_srcB_pos {d : RespData l} (hR : ∀ ξ, 0 ≤ srcR d ξ) {κ : ℝ} (hκ : 0 < κ)
    {ξ : Site l → ℂ} (hξ : ξ ≠ 0) : 0 < srcB d κ ξ := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hξ
  have h1 : ‖ξ a‖ ^ 2 ≤ ∑ b, ‖ξ b‖ ^ 2 :=
    Finset.single_le_sum (f := fun b => ‖ξ b‖ ^ 2) (fun b _ => sq_nonneg _) (Finset.mem_univ a)
  have h2 : 0 < ‖ξ a‖ ^ 2 := pow_pos (norm_pos_iff.2 ha) 2
  unfold srcB
  have := hR ξ
  nlinarith

/-- A sublevel set of a function continuous on an open set, required only on that set, is
closed. -/
private theorem sbk_closed_on {X : Type*} [TopologicalSpace X] {U : Set X} (hU : IsOpen U)
    {f : X → ℝ} (hf : ContinuousOn f U) (c : ℝ) : IsClosed {x | x ∈ U → f x ≤ c} := by
  rw [← isOpen_compl_iff]
  have e : {x | x ∈ U → f x ≤ c}ᶜ = U ∩ f ⁻¹' Set.Ioi c := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Classical.not_imp, not_le, Set.mem_inter_iff,
      Set.mem_preimage, Set.mem_Ioi]
  rw [e]
  exact hf.isOpen_inter_preimage hU isOpen_Ioi

/-- `‖·‖_{p,c}` with `p > 0` is continuous along a continuous family of vectors. -/
private theorem sbk_wNorm_cont {X : Type*} [TopologicalSpace X] {p : ℝ} (hp : 0 < p)
    (c : Site l → ℝ) {f : X → Site l → ℂ} (hf : Continuous f) :
    Continuous fun x => wNorm p c (f x) := by
  unfold wNorm
  refine (Real.continuous_rpow_const (by positivity)).comp
    (continuous_finsetSum _ fun a _ => continuous_const.mul
      ((Real.continuous_rpow_const hp.le).comp (continuous_norm.comp
        ((continuous_apply a).comp hf))))

/-- `‖·‖_{p,c}` is measurable in the masses and the vector. -/
private theorem sbk_wNorm_meas {α : Type*} [MeasurableSpace α] (p : ℝ) {c : α → Site l → ℝ}
    (hc : ∀ y, Measurable fun a => c a y) {f : α → Site l → ℂ}
    (hf : ∀ y, Measurable fun a => f a y) : Measurable fun a => wNorm p (c a) (f a) := by
  unfold wNorm
  fun_prop

section Cont

variable {X : Type*} [TopologicalSpace X] (d : RespData l)

/-- `z_j` is continuous in the vector. -/
private theorem sbk_zj_cont (w : Site l → ℝ) (j : ℕ) (rev : Bool) {f : X → Site l → ℂ}
    (hf : Continuous f) : Continuous fun x => zj d w j rev (f x) := by
  unfold zj
  exact continuous_pi fun y => continuous_const.mul
    ((continuous_apply y).comp (continuous_const.matrix_mulVec hf))

/-- `‖·‖₂²` is continuous. -/
private theorem sbk_sqSum_cont {f : X → Site l → ℂ} (hf : Continuous f) :
    Continuous fun x => sqSum (f x) := by
  unfold sqSum
  exact continuous_finsetSum _ fun a _ => (continuous_norm.comp ((continuous_apply a).comp hf)).pow
      2

/-- `η*Mξ` is continuous in the vectors. -/
private theorem sbk_pair_cont (M : Matrix (Site l) (Site l) ℂ) {f g : X → Site l → ℂ}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => star (f x) ⬝ᵥ (M *ᵥ g x) :=
  (continuous_star.comp hf).dotProduct (continuous_const.matrix_mulVec hg)

/-- `B_s` is continuous in the vector. -/
private theorem sbk_srcB_cont (κ : ℝ) {f : X → Site l → ℂ} (hf : Continuous f) :
    Continuous fun x => srcB d κ (f x) := by
  unfold srcB srcR
  exact (Complex.continuous_im.comp (sbk_pair_cont _ hf hf)).add
    (continuous_const.mul (sbk_sqSum_cont hf))

end Cont

section Meas

variable {α : Type*} [MeasurableSpace α] {D : α → RespData l}

/-- The entries of `∂A = [[w], A]`. -/
private theorem sbk_commW_apply (w : Site l → ℝ) (M : Matrix (Site l) (Site l) ℂ) (x z : Site l) :
    commW w M x z = (w x : ℂ) * M x z - M x z * (w z : ℂ) := by
  unfold commW
  rw [Matrix.sub_apply, diagonal_mul, mul_diagonal]

/-- The iterated commutators of a measurable matrix with a measurable weight are measurable. -/
private theorem sbk_iter_meas {w : α → Site l → ℝ} {M : α → Matrix (Site l) (Site l) ℂ}
    (hw : Measurable w) (hM : Measurable M) (j : ℕ) :
    Measurable fun a => (commW (w a))^[j] (M a) := by
  induction j with
  | zero => exact hM
  | succ j ih =>
    simp only [Function.iterate_succ_apply']
    refine Measurable.of_eval_matrix _ fun x z => ?_
    have h1 := ih.eval_matrix (i := x) (j := z)
    have h2 := (measurable_pi_apply x).comp hw
    have h3 := (measurable_pi_apply z).comp hw
    have hm : Measurable fun a => ((w a x : ℝ) : ℂ) * (commW (w a))^[j] (M a) x z -
        (commW (w a))^[j] (M a) x z * ((w a z : ℝ) : ℂ) := by fun_prop
    exact (funext fun a => (sbk_commW_apply (w a) ((commW (w a))^[j] (M a)) x z).symm) ▸ hm

/-- `x ↦ Mx` of a measurable matrix and vector is measurable. -/
private theorem sbk_mulVec_meas {M : α → Matrix (Site l) (Site l) ℂ} (hM : Measurable M)
    {ξ : α → Site l → ℂ} (hξ : Measurable ξ) : Measurable fun a => M a *ᵥ ξ a := by
  refine Measurable.of_eval fun y => ?_
  simp only [Matrix.mulVec, dotProduct]
  have := fun z => hM.eval_matrix (i := y) (j := z)
  have := fun z => (measurable_pi_apply z).comp hξ
  fun_prop

/-- `η*Mξ` of a measurable matrix and vectors is measurable. -/
private theorem sbk_pairj_meas (M : α → Matrix (Site l) (Site l) ℂ) (hM : Measurable M)
    {η ξ : α → Site l → ℂ} (hη : Measurable η) (hξ : Measurable ξ) :
    Measurable fun a => star (η a) ⬝ᵥ (M a *ᵥ ξ a) := by
  have h1 := fun y => (measurable_pi_apply y).comp (sbk_mulVec_meas hM hξ)
  have h2 := fun y => (measurable_pi_apply y).comp hη
  simp only [dotProduct, Pi.star_apply]
  refine Finset.measurable_sum _ fun y _ => ?_
  exact (continuous_star.measurable.comp (h2 y)).mul (h1 y)

variable (hD : Measurable (fun a => (D a).m) ∧ Measurable (fun a => (D a).β) ∧
  Measurable (fun a => (D a).G) ∧ Measurable (fun a => (D a).ν))
include hD

/-- `G'` of a measurable state is measurable. -/
private theorem sbk_gPr_meas : Measurable fun a => gPr (D a) := by
  unfold gPr
  exact (Complex.measurable_ofReal.comp hD.1).smul hD.2.2.1

/-- The weight `w_s = √h φ` of a measurable state is measurable. -/
private theorem sbk_lipW_meas (φ : Site l → ℝ) : Measurable fun a => lipW (D a) φ := by
  obtain ⟨hm, hβ, -, -⟩ := hD
  unfold lipW RespData.h
  exact Measurable.of_eval fun x => by fun_prop

/-- `G'_j` of a measurable state is measurable. -/
private theorem sbk_gj_meas (φ : Site l → ℝ) (j : ℕ) (rev : Bool) :
    Measurable fun a => gj (D a) (lipW (D a) φ) j rev := by
  unfold gj
  cases rev
  · exact sbk_iter_meas (sbk_lipW_meas hD φ) (sbk_gPr_meas hD) j
  · refine sbk_iter_meas (sbk_lipW_meas hD φ) (Measurable.of_eval_matrix _ fun x z => ?_) j
    exact continuous_star.measurable.comp (sbk_gPr_meas hD).eval_matrix

/-- `z_j` of a measurable state and vector is measurable. -/
private theorem sbk_zj_meas (φ : Site l → ℝ) (j : ℕ) (rev : Bool) {ξ : α → Site l → ℂ}
    (hξ : Measurable ξ) : Measurable fun a => zj (D a) (lipW (D a) φ) j rev (ξ a) := by
  have hmv : Measurable fun a => gj (D a) (lipW (D a) φ) j rev *ᵥ ξ a :=
    sbk_mulVec_meas (sbk_gj_meas hD φ j rev) hξ
  obtain ⟨hm, hβ, -, hν⟩ := hD
  unfold zj RespData.h RespData.y
  refine Measurable.of_eval fun x => ?_
  have h1 := (measurable_pi_apply x).comp hmv
  have h2 := (measurable_pi_apply x).comp hν
  fun_prop

/-- `B_s` of a measurable state and vector is measurable. -/
private theorem sbk_srcB_meas {κ : α → ℝ} (hκ : Measurable κ) {ξ : α → Site l → ℂ}
    (hξ : Measurable ξ) : Measurable fun a => srcB (D a) (κ a) (ξ a) := by
  have h1 := sbk_pairj_meas (fun a => gPr (D a)) (sbk_gPr_meas hD) hξ hξ
  have h2 : Measurable fun a => ∑ b, ‖ξ a b‖ ^ 2 :=
    Finset.measurable_sum _ fun b _ => ((measurable_pi_apply b).comp hξ).norm.pow_const 2
  unfold srcB srcR
  exact (Complex.measurable_im.comp h1).add (hκ.mul h2)

omit hD in
/-- `‖·‖₂²` of a measurable vector is measurable. -/
private theorem sbk_sqSum_meas {z : α → Site l → ℂ} (hz : Measurable z) :
    Measurable fun a => sqSum (z a) := by
  unfold sqSum
  exact Finset.measurable_sum _ fun b _ => ((measurable_pi_apply b).comp hz).norm.pow_const 2

/-- The masses of a measurable state are measurable. -/
private theorem sbk_mass_meas (x : Site l) : Measurable fun a => (D a).mass x := by
  obtain ⟨hm, hβ, -, hν⟩ := hD
  have h2 := (measurable_pi_apply x).comp hν
  unfold RespData.mass RespData.h RespData.y
  fun_prop

/-- The tested source variables of a measurable state and measurable directions are
measurable. -/
private theorem sbk_srcVar_meas {κ : α → ℝ} (hκ : Measurable κ) (φ : Site l → ℝ) (j : ℕ)
    (rev : Bool) {η ξ : α → Site l → ℂ} (hη : Measurable η) (hξ : Measurable ξ) (k : Fin 6) :
    Measurable fun a => srcVar (D a) (κ a) φ j rev (η a) (ξ a) k := by
  have hN : Measurable fun a => normN (D a) (κ a) φ j rev (ξ a) := by
    unfold normN
    exact (sbk_sqSum_meas (sbk_zj_meas hD φ j rev hξ)).div (sbk_srcB_meas hD hκ hξ)
  have hF : Measurable fun a => normF (D a) (κ a) φ j rev (ξ a) := by
    unfold normF
    exact ((sbk_wNorm_meas 4 (sbk_mass_meas hD) fun y => (measurable_pi_apply y).comp
      (sbk_zj_meas hD φ j rev hξ)).pow_const 4).div ((sbk_srcB_meas hD hκ hξ).pow_const 2)
  have hA : Measurable fun a => normA (D a) (κ a) φ j rev (η a) (ξ a) := by
    unfold normA
    exact (sbk_pairj_meas _ (sbk_gj_meas hD φ j rev) hη hξ).div (Complex.measurable_ofReal.comp
      ((sbk_srcB_meas hD hκ hη).mul (sbk_srcB_meas hD hκ hξ)).sqrt)
  unfold srcVar
  fin_cases k
  · exact hN
  · exact hF
  · exact Complex.measurable_re.comp hA
  · exact (Complex.measurable_re.comp hA).neg
  · exact Complex.measurable_im.comp hA
  · exact (Complex.measurable_im.comp hA).neg

/-- The pairing `η*G'ξ` of a measurable state and measurable directions is measurable. -/
private theorem sbk_pairVar_meas (im : Bool) {η ξ : α → Site l → ℂ} (hη : Measurable η)
    (hξ : Measurable ξ) : Measurable fun a => pairVar (D a) im (η a) (ξ a) := by
  have h := sbk_pairj_meas _ (sbk_gPr_meas hD) hη hξ
  unfold pairVar
  cases im
  · exact Complex.measurable_re.comp h
  · exact Complex.measurable_im.comp h

end Meas

end State

/-! ## The violation event of the source stop is measurable -/

section Tests

variable {l : ℕ} [NeZero l]

/-- A predicate closed in a separable variable and measurable at each value of it stays
measurable under the universal quantifier. -/
private theorem sbk_forall {α : Type*} [MeasurableSpace α] {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.SeparableSpace X] {P : α → X → Prop} (hc : ∀ a, IsClosed {x | P a x})
    (hm : ∀ x, Measurable fun a => P a x) : Measurable fun a => ∀ x, P a x := by
  obtain ⟨s, hs, hd⟩ := TopologicalSpace.exists_countable_dense X
  have hset : {a | ∀ x, P a x} = ⋂ x ∈ s, {a | P a x} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun h x _ => h x, fun h x => ?_⟩
    have hcl : closure s ⊆ {x | P a x} := (hc a).closure_subset_iff.2 fun y hy => h y hy
    exact hcl (hd.closure_eq ▸ Set.mem_univ x)
  rw [← measurableSet_setOfPred, hset]
  exact MeasurableSet.biInter hs fun x _ => measurableSet_setOfPred.2 (hm x)

/-- A closed condition behind a constant premise stays closed. -/
private theorem sbk_closed_imp {X : Type*} [TopologicalSpace X] (p : Prop) {q : X → Prop}
    (hq : IsClosed {x | q x}) : IsClosed {x | p → q x} := by
  by_cases hp : p
  · simpa only [hp, true_implies] using hq
  · have e : {x | p → q x} = Set.univ := Set.eq_univ_of_forall fun x hx => absurd hx hp
    rw [e]
    exact isClosed_univ

omit [NeZero l] in
/-- The quantifier over a spanned space is the quantifier over the coefficients. -/
private theorem sbk_span_forall {dim : ℕ} (fr : Fin dim → Site l → ℂ)
    (Q : (Site l → ℂ) → Prop) :
    (∀ ξ ∈ spanOf fr, Q ξ) ↔ ∀ c : Fin dim → ℂ, Q (∑ i, c i • fr i) := by
  unfold spanOf
  constructor
  · intro h c
    exact h _ ((Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨c, rfl⟩)
  · intro h ξ hξ
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hξ
    exact h c

/-- The full-sphere tests on a spanned space as a condition on pairs of coefficients. -/
private theorem sbk_sphere_iff (d : RespData l) (κ : ℝ) (φ : Site l → ℝ) (m₀ : ℕ)
    (HN HF HA : ℕ → ℝ) {dim : ℕ} (fr : Fin dim → Site l → ℂ) :
    SphereTests d κ φ m₀ HN HF HA (spanOf fr) ↔
      ∀ x : (Fin dim → ℂ) × (Fin dim → ℂ), ∀ rev : Bool, ∀ j, j ≤ m₀ →
        (1 ≤ j → ∑ i, x.1 i • fr i ≠ 0 → normN d κ φ j rev (∑ i, x.1 i • fr i) ≤ HN j) ∧
        (∑ i, x.1 i • fr i ≠ 0 → normF d κ φ j rev (∑ i, x.1 i • fr i) ≤ HF j) ∧
        (1 ≤ j → ∑ i, x.1 i • fr i ≠ 0 ∧ ∑ i, x.2 i • fr i ≠ 0 →
          |(normA d κ φ j rev (∑ i, x.2 i • fr i) (∑ i, x.1 i • fr i)).re| ≤ HA j) ∧
        (1 ≤ j → ∑ i, x.1 i • fr i ≠ 0 ∧ ∑ i, x.2 i • fr i ≠ 0 →
          |(normA d κ φ j rev (∑ i, x.2 i • fr i) (∑ i, x.1 i • fr i)).im| ≤ HA j) := by
  unfold SphereTests
  rw [sbk_span_forall]
  constructor
  · intro h x rev j hj
    have h1 := h x.1
    refine ⟨fun hj1 hξ => (h1 hξ rev j hj).1 hj1, fun hξ => (h1 hξ rev j hj).2.1,
      fun hj1 hξη => ?_, fun hj1 hξη => ?_⟩
    · exact ((sbk_span_forall fr _).1 (h1 hξη.1 rev j hj).2.2 x.2 hξη.2 hj1).1
    · exact ((sbk_span_forall fr _).1 (h1 hξη.1 rev j hj).2.2 x.2 hξη.2 hj1).2
  · intro h c hξ rev j hj
    refine ⟨fun hj1 => (h (c, c) rev j hj).1 hj1 hξ, (h (c, c) rev j hj).2.1 hξ, ?_⟩
    rw [sbk_span_forall]
    intro c' hη hj1
    exact ⟨(h (c, c') rev j hj).2.2.1 hj1 ⟨hξ, hη⟩, (h (c, c') rev j hj).2.2.2 hj1 ⟨hξ, hη⟩⟩

omit [NeZero l] in
/-- The coefficient combination of a frame is continuous. -/
private theorem sbk_comb_cont {X : Type*} [TopologicalSpace X] {dim : ℕ}
    (fr : Fin dim → Site l → ℂ) {c : X → Fin dim → ℂ} (hc : Continuous c) :
    Continuous fun x => ∑ i, c x i • fr i :=
  continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hc).smul continuous_const

/-- The full-sphere tests are closed in the coefficients when `R_s ≥ 0` and `κ > 0`. -/
private theorem sbk_sphere_closed {d : RespData l} (hR : ∀ ξ, 0 ≤ srcR d ξ) {κ : ℝ}
    (hκ : 0 < κ) (φ : Site l → ℝ) (m₀ : ℕ) (HN HF HA : ℕ → ℝ) {dim : ℕ}
    (fr : Fin dim → Site l → ℂ) :
    IsClosed {x : (Fin dim → ℂ) × (Fin dim → ℂ) | ∀ rev : Bool, ∀ j, j ≤ m₀ →
        (1 ≤ j → ∑ i, x.1 i • fr i ≠ 0 → normN d κ φ j rev (∑ i, x.1 i • fr i) ≤ HN j) ∧
        (∑ i, x.1 i • fr i ≠ 0 → normF d κ φ j rev (∑ i, x.1 i • fr i) ≤ HF j) ∧
        (1 ≤ j → ∑ i, x.1 i • fr i ≠ 0 ∧ ∑ i, x.2 i • fr i ≠ 0 →
          |(normA d κ φ j rev (∑ i, x.2 i • fr i) (∑ i, x.1 i • fr i)).re| ≤ HA j) ∧
        (1 ≤ j → ∑ i, x.1 i • fr i ≠ 0 ∧ ∑ i, x.2 i • fr i ≠ 0 →
          |(normA d κ φ j rev (∑ i, x.2 i • fr i) (∑ i, x.1 i • fr i)).im| ≤ HA j)} := by
  have hξ := sbk_comb_cont fr (c := fun x : (Fin dim → ℂ) × (Fin dim → ℂ) => x.1)
    continuous_fst
  have hη := sbk_comb_cont fr (c := fun x : (Fin dim → ℂ) × (Fin dim → ℂ) => x.2)
    continuous_snd
  have hU : IsOpen {x : (Fin dim → ℂ) × (Fin dim → ℂ) | ∑ i, x.1 i • fr i ≠ 0} :=
    isOpen_ne_fun hξ continuous_const
  have hU' : IsOpen {x : (Fin dim → ℂ) × (Fin dim → ℂ) |
      ∑ i, x.1 i • fr i ≠ 0 ∧ ∑ i, x.2 i • fr i ≠ 0} :=
    hU.inter (isOpen_ne_fun hη continuous_const)
  have hB := sbk_srcB_cont d κ hξ
  have hBη := sbk_srcB_cont d κ hη
  have hA : ∀ j rev, ContinuousOn (fun x : (Fin dim → ℂ) × (Fin dim → ℂ) =>
      normA d κ φ j rev (∑ i, x.2 i • fr i) (∑ i, x.1 i • fr i))
      {x | ∑ i, x.1 i • fr i ≠ 0 ∧ ∑ i, x.2 i • fr i ≠ 0} := fun j rev => by
    unfold normA
    refine (sbk_pair_cont _ hη hξ).continuousOn.div (Complex.continuous_ofReal.comp
      (hBη.mul hB).sqrt).continuousOn fun x hx => ?_
    exact Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (mul_pos (sbk_srcB_pos hR hκ hx.2)
      (sbk_srcB_pos hR hκ hx.1))).ne'
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun rev => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
  refine IsClosed.inter (sbk_closed_imp _ (sbk_closed_on hU ?_ _)) (IsClosed.inter
    (sbk_closed_on hU ?_ _) (IsClosed.inter (sbk_closed_imp _ (sbk_closed_on hU' ?_ _))
      (sbk_closed_imp _ (sbk_closed_on hU' ?_ _))))
  · unfold normN
    exact (sbk_sqSum_cont (sbk_zj_cont d _ j rev hξ)).continuousOn.div hB.continuousOn
      fun x hx => (sbk_srcB_pos hR hκ hx).ne'
  · unfold normF
    exact ((sbk_wNorm_cont (by norm_num) d.mass (sbk_zj_cont d _ j rev hξ)).pow 4).continuousOn.div
      (hB.pow 2).continuousOn fun x hx => pow_ne_zero 2 (sbk_srcB_pos hR hκ hx).ne'
  · exact continuous_abs.comp_continuousOn (Complex.continuous_re.comp_continuousOn (hA j rev))
  · exact continuous_abs.comp_continuousOn (Complex.continuous_im.comp_continuousOn (hA j rev))

variable {α : Type*} [MeasurableSpace α] {D : α → RespData l}

omit [NeZero l] in
/-- The coefficient combination of a measurable frame is measurable. -/
private theorem sbk_comb_meas {dim : ℕ} {fr : α → Fin dim → Site l → ℂ} (hfr : Measurable fr)
    (c : Fin dim → ℂ) : Measurable fun a => ∑ i, c i • fr a i :=
  Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp hfr).const_smul (c i)

/-- A vector is nonzero on a measurable set. -/
private theorem sbk_ne_meas {ξ : α → Site l → ℂ} (hξ : Measurable ξ) :
    Measurable fun a => ξ a ≠ 0 :=
  measurableSet_setOfPred.1 ((measurableSet_singleton 0).preimage hξ).compl

/-- The full-sphere tests of a measurable state on the span of a measurable frame are
measurable. -/
private theorem sbk_sphere_meas (hD : Measurable (fun a => (D a).m) ∧
      Measurable (fun a => (D a).β) ∧ Measurable (fun a => (D a).G) ∧
      Measurable (fun a => (D a).ν))
    (hR : ∀ a ξ, 0 ≤ srcR (D a) ξ) {κ : ℝ} (hκ : 0 < κ) (φ : Site l → ℝ) (m₀ : ℕ)
    (HN HF HA : ℕ → ℝ) {dim : ℕ} {fr : α → Fin dim → Site l → ℂ} (hfr : Measurable fr) :
    Measurable fun a => SphereTests (D a) κ φ m₀ HN HF HA (spanOf (fr a)) := by
  simp only [sbk_sphere_iff]
  refine sbk_forall (fun a => sbk_sphere_closed (hR a) hκ φ m₀ HN HF HA (fr a)) fun x => ?_
  have hξ := sbk_comb_meas hfr x.1
  have hη := sbk_comb_meas hfr x.2
  have hκm : Measurable fun _ : α => κ := measurable_const
  refine Measurable.forall fun rev => Measurable.forall fun j => Measurable.forall fun _ => ?_
  have hN := sbk_srcVar_meas hD hκm φ j rev hη hξ 0
  have hF := sbk_srcVar_meas hD hκm φ j rev hη hξ 1
  have hAr := sbk_srcVar_meas hD hκm φ j rev hη hξ 2
  have hAi := sbk_srcVar_meas hD hκm φ j rev hη hξ 4
  simp only [srcVar, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hN hF hAr hAi
  refine (measurable_const.imp ((sbk_ne_meas hξ).imp (measurableSet_setOfPred.1
    (measurableSet_le hN measurable_const)))).and ?_
  refine ((sbk_ne_meas hξ).imp (measurableSet_setOfPred.1
    (measurableSet_le hF measurable_const))).and ?_
  refine (measurable_const.imp (((sbk_ne_meas hξ).and (sbk_ne_meas hη)).imp
    (measurableSet_setOfPred.1 (measurableSet_le (continuous_abs.measurable.comp hAr)
        measurable_const)))).and ?_
  exact measurable_const.imp (((sbk_ne_meas hξ).and (sbk_ne_meas hη)).imp
    (measurableSet_setOfPred.1 (measurableSet_le (continuous_abs.measurable.comp hAi)
        measurable_const)))

/-- The metric comparison of two measurable states on the span of a measurable frame is
measurable. -/
private theorem sbk_comp_meas {Dr Ds : α → RespData l}
    (hDr : Measurable (fun a => (Dr a).m) ∧ Measurable (fun a => (Dr a).β) ∧
      Measurable (fun a => (Dr a).G) ∧ Measurable (fun a => (Dr a).ν))
    (hDs : Measurable (fun a => (Ds a).m) ∧ Measurable (fun a => (Ds a).β) ∧
      Measurable (fun a => (Ds a).G) ∧ Measurable (fun a => (Ds a).ν)) (κr κs : ℝ) {dim : ℕ}
    {fr : α → Fin dim → Site l → ℂ} (hfr : Measurable fr) :
    Measurable fun a => BlockComp (Dr a) (Ds a) κr κs (spanOf (fr a)) := by
  unfold BlockComp
  simp only [sbk_span_forall]
  refine sbk_forall (fun a => ?_) fun c => ?_
  · have hξ := sbk_comb_cont (fr a) (c := fun c : Fin dim → ℂ => c) continuous_id
    simp only [Set.ofPred_and]
    exact (isClosed_le ((sbk_srcB_cont _ κr hξ).div_const 2) (sbk_srcB_cont _ κs hξ)).inter
      (isClosed_le (sbk_srcB_cont _ κs hξ) (continuous_const.mul (sbk_srcB_cont _ κr hξ)))
  · have hξ := sbk_comb_meas hfr c
    have h1 := sbk_srcB_meas hDr (κ := fun _ => κr) measurable_const hξ
    have h2 := sbk_srcB_meas hDs (κ := fun _ => κs) measurable_const hξ
    exact (measurableSet_setOfPred.1 (measurableSet_le (h1.div_const 2) h2)).and
      (measurableSet_setOfPred.1 (measurableSet_le h2 (measurable_const.mul h1)))

end Tests

/-! ## The state data along the run -/

section Dat

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The state data of the run at relative index `j' ≤ j` are measurable at node `k₀ + j`. -/
private theorem sbk_dat_meas (r : Run l n Ωs) (hγ : 0 < r.γ) (hbase : r.BaseOK)
    (hz : Measurable[gridPast r.k₀] r.z₀) (j j' : ℕ) (hj : j' ≤ j) :
    Measurable[gridPast (r.k₀ + j)] (fun ω => (r.dat ω j').m) ∧
      Measurable[gridPast (r.k₀ + j)] (fun ω => (r.dat ω j').β) ∧
      Measurable[gridPast (r.k₀ + j)] (fun ω => (r.dat ω j').G) ∧
      Measurable[gridPast (r.k₀ + j)] (fun ω => (r.dat ω j').ν) := by
  obtain ⟨-, hroot, hG⟩ := rootField_smooth' (l := l) r.E r.γ hγ
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + j)
  have hH : Measurable fun ω =>
      (⟨r.H0 ω, hbase.2 ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}) :=
    (hbase.1.mono (gridPast_mono (by omega)) le_rfl).subtype_mk
  have hq : Measurable fun ω => ((⟨r.H0 ω, hbase.2 ω⟩ :
      {H : Matrix (Site l) (Site l) ℂ // RealSym H}), ((r.st ω j').2, r.t j')) :=
    hH.prodMk (((sbk_st r hγ hbase hz j').1.mono (gridPast_mono (by omega)) le_rfl).prodMk
      measurable_const)
  have h1 := hG.comp hq
  have h2 := hroot.comp hq
  have h3 : Measurable fun _ : GridSpace (Site l) n Ωs => 1 / r.γ := measurable_const
  have h4 : Measurable fun _ : GridSpace (Site l) n Ωs => remVar r.γ (r.t j') :=
    measurable_const
  exact ⟨h3, h4, h1, h2⟩

end Dat

/-! ## Pathwise tools: the damped recursion, the generator of a real variable, the tail -/

section Path

/-- The damped recursion `Y_{t+1} ≤ (1 − c_t)Y_t + (M_{t+1} − M_t) + e_t` with `0 ≤ c_t ≤ 1`,
`e_t ≥ 0`, `M_0 = 0` and `|M_t| ≤ C`: `Y_L ≤ ∏_{t<L}(1 − c_t)Y_0 + 2C + ∑_{t<L} e_t`. -/
private theorem sbk_damped (Y c Mq e : ℕ → ℝ) (L : ℕ) (C : ℝ)
    (hrec : ∀ t < L, Y (t + 1) ≤ (1 - c t) * Y t + (Mq (t + 1) - Mq t) + e t)
    (hc0 : ∀ t < L, 0 ≤ c t) (hc1 : ∀ t < L, c t ≤ 1) (hM0 : Mq 0 = 0)
    (hMb : ∀ t ≤ L, |Mq t| ≤ C) (he : ∀ t < L, 0 ≤ e t) :
    Y L ≤ (∏ t ∈ Finset.range L, (1 - c t)) * Y 0 + 2 * C + ∑ t ∈ Finset.range L, e t := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hMb 0 (Nat.zero_le _))
  have key : ∀ t ≤ L, Y t - Mq t ≤ (∏ s ∈ Finset.range t, (1 - c s)) * (Y 0 - Mq 0) +
      (1 - ∏ s ∈ Finset.range t, (1 - c s)) * C + ∑ s ∈ Finset.range t, e s ∧
      0 ≤ ∏ s ∈ Finset.range t, (1 - c s) ∧ ∏ s ∈ Finset.range t, (1 - c s) ≤ 1 := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      obtain ⟨h1, h2, h3⟩ := ih (by omega)
      have htL : t < L := by omega
      have hc0' := hc0 t htL
      have hc1' := hc1 t htL
      have hMt := abs_le.1 (hMb t (by omega))
      have hr := hrec t htL
      have hE : 0 ≤ ∑ s ∈ Finset.range t, e s :=
        Finset.sum_nonneg fun s hs => he s (by have := Finset.mem_range.1 hs; omega)
      rw [Finset.prod_range_succ, Finset.sum_range_succ]
      set Pt := ∏ s ∈ Finset.range t, (1 - c s)
      have h1c : 0 ≤ 1 - c t := by linarith
      refine ⟨?_, mul_nonneg h2 h1c, by nlinarith⟩
      have hZ := mul_le_mul_of_nonneg_left h1 h1c
      nlinarith [mul_nonneg hc0' (show 0 ≤ C + Mq t by linarith), mul_nonneg hc0' hE]
  obtain ⟨h1, h2, h3⟩ := key L le_rfl
  rw [hM0, sub_zero] at h1
  have hML := (abs_le.1 (hMb L le_rfl)).2
  nlinarith

/-- The block test along one path: from `X_{i₀} ≤ H/2`, increments bounded by
`M_{m+1} − M_m + Δ_m(−a_mX_m + a_mH/8) + e_m` with `1/5 ≤ a_m`, `a_mΔ_m ≤ 1`, `M_{i₀} = 0` and
`|M| ≤ C` give `X_{j'} ≤ H/8 + (3H/8)e^{−(t_{j'} − t_{i₀})/5} + 2C + ∑ e`. -/
private theorem sbk_block_path (X M tt e : ℕ → ℝ) (i0 j' : ℕ) (hij : i0 ≤ j') (H C : ℝ)
    (hH : 0 ≤ H) (ht : ∀ m, tt m ≤ tt (m + 1))
    (hstep : ∀ m, i0 ≤ m → m < j' → ∃ a : ℝ, 1 / 5 ≤ a ∧ a * (tt (m + 1) - tt m) ≤ 1 ∧
      X (m + 1) - X m ≤ (M (m + 1) - M m) + (tt (m + 1) - tt m) * (-a * X m + a * H / 8) + e m)
    (he : ∀ m, i0 ≤ m → m < j' → 0 ≤ e m) (hM0 : M i0 = 0)
    (hMb : ∀ m, i0 ≤ m → m ≤ j' → |M m| ≤ C) (hX0 : X i0 ≤ H / 2) :
    X j' ≤ H / 8 + 3 * H / 8 * Real.exp (-(tt j' - tt i0) / 5) + 2 * C +
      ∑ m ∈ Finset.Ico i0 j', e m := by
  choose! a ha using hstep
  obtain ⟨L, rfl⟩ : ∃ L, j' = i0 + L := ⟨j' - i0, by omega⟩
  have hd := sbk_damped (fun t => X (i0 + t) - H / 8)
    (fun t => a (i0 + t) * (tt (i0 + t + 1) - tt (i0 + t))) (fun t => M (i0 + t))
    (fun t => e (i0 + t)) L C (fun t htL => ?_) (fun t htL => ?_) (fun t htL => ?_)
    (by simpa using hM0) (fun t htL => hMb _ (by omega) (by omega))
    (fun t htL => he _ (by omega) (by omega))
  rotate_left
  · have h := ha (i0 + t) (by omega) (by omega)
    have e1 : i0 + (t + 1) = i0 + t + 1 := by omega
    simp only [e1]
    nlinarith [h.2.2]
  · have h := ha (i0 + t) (by omega) (by omega)
    exact mul_nonneg (by linarith [h.1]) (sub_nonneg.2 (ht _))
  · exact (ha (i0 + t) (by omega) (by omega)).2.1
  simp only [Nat.add_zero] at hd
  have hsum : ∑ t ∈ Finset.range L, e (i0 + t) = ∑ m ∈ Finset.Ico i0 (i0 + L), e m := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  have htel : ∑ t ∈ Finset.range L, (tt (i0 + t + 1) - tt (i0 + t)) = tt (i0 + L) - tt i0 := by
    have := Finset.sum_range_sub (fun t => tt (i0 + t)) L
    simp only [Nat.add_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Nat.add_assoc]
  have hprod0 : 0 ≤ ∏ t ∈ Finset.range L, (1 - a (i0 + t) * (tt (i0 + t + 1) - tt (i0 + t))) :=
    Finset.prod_nonneg fun t ht' => sub_nonneg.2 (ha (i0 + t) (by omega)
      (by have := Finset.mem_range.1 ht'; omega)).2.1
  have hprod : ∏ t ∈ Finset.range L, (1 - a (i0 + t) * (tt (i0 + t + 1) - tt (i0 + t))) ≤
      Real.exp (-(tt (i0 + L) - tt i0) / 5) := by
    rw [← htel, show -(∑ t ∈ Finset.range L, (tt (i0 + t + 1) - tt (i0 + t))) / 5 =
      ∑ t ∈ Finset.range L, (-(tt (i0 + t + 1) - tt (i0 + t)) / 5) by
        rw [← Finset.sum_div, Finset.sum_neg_distrib], Real.exp_sum]
    refine Finset.prod_le_prod₀ ?_ ?_
    · intro t ht'
      exact sub_nonneg.2 (ha (i0 + t) (by omega) (by have := Finset.mem_range.1 ht'; omega)).2.1
    intro t ht'
    have h := ha (i0 + t) (by omega) (by have := Finset.mem_range.1 ht'; omega)
    have hΔ := sub_nonneg.2 (ht (i0 + t))
    have h1 := Real.add_one_le_exp (-(tt (i0 + t + 1) - tt (i0 + t)) / 5)
    nlinarith [mul_le_mul_of_nonneg_right h.1 hΔ]
  have hY0 : X i0 - H / 8 ≤ 3 * H / 8 := by linarith
  have hfirst : (∏ t ∈ Finset.range L, (1 - a (i0 + t) * (tt (i0 + t + 1) - tt (i0 + t)))) *
      (X i0 - H / 8) ≤ 3 * H / 8 * Real.exp (-(tt (i0 + L) - tt i0) / 5) := by
    rcases le_or_gt (X i0 - H / 8) 0 with h0 | h0
    · exact (mul_nonpos_of_nonneg_of_nonpos hprod0 h0).trans (by positivity)
    · calc _ ≤ Real.exp (-(tt (i0 + L) - tt i0) / 5) * (X i0 - H / 8) :=
            mul_le_mul_of_nonneg_right hprod h0.le
        _ ≤ Real.exp (-(tt (i0 + L) - tt i0) / 5) * (3 * H / 8) :=
            mul_le_mul_of_nonneg_left hY0 (Real.exp_pos _).le
        _ = _ := mul_comm _ _
  rw [← hsum]
  linarith

/-- `e^{−a} + e^{−b} ≤ e^{−u}` once `u > log 2`, `a ≥ (46/25)u` and `b ≥ u + 2`. -/
private theorem sbk_exp_split {u a b : ℝ} (hu : Real.log 2 < u) (ha : u + 21 / 25 * u ≤ a)
    (hb : u + 2 ≤ b) : Real.exp (-a) + Real.exp (-b) ≤ Real.exp (-u) := by
  have hl := Real.log_two_gt_d9
  have hu0 : 0 < u := by linarith
  have h1 : Real.exp (-a) ≤ Real.exp (-u) * Real.exp (-(21 / 25 * u)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have h2 : Real.exp (-b) ≤ Real.exp (-u) * Real.exp (-2) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have h3 : Real.exp (-(21 / 25 * u)) ≤ 2 / 3 := by
    have := Real.add_one_le_exp (21 / 25 * u)
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  have h4 : Real.exp (-2) ≤ 1 / 3 := by
    have := Real.add_one_le_exp 2
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  have h5 := Real.exp_pos (-u)
  nlinarith

/-- The off-probability in measure form: if the bad event lies in the exceptional set and
`P(A ∩ S) ≤ 2(e^{−a} + e^{−b})P(A)` with `e^{−a} + e^{−b} ≤ e^{−u}` whenever `u > log 2`, then
`P(A ∩ bad) ≤ 2e^{−u}P(A)`. -/
private theorem sbk_prob {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A bad S : Set Ω) {u a b : ℝ} (hsub : A ∩ bad ⊆ A ∩ S)
    (hS : μ.real (A ∩ S) ≤ (2 * Real.exp (-a) + 2 * Real.exp (-b)) * μ.real A)
    (hab : Real.log 2 < u → Real.exp (-a) + Real.exp (-b) ≤ Real.exp (-u)) :
    μ (A ∩ bad) ≤ ENNReal.ofReal (2 * Real.exp (-u)) * μ A := by
  rw [← ofReal_measureReal (measure_ne_top _ _), ← ofReal_measureReal (s := A) (measure_ne_top _ _),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hA0 : 0 ≤ μ.real A := measureReal_nonneg
  by_cases h1 : 1 ≤ 2 * Real.exp (-u)
  · calc μ.real (A ∩ bad) ≤ μ.real A := measureReal_mono Set.inter_subset_left (measure_ne_top _ _)
      _ ≤ _ := le_mul_of_one_le_left hA0 h1
  · have hu : Real.log 2 < u := by
      have h2 : Real.exp (-u) < 1 / 2 := by linarith
      rw [← Real.exp_log (show (0 : ℝ) < 1 / 2 by norm_num), Real.exp_lt_exp, one_div,
        Real.log_inv] at h2
      linarith
    calc μ.real (A ∩ bad) ≤ μ.real (A ∩ S) := measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ _ := hS
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [hab hu]) hA0

/-- The one-step drift identity: `F₁ − F₀ + (v/2)ΔF₁ = Δ(∂_sF + (β/2)ΔF₀)` up to `3dKΔ²`, from the
second-order time expansion, `|v − βΔ| ≤ Δ²` and the caps. -/
private theorem sbk_drift_id {F0 F1 Dt L0 L1 v β Δ K d : ℝ} (hd : 1 ≤ d) (hK : 0 ≤ K)
    (hΔ : 0 ≤ Δ) (hΔ1 : Δ ≤ 1 / 2) (hv : 0 ≤ v) (hvΔ : v ≤ Δ) (hvβ : |v - β * Δ| ≤ Δ ^ 2)
    (h1 : |F1 - F0 - Δ * Dt| ≤ K * Δ ^ 2) (h2 : |L1 - L0| ≤ K * Δ) (hL1 : |L1| ≤ d * K) :
    |F1 - F0 + v / 2 * L1 - Δ * (Dt + β / 2 * L0)| ≤ 3 * d * K * Δ ^ 2 := by
  have e : F1 - F0 + v / 2 * L1 - Δ * (Dt + β / 2 * L0) = (F1 - F0 - Δ * Dt) +
      (v - β * Δ) / 2 * L0 + v / 2 * (L1 - L0) := by ring
  have hL0 : |L0| ≤ d * K + K * Δ := by
    have := abs_sub_abs_le_abs_sub L0 L1
    rw [abs_sub_comm L0 L1] at this
    linarith
  have t3 : |(v - β * Δ) / 2 * L0| ≤ Δ ^ 2 / 2 * (d * K + K * Δ) := by
    rw [abs_mul, abs_div, abs_two]
    exact mul_le_mul (div_le_div_of_nonneg_right hvβ zero_le_two) hL0 (abs_nonneg _)
      (by positivity)
  have t4 : |v / 2 * (L1 - L0)| ≤ Δ / 2 * (K * Δ) := by
    rw [abs_mul, abs_div, abs_two, abs_of_nonneg hv]
    exact mul_le_mul (div_le_div_of_nonneg_right hvΔ zero_le_two) h2 (abs_nonneg _)
      (by positivity)
  rw [e]
  have := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 t3)) t4)
  have hdK : K ≤ d * K := le_mul_of_one_le_left hK hd
  have hΔK : K * Δ ≤ K / 2 := by nlinarith
  have hfin : K * Δ ^ 2 + Δ ^ 2 / 2 * (d * K + K * Δ) + Δ / 2 * (K * Δ) ≤ 3 * d * K * Δ ^ 2 := by
    have hΔ2 : 0 ≤ Δ ^ 2 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hΔK hΔ2, mul_le_mul_of_nonneg_left hdK hΔ2]
  linarith

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- For a continuous linear map `L` with a left inverse, `D(L ∘ h) = L ∘ Dh` at every point
(both sides vanish where `h` is not differentiable). -/
private theorem sbk_fderiv_left (L : F →L[ℝ] G) (R : G →L[ℝ] F) (hRL : ∀ y, R (L y) = y)
    (h : E → F) (z : E) : fderiv ℝ (fun x => L (h x)) z = L.comp (fderiv ℝ h z) := by
  by_cases hd : DifferentiableAt ℝ h z
  · exact (L.hasFDerivAt.comp z hd.hasFDerivAt).fderiv
  · have hnd : ¬ DifferentiableAt ℝ (fun x => L (h x)) z := fun h' => hd (by
      have := R.differentiableAt.comp z h'
      simpa only [Function.comp_def, hRL] using this)
    rw [fderiv_zero_of_not_differentiableAt hnd, fderiv_zero_of_not_differentiableAt hd,
      ContinuousLinearMap.comp_zero]

/-- The derivative of a real function seen in `ℂ`. -/
private theorem sbk_deriv_ofReal (f : ℝ → ℝ) (t : ℝ) :
    deriv (fun s => (f s : ℂ)) t = ((deriv f t : ℝ) : ℂ) := by
  by_cases hf : DifferentiableAt ℝ f t
  · exact hf.hasDerivAt.ofReal_comp.deriv
  · have hnd : ¬ DifferentiableAt ℝ (fun s => (f s : ℂ)) t := fun h => hf (by
      have := Complex.reCLM.differentiableAt.comp t h
      simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using this)
    rw [deriv_zero_of_not_differentiableAt hnd, deriv_zero_of_not_differentiableAt hf,
      Complex.ofReal_zero]

/-- The first derivative of a real function seen in `ℂ`. -/
private theorem sbk_fderiv_ofReal (f : E → ℝ) (z : E) (v : E) :
    fderiv ℝ (fun x => (f x : ℂ)) z v = (fderiv ℝ f z v : ℂ) := by
  have h := sbk_fderiv_left Complex.ofRealCLM Complex.reCLM (fun y => by simp) f z
  simp only [Complex.ofRealCLM_apply] at h
  rw [h, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]

/-- The second derivative of a real function seen in `ℂ`. -/
private theorem sbk_iter_ofReal (f : E → ℝ) (z : E) (v : Fin 2 → E) :
    iteratedFDeriv ℝ 2 (fun x => (f x : ℂ)) z v = (iteratedFDeriv ℝ 2 f z v : ℂ) := by
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  have h1 : fderiv ℝ (fun x => (f x : ℂ)) = fun x => Complex.ofRealCLM.comp (fderiv ℝ f x) := by
    funext x
    have h := sbk_fderiv_left Complex.ofRealCLM Complex.reCLM (fun y => by simp) f x
    simpa only [Complex.ofRealCLM_apply] using h
  have h2 := sbk_fderiv_left (ContinuousLinearMap.compL ℝ E ℝ ℂ Complex.ofRealCLM)
    (ContinuousLinearMap.compL ℝ E ℂ ℝ Complex.reCLM) (fun y => by ext; simp) (fderiv ℝ f) z
  rw [h1]
  simp only [ContinuousLinearMap.compL_apply] at h2
  rw [h2]
  simp

end Path

section Gen

variable {l : ℕ} [NeZero l]

/-- The real part of the generator of a real variable is `∂_sΦ + (β/2)ΔΦ`. -/
private theorem sbk_gen_re (γ : ℝ) (Φ : (Site l → ℝ) × ℝ → ℝ) (p : (Site l → ℝ) × ℝ) :
    (gen γ (fun q => (Φ q : ℂ)) p).re = deriv (fun s => Φ (p.1, s)) p.2 +
      remVar γ p.2 / 2 * laplacianAt (fun Z => Φ (Z, p.2)) p.1 := by
  unfold gen laplacianAt
  beta_reduce
  rw [sbk_deriv_ofReal (fun s => Φ (p.1, s))]
  simp only [sbk_iter_ofReal (fun Z => Φ (Z, p.2))]
  rw [← Complex.ofReal_sum, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re]
  congr 2
  refine Finset.sum_congr rfl fun y _ => ?_
  congr 1
  funext x
  congr
  exact Subsingleton.elim _ _

/-- `|noiseCoef|² = β (∂_xΦ)²` for a real variable. -/
private theorem sbk_noise_sq (γ : ℝ) (hγ : 0 ≤ γ) (Φ : (Site l → ℝ) × ℝ → ℝ)
    (p : (Site l → ℝ) × ℝ) (x : Site l) :
    ‖noiseCoef γ (fun q => (Φ q : ℂ)) p x‖ ^ 2 =
      remVar γ p.2 * (fderiv ℝ (fun Z => Φ (Z, p.2)) p.1 (Pi.single x 1)) ^ 2 := by
  unfold noiseCoef
  rw [sbk_fderiv_ofReal (fun Z => Φ (Z, p.2)), norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, sq_abs, sq_abs,
    Real.sq_sqrt (show 0 ≤ remVar γ p.2 from mul_nonneg hγ (Real.exp_pos _).le)]

end Gen

/-! ## One observable along the run after a reset node -/

section Label

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

set_option maxHeartbeats 1000000 in
-- the proof assembles the pathwise and the probabilistic parts in one context
open scoped Classical in
/-- One observable along the run from a reset node `k₀ + i₀`, conditional on an event `A` of the
past at the reset node: for an observable `F_k(θ, ·)` whose parameter `θ` is measurable for the
past at the reset node and whose derivatives of orders 1–3 are at most `K` on the step balls of
the guard, outside an event of conditional probability at most the sum of the two exponential
bounds, every increment of `F` along the run after the reset splits into the increment of a path
`M` with `M_{i₀} = 0` and `|M| < r + r_A` on the window `[s_{k₀+i₀}, s_{k₀+i₀} + T]`, the drift
`F_{k+1} − F_k + (v_k/2)ΔF_{k+1}` at the state, and an error of one Taylor step, plus `√v_k K x`
unless the gradient at the end of the step is at most `B_g/β`. -/
private theorem sbk_label {Θ : Type*} [MeasurableSpace Θ] (P : ∀ k, Measure (Ωs k))
    [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs) (hγ : 0 < r.γ) (hbase : r.BaseOK)
    (hz : Measurable[gridPast r.k₀] r.z₀) (hx : 1 ≤ r.x) (i0 : ℕ) (hi0 : r.k₀ + i0 ≤ n)
    (θ : GridSpace (Site l) n Ωs → Θ) (hθ : Measurable[gridPast (r.k₀ + i0)] θ)
    (F : Θ → ℕ → (Site l → ℝ) → ℝ)
    (hFm : ∀ k, Measurable fun p : Θ × (Site l → ℝ) => F p.1 k p.2)
    {K δ Bg rr rA σ η T : ℝ} (hK : 0 ≤ K) (hδ : r.g.mesh ≤ δ) (hδ1 : δ ≤ 1)
    (hBg : 0 ≤ Bg) (hrr : 0 < rr) (hrA : 0 < rA) (hσ : 0 < σ) (hη : 0 < η) (hT : 0 ≤ T)
    (hσ2 : 21 / 20 * (1 + δ) * Bg * T +
      21 * Fintype.card (Site l) * K ^ 2 * r.x ^ 2 * r.γ ^ 2 * δ ≤ σ ^ 2)
    (Aev : Set (GridSpace (Site l) n Ωs)) (hAev : MeasurableSet[gridPast (r.k₀ + i0)] Aev)
    (h3 : ∀ ω k, ∀ Z ∈ r.guard ω k,
      ∀ Z' ∈ Metric.closedBall Z (Real.sqrt (r.g.stepVarN r.γ k) * r.x),
        ContDiffAt ℝ 3 (F (θ ω) (k + 1)) Z' ∧
          ∀ i ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ i (F (θ ω) (k + 1)) Z'‖ ≤ K) :
    ∃ S : Set (GridSpace (Site l) n Ωs),
      (gridMeasure P).real (Aev ∩ S) ≤ (2 * Real.exp (-rr ^ 2 / (2 * σ ^ 2)) +
          2 * Real.exp (-rA ^ 2 / (2 * (2 * K ^ 2 * r.x ^ 4 * r.γ ^ 2 * δ + 2 * η ^ 2)))) *
        (gridMeasure P).real Aev ∧
      ∀ ω ∉ S, ∃ M : ℕ → ℝ, M i0 = 0 ∧
        (∀ k, i0 ≤ k → r.k₀ + k ≤ n →
          gridTime r.g (r.k₀ + k) ≤ gridTime r.g (r.k₀ + i0) + T → |M k| < rr + rA) ∧
        ∀ m, i0 ≤ m → (r.st ω (m + 1)).1 = true →
          (|F (θ ω) (r.k₀ + m + 1) (r.st ω (m + 1)).2 - F (θ ω) (r.k₀ + m) (r.st ω m).2 -
              (M (m + 1) - M m) -
              (F (θ ω) (r.k₀ + m + 1) (r.st ω m).2 - F (θ ω) (r.k₀ + m) (r.st ω m).2 +
                r.g.stepVarN r.γ (r.k₀ + m) / 2 *
                  laplacianAt (F (θ ω) (r.k₀ + m + 1)) (r.st ω m).2)| ≤
            K * taylorErr (Fintype.card (Site l)) (r.g.stepVarN r.γ (r.k₀ + m)) r.x +
              Real.sqrt (r.g.stepVarN r.γ (r.k₀ + m)) * K * r.x) ∧
          ((r.st ω (m + 1)).2 ∈ r.guard ω (r.k₀ + m + 1) →
            ∑ y, (fderiv ℝ (F (θ ω) (r.k₀ + m + 1)) (r.st ω (m + 1)).2 (Pi.single y 1)) ^ 2 ≤
              Bg / remVar r.γ (gridTime r.g (r.k₀ + m + 1)) →
            |F (θ ω) (r.k₀ + m + 1) (r.st ω (m + 1)).2 - F (θ ω) (r.k₀ + m) (r.st ω m).2 -
              (M (m + 1) - M m) -
              (F (θ ω) (r.k₀ + m + 1) (r.st ω m).2 - F (θ ω) (r.k₀ + m) (r.st ω m).2 +
                r.g.stepVarN r.γ (r.k₀ + m) / 2 *
                  laplacianAt (F (θ ω) (r.k₀ + m + 1)) (r.st ω m).2)| ≤
            K * taylorErr (Fintype.card (Site l)) (r.g.stepVarN r.γ (r.k₀ + m)) r.x) := by
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  set μ := gridMeasure (ι := Site l) P with hμdef
  have hx0 : 0 ≤ r.x := by linarith
  have hδ0 : 0 ≤ δ := (sub_nonneg.2 (sbk_time_mono r.g (Nat.le_succ 0))).trans
    ((sbk_step_le_mesh r.g 0).trans hδ)
  set d := Fintype.card (Site l) with hd
  have hv : ∀ k, 0 ≤ r.g.stepVarN r.γ k ∧ r.g.stepVarN r.γ k ≤ r.γ * δ := fun k => by
    obtain ⟨h1, h2⟩ := sbk_stepVar_le r.g hγ.le k
    exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_left ((sbk_step_le_mesh r.g k).trans hδ) hγ.le)⟩
  have hΔ : ∀ k, 0 ≤ gridTime r.g (k + 1) - gridTime r.g k ∧
      gridTime r.g (k + 1) - gridTime r.g k ≤ δ :=
    fun k => ⟨sub_nonneg.2 (sbk_time_mono r.g (Nat.le_succ k)),
      (sbk_step_le_mesh r.g k).trans hδ⟩
  -- the open sets where `F_k(t, ·)` is `C³`
  set U : Θ → ℕ → Set (Site l → ℝ) := fun t k => {Z | ContDiffAt ℝ 3 (F t k) Z} with hUdef
  have hU : ∀ t k, IsOpen (U t k) := fun t k => isOpen_iff_mem_nhds.2 fun Z hZ =>
    (show ContDiffAt ℝ 3 (F t k) Z from hZ).eventually (by decide)
  have hF3 : ∀ t k, ContDiffOn ℝ 3 (F t k) (U t k) := fun t k Z hZ =>
    (show ContDiffAt ℝ 3 (F t k) Z from hZ).contDiffWithinAt
  have hball : ∀ ω m, ∀ z ∈ r.guard ω (r.k₀ + m),
      Metric.closedBall z (Real.sqrt (r.g.stepVarN r.γ (r.k₀ + m)) * r.x) ⊆
        U (θ ω) (r.k₀ + m + 1) :=
    fun ω m z hz z' hz' => (h3 ω _ z hz z' hz').1
  have hK1 : ∀ ω m, ∀ z ∈ r.guard ω (r.k₀ + m),
      ‖fderiv ℝ (F (θ ω) (r.k₀ + m + 1)) z‖ ≤ K := fun ω m z hz => by
    have := (h3 ω _ z hz z (Metric.mem_closedBall_self
      (mul_nonneg (Real.sqrt_nonneg _) hx0))).2 1 (by simp)
    rwa [norm_iteratedFDeriv_one] at this
  -- the process, its active events and the draws
  obtain ⟨Zs, hZs⟩ : ∃ Zs : ℕ → GridSpace (Site l) n Ωs → Site l → ℝ,
      Zs = fun m ω => (r.st ω m).2 := ⟨_, rfl⟩
  have hZm : ∀ m, Measurable[gridPast (r.k₀ + m)] (Zs m) := fun m => by
    rw [hZs]; exact (sbk_st r hγ hbase hz m).1
  have hAm : ∀ m, MeasurableSet[gridPast (r.k₀ + m)]
      {ω | frozenActive r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ m ω} :=
    fun m => (sbk_st r hγ hbase hz m).2.2
  have hθm : ∀ m, i0 ≤ m → Measurable[gridPast (r.k₀ + m)] θ := fun m hm =>
    hθ.mono (gridPast_mono (by omega)) le_rfl
  have hactG : ∀ m ω, frozenActive r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ m ω →
      Zs m ω ∈ r.guard ω (r.k₀ + m) := fun m ω h => by rw [hZs]; exact h.2
  -- the gradient coefficient, its truncation, and the linear parts
  obtain ⟨A, hA⟩ : ∃ A : ℕ → GridSpace (Site l) n Ωs → Site l → ℝ, A = fun m ω y =>
      if i0 ≤ m ∧ frozenActive r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ m ω then
        fderiv ℝ (F (θ ω) (r.k₀ + m + 1)) (Zs m ω) (Pi.single y 1)
      else 0 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ → ℝ, B = fun m =>
      21 / 20 * Bg / remVar r.γ (gridTime r.g (r.k₀ + m + 1)) +
        21 * d * K ^ 2 * r.g.stepVarN r.γ (r.k₀ + m) * r.x ^ 2 := ⟨_, rfl⟩
  obtain ⟨A', hA'⟩ : ∃ A' : ℕ → GridSpace (Site l) n Ωs → Site l → ℝ, A' = fun m ω y =>
      if ∑ y', A m ω y' ^ 2 ≤ B m then A m ω y else 0 := ⟨_, rfl⟩
  obtain ⟨Lin, hLin⟩ : ∃ Lin : ℕ → GridSpace (Site l) n Ωs → ℝ, Lin = fun m ω =>
      boxInd r.x (drawAt ω (r.k₀ + m)) * Real.sqrt (r.g.stepVarN r.γ (r.k₀ + m)) *
        ∑ y, A m ω y * drawAt ω (r.k₀ + m) y := ⟨_, rfl⟩
  obtain ⟨Lin', hLin'⟩ : ∃ Lin' : ℕ → GridSpace (Site l) n Ωs → ℝ, Lin' = fun m ω =>
      boxInd r.x (drawAt ω (r.k₀ + m)) * Real.sqrt (r.g.stepVarN r.γ (r.k₀ + m)) *
        ∑ y, A' m ω y * drawAt ω (r.k₀ + m) y := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ → GridSpace (Site l) n Ωs → ℝ, D = fun m ω =>
      if i0 ≤ m then F (θ ω) (r.k₀ + m + 1) (Zs (m + 1) ω) - F (θ ω) (r.k₀ + m + 1) (Zs m ω)
      else 0 := ⟨_, rfl⟩
  have hAmeas : ∀ m, Measurable[gridPast (r.k₀ + m)] (A m) := fun m => by
    by_cases him : i0 ≤ m
    · choose Φ hΦm hΦ using fun y => sbk_fderiv_meas (fun t => F t (r.k₀ + m + 1)) (hFm _) y
      have e : A m = fun ω y => if frozenActive r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ m ω then
          Φ y (θ ω, Zs m ω) else 0 := by
        rw [hA]
        funext ω y
        by_cases hact : frozenActive r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ m ω
        · simp only [him, hact, and_self, ite_true]
          refine (hΦ y (θ ω) (Zs m ω) ?_).symm
          exact (h3 ω _ _ (hactG m ω hact) _ (Metric.mem_closedBall_self
            (mul_nonneg (Real.sqrt_nonneg _) hx0))).1.differentiableAt (by norm_num)
        · simp only [hact, and_false, ite_false]
      let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + m)
      rw [e]
      exact Measurable.of_eval fun y => Measurable.ite (hAm m)
        ((hΦm y).comp ((hθm m him).prodMk (hZm m))) measurable_const
    · have e : A m = fun _ _ => 0 := by
        rw [hA]; funext ω y; simp only [him, false_and, ite_false]
      rw [e]
      exact @measurable_const _ _ _ (gridPast (r.k₀ + m)) _
  have hA'meas : ∀ m, Measurable[gridPast (r.k₀ + m)] (A' m) := fun m => by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + m)
    have hs : MeasurableSet {ω : GridSpace (Site l) n Ωs | ∑ y', A m ω y' ^ 2 ≤ B m} :=
      measurableSet_le (Finset.measurable_sum _ fun y _ =>
        ((measurable_pi_apply y).comp (hAmeas m)).pow_const 2) measurable_const
    rw [hA']
    exact Measurable.of_eval fun y => Measurable.ite hs
      ((measurable_pi_apply y).comp (hAmeas m)) measurable_const
  have hpast : ∀ m, gridPast (ι := Site l) (n := n) (Ωs := Ωs) (r.k₀ + m) ≤
      gridPast (r.k₀ + m + 1) := fun m => gridPast_mono (Nat.le_succ _)
  have hLinmeas : ∀ m, Measurable[gridPast (r.k₀ + m + 1)] (Lin m) := fun m => by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + m + 1)
    have hdr : Measurable fun ω : GridSpace (Site l) n Ωs => drawAt ω (r.k₀ + m) :=
      sbk_drawAt_meas _
    rw [hLin]
    exact (((sbk_boxInd_meas r.x).comp hdr).mul_const _).mul (Finset.measurable_sum _ fun y _ =>
      ((measurable_pi_apply y).comp ((hAmeas m).mono (hpast m) le_rfl)).mul
        ((measurable_pi_apply y).comp hdr))
  have hDmeas : ∀ m, Measurable[gridPast (r.k₀ + m + 1)] (D m) := fun m => by
    by_cases him : i0 ≤ m
    · have e : D m = fun ω => F (θ ω) (r.k₀ + m + 1) (Zs (m + 1) ω) -
          F (θ ω) (r.k₀ + m + 1) (Zs m ω) := by
        rw [hD]; funext ω; simp only [him, ite_true]
      rw [e]
      exact (sbk_meas2 (F := fun t Z => F t (r.k₀ + m + 1) Z) (hFm _) (hθm (m + 1) (by omega))
        (hZm (m + 1))).sub (sbk_meas2 (F := fun t Z => F t (r.k₀ + m + 1) Z) (hFm _)
          (hθm (m + 1) (by omega)) ((hZm m).mono (hpast m) le_rfl))
    · have e : D m = fun _ => 0 := by
        rw [hD]; funext ω; simp only [him, ite_false]
      rw [e]
      exact @measurable_const _ _ _ (gridPast (r.k₀ + m + 1)) _
  -- one step of the process
  have hmove : ∀ m ω, frozenActive r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ m ω →
      (∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x) →
      Zs (m + 1) ω = Zs m ω + Real.sqrt (r.g.stepVarN r.γ (r.k₀ + m)) • drawAt ω (r.k₀ + m) :=
    fun m ω h1 h2 => by
      rw [hZs]
      exact congrArg Prod.snd (sbk_move r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ ω m h1 h2)
  have hstay : ∀ m ω, ¬(frozenActive r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ m ω ∧
      ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x) → Zs (m + 1) ω = Zs m ω :=
    fun m ω h => by
      rw [hZs]
      exact (congrArg Prod.snd (sbk_stay r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ ω m h)).trans rfl
  -- the linear parts are at most `√v K x`
  have hLinle : ∀ m ω, |Lin m ω| ≤ Real.sqrt (r.g.stepVarN r.γ (r.k₀ + m)) * K * r.x :=
      fun m ω => by
    have h0 : 0 ≤ Real.sqrt (r.g.stepVarN r.γ (r.k₀ + m)) * K * r.x :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hK) hx0
    rw [hLin]
    simp only [boxInd]
    split_ifs with hb
    · by_cases hact : i0 ≤ m ∧ frozenActive r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ m ω
      · simp only [hA, hact, and_self, ite_true]
        rw [one_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
        exact (sbk_clm_box _ hx0 hb).trans
          (mul_le_mul_of_nonneg_right (hK1 ω m _ (hactG m ω hact.2)) hx0)
      · simp only [hA, hact, ite_false, zero_mul, Finset.sum_const_zero, mul_zero, abs_zero]
        exact h0
    · rw [zero_mul, zero_mul, abs_zero]
      exact h0
  have hLin'le : ∀ m ω, |Lin m ω - Lin' m ω| ≤
      Real.sqrt (r.g.stepVarN r.γ (r.k₀ + m)) * K * r.x := fun m ω => by
    by_cases hb : ∑ y', A m ω y' ^ 2 ≤ B m
    · have e : Lin' m ω = Lin m ω := by
        rw [hLin', hLin]
        simp only [hA', hb, ite_true]
      rw [e, sub_self, abs_zero]
      exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hK) hx0
    · have e : Lin' m ω = 0 := by
        rw [hLin']
        simp only [hA', hb, ite_false, zero_mul, Finset.sum_const_zero, mul_zero]
      rw [e, sub_zero]
      exact hLinle m ω
  -- the nonlinear part `X = D − Lin` is at most `K v x²/2`
  have hXle : ∀ m ω, |D m ω - Lin m ω| ≤ K * r.g.stepVarN r.γ (r.k₀ + m) * r.x ^ 2 / 2 :=
      fun m ω => by
    have h0 : 0 ≤ K * r.g.stepVarN r.γ (r.k₀ + m) * r.x ^ 2 / 2 := by
      have := (hv (r.k₀ + m)).1
      positivity
    by_cases him : i0 ≤ m
    · by_cases hab : frozenActive r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ m ω ∧
          ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x
      · have hp := resp_step_pathwise r.g hγ.le (r.guard ω) hx0 r.k₀ r.z₀ (F (θ ω)) (U (θ ω))
          (hU (θ ω)) (fun k => (hF3 (θ ω) k).of_le (by norm_num)) m (hball ω m)
          (fun z hz z' hz' => (h3 ω _ z hz z' hz').2 2 (by simp)) ω hab.1 hab.2
        have eL : Lin m ω = Real.sqrt (r.g.stepVarN r.γ (r.k₀ + m)) *
            fderiv ℝ (F (θ ω) (r.k₀ + m + 1)) (Zs m ω) (drawAt ω (r.k₀ + m)) := by
          rw [hLin]
          simp only [hA, him, hab.1, and_self, ite_true, boxInd, hab.2, implies_true, one_mul]
          rw [sbk_clm_apply (fderiv ℝ (F (θ ω) (r.k₀ + m + 1)) (Zs m ω))]
        rw [hD, eL]
        simp only [him, ite_true]
        rw [hZs]
        exact hp
      · rw [hD]
        simp only [him, ite_true]
        rw [hstay m ω hab, sub_self, zero_sub, abs_neg]
        have e : Lin m ω = 0 := by
          rw [hLin]
          by_cases hb : ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x
          · have hact : ¬frozenActive r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ m ω := fun h =>
              hab ⟨h, hb⟩
            simp only [hA, hact, and_false, ite_false, zero_mul, Finset.sum_const_zero,
              mul_zero]
          · simp only [boxInd, hb, ite_false, zero_mul]
        rw [e, abs_zero]
        exact h0
    · have e1 : D m ω = 0 := by rw [hD]; simp only [him, ite_false]
      have e2 : Lin m ω = 0 := by
        rw [hLin]
        simp only [hA, him, false_and, ite_false, zero_mul, Finset.sum_const_zero, mul_zero]
      rw [e1, e2, sub_zero, abs_zero]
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
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℝ, b = fun m => K * r.g.stepVarN r.γ (r.k₀ + m) * r.x ^ 2 / 2 :=
    ⟨_, rfl⟩
  have hb0 : ∀ m, 0 ≤ b m := fun m => by
    rw [hb]; have := (hv (r.k₀ + m)).1; positivity
  obtain ⟨c, hc⟩ : ∃ c : ℕ → GridSpace (Site l) n Ωs → ℝ, c = fun m ω =>
      max (-b m) (min (b m) (μ[fun ω => D m ω - Lin m ω | gridPast (r.k₀ + m)] ω)) := ⟨_, rfl⟩
  have hcmeas : ∀ m, Measurable[gridPast (r.k₀ + m)] (c m) := fun m => by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + m)
    rw [hc]
    exact measurable_const.max (measurable_const.min stronglyMeasurable_condExp.measurable)
  have hcle : ∀ m ω, |c m ω| ≤ b m := fun m ω => by
    rw [hc, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith [hb0 m]) (min_le_left _ _)⟩
  have hcint : ∀ m, Integrable (c m) μ := fun m =>
    Integrable.of_bound (((hcmeas m).mono (gridPast_le _) le_rfl).aestronglyMeasurable) _
      (ae_of_all _ fun ω => (Real.norm_eq_abs _).le.trans (hcle m ω))
  have hclip : ∀ m, c m =ᵐ[μ] μ[fun ω => D m ω - Lin m ω | gridPast (r.k₀ + m)] := fun m => by
    have h := ae_bdd_abs_condExp_of_ae_bdd_abs (m := gridPast (r.k₀ + m)) (μ := μ)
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
    · exact (sbk_clm_coord _ y).trans (hK1 ω m _ (hactG m ω hact.2))
    · rw [abs_zero]; exact hK
  have hLin0 : ∀ m, μ[Lin m | gridPast (r.k₀ + m)] =ᵐ[μ] 0 := fun m => by
    have h := sbk_lin_condExp P (r.k₀ + m) r.x (Real.sqrt (r.g.stepVarN r.γ (r.k₀ + m))) K (A m)
      (hAmeas m) (hAbd m)
    rw [hLin]
    exact h
  have hXD : ∀ m, μ[fun ω => D m ω - Lin m ω | gridPast (r.k₀ + m)] =ᵐ[μ]
      μ[D m | gridPast (r.k₀ + m)] - μ[Lin m | gridPast (r.k₀ + m)] := fun m =>
    condExp_sub (hDint m) (hLinint m) _
  have hcond : ∀ m, i0 ≤ m → ∀ᵐ ω ∂μ, frozenActive r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ m ω →
      |μ[D m | gridPast (r.k₀ + m)] ω - r.g.stepVarN r.γ (r.k₀ + m) / 2 *
        laplacianAt (F (θ ω) (r.k₀ + m + 1)) (Zs m ω)| ≤
          K * taylorErr d (r.g.stepVarN r.γ (r.k₀ + m)) r.x := fun m him => by
    have h := sbk_condMean P r hγ hbase hz hx hK θ m (hθm m him) F hFm U hU hF3
      (fun ω => hball ω m) (fun ω z hz z' hz' => (h3 ω _ z hz z' hz').2)
    have e : (fun ω' => F (θ ω') (r.k₀ + m + 1) (r.st ω' (m + 1)).2 -
        F (θ ω') (r.k₀ + m + 1) (r.st ω' m).2) = D m := by
      rw [hD, hZs]
      funext ω'
      simp only [him, ite_true]
    rw [e] at h
    rw [hZs]
    exact h
  have hAE : ∀ᵐ ω ∂μ, ∀ m, c m ω = μ[D m | gridPast (r.k₀ + m)] ω ∧
      (i0 ≤ m → frozenActive r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ m ω →
        |μ[D m | gridPast (r.k₀ + m)] ω - r.g.stepVarN r.γ (r.k₀ + m) / 2 *
          laplacianAt (F (θ ω) (r.k₀ + m + 1)) (Zs m ω)| ≤
            K * taylorErr d (r.g.stepVarN r.γ (r.k₀ + m)) r.x) := by
    refine ae_all_iff.2 fun m => ?_
    by_cases him : i0 ≤ m
    · filter_upwards [hclip m, hXD m, hLin0 m, hcond m him] with ω h1 h2 h3' h4
      refine ⟨?_, fun _ => h4⟩
      rw [h1, h2, Pi.sub_apply, h3', Pi.zero_apply, sub_zero]
    · filter_upwards [hclip m, hXD m, hLin0 m] with ω h1 h2 h3'
      refine ⟨?_, fun h => absurd h him⟩
      rw [h1, h2, Pi.sub_apply, h3', Pi.zero_apply, sub_zero]
  -- the Azuma martingale of the nonlinear parts after the reset
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → GridSpace (Site l) n Ωs → ℝ,
      Y = fun j ω => ∑ t ∈ Finset.range j,
        ((D (i0 + t) ω - Lin (i0 + t) ω) - c (i0 + t) ω) := ⟨_, rfl⟩
  have hYsucc : ∀ j ω, Y (j + 1) ω - Y j ω =
      (D (i0 + j) ω - Lin (i0 + j) ω) - c (i0 + j) ω := fun j ω => by
    rw [hY]; simp only [Finset.sum_range_succ, add_sub_cancel_left]
  have hYmeas : ∀ j, Measurable[gridPast (r.k₀ + i0 + j)] (Y j) := fun j => by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + i0 + j)
    rw [hY]
    refine Finset.measurable_sum _ fun t ht => ?_
    have htj : r.k₀ + (i0 + t) + 1 ≤ r.k₀ + i0 + j := by
      have := Finset.mem_range.1 ht; omega
    exact (((hDmeas (i0 + t)).sub (hLinmeas (i0 + t))).mono (gridPast_mono htj) le_rfl).sub
      ((hcmeas (i0 + t)).mono (gridPast_mono (by omega)) le_rfl)
  obtain ⟨cA, hcA⟩ : ∃ cA : ℕ → ℝ,
      cA = fun t => K * r.g.stepVarN r.γ (r.k₀ + (i0 + t)) * r.x ^ 2 +
        (if t = 0 then η else 0) := ⟨_, rfl⟩
  have hinc : ∀ j ω, |Y (j + 1) ω - Y j ω| ≤ cA j := fun j ω => by
    rw [hYsucc]
    have h1 := hXle (i0 + j) ω
    have h2 := hcle (i0 + j) ω
    have h3' : |(D (i0 + j) ω - Lin (i0 + j) ω) - c (i0 + j) ω| ≤
        K * r.g.stepVarN r.γ (r.k₀ + (i0 + j)) * r.x ^ 2 := by
      refine (abs_sub _ _).trans ?_
      rw [hb] at h2
      linarith
    rw [hcA]
    simp only
    split_ifs <;> linarith
  have hmart : ∀ j, μ[fun ω => Y (j + 1) ω - Y j ω | gridPast (r.k₀ + i0 + j)] =ᵐ[μ] 0 :=
      fun j => by
    have e : (fun ω => Y (j + 1) ω - Y j ω) =
        (fun ω => D (i0 + j) ω - Lin (i0 + j) ω) - c (i0 + j) :=
      funext fun ω => by rw [hYsucc]; rfl
    have ek : r.k₀ + i0 + j = r.k₀ + (i0 + j) := by omega
    rw [e, ek]
    refine (condExp_sub (hXint _) (hcint _) _).trans ?_
    rw [condExp_of_stronglyMeasurable (gridPast_le _) (hcmeas _).stronglyMeasurable (hcint _)]
    filter_upwards [hclip (i0 + j)] with ω h
    rw [Pi.sub_apply, h, sub_self, Pi.zero_apply]
  have hazuma := grid_condAzuma (Site l) n Ωs P (r.k₀ + i0) (n + 1) Y cA Aev hYmeas
    (fun ω => by rw [hY]; simp) hinc hmart hAev rA hrA
  -- the bracket of the nonlinear increments
  have hsumv : ∀ N : ℕ, ∑ t ∈ Finset.range N, r.g.stepVarN r.γ (r.k₀ + (i0 + t)) ≤ r.γ :=
      fun N => by
    have := sbk_sum_stepVar r.g hγ.le (Nat.le_add_right (r.k₀ + i0) N)
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left] at this
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun t _ => ?_)) this
    rw [Nat.add_assoc]
  have hSc : ∑ t ∈ Finset.range (n + 1), cA t ^ 2 ≤
      2 * K ^ 2 * r.x ^ 4 * r.γ ^ 2 * δ + 2 * η ^ 2 := by
    have hterm : ∀ t ∈ Finset.range (n + 1), cA t ^ 2 ≤
        2 * K ^ 2 * r.x ^ 4 * (r.γ * δ) * r.g.stepVarN r.γ (r.k₀ + (i0 + t)) +
          2 * (if t = 0 then η ^ 2 else 0) := fun t _ => by
      rw [hcA]
      simp only
      have hv1 := hv (r.k₀ + (i0 + t))
      have hsq : r.g.stepVarN r.γ (r.k₀ + (i0 + t)) ^ 2 ≤
          (r.γ * δ) * r.g.stepVarN r.γ (r.k₀ + (i0 + t)) := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hv1.2 hv1.1
      have hK2 : 0 ≤ K ^ 2 * r.x ^ 4 := by positivity
      split_ifs
      · nlinarith [sq_nonneg (K * r.g.stepVarN r.γ (r.k₀ + (i0 + t)) * r.x ^ 2 - η),
          mul_le_mul_of_nonneg_left hsq hK2]
      · nlinarith [mul_le_mul_of_nonneg_left hsq hK2]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite_eq']
    simp only [Finset.mem_range, Nat.zero_lt_succ, ite_true]
    have := mul_le_mul_of_nonneg_left (hsumv (n + 1))
      (show 0 ≤ 2 * K ^ 2 * r.x ^ 4 * (r.γ * δ) by positivity)
    nlinarith
  have hScpos : 0 < ∑ t ∈ Finset.range (n + 1), cA t ^ 2 := by
    have h0 : cA 0 ^ 2 ≤ ∑ t ∈ Finset.range (n + 1), cA t ^ 2 :=
      Finset.single_le_sum (f := fun t => cA t ^ 2) (fun t _ => sq_nonneg _)
        (Finset.mem_range.2 (Nat.zero_lt_succ n))
    have h1 : 0 < cA 0 := by
      rw [hcA]; simp only [ite_true]
      have : 0 ≤ K * r.g.stepVarN r.γ (r.k₀ + (i0 + 0)) * r.x ^ 2 := by
        have := (hv (r.k₀ + (i0 + 0))).1; positivity
      linarith
    nlinarith
  -- the linear part on the window
  have hB0 : ∀ m, 0 ≤ B m := fun m => by
    rw [hB]
    have h1 : 0 < remVar r.γ (gridTime r.g (r.k₀ + m + 1)) := mul_pos hγ (Real.exp_pos _)
    have h2 := (hv (r.k₀ + m)).1
    positivity
  have hA'le : ∀ m ω, ∑ y, A' m ω y ^ 2 ≤ B m := fun m ω => by
    rw [hA']
    simp only
    split_ifs with hb
    · exact hb
    · simp [hB0 m]
  obtain ⟨uN, huN⟩ : ∃ uN : ℕ,
      uN = Nat.findGreatest (fun k => gridTime r.g k ≤ gridTime r.g (r.k₀ + i0) + T) n :=
    ⟨_, rfl⟩
  have hkuN : r.k₀ + i0 ≤ uN := by
    rw [huN]; exact Nat.le_findGreatest hi0 (by linarith)
  have huNn : uN ≤ n := by rw [huN]; exact Nat.findGreatest_le n
  have huNT : gridTime r.g uN ≤ gridTime r.g (r.k₀ + i0) + T := by
    rw [huN]
    exact Nat.findGreatest_spec (P := fun k => gridTime r.g k ≤ gridTime r.g (r.k₀ + i0) + T) hi0
      (by linarith)
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℕ, u = fun t : ℕ => if t = 0 then r.k₀ + i0 else uN := ⟨_, rfl⟩
  have hmono : Monotone u := fun a b hab => by
    rw [hu]
    simp only
    split_ifs <;> first | exact le_rfl | exact hkuN | omega
  have hu0 : u 0 = r.k₀ + i0 := by rw [hu]; simp
  have hu1 : u (0 + 1) = uN := by rw [hu]; simp
  obtain ⟨a, ha⟩ : ∃ a : ℕ → GridSpace (Site l) n Ωs → Site l → ℝ,
      a = fun j ω y => if r.k₀ + i0 ≤ j then A' (j - r.k₀) ω y else 0 := ⟨_, rfl⟩
  have hameas : ∀ j y, Measurable[gridPast j] fun ω => a j ω y := fun j y => by
    rw [ha]
    by_cases h : r.k₀ + i0 ≤ j
    · simp only [h, ite_true]
      have hm := hA'meas (j - r.k₀)
      rw [Nat.add_sub_cancel' (by omega : r.k₀ ≤ j)] at hm
      exact @Measurable.comp _ _ _ (gridPast j) _ _ _ _ (measurable_pi_apply y) hm
    · simp only [h, ite_false]
      exact @measurable_const _ _ _ (gridPast j) _
  have hbracket : ∀ t < (1 : ℕ), ∀ ω, ∑ j ∈ Finset.Ico (u t) (u (t + 1)),
      r.g.stepVarN r.γ j * ∑ y, a j ω y ^ 2 ≤ σ ^ 2 := fun t ht ω => by
    obtain rfl : t = 0 := by omega
    rw [hu0, hu1]
    have hterm : ∀ j ∈ Finset.Ico (r.k₀ + i0) uN, r.g.stepVarN r.γ j * ∑ y, a j ω y ^ 2 ≤
        21 / 20 * Bg * ((1 + δ) * (gridTime r.g (j + 1) - gridTime r.g j)) +
          21 * d * K ^ 2 * r.x ^ 2 * (r.γ * δ) * r.g.stepVarN r.γ j := fun j hj => by
      have hkj : r.k₀ + i0 ≤ j := (Finset.mem_Ico.1 hj).1
      have e : ∑ y, a j ω y ^ 2 = ∑ y, A' (j - r.k₀) ω y ^ 2 := by
        rw [ha]; simp only [hkj, ite_true]
      have h1 := hA'le (j - r.k₀) ω
      rw [hB] at h1
      simp only [Nat.add_sub_cancel' (by omega : r.k₀ ≤ j)] at h1
      rw [e]
      have hvj := hv j
      have hβ : 0 < remVar r.γ (gridTime r.g (j + 1)) := mul_pos hγ (Real.exp_pos _)
      have hdiv := sbk_stepVar_div r.g hγ j (hΔ j).2 hδ1
      rw [div_le_iff₀ hβ] at hdiv
      have h2 : r.g.stepVarN r.γ j * (21 / 20 * Bg / remVar r.γ (gridTime r.g (j + 1))) ≤
          21 / 20 * Bg * ((1 + δ) * (gridTime r.g (j + 1) - gridTime r.g j)) := by
        rw [mul_div_assoc', div_le_iff₀ hβ]
        nlinarith
      have h3' : r.g.stepVarN r.γ j * (21 * d * K ^ 2 * r.g.stepVarN r.γ j * r.x ^ 2) ≤
          21 * d * K ^ 2 * r.x ^ 2 * (r.γ * δ) * r.g.stepVarN r.γ j := by
        have : 0 ≤ 21 * (d : ℝ) * K ^ 2 * r.x ^ 2 * r.g.stepVarN r.γ j :=
          mul_nonneg (by positivity) hvj.1
        nlinarith [mul_le_mul_of_nonneg_left hvj.2 this]
      calc r.g.stepVarN r.γ j * ∑ y, A' (j - r.k₀) ω y ^ 2
          ≤ r.g.stepVarN r.γ j * (21 / 20 * Bg / remVar r.γ (gridTime r.g (j + 1)) +
              21 * d * K ^ 2 * r.g.stepVarN r.γ j * r.x ^ 2) := mul_le_mul_of_nonneg_left h1 hvj.1
        _ ≤ _ := by rw [mul_add]; exact add_le_add h2 h3'
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      sbk_sum_step r.g hkuN]
    have h1 : gridTime r.g uN - gridTime r.g (r.k₀ + i0) ≤ T := by linarith
    have h2 := sbk_sum_stepVar r.g hγ.le hkuN
    have h3' : 0 ≤ 21 * (d : ℝ) * K ^ 2 * r.x ^ 2 * (r.γ * δ) :=
      mul_nonneg (by positivity) (mul_nonneg hγ.le hδ0)
    have h4 : 0 ≤ 21 / 20 * Bg * (1 + δ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h2 h3', mul_le_mul_of_nonneg_left h1 h4]
  have hunit := grid_condUnitMax (Site l) n Ωs P r.g r.γ r.x σ rr 1 u a Aev hγ hσ hrr.le hmono
    hameas hbracket (by rw [hu0]; exact hAev)
  -- the truncation is inactive on a step whose end has the gradient bound
  have hAB : ∀ m ω, frozenActive r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ m ω →
      (∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x) → Zs (m + 1) ω ∈ r.guard ω (r.k₀ + m + 1) →
      ∑ y, (fderiv ℝ (F (θ ω) (r.k₀ + m + 1)) (Zs (m + 1) ω) (Pi.single y 1)) ^ 2 ≤
        Bg / remVar r.γ (gridTime r.g (r.k₀ + m + 1)) →
      ∑ y, A m ω y ^ 2 ≤ B m := fun m ω hact hbox hZG1 hg => by
    by_cases him : i0 ≤ m
    swap
    · have e : ∀ y, A m ω y = 0 := fun y => by
        rw [hA]; simp only [him, false_and, ite_false]
      simp only [e, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero]
      exact hB0 m
    have hZG := hactG m ω hact
    set s := Metric.closedBall (Zs m ω) (Real.sqrt (r.g.stepVarN r.γ (r.k₀ + m)) * r.x) with hs
    have hmem0 : Zs m ω ∈ s :=
      Metric.mem_closedBall_self (mul_nonneg (Real.sqrt_nonneg _) hx0)
    have hstep : ‖Zs (m + 1) ω - Zs m ω‖ ≤ Real.sqrt (r.g.stepVarN r.γ (r.k₀ + m)) * r.x := by
      rw [hZs]; exact frozenSeq_step_le r.g r.γ (r.guard ω) hx0 r.k₀ r.z₀ ω m
    have hmem1 : Zs (m + 1) ω ∈ s := by
      rw [hs, Metric.mem_closedBall, dist_eq_norm]; exact hstep
    have hmv := (convex_closedBall (Zs m ω) _).norm_image_sub_le_of_norm_fderiv_le
      (f := fderiv ℝ (F (θ ω) (r.k₀ + m + 1))) (C := K)
      (fun z hz => (((h3 ω _ _ hZG z hz).1).fderiv_right (m := 2) (by norm_num)).differentiableAt
        (by norm_num))
      (fun z hz => by
        rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
        exact (h3 ω _ _ hZG z hz).2 2 (by simp)) hmem1 hmem0
    have hcoord : ∀ y, |A m ω y -
        fderiv ℝ (F (θ ω) (r.k₀ + m + 1)) (Zs (m + 1) ω) (Pi.single y 1)| ≤
          K * (Real.sqrt (r.g.stepVarN r.γ (r.k₀ + m)) * r.x) := fun y => by
      rw [hA]
      simp only [him, hact, and_self, ite_true]
      rw [← sub_apply]
      refine (sbk_clm_coord _ y).trans (hmv.trans ?_)
      rw [norm_sub_rev]
      exact mul_le_mul_of_nonneg_left hstep hK
    rw [hB]
    have hterm : ∀ y, A m ω y ^ 2 ≤
        21 / 20 * (fderiv ℝ (F (θ ω) (r.k₀ + m + 1)) (Zs (m + 1) ω) (Pi.single y 1)) ^ 2 +
          21 * (K ^ 2 * r.g.stepVarN r.γ (r.k₀ + m) * r.x ^ 2) := fun y => by
      have h1 := hcoord y
      have h2 : (K * (Real.sqrt (r.g.stepVarN r.γ (r.k₀ + m)) * r.x)) ^ 2 =
          K ^ 2 * r.g.stepVarN r.γ (r.k₀ + m) * r.x ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (hv _).1]; ring
      have h3' := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
      rw [h2] at h3'
      nlinarith [sq_nonneg (fderiv ℝ (F (θ ω) (r.k₀ + m + 1)) (Zs (m + 1) ω) (Pi.single y 1) -
        20 * (A m ω y - fderiv ℝ (F (θ ω) (r.k₀ + m + 1)) (Zs (m + 1) ω) (Pi.single y 1)))]
    refine (Finset.sum_le_sum fun y _ => hterm y).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    have hβ : 0 < remVar r.γ (gridTime r.g (r.k₀ + m + 1)) := mul_pos hγ (Real.exp_pos _)
    rw [← hd]
    dsimp only
    have e : 21 / 20 * Bg / remVar r.γ (gridTime r.g (r.k₀ + m + 1)) =
        21 / 20 * (Bg / remVar r.γ (gridTime r.g (r.k₀ + m + 1))) := by ring
    rw [e]
    nlinarith [hg]
  -- the exceptional set
  refine ⟨{ω | ∃ t < (1 : ℕ), ∃ k, u t ≤ k ∧ k ≤ u (t + 1) ∧
      rr ≤ |∑ j ∈ Finset.Ico (u t) k, boxInd r.x (drawAt ω j) *
        Real.sqrt (r.g.stepVarN r.γ j) * ∑ y, a j ω y * drawAt ω j y|} ∪
      {ω | ∃ j ≤ n + 1, rA ≤ |Y j ω|} ∪
      {ω | ¬ ∀ m, c m ω = μ[D m | gridPast (r.k₀ + m)] ω ∧
        (i0 ≤ m → frozenActive r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ m ω →
          |μ[D m | gridPast (r.k₀ + m)] ω - r.g.stepVarN r.γ (r.k₀ + m) / 2 *
            laplacianAt (F (θ ω) (r.k₀ + m + 1)) (Zs m ω)| ≤
              K * taylorErr d (r.g.stepVarN r.γ (r.k₀ + m)) r.x)}, ?_, ?_⟩
  · -- the measure of the exceptional set
    have hN : μ.real {ω | ¬ ∀ m, c m ω = μ[D m | gridPast (r.k₀ + m)] ω ∧
        (i0 ≤ m → frozenActive r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ m ω →
          |μ[D m | gridPast (r.k₀ + m)] ω - r.g.stepVarN r.γ (r.k₀ + m) / 2 *
            laplacianAt (F (θ ω) (r.k₀ + m + 1)) (Zs m ω)| ≤
              K * taylorErr d (r.g.stepVarN r.γ (r.k₀ + m)) r.x)} = 0 := by
      rw [measureReal_def, ae_iff.1 hAE]
      rfl
    have hAbad : μ.real (Aev ∩ {ω | ∃ j ≤ n + 1, rA ≤ |Y j ω|}) ≤ 2 * Real.exp (-rA ^ 2 /
        (2 * (2 * K ^ 2 * r.x ^ 4 * r.γ ^ 2 * δ + 2 * η ^ 2))) * μ.real Aev := by
      refine hazuma.trans (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_two
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    have hsub : Aev ∩ ({ω | ∃ t < (1 : ℕ), ∃ k, u t ≤ k ∧ k ≤ u (t + 1) ∧
        rr ≤ |∑ j ∈ Finset.Ico (u t) k, boxInd r.x (drawAt ω j) *
          Real.sqrt (r.g.stepVarN r.γ j) * ∑ y, a j ω y * drawAt ω j y|} ∪
        {ω | ∃ j ≤ n + 1, rA ≤ |Y j ω|} ∪
        {ω | ¬ ∀ m, c m ω = μ[D m | gridPast (r.k₀ + m)] ω ∧
          (i0 ≤ m → frozenActive r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ m ω →
            |μ[D m | gridPast (r.k₀ + m)] ω - r.g.stepVarN r.γ (r.k₀ + m) / 2 *
              laplacianAt (F (θ ω) (r.k₀ + m + 1)) (Zs m ω)| ≤
                K * taylorErr d (r.g.stepVarN r.γ (r.k₀ + m)) r.x)}) ⊆
        (Aev ∩ {ω | ∃ t < (1 : ℕ), ∃ k, u t ≤ k ∧ k ≤ u (t + 1) ∧
          rr ≤ |∑ j ∈ Finset.Ico (u t) k, boxInd r.x (drawAt ω j) *
            Real.sqrt (r.g.stepVarN r.γ j) * ∑ y, a j ω y * drawAt ω j y|} ∪
          Aev ∩ {ω | ∃ j ≤ n + 1, rA ≤ |Y j ω|}) ∪
        {ω | ¬ ∀ m, c m ω = μ[D m | gridPast (r.k₀ + m)] ω ∧
          (i0 ≤ m → frozenActive r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ m ω →
            |μ[D m | gridPast (r.k₀ + m)] ω - r.g.stepVarN r.γ (r.k₀ + m) / 2 *
              laplacianAt (F (θ ω) (r.k₀ + m + 1)) (Zs m ω)| ≤
                K * taylorErr d (r.g.stepVarN r.γ (r.k₀ + m)) r.x)} := by
      rintro ω ⟨hωA, (h | h) | h⟩
      · exact Or.inl (Or.inl ⟨hωA, h⟩)
      · exact Or.inl (Or.inr ⟨hωA, h⟩)
      · exact Or.inr h
    calc μ.real _ ≤ μ.real _ := measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ μ.real (Aev ∩ {ω | ∃ t < (1 : ℕ), ∃ k, u t ≤ k ∧ k ≤ u (t + 1) ∧
            rr ≤ |∑ j ∈ Finset.Ico (u t) k, boxInd r.x (drawAt ω j) *
              Real.sqrt (r.g.stepVarN r.γ j) * ∑ y, a j ω y * drawAt ω j y|}) +
            μ.real (Aev ∩ {ω | ∃ j ≤ n + 1, rA ≤ |Y j ω|}) + 0 := by
          rw [← hN]
          exact (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)
      _ ≤ _ := by
          rw [add_zero, add_mul]
          refine add_le_add (hunit.trans_eq ?_) hAbad
          push_cast
          ring
  · -- the pathwise decomposition outside the exceptional set
    intro ω hω
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hω
    obtain ⟨⟨h1, h2⟩, h3e⟩ := hω
    push Not at h3e
    refine ⟨fun k => ∑ t ∈ Finset.Ico i0 k, (Lin' t ω + ((D t ω - Lin t ω) - c t ω)), by simp,
      fun k hk hkn hkT => ?_, fun m him halive => ?_⟩
    · -- the bound on the window
      have hkuN : r.k₀ + k ≤ uN := by rw [huN]; exact Nat.le_findGreatest hkn hkT
      have hL : |∑ t ∈ Finset.Ico i0 k, Lin' t ω| < rr := by
        have e : ∑ t ∈ Finset.Ico i0 k, Lin' t ω = ∑ j ∈ Finset.Ico (u 0) (r.k₀ + k),
            boxInd r.x (drawAt ω j) * Real.sqrt (r.g.stepVarN r.γ j) *
              ∑ y, a j ω y * drawAt ω j y := by
          rw [hu0, add_comm r.k₀ i0, add_comm r.k₀ k, ← Finset.sum_Ico_add (fun j =>
            boxInd r.x (drawAt ω j) * Real.sqrt (r.g.stepVarN r.γ j) *
              ∑ y, a j ω y * drawAt ω j y) i0 k r.k₀]
          refine Finset.sum_congr rfl fun m hm => ?_
          have hm' := (Finset.mem_Ico.1 hm).1
          rw [hLin', ha]
          simp only [show r.k₀ + i0 ≤ r.k₀ + m by omega, ite_true, Nat.add_sub_cancel_left]
        rw [e]
        exact not_le.1 fun h => h1 ⟨0, Nat.zero_lt_one, r.k₀ + k, by rw [hu0]; omega,
          by rw [hu1]; exact hkuN, h⟩
      have hYk : |∑ t ∈ Finset.Ico i0 k, ((D t ω - Lin t ω) - c t ω)| < rA := by
        have e : ∑ t ∈ Finset.Ico i0 k, ((D t ω - Lin t ω) - c t ω) = Y (k - i0) ω := by
          rw [hY, Finset.sum_Ico_eq_sum_range]
        rw [e]
        exact not_le.1 fun h => h2 ⟨k - i0, by omega, h⟩
      dsimp only
      rw [Finset.sum_add_distrib]
      exact (abs_add_le _ _).trans_lt (add_lt_add hL hYk)
    · have hpath := sbk_alive r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ ω (m + 1) halive m
        (Nat.lt_succ_self m)
      obtain ⟨hc1, hc2⟩ := h3e m
      have hcm := hc2 him hpath.1
      rw [← hc1] at hcm
      have hZj : ∀ m, (r.st ω m).2 = Zs m ω := fun m => by rw [hZs]
      have eM : (∑ t ∈ Finset.Ico i0 (m + 1), (Lin' t ω + ((D t ω - Lin t ω) - c t ω))) -
          ∑ t ∈ Finset.Ico i0 m, (Lin' t ω + ((D t ω - Lin t ω) - c t ω)) =
          Lin' m ω + ((D m ω - Lin m ω) - c m ω) := by
        rw [Finset.sum_Ico_succ_top him, add_sub_cancel_left]
      have eD : D m ω = F (θ ω) (r.k₀ + m + 1) (Zs (m + 1) ω) -
          F (θ ω) (r.k₀ + m + 1) (Zs m ω) := by
        rw [hD]; simp only [him, ite_true]
      dsimp only
      rw [eM]
      simp only [hZj]
      rw [eD]
      have ekey : ∀ X0 X1 X2 Q Li Li' cc E : ℝ, X1 - X0 - (Li' + (X1 - X2 - Li - cc)) -
          (X2 - X0 + E) = (Li - Li') + (cc - E) := fun _ _ _ _ _ _ _ _ => by ring
      rw [ekey _ _ _ 0]
      refine ⟨(abs_add_le _ _).trans ?_, fun hZG1 hg => ?_⟩
      · linarith [hcm, hLin'le m ω]
      · have hb := hAB m ω hpath.1 hpath.2 hZG1 hg
        have e0 : Lin m ω - Lin' m ω = 0 := by
          rw [hLin', hLin]; simp only [hA', hb, ite_true, sub_self]
        rw [e0, zero_add]
        exact hcm

end Label

/-! ## The caps along the run: the drift identity and the leftover sum -/

section Shared

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- `K² δ = N^{-36}` for `K = N^A`, `δ = N^{-(2A+36)}`. -/
private theorem sbk_Kδ {N A : ℝ} (hN : 0 < N) :
    (N ^ A) ^ 2 * N ^ (-(2 * A + 36)) = 1 / N ^ 36 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le, ← Real.rpow_add hN,
    show A * ((2 : ℕ) : ℝ) + -(2 * A + 36) = -((36 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_neg hN.le, Real.rpow_natCast, one_div]

/-- `taylorErr(d, v, x) ≥ 0`. -/
private theorem sbk_taylor_nonneg (d : ℕ) {v x : ℝ} (hv : 0 ≤ v) (hx : 0 ≤ x) :
    0 ≤ taylorErr d v x := by
  unfold taylorErr gaussTail
  have h1 := Real.rpow_nonneg hv (3 / 2)
  have h2 := Real.rpow_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ _) (3 / 2)
  positivity

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The caps of a functional along the run give the one-step drift identity
`F_{k+1} − F_k + (v_k/2)ΔF_{k+1} = Δ_k(∂_sF + (β_k/2)ΔF_k) + O(3dKΔ_k²)` on the guard. -/
private theorem sbk_cap_drift (r : Run l n Ωs) (hγ : 0 < r.γ) (hγ1 : r.γ ≤ 1) (hx : 0 ≤ r.x)
    {Ng AF : ℝ} (hK : 0 ≤ Ng ^ AF)
    {F' : Matrix (Site l) (Site l) ℂ → ℝ → (Site l → ℝ) → ℝ} (hF : r.DerivCap Ng AF F')
    (hΔ : ∀ k, gridTime r.g (k + 1) - gridTime r.g k ≤ 1 / 2)
    (ω : GridSpace (Site l) n Ωs) (k : ℕ) (Z : Site l → ℝ) (hZ : Z ∈ r.guard ω k) :
    |F' (r.H0 ω) (gridTime r.g (k + 1)) Z - F' (r.H0 ω) (gridTime r.g k) Z +
        r.g.stepVarN r.γ k / 2 * laplacianAt (F' (r.H0 ω) (gridTime r.g (k + 1))) Z -
        (gridTime r.g (k + 1) - gridTime r.g k) *
          (deriv (fun s => F' (r.H0 ω) s Z) (gridTime r.g k) +
            remVar r.γ (gridTime r.g k) / 2 * laplacianAt (F' (r.H0 ω) (gridTime r.g k)) Z)| ≤
      3 * Fintype.card (Site l) * Ng ^ AF * (gridTime r.g (k + 1) - gridTime r.g k) ^ 2 := by
  obtain ⟨hball, htime, hlap⟩ := hF ω k Z hZ
  have hcap2 := (hball Z (Metric.mem_closedBall_self (mul_nonneg (Real.sqrt_nonneg _) hx))).2 2
    (by simp)
  have hL1 : |laplacianAt (F' (r.H0 ω) (gridTime r.g (k + 1))) Z| ≤
      Fintype.card (Site l) * Ng ^ AF :=
    (sbk_lap_le _ Z).trans (mul_le_mul_of_nonneg_left hcap2 (Nat.cast_nonneg _))
  have hΔ0 : 0 ≤ gridTime r.g (k + 1) - gridTime r.g k :=
    sub_nonneg.2 (sbk_time_mono r.g (Nat.le_succ k))
  have hv := sbk_stepVar_le r.g hγ.le k
  exact sbk_drift_id (by exact_mod_cast Fintype.card_pos) hK hΔ0 (hΔ k) hv.1
    (hv.2.trans (mul_le_of_le_one_left hΔ0 hγ1)) (sbk_vβ r.g hγ hγ1 k (by linarith [hΔ k]))
    htime hlap hL1

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The leftover terms of the one-step bounds on a block of the run, with the last step paying
`√v K x`, are at most `8/N³`. -/
private theorem sbk_errsum (r : Run l n Ωs) {N A : ℝ} (hN : 4 ≤ N) (hA : 0 ≤ A)
    (hγ : 0 < r.γ) (hγ1 : r.γ ≤ 1) (hdN : ((Fintype.card (Site l) : ℕ) : ℝ) ≤ N)
    (hx : 1 ≤ r.x) (hxN : r.x ^ 2 ≤ N)
    (hcap : truncCap (Fintype.card (Site l)) n N (A + 4) ≤ r.x)
    (hmesh : r.g.mesh ≤ N ^ (-(2 * A + 10))) (hhor : gridTime r.g n ≤ pVol l) (i0 j' : ℕ)
    (hj : r.k₀ + j' ≤ n) :
    ∑ m ∈ Finset.Ico i0 j', (N ^ A * taylorErr (Fintype.card (Site l))
        (r.g.stepVarN r.γ (r.k₀ + m)) r.x + 3 * Fintype.card (Site l) * N ^ A *
          (gridTime r.g (r.k₀ + m + 1) - gridTime r.g (r.k₀ + m)) ^ 2 +
        (if m = j' - 1 then Real.sqrt (r.g.stepVarN r.γ (r.k₀ + m)) * N ^ A * r.x else 0)) ≤
      8 / N ^ 3 := by
  have hk₀ : r.k₀ ≤ n := by omega
  have hT : gridTime r.g n - gridTime r.g r.k₀ ≤ 1 + Real.log (Fintype.card (Site l)) := by
    have h0 := sbk_time_nonneg r.g r.k₀
    have e : Real.log ((Fintype.card (Site l) : ℕ) : ℝ) = Real.log ((l : ℝ) ^ 2) := by
      rw [sbk_card]
    rw [e]
    unfold pVol at hhor
    linarith
  have herr := sbk_err r.g hN hA hγ hγ1 (by exact_mod_cast Fintype.card_pos) hdN hx hxN hcap
    hmesh hT hk₀
  have hK0 : 0 ≤ N ^ A := Real.rpow_nonneg (by linarith) _
  have hx0 : 0 ≤ r.x := by linarith
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  have h1 : ∑ m ∈ Finset.Ico i0 j', (N ^ A * taylorErr (Fintype.card (Site l))
        (r.g.stepVarN r.γ (r.k₀ + m)) r.x + 3 * Fintype.card (Site l) * N ^ A *
          (gridTime r.g (r.k₀ + m + 1) - gridTime r.g (r.k₀ + m)) ^ 2) ≤
      ∑ k ∈ Finset.Ico r.k₀ n, (N ^ A * taylorErr (Fintype.card (Site l))
        (r.g.stepVarN r.γ k) r.x + 3 * Fintype.card (Site l) * N ^ A *
          (gridTime r.g (k + 1) - gridTime r.g k) ^ 2) := by
    rw [show ∑ m ∈ Finset.Ico i0 j', (N ^ A * taylorErr (Fintype.card (Site l))
        (r.g.stepVarN r.γ (r.k₀ + m)) r.x + 3 * Fintype.card (Site l) * N ^ A *
          (gridTime r.g (r.k₀ + m + 1) - gridTime r.g (r.k₀ + m)) ^ 2) =
        ∑ k ∈ Finset.Ico (i0 + r.k₀) (j' + r.k₀), (N ^ A * taylorErr (Fintype.card (Site l))
        (r.g.stepVarN r.γ k) r.x + 3 * Fintype.card (Site l) * N ^ A *
          (gridTime r.g (k + 1) - gridTime r.g k) ^ 2) from
      (Finset.sum_Ico_add (fun k => N ^ A * taylorErr (Fintype.card (Site l))
        (r.g.stepVarN r.γ k) r.x + 3 * Fintype.card (Site l) * N ^ A *
          (gridTime r.g (k + 1) - gridTime r.g k) ^ 2) i0 j' r.k₀)]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun k _ _ => ?_
    · have := Finset.mem_Ico.1 hk
      exact Finset.mem_Ico.2 ⟨by omega, by omega⟩
    · exact add_nonneg (mul_nonneg hK0 (sbk_taylor_nonneg _ (sbk_stepVar_le r.g hγ.le k).1 hx0))
        (mul_nonneg (by positivity) (sq_nonneg _))
  have h2 : (if j' - 1 ∈ Finset.Ico i0 j' then
      Real.sqrt (r.g.stepVarN r.γ (r.k₀ + (j' - 1))) * N ^ A * r.x else 0) ≤
      Real.sqrt (r.γ * N ^ (-(2 * A + 10))) * N ^ A * r.x := by
    have h0 : 0 ≤ Real.sqrt (r.γ * N ^ (-(2 * A + 10))) * N ^ A * r.x := by positivity
    split_ifs
    · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) hK0)
        hx0
      exact (sbk_stepVar_le r.g hγ.le _).2.trans (mul_le_mul_of_nonneg_left
        ((sbk_step_le_mesh r.g _).trans hmesh) hγ.le)
    · exact h0
  linarith

end Shared

/-! ## The one-step inequalities of the two tests -/

section Steps

/-- One step of the block test: the label decomposition, the drift identity and the damped drift
give `Y₁ − Y₀ ≤ ΔM + Δ(−aY₀ + aH/8) + e`. -/
private theorem sbk_block_step {Y0 Y1 dM F0 F1 L1 v Δ Dt β L0 a H E1 E2 e : ℝ}
    (h1 : |Y1 - F0 - dM - (F1 - F0 + v / 2 * L1)| ≤ E1)
    (h2 : |F1 - F0 + v / 2 * L1 - Δ * (Dt + β / 2 * L0)| ≤ E2)
    (h3 : Dt + β / 2 * L0 ≤ -a * Y0 + a * H / 8) (hY : F0 = Y0) (hΔ : 0 ≤ Δ)
    (hE : E1 + E2 ≤ e) : Y1 - Y0 ≤ dM + Δ * (-a * Y0 + a * H / 8) + e := by
  subst hY
  have h1' := (le_abs_self _).trans h1
  have h2' := (le_abs_self _).trans h2
  have h3' := mul_le_mul_of_nonneg_left h3 hΔ
  linarith

/-- One step of the oscillation test: `|Y₁ − Y₀ − ΔM| ≤ ΔC + e` from the label decomposition, the
drift identity and `|∂_sF + (β/2)ΔF| ≤ C`. -/
private theorem sbk_osc_step {Y0 Y1 dM F1 L1 v Δ Dt β L0 C E1 E2 e : ℝ}
    (h1 : |Y1 - Y0 - dM - (F1 - Y0 + v / 2 * L1)| ≤ E1)
    (h2 : |F1 - Y0 + v / 2 * L1 - Δ * (Dt + β / 2 * L0)| ≤ E2)
    (h3 : |Dt + β / 2 * L0| ≤ C) (hΔ : 0 ≤ Δ) (hE : E1 + E2 ≤ e) :
    |Y1 - Y0 - dM| ≤ Δ * C + e := by
  have h3' : |Δ * (Dt + β / 2 * L0)| ≤ Δ * C := by
    rw [abs_mul, abs_of_nonneg hΔ]; exact mul_le_mul_of_nonneg_left h3 hΔ
  have e' : Y1 - Y0 - dM = (Y1 - Y0 - dM - (F1 - Y0 + v / 2 * L1)) +
      (F1 - Y0 + v / 2 * L1 - Δ * (Dt + β / 2 * L0)) + Δ * (Dt + β / 2 * L0) := by ring
  rw [e']
  refine (abs_add_le _ _).trans ?_
  have := (abs_add_le (Y1 - Y0 - dM - (F1 - Y0 + v / 2 * L1))
    (F1 - Y0 + v / 2 * L1 - Δ * (Dt + β / 2 * L0)))
  linarith

/-- The oscillation test along one path: increments within `(t_{m+1} − t_m)C + e_m` of those of
`M`, with `M_{i₀} = 0` and `|M_{j'}| < B`, give
`|X_{j'} − X_{i₀}| < B + C(t_{j'} − t_{i₀}) + ∑ e`. -/
private theorem sbk_osc_path (X M tt e : ℕ → ℝ) (i0 j' : ℕ) (hij : i0 ≤ j') (C B : ℝ)
    (hstep : ∀ m, i0 ≤ m → m < j' →
      |X (m + 1) - X m - (M (m + 1) - M m)| ≤ (tt (m + 1) - tt m) * C + e m)
    (hM0 : M i0 = 0) (hMj : |M j'| < B) :
    |X j' - X i0| < B + C * (tt j' - tt i0) + ∑ m ∈ Finset.Ico i0 j', e m := by
  have h1 : X j' - X i0 - M j' =
      ∑ m ∈ Finset.Ico i0 j', (X (m + 1) - X m - (M (m + 1) - M m)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_Ico_sub X hij, Finset.sum_Ico_sub M hij, hM0]
    ring
  have h2 : |X j' - X i0 - M j'| ≤ C * (tt j' - tt i0) + ∑ m ∈ Finset.Ico i0 j', e m := by
    rw [h1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun m hm =>
      hstep m (Finset.mem_Ico.1 hm).1 (Finset.mem_Ico.1 hm).2).trans (le_of_eq ?_))
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_Ico_sub tt hij, mul_comm]
  have h3 := abs_add_le (M j') (X j' - X i0 - M j')
  rw [show M j' + (X j' - X i0 - M j') = X j' - X i0 by ring] at h3
  linarith

end Steps

/-! ## The proofs of the block test and of the oscillation test -/

section Proofs

set_option maxHeartbeats 1000000 in
-- the proof of the block test runs in one long context
/-- The block test of §9.1.10 (the statement of `flow_srcBlock`). -/
private theorem sbk_srcBlock (Amax CH ε D : ℝ) (_hA : 0 < Amax) (hCH : 0 < CH) (hε : 0 < ε)
    (_hD : 0 < D) :
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ, ∀ (l : ℕ) [NeZero l] (n : ℕ)
      (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k))
      [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs) (Ng H Cκ sr : ℝ) (φ : Site l → ℝ)
      (j : ℕ) (rev : Bool) (k : Fin 6) (σ : GridSpace (Site l) n Ωs → ℕ) (kb : ℕ)
      (A : Set (GridSpace (Site l) n Ωs)) {dim : ℕ}
      (fr : GridSpace (Site l) n Ωs → Fin dim → Site l → ℂ)
      (g : (Fin dim → Site l → ℂ) × Matrix (Site l) (Site l) ℂ → (Site l → ℂ) × (Site l → ℂ))
      (θ : GridSpace (Site l) n Ωs → (Site l → ℂ) × (Site l → ℂ)),
      GridSizes l r.γ r.g Ng r.x N0 AF D → gridTime r.g n ≤ pVol l → r.BaseOK →
      Measurable[gridPast r.k₀] r.z₀ → r.IsStop σ → r.AliveBefore σ → r.k₀ ≤ kb →
      MeasurableSet[gridPast kb] A →
      Measurable[gridPast kb] fr → Measurable g →
      (∀ ω, θ ω = g (fr ω, gPr (r.dat ω (kb - r.k₀)))) → 1 ≤ H →
      (∀ η ξ : Site l → ℂ, r.DerivCap Ng AF fun H0 s Z =>
        srcVar (stateData' H0 r.E r.γ (Z, s)) (kappaReg Cκ sr s) φ j rev η ξ k) →
      (∀ ω j', j' < σ ω → kb ≤ r.k₀ + j' → r.t j' < gridTime r.g kb + 1 →
        (θ ω).1 ≠ 0 → (θ ω).2 ≠ 0 →
        ∃ a : ℝ, 1 / 5 ≤ a ∧ a ≤ Amax ∧
          (gen r.γ (fun p => ((srcVar (stateData' (r.H0 ω) r.E r.γ p) (kappaReg Cκ sr p.2) φ j
              rev (θ ω).1 (θ ω).2 k : ℝ) : ℂ)) ((r.st ω j').2, r.t j')).re ≤
            -a * srcVar (r.dat ω j') (kappaReg Cκ sr (r.t j')) φ j rev (θ ω).1 (θ ω).2 k +
              a * H / 8 ∧
          ∑ x, ‖noiseCoef r.γ (fun p => ((srcVar (stateData' (r.H0 ω) r.E r.γ p)
              (kappaReg Cκ sr p.2) φ j rev (θ ω).1 (θ ω).2 k : ℝ) : ℂ))
              ((r.st ω j').2, r.t j') x‖ ^ 2 ≤ CH * r.γ) →
      gridMeasure P (A ∩ {ω | (θ ω).1 ≠ 0 ∧ (θ ω).2 ≠ 0 ∧
          srcVar (r.dat ω (kb - r.k₀)) (kappaReg Cκ sr (gridTime r.g kb)) φ j rev (θ ω).1
            (θ ω).2 k ≤ H / 2 ∧
          ∃ j' ≤ σ ω, kb ≤ r.k₀ + j' ∧ r.t j' ≤ gridTime r.g kb + 1 ∧ (r.st ω j').1 = true ∧
            H / 8 + 3 * H / 8 * Real.exp (-(r.t j' - gridTime r.g kb) / 5) + 3 * ε * H <
              srcVar (r.dat ω j') (kappaReg Cκ sr (r.t j')) φ j rev (θ ω).1 (θ ω).2 k}) ≤
        ENNReal.ofReal (2 * Real.exp (-(ε ^ 2 / (4 * CH)) / r.γ)) * gridMeasure P A := by
  refine ⟨0, fun AF hAF => ⟨max 4 (max Amax (max (14 + 280 / CH) (max (1600 / CH)
    (max (12800 / ε ^ 2) (20 / ε))))), ?_⟩⟩
  intro l _ n Ωs _ P _ r Ng H Cκ sr φ j rev k σ kb A dim fr g θ hsz hhor hbase hz hσ hal hkb
    hAm hfr hg hθ hH hcap hdrift
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  obtain ⟨hγ, hγ1, hγl, hN0, hlN, hmesh, hx, hcapx, hxN⟩ := hsz
  obtain ⟨hN4, hNA, hNC1, hNC2, hNε1, hNε2⟩ : 4 ≤ Ng ∧ Amax ≤ Ng ∧ 14 + 280 / CH ≤ Ng ∧
      1600 / CH ≤ Ng ∧ 12800 / ε ^ 2 ≤ Ng ∧ 20 / ε ≤ Ng := by
    simpa only [max_le_iff] using hN0
  -- the block starts after the last node: the event is empty
  by_cases hkbn : kb ≤ n
  swap
  · refine le_trans (measure_mono (t := ∅) ?_) (by simp)
    rintro ω ⟨-, -, -, -, j', hj', hkbj, -⟩
    exact hkbn (by have := hσ.2 ω; omega)
  -- the sizes
  have hNpos : 0 < Ng := by linarith
  have hN1 : 1 ≤ Ng := by linarith
  have hdN : ((Fintype.card (Site l) : ℕ) : ℝ) ≤ Ng := by rw [sbk_card]; exact hlN
  have hγN : 1 / r.γ ≤ Ng := hγl.trans hlN
  have hK1 : 1 ≤ Ng ^ AF := Real.one_le_rpow hN1 hAF
  have hK0 : 0 ≤ Ng ^ AF := by linarith
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = Ng ^ (-(2 * AF + 36)) := ⟨_, rfl⟩
  have hKδ : (Ng ^ AF) ^ 2 * δ = 1 / Ng ^ 36 := by rw [hδdef]; exact sbk_Kδ hNpos
  have hδ0 : 0 ≤ δ := by rw [hδdef]; exact Real.rpow_nonneg hNpos.le _
  have hδN : δ ≤ 1 / Ng ^ 36 := by
    rw [← hKδ]; exact le_mul_of_one_le_left hδ0 (one_le_pow₀ hK1)
  have hN36 : 1 / Ng ^ 36 ≤ 1 / Ng :=
    one_div_le_one_div_of_le hNpos (le_self_pow₀ hN1 (by norm_num))
  have hδ1N : δ ≤ 1 / Ng := hδN.trans hN36
  have hN14 : 1 / Ng ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hN4
  have hδ1 : δ ≤ 1 := by linarith
  have hmeshδ : r.g.mesh ≤ δ := by rw [hδdef]; exact hmesh
  have hmesh10 : r.g.mesh ≤ Ng ^ (-(2 * AF + 10)) :=
    hmesh.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
  have hcap4 : truncCap (Fintype.card (Site l)) n Ng (AF + 4) ≤ r.x :=
    (sbk_truncCap_mono _ _ hN1 (le_max_right _ _)).trans hcapx
  have hΔδ : ∀ k', gridTime r.g (k' + 1) - gridTime r.g k' ≤ δ := fun k' =>
    (sbk_step_le_mesh r.g k').trans hmeshδ
  have hΔh : ∀ k', gridTime r.g (k' + 1) - gridTime r.g k' ≤ 1 / 2 := fun k' => by
    linarith [hΔδ k']
  have hx0 : 0 ≤ r.x := by linarith
  -- the reset index
  obtain ⟨i0, hi0⟩ : ∃ i0, i0 = kb - r.k₀ := ⟨_, rfl⟩
  have hki : r.k₀ + i0 = kb := by omega
  have hti0 : r.t i0 = gridTime r.g kb := by rw [← hki]; rfl
  rw [← hi0] at hθ ⊢
  -- the observable: the variable at the base matrix and the directions
  obtain ⟨θ', hθ'def⟩ : ∃ θ' : GridSpace (Site l) n Ωs →
      {H : Matrix (Site l) (Site l) ℂ // RealSym H} × ((Site l → ℂ) × (Site l → ℂ)),
      θ' = fun ω => (⟨r.H0 ω, hbase.2 ω⟩, θ ω) := ⟨_, rfl⟩
  obtain ⟨F, hFdef⟩ : ∃ F : {H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      ((Site l → ℂ) × (Site l → ℂ)) → ℕ → (Site l → ℝ) → ℝ,
      F = fun q k' Z => srcVar (stateData' q.1.1 r.E r.γ (Z, gridTime r.g k'))
        (kappaReg Cκ sr (gridTime r.g k')) φ j rev q.2.1 q.2.2 k := ⟨_, rfl⟩
  have hθm : Measurable[gridPast (r.k₀ + i0)] θ := by
    have e : θ = fun ω => g (fr ω, gPr (r.dat ω i0)) := funext hθ
    rw [e]
    have hfr' : Measurable[gridPast (r.k₀ + i0)] fr := by rw [hki]; exact hfr
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + i0)
    exact hg.comp (hfr'.prodMk (sbk_gPr_meas (sbk_dat_meas r hγ hbase hz i0 i0 le_rfl)))
  have hθ'm : Measurable[gridPast (r.k₀ + i0)] θ' := by
    rw [hθ'def]
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + i0)
    exact (hbase.1.mono (gridPast_mono (by omega)) le_rfl).subtype_mk.prodMk hθm
  have hFm : ∀ k', Measurable fun p : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      ((Site l → ℂ) × (Site l → ℂ))) × (Site l → ℝ) => F p.1 k' p.2 := by
    intro k'
    obtain ⟨-, hroot, hG⟩ := rootField_smooth' (l := l) r.E r.γ hγ
    have hq : Measurable fun p : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
        ((Site l → ℂ) × (Site l → ℂ))) × (Site l → ℝ) => (p.1.1, (p.2, gridTime r.g k')) :=
      measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_const)
    have h1 : Measurable fun _ : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
        ((Site l → ℂ) × (Site l → ℂ))) × (Site l → ℝ) => 1 / r.γ := measurable_const
    have h2 : Measurable fun _ : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
        ((Site l → ℂ) × (Site l → ℂ))) × (Site l → ℝ) => remVar r.γ (gridTime r.g k') :=
      measurable_const
    have h3 := hG.comp hq
    have h4 := hroot.comp hq
    have h3 := hG.comp hq
    have h4 := hroot.comp hq
    have hD : Measurable (fun p : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
          ((Site l → ℂ) × (Site l → ℂ))) × (Site l → ℝ) =>
          (stateData' p.1.1.1 r.E r.γ (p.2, gridTime r.g k')).m) ∧
        Measurable (fun p : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
          ((Site l → ℂ) × (Site l → ℂ))) × (Site l → ℝ) =>
          (stateData' p.1.1.1 r.E r.γ (p.2, gridTime r.g k')).β) ∧
        Measurable (fun p : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
          ((Site l → ℂ) × (Site l → ℂ))) × (Site l → ℝ) =>
          (stateData' p.1.1.1 r.E r.γ (p.2, gridTime r.g k')).G) ∧
        Measurable (fun p : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
          ((Site l → ℂ) × (Site l → ℂ))) × (Site l → ℝ) =>
          (stateData' p.1.1.1 r.E r.γ (p.2, gridTime r.g k')).ν) :=
      ⟨h1, h2, h3, h4⟩
    rw [hFdef]
    exact sbk_srcVar_meas hD measurable_const φ j rev measurable_fst.snd.fst
      measurable_fst.snd.snd k
  have h3 : ∀ ω k', ∀ Z ∈ r.guard ω k',
      ∀ Z' ∈ Metric.closedBall Z (Real.sqrt (r.g.stepVarN r.γ k') * r.x),
        ContDiffAt ℝ 3 (F (θ' ω) (k' + 1)) Z' ∧
          ∀ i ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ i (F (θ' ω) (k' + 1)) Z'‖ ≤ Ng ^ AF := by
    intro ω k' Z hZ Z' hZ'
    rw [hFdef, hθ'def]
    exact (hcap (θ ω).1 (θ ω).2 ω k' Z hZ).1 Z' hZ'
  -- the variance budget of the linear part
  have hγ2 : r.γ ^ 2 ≤ r.γ := pow_le_of_le_one hγ.le hγ1 two_ne_zero
  have hσsq : Real.sqrt (9 / 8 * CH * r.γ) ^ 2 = 9 / 8 * CH * r.γ :=
    Real.sq_sqrt (by positivity)
  have hquad : (Fintype.card (Site l) : ℝ) * (Ng ^ AF) ^ 2 * r.x ^ 2 * r.γ ^ 2 * δ ≤
      r.γ / Ng := by
    have e : (Fintype.card (Site l) : ℝ) * (Ng ^ AF) ^ 2 * r.x ^ 2 * r.γ ^ 2 * δ =
        (Fintype.card (Site l) : ℝ) * r.x ^ 2 * r.γ ^ 2 / Ng ^ 36 := by
      rw [div_eq_mul_one_div, ← hKδ]; ring
    rw [e, div_le_div_iff₀ (by positivity) hNpos]
    have h1 : (Fintype.card (Site l) : ℝ) * r.x ^ 2 ≤ Ng * Ng :=
      mul_le_mul hdN hxN (by positivity) hNpos.le
    have h2 : Ng * Ng * Ng ≤ Ng ^ 36 := by
      rw [show Ng * Ng * Ng = Ng ^ 3 by ring]
      exact pow_le_pow_right₀ hN1 (by norm_num)
    have h3' : (Fintype.card (Site l) : ℝ) * r.x ^ 2 * r.γ ^ 2 ≤ Ng * Ng * r.γ :=
      mul_le_mul h1 hγ2 (by positivity) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left h2 hγ.le]
  have hσ2 : 21 / 20 * (1 + δ) * (CH * r.γ) * 1 +
      21 * (Fintype.card (Site l) : ℝ) * (Ng ^ AF) ^ 2 * r.x ^ 2 * r.γ ^ 2 * δ ≤
        Real.sqrt (9 / 8 * CH * r.γ) ^ 2 := by
    rw [hσsq]
    have hc : 21 / 20 * CH + 21 ≤ 3 / 40 * CH * Ng := by
      have := mul_le_mul_of_nonneg_left hNC1 (show 0 ≤ 3 / 40 * CH by positivity)
      rw [mul_add, show 3 / 40 * CH * (280 / CH) = 21 by field_simp; ring] at this
      linarith
    have hc' : (21 / 20 * CH + 21) * r.γ / Ng ≤ 3 / 40 * CH * r.γ := by
      rw [div_le_iff₀ hNpos]; nlinarith
    have hδCH : δ * (CH * r.γ) ≤ CH * r.γ / Ng := by
      rw [div_eq_mul_one_div, mul_comm (CH * r.γ)]
      exact mul_le_mul_of_nonneg_right hδ1N (by positivity)
    have e : (21 / 20 * CH + 21) * r.γ / Ng = 21 / 20 * (CH * r.γ / Ng) + 21 * (r.γ / Ng) := by
      ring
    nlinarith [hquad]
  -- the labels
  obtain ⟨S, hS, hgood⟩ := sbk_label P r hγ hbase hz hx i0 (by omega) θ' hθ'm F hFm
    (K := Ng ^ AF) (δ := δ) (Bg := CH * r.γ) (rr := 6 / 5 * ε * H) (rA := ε / 20)
    (σ := Real.sqrt (9 / 8 * CH * r.γ)) (η := 1 / Ng ^ 17) (T := 1) hK0 hmeshδ hδ1
    (by positivity) (by positivity) (by positivity) (Real.sqrt_pos.2 (by positivity))
    (by positivity) zero_le_one hσ2 A (by rw [hki]; exact hAm) h3
  rw [show -(ε ^ 2 / (4 * CH)) / r.γ = -(ε ^ 2 / (4 * CH) / r.γ) from neg_div _ _]
  refine sbk_prob (gridMeasure P) A _ S ?_ (by simpa only [neg_div] using hS) fun hu =>
    sbk_exp_split hu ?_ ?_
  rotate_left
  · -- the linear exponent
    rw [hσsq]
    have hw : 0 ≤ ε ^ 2 / (CH * r.γ) := by positivity
    have e1 : ε ^ 2 / (4 * CH) / r.γ = ε ^ 2 / (CH * r.γ) / 4 := by
      field_simp
    have e2 : (6 / 5 * ε * H) ^ 2 / (2 * (9 / 8 * CH * r.γ)) =
        16 / 25 * H ^ 2 * (ε ^ 2 / (CH * r.γ)) := by
      field_simp; ring
    rw [e1, e2]
    have hH2 : 1 ≤ H ^ 2 := one_le_pow₀ hH
    have := mul_le_mul_of_nonneg_right hH2 hw
    linarith
  · -- the quadratic exponent
    have hx4 : r.x ^ 4 ≤ Ng ^ 2 := by
      rw [show r.x ^ 4 = (r.x ^ 2) ^ 2 by ring]
      exact pow_le_pow_left₀ (by positivity) hxN 2
    have hγ21 : r.γ ^ 2 ≤ 1 := pow_le_one₀ hγ.le hγ1
    have hq1 : (Ng ^ AF) ^ 2 * r.x ^ 4 * r.γ ^ 2 * δ ≤ 1 / Ng ^ 34 := by
      have e : (Ng ^ AF) ^ 2 * r.x ^ 4 * r.γ ^ 2 * δ = r.x ^ 4 * r.γ ^ 2 / Ng ^ 36 := by
        rw [div_eq_mul_one_div, ← hKδ]; ring
      rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
      have : r.x ^ 4 * r.γ ^ 2 ≤ Ng ^ 2 :=
        (mul_le_of_le_one_right (by positivity) hγ21).trans hx4
      calc r.x ^ 4 * r.γ ^ 2 * Ng ^ 34 ≤ Ng ^ 2 * Ng ^ 34 :=
            mul_le_mul_of_nonneg_right this (by positivity)
        _ = 1 * Ng ^ 36 := by ring
    have hq2 : (1 / Ng ^ 17) ^ 2 = 1 / Ng ^ 34 := by
      rw [div_pow, one_pow, ← pow_mul]
    have hden : 2 * (2 * (Ng ^ AF) ^ 2 * r.x ^ 4 * r.γ ^ 2 * δ + 2 * (1 / Ng ^ 17) ^ 2) ≤
        8 / Ng ^ 34 := by
      rw [hq2, show 8 / Ng ^ 34 = 4 * (1 / Ng ^ 34) + 4 * (1 / Ng ^ 34) by ring]
      linarith [hq1]
    have hden0 : 0 < 2 * (2 * (Ng ^ AF) ^ 2 * r.x ^ 4 * r.γ ^ 2 * δ + 2 * (1 / Ng ^ 17) ^ 2) := by
      positivity
    have hb : ε ^ 2 * Ng ^ 34 / 3200 ≤ (ε / 20) ^ 2 /
        (2 * (2 * (Ng ^ AF) ^ 2 * r.x ^ 4 * r.γ ^ 2 * δ + 2 * (1 / Ng ^ 17) ^ 2)) := by
      rw [le_div_iff₀ hden0]
      calc ε ^ 2 * Ng ^ 34 / 3200 *
            (2 * (2 * (Ng ^ AF) ^ 2 * r.x ^ 4 * r.γ ^ 2 * δ + 2 * (1 / Ng ^ 17) ^ 2)) ≤
            ε ^ 2 * Ng ^ 34 / 3200 * (8 / Ng ^ 34) :=
          mul_le_mul_of_nonneg_left hden (by positivity)
        _ = (ε / 20) ^ 2 := by field_simp; ring
    have hu : ε ^ 2 / (4 * CH) / r.γ ≤ ε ^ 2 / (4 * CH) * Ng := by
      rw [div_eq_mul_one_div (ε ^ 2 / (4 * CH)) r.γ]
      exact mul_le_mul_of_nonneg_left hγN (by positivity)
    have hN3 : Ng ≤ Ng ^ 3 := le_self_pow₀ hN1 (by norm_num)
    have hN34 : Ng ^ 3 ≤ Ng ^ 34 := pow_le_pow_right₀ hN1 (by norm_num)
    have hNN : Ng ≤ Ng ^ 2 := le_self_pow₀ hN1 (by norm_num)
    have hi : ε ^ 2 / (4 * CH) * Ng ≤ ε ^ 2 * Ng ^ 3 / 6400 := by
      have h1 : 1600 / CH ≤ Ng ^ 2 := hNC2.trans hNN
      have h2 : 1600 ≤ Ng ^ 2 * CH := by rwa [div_le_iff₀ hCH] at h1
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4 * ε ^ 2 * Ng by positivity)]
    have hii : 2 ≤ ε ^ 2 * Ng ^ 3 / 6400 := by
      have h1 : 12800 / ε ^ 2 ≤ Ng ^ 3 := hNε1.trans hN3
      rw [div_le_iff₀ (by positivity)] at h1
      linarith
    have hiii : ε ^ 2 * Ng ^ 3 / 6400 + ε ^ 2 * Ng ^ 3 / 6400 ≤ ε ^ 2 * Ng ^ 34 / 3200 := by
      have := mul_le_mul_of_nonneg_left hN34 (sq_nonneg ε)
      linarith
    linarith
  · -- the pathwise bound on the event outside the exceptional set
    rintro ω ⟨hωA, hθ1, hθ2, hX0, j', hj'σ, hkbj, htj, halive, hgt⟩
    refine ⟨hωA, ?_⟩
    by_contra hωS
    obtain ⟨M, hM0, hMwin, hMstep⟩ := hgood ω hωS
    subst hFdef hθ'def
    have hn : r.k₀ + j' ≤ n := by have := hσ.2 ω; omega
    have hij : i0 ≤ j' := by omega
    have hstep : ∀ m, i0 ≤ m → m < j' → ∃ a : ℝ, 1 / 5 ≤ a ∧
        a * (gridTime r.g (r.k₀ + (m + 1)) - gridTime r.g (r.k₀ + m)) ≤ 1 ∧
        srcVar (r.dat ω (m + 1)) (kappaReg Cκ sr (r.t (m + 1))) φ j rev (θ ω).1 (θ ω).2 k -
            srcVar (r.dat ω m) (kappaReg Cκ sr (r.t m)) φ j rev (θ ω).1 (θ ω).2 k ≤
          (M (m + 1) - M m) + (gridTime r.g (r.k₀ + (m + 1)) - gridTime r.g (r.k₀ + m)) *
            (-a * srcVar (r.dat ω m) (kappaReg Cκ sr (r.t m)) φ j rev (θ ω).1 (θ ω).2 k +
              a * H / 8) +
          (Ng ^ AF * taylorErr (Fintype.card (Site l)) (r.g.stepVarN r.γ (r.k₀ + m)) r.x +
            3 * Fintype.card (Site l) * Ng ^ AF *
              (gridTime r.g (r.k₀ + m + 1) - gridTime r.g (r.k₀ + m)) ^ 2 +
            (if m = j' - 1 then Real.sqrt (r.g.stepVarN r.γ (r.k₀ + m)) * Ng ^ AF * r.x
              else 0)) := by
      intro m hm1 hm2
      have hmσ : m < σ ω := by omega
      obtain ⟨-, hG_m⟩ := hal ω m hmσ
      have htm : r.t m < gridTime r.g kb + 1 :=
        lt_of_lt_of_le (sbk_time_lt r.g (by omega : r.k₀ + m < r.k₀ + j') hn) htj
      obtain ⟨a, ha1, ha2, hgen, -⟩ := hdrift ω m hmσ (by omega) htm hθ1 hθ2
      have halive1 : (r.st ω (m + 1)).1 = true := by
        rcases Nat.lt_or_ge (m + 1) j' with h | h
        · exact (hal ω (m + 1) (by omega)).1
        · obtain rfl : m + 1 = j' := by omega
          exact halive
      obtain ⟨hstepG, hstepR⟩ := hMstep m hm1 halive1
      have hdr := sbk_cap_drift r hγ hγ1 hx0 hK0 (hcap (θ ω).1 (θ ω).2) hΔh ω (r.k₀ + m)
        (r.st ω m).2 hG_m
      rw [sbk_gen_re] at hgen
      have hΔ0 : 0 ≤ gridTime r.g (r.k₀ + (m + 1)) - gridTime r.g (r.k₀ + m) :=
        sub_nonneg.2 (sbk_time_mono r.g (by omega))
      refine ⟨a, ha1, ?_, ?_⟩
      · calc a * (gridTime r.g (r.k₀ + (m + 1)) - gridTime r.g (r.k₀ + m)) ≤ Ng * (1 / Ng) :=
            mul_le_mul (ha2.trans hNA) ((hΔδ (r.k₀ + m)).trans hδ1N) hΔ0 hNpos.le
          _ = 1 := by field_simp
      by_cases hmj : m = j' - 1
      · exact sbk_block_step hstepG hdr hgen rfl hΔ0 (by rw [ite_eq_left hmj]; linarith)
      · have hm1j : m + 1 < j' := by omega
        have hZG1 : (r.st ω (m + 1)).2 ∈ r.guard ω (r.k₀ + m + 1) :=
          (hal ω (m + 1) (by omega)).2
        have htm1 : r.t (m + 1) < gridTime r.g kb + 1 :=
          lt_of_lt_of_le (sbk_time_lt r.g (by omega : r.k₀ + (m + 1) < r.k₀ + j') hn) htj
        obtain ⟨-, -, -, -, hnoise⟩ := hdrift ω (m + 1) (by omega) (by omega) htm1 hθ1 hθ2
        rw [Finset.sum_congr rfl fun x _ => sbk_noise_sq r.γ hγ.le (fun p =>
          srcVar (stateData' (r.H0 ω) r.E r.γ p) (kappaReg Cκ sr p.2) φ j rev (θ ω).1 (θ ω).2 k)
            ((r.st ω (m + 1)).2, r.t (m + 1)) x, ← Finset.mul_sum] at hnoise
        have hβ : 0 < remVar r.γ (r.t (m + 1)) := mul_pos hγ (Real.exp_pos _)
        have hgrad := (le_div_iff₀' hβ).2 hnoise
        exact sbk_block_step (hstepR hZG1 hgrad) hdr hgen rfl hΔ0
          (by rw [ite_eq_right hmj]; linarith)
    have hMb : ∀ m, i0 ≤ m → m ≤ j' → |M m| ≤ 6 / 5 * ε * H + ε / 20 := by
      intro m hm1 hm2
      refine (hMwin m hm1 (by omega) ?_).le
      have h1 := sbk_time_mono r.g (show r.k₀ + m ≤ r.k₀ + j' by omega)
      have h2 : r.t j' = gridTime r.g (r.k₀ + j') := rfl
      rw [hki]
      linarith
    have hX0' : srcVar (r.dat ω i0) (kappaReg Cκ sr (r.t i0)) φ j rev (θ ω).1 (θ ω).2 k ≤
        H / 2 := by rw [hti0]; exact hX0
    have he : ∀ m, i0 ≤ m → m < j' → 0 ≤
        Ng ^ AF * taylorErr (Fintype.card (Site l)) (r.g.stepVarN r.γ (r.k₀ + m)) r.x +
          3 * Fintype.card (Site l) * Ng ^ AF *
            (gridTime r.g (r.k₀ + m + 1) - gridTime r.g (r.k₀ + m)) ^ 2 +
          (if m = j' - 1 then Real.sqrt (r.g.stepVarN r.γ (r.k₀ + m)) * Ng ^ AF * r.x
            else 0) := fun m _ _ => by
      refine add_nonneg (add_nonneg (mul_nonneg hK0 (sbk_taylor_nonneg _
        (sbk_stepVar_le r.g hγ.le _).1 hx0)) (by positivity)) ?_
      split_ifs <;> positivity
    have hpath := sbk_block_path
      (fun m => srcVar (r.dat ω m) (kappaReg Cκ sr (r.t m)) φ j rev (θ ω).1 (θ ω).2 k) M
      (fun m => gridTime r.g (r.k₀ + m))
      (fun m => Ng ^ AF * taylorErr (Fintype.card (Site l)) (r.g.stepVarN r.γ (r.k₀ + m)) r.x +
        3 * Fintype.card (Site l) * Ng ^ AF *
          (gridTime r.g (r.k₀ + m + 1) - gridTime r.g (r.k₀ + m)) ^ 2 +
        (if m = j' - 1 then Real.sqrt (r.g.stepVarN r.γ (r.k₀ + m)) * Ng ^ AF * r.x else 0))
      i0 j' hij H (6 / 5 * ε * H + ε / 20) (by linarith)
      (fun m => sbk_time_mono r.g (by omega)) hstep he hM0 hMb hX0'
    have hesum := sbk_errsum r hN4 hAF hγ hγ1 hdN hx hxN hcap4 hmesh10 hhor i0 j' hn
    beta_reduce at hpath
    have ht' : gridTime r.g (r.k₀ + i0) = gridTime r.g kb := by rw [hki]
    have htj' : gridTime r.g (r.k₀ + j') = r.t j' := rfl
    rw [ht', htj'] at hpath
    have h8 : 8 / Ng ^ 3 ≤ 2 * ε / 5 := by
      have h1 : 8 / Ng ^ 3 ≤ 8 / Ng :=
        div_le_div_of_nonneg_left (by norm_num) hNpos (le_self_pow₀ hN1 (by norm_num))
      have h2 : 8 / Ng ≤ 2 * ε / 5 := by
        rw [div_le_iff₀ hNpos]
        rw [div_le_iff₀ hε] at hNε2
        linarith
      linarith
    have hεH : ε ≤ ε * H := le_mul_of_one_le_right hε.le hH
    linarith

set_option maxHeartbeats 1000000 in
-- the proof of the oscillation test runs in one long context
/-- The oscillation test of §9.1.10–§9.1.11 (the statement of `flow_srcOsc`). -/
private theorem sbk_srcOsc (D : ℝ) (_hD : 0 < D) :
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ, ∀ (l : ℕ) [NeZero l] (n : ℕ)
      (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k))
      [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs) (Ng Kd Kb lam L : ℝ) (im : Bool)
      (σ : GridSpace (Site l) n Ωs → ℕ) (kb : ℕ) (A : Set (GridSpace (Site l) n Ωs)) {dim : ℕ}
      (fr : GridSpace (Site l) n Ωs → Fin dim → Site l → ℂ)
      (g : (Fin dim → Site l → ℂ) × Matrix (Site l) (Site l) ℂ → (Site l → ℂ) × (Site l → ℂ))
      (θ : GridSpace (Site l) n Ωs → (Site l → ℂ) × (Site l → ℂ)),
      GridSizes l r.γ r.g Ng r.x N0 AF D → gridTime r.g n ≤ pVol l → r.BaseOK →
      Measurable[gridPast r.k₀] r.z₀ → r.IsStop σ → r.AliveBefore σ → r.k₀ ≤ kb →
      MeasurableSet[gridPast kb] A →
      Measurable[gridPast kb] fr → Measurable g →
      (∀ ω, θ ω = g (fr ω, gPr (r.dat ω (kb - r.k₀)))) → 0 < Kb → 0 < lam → 0 < L →
      (∀ ω, kb < r.k₀ + σ ω → (θ ω).1 ≠ 0 → (θ ω).2 ≠ 0 →
        ∑ a, ‖(θ ω).1 a‖ ^ 2 ≤ (l : ℝ) ^ 2 ∧ ∑ a, ‖(θ ω).2 a‖ ^ 2 ≤ (l : ℝ) ^ 2) →
      (∀ η ξ : Site l → ℂ, ∑ a, ‖η a‖ ^ 2 ≤ (l : ℝ) ^ 2 → ∑ a, ‖ξ a‖ ^ 2 ≤ (l : ℝ) ^ 2 →
        r.DerivCap Ng AF fun H0 s Z => pairVar (stateData' H0 r.E r.γ (Z, s)) im η ξ) →
      (∀ ω j', j' < σ ω → kb ≤ r.k₀ + j' → r.t j' < gridTime r.g kb + L →
        (θ ω).1 ≠ 0 → (θ ω).2 ≠ 0 →
        |genAt (r.H0 ω) r.E r.γ (fun d => pairVar d im (θ ω).1 (θ ω).2) (r.st ω j').2 (r.t j')| ≤
            Kd * Real.sqrt r.γ ∧
          bracketAt (r.H0 ω) r.E r.γ (fun d => pairVar d im (θ ω).1 (θ ω).2) (r.st ω j').2
            (r.t j') ≤ Kb * r.γ) →
      gridMeasure P (A ∩ {ω | (θ ω).1 ≠ 0 ∧ (θ ω).2 ≠ 0 ∧ ∃ j' ≤ σ ω, kb ≤ r.k₀ + j' ∧
          r.t j' ≤ gridTime r.g kb + L ∧ (r.st ω j').1 = true ∧
          Kd * Real.sqrt r.γ * (r.t j' - gridTime r.g kb) + lam + 1 / Ng <
            |pairVar (r.dat ω j') im (θ ω).1 (θ ω).2 -
              pairVar (r.dat ω (kb - r.k₀)) im (θ ω).1 (θ ω).2|}) ≤
        ENNReal.ofReal (2 * Real.exp (-(lam ^ 2) / (4 * (Kb * r.γ * (L + 1) + 1 / Ng)))) *
          gridMeasure P A := by
  refine ⟨0, fun AF hAF => ⟨4, ?_⟩⟩
  intro l _ n Ωs _ P _ r Ng Kd Kb lam L im σ kb A dim fr g θ hsz hhor hbase hz hσ hal hkb
    hAm hfr hg hθ hKb hlam hL hnorm hcap hdrift
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  obtain ⟨hγ, hγ1, hγl, hN4, hlN, hmesh, hx, hcapx, hxN⟩ := hsz
  -- the window starts after the last node: the event is empty
  by_cases hkbn : kb ≤ n
  swap
  · refine le_trans (measure_mono (t := ∅) ?_) (by simp)
    rintro ω ⟨-, -, -, j', hj', hkbj, -⟩
    exact hkbn (by have := hσ.2 ω; omega)
  -- the sizes
  have hNpos : 0 < Ng := by linarith
  have hN1 : 1 ≤ Ng := by linarith
  have hdN : ((Fintype.card (Site l) : ℕ) : ℝ) ≤ Ng := by rw [sbk_card]; exact hlN
  have hγN : 1 / r.γ ≤ Ng := hγl.trans hlN
  have hK1 : 1 ≤ Ng ^ AF := Real.one_le_rpow hN1 hAF
  have hK0 : 0 ≤ Ng ^ AF := by linarith
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = Ng ^ (-(2 * AF + 36)) := ⟨_, rfl⟩
  have hKδ : (Ng ^ AF) ^ 2 * δ = 1 / Ng ^ 36 := by rw [hδdef]; exact sbk_Kδ hNpos
  have hδ0 : 0 ≤ δ := by rw [hδdef]; exact Real.rpow_nonneg hNpos.le _
  have hδN : δ ≤ 1 / Ng ^ 36 := by
    rw [← hKδ]; exact le_mul_of_one_le_left hδ0 (one_le_pow₀ hK1)
  have hN36 : 1 / Ng ^ 36 ≤ 1 / Ng :=
    one_div_le_one_div_of_le hNpos (le_self_pow₀ hN1 (by norm_num))
  have hδ1N : δ ≤ 1 / Ng := hδN.trans hN36
  have hN14 : 1 / Ng ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hN4
  have hδ1 : δ ≤ 1 := by linarith
  have hδ105 : δ ≤ 1 / 256 := by
    refine hδN.trans (one_div_le_one_div_of_le (by norm_num) ?_)
    calc (256 : ℝ) = 4 ^ 4 := by norm_num
      _ ≤ Ng ^ 4 := pow_le_pow_left₀ (by norm_num) hN4 4
      _ ≤ Ng ^ 36 := pow_le_pow_right₀ hN1 (by norm_num)
  have hmeshδ : r.g.mesh ≤ δ := by rw [hδdef]; exact hmesh
  have hmesh10 : r.g.mesh ≤ Ng ^ (-(2 * AF + 10)) :=
    hmesh.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
  have hcap4 : truncCap (Fintype.card (Site l)) n Ng (AF + 4) ≤ r.x :=
    (sbk_truncCap_mono _ _ hN1 (le_max_right _ _)).trans hcapx
  have hΔδ : ∀ k', gridTime r.g (k' + 1) - gridTime r.g k' ≤ δ := fun k' =>
    (sbk_step_le_mesh r.g k').trans hmeshδ
  have hΔh : ∀ k', gridTime r.g (k' + 1) - gridTime r.g k' ≤ 1 / 2 := fun k' => by
    linarith [hΔδ k']
  have hx0 : 0 ≤ r.x := by linarith
  -- the reset index
  obtain ⟨i0, hi0⟩ : ∃ i0, i0 = kb - r.k₀ := ⟨_, rfl⟩
  have hki : r.k₀ + i0 = kb := by omega
  have hti0 : r.t i0 = gridTime r.g kb := by rw [← hki]; rfl
  rw [← hi0] at hθ ⊢
  -- the directions, replaced by `0` where their norms are too large
  have hθm : Measurable[gridPast (r.k₀ + i0)] θ := by
    have e : θ = fun ω => g (fr ω, gPr (r.dat ω i0)) := funext hθ
    rw [e]
    have hfr' : Measurable[gridPast (r.k₀ + i0)] fr := by rw [hki]; exact hfr
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + i0)
    exact hg.comp (hfr'.prodMk (sbk_gPr_meas (sbk_dat_meas r hγ hbase hz i0 i0 le_rfl)))
  obtain ⟨θg, hθgdef⟩ : ∃ θg : GridSpace (Site l) n Ωs → (Site l → ℂ) × (Site l → ℂ),
      θg = fun ω => if ∑ a, ‖(θ ω).1 a‖ ^ 2 ≤ (l : ℝ) ^ 2 ∧ ∑ a, ‖(θ ω).2 a‖ ^ 2 ≤ (l : ℝ) ^ 2
        then θ ω else (0, 0) := ⟨_, rfl⟩
  have hθgm : Measurable[gridPast (r.k₀ + i0)] θg := by
    rw [hθgdef]
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + i0)
    have h1 : Measurable fun ω => ∑ a, ‖(θ ω).1 a‖ ^ 2 :=
      Finset.measurable_sum _ fun a _ => ((measurable_pi_apply a).comp hθm.fst).norm.pow_const 2
    have h2 : Measurable fun ω => ∑ a, ‖(θ ω).2 a‖ ^ 2 :=
      Finset.measurable_sum _ fun a _ => ((measurable_pi_apply a).comp hθm.snd).norm.pow_const 2
    exact Measurable.ite ((measurableSet_le h1 measurable_const).inter
      (measurableSet_le h2 measurable_const)) hθm measurable_const
  have hθgn : ∀ ω, ∑ a, ‖(θg ω).1 a‖ ^ 2 ≤ (l : ℝ) ^ 2 ∧ ∑ a, ‖(θg ω).2 a‖ ^ 2 ≤ (l : ℝ) ^ 2 :=
      fun ω => by
    rw [hθgdef]
    simp only
    split_ifs with h
    · exact h
    · simp
  obtain ⟨θ', hθ'def⟩ : ∃ θ' : GridSpace (Site l) n Ωs →
      {H : Matrix (Site l) (Site l) ℂ // RealSym H} × ((Site l → ℂ) × (Site l → ℂ)),
      θ' = fun ω => (⟨r.H0 ω, hbase.2 ω⟩, θg ω) := ⟨_, rfl⟩
  obtain ⟨F, hFdef⟩ : ∃ F : {H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      ((Site l → ℂ) × (Site l → ℂ)) → ℕ → (Site l → ℝ) → ℝ,
      F = fun q k' Z => pairVar (stateData' q.1.1 r.E r.γ (Z, gridTime r.g k')) im q.2.1 q.2.2 :=
    ⟨_, rfl⟩
  have hθ'm : Measurable[gridPast (r.k₀ + i0)] θ' := by
    rw [hθ'def]
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + i0)
    exact (hbase.1.mono (gridPast_mono (by omega)) le_rfl).subtype_mk.prodMk hθgm
  have hFm : ∀ k', Measurable fun p : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      ((Site l → ℂ) × (Site l → ℂ))) × (Site l → ℝ) => F p.1 k' p.2 := by
    intro k'
    obtain ⟨-, hroot, hG⟩ := rootField_smooth' (l := l) r.E r.γ hγ
    have hq : Measurable fun p : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
        ((Site l → ℂ) × (Site l → ℂ))) × (Site l → ℝ) => (p.1.1, (p.2, gridTime r.g k')) :=
      measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_const)
    have h1 : Measurable fun _ : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
        ((Site l → ℂ) × (Site l → ℂ))) × (Site l → ℝ) => 1 / r.γ := measurable_const
    have h2 : Measurable fun _ : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
        ((Site l → ℂ) × (Site l → ℂ))) × (Site l → ℝ) => remVar r.γ (gridTime r.g k') :=
      measurable_const
    have h3 := hG.comp hq
    have h4 := hroot.comp hq
    have hD : Measurable (fun p : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
          ((Site l → ℂ) × (Site l → ℂ))) × (Site l → ℝ) =>
          (stateData' p.1.1.1 r.E r.γ (p.2, gridTime r.g k')).m) ∧
        Measurable (fun p : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
          ((Site l → ℂ) × (Site l → ℂ))) × (Site l → ℝ) =>
          (stateData' p.1.1.1 r.E r.γ (p.2, gridTime r.g k')).β) ∧
        Measurable (fun p : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
          ((Site l → ℂ) × (Site l → ℂ))) × (Site l → ℝ) =>
          (stateData' p.1.1.1 r.E r.γ (p.2, gridTime r.g k')).G) ∧
        Measurable (fun p : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
          ((Site l → ℂ) × (Site l → ℂ))) × (Site l → ℝ) =>
          (stateData' p.1.1.1 r.E r.γ (p.2, gridTime r.g k')).ν) :=
      ⟨h1, h2, h3, h4⟩
    rw [hFdef]
    exact sbk_pairVar_meas hD im measurable_fst.snd.fst measurable_fst.snd.snd
  have h3 : ∀ ω k', ∀ Z ∈ r.guard ω k',
      ∀ Z' ∈ Metric.closedBall Z (Real.sqrt (r.g.stepVarN r.γ k') * r.x),
        ContDiffAt ℝ 3 (F (θ' ω) (k' + 1)) Z' ∧
          ∀ i ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ i (F (θ' ω) (k' + 1)) Z'‖ ≤ Ng ^ AF := by
    intro ω k' Z hZ Z' hZ'
    rw [hFdef, hθ'def]
    exact (hcap (θg ω).1 (θg ω).2 (hθgn ω).1 (hθgn ω).2 ω k' Z hZ).1 Z' hZ'
  -- the variance budget of the linear part
  obtain ⟨𝒟, h𝒟⟩ : ∃ 𝒟 : ℝ, 𝒟 = Kb * r.γ * (L + 1) + 1 / Ng := ⟨_, rfl⟩
  have h𝒟N : 1 / Ng ≤ 𝒟 := by
    rw [h𝒟]
    have : 0 ≤ Kb * r.γ * (L + 1) := by positivity
    linarith
  have h𝒟0 : 0 < 𝒟 := lt_of_lt_of_le (by positivity) h𝒟N
  have hγ2 : r.γ ^ 2 ≤ r.γ := pow_le_of_le_one hγ.le hγ1 two_ne_zero
  have hσsq : Real.sqrt (53 / 50 * 𝒟) ^ 2 = 53 / 50 * 𝒟 := Real.sq_sqrt (by positivity)
  have hquad : (Fintype.card (Site l) : ℝ) * (Ng ^ AF) ^ 2 * r.x ^ 2 * r.γ ^ 2 * δ ≤
      1 / Ng ^ 34 := by
    have e : (Fintype.card (Site l) : ℝ) * (Ng ^ AF) ^ 2 * r.x ^ 2 * r.γ ^ 2 * δ =
        (Fintype.card (Site l) : ℝ) * r.x ^ 2 * r.γ ^ 2 / Ng ^ 36 := by
      rw [div_eq_mul_one_div, ← hKδ]; ring
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (Fintype.card (Site l) : ℝ) * r.x ^ 2 ≤ Ng * Ng :=
      mul_le_mul hdN hxN (by positivity) hNpos.le
    have hγ21 : r.γ ^ 2 ≤ 1 := pow_le_one₀ hγ.le hγ1
    have h3' : (Fintype.card (Site l) : ℝ) * r.x ^ 2 * r.γ ^ 2 ≤ Ng * Ng :=
      (mul_le_of_le_one_right (by positivity) hγ21).trans h1
    calc (Fintype.card (Site l) : ℝ) * r.x ^ 2 * r.γ ^ 2 * Ng ^ 34 ≤ Ng * Ng * Ng ^ 34 :=
          mul_le_mul_of_nonneg_right h3' (by positivity)
      _ = 1 * Ng ^ 36 := by ring
  have hN34 : 21 / Ng ^ 34 ≤ 53 / 50 * (1 / Ng) := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : (4 : ℝ) ^ 33 ≤ Ng ^ 33 := pow_le_pow_left₀ (by norm_num) hN4 33
    have e : 53 / 50 * (1 / Ng) * Ng ^ 34 = 53 / 50 * Ng ^ 33 := by
      field_simp
    rw [e]
    norm_num at h1
    linarith
  have hσ2 : 21 / 20 * (1 + δ) * (Kb * r.γ) * L +
      21 * (Fintype.card (Site l) : ℝ) * (Ng ^ AF) ^ 2 * r.x ^ 2 * r.γ ^ 2 * δ ≤
        Real.sqrt (53 / 50 * 𝒟) ^ 2 := by
    rw [hσsq, h𝒟]
    have h1 : 21 / 20 * δ * (Kb * r.γ * L) ≤ 1 / 100 * (Kb * r.γ * L) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : 0 ≤ Kb * r.γ := by positivity
    linear_combination h1 + 21 * hquad + hN34 + 53 / 50 * h2
  -- the labels
  obtain ⟨S, hS, hgood⟩ := sbk_label P r hγ hbase hz hx i0 (by omega) θ' hθ'm F hFm
    (K := Ng ^ AF) (δ := δ) (Bg := Kb * r.γ) (rr := 99 / 100 * lam)
    (rA := lam / 100 + 1 / (2 * Ng)) (σ := Real.sqrt (53 / 50 * 𝒟)) (η := 1 / Ng ^ 17) (T := L)
    hK0 hmeshδ hδ1 (by positivity) (by positivity) (by positivity)
    (Real.sqrt_pos.2 (by positivity)) (by positivity) hL.le hσ2 A (by rw [hki]; exact hAm) h3
  rw [show -(lam ^ 2) / (4 * (Kb * r.γ * (L + 1) + 1 / Ng)) = -(lam ^ 2 / (4 * 𝒟)) by
    rw [h𝒟, neg_div]]
  refine sbk_prob (gridMeasure P) A _ S ?_ (by simpa only [neg_div] using hS) fun hu =>
    sbk_exp_split hu ?_ ?_
  rotate_left
  · -- the linear exponent
    rw [hσsq]
    have hw : 0 ≤ lam ^ 2 / 𝒟 := by positivity
    have e1 : lam ^ 2 / (4 * 𝒟) = lam ^ 2 / 𝒟 / 4 := by field_simp
    have e2 : (99 / 100 * lam) ^ 2 / (2 * (53 / 50 * 𝒟)) = 9801 / 21200 * (lam ^ 2 / 𝒟) := by
      field_simp; ring
    rw [e1, e2]
    linarith
  · -- the quadratic exponent
    have hx4 : r.x ^ 4 ≤ Ng ^ 2 := by
      rw [show r.x ^ 4 = (r.x ^ 2) ^ 2 by ring]
      exact pow_le_pow_left₀ (by positivity) hxN 2
    have hγ21 : r.γ ^ 2 ≤ 1 := pow_le_one₀ hγ.le hγ1
    have hq1 : (Ng ^ AF) ^ 2 * r.x ^ 4 * r.γ ^ 2 * δ ≤ 1 / Ng ^ 34 := by
      have e : (Ng ^ AF) ^ 2 * r.x ^ 4 * r.γ ^ 2 * δ = r.x ^ 4 * r.γ ^ 2 / Ng ^ 36 := by
        rw [div_eq_mul_one_div, ← hKδ]; ring
      rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
      have : r.x ^ 4 * r.γ ^ 2 ≤ Ng ^ 2 :=
        (mul_le_of_le_one_right (by positivity) hγ21).trans hx4
      calc r.x ^ 4 * r.γ ^ 2 * Ng ^ 34 ≤ Ng ^ 2 * Ng ^ 34 :=
            mul_le_mul_of_nonneg_right this (by positivity)
        _ = 1 * Ng ^ 36 := by ring
    have hq2 : (1 / Ng ^ 17) ^ 2 = 1 / Ng ^ 34 := by
      rw [div_pow, one_pow, ← pow_mul]
    have hden : 2 * (2 * (Ng ^ AF) ^ 2 * r.x ^ 4 * r.γ ^ 2 * δ + 2 * (1 / Ng ^ 17) ^ 2) ≤
        8 / Ng ^ 34 := by
      rw [hq2, show 8 / Ng ^ 34 = 4 * (1 / Ng ^ 34) + 4 * (1 / Ng ^ 34) by ring]
      linarith [hq1]
    have hden0 : 0 < 2 * (2 * (Ng ^ AF) ^ 2 * r.x ^ 4 * r.γ ^ 2 * δ + 2 * (1 / Ng ^ 17) ^ 2) := by
      positivity
    have hrA : lam ^ 2 / 10000 + 1 / (4 * Ng ^ 2) ≤ (lam / 100 + 1 / (2 * Ng)) ^ 2 := by
      have : 0 ≤ lam / 100 * (1 / (2 * Ng)) := by positivity
      have e : (lam / 100 + 1 / (2 * Ng)) ^ 2 = lam ^ 2 / 10000 + 1 / (4 * Ng ^ 2) +
          2 * (lam / 100 * (1 / (2 * Ng))) := by field_simp; ring
      rw [e]; linarith
    have hb : (lam ^ 2 / 10000 + 1 / (4 * Ng ^ 2)) * Ng ^ 34 / 8 ≤ (lam / 100 + 1 / (2 * Ng)) ^ 2 /
        (2 * (2 * (Ng ^ AF) ^ 2 * r.x ^ 4 * r.γ ^ 2 * δ + 2 * (1 / Ng ^ 17) ^ 2)) := by
      rw [le_div_iff₀ hden0]
      calc (lam ^ 2 / 10000 + 1 / (4 * Ng ^ 2)) * Ng ^ 34 / 8 *
            (2 * (2 * (Ng ^ AF) ^ 2 * r.x ^ 4 * r.γ ^ 2 * δ + 2 * (1 / Ng ^ 17) ^ 2)) ≤
            (lam ^ 2 / 10000 + 1 / (4 * Ng ^ 2)) * Ng ^ 34 / 8 * (8 / Ng ^ 34) :=
          mul_le_mul_of_nonneg_left hden (by positivity)
        _ = lam ^ 2 / 10000 + 1 / (4 * Ng ^ 2) := by field_simp
        _ ≤ _ := hrA
    have hu : lam ^ 2 / (4 * 𝒟) ≤ lam ^ 2 / 4 * Ng := by
      rw [div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left h𝒟N (show 0 ≤ lam ^ 2 / 4 * Ng * 4 by positivity)
      have e : lam ^ 2 / 4 * Ng * 4 * (1 / Ng) = lam ^ 2 := by field_simp
      linarith
    have h33 : (20000 : ℝ) ≤ Ng ^ 33 := by
      have h1 : (4 : ℝ) ^ 33 ≤ Ng ^ 33 := pow_le_pow_left₀ (by norm_num) hN4 33
      norm_num at h1
      linarith
    have h32 : (64 : ℝ) ≤ Ng ^ 32 := by
      have h1 : (4 : ℝ) ^ 32 ≤ Ng ^ 32 := pow_le_pow_left₀ (by norm_num) hN4 32
      norm_num at h1
      linarith
    have hi : lam ^ 2 / 4 * Ng ≤ lam ^ 2 / 10000 * Ng ^ 34 / 8 := by
      have e : lam ^ 2 / 10000 * Ng ^ 34 / 8 = lam ^ 2 * Ng * Ng ^ 33 / 80000 := by ring
      rw [e]
      have := mul_le_mul_of_nonneg_left h33 (show 0 ≤ lam ^ 2 * Ng by positivity)
      linarith
    have hii : 2 ≤ 1 / (4 * Ng ^ 2) * Ng ^ 34 / 8 := by
      have e : 1 / (4 * Ng ^ 2) * Ng ^ 34 / 8 = Ng ^ 32 / 32 := by field_simp; ring
      rw [e]; linarith
    have e3 : (lam ^ 2 / 10000 + 1 / (4 * Ng ^ 2)) * Ng ^ 34 / 8 =
        lam ^ 2 / 10000 * Ng ^ 34 / 8 + 1 / (4 * Ng ^ 2) * Ng ^ 34 / 8 := by ring
    linarith
  · -- the pathwise bound on the event outside the exceptional set
    rintro ω ⟨hωA, hθ1, hθ2, j', hj'σ, hkbj, htj, halive, hgt⟩
    refine ⟨hωA, ?_⟩
    by_contra hωS
    obtain ⟨M, hM0, hMwin, hMstep⟩ := hgood ω hωS
    have hn : r.k₀ + j' ≤ n := by have := hσ.2 ω; omega
    have hij : i0 ≤ j' := by omega
    -- the event needs a step after the reset, where the directions are not replaced
    have hij' : i0 < j' := by
      rcases Nat.lt_or_ge i0 j' with h | h
      · exact h
      · obtain rfl : j' = i0 := by omega
        rw [hti0, sub_self, mul_zero, zero_add, sub_self, abs_zero] at hgt
        have : 0 < 1 / Ng := by positivity
        linarith
    have hθg : θg ω = θ ω := by
      rw [hθgdef]
      exact ite_eq_left_of_eq_true _ _ (eq_true (hnorm ω (by have := hj'σ; omega) hθ1 hθ2))
    simp only [hθ'def, hθg] at hMstep
    subst hFdef
    have hstep : ∀ m, i0 ≤ m → m < j' →
        |pairVar (r.dat ω (m + 1)) im (θ ω).1 (θ ω).2 - pairVar (r.dat ω m) im (θ ω).1 (θ ω).2 -
          (M (m + 1) - M m)| ≤
        (gridTime r.g (r.k₀ + (m + 1)) - gridTime r.g (r.k₀ + m)) * (Kd * Real.sqrt r.γ) +
          (Ng ^ AF * taylorErr (Fintype.card (Site l)) (r.g.stepVarN r.γ (r.k₀ + m)) r.x +
            3 * Fintype.card (Site l) * Ng ^ AF *
              (gridTime r.g (r.k₀ + m + 1) - gridTime r.g (r.k₀ + m)) ^ 2 +
            (if m = j' - 1 then Real.sqrt (r.g.stepVarN r.γ (r.k₀ + m)) * Ng ^ AF * r.x
              else 0)) := by
      intro m hm1 hm2
      have hmσ : m < σ ω := by omega
      obtain ⟨-, hG_m⟩ := hal ω m hmσ
      have htm : r.t m < gridTime r.g kb + L :=
        lt_of_lt_of_le (sbk_time_lt r.g (by omega : r.k₀ + m < r.k₀ + j') hn) htj
      obtain ⟨hgen, -⟩ := hdrift ω m hmσ (by omega) htm hθ1 hθ2
      have halive1 : (r.st ω (m + 1)).1 = true := by
        rcases Nat.lt_or_ge (m + 1) j' with h | h
        · exact (hal ω (m + 1) (by omega)).1
        · obtain rfl : m + 1 = j' := by omega
          exact halive
      obtain ⟨hstepG, hstepR⟩ := hMstep m hm1 halive1
      have hnθ := hnorm ω (by omega) hθ1 hθ2
      have hdr := sbk_cap_drift r hγ hγ1 hx0 hK0 (hcap (θ ω).1 (θ ω).2 hnθ.1 hnθ.2) hΔh ω
        (r.k₀ + m) (r.st ω m).2 hG_m
      have hΔ0 : 0 ≤ gridTime r.g (r.k₀ + (m + 1)) - gridTime r.g (r.k₀ + m) :=
        sub_nonneg.2 (sbk_time_mono r.g (by omega))
      by_cases hmj : m = j' - 1
      · exact sbk_osc_step hstepG hdr hgen hΔ0 (by rw [ite_eq_left hmj]; linarith)
      · have hm1j : m + 1 < j' := by omega
        have hZG1 : (r.st ω (m + 1)).2 ∈ r.guard ω (r.k₀ + m + 1) :=
          (hal ω (m + 1) (by omega)).2
        have htm1 : r.t (m + 1) < gridTime r.g kb + L :=
          lt_of_lt_of_le (sbk_time_lt r.g (by omega : r.k₀ + (m + 1) < r.k₀ + j') hn) htj
        obtain ⟨-, hbr⟩ := hdrift ω (m + 1) (by omega) (by omega) htm1 hθ1 hθ2
        have hβ : 0 < remVar r.γ (r.t (m + 1)) := mul_pos hγ (Real.exp_pos _)
        have hgrad := (le_div_iff₀' hβ).2 hbr
        exact sbk_osc_step (hstepR hZG1 hgrad) hdr hgen hΔ0
          (by rw [ite_eq_right hmj]; linarith)
    have hMj : |M j'| < 99 / 100 * lam + (lam / 100 + 1 / (2 * Ng)) := by
      refine hMwin j' hij hn ?_
      have h2 : r.t j' = gridTime r.g (r.k₀ + j') := rfl
      rw [hki]
      linarith
    have hpath := sbk_osc_path
      (fun m => pairVar (r.dat ω m) im (θ ω).1 (θ ω).2) M
      (fun m => gridTime r.g (r.k₀ + m))
      (fun m => Ng ^ AF * taylorErr (Fintype.card (Site l)) (r.g.stepVarN r.γ (r.k₀ + m)) r.x +
        3 * Fintype.card (Site l) * Ng ^ AF *
          (gridTime r.g (r.k₀ + m + 1) - gridTime r.g (r.k₀ + m)) ^ 2 +
        (if m = j' - 1 then Real.sqrt (r.g.stepVarN r.γ (r.k₀ + m)) * Ng ^ AF * r.x else 0))
      i0 j' hij (Kd * Real.sqrt r.γ) _ hstep hM0 hMj
    have hesum := sbk_errsum r hN4 hAF hγ hγ1 hdN hx hxN hcap4 hmesh10 hhor i0 j' hn
    beta_reduce at hpath
    have ht' : gridTime r.g (r.k₀ + i0) = gridTime r.g kb := by rw [hki]
    have htj' : gridTime r.g (r.k₀ + j') = r.t j' := rfl
    rw [ht', htj'] at hpath
    have h8 : 8 / Ng ^ 3 ≤ 1 / (2 * Ng) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : (16 : ℝ) ≤ Ng ^ 2 := by nlinarith
      have e : 1 * Ng ^ 3 = Ng ^ 2 * Ng := by ring
      rw [e]
      nlinarith [mul_le_mul_of_nonneg_right h1 hNpos.le]
    have e1 : 1 / (2 * Ng) + 1 / (2 * Ng) = 1 / Ng := by field_simp; ring
    linarith

end Proofs

section Gaps

variable {l : ℕ} [NeZero l]

/-- The source stop of one reset block (§9.1.10) is a stopping index of the
run when the frame is measurable at the reset node. -/
theorem flow_srcStop {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (l : ℕ) [NeZero l] (r : Run l n Ωs) (τ : GridSpace (Site l) n Ωs → ℕ) (Cκ sr : ℝ)
    (φ : Site l → ℝ) (m₀ : ℕ) (HN HF HA : ℕ → ℝ) {dim : ℕ}
    (fr : GridSpace (Site l) n Ωs → Fin dim → Site l → ℂ) (jb jmax : ℕ) (hγ : 0 < r.γ)
    (hbase : r.BaseOK) (hz : Measurable[gridPast r.k₀] r.z₀) (hτ : r.IsStop τ)
    (hfr : Measurable[gridPast (r.k₀ + jb)] fr) (hj : r.k₀ + jmax ≤ n) :
    r.IsStop (firstBad (srcStopBad r τ Cκ sr φ m₀ HN HF HA (fun ω => spanOf (fr ω)) jb) jmax) :=
  by
  have hbad : ∀ j, MeasurableSet[gridPast (r.k₀ + j)]
      {ω | srcStopBad r τ Cκ sr φ m₀ HN HF HA (fun ω => spanOf (fr ω)) jb j ω} := by
    intro j
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + j)
    unfold srcStopBad
    refine measurableSet_setOfPred.2 ((measurableSet_setOfPred.1 (hτ.1 j)).or ?_)
    by_cases hjb : jb ≤ j
    · have hfr' : Measurable fr := hfr.mono (gridPast_mono (by omega)) le_rfl
      have hR : ∀ j' ω ξ, 0 ≤ srcR (r.dat ω j') ξ := fun j' ω ξ =>
        sbk_srcR_nonneg (hbase.2 ω) hγ _ ξ
      have hκ : ∀ s, 0 < kappaReg Cκ sr s := fun s => by unfold kappaReg; positivity
      exact measurable_const.and ((sbk_sphere_meas (sbk_dat_meas r hγ hbase hz j j le_rfl)
        (hR j) (hκ _) φ m₀ HN HF HA hfr').and (sbk_comp_meas
          (sbk_dat_meas r hγ hbase hz j jb hjb) (sbk_dat_meas r hγ hbase hz j j le_rfl) _ _
            hfr')).not
    · simp only [hjb, false_and]
      exact measurable_const
  refine ⟨fun j => firstBad_measurable (fun k => gridPast k) (fun a b h => gridPast_mono h) _
    jmax r.k₀ hbad j, fun ω => ?_⟩
  have := firstBad_le (srcStopBad r τ Cκ sr φ m₀ HN HF HA (fun ω => spanOf (fr ω)) jb) jmax ω
  omega

/-- The block test of §9.1.10, on a grid of horizon `≤ p`, for one tested source
variable `X` of its drift inequality on the reset block `[s_{kb}, s_{kb} + 1]`, for a pair of
directions `θ` that is a Borel function of a frame and of `G'` at the reset node: if at every node
of the block before the stop `σ` the drift of `X` is at most `−aX + aH/8` with `1/5 ≤ a ≤ A_max` and
its bracket rate is at most `C_Hγ`, then, conditionally on `A ∈ ℱ_{kb}` and outside probability
`2exp(−ε²/(4C_Hγ))`, a start `X ≤ H/2` at the reset gives `X ≤ H/8 + (3H/8)e^{−(s−s_{kb})/5} + 3εH`
at every alive node `≤ σ` of the block. -/
theorem flow_srcBlock (Amax CH ε D : ℝ) (hA : 0 < Amax) (hCH : 0 < CH) (hε : 0 < ε)
    (hD : 0 < D) :
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ, ∀ (l : ℕ) [NeZero l] (n : ℕ)
      (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k))
      [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs) (Ng H Cκ sr : ℝ) (φ : Site l → ℝ)
      (j : ℕ) (rev : Bool) (k : Fin 6) (σ : GridSpace (Site l) n Ωs → ℕ) (kb : ℕ)
      (A : Set (GridSpace (Site l) n Ωs)) {dim : ℕ}
      (fr : GridSpace (Site l) n Ωs → Fin dim → Site l → ℂ)
      (g : (Fin dim → Site l → ℂ) × Matrix (Site l) (Site l) ℂ → (Site l → ℂ) × (Site l → ℂ))
      (θ : GridSpace (Site l) n Ωs → (Site l → ℂ) × (Site l → ℂ)),
      GridSizes l r.γ r.g Ng r.x N0 AF D → gridTime r.g n ≤ pVol l → r.BaseOK →
      Measurable[gridPast r.k₀] r.z₀ → r.IsStop σ → r.AliveBefore σ → r.k₀ ≤ kb →
      MeasurableSet[gridPast kb] A →
      Measurable[gridPast kb] fr → Measurable g →
      (∀ ω, θ ω = g (fr ω, gPr (r.dat ω (kb - r.k₀)))) → 1 ≤ H →
      (∀ η ξ : Site l → ℂ, r.DerivCap Ng AF fun H0 s Z =>
        srcVar (stateData' H0 r.E r.γ (Z, s)) (kappaReg Cκ sr s) φ j rev η ξ k) →
      (∀ ω j', j' < σ ω → kb ≤ r.k₀ + j' → r.t j' < gridTime r.g kb + 1 →
        (θ ω).1 ≠ 0 → (θ ω).2 ≠ 0 →
        ∃ a : ℝ, 1 / 5 ≤ a ∧ a ≤ Amax ∧
          (gen r.γ (fun p => ((srcVar (stateData' (r.H0 ω) r.E r.γ p) (kappaReg Cκ sr p.2) φ j
              rev (θ ω).1 (θ ω).2 k : ℝ) : ℂ)) ((r.st ω j').2, r.t j')).re ≤
            -a * srcVar (r.dat ω j') (kappaReg Cκ sr (r.t j')) φ j rev (θ ω).1 (θ ω).2 k +
              a * H / 8 ∧
          ∑ x, ‖noiseCoef r.γ (fun p => ((srcVar (stateData' (r.H0 ω) r.E r.γ p)
              (kappaReg Cκ sr p.2) φ j rev (θ ω).1 (θ ω).2 k : ℝ) : ℂ))
              ((r.st ω j').2, r.t j') x‖ ^ 2 ≤ CH * r.γ) →
      gridMeasure P (A ∩ {ω | (θ ω).1 ≠ 0 ∧ (θ ω).2 ≠ 0 ∧
          srcVar (r.dat ω (kb - r.k₀)) (kappaReg Cκ sr (gridTime r.g kb)) φ j rev (θ ω).1
            (θ ω).2 k ≤ H / 2 ∧
          ∃ j' ≤ σ ω, kb ≤ r.k₀ + j' ∧ r.t j' ≤ gridTime r.g kb + 1 ∧ (r.st ω j').1 = true ∧
            H / 8 + 3 * H / 8 * Real.exp (-(r.t j' - gridTime r.g kb) / 5) + 3 * ε * H <
              srcVar (r.dat ω j') (kappaReg Cκ sr (r.t j')) φ j rev (θ ω).1 (θ ω).2 k}) ≤
        ENNReal.ofReal (2 * Real.exp (-(ε ^ 2 / (4 * CH)) / r.γ)) * gridMeasure P A :=
  sbk_srcBlock Amax CH ε D hA hCH hε hD

/-- The oscillation test of §9.1.10–§9.1.11, on a grid of horizon
`≤ p`, for one part of a pairing `η*G'ξ` on `[s_{kb}, s_{kb} + L]`, for `θ = (η, ξ)` a Borel
function of a frame and of `G'` at the reset node with `‖η‖₂², ‖ξ‖₂² ≤ V` (where the window is
nonempty): if at every node of the window before `σ` the drift is at most `K_d√γ` in absolute value
and the bracket rate at most `K_bγ` (nonzero directions), then, conditionally on `A ∈ ℱ_{kb}` and
outside probability `2exp(−λ²/(4(K_bγ(L+1) + 1/N_g)))`, the pairing moves by at most
`K_d√γ(s − s_{kb}) + λ + 1/N_g` at every alive node `≤ σ` of the window. -/
theorem flow_srcOsc (D : ℝ) (hD : 0 < D) :
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ, ∀ (l : ℕ) [NeZero l] (n : ℕ)
      (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k))
      [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs) (Ng Kd Kb lam L : ℝ) (im : Bool)
      (σ : GridSpace (Site l) n Ωs → ℕ) (kb : ℕ) (A : Set (GridSpace (Site l) n Ωs)) {dim : ℕ}
      (fr : GridSpace (Site l) n Ωs → Fin dim → Site l → ℂ)
      (g : (Fin dim → Site l → ℂ) × Matrix (Site l) (Site l) ℂ → (Site l → ℂ) × (Site l → ℂ))
      (θ : GridSpace (Site l) n Ωs → (Site l → ℂ) × (Site l → ℂ)),
      GridSizes l r.γ r.g Ng r.x N0 AF D → gridTime r.g n ≤ pVol l → r.BaseOK →
      Measurable[gridPast r.k₀] r.z₀ → r.IsStop σ → r.AliveBefore σ → r.k₀ ≤ kb →
      MeasurableSet[gridPast kb] A →
      Measurable[gridPast kb] fr → Measurable g →
      (∀ ω, θ ω = g (fr ω, gPr (r.dat ω (kb - r.k₀)))) → 0 < Kb → 0 < lam → 0 < L →
      (∀ ω, kb < r.k₀ + σ ω → (θ ω).1 ≠ 0 → (θ ω).2 ≠ 0 →
        ∑ a, ‖(θ ω).1 a‖ ^ 2 ≤ (l : ℝ) ^ 2 ∧ ∑ a, ‖(θ ω).2 a‖ ^ 2 ≤ (l : ℝ) ^ 2) →
      (∀ η ξ : Site l → ℂ, ∑ a, ‖η a‖ ^ 2 ≤ (l : ℝ) ^ 2 → ∑ a, ‖ξ a‖ ^ 2 ≤ (l : ℝ) ^ 2 →
        r.DerivCap Ng AF fun H0 s Z => pairVar (stateData' H0 r.E r.γ (Z, s)) im η ξ) →
      (∀ ω j', j' < σ ω → kb ≤ r.k₀ + j' → r.t j' < gridTime r.g kb + L →
        (θ ω).1 ≠ 0 → (θ ω).2 ≠ 0 →
        |genAt (r.H0 ω) r.E r.γ (fun d => pairVar d im (θ ω).1 (θ ω).2) (r.st ω j').2 (r.t j')| ≤
            Kd * Real.sqrt r.γ ∧
          bracketAt (r.H0 ω) r.E r.γ (fun d => pairVar d im (θ ω).1 (θ ω).2) (r.st ω j').2
            (r.t j') ≤ Kb * r.γ) →
      gridMeasure P (A ∩ {ω | (θ ω).1 ≠ 0 ∧ (θ ω).2 ≠ 0 ∧ ∃ j' ≤ σ ω, kb ≤ r.k₀ + j' ∧
          r.t j' ≤ gridTime r.g kb + L ∧ (r.st ω j').1 = true ∧
          Kd * Real.sqrt r.γ * (r.t j' - gridTime r.g kb) + lam + 1 / Ng <
            |pairVar (r.dat ω j') im (θ ω).1 (θ ω).2 -
              pairVar (r.dat ω (kb - r.k₀)) im (θ ω).1 (θ ω).2|}) ≤
        ENNReal.ofReal (2 * Real.exp (-(lam ^ 2) / (4 * (Kb * r.γ * (L + 1) + 1 / Ng)))) *
          gridMeasure P A :=
  sbk_srcOsc D hD

end Gaps

end Anderson2D.Flow
