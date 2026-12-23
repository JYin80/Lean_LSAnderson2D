module

public import Anderson2D.Spatial.EmpiricalRun

/-!
# One step of a square sum along the frozen process

Tools for line 1 of (6.23) on the run (§6.2.11): node times and step variances, the
frozen process of a guard family along a parameter, partial derivatives as Borel functions, the
expansion of a sum of squares of `C³` observables over one box-truncated Gaussian step, the
centering of one step given the past, and the rates (5.32), (5.36)
and (5.14) at a guard point.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid

noncomputable section

namespace Anderson2D.Spatial

/-! ### Node times and step variances -/

section Times

variable {n : ℕ}

/-- Node times are monotone on `ℕ`. -/
theorem empiricalStep_time_mono (g : GridNodes n) : Monotone (gridTime g) := fun _ _ hab =>
  g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n hab))

/-- Node times are strictly increasing up to the last node. -/
theorem empiricalStep_time_lt (g : GridNodes n) {a b : ℕ} (hab : a < b) (hb : b ≤ n) :
    gridTime g a < gridTime g b := by
  refine g.strictMono (Fin.mk_lt_mk.2 ?_)
  rw [min_eq_left (hab.le.trans hb), min_eq_left hb]
  exact hab

/-- Node times are nonnegative. -/
theorem empiricalStep_time_nonneg (g : GridNodes n) (k : ℕ) : 0 ≤ gridTime g k := by
  have h := empiricalStep_time_mono g (Nat.zero_le k)
  have h0 : gridTime g 0 = 0 := by
    unfold gridTime
    simpa using g.time_zero
  linarith

/-- The step variance is the drop of `β = γe^{−s}` over the step, on all of `ℕ`. -/
theorem empiricalStep_stepVar_eq (g : GridNodes n) (γ : ℝ) (k : ℕ) :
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
theorem empiricalStep_step_le_mesh (g : GridNodes n) (k : ℕ) :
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

/-- `0 ≤ v_k ≤ γ(s_{k+1} − s_k)`. -/
theorem empiricalStep_stepVar_le (g : GridNodes n) {γ : ℝ} (hγ : 0 ≤ γ) (k : ℕ) :
    0 ≤ g.stepVarN γ k ∧ g.stepVarN γ k ≤ γ * (gridTime g (k + 1) - gridTime g k) := by
  rw [empiricalStep_stepVar_eq]
  have hmono := empiricalStep_time_mono g (Nat.le_succ k)
  have h0 := empiricalStep_time_nonneg g k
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

/-- `Σ_{k ∈ [a, b)} v_k ≤ γ`. -/
theorem empiricalStep_sum_stepVar (g : GridNodes n) {γ : ℝ} (hγ : 0 ≤ γ) {a b : ℕ}
    (hab : a ≤ b) : ∑ k ∈ Finset.Ico a b, g.stepVarN γ k ≤ γ := by
  have e : ∑ k ∈ Finset.Ico a b, g.stepVarN γ k =
      (-remVar γ (gridTime g b)) - (-remVar γ (gridTime g a)) := by
    rw [← Finset.sum_Ico_sub (fun k => -remVar γ (gridTime g k)) hab]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [empiricalStep_stepVar_eq]
    ring
  rw [e]
  have h1 : 0 ≤ remVar γ (gridTime g b) := mul_nonneg hγ (Real.exp_pos _).le
  have h2 : remVar γ (gridTime g a) ≤ γ := by
    unfold remVar
    have := Real.exp_le_one_iff.2 (neg_nonpos.2 (empiricalStep_time_nonneg g a))
    nlinarith
  linarith

/-- `v_k / β_{k+1} ≤ 3(s_{k+1} − s_k)` for steps of length at most `1/2`. -/
theorem empiricalStep_stepVar_div (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ) (k : ℕ)
    (h1 : gridTime g (k + 1) - gridTime g k ≤ 1 / 2) :
    g.stepVarN γ k / remVar γ (gridTime g (k + 1)) ≤
      3 * (gridTime g (k + 1) - gridTime g k) := by
  have hβ : 0 < remVar γ (gridTime g (k + 1)) := mul_pos hγ (Real.exp_pos _)
  rw [div_le_iff₀ hβ, empiricalStep_stepVar_eq]
  set s := gridTime g k
  set s' := gridTime g (k + 1)
  have hmono : s ≤ s' := empiricalStep_time_mono g (Nat.le_succ k)
  unfold remVar
  have he : Real.exp (-s) = Real.exp (-s') * Real.exp (s' - s) := by
    rw [← Real.exp_add]; ring_nf
  rw [he]
  have h3 : Real.exp (-(s' - s)) * Real.exp (s' - s) = 1 := by
    rw [← Real.exp_add]; simp
  have h2 : Real.exp (s' - s) ≤ 1 + (s' - s) * Real.exp (s' - s) := by
    have := Real.add_one_le_exp (-(s' - s))
    nlinarith [Real.exp_pos (s' - s)]
  have h4 : Real.exp (s' - s) ≤ 3 := by
    have h5 := Real.add_one_le_exp (-(s' - s))
    nlinarith [Real.exp_pos (s' - s)]
  have h6 : 0 < γ * Real.exp (-s') := mul_pos hγ (Real.exp_pos _)
  have h7 : (s' - s) * Real.exp (s' - s) ≤ (s' - s) * 3 :=
    mul_le_mul_of_nonneg_left h4 (by linarith)
  nlinarith

/-- `|v_k − β_k(s_{k+1} − s_k)| ≤ (s_{k+1} − s_k)²` for `γ ≤ 1` and steps of length at most `1`. -/
theorem empiricalStep_vβ (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (k : ℕ)
    (hΔ1 : gridTime g (k + 1) - gridTime g k ≤ 1) :
    |g.stepVarN γ k - remVar γ (gridTime g k) * (gridTime g (k + 1) - gridTime g k)| ≤
      (gridTime g (k + 1) - gridTime g k) ^ 2 := by
  have hΔ0 : 0 ≤ gridTime g (k + 1) - gridTime g k :=
    sub_nonneg.2 (empiricalStep_time_mono g (Nat.le_succ k))
  have hx : Real.exp (-gridTime g (k + 1)) =
      Real.exp (-gridTime g k) * Real.exp (-(gridTime g (k + 1) - gridTime g k)) := by
    rw [← Real.exp_add]; congr 1; ring
  have e : g.stepVarN γ k - remVar γ (gridTime g k) * (gridTime g (k + 1) - gridTime g k) =
      -(γ * Real.exp (-gridTime g k)) * (Real.exp (-(gridTime g (k + 1) - gridTime g k)) - 1 -
        -(gridTime g (k + 1) - gridTime g k)) := by
    rw [empiricalStep_stepVar_eq]
    unfold remVar
    rw [hx]
    ring
  rw [e, abs_mul, abs_neg, abs_of_pos (by positivity)]
  have h1 := Real.abs_exp_sub_one_sub_id_le (x := -(gridTime g (k + 1) - gridTime g k))
    (by rw [abs_neg, abs_of_nonneg hΔ0]; exact hΔ1)
  rw [neg_sq] at h1
  have h2 : γ * Real.exp (-gridTime g k) ≤ 1 := by
    have := Real.exp_le_one_iff.2 (neg_nonpos.2 (empiricalStep_time_nonneg g k))
    nlinarith [Real.exp_pos (-gridTime g k)]
  calc γ * Real.exp (-gridTime g k) * |Real.exp (-(gridTime g (k + 1) - gridTime g k)) - 1 -
        -(gridTime g (k + 1) - gridTime g k)| ≤ 1 * (gridTime g (k + 1) - gridTime g k) ^ 2 :=
        mul_le_mul h2 h1 (abs_nonneg _) zero_le_one
    _ = _ := one_mul _

end Times

/-! ### The frozen process along a parameter -/

section Frozen

variable {ι : Type} [Fintype ι] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

open scoped Classical in
omit [∀ k, MeasurableSpace (Ωs k)] in
/-- An active step with a draw in the box moves the frozen process by `√v_k` times the draw. -/
theorem empiricalStep_move (g : GridNodes n) (γ : ℝ) (G : ℕ → Set (ι → ℝ)) (x : ℝ) (k₀ : ℕ)
    (z₀ : GridSpace ι n Ωs → ι → ℝ) (ω : GridSpace ι n Ωs) (m : ℕ)
    (hact : frozenActive g γ G x k₀ z₀ m ω) (hbox : ∀ y, |drawAt ω (k₀ + m) y| ≤ x) :
    frozenSeq g γ G x k₀ z₀ ω (m + 1) = (true, (frozenSeq g γ G x k₀ z₀ ω m).2 +
      Real.sqrt (g.stepVarN γ (k₀ + m)) • drawAt ω (k₀ + m)) := by
  change (if (frozenSeq g γ G x k₀ z₀ ω m).1 = true ∧
          (frozenSeq g γ G x k₀ z₀ ω m).2 ∈ G (k₀ + m) ∧
          ∀ y, |drawAt ω (k₀ + m) y| ≤ x then
        (true, (frozenSeq g γ G x k₀ z₀ ω m).2 +
          Real.sqrt (g.stepVarN γ (k₀ + m)) • drawAt ω (k₀ + m))
      else (false, (frozenSeq g γ G x k₀ z₀ ω m).2)) = _
  rw [ite_eq_left ⟨hact.1, hact.2, hbox⟩]

open scoped Classical in
omit [∀ k, MeasurableSpace (Ωs k)] in
/-- Otherwise the frozen process keeps its value and dies. -/
theorem empiricalStep_stay (g : GridNodes n) (γ : ℝ) (G : ℕ → Set (ι → ℝ)) (x : ℝ) (k₀ : ℕ)
    (z₀ : GridSpace ι n Ωs → ι → ℝ) (ω : GridSpace ι n Ωs) (m : ℕ)
    (h : ¬(frozenActive g γ G x k₀ z₀ m ω ∧ ∀ y, |drawAt ω (k₀ + m) y| ≤ x)) :
    frozenSeq g γ G x k₀ z₀ ω (m + 1) = (false, (frozenSeq g γ G x k₀ z₀ ω m).2) := by
  change (if (frozenSeq g γ G x k₀ z₀ ω m).1 = true ∧
          (frozenSeq g γ G x k₀ z₀ ω m).2 ∈ G (k₀ + m) ∧
          ∀ y, |drawAt ω (k₀ + m) y| ≤ x then
        (true, (frozenSeq g γ G x k₀ z₀ ω m).2 +
          Real.sqrt (g.stepVarN γ (k₀ + m)) • drawAt ω (k₀ + m))
      else (false, (frozenSeq g γ G x k₀ z₀ ω m).2)) = _
  rw [ite_eq_right fun h' => h ⟨⟨h'.1, h'.2.1⟩, h'.2.2⟩]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- Alive at `j`: every earlier step was active with a draw in the box. -/
theorem empiricalStep_alive (g : GridNodes n) (γ : ℝ) (G : ℕ → Set (ι → ℝ)) (x : ℝ) (k₀ : ℕ)
    (z₀ : GridSpace ι n Ωs → ι → ℝ) (ω : GridSpace ι n Ωs) (j : ℕ)
    (h : (frozenSeq g γ G x k₀ z₀ ω j).1 = true) :
    ∀ t < j, frozenActive g γ G x k₀ z₀ t ω ∧ ∀ y, |drawAt ω (k₀ + t) y| ≤ x := by
  induction j with
  | zero => intro t ht; omega
  | succ j ih =>
    have hj : frozenActive g γ G x k₀ z₀ j ω ∧ ∀ y, |drawAt ω (k₀ + j) y| ≤ x := by
      by_contra hc
      rw [empiricalStep_stay g γ G x k₀ z₀ ω j hc] at h
      exact Bool.false_ne_true h
    intro t ht
    rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht | ht
    · exact ih hj.1.1 t ht
    · exact ht ▸ hj

omit [Fintype ι] in
/-- The draw of step `k` is measurable for the past at node `k + 1`. -/
theorem empiricalStep_drawAt_meas (k : ℕ) :
    Measurable[gridPast (k + 1)] (fun ω : GridSpace ι n Ωs => drawAt ω k) := by
  let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast (k + 1)
  by_cases h : k < n
  · simp only [drawAt, dite_eq_left h]
    exact Measurable.of_comap_le
      (le_sup_of_le_right (le_iSup₂_of_le (⟨k, h⟩ : Fin n) (Nat.lt_succ_self k) le_rfl))
  · simp only [drawAt, dite_eq_right h]
    exact measurable_const

/-- The box indicator is Borel. -/
theorem empiricalStep_boxInd_meas (x : ℝ) : Measurable (boxInd (ι := ι) x) := by
  have hS : MeasurableSet {w : ι → ℝ | ∀ y, |w y| ≤ x} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun y =>
      measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply y)) measurable_const
  unfold boxInd
  exact Measurable.ite hS measurable_const measurable_const

/-- The box `{w : |w_y| ≤ x for all y}` is a Borel set. -/
theorem empiricalStep_freeze_meas (x : ℝ) : MeasurableSet (gaussFreezeSet (ι := ι) x) := by
  have e : gaussFreezeSet (ι := ι) x = ⋂ y, {w | |w y| ≤ x} := by
    ext w
    simp [gaussFreezeSet]
  rw [e]
  exact MeasurableSet.iInter fun y =>
    measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply y)) measurable_const

/-- A box-truncated coordinate of a standard Gaussian vector has mean `0`. -/
theorem empiricalStep_integral_boxInd (x : ℝ) (y : ι) :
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

open scoped Classical in
/-- The frozen process whose guard depends on the history through a parameter `θ` measurable for
the past at the start node is adapted, and its active events are predictable. -/
theorem empiricalStep_adapted {Θ : Type*} [MeasurableSpace Θ] (g : GridNodes n) (γ : ℝ)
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
        empiricalStep_drawAt_meas (k₀ + m)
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
        by_cases h : (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).1 = true ∧
            (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).2 ∈ G (θ ω) (k₀ + m) ∧
            ∀ y, |drawAt ω (k₀ + m) y| ≤ x
        · rw [ite_eq_left h, empiricalStep_move g γ (G (θ ω)) x k₀ z₀ ω m ⟨h.1, h.2.1⟩ h.2.2]
        · rw [ite_eq_right h, empiricalStep_stay g γ (G (θ ω)) x k₀ z₀ ω m
            fun h' => h ⟨h'.1.1, h'.1.2, h'.2⟩]
      have halive : {ω | (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω (m + 1)).1 = true} =
          {ω : GridSpace ι n Ωs | (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).1 = true ∧
            (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).2 ∈ G (θ ω) (k₀ + m) ∧
            ∀ y, |drawAt ω (k₀ + m) y| ≤ x} := by
        ext ω
        change (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω (m + 1)).1 = true ↔ _
        by_cases h : (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).1 = true ∧
            (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).2 ∈ G (θ ω) (k₀ + m) ∧
            ∀ y, |drawAt ω (k₀ + m) y| ≤ x
        · rw [empiricalStep_move g γ (G (θ ω)) x k₀ z₀ ω m ⟨h.1, h.2.1⟩ h.2.2]
          exact iff_of_true rfl h
        · rw [empiricalStep_stay g γ (G (θ ω)) x k₀ z₀ ω m
            fun h' => h ⟨h'.1.1, h'.1.2, h'.2⟩]
          exact iff_of_false (by simp) h
      refine ⟨?_, halive ▸ hstep⟩
      rw [hval]
      exact Measurable.ite hstep
        (hZ.add (hdraw.const_smul (Real.sqrt (g.stepVarN γ (k₀ + m))))) hZ
  exact ⟨key.1, key.2.inter (hmem m _ key.1)⟩

end Frozen

/-! ### Partial derivatives, mean value bounds and Gaussian second moments -/

section Deriv

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The lower limit of the difference quotients of `f` at `Z` in the direction `e_y`. -/
def empiricalStep_pd (f : (ι → ℝ) → ℝ) (Z : ι → ℝ) (y : ι) : ℝ :=
  Filter.liminf (fun i : ℕ => ((i : ℝ) + 1) *
    (f (Z + (1 / ((i : ℝ) + 1)) • (Pi.single y 1 : ι → ℝ)) - f Z)) Filter.atTop

/-- Where `f` is differentiable, the lower limit of the difference quotients is the partial
derivative `∂_y f(Z)`. -/
theorem empiricalStep_pd_eq {f : (ι → ℝ) → ℝ} {Z : ι → ℝ} (hd : DifferentiableAt ℝ f Z)
    (y : ι) : empiricalStep_pd f Z y = fderiv ℝ f Z (Pi.single y 1) := by
  have hl : HasDerivAt (fun u : ℝ => Z + u • (Pi.single y 1 : ι → ℝ)) (Pi.single y 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single y 1 : ι → ℝ)).const_add Z
  have hd' : HasFDerivAt f (fderiv ℝ f Z)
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
  unfold empiricalStep_pd
  refine Filter.Tendsto.liminf_eq (h4.congr fun i => ?_)
  simp only [Function.comp_apply, zero_add, smul_eq_mul, one_div, inv_inv, zero_smul, add_zero]

omit [Fintype ι] in
/-- The lower limit of the difference quotients of a jointly Borel family is jointly Borel. -/
theorem empiricalStep_pd_meas {Θ : Type*} [MeasurableSpace Θ] (F : Θ → (ι → ℝ) → ℝ)
    (hF : Measurable fun p : Θ × (ι → ℝ) => F p.1 p.2) (y : ι) :
    Measurable fun p : Θ × (ι → ℝ) => empiricalStep_pd (F p.1) p.2 y := by
  unfold empiricalStep_pd
  refine Measurable.liminf fun i => measurable_const.mul (Measurable.sub ?_ hF)
  exact hF.comp (f := fun p : Θ × (ι → ℝ) =>
    (p.1, p.2 + (1 / ((i : ℝ) + 1)) • (Pi.single y 1 : ι → ℝ))) (by fun_prop)

/-- A linear functional on `ι → ℝ` in coordinates. -/
theorem empiricalStep_clm_apply (L : (ι → ℝ) →L[ℝ] ℝ) (ξ : ι → ℝ) :
    L ξ = ∑ y, L (Pi.single y 1) * ξ y := by
  have e : ξ = ∑ y, ξ y • (Pi.single y 1 : ι → ℝ) := by
    ext z
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [e]
  simp [map_sum, map_smul, mul_comm]

/-- A coordinate of a linear functional is at most its norm. -/
theorem empiricalStep_clm_coord (L : (ι → ℝ) →L[ℝ] ℝ) (y : ι) :
    |L (Pi.single y 1)| ≤ ‖L‖ := by
  have h := L.le_opNorm (Pi.single y 1)
  rw [Pi.norm_single, norm_one, mul_one, Real.norm_eq_abs] at h
  exact h

omit [DecidableEq ι] in
/-- Mean value bounds on a closed ball where `F` is `C³` with derivatives of orders `1`–`3` at
most `K`: the increment, the increment of the derivative, and the first-order remainder. -/
theorem empiricalStep_mvt {F : (ι → ℝ) → ℝ} {b : ι → ℝ} {r K : ℝ}
    (hcap : ∀ z ∈ Metric.closedBall b r, ContDiffAt ℝ 3 F z ∧
      ∀ i ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ i F z‖ ≤ K)
    {z : ι → ℝ} (hz : z ∈ Metric.closedBall b r) :
    |F z - F b| ≤ K * ‖z - b‖ ∧ ‖fderiv ℝ F z - fderiv ℝ F b‖ ≤ K * ‖z - b‖ ∧
      |F z - F b - fderiv ℝ F b (z - b)| ≤ K * r * ‖z - b‖ := by
  have hr : 0 ≤ r := dist_nonneg.trans (Metric.mem_closedBall.1 hz)
  have hb : b ∈ Metric.closedBall b r := Metric.mem_closedBall_self hr
  have hK : 0 ≤ K := (norm_nonneg _).trans ((hcap b hb).2 1 (by simp))
  have hd : ∀ z ∈ Metric.closedBall b r, DifferentiableAt ℝ F z := fun z hz =>
    (hcap z hz).1.differentiableAt (by norm_num)
  have hD : ∀ z ∈ Metric.closedBall b r, ‖fderiv ℝ F z‖ ≤ K := fun z hz => by
    rw [← norm_iteratedFDeriv_one]
    exact (hcap z hz).2 1 (by simp)
  have hdd : ∀ z ∈ Metric.closedBall b r, DifferentiableAt ℝ (fderiv ℝ F) z := fun z hz =>
    (((hcap z hz).1).fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
  have hDD : ∀ z ∈ Metric.closedBall b r, ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ K := fun z hz => by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact (hcap z hz).2 2 (by simp)
  have h1 := (convex_closedBall b r).norm_image_sub_le_of_norm_fderiv_le hd hD hb hz
  have h2 := (convex_closedBall b r).norm_image_sub_le_of_norm_fderiv_le hdd hDD hb hz
  have hzb : ‖z - b‖ ≤ r := by rw [← dist_eq_norm]; exact Metric.mem_closedBall.1 hz
  have hD' : ∀ z' ∈ Metric.closedBall b r, ‖fderiv ℝ F z' - fderiv ℝ F b‖ ≤ K * r :=
    fun z' hz' => by
      have := (convex_closedBall b r).norm_image_sub_le_of_norm_fderiv_le hdd hDD hb hz'
      refine this.trans (mul_le_mul_of_nonneg_left ?_ hK)
      rw [← dist_eq_norm]; exact Metric.mem_closedBall.1 hz'
  have h3 := (convex_closedBall b r).norm_image_sub_le_of_norm_fderiv_le' hd hD' hb hz
  rw [Real.norm_eq_abs] at h1 h3
  exact ⟨h1, h2, h3⟩

omit [DecidableEq ι] in
/-- Second moments `E g_i g_j = δ_ij` of `stdGauss ι`, with integrability. -/
theorem empiricalStep_gauss_pair [DecidableEq ι] (i j : ι) :
    Integrable (fun g : ι → ℝ => g i * g j) (stdGauss ι) ∧
      ∫ g, g i * g j ∂stdGauss ι = if i = j then 1 else 0 := by
  set f : ι → ℝ → ℝ := fun k y => (if k = i then y else 1) * (if k = j then y else 1) with hf
  have hprod : (fun g : ι → ℝ => g i * g j) = fun g => ∏ k, f k (g k) := by
    funext g
    simp only [hf]
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq']
    simp
  have hid : Integrable (fun y : ℝ => y) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hsq : Integrable (fun y : ℝ => y * y) (gaussianReal 0 1) := by
    simpa [sq] using (memLp_id_gaussianReal 2).integrable_sq
  have hint : ∀ k, Integrable (f k) (gaussianReal 0 1) := by
    intro k
    simp only [hf]
    split_ifs
    · exact hsq
    · simpa using hid
    · simpa using hid
    · simp
  have h2 : ∫ y, y * y ∂(gaussianReal 0 1) = 1 := by
    have hv := variance_of_integral_eq_zero (X := id) (μ := gaussianReal 0 1) aemeasurable_id
      integral_id_gaussianReal
    rw [variance_id_gaussianReal] at hv
    simpa [sq] using hv.symm
  unfold stdGauss
  refine ⟨hprod ▸ Integrable.fintype_prod hint, ?_⟩
  rw [hprod, integral_fintype_prod_eq_prod]
  by_cases hij : i = j
  · subst hij
    rw [Finset.prod_eq_single i (fun k _ hk => by simp [hf, hk]) (by simp)]
    simpa [hf] using h2
  · rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hf, hij, integral_id_gaussianReal])]
    simp [hij]

/-- The second moment of a linear form of a standard Gaussian vector:
`E(Σ_y L_y g_y)² = Σ_y L_y²`, with integrability. -/
theorem empiricalStep_gauss_sq (L : ι → ℝ) :
    Integrable (fun w : ι → ℝ => (∑ y, L y * w y) ^ 2) (stdGauss ι) ∧
      ∫ w, (∑ y, L y * w y) ^ 2 ∂stdGauss ι = ∑ y, L y ^ 2 := by
  have hexp : (fun w : ι → ℝ => (∑ y, L y * w y) ^ 2) =
      fun w => ∑ y, ∑ y', (L y * L y') * (w y * w y') := by
    funext w
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => by ring
  have hint : ∀ y y', Integrable (fun w : ι → ℝ => (L y * L y') * (w y * w y')) (stdGauss ι) :=
    fun y y' => (empiricalStep_gauss_pair y y').1.const_mul _
  rw [hexp]
  refine ⟨integrable_finsetSum _ fun y _ => integrable_finsetSum _ fun y' _ => hint y y', ?_⟩
  rw [integral_finsetSum _ fun y _ => integrable_finsetSum _ fun y' _ => hint y y']
  simp_rw [integral_finsetSum _ fun y' _ => hint _ y', integral_const_mul,
    (empiricalStep_gauss_pair _ _).2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, sq]

end Deriv

/-! ### One box-truncated Gaussian step of a sum of squares -/

section Expand

variable {ι : Type} [Fintype ι]

/-- The square sum `Σ_{i∈S} (X_i + F_i(z) − F_i(ζ))²` of the observables `F_i` shifted to the
values `X_i` at `ζ`. -/
def empiricalStep_sq {I : Type*} (S : Finset I) (F : I → (ι → ℝ) → ℝ) (ζ : ι → ℝ) (X : I → ℝ)
    (z : ι → ℝ) : ℝ :=
  ∑ i ∈ S, (X i + (F i z - F i ζ)) ^ 2

open scoped Classical in
/-- One box-truncated Gaussian step from `ζ`: `ζ + √v w` if `w` lies in the box of half-width
`x`, and `ζ` otherwise. -/
def empiricalStep_st (v x : ℝ) (ζ w : ι → ℝ) : ι → ℝ :=
  if w ∈ gaussFreezeSet x then ζ + Real.sqrt v • w else ζ

/-- The step lies in the closed ball of radius `√v x` about `ζ`. -/
theorem empiricalStep_st_mem (v : ℝ) {x : ℝ} (hx : 0 ≤ x) (ζ w : ι → ℝ) :
    empiricalStep_st v x ζ w ∈ Metric.closedBall ζ (Real.sqrt v * x) := by
  classical
  unfold empiricalStep_st
  split_ifs with hw
  · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg v)]
    refine mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hx).2 fun y => ?_)
      (Real.sqrt_nonneg v)
    rw [Real.norm_eq_abs]
    exact hw y
  · exact Metric.mem_closedBall_self (mul_nonneg (Real.sqrt_nonneg v) hx)

/-- The step is Borel in the draw. -/
theorem empiricalStep_st_meas (v x : ℝ) (ζ : ι → ℝ) :
    Measurable (empiricalStep_st v x ζ) := by
  classical
  unfold empiricalStep_st
  exact Measurable.ite (empiricalStep_freeze_meas x) (by fun_prop) measurable_const

open scoped Classical in
/-- One step of a square sum: for observables `F_i`, `i ∈ S`, that are `C³` with derivatives of
orders `1`–`3` at most `K` on the ball of radius `√v x` about `ζ`, and `|X_i| ≤ M`, the increment
of `Σ_i (X_i + F_i − F_i(ζ))²` minus its linear part `1_box √v Σ_y A_y w_y`,
`A_y = Σ_i 2X_i ∂_yF_i(ζ)`, is at most `|S|(2MK + K²)v x²` at every draw, and its Gaussian mean is
`Σ_i (2X_i I1_i + I2_i)` with `I1_i = (v/2)ΔF_i(ζ)` up to `K · taylorErr(|ι|, v, x)` and
`0 ≤ I2_i ≤ 2vΣ_y(∂_yF_i(ζ))² + 2K²(v x²)²`. -/
theorem empiricalStep_expand [DecidableEq ι] {I : Type*} (S : Finset I) (F : I → (ι → ℝ) → ℝ)
    (hFm : ∀ i, Measurable (F i)) (ζ : ι → ℝ) {v x K M : ℝ} (hv : 0 ≤ v) (hx : 1 ≤ x)
    (hcap : ∀ i ∈ S, ∀ z ∈ Metric.closedBall ζ (Real.sqrt v * x), ContDiffAt ℝ 3 (F i) z ∧
      ∀ j ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ j (F i) z‖ ≤ K)
    (X : I → ℝ) (hX : ∀ i ∈ S, |X i| ≤ M) (A : ι → ℝ)
    (hA : ∀ y, A y = ∑ i ∈ S, 2 * X i * fderiv ℝ (F i) ζ (Pi.single y 1)) :
    (∀ w, |empiricalStep_sq S F ζ X (empiricalStep_st v x ζ w) - empiricalStep_sq S F ζ X ζ -
        boxInd x w * Real.sqrt v * ∑ y, A y * w y| ≤
          S.card * (2 * M * K + K ^ 2) * (v * x ^ 2)) ∧
    ∃ I1 I2 : I → ℝ,
      ∫ w, (empiricalStep_sq S F ζ X (empiricalStep_st v x ζ w) - empiricalStep_sq S F ζ X ζ -
          boxInd x w * Real.sqrt v * ∑ y, A y * w y) ∂stdGauss ι =
        ∑ i ∈ S, (2 * X i * I1 i + I2 i) ∧
      ∀ i ∈ S, |I1 i - v / 2 * laplacianAt (F i) ζ| ≤ K * taylorErr (Fintype.card ι) v x ∧
        0 ≤ I2 i ∧ I2 i ≤ 2 * v * (∑ y, (fderiv ℝ (F i) ζ (Pi.single y 1)) ^ 2) +
          2 * K ^ 2 * (v * x ^ 2) ^ 2 := by
  have hprob : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  have hx0 : 0 ≤ x := by linarith
  set r := Real.sqrt v * x with hr
  have hr0 : 0 ≤ r := mul_nonneg (Real.sqrt_nonneg v) hx0
  have hrr : r ^ 2 = v * x ^ 2 := by rw [hr, mul_pow, Real.sq_sqrt hv]
  have hK : ∀ i ∈ S, 0 ≤ K := fun i hi =>
    (norm_nonneg _).trans ((hcap i hi ζ (Metric.mem_closedBall_self hr0)).2 1 (by simp))
  have hM : ∀ i ∈ S, 0 ≤ M := fun i hi => (abs_nonneg _).trans (hX i hi)
  set st := empiricalStep_st v x ζ with hstdef
  have hstm : Measurable st := empiricalStep_st_meas v x ζ
  have hball : ∀ w, st w ∈ Metric.closedBall ζ r := fun w => empiricalStep_st_mem v hx0 ζ w
  have hin : ∀ w, w ∈ gaussFreezeSet x → st w = ζ + Real.sqrt v • w := fun w hw => by
    simp only [hstdef, empiricalStep_st, hw, ite_true]
  have hout : ∀ w, w ∉ gaussFreezeSet x → st w = ζ := fun w hw => by
    simp only [hstdef, empiricalStep_st, hw, ite_false]
  have hboxin : ∀ w : ι → ℝ, w ∈ gaussFreezeSet x → boxInd x w = 1 := fun w hw => by
    simp only [boxInd]; exact ite_eq_left hw
  have hboxout : ∀ w : ι → ℝ, w ∉ gaussFreezeSet x → boxInd x w = 0 := fun w hw => by
    simp only [boxInd]; exact ite_eq_right hw
  -- the increments of the observables
  set D : I → (ι → ℝ) → ℝ := fun i w => F i (st w) - F i ζ with hD
  have hDm : ∀ i, Measurable (D i) := fun i => ((hFm i).comp hstm).sub measurable_const
  have hmvt : ∀ i ∈ S, ∀ w, |D i w| ≤ K * r ∧
      |D i w - fderiv ℝ (F i) ζ (st w - ζ)| ≤ K * r ^ 2 := fun i hi w => by
    obtain ⟨h1, -, h3⟩ := empiricalStep_mvt (hcap i hi) (hball w)
    have hn : ‖st w - ζ‖ ≤ r := by rw [← dist_eq_norm]; exact Metric.mem_closedBall.1 (hball w)
    refine ⟨h1.trans (mul_le_mul_of_nonneg_left hn (hK i hi)), h3.trans ?_⟩
    have h4 := mul_le_mul_of_nonneg_left hn (mul_nonneg (hK i hi) hr0)
    rw [hr] at h4 ⊢
    nlinarith [h4]
  have hsq : ∀ w, empiricalStep_sq S F ζ X (st w) - empiricalStep_sq S F ζ X ζ =
      ∑ i ∈ S, (2 * X i * D i w + D i w ^ 2) := fun w => by
    unfold empiricalStep_sq
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hD, sub_self, add_zero]
    ring
  have hlin : ∀ w, boxInd x w * Real.sqrt v * ∑ y, A y * w y =
      ∑ i ∈ S, 2 * X i * (boxInd x w * fderiv ℝ (F i) ζ (Real.sqrt v • w)) := fun w => by
    have e1 : ∑ y, A y * w y = ∑ i ∈ S, 2 * X i * fderiv ℝ (F i) ζ w := by
      simp only [hA, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [empiricalStep_clm_apply (fderiv ℝ (F i) ζ) w, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [e1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
    ring
  -- the pathwise bound
  have hpath : ∀ w, |empiricalStep_sq S F ζ X (st w) - empiricalStep_sq S F ζ X ζ -
      boxInd x w * Real.sqrt v * ∑ y, A y * w y| ≤ S.card * (2 * M * K + K ^ 2) * (v * x ^ 2) := by
    intro w
    rw [hsq, hlin, ← Finset.sum_sub_distrib, ← hrr]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ i ∈ S, |2 * X i * D i w + D i w ^ 2 -
        2 * X i * (boxInd x w * fderiv ℝ (F i) ζ (Real.sqrt v • w))| ≤
          (2 * M * K + K ^ 2) * r ^ 2 := fun i hi => by
      obtain ⟨h1, h2⟩ := hmvt i hi w
      by_cases hw : w ∈ gaussFreezeSet x
      · rw [hboxin w hw, one_mul]
        have e : st w - ζ = Real.sqrt v • w := by rw [hin w hw, add_sub_cancel_left]
        rw [e] at h2
        have e2 : 2 * X i * D i w + D i w ^ 2 - 2 * X i * fderiv ℝ (F i) ζ (Real.sqrt v • w) =
            2 * X i * (D i w - fderiv ℝ (F i) ζ (Real.sqrt v • w)) + D i w ^ 2 := by ring
        rw [e2]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_two, abs_pow]
        have h3 : |D i w| ^ 2 ≤ (K * r) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        have h4 : 2 * |X i| * |D i w - fderiv ℝ (F i) ζ (Real.sqrt v • w)| ≤
            2 * M * (K * r ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hX i hi) zero_le_two) h2 (abs_nonneg _)
            (mul_nonneg zero_le_two (hM i hi))
        nlinarith
      · have hD0 : D i w = 0 := by simp only [hD, hout w hw, sub_self]
        rw [hboxout w hw, hD0, zero_mul]
        simp only [mul_zero, zero_pow two_ne_zero, add_zero, sub_self, abs_zero]
        exact mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg zero_le_two (hM i hi)) (hK i hi))
          (sq_nonneg K)) (sq_nonneg r)
    refine (Finset.sum_le_sum hterm).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  refine ⟨hpath, fun i => ∫ w, D i w ∂stdGauss ι, fun i => ∫ w, D i w ^ 2 ∂stdGauss ι, ?_, ?_⟩
  · -- the integral splits
    have hDint : ∀ i ∈ S, Integrable (D i) (stdGauss ι) := fun i hi =>
      Integrable.of_bound (hDm i).aestronglyMeasurable (K * r)
        (ae_of_all _ fun w => (Real.norm_eq_abs _).le.trans (hmvt i hi w).1)
    have hD2int : ∀ i ∈ S, Integrable (fun w => D i w ^ 2) (stdGauss ι) := fun i hi =>
      Integrable.of_bound ((hDm i).pow_const 2).aestronglyMeasurable ((K * r) ^ 2)
        (ae_of_all _ fun w => by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hmvt i hi w).1 2)
    have hLint : Integrable (fun w => boxInd x w * Real.sqrt v * ∑ y, A y * w y) (stdGauss ι) := by
      refine Integrable.of_bound (((empiricalStep_boxInd_meas x).mul_const _).mul
        (Finset.measurable_sum _ fun y _ => measurable_const.mul (measurable_pi_apply y))
          ).aestronglyMeasurable (Real.sqrt v * ∑ y, |A y| * x) (ae_of_all _ fun w => ?_)
      rw [Real.norm_eq_abs]
      by_cases hw : w ∈ gaussFreezeSet x
      · rw [hboxin w hw, one_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg v)]
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun y _ => ?_)) (Real.sqrt_nonneg v)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hw y) (abs_nonneg _)
      · rw [hboxout w hw, zero_mul, zero_mul, abs_zero]
        exact mul_nonneg (Real.sqrt_nonneg v)
          (Finset.sum_nonneg fun y _ => mul_nonneg (abs_nonneg _) hx0)
    have hL0 : ∫ w, boxInd x w * Real.sqrt v * ∑ y, A y * w y ∂stdGauss ι = 0 := by
      have hint2 : ∀ y, Integrable (fun w : ι → ℝ => boxInd x w * w y) (stdGauss ι) := fun y => by
        refine Integrable.of_bound
          ((empiricalStep_boxInd_meas x).mul (measurable_pi_apply y)).aestronglyMeasurable
          x (ae_of_all _ fun w => ?_)
        rw [Real.norm_eq_abs]
        by_cases hw : w ∈ gaussFreezeSet x
        · rw [hboxin w hw, one_mul]; exact hw y
        · rw [hboxout w hw, zero_mul, abs_zero]; exact hx0
      have e2 : (fun w : ι → ℝ => boxInd x w * Real.sqrt v * ∑ y, A y * w y) =
          fun w => ∑ y, (Real.sqrt v * A y) * (boxInd x w * w y) := funext fun w => by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring
      rw [e2, integral_finsetSum _ fun y _ => (hint2 y).const_mul _]
      exact Finset.sum_eq_zero fun y _ => by
        rw [integral_const_mul, empiricalStep_integral_boxInd, mul_zero]
    have e3 : (fun w => empiricalStep_sq S F ζ X (empiricalStep_st v x ζ w) -
        empiricalStep_sq S F ζ X ζ - boxInd x w * Real.sqrt v * ∑ y, A y * w y) =
        fun w => (∑ i ∈ S, (2 * X i * D i w + D i w ^ 2)) -
          boxInd x w * Real.sqrt v * ∑ y, A y * w y := funext fun w => by rw [← hsq w]
    have hTi : ∀ i ∈ S, Integrable (fun w => 2 * X i * D i w + D i w ^ 2) (stdGauss ι) :=
      fun i hi => ((hDint i hi).const_mul _).add (hD2int i hi)
    have hT : Integrable (fun w => ∑ i ∈ S, (2 * X i * D i w + D i w ^ 2)) (stdGauss ι) :=
      integrable_finsetSum _ hTi
    rw [e3, integral_sub hT hLint, hL0, sub_zero, integral_finsetSum _ hTi]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [integral_add ((hDint i hi).const_mul _) (hD2int i hi), integral_const_mul]
  · intro i hi
    have hKi := hK i hi
    refine ⟨?_, integral_nonneg fun w => sq_nonneg _, ?_⟩
    · -- the Gaussian step of one observable
      set U : Set (ι → ℝ) := {z | ContDiffAt ℝ 3 (F i) z} with hUdef
      have hU : IsOpen U := isOpen_iff_mem_nhds.2 fun z hz =>
        (show ContDiffAt ℝ 3 (F i) z from hz).eventually (by decide)
      have hF3 : ContDiffOn ℝ 3 (F i) U := fun z hz =>
        (show ContDiffAt ℝ 3 (F i) z from hz).contDiffWithinAt
      have hsub : Metric.closedBall ζ r ⊆ U := fun z hz => (hcap i hi z hz).1
      have hT := gaussStep_taylor hU hF3 ζ hv hx hsub fun z hz => (hcap i hi z hz).2
      have hFst : ∀ w, F i (st w) =
          if w ∈ gaussFreezeSet x then F i (ζ + Real.sqrt v • w) else F i ζ := fun w => by
        by_cases hw : w ∈ gaussFreezeSet x
        · rw [hin w hw, ite_eq_left hw]
        · rw [hout w hw, ite_eq_right hw]
      have hFint : Integrable (fun w => F i (st w)) (stdGauss ι) := by
        refine Integrable.of_bound ((hFm i).comp hstm).aestronglyMeasurable (K * r + |F i ζ|)
          (ae_of_all _ fun w => ?_)
        rw [Real.norm_eq_abs]
        have := (hmvt i hi w).1
        have h2 := abs_sub_abs_le_abs_sub (F i (st w)) (F i ζ)
        simp only [hD] at this
        linarith
      have e : ∫ w, D i w ∂stdGauss ι = (∫ w, F i (st w) ∂stdGauss ι) - F i ζ := by
        simp only [hD]
        rw [integral_sub hFint (integrable_const _), integral_const, probReal_univ, one_smul]
      dsimp only
      rw [e]
      simp only [hFst]
      exact hT
    · -- the quadratic part
      have hbnd : ∀ w, D i w ^ 2 ≤ 2 * v * (∑ y, fderiv ℝ (F i) ζ (Pi.single y 1) * w y) ^ 2 +
          2 * K ^ 2 * (v * x ^ 2) ^ 2 := fun w => by
        by_cases hw : w ∈ gaussFreezeSet x
        · have h2 := (hmvt i hi w).2
          have e : st w - ζ = Real.sqrt v • w := by rw [hin w hw, add_sub_cancel_left]
          rw [e, map_smul, smul_eq_mul, empiricalStep_clm_apply (fderiv ℝ (F i) ζ) w] at h2
          set L := ∑ y, fderiv ℝ (F i) ζ (Pi.single y 1) * w y
          have hL2 : (Real.sqrt v * L) ^ 2 = v * L ^ 2 := by rw [mul_pow, Real.sq_sqrt hv]
          have h3 := abs_le.1 h2
          have h4 : (D i w - Real.sqrt v * L) ^ 2 ≤ (K * r ^ 2) ^ 2 :=
            sq_le_sq' h3.1 h3.2
          have h5 : (K * r ^ 2) ^ 2 = K ^ 2 * (v * x ^ 2) ^ 2 := by rw [hrr]; ring
          nlinarith [sq_nonneg (D i w - 2 * (Real.sqrt v * L))]
        · have hD0 : D i w = 0 := by simp only [hD, hout w hw, sub_self]
          rw [hD0]
          have h1 := sq_nonneg (∑ y, fderiv ℝ (F i) ζ (Pi.single y 1) * w y)
          have h2 := sq_nonneg (v * x ^ 2)
          have h3 := sq_nonneg K
          rw [zero_pow two_ne_zero]
          exact add_nonneg (mul_nonneg (mul_nonneg zero_le_two hv) h1)
            (mul_nonneg (mul_nonneg zero_le_two h3) h2)
      have hG := empiricalStep_gauss_sq (fun y => fderiv ℝ (F i) ζ (Pi.single y 1))
      have hD2int : Integrable (fun w => D i w ^ 2) (stdGauss ι) :=
        Integrable.of_bound ((hDm i).pow_const 2).aestronglyMeasurable ((K * r) ^ 2)
          (ae_of_all _ fun w => by
            rw [Real.norm_eq_abs, abs_pow]
            exact pow_le_pow_left₀ (abs_nonneg _) (hmvt i hi w).1 2)
      dsimp only
      calc ∫ w, D i w ^ 2 ∂stdGauss ι
          ≤ ∫ w, (2 * v * (∑ y, fderiv ℝ (F i) ζ (Pi.single y 1) * w y) ^ 2 +
              2 * K ^ 2 * (v * x ^ 2) ^ 2) ∂stdGauss ι :=
            integral_mono hD2int ((hG.1.const_mul _).add (integrable_const _)) hbnd
        _ = _ := by
            rw [integral_add (hG.1.const_mul _) (integrable_const _), integral_const_mul, hG.2,
              integral_const, probReal_univ, one_smul]

end Expand

/-! ### Centering one step given the past -/

section Center

variable {ι : Type} [Fintype ι] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- Centering one step: for an observable `f(Y, g_k)`, bounded along `Y`, of a past-measurable `Y`
and the draw of step `k < n`, the Gaussian mean `c = ∫ f(Y, w) dw` is past-measurable and bounded,
and `f(Y, g_k) − c` is measurable for the past at `k + 1` with conditional mean `0` given the past
at `k`. -/
theorem empiricalStep_center (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    {k : ℕ} (hk : k < n) {β : Type*} [MeasurableSpace β] (Y : GridSpace ι n Ωs → β)
    (hY : Measurable[gridPast k] Y) (f : β → (ι → ℝ) → ℝ) (hf : Measurable (Function.uncurry f))
    {b : ℝ} (hb : ∀ ω w, |f (Y ω) w| ≤ b) :
    Measurable[gridPast k] (fun ω => ∫ w, f (Y ω) w ∂stdGauss ι) ∧
      (∀ ω, |∫ w, f (Y ω) w ∂stdGauss ι| ≤ b) ∧
      Measurable[gridPast (k + 1)]
        (fun ω => f (Y ω) (drawAt ω k) - ∫ w, f (Y ω) w ∂stdGauss ι) ∧
      (gridMeasure P)[fun ω => f (Y ω) (drawAt ω k) - ∫ w, f (Y ω) w ∂stdGauss ι |
        gridPast k] =ᵐ[gridMeasure P] 0 := by
  have hprob : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := ι) P) := by unfold gridMeasure; infer_instance
  have hcm : Measurable fun y => ∫ w, f y w ∂stdGauss ι :=
    (hf.stronglyMeasurable.integral_prod_right (ν := stdGauss ι)).measurable
  have hc : Measurable[gridPast k] (fun ω => ∫ w, f (Y ω) w ∂stdGauss ι) := hcm.comp hY
  have hcb : ∀ ω, |∫ w, f (Y ω) w ∂stdGauss ι| ≤ b := fun ω => by
    have h := norm_integral_le_of_norm_le_const (μ := stdGauss ι) (f := fun w => f (Y ω) w)
      (C := b) (ae_of_all _ fun w => (Real.norm_eq_abs _).le.trans (hb ω w))
    rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h
  have hle := gridPast_mono (ι := ι) (n := n) (Ωs := Ωs) (Nat.le_succ k)
  have hd : ∀ ω : GridSpace ι n Ωs, drawAt ω k = ω.2.1 ⟨k, hk⟩ := fun ω => dite_eq_left hk
  have hG : Measurable fun ω : GridSpace ι n Ωs => ω.2.1 ⟨k, hk⟩ :=
    (measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)
  have hFm : Measurable[gridPast (k + 1)] (fun ω => f (Y ω) (drawAt ω k)) :=
    hf.comp ((hY.mono hle le_rfl).prodMk (empiricalStep_drawAt_meas k))
  refine ⟨hc, hcb, hFm.sub (hc.mono hle le_rfl), ?_⟩
  have hFint : Integrable (fun ω => f (Y ω) (drawAt ω k)) (gridMeasure P) :=
    Integrable.of_bound (hFm.mono (gridPast_le _) le_rfl).aestronglyMeasurable b
      (ae_of_all _ fun ω => (Real.norm_eq_abs _).le.trans (hb _ _))
  have hcint : Integrable (fun ω => ∫ w, f (Y ω) w ∂stdGauss ι) (gridMeasure P) :=
    Integrable.of_bound (hc.mono (gridPast_le _) le_rfl).aestronglyMeasurable b
      (ae_of_all _ fun ω => (Real.norm_eq_abs _).le.trans (hcb ω))
  have hfr := grid_freeze P ⟨k, hk⟩ Y hY f hf
    (by simpa only [hd] using hFint)
  refine (condExp_sub hFint hcint _).trans ?_
  rw [condExp_of_stronglyMeasurable (gridPast_le _) hc.stronglyMeasurable hcint]
  simp only [hd]
  filter_upwards [hfr] with ω hω
  rw [Pi.sub_apply, hω, sub_self, Pi.zero_apply]

end Center

/-! ### Real and imaginary parts of derivatives -/

section Parts

/-- The first derivative commutes with a real-linear functional `L : ℂ → ℝ`. -/
theorem empiricalStep_fderiv_clm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (L : ℂ →L[ℝ] ℝ) {f : X → ℂ} {Z : X} (hf : DifferentiableAt ℝ f Z) (w : X) :
    fderiv ℝ (fun Z' => L (f Z')) Z w = L (fderiv ℝ f Z w) := by
  have h := L.hasFDerivAt.comp Z hf.hasFDerivAt
  have e : (fun Z' => L (f Z')) = L ∘ f := rfl
  rw [e, h.fderiv]
  rfl

/-- The second derivative commutes with a real-linear functional `L : ℂ → ℝ`. -/
theorem empiricalStep_iter_clm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (L : ℂ →L[ℝ] ℝ) {f : X → ℂ} {Z : X} (hf : ContDiffAt ℝ 2 f Z) (w : Fin 2 → X) :
    iteratedFDeriv ℝ 2 (fun Z' => L (f Z')) Z w = L (iteratedFDeriv ℝ 2 f Z w) := by
  have h := ContinuousLinearMap.iteratedFDeriv_comp_left L hf (i := 2) le_rfl
  have e : (fun Z' => L (f Z')) = L ∘ f := rfl
  rw [e, h]
  rfl

/-- The time derivative commutes with a real-linear functional `L : ℂ → ℝ`. -/
theorem empiricalStep_deriv_clm (L : ℂ →L[ℝ] ℝ) {φ : ℝ → ℂ} {s : ℝ}
    (hφ : DifferentiableAt ℝ φ s) : deriv (fun s' => L (φ s')) s = L (deriv φ s) :=
  (L.hasFDerivAt.comp_hasDerivAt s hφ.hasDerivAt).deriv

end Parts

/-! ### Rates at a guard point -/

section Rates

variable {l : ℕ} [NeZero l]

omit [NeZero l] in
/-- A real symmetric base matrix shifted by a real diagonal is Hermitian with real entries. -/
theorem empiricalStep_herm {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    (Z : Site l → ℝ) : (respHam' H0 Z).IsHermitian ∧ ∀ x z, (respHam' H0 Z x z).im = 0 := by
  refine ⟨hH.1.add (isHermitian_diagonal_of_self_adjoint _
    (funext fun x => Complex.conj_ofReal (Z x))), fun x z => ?_⟩
  rw [respHam', Matrix.add_apply, Complex.add_im]
  have h2 : (diagonal (fun x => ((Z x : ℝ) : ℂ)) x z).im = 0 := by
    by_cases h : x = z
    · subst h
      simp
    · simp [diagonal_apply_ne _ h]
  rw [hH.2 x z, h2, add_zero]

/-- The real and imaginary parts of the root field `ν_b(·, s)` are smooth at a state of the domain,
jointly and in each variable. -/
theorem empiricalStep_smooth {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) {E γ : ℝ}
    (hγ : 0 < γ) {Z : Site l → ℝ} {s : ℝ} (hp : (Z, s) ∈ rootDomain' H0 E γ) (b : Site l) :
    ContDiffAt ℝ 3 (fun Z' => rootField' H0 E γ (Z', s) b) Z ∧
      DifferentiableAt ℝ (fun s' => rootField' H0 E γ (Z, s') b) s := by
  obtain ⟨ho, hs⟩ := (rootField_smooth' (l := l) E γ hγ).1 H0 hH
  have h1 : ContDiffAt ℝ 3 (fun p' => rootField' H0 E γ p' b) (Z, s) :=
    (contDiffAt_pi.1 (hs.contDiffAt (ho.mem_nhds hp)) b).of_le
      (by exact WithTop.coe_le_coe.mpr le_top)
  refine ⟨h1.comp Z (contDiff_id.prodMk contDiff_const).contDiffAt, ?_⟩
  exact (h1.differentiableAt (by norm_num)).comp s
    ((differentiable_const _).prodMk differentiable_id).differentiableAt

/-- The real (`e = true`) or imaginary (`e = false`) part of the root field `ν_b(Z, s)` of
`H₀ + diag Z`, for `i = (b, e)`. -/
def empiricalStep_F (H0 : Matrix (Site l) (Site l) ℂ) (E γ s : ℝ) (i : Site l × Bool)
    (Z : Site l → ℝ) : ℝ :=
  if i.2 then (rootField' H0 E γ (Z, s) i.1).re else (rootField' H0 E γ (Z, s) i.1).im

/-- The rates at a state `(Z, s)` of the domain satisfying the guard at order `8`, for the real
and imaginary parts `F_{b,e}(s, ·)` of `ν_b(·, s)` (`e = true`: real part): the bracket bound
from (5.36), the noise bound from (5.32) and the mass cap, and the
drift bound from (5.14) on squares of side `R ≥ ρ₀ℓ`, with `𝔪 = 1/γ`. -/
theorem empiricalStep_rates (q J Ac KV C8 ρ₀ : ℝ) (hq : 0 < q ∧ q < 1) (hJ : 1 ≤ J)
    (hA : 1 ≤ Ac) (hρ₀ : 0 < ρ₀) (hρ₁ : ρ₀ ≤ 1) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ), RealSym H0 →
      ∀ (E γ : ℝ) (Z : Site l → ℝ) (s : ℝ), 0 < γ → (Z, s) ∈ rootDomain' H0 E γ →
      RespGuard (stateData' H0 E γ (Z, s)) q J Ac KV C8 8 →
      (∀ c : Site l × Bool → ℝ,
        ∑ y, (∑ i, c i * fderiv ℝ (empiricalStep_F H0 E γ s i) Z (Pi.single y 1)) ^ 2 ≤
        q ^ 2 * γ / ((1 - q) ^ 2 * remVar γ s * (stateData' H0 E γ (Z, s)).h) *
          ∑ i, c i ^ 2) ∧
      ∀ (o : Site l) (R : ℕ), ρ₀ ≤ R * Real.sqrt (stateData' H0 E γ (Z, s)).h →
        (∑ i ∈ sqrW o.1 o.2 R ×ˢ Finset.univ,
          ∑ y, (fderiv ℝ (empiricalStep_F H0 E γ s i) Z (Pi.single y 1)) ^ 2 ≤
          max KV 0 * J / ((1 - q) ^ 2 * ρ₀ ^ 2) * R ^ 2 * γ / remVar γ s) ∧
        ∑ i ∈ sqrW o.1 o.2 R ×ˢ Finset.univ,
          (deriv (fun s' => empiricalStep_F H0 E γ s' i Z) s +
            remVar γ s / 2 * laplacianAt (empiricalStep_F H0 E γ s i) Z) ^ 2 ≤
            (C₁ * R * γ) ^ 2 := by
  obtain ⟨Csq, hCsq, hsd⟩ := resp_squareDrift q J Ac KV C8 ρ₀ ⟨hq.1.le, hq.2⟩ hJ hA hρ₀
  have h1q : 0 < 1 - q := by linarith [hq.2]
  have hJ0 : 0 ≤ J := by linarith
  refine ⟨2 * Csq * J ^ (3 / 4 : ℝ) * Ac, by positivity, ?_⟩
  intro l _ H0 hH E γ Z s hγ hp hguard
  set d := stateData' H0 E γ (Z, s) with hd
  have hp' := hp
  obtain ⟨ν, q', hν⟩ := hp'
  have hrf : rootField' H0 E γ (Z, s) = ν := (rootField_eq' hH hν hγ).2
  have hβ : d.β = remVar γ s := rfl
  have hβ0 : 0 < d.β := mul_pos hγ (Real.exp_pos _)
  have hm : d.m = 1 / γ := rfl
  have hm0 : 0 < d.m := by rw [hm]; positivity
  have hνd : IsPositiveRoot (respHam' H0 Z) E d.β d.ν := by
    change IsPositiveRoot (respHam' H0 Z) E (remVar γ s) (rootField' H0 E γ (Z, s))
    rw [hrf]
    exact hν.1
  have hy : ∀ b, 0 < d.y b := fun b => hνd.2.2 b
  have hh0 : 0 < d.h := div_pos hβ0 hm0
  have hG : d.G = (fieldPencil (respHam' H0 Z) E d.β d.ν)⁻¹ := rfl
  have hherm := empiricalStep_herm hH Z
  obtain ⟨-, hwf, hwu, -⟩ := resp_white hherm.1 hherm.2 d hm0 hβ0 hνd hG ⟨hq.1.le, hq.2⟩
    hguard.1
  -- derivatives of the real and imaginary parts
  set D : Site l → Site l → ℂ := fun y b =>
    fderiv ℝ (fun Z' => rootField' H0 E γ (Z', s) b) Z (Pi.single y 1) with hD
  have hsm := fun b => empiricalStep_smooth hH hγ hp b
  have hpart : ∀ (i : Site l × Bool) y, fderiv ℝ (empiricalStep_F H0 E γ s i) Z (Pi.single y 1) =
        if i.2 then (D y i.1).re else (D y i.1).im := fun i y => by
    rcases i with ⟨b, e⟩
    cases e
    · exact empiricalStep_fderiv_clm Complex.imCLM
        (((hsm b).1).differentiableAt (by norm_num)) _
    · exact empiricalStep_fderiv_clm Complex.reCLM
        (((hsm b).1).differentiableAt (by norm_num)) _
  -- the noise coefficients `√β D = y u`
  have hnoise : ∀ y b, D y b = ((d.y b / Real.sqrt d.β : ℝ) : ℂ) * d.u y b := fun y b => by
    have h := (rootField_response' hH hγ hp y b).1
    simp only [noiseCoef] at h
    have hs0 : (Real.sqrt d.β : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 hβ0).ne'
    have h' : (Real.sqrt d.β : ℂ) * D y b = ((d.y b : ℝ) : ℂ) * d.u y b := h
    have e : D y b = (Real.sqrt d.β : ℂ)⁻¹ * (((d.y b : ℝ) : ℂ) * d.u y b) := by
      rw [← h']
      field_simp
    rw [e]
    push_cast
    ring
  have hsqD : ∀ y b, ‖D y b‖ ^ 2 = d.y b ^ 2 * ‖d.u y b‖ ^ 2 / d.β := fun y b => by
    rw [hnoise, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, div_pow,
      Real.sq_sqrt hβ0.le]
    ring
  have hreim : ∀ z : ℂ, z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := fun z => by
    linarith [Complex.sq_norm_sub_sq_re z]
  -- the row bound with `J₀ ≤ J`
  have hu : ∀ b, ∑ y, ‖d.u y b‖ ^ 2 ≤ J * γ / (1 - q) ^ 2 := fun b => by
    have hJb : ∑ b', d.mass b' * d.D b b' ^ 2 ≤ J := by
      refine le_trans ?_ hguard.2.1
      have hle := le_ciSup (Finite.bddAbove_range fun a => ∑ b', d.mass b' * d.rho a b' ^ (2 * 0) *
        d.D a b' ^ 2) b
      simpa [RespData.J] using hle
    refine (hwu b).trans ?_
    rw [hm, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (∑ b', d.mass b' * d.D b b' ^ 2) * (1 - q) ^ 2 ≤ J * (1 - q) ^ 2 :=
      mul_le_mul_of_nonneg_right hJb (sq_nonneg _)
    field_simp
    nlinarith
  refine ⟨fun c => ?_, fun o R hR => ⟨?_, ?_⟩⟩
  · -- the bracket bound
    set cc : Site l → ℂ := fun b => (c (b, true) : ℂ) + (c (b, false) : ℂ) * Complex.I with hcc
    set f : Site l → ℂ := fun b => (starRingEnd ℂ) (cc b) / ((d.h * d.y b : ℝ) : ℂ) with hf
    have hrow : ∀ y, ∑ i, c i * fderiv ℝ (empiricalStep_F H0 E γ s i) Z (Pi.single y 1) =
          (1 / Real.sqrt d.β) * (∑ b, (d.mass b : ℂ) * f b * d.u y b).re := fun y => by
      simp only [hpart]
      rw [Fintype.sum_prod_type (f := fun i : Site l × Bool => c i * if i.2 then (D y i.1).re
        else (D y i.1).im)]
      simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
      rw [Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hyb := (hy b).ne'
      have e1 : (d.mass b : ℂ) * f b * d.u y b =
          ((d.y b : ℝ) : ℂ) * ((starRingEnd ℂ) (cc b) * d.u y b) := by
        simp only [hf, RespData.mass]
        push_cast
        have : (d.h : ℂ) ≠ 0 := by exact_mod_cast hh0.ne'
        have : (d.y b : ℂ) ≠ 0 := by exact_mod_cast hyb
        field_simp
      rw [e1, hnoise, Complex.re_ofReal_mul]
      simp only [hcc, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.add_re, Complex.add_im,
        Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
      field_simp
      ring
    have hbd : ∀ y, (∑ i, c i * fderiv ℝ (empiricalStep_F H0 E γ s i) Z (Pi.single y 1)) ^ 2 ≤
          ‖∑ b, (d.mass b : ℂ) * f b * d.u y b‖ ^ 2 / d.β := fun y => by
      rw [hrow, mul_pow, div_pow, one_pow, Real.sq_sqrt hβ0.le, one_div_mul_eq_div]
      refine div_le_div_of_nonneg_right ?_ hβ0.le
      have h := Complex.abs_re_le_norm (∑ b, (d.mass b : ℂ) * f b * d.u y b)
      have h0 := abs_nonneg (∑ b, (d.mass b : ℂ) * f b * d.u y b).re
      rw [← sq_abs]
      exact pow_le_pow_left₀ h0 h 2
    have hmf : ∑ b, d.mass b * ‖f b‖ ^ 2 = (∑ i, c i ^ 2) / d.h := by
      rw [Fintype.sum_prod_type (f := fun i : Site l × Bool => c i ^ 2), Finset.sum_div]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [Fintype.sum_bool]
      have hyb := (hy b).ne'
      simp only [hf, RespData.mass, norm_div, Complex.norm_real, Real.norm_eq_abs, RCLike.norm_conj,
        div_pow, sq_abs]
      have hn : ‖cc b‖ ^ 2 = c (b, true) ^ 2 + c (b, false) ^ 2 := by
        rw [← hreim]
        simp [hcc]
      rw [hn]
      field_simp
    refine (Finset.sum_le_sum fun y _ => hbd y).trans ?_
    rw [← Finset.sum_div]
    refine (div_le_div_of_nonneg_right (hwf f) hβ0.le).trans_eq ?_
    rw [hmf, hm, ← hβ]
    field_simp
  · -- the noise bound
    have hcap := hguard.2.2.2.2.1 o (max (R * Real.sqrt d.h) 1) (le_max_right _ _)
    have hKV : 0 ≤ max KV 0 := le_max_right _ _
    have hsub : ∑ b ∈ sqrW o.1 o.2 R, d.mass b ≤
        ∑ b, (if d.rho o b ≤ max (R * Real.sqrt d.h) 1 then d.mass b else 0) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun b hb => ?_)
        fun b _ _ => mul_nonneg hh0.le (sq_nonneg _)
      simp only [sqrW, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      refine le_trans ?_ (le_max_left _ _)
      unfold RespData.rho
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      have : torusDist o b ≤ R := by
        unfold torusDist cyclicDist
        exact max_le ((min_le_right _ _).trans hb.1.le) ((min_le_right _ _).trans hb.2.le)
      exact_mod_cast this
    have hR2 : max (R * Real.sqrt d.h) 1 ^ 2 ≤ R ^ 2 * d.h / ρ₀ ^ 2 := by
      have hsh := Real.sq_sqrt hh0.le
      have hρ2 : ρ₀ ^ 2 ≤ (R * Real.sqrt d.h) ^ 2 :=
        pow_le_pow_left₀ hρ₀.le hR 2
      rw [le_div_iff₀ (by positivity)]
      rcases le_total (R * Real.sqrt d.h) 1 with h | h
      · rw [max_eq_right h, one_pow, one_mul]
        nlinarith
      · rw [max_eq_left h]
        have : (R * Real.sqrt d.h) ^ 2 = R ^ 2 * d.h := by rw [mul_pow, hsh]
        rw [this]
        have hρ1 : ρ₀ ^ 2 ≤ 1 := by nlinarith
        nlinarith [mul_nonneg (sq_nonneg (R : ℝ)) hh0.le]
    have hy2 : ∑ b ∈ sqrW o.1 o.2 R, d.y b ^ 2 ≤ max KV 0 * R ^ 2 / ρ₀ ^ 2 := by
      have e : ∑ b ∈ sqrW o.1 o.2 R, d.y b ^ 2 = (∑ b ∈ sqrW o.1 o.2 R, d.mass b) / d.h := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun b _ => by simp only [RespData.mass]; field_simp
      rw [e, div_le_iff₀ hh0]
      calc _ ≤ KV * max (R * Real.sqrt d.h) 1 ^ 2 := hsub.trans hcap
        _ ≤ max KV 0 * max (R * Real.sqrt d.h) 1 ^ 2 :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
        _ ≤ max KV 0 * (R ^ 2 * d.h / ρ₀ ^ 2) := mul_le_mul_of_nonneg_left hR2 hKV
        _ = _ := by ring
    rw [Finset.sum_product]
    simp only [Fintype.sum_bool, hpart, ite_true, Bool.false_eq_true, ite_false]
    have e : ∀ b, (∑ y, (D y b).re ^ 2) + ∑ y, (D y b).im ^ 2 =
        d.y b ^ 2 * (∑ y, ‖d.u y b‖ ^ 2) / d.β := fun b => by
      rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun y _ => by rw [hreim, hsqD]
    simp only [e]
    calc ∑ b ∈ sqrW o.1 o.2 R, d.y b ^ 2 * (∑ y, ‖d.u y b‖ ^ 2) / d.β
        ≤ ∑ b ∈ sqrW o.1 o.2 R, d.y b ^ 2 * (J * γ / (1 - q) ^ 2) / d.β :=
          Finset.sum_le_sum fun b _ => div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hu b) (sq_nonneg _)) hβ0.le
      _ = (∑ b ∈ sqrW o.1 o.2 R, d.y b ^ 2) * (J * γ / (1 - q) ^ 2) / d.β := by
          rw [Finset.sum_mul, Finset.sum_div]
      _ ≤ max KV 0 * R ^ 2 / ρ₀ ^ 2 * (J * γ / (1 - q) ^ 2) / d.β :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hy2 (by positivity)) hβ0.le
      _ = _ := by rw [← hβ]; field_simp
  · -- the drift bound
    have hgen : ∀ b, deriv (fun s' => rootField' H0 E γ (Z, s') b) s +
        ((remVar γ s / 2 : ℝ) : ℂ) * ∑ j, iteratedFDeriv ℝ 2
          (fun Z' => rootField' H0 E γ (Z', s) b) Z (fun _ => Pi.single j 1) =
          ((d.y b : ℝ) : ℂ) * d.v b := fun b => (rootField_response' hH hγ hp b b).2
    have hgi : ∀ (i : Site l × Bool), deriv (fun s' => empiricalStep_F H0 E γ s' i Z) s +
        remVar γ s / 2 * laplacianAt (empiricalStep_F H0 E γ s i) Z =
          if i.2 then (((d.y i.1 : ℝ) : ℂ) * d.v i.1).re
          else (((d.y i.1 : ℝ) : ℂ) * d.v i.1).im := fun i => by
      rcases i with ⟨b, e⟩
      have h2 : ContDiffAt ℝ 2 (fun Z' => rootField' H0 E γ (Z', s) b) Z :=
        ((hsm b).1).of_le (by norm_num)
      cases e
      · have hd1 : deriv (fun s' => empiricalStep_F H0 E γ s' (b, false) Z) s =
            (deriv (fun s' => rootField' H0 E γ (Z, s') b) s).im :=
          empiricalStep_deriv_clm Complex.imCLM (hsm b).2
        have hl1 : laplacianAt (empiricalStep_F H0 E γ s (b, false)) Z = ∑ j, (iteratedFDeriv ℝ 2
            (fun Z' => rootField' H0 E γ (Z', s) b) Z (fun _ => Pi.single j 1)).im := by
          have hfe : empiricalStep_F H0 E γ s (b, false) =
              fun Z' => Complex.imCLM (rootField' H0 E γ (Z', s) b) := rfl
          unfold laplacianAt
          rw [hfe]
          exact Finset.sum_congr rfl fun j _ => by
            rw [empiricalStep_iter_clm Complex.imCLM h2, Complex.imCLM_apply]
            congr!
        rw [hd1, hl1, ← hgen b, Complex.add_im, Complex.im_ofReal_mul, Complex.im_sum]
        rfl
      · have hd1 : deriv (fun s' => empiricalStep_F H0 E γ s' (b, true) Z) s =
            (deriv (fun s' => rootField' H0 E γ (Z, s') b) s).re :=
          empiricalStep_deriv_clm Complex.reCLM (hsm b).2
        have hl1 : laplacianAt (empiricalStep_F H0 E γ s (b, true)) Z = ∑ j, (iteratedFDeriv ℝ 2
            (fun Z' => rootField' H0 E γ (Z', s) b) Z (fun _ => Pi.single j 1)).re := by
          have hfe : empiricalStep_F H0 E γ s (b, true) =
              fun Z' => Complex.reCLM (rootField' H0 E γ (Z', s) b) := rfl
          unfold laplacianAt
          rw [hfe]
          exact Finset.sum_congr rfl fun j _ => by
            rw [empiricalStep_iter_clm Complex.reCLM h2, Complex.reCLM_apply]
            congr!
        rw [hd1, hl1, ← hgen b, Complex.add_re, Complex.re_ofReal_mul, Complex.re_sum]
        rfl
    simp only [hgi]
    rw [Finset.sum_product]
    simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, hreim]
    have hsq := hsd l (respHam' H0 Z) E d hherm.1 hherm.2 hβ0 hm0 hνd hG hguard o (2 * R)
      (by nlinarith [Real.sqrt_nonneg d.h])
    have hsub : ∑ b ∈ sqrW o.1 o.2 R, d.mass b * ‖d.v b‖ ^ 2 ≤
        ∑ a, (if (torusDist o a : ℝ) ≤ 2 * R / 2 then d.mass a * ‖d.v a‖ ^ 2 else 0) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun b hb => ?_)
        fun b _ _ => mul_nonneg (mul_nonneg hh0.le (sq_nonneg _)) (sq_nonneg _)
      simp only [sqrW, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      have : torusDist o b ≤ R := by
        unfold torusDist cyclicDist
        exact max_le ((min_le_right _ _).trans hb.1.le) ((min_le_right _ _).trans hb.2.le)
      have h2 : (torusDist o b : ℝ) ≤ R := by exact_mod_cast this
      linarith
    have e : ∑ b ∈ sqrW o.1 o.2 R, ‖((d.y b : ℝ) : ℂ) * d.v b‖ ^ 2 =
        (∑ b ∈ sqrW o.1 o.2 R, d.mass b * ‖d.v b‖ ^ 2) / d.h := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      simp only [RespData.mass]
      field_simp
    rw [e, div_le_iff₀ hh0]
    refine (hsub.trans hsq).trans_eq ?_
    have hsh := Real.sq_sqrt hh0.le
    rw [hm]
    field_simp
    rw [hsh]
    ring

end Rates

/-! ### One step along the guard -/

section One

variable {l : ℕ} [NeZero l]

/-- The integrand of one step: the increment of the square sum minus its linear part
`1_box √v Σ_y A_y w_y`. -/
def empiricalStep_W {ι : Type} {I : Type*} [Fintype ι] (S : Finset I) (F : I → (ι → ℝ) → ℝ)
    (ζ : ι → ℝ) (X : I → ℝ) (A : ι → ℝ) (v x : ℝ) (w : ι → ℝ) : ℝ :=
  empiricalStep_sq S F ζ X (empiricalStep_st v x ζ w) - empiricalStep_sq S F ζ X ζ -
    boxInd x w * Real.sqrt v * ∑ y, A y * w y

/-- The integrand of one step is jointly Borel in the parameter, the base point, the shifts and
the draw, for jointly Borel observables and coefficients. -/
theorem empiricalStep_W_meas {ι : Type} [Fintype ι] {I Θ : Type*} [MeasurableSpace Θ]
    (S : Finset I) (F : Θ → I → (ι → ℝ) → ℝ)
    (hF : ∀ i, Measurable fun p : Θ × (ι → ℝ) => F p.1 i p.2)
    (A : Θ × (ι → ℝ) × (I → ℝ) → ι → ℝ) (hA : ∀ y, Measurable fun p => A p y) (v x : ℝ) :
    Measurable fun q : (Θ × (ι → ℝ) × (I → ℝ)) × (ι → ℝ) =>
      empiricalStep_W S (F q.1.1) q.1.2.1 q.1.2.2 (A q.1) v x q.2 := by
  classical
  have hst : Measurable fun q : (Θ × (ι → ℝ) × (I → ℝ)) × (ι → ℝ) =>
      empiricalStep_st v x q.1.2.1 q.2 := by
    unfold empiricalStep_st
    refine Measurable.ite ?_ ?_ ?_
    · exact measurable_snd (empiricalStep_freeze_meas x)
    · fun_prop
    · exact measurable_fst.comp (measurable_snd.comp measurable_fst)
  have hθ : Measurable fun q : (Θ × (ι → ℝ) × (I → ℝ)) × (ι → ℝ) => q.1.1 :=
    measurable_fst.comp measurable_fst
  have hζ : Measurable fun q : (Θ × (ι → ℝ) × (I → ℝ)) × (ι → ℝ) => q.1.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_fst)
  have hX : ∀ i, Measurable fun q : (Θ × (ι → ℝ) × (I → ℝ)) × (ι → ℝ) => q.1.2.2 i :=
    fun i => (measurable_pi_apply i).comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have hsq : ∀ (z : (Θ × (ι → ℝ) × (I → ℝ)) × (ι → ℝ) → ι → ℝ), Measurable z →
      Measurable fun q : (Θ × (ι → ℝ) × (I → ℝ)) × (ι → ℝ) =>
        empiricalStep_sq S (F q.1.1) q.1.2.1 q.1.2.2 (z q) := fun z hz => by
    unfold empiricalStep_sq
    refine Finset.measurable_sum _ fun i _ => ?_
    exact ((hX i).add (((hF i).comp (hθ.prodMk hz)).sub ((hF i).comp (hθ.prodMk hζ)))).pow_const 2
  unfold empiricalStep_W
  refine ((hsq _ hst).sub (hsq _ hζ)).sub ?_
  refine (((empiricalStep_boxInd_meas x).comp measurable_snd).mul_const _).mul ?_
  exact Finset.measurable_sum _ fun y _ =>
    ((hA y).comp measurable_fst).mul ((measurable_pi_apply y).comp measurable_snd)

/-- The scaled width at a state: `√h = γ e^{−s/2} = 1/ℓ` with `ℓ = 𝔪 e^{s/2}`, `𝔪 = 1/γ`. -/
theorem empiricalStep_sqrt_h (H0 : Matrix (Site l) (Site l) ℂ) (E : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (p : (Site l → ℝ) × ℝ) :
    Real.sqrt (stateData' H0 E γ p).h = 1 / ellAt (1 / γ) p.2 := by
  have e : (stateData' H0 E γ p).h = (γ * Real.exp (-(p.2 / 2))) ^ 2 := by
    change remVar γ p.2 / (1 / γ) = _
    unfold remVar
    rw [mul_pow, ← Real.exp_natCast_mul]
    field_simp
    ring_nf
  rw [e, Real.sqrt_sq (by positivity)]
  unfold ellAt
  rw [Real.exp_neg]
  field_simp

/-- Clipping the drift: if `|Q| ≤ Δr + e` with `Δ > 0` and `r, e ≥ 0`, the remainder of `Q` after
the clipped drift `Δ max(−r, min(r, Q/Δ))` is at most `e`. -/
theorem empiricalStep_clip {Q Δ r e : ℝ} (hΔ : 0 < Δ) (hr : 0 ≤ r) (he : 0 ≤ e)
    (hQ : |Q| ≤ Δ * r + e) :
    |Q - Δ * max (-r) (min r (Q / Δ))| ≤ e := by
  have hQ' := abs_le.1 hQ
  rcases le_total (Q / Δ) r with h1 | h1
  · rw [min_eq_right h1]
    rcases le_total (-r) (Q / Δ) with h2 | h2
    · rw [max_eq_right h2, mul_div_cancel₀ _ hΔ.ne', sub_self, abs_zero]
      exact he
    · rw [max_eq_left h2]
      have : Q ≤ -r * Δ := (div_le_iff₀ hΔ).1 h2
      rw [abs_le]
      constructor <;> nlinarith
  · rw [min_eq_left h1, max_eq_right (by linarith)]
    have : r * Δ ≤ Q := (le_div_iff₀ hΔ).1 h1
    rw [abs_le]
    constructor <;> nlinarith

/-- Cauchy–Schwarz in absolute value. -/
theorem empiricalStep_cs {I : Type*} (S : Finset I) (f g : I → ℝ) :
    |∑ i ∈ S, f i * g i| ≤ Real.sqrt (∑ i ∈ S, f i ^ 2) * Real.sqrt (∑ i ∈ S, g i ^ 2) := by
  rw [abs_le]
  constructor
  · have h := Real.sum_mul_le_sqrt_mul_sqrt S (fun i => -f i) g
    simp only [neg_mul, Finset.sum_neg_distrib, neg_sq] at h
    linarith
  · exact Real.sum_mul_le_sqrt_mul_sqrt S f g

/-- The drift of one observable over one step: with the time expansion, the increment of the
Laplacian, the Gaussian step and `|v − βΔ| ≤ Δ²`, the time increment `T` and the Gaussian mean `I`
satisfy `|T + I − Δg| ≤ K t + (d + 2)KΔ²` and `|T − Δg| ≤ (d + 2)KΔ`, `g = ∂_sF + (β/2)ΔF`. -/
theorem empiricalStep_drift {T Ds L0 L1 I v β Δ K d t : ℝ} (hT : |T - Δ * Ds| ≤ K * Δ ^ 2)
    (hL : |L1 - L0| ≤ K * Δ) (hL1 : |L1| ≤ d * K) (hI : |I - v / 2 * L1| ≤ K * t)
    (hvβ : |v - β * Δ| ≤ Δ ^ 2) (hv : 0 ≤ v) (hvΔ : v ≤ Δ) (hΔ1 : Δ ≤ 1) (hβ : 0 ≤ β)
    (hβ1 : β ≤ 1) (hK : 0 ≤ K) (hd : 0 ≤ d) :
    |T + I - Δ * (Ds + β / 2 * L0)| ≤ K * t + (d + 2) * K * Δ ^ 2 ∧
      |T - Δ * (Ds + β / 2 * L0)| ≤ (d + 2) * K * Δ := by
  have hΔ0 : 0 ≤ Δ := hv.trans hvΔ
  have hL0 : |L0| ≤ (d + 1) * K := by
    have := abs_sub_abs_le_abs_sub L0 L1
    rw [abs_sub_comm] at this
    nlinarith
  have hK2 : K * Δ ^ 2 ≤ K * Δ := mul_le_mul_of_nonneg_left (by nlinarith) hK
  constructor
  · have e : T + I - Δ * (Ds + β / 2 * L0) = (T - Δ * Ds) + (I - v / 2 * L1) +
        v / 2 * (L1 - L0) + (v - β * Δ) / 2 * L0 := by ring
    rw [e]
    have h1 : |v / 2 * (L1 - L0)| ≤ Δ / 2 * (K * Δ) := by
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ v / 2)]
      exact mul_le_mul (by linarith) hL (abs_nonneg _) (by linarith)
    have h2 : |(v - β * Δ) / 2 * L0| ≤ Δ ^ 2 / 2 * ((d + 1) * K) := by
      rw [abs_mul, abs_div, abs_two]
      exact mul_le_mul (by linarith) hL0 (abs_nonneg _) (by positivity)
    calc _ ≤ |T - Δ * Ds| + |I - v / 2 * L1| + |v / 2 * (L1 - L0)| +
          |(v - β * Δ) / 2 * L0| := by
          have a1 := abs_add_le (T - Δ * Ds + (I - v / 2 * L1) + v / 2 * (L1 - L0))
            ((v - β * Δ) / 2 * L0)
          have a2 := abs_add_le (T - Δ * Ds + (I - v / 2 * L1)) (v / 2 * (L1 - L0))
          have a3 := abs_add_le (T - Δ * Ds) (I - v / 2 * L1)
          linarith
      _ ≤ K * Δ ^ 2 + K * t + Δ / 2 * (K * Δ) + Δ ^ 2 / 2 * ((d + 1) * K) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hd (mul_nonneg hK (sq_nonneg Δ))]
  · have e : T - Δ * (Ds + β / 2 * L0) = (T - Δ * Ds) - Δ * β / 2 * L0 := by ring
    rw [e]
    have h2 : |Δ * β / 2 * L0| ≤ Δ / 2 * ((d + 1) * K) := by
      rw [abs_mul, abs_div, abs_two, abs_mul, abs_of_nonneg hΔ0, abs_of_nonneg hβ]
      refine mul_le_mul ?_ hL0 (abs_nonneg _) (by linarith)
      nlinarith
    calc _ ≤ |T - Δ * Ds| + |Δ * β / 2 * L0| := abs_sub _ _
      _ ≤ K * Δ + Δ / 2 * ((d + 1) * K) := add_le_add (hT.trans hK2) h2
      _ ≤ _ := by nlinarith [mul_nonneg hd (mul_nonneg hK hΔ0), mul_nonneg hK hΔ0]

/-- The Laplacian is at most `|ι|` times the norm of the second derivative. -/
theorem empiricalStep_lap_le {ι : Type} [Fintype ι] (F : (ι → ℝ) → ℝ) (Z : ι → ℝ) :
    |laplacianAt F Z| ≤ Fintype.card ι * ‖iteratedFDeriv ℝ 2 F Z‖ := by
  classical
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

/-- The linear coefficients `A_y = Σ_{i∈S} 2X_i ∂_yF_i(ζ)` of one step of a square sum. -/
def empiricalStep_A {ι : Type} [DecidableEq ι] {I : Type*} (S : Finset I)
    (F : I → (ι → ℝ) → ℝ) (ζ : ι → ℝ) (X : I → ℝ) (y : ι) : ℝ :=
  ∑ i ∈ S, 2 * X i * fderiv ℝ (F i) ζ (Pi.single y 1)

/-- The parts `F_i(s, Z)` of the root field are jointly Borel in the real symmetric base and
the potential. -/
theorem empiricalStep_F_meas {E γ : ℝ} (hγ : 0 < γ) (s : ℝ) (i : Site l × Bool) :
    Measurable fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) =>
      empiricalStep_F p.1.val E γ s i p.2 := by
  have h := (rootField_smooth' (l := l) E γ hγ).2.1
  have h0 : Measurable fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) =>
      ((p.1, (p.2, s)) : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × ((Site l → ℝ) × ℝ)) :=
    measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
  have h2 := h.comp h0
  have h3 := (measurable_pi_apply i.1).comp h2
  rcases i with ⟨b, e⟩
  cases e
  · exact Complex.measurable_im.comp h3
  · exact Complex.measurable_re.comp h3

/-- `e^Δ ≤ 2` for `Δ ≤ 1/2`. -/
theorem empiricalStep_exp_le_two {Δ : ℝ} (h : Δ ≤ 1 / 2) : Real.exp Δ ≤ 2 := by
  have h1 := Real.add_one_le_exp (-Δ)
  have h2 : Real.exp Δ * Real.exp (-Δ) = 1 := by rw [← Real.exp_add]; simp
  have h3 := Real.exp_pos Δ
  nlinarith

set_option maxHeartbeats 1000000 in
-- one proof term expands one step and closes all its bounds in a single context
/-- One step of `Z = Σ_{i∈S} X_i²` along the guard, `S = U × {re, im}` for the square `U` of side
`R ≥ ρ₀ℓ_{k+1}` at `o`, `X_i` the parts of `ν − ν_{start}` at the guard point `ζ` and node `k`
(line 1 of (6.23), §6.2.11): with `F_i` the parts of the root field at `s_{k+1}`
capped by `K` on the step ball, `|X_i| ≤ M`, and `ζ' = ζ + 1_box √v_k w`, the integrand `W` of the
step is bounded; the linear part is at most the last-step error `4d²MK√v x`; the remainder `Q`
of the increment after the linear part and the centered integrand is at most
`Δ C_s (R² + √Z R)/𝔪` plus the step error and the last-step error `4d²K²v`; and if `ζ'` is a
guard point at `k + 1`, the bracket bound holds and the last-step error is absent. -/
theorem empiricalStep_one (q J Ac KV C8 ρ₀ : ℝ) (hq : 0 < q ∧ q < 1) (hJ : 1 ≤ J)
    (hA : 1 ≤ Ac) (hρ₀ : 0 < ρ₀) (hρ₁ : ρ₀ ≤ 1) :
    ∃ Cs C₁ : ℝ, 0 < Cs ∧ 0 < C₁ ∧ ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ),
      RealSym H0 → ∀ (E γ : ℝ) (n : ℕ) (g : GridNodes n) (k : ℕ) (x K M V V' : ℝ) (o : Site l)
      (R : ℕ) (ζ w : Site l → ℝ) (X : Site l × Bool → ℝ),
      0 < γ → γ ≤ 1 → k < n → gridTime g (k + 1) - gridTime g k ≤ 1 / 2 → 1 ≤ x → 0 ≤ M →
      2 * (gridTime g (k + 1) - gridTime g k) * C₁ ^ 2 ≤ 1 →
      2 * K * Real.sqrt (g.stepVarN γ k) * x * (2 * Fintype.card (Site l)) * C₁ ≤ 1 →
      16 * (Fintype.card (Site l) : ℝ) ^ 2 * K ^ 2 * x ^ 2 * g.stepVarN γ k ≤ 1 →
      ζ ∈ respGuardSet' H0 E γ q J Ac KV C8 V 8 g k →
      (∀ i ∈ sqrW o.1 o.2 R ×ˢ (Finset.univ : Finset Bool), |X i| ≤ M) →
      (∀ i, ∀ Z' ∈ Metric.closedBall ζ (Real.sqrt (g.stepVarN γ k) * x),
        ContDiffAt ℝ 3 (empiricalStep_F H0 E γ (gridTime g (k + 1)) i) Z' ∧
          ∀ j ∈ Finset.Icc 1 3,
            ‖iteratedFDeriv ℝ j (empiricalStep_F H0 E γ (gridTime g (k + 1)) i) Z'‖ ≤ K) →
      (∀ i, |empiricalStep_F H0 E γ (gridTime g (k + 1)) i ζ -
          empiricalStep_F H0 E γ (gridTime g k) i ζ - (gridTime g (k + 1) - gridTime g k) *
            deriv (fun s => empiricalStep_F H0 E γ s i ζ) (gridTime g k)| ≤
        K * (gridTime g (k + 1) - gridTime g k) ^ 2) →
      (∀ i, |laplacianAt (empiricalStep_F H0 E γ (gridTime g (k + 1)) i) ζ -
          laplacianAt (empiricalStep_F H0 E γ (gridTime g k) i) ζ| ≤
        K * (gridTime g (k + 1) - gridTime g k)) →
      ρ₀ * ellAt (1 / γ) (gridTime g (k + 1)) ≤ R →
      (∀ w', |empiricalStep_W (sqrW o.1 o.2 R ×ˢ (Finset.univ : Finset Bool))
          (empiricalStep_F H0 E γ (gridTime g (k + 1))) ζ X
          (empiricalStep_A (sqrW o.1 o.2 R ×ˢ (Finset.univ : Finset Bool))
            (empiricalStep_F H0 E γ (gridTime g (k + 1))) ζ X) (g.stepVarN γ k) x w'| ≤
        2 * Fintype.card (Site l) * (2 * M * K + K ^ 2) * (g.stepVarN γ k * x ^ 2)) ∧
      |boxInd x w * Real.sqrt (g.stepVarN γ k) * ∑ y, empiricalStep_A
          (sqrW o.1 o.2 R ×ˢ (Finset.univ : Finset Bool))
          (empiricalStep_F H0 E γ (gridTime g (k + 1))) ζ X y * w y| ≤
        4 * (Fintype.card (Site l) : ℝ) ^ 2 * M * K * Real.sqrt (g.stepVarN γ k) * x ∧
      let d : ℝ := Fintype.card (Site l)
      let S := sqrW o.1 o.2 R ×ˢ (Finset.univ : Finset Bool)
      let Δ := gridTime g (k + 1) - gridTime g k
      let v := g.stepVarN γ k
      let F1 := empiricalStep_F H0 E γ (gridTime g (k + 1))
      let F0 := empiricalStep_F H0 E γ (gridTime g k)
      let A := empiricalStep_A S F1 ζ X
      let ζ' := empiricalStep_st v x ζ w
      let Zc := ∑ i ∈ S, X i ^ 2
      let Qr := (∑ i ∈ S, (X i + (F1 i ζ' - F0 i ζ)) ^ 2) - Zc -
        boxInd x w * Real.sqrt v * (∑ y, A y * w y) -
        (empiricalStep_W S F1 ζ X A v x w - ∫ w', empiricalStep_W S F1 ζ X A v x w' ∂stdGauss _)
      let err := 4 * d * M * (K * taylorErr d v x + (d + 2) * K * Δ ^ 2) +
        4 * d * (d + 2) ^ 2 * K ^ 2 * Δ ^ 2 + 4 * d * K ^ 2 * Real.sqrt v * x * (d + 2) * Δ +
        8 * d ^ 2 * K ^ 2 * v ^ 2 * x ^ 2 + 4 * d * K ^ 2 * (v * x ^ 2) ^ 2
      |Qr| ≤ Δ * (Cs * ((R : ℝ) ^ 2 + Real.sqrt Zc * R) / (1 / γ)) + err + 4 * d ^ 2 * K ^ 2 * v ∧
      (ζ' ∈ respGuardSet' H0 E γ q J Ac KV C8 V' 8 g (k + 1) →
        v * ∑ y, A y ^ 2 ≤ Cs * Zc * ellAt (1 / γ) (gridTime g k) ^ 2 / (1 / γ) * Δ ∧
        |Qr| ≤ Δ * (Cs * ((R : ℝ) ^ 2 + Real.sqrt Zc * R) / (1 / γ)) + err) := by
  obtain ⟨C₁, hC₁, hrates⟩ := empiricalStep_rates q J Ac KV C8 ρ₀ hq hJ hA hρ₀ hρ₁
  have h1q : 0 < 1 - q := by linarith [hq.2]
  set C₃ : ℝ := max KV 0 * J / ((1 - q) ^ 2 * ρ₀ ^ 2) with hC₃
  have hC₃0 : 0 ≤ C₃ := by
    have : 0 ≤ max KV 0 := le_max_right _ _
    have : 0 ≤ J := by linarith
    positivity
  set Cq : ℝ := 48 * q ^ 2 / (1 - q) ^ 2 with hCq
  have hCq0 : 0 ≤ Cq := by positivity
  refine ⟨2 * C₁ + 12 * C₃ + Cq + 2, C₁, by positivity, hC₁, ?_⟩
  intro l _ H0 hH E γ n g k x K M V V' o R ζ w X hγ hγ1 hkn hΔ12 hx hM hs1 hs2 hs3 hζ hX hcap
    htime hlap hRw
  set d : ℝ := ((Fintype.card (Site l) : ℕ) : ℝ) with hd
  set S := sqrW o.1 o.2 R ×ˢ (Finset.univ : Finset Bool) with hS
  set s := gridTime g k with hs
  set s' := gridTime g (k + 1) with hs'
  set Δ := s' - s with hΔ
  set v := g.stepVarN γ k with hv
  set F1 := empiricalStep_F H0 E γ s' with hF1
  set F0 := empiricalStep_F H0 E γ s with hF0
  set A := empiricalStep_A S F1 ζ X with hAdef
  set ζ' := empiricalStep_st v x ζ w with hζ'
  set Zc := ∑ i ∈ S, X i ^ 2 with hZc
  set Cs := 2 * C₁ + 12 * C₃ + Cq + 2 with hCs
  -- sizes
  have hx0 : 0 ≤ x := by linarith
  have hΔ0 : 0 < Δ := sub_pos.2 (empiricalStep_time_lt g (Nat.lt_succ_self k) hkn)
  have hΔ1 : Δ ≤ 1 := by linarith
  obtain ⟨hv0, hvγ⟩ := empiricalStep_stepVar_le g hγ.le k
  have hvΔ : v ≤ Δ := hvγ.trans (mul_le_of_le_one_left hΔ0.le hγ1)
  have hvβ := empiricalStep_vβ g hγ hγ1 k hΔ1
  have hvβ' := empiricalStep_stepVar_div g hγ k hΔ12
  have hs0 : 0 ≤ s := empiricalStep_time_nonneg g k
  have hss' : s ≤ s' := by linarith
  have hβ0 : 0 ≤ remVar γ s := mul_nonneg hγ.le (Real.exp_pos _).le
  have hβ1 : remVar γ s ≤ 1 :=
    (mul_le_mul hγ1 (Real.exp_le_one_iff.2 (neg_nonpos.2 hs0)) (Real.exp_pos _).le
      zero_le_one).trans_eq (one_mul 1)
  have hβ'0 : 0 < remVar γ s' := mul_pos hγ (Real.exp_pos _)
  have hd1 : 1 ≤ d := by
    rw [hd]
    exact_mod_cast Fintype.card_pos
  have hcard : (S.card : ℝ) ≤ 2 * d := by
    rw [hS, Finset.card_product, Finset.card_univ, Fintype.card_bool]
    have := Finset.card_le_univ (sqrW o.1 o.2 R)
    rw [hd]
    push_cast
    have : ((sqrW o.1 o.2 R).card : ℝ) ≤ Fintype.card (Site l) := by exact_mod_cast this
    linarith
  have hsqS : Real.sqrt S.card ≤ 2 * d := by
    refine (Real.sqrt_le_sqrt hcard).trans ?_
    rw [Real.sqrt_le_left (by linarith)]
    exact le_self_pow₀ (by linarith) two_ne_zero
  have hsv0 : 0 ≤ Real.sqrt v := Real.sqrt_nonneg v
  have hball : ∀ w', ζ' ∈ Metric.closedBall ζ (Real.sqrt v * x) ∧
      empiricalStep_st v x ζ w' ∈ Metric.closedBall ζ (Real.sqrt v * x) :=
    fun w' => ⟨empiricalStep_st_mem v hx0 ζ w, empiricalStep_st_mem v hx0 ζ w'⟩
  have hζb : ζ ∈ Metric.closedBall ζ (Real.sqrt v * x) :=
    Metric.mem_closedBall_self (mul_nonneg hsv0 hx0)
  have hK : 0 ≤ K := (norm_nonneg _).trans ((hcap (o, true) ζ hζb).2 1 (by simp))
  have hnζ' : ‖ζ' - ζ‖ ≤ Real.sqrt v * x := by
    rw [← dist_eq_norm]; exact Metric.mem_closedBall.1 (hball w).1
  -- the window
  have hell : ∀ t, 0 < ellAt (1 / γ) t := fun t => by unfold ellAt; positivity
  have hellmono : ellAt (1 / γ) s ≤ ellAt (1 / γ) s' := by
    unfold ellAt
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)
  have hR1 : (1 : ℝ) ≤ R := by
    have h0 : (0 : ℝ) < R := lt_of_lt_of_le (mul_pos hρ₀ (hell s')) hRw
    have : 0 < R := by exact_mod_cast h0
    exact_mod_cast this
  have hR0 : (0 : ℝ) ≤ R := by linarith
  have hwin : ∀ t, ellAt (1 / γ) t ≤ ellAt (1 / γ) s' → ∀ Z' : Site l → ℝ,
      ρ₀ ≤ R * Real.sqrt (stateData' H0 E γ (Z', t)).h := fun t ht Z' => by
    rw [empiricalStep_sqrt_h H0 E hγ (Z', t), mul_one_div, le_div_iff₀ (hell t)]
    exact (mul_le_mul_of_nonneg_left ht hρ₀.le).trans hRw
  -- the guard at `ζ`
  obtain ⟨hdom, hguard, -⟩ := hζ
  obtain ⟨-, hdrift⟩ := hrates l H0 hH E γ ζ s hγ hdom hguard
  have hdr := (hdrift o R (hwin s hellmono ζ)).2
  -- measurability and the Gaussian step
  have hF1m : ∀ i, Measurable (F1 i) := fun i =>
    (empiricalStep_F_meas hγ s' i).comp (f := fun Z => ((⟨H0, hH⟩ : {H // RealSym H}), Z))
      (measurable_const.prodMk measurable_id)
  obtain ⟨hpath, I1, I2, hc, hI⟩ := empiricalStep_expand S F1 hF1m ζ hv0 hx
    (fun i _ => hcap i) X hX A (fun y => rfl)
  -- derivative bounds
  have hD1 : ∀ i Z', Z' ∈ Metric.closedBall ζ (Real.sqrt v * x) → ∀ y,
      |fderiv ℝ (F1 i) Z' (Pi.single y 1)| ≤ K := fun i Z' hZ' y => by
    refine (empiricalStep_clm_coord _ y).trans ?_
    rw [← norm_iteratedFDeriv_one]
    exact (hcap i Z' hZ').2 1 (by simp)
  have hAy : ∀ y, |A y| ≤ 4 * d * M * K := fun y => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i ∈ S, |2 * X i * fderiv ℝ (F1 i) ζ (Pi.single y 1)|
        ≤ ∑ i ∈ S, 2 * M * K := Finset.sum_le_sum fun i hi => by
          rw [abs_mul, abs_mul, abs_two]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hX i hi) zero_le_two) (hD1 i ζ hζb y)
            (abs_nonneg _) (by linarith)
      _ = S.card * (2 * M * K) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * d * (2 * M * K) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by ring
  have hlin : |boxInd x w * Real.sqrt v * ∑ y, A y * w y| ≤
      4 * d ^ 2 * M * K * Real.sqrt v * x := by
    unfold boxInd
    split_ifs with hw
    · rw [one_mul, abs_mul, abs_of_nonneg hsv0]
      have : |∑ y, A y * w y| ≤ d * (4 * d * M * K * x) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ y, |A y * w y| ≤ ∑ _y : Site l, 4 * d * M * K * x :=
              Finset.sum_le_sum fun y _ => by
                rw [abs_mul]
                exact mul_le_mul (hAy y) (hw y) (abs_nonneg _) (by positivity)
          _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      calc Real.sqrt v * |∑ y, A y * w y| ≤ Real.sqrt v * (d * (4 * d * M * K * x)) :=
            mul_le_mul_of_nonneg_left this hsv0
        _ = _ := by ring
    · rw [zero_mul, zero_mul, abs_zero]
      positivity
  refine ⟨fun w' => (hpath w').trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    hcard (by positivity)) (by positivity)), hlin, ?_⟩
  intro d' S' Δ' v' F1' F0' A' ζ'' Zc' Qr err
  -- the remainder as a sum over `S`
  set T : Site l × Bool → ℝ := fun i => F1 i ζ - F0 i ζ with hT
  set Dz : Site l × Bool → ℝ := fun i => F1 i ζ' - F1 i ζ with hDz
  have hQr : Qr = ∑ i ∈ S, (2 * X i * (T i + I1 i) + T i ^ 2 + 2 * T i * Dz i + I2 i) := by
    change (∑ i ∈ S, (X i + (F1 i ζ' - F0 i ζ)) ^ 2) - Zc -
        boxInd x w * Real.sqrt v * (∑ y, A y * w y) -
        (empiricalStep_W S F1 ζ X A v x w - ∫ w', empiricalStep_W S F1 ζ X A v x w' ∂stdGauss _)
      = _
    have hcW : ∫ w', empiricalStep_W S F1 ζ X A v x w' ∂stdGauss (Site l) =
        ∑ i ∈ S, (2 * X i * I1 i + I2 i) := hc
    rw [hcW]
    unfold empiricalStep_W empiricalStep_sq
    rw [hZc]
    simp only [← hζ']
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    set L := boxInd x w * Real.sqrt v * ∑ y, A y * w y
    rw [show ∀ a b c : ℝ, a - L - (b - L - c) = a - b + c from fun a b c => by ring,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hT, hDz]
    ring
  -- the drift of each observable
  set gg : Site l × Bool → ℝ := fun i => deriv (fun s'' => empiricalStep_F H0 E γ s'' i ζ) s +
    remVar γ s / 2 * laplacianAt (F0 i) ζ with hgg
  have hdrift1 : ∀ i ∈ S, |T i + I1 i - Δ * gg i| ≤
      K * taylorErr d v x + (d + 2) * K * Δ ^ 2 ∧ |T i - Δ * gg i| ≤ (d + 2) * K * Δ :=
    fun i hi => by
      have hL1 : |laplacianAt (F1 i) ζ| ≤ d * K :=
        (empiricalStep_lap_le (F1 i) ζ).trans (mul_le_mul_of_nonneg_left
          ((hcap i ζ hζb).2 2 (by simp)) (by positivity))
      exact empiricalStep_drift (htime i) (hlap i) hL1 (hI i hi).1 hvβ hv0 hvΔ hΔ1 hβ0 hβ1 hK
        (by linarith)
  set Gs := Real.sqrt (∑ i ∈ S, gg i ^ 2) with hGs
  have hGs0 : 0 ≤ Gs := Real.sqrt_nonneg _
  have hG : Gs ≤ C₁ * R * γ := by
    rw [hGs]
    refine (Real.sqrt_le_sqrt hdr).trans_eq (Real.sqrt_sq ?_)
    positivity
  have hGs2 : Gs ^ 2 = ∑ i ∈ S, gg i ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
  set Zs := Real.sqrt Zc with hZs
  have hZs0 : 0 ≤ Zs := Real.sqrt_nonneg _
  have hZs2 : Zs ^ 2 = Zc := Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
  -- the pieces
  have hP1 : |2 * Δ * ∑ i ∈ S, X i * gg i| ≤ 2 * Δ * Zs * (C₁ * R * γ) := by
    rw [abs_mul, abs_of_pos (by positivity)]
    calc 2 * Δ * |∑ i ∈ S, X i * gg i| ≤ 2 * Δ * (Zs * (C₁ * R * γ)) :=
          mul_le_mul_of_nonneg_left ((empiricalStep_cs S X gg).trans
            (mul_le_mul_of_nonneg_left hG hZs0)) (by positivity)
      _ = _ := by ring
  set tE := taylorErr d v x with htE
  have htE0 : 0 ≤ tE := by
    have h1 := Real.rpow_nonneg hv0 (3 / 2 : ℝ)
    have h2 := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ d) (3 / 2 : ℝ)
    have h3 : 0 ≤ gaussTail d x := by unfold gaussTail; positivity
    have h4 : 0 ≤ Real.sqrt v / x + v / 2 := by positivity
    rw [htE]
    unfold taylorErr
    positivity
  have hP2 : |∑ i ∈ S, 2 * X i * (T i + I1 i - Δ * gg i)| ≤
      4 * d * M * (K * tE + (d + 2) * K * Δ ^ 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i ∈ S, |2 * X i * (T i + I1 i - Δ * gg i)|
        ≤ ∑ i ∈ S, 2 * M * (K * tE + (d + 2) * K * Δ ^ 2) := Finset.sum_le_sum fun i hi => by
          rw [abs_mul, abs_mul, abs_two]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hX i hi) zero_le_two) (hdrift1 i hi).1
            (abs_nonneg _) (by linarith)
      _ = S.card * (2 * M * (K * tE + (d + 2) * K * Δ ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * d * (2 * M * (K * tE + (d + 2) * K * Δ ^ 2)) := by
          refine mul_le_mul_of_nonneg_right hcard ?_
          positivity
      _ = _ := by ring
  have hP3 : ∑ i ∈ S, T i ^ 2 ≤ Δ * R ^ 2 * γ + 4 * d * (d + 2) ^ 2 * K ^ 2 * Δ ^ 2 := by
    have h1 : ∀ i ∈ S, T i ^ 2 ≤ 2 * Δ ^ 2 * gg i ^ 2 + 2 * ((d + 2) * K * Δ) ^ 2 :=
      fun i hi => by
        have h := (hdrift1 i hi).2
        have h' : (T i - Δ * gg i) ^ 2 ≤ ((d + 2) * K * Δ) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
        have e : T i ^ 2 = (Δ * gg i) ^ 2 + 2 * (Δ * gg i) * (T i - Δ * gg i) +
            (T i - Δ * gg i) ^ 2 := by ring
        have h2 := two_mul_le_add_sq (Δ * gg i) (T i - Δ * gg i)
        have e2 : (Δ * gg i) ^ 2 = Δ ^ 2 * gg i ^ 2 := by ring
        linarith
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hGs2, Finset.sum_const, nsmul_eq_mul]
    have hG2 : Gs ^ 2 ≤ (C₁ * R * γ) ^ 2 := pow_le_pow_left₀ hGs0 hG 2
    have ha : 2 * Δ ^ 2 * Gs ^ 2 ≤ Δ * R ^ 2 * γ := by
      have h2 : 2 * Δ ^ 2 * Gs ^ 2 ≤ 2 * Δ ^ 2 * (C₁ * R * γ) ^ 2 :=
        mul_le_mul_of_nonneg_left hG2 (by positivity)
      have h3 : 2 * Δ ^ 2 * (C₁ * R * γ) ^ 2 = Δ * R ^ 2 * γ * ((2 * Δ * C₁ ^ 2) * γ) := by ring
      have h4 : (2 * Δ * C₁ ^ 2) * γ ≤ 1 :=
        (mul_le_mul hs1 hγ1 hγ.le zero_le_one).trans_eq (one_mul 1)
      have h5 : 0 ≤ Δ * R ^ 2 * γ := by positivity
      have h6 := mul_le_of_le_one_right h5 h4
      linarith
    have hb : S.card * (2 * ((d + 2) * K * Δ) ^ 2) ≤ 4 * d * (d + 2) ^ 2 * K ^ 2 * Δ ^ 2 := by
      have := mul_le_mul_of_nonneg_right hcard (by positivity : (0 : ℝ) ≤ 2 * ((d + 2) * K * Δ) ^ 2)
      exact this.trans_eq (by ring)
    linarith
  have hDz : ∀ i, |Dz i| ≤ K * (Real.sqrt v * x) := fun i => by
    have h := (empiricalStep_mvt (hcap i) (hball w).1).1
    exact h.trans (mul_le_mul_of_nonneg_left hnζ' hK)
  have hP4 : |∑ i ∈ S, 2 * T i * Dz i| ≤
      Δ * R ^ 2 * γ + 4 * d * K ^ 2 * Real.sqrt v * x * (d + 2) * Δ := by
    have hsT : ∑ i ∈ S, |T i| ≤ Δ * (2 * d) * Gs + 2 * d * ((d + 2) * K * Δ) := by
      have h1 : ∀ i ∈ S, |T i| ≤ Δ * |gg i| + (d + 2) * K * Δ := fun i hi => by
        have h := (hdrift1 i hi).2
        have h2 := abs_sub_abs_le_abs_sub (T i) (Δ * gg i)
        rw [abs_mul, abs_of_pos hΔ0] at h2
        linarith
      refine (Finset.sum_le_sum h1).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      have hg1 : ∑ i ∈ S, |gg i| ≤ Real.sqrt S.card * Gs := by
        have h := empiricalStep_cs S (fun _ => 1) (fun i => |gg i|)
        simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at h
        exact (le_abs_self _).trans h
      have h3 : Δ * ∑ i ∈ S, |gg i| ≤ Δ * (2 * d) * Gs := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hg1.trans (mul_le_mul_of_nonneg_right hsqS hGs0))
          hΔ0.le
      have h4 : S.card * ((d + 2) * K * Δ) ≤ 2 * d * ((d + 2) * K * Δ) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      linarith
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∀ i ∈ S, |2 * T i * Dz i| ≤ 2 * K * (Real.sqrt v * x) * |T i| := fun i _ => by
      rw [abs_mul, abs_mul, abs_two]
      have := mul_le_mul_of_nonneg_left (hDz i) (by positivity : (0 : ℝ) ≤ 2 * |T i|)
      exact this.trans_eq (by ring)
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum]
    have h2 := mul_le_mul_of_nonneg_left hsT (by positivity : 0 ≤ 2 * K * (Real.sqrt v * x))
    have h3 : 2 * K * (Real.sqrt v * x) * (Δ * (2 * d) * Gs) ≤ Δ * R ^ 2 * γ := by
      have e : 2 * K * (Real.sqrt v * x) * (Δ * (2 * d) * Gs) =
          (2 * K * Real.sqrt v * x * (2 * d) * C₁) * (Δ * (Gs / C₁)) := by
        field_simp
      rw [e]
      have hGC : Gs / C₁ ≤ R * γ := by
        rw [div_le_iff₀ hC₁]; linarith
      have hRR : Δ * (R * γ) ≤ Δ * R ^ 2 * γ := by
        have h1 : (R : ℝ) ≤ R ^ 2 := le_self_pow₀ hR1 two_ne_zero
        have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hγ.le) hΔ0.le
        exact h2.trans_eq (by ring)
      have h0 : 0 ≤ Δ * (Gs / C₁) := by positivity
      calc (2 * K * Real.sqrt v * x * (2 * d) * C₁) * (Δ * (Gs / C₁)) ≤ 1 * (Δ * (Gs / C₁)) :=
            mul_le_mul_of_nonneg_right hs2 h0
        _ ≤ Δ * (R * γ) := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hGC hΔ0.le
        _ ≤ _ := hRR
    have h4 : 2 * K * (Real.sqrt v * x) * (2 * d * ((d + 2) * K * Δ)) =
        4 * d * K ^ 2 * Real.sqrt v * x * (d + 2) * Δ := by ring
    linarith
  -- the quadratic Gaussian part
  have hI20 : 0 ≤ ∑ i ∈ S, I2 i := Finset.sum_nonneg fun i hi => (hI i hi).2.1
  have hP5 : ∑ i ∈ S, I2 i ≤ 4 * d ^ 2 * K ^ 2 * v + 4 * d * K ^ 2 * (v * x ^ 2) ^ 2 := by
    have h1 : ∀ i ∈ S, I2 i ≤ 2 * v * (d * K ^ 2) + 2 * K ^ 2 * (v * x ^ 2) ^ 2 := fun i hi => by
      refine (hI i hi).2.2.trans ?_
      have hsum : ∑ y, (fderiv ℝ (F1 i) ζ (Pi.single y 1)) ^ 2 ≤ d * K ^ 2 := by
        calc ∑ y, (fderiv ℝ (F1 i) ζ (Pi.single y 1)) ^ 2 ≤ ∑ _y : Site l, K ^ 2 :=
              Finset.sum_le_sum fun y _ => by
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hD1 i ζ hζb y) 2
          _ = d * K ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have := mul_le_mul_of_nonneg_left hsum (by linarith : (0 : ℝ) ≤ 2 * v)
      linarith
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_right hcard
      (by positivity : (0 : ℝ) ≤ 2 * v * (d * K ^ 2) + 2 * K ^ 2 * (v * x ^ 2) ^ 2)
    exact this.trans_eq (by ring)
  -- the decomposition of the remainder
  have hdec : Qr = 2 * Δ * (∑ i ∈ S, X i * gg i) + (∑ i ∈ S, 2 * X i * (T i + I1 i - Δ * gg i)) +
      (∑ i ∈ S, T i ^ 2) + (∑ i ∈ S, 2 * T i * Dz i) + ∑ i ∈ S, I2 i := by
    rw [hQr, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hCsR : Δ * (Cs * ((R : ℝ) ^ 2 + Zs * R) / (1 / γ)) = Δ * γ * (Cs * (R ^ 2 + Zs * R)) := by
    field_simp
  have hgap1 : 0 ≤ Δ * γ * ((Cs - 2 - 12 * C₃) * R ^ 2) := by
    have : 0 ≤ Cs - 2 - 12 * C₃ := by rw [hCs]; linarith
    positivity
  have hgap2 : 0 ≤ Δ * γ * ((Cs - 2 * C₁) * (Zs * R)) := by
    have : 0 ≤ Cs - 2 * C₁ := by rw [hCs]; linarith
    positivity
  have hsplit : 2 * Δ * Zs * (C₁ * R * γ) + Δ * R ^ 2 * γ + Δ * R ^ 2 * γ +
      Δ * γ * (12 * C₃ * R ^ 2) ≤ Δ * γ * (Cs * (R ^ 2 + Zs * R)) := by
    have e : Δ * γ * (Cs * (R ^ 2 + Zs * R)) = Δ * γ * ((Cs - 2 - 12 * C₃) * R ^ 2) +
        Δ * γ * ((Cs - 2 * C₁) * (Zs * R)) + (2 * Δ * Zs * (C₁ * R * γ) + Δ * R ^ 2 * γ +
          Δ * R ^ 2 * γ + Δ * γ * (12 * C₃ * R ^ 2)) := by ring
    linarith
  have hD12 : 0 ≤ Δ * γ * (12 * C₃ * R ^ 2) := by positivity
  have herr0 : 0 ≤ 8 * d ^ 2 * K ^ 2 * v ^ 2 * x ^ 2 := by positivity
  have habs : |Qr| ≤ |2 * Δ * (∑ i ∈ S, X i * gg i)| +
      |∑ i ∈ S, 2 * X i * (T i + I1 i - Δ * gg i)| + (∑ i ∈ S, T i ^ 2) +
      |∑ i ∈ S, 2 * T i * Dz i| + ∑ i ∈ S, I2 i := by
    rw [hdec]
    have hT0 : 0 ≤ ∑ i ∈ S, T i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    set p1 := 2 * Δ * (∑ i ∈ S, X i * gg i)
    set p2 := ∑ i ∈ S, 2 * X i * (T i + I1 i - Δ * gg i)
    set p3 := ∑ i ∈ S, T i ^ 2
    set p4 := ∑ i ∈ S, 2 * T i * Dz i
    set p5 := ∑ i ∈ S, I2 i
    have a1 := abs_add_le (p1 + p2 + p3 + p4) p5
    have a2 := abs_add_le (p1 + p2 + p3) p4
    have a3 := abs_add_le (p1 + p2) p3
    have a4 := abs_add_le p1 p2
    rw [abs_of_nonneg hT0] at a3
    rw [abs_of_nonneg hI20] at a1
    linarith
  change |Qr| ≤ Δ * (Cs * ((R : ℝ) ^ 2 + Zs * R) / (1 / γ)) + err + 4 * d ^ 2 * K ^ 2 * v ∧
    (ζ' ∈ respGuardSet' H0 E γ q J Ac KV C8 V' 8 g (k + 1) →
      v * ∑ y, A y ^ 2 ≤ Cs * Zc * ellAt (1 / γ) s ^ 2 / (1 / γ) * Δ ∧
      |Qr| ≤ Δ * (Cs * ((R : ℝ) ^ 2 + Zs * R) / (1 / γ)) + err)
  have herr : err = 4 * d * M * (K * tE + (d + 2) * K * Δ ^ 2) +
      4 * d * (d + 2) ^ 2 * K ^ 2 * Δ ^ 2 + 4 * d * K ^ 2 * Real.sqrt v * x * (d + 2) * Δ +
      8 * d ^ 2 * K ^ 2 * v ^ 2 * x ^ 2 + 4 * d * K ^ 2 * (v * x ^ 2) ^ 2 := rfl
  rw [hCsR, herr]
  refine ⟨by linarith, fun hnext => ?_⟩
  obtain ⟨hdom', hguard', -⟩ := hnext
  obtain ⟨hwhite', hrest'⟩ := hrates l H0 hH E γ ζ' s' hγ hdom' hguard'
  have hito := (hrest' o R (hwin s' le_rfl ζ')).1
  -- derivatives at `ζ` against `ζ'`
  have hdd : ∀ i y, |fderiv ℝ (F1 i) ζ (Pi.single y 1) - fderiv ℝ (F1 i) ζ' (Pi.single y 1)| ≤
      K * (Real.sqrt v * x) := fun i y => by
    have h := (empiricalStep_mvt (hcap i) (hball w).1).2.1
    have e : fderiv ℝ (F1 i) ζ (Pi.single y 1) - fderiv ℝ (F1 i) ζ' (Pi.single y 1) =
        (fderiv ℝ (F1 i) ζ - fderiv ℝ (F1 i) ζ') (Pi.single y 1) := rfl
    rw [e]
    refine (empiricalStep_clm_coord _ y).trans ?_
    rw [norm_sub_rev]
    exact h.trans (mul_le_mul_of_nonneg_left hnζ' hK)
  have hsq2 : ∀ a b c : ℝ, |a - b| ≤ c → a ^ 2 ≤ 2 * b ^ 2 + 2 * c ^ 2 := fun a b c h => by
    have h1 : (a - b) ^ 2 ≤ c ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
    have e : a ^ 2 = b ^ 2 + 2 * b * (a - b) + (a - b) ^ 2 := by ring
    have h2 := two_mul_le_add_sq b (a - b)
    linarith
  have hKv : (K * (Real.sqrt v * x)) ^ 2 = K ^ 2 * v * x ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hv0]; ring
  -- the scales
  have hexpΔ : Real.exp Δ ≤ 2 := empiricalStep_exp_le_two hΔ12
  have hell' : ellAt (1 / γ) s' ^ 2 ≤ 2 * ellAt (1 / γ) s ^ 2 := by
    unfold ellAt
    have e : Real.exp (s' / 2) = Real.exp (s / 2) * Real.exp (Δ / 2) := by
      rw [← Real.exp_add]; congr 1; rw [hΔ]; ring
    have e2 : Real.exp (Δ / 2) ^ 2 = Real.exp Δ := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    rw [e, mul_pow, mul_pow, e2, mul_pow]
    have h0 : 0 ≤ (1 / γ) ^ 2 * Real.exp (s / 2) ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left hexpΔ h0
    linarith
  have hellk : 1 ≤ ellAt (1 / γ) s := by
    unfold ellAt
    have h1 : 1 ≤ 1 / γ := by rw [le_div_iff₀ hγ]; linarith
    have h2 : 1 ≤ Real.exp (s / 2) := Real.one_le_exp (by linarith)
    exact one_le_mul_of_one_le_of_one_le h1 h2
  have hh' : (stateData' H0 E γ (ζ', s')).h = 1 / ellAt (1 / γ) s' ^ 2 := by
    have h := empiricalStep_sqrt_h H0 E hγ (ζ', s')
    have h0 : 0 ≤ (stateData' H0 E γ (ζ', s')).h := by
      change 0 ≤ remVar γ s' / (1 / γ)
      positivity
    rw [← Real.sq_sqrt h0, h, div_pow, one_pow]
  refine ⟨?_, ?_⟩
  · -- the bracket bound
    set c : Site l × Bool → ℝ := fun i => if i ∈ S then 2 * X i else 0 with hcdef
    have hc2 : ∑ i, c i ^ 2 = 4 * Zc := by
      have e : ∀ i, c i ^ 2 = if i ∈ S then 4 * X i ^ 2 else 0 := fun i => by
        simp only [hcdef]; split_ifs <;> ring
      simp only [e]
      rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
    set Pt : Site l → ℝ := fun y => ∑ i ∈ S, 2 * X i * fderiv ℝ (F1 i) ζ' (Pi.single y 1)
      with hPt
    have hcP : ∀ y, ∑ i, c i * fderiv ℝ (F1 i) ζ' (Pi.single y 1) = Pt y := fun y => by
      have e : ∀ i, c i * fderiv ℝ (F1 i) ζ' (Pi.single y 1) =
          if i ∈ S then 2 * X i * fderiv ℝ (F1 i) ζ' (Pi.single y 1) else 0 := fun i => by
        simp only [hcdef]; split_ifs <;> ring
      simp only [e]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    have hPt2 : ∑ y, Pt y ^ 2 ≤ q ^ 2 * γ / ((1 - q) ^ 2 * remVar γ s' *
        (stateData' H0 E γ (ζ', s')).h) * (4 * Zc) := by
      have h := hwhite' c
      rw [hc2] at h
      refine le_of_eq_of_le (Finset.sum_congr rfl fun y _ => ?_) h
      rw [← hcP y]
    have hX1 : ∑ i ∈ S, |X i| ≤ Real.sqrt S.card * Zs := by
      have h := empiricalStep_cs S (fun _ => 1) (fun i => |X i|)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at h
      exact (le_abs_self _).trans h
    have hEr : ∀ y, |A y - Pt y| ≤ 2 * K * (Real.sqrt v * x) * (Real.sqrt S.card * Zs) :=
      fun y => by
        have e : A y - Pt y = ∑ i ∈ S, 2 * X i * (fderiv ℝ (F1 i) ζ (Pi.single y 1) -
            fderiv ℝ (F1 i) ζ' (Pi.single y 1)) := by
          change empiricalStep_A S F1 ζ X y - Pt y = _
          unfold empiricalStep_A
          rw [hPt, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [e]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ i ∈ S, |2 * X i * (fderiv ℝ (F1 i) ζ (Pi.single y 1) -
              fderiv ℝ (F1 i) ζ' (Pi.single y 1))|
            ≤ ∑ i ∈ S, 2 * K * (Real.sqrt v * x) * |X i| := Finset.sum_le_sum fun i _ => by
              rw [abs_mul, abs_mul, abs_two]
              have := mul_le_mul_of_nonneg_left (hdd i y) (by positivity : (0 : ℝ) ≤ 2 * |X i|)
              exact this.trans_eq (by ring)
          _ = 2 * K * (Real.sqrt v * x) * ∑ i ∈ S, |X i| := by rw [Finset.mul_sum]
          _ ≤ _ := mul_le_mul_of_nonneg_left hX1 (by positivity)
    have hA2 : ∑ y, A y ^ 2 ≤ 2 * (∑ y, Pt y ^ 2) + 16 * d ^ 2 * K ^ 2 * v * x ^ 2 * Zc := by
      have h1 : ∀ y, A y ^ 2 ≤ 2 * Pt y ^ 2 +
          2 * (2 * K * (Real.sqrt v * x) * (Real.sqrt S.card * Zs)) ^ 2 := fun y =>
        hsq2 _ _ _ (hEr y)
      refine (Finset.sum_le_sum fun y _ => h1 y).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      have e : (2 * K * (Real.sqrt v * x) * (Real.sqrt S.card * Zs)) ^ 2 =
          4 * (K ^ 2 * v * x ^ 2) * (S.card * Zc) := by
        rw [show 2 * K * (Real.sqrt v * x) * (Real.sqrt S.card * Zs) =
          2 * (K * (Real.sqrt v * x)) * (Real.sqrt S.card * Zs) by ring, mul_pow, mul_pow, hKv,
          mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hZs2]
        ring
      rw [e]
      have h2 : (S.card : ℝ) * Zc ≤ 2 * d * Zc := mul_le_mul_of_nonneg_right hcard
        (Finset.sum_nonneg fun i _ => sq_nonneg _)
      have h3 : 0 ≤ K ^ 2 * v * x ^ 2 := by positivity
      have h4 := mul_le_mul_of_nonneg_left h2 h3
      have h5 : (Fintype.card (Site l) : ℝ) = d := rfl
      rw [h5]
      have h6 : d * (2 * (4 * (K ^ 2 * v * x ^ 2) * (S.card * Zc))) ≤
          16 * d ^ 2 * K ^ 2 * v * x ^ 2 * Zc := by
        have h7 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 8 * d)
        calc _ = 8 * d * (K ^ 2 * v * x ^ 2 * (S.card * Zc)) := by ring
          _ ≤ 8 * d * (K ^ 2 * v * x ^ 2 * (2 * d * Zc)) := h7
          _ = _ := by ring
      linarith
    have hZc0 : 0 ≤ Zc := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hfirst : v * (2 * (q ^ 2 * γ / ((1 - q) ^ 2 * remVar γ s' *
        (stateData' H0 E γ (ζ', s')).h) * (4 * Zc))) ≤ Cq * Zc * ellAt (1 / γ) s ^ 2 * γ * Δ := by
      rw [hh']
      have e : v * (2 * (q ^ 2 * γ / ((1 - q) ^ 2 * remVar γ s' * (1 / ellAt (1 / γ) s' ^ 2)) *
          (4 * Zc))) = 8 * q ^ 2 * γ * Zc * ellAt (1 / γ) s' ^ 2 / (1 - q) ^ 2 *
            (v / remVar γ s') := by
        have := hell s'
        field_simp
        ring
      rw [e, hCq]
      have h1 : 0 ≤ 8 * q ^ 2 * γ * Zc * ellAt (1 / γ) s' ^ 2 / (1 - q) ^ 2 := by positivity
      have h2 := mul_le_mul_of_nonneg_left hvβ' h1
      have h3 : 8 * q ^ 2 * γ * Zc * ellAt (1 / γ) s' ^ 2 / (1 - q) ^ 2 * (3 * Δ) ≤
          8 * q ^ 2 * γ * Zc * (2 * ellAt (1 / γ) s ^ 2) / (1 - q) ^ 2 * (3 * Δ) := by
        have : 0 ≤ 8 * q ^ 2 * γ * Zc := by positivity
        gcongr
      have e2 : 8 * q ^ 2 * γ * Zc * (2 * ellAt (1 / γ) s ^ 2) / (1 - q) ^ 2 * (3 * Δ) =
          48 * q ^ 2 / (1 - q) ^ 2 * Zc * ellAt (1 / γ) s ^ 2 * γ * Δ := by ring
      linarith
    have hsecond :
        v * (16 * d ^ 2 * K ^ 2 * v * x ^ 2 * Zc) ≤ Zc * ellAt (1 / γ) s ^ 2 * γ * Δ := by
      have e : v * (16 * d ^ 2 * K ^ 2 * v * x ^ 2 * Zc) =
          (16 * d ^ 2 * K ^ 2 * x ^ 2 * v) * (v * Zc) := by ring
      rw [e]
      have h1 : (16 * d ^ 2 * K ^ 2 * x ^ 2 * v) * (v * Zc) ≤ 1 * (v * Zc) :=
        mul_le_mul_of_nonneg_right hs3 (mul_nonneg hv0 hZc0)
      have h2 : v * Zc ≤ γ * Δ * Zc := mul_le_mul_of_nonneg_right hvγ hZc0
      have h3 : γ * Δ * Zc ≤ γ * Δ * Zc * ellAt (1 / γ) s ^ 2 :=
        le_mul_of_one_le_right (by positivity) (one_le_pow₀ hellk)
      linarith
    have hfin : v * ∑ y, A y ^ 2 ≤ (Cq + 1) * Zc * ellAt (1 / γ) s ^ 2 * γ * Δ := by
      have h1 := mul_le_mul_of_nonneg_left hA2 hv0
      have h2 := mul_le_mul_of_nonneg_left hPt2 (by linarith : (0 : ℝ) ≤ 2)
      have h3 := mul_le_mul_of_nonneg_left h2 hv0
      linarith
    have e : Cs * Zc * ellAt (1 / γ) s ^ 2 / (1 / γ) * Δ =
        Cs * Zc * ellAt (1 / γ) s ^ 2 * γ * Δ := by
      field_simp
    rw [e]
    refine hfin.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hZc0) (sq_nonneg _)) hγ.le)
      hΔ0.le)
    rw [hCs]
    linarith
  · -- the noise part on the guard at `ζ'`
    have hP5' : ∑ i ∈ S, I2 i ≤ Δ * γ * (12 * C₃ * R ^ 2) + 8 * d ^ 2 * K ^ 2 * v ^ 2 * x ^ 2 +
        4 * d * K ^ 2 * (v * x ^ 2) ^ 2 := by
      have h1 : ∀ i ∈ S, I2 i ≤ 2 * v * (2 * (∑ y, (fderiv ℝ (F1 i) ζ' (Pi.single y 1)) ^ 2) +
          2 * d * (K ^ 2 * v * x ^ 2)) + 2 * K ^ 2 * (v * x ^ 2) ^ 2 := fun i hi => by
        refine (hI i hi).2.2.trans ?_
        have hsum : ∑ y, (fderiv ℝ (F1 i) ζ (Pi.single y 1)) ^ 2 ≤
            2 * (∑ y, (fderiv ℝ (F1 i) ζ' (Pi.single y 1)) ^ 2) + 2 * d * (K ^ 2 * v * x ^ 2) := by
          have h2 : ∀ y, (fderiv ℝ (F1 i) ζ (Pi.single y 1)) ^ 2 ≤
              2 * (fderiv ℝ (F1 i) ζ' (Pi.single y 1)) ^ 2 + 2 * (K ^ 2 * v * x ^ 2) :=
            fun y => (hsq2 _ _ _ (hdd i y)).trans_eq (by rw [hKv])
          refine (Finset.sum_le_sum fun y _ => h2 y).trans_eq ?_
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]
          ring
        have := mul_le_mul_of_nonneg_left hsum (by linarith : (0 : ℝ) ≤ 2 * v)
        linarith
      refine (Finset.sum_le_sum h1).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      have h2 : 4 * v * (C₃ * R ^ 2 * γ / remVar γ s') ≤ Δ * γ * (12 * C₃ * R ^ 2) := by
        have e : 4 * v * (C₃ * R ^ 2 * γ / remVar γ s') = 4 * C₃ * R ^ 2 * γ *
            (v / remVar γ s') := by ring
        rw [e]
        have h0 : 0 ≤ 4 * C₃ * R ^ 2 * γ := by positivity
        have := mul_le_mul_of_nonneg_left hvβ' h0
        linarith
      have h3 : 2 * v * (2 * ∑ i ∈ S, ∑ y, (fderiv ℝ (F1 i) ζ' (Pi.single y 1)) ^ 2) ≤
          4 * v * (C₃ * R ^ 2 * γ / remVar γ s') := by
        have := mul_le_mul_of_nonneg_left hito (by linarith : (0 : ℝ) ≤ 4 * v)
        linarith
      have h4 : 2 * v * (S.card * (2 * d * (K ^ 2 * v * x ^ 2))) ≤
          8 * d ^ 2 * K ^ 2 * v ^ 2 * x ^ 2 := by
        have := mul_le_mul_of_nonneg_right hcard
          (by positivity : (0 : ℝ) ≤ 2 * d * (K ^ 2 * v * x ^ 2))
        have := mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ 2 * v)
        linarith
      have h5 : S.card * (2 * K ^ 2 * (v * x ^ 2) ^ 2) ≤ 4 * d * K ^ 2 * (v * x ^ 2) ^ 2 := by
        have := mul_le_mul_of_nonneg_right hcard
          (by positivity : (0 : ℝ) ≤ 2 * K ^ 2 * (v * x ^ 2) ^ 2)
        linarith
      have e : 2 * v * (2 * (∑ i ∈ S, ∑ y, (fderiv ℝ (F1 i) ζ' (Pi.single y 1)) ^ 2) +
          S.card * (2 * d * (K ^ 2 * v * x ^ 2))) = 2 * v * (2 * ∑ i ∈ S, ∑ y,
            (fderiv ℝ (F1 i) ζ' (Pi.single y 1)) ^ 2) +
          2 * v * (S.card * (2 * d * (K ^ 2 * v * x ^ 2))) := by ring
      linarith
    linarith




end One

/-! ### The error budget -/

section Budget

/-- From `a² ≤ b²` with `a, b ≥ 0`, `a ≤ b`. -/
theorem empiricalStep_le_of_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) :
    a ≤ b := by
  have := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_sq ha, Real.sqrt_sq hb] at this

/-- `c N^a ≤ N^b P^j` for `c ≤ 34²`, `a + 2 ≤ b`, `N ≥ 34` and `P ≥ 1`. -/
theorem empiricalStep_pow_gap {N P c : ℝ} (hN : 34 ≤ N) (hP : 1 ≤ P) (hc : c ≤ 1156)
    {a b : ℕ} (hab : a + 2 ≤ b) (j : ℕ) : c * N ^ a ≤ N ^ b * P ^ j := by
  have hN1 : 1 ≤ N := by linarith
  have h2 : (1156 : ℝ) ≤ N ^ 2 := by nlinarith
  have h3 : N ^ (a + 2) ≤ N ^ b := pow_le_pow_right₀ hN1 hab
  have h4 : 1 ≤ P ^ j := one_le_pow₀ hP
  have h5 : 0 ≤ N ^ a := by positivity
  calc c * N ^ a ≤ N ^ 2 * N ^ a := mul_le_mul_of_nonneg_right (hc.trans h2) h5
    _ = N ^ (a + 2) := by rw [pow_add]; ring
    _ ≤ N ^ b := h3
    _ = N ^ b * 1 := (mul_one _).symm
    _ ≤ N ^ b * P ^ j := mul_le_mul_of_nonneg_left h4 (by positivity)

/-- The Taylor and tail terms of the budget: `8dNP·taylorErr(d, v, x) ≤ 10v/N^{17} + 1/(nN^{17})`
under `v ≤ N^{−41}P^{−4}`, `e^{−x²/2} ≤ (2ndN^{21}P²)^{−1}`, `d ≤ N`, `1 ≤ x`, `x² ≤ N`. -/
theorem empiricalStep_err_taylor {N P d x v n : ℝ} (hN : 34 ≤ N) (hP : 1 ≤ P) (hd : 1 ≤ d)
    (hdN : d ≤ N) (hx : 1 ≤ x) (hxN : x ^ 2 ≤ N) (hv : 0 ≤ v) (hvμ : v * (N ^ 41 * P ^ 4) ≤ 1)
    (hn : 1 ≤ n) (he : Real.exp (-x ^ 2 / 2) * (2 * n * d * N ^ 21 * P ^ 2) ≤ 1) :
    4 * d * (2 * N) * (P * taylorErr d v x) ≤ 10 * v / N ^ 17 + 1 / (n * N ^ 17) := by
  have hN1 : 1 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  have hP0 : 0 < P := by linarith
  have hd0 : 0 ≤ d := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hNk : ∀ k : ℕ, 1 ≤ N ^ k := fun k => one_le_pow₀ hN1
  set s0 := Real.sqrt v with hs0
  have hs00 : 0 ≤ s0 := Real.sqrt_nonneg v
  have hs02 : s0 ^ 2 = v := Real.sq_sqrt hv
  have hsx : s0 * x ≤ 1 / (N ^ 20 * P ^ 2) := by
    refine empiricalStep_le_of_sq (by positivity) (by positivity) ?_
    rw [mul_pow, hs02, div_pow, one_pow, le_div_iff₀ (by positivity)]
    calc v * x ^ 2 * (N ^ 20 * P ^ 2) ^ 2 ≤ v * N * (N ^ 20 * P ^ 2) ^ 2 := by gcongr
      _ = v * (N ^ 41 * P ^ 4) := by ring
      _ ≤ 1 := hvμ
  have hs012 : s0 ≤ 1 / 12 := by
    refine (le_mul_of_one_le_right hs00 hx).trans (hsx.trans ?_)
    rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
    have := empiricalStep_pow_gap hN hP (c := 12) (by norm_num) (a := 0) (b := 20)
      (by norm_num) 2
    simpa using this
  have hte : taylorErr d v x ≤ d * Real.sqrt d * (v * s0) / 2 +
      (s0 / x + v / 2) * (d * (3 * N) * Real.exp (-x ^ 2 / 2)) := by
    unfold taylorErr gaussTail
    have h1 : d ^ (3 / 2 : ℝ) = d * Real.sqrt d := by
      rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
        Real.rpow_add' hd0 (by norm_num), Real.rpow_one]
    have h2 : v ^ (3 / 2 : ℝ) = v * s0 := by
      rw [hs0, Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
        Real.rpow_add' hv (by norm_num), Real.rpow_one]
    rw [h1, h2]
    have h3 : x + 1 + d ≤ 3 * N := by nlinarith
    have h4 : 0 ≤ s0 / x + v / 2 := by positivity
    gcongr
  have he' : Real.exp (-x ^ 2 / 2) ≤ 1 / (2 * n * d * N ^ 21 * P ^ 2) := by
    rw [le_div_iff₀ (by positivity)]; exact he
  have hexp0 : 0 ≤ Real.exp (-x ^ 2 / 2) := (Real.exp_pos _).le
  have ha : 4 * d * (2 * N) * (P * (d * Real.sqrt d * (v * s0) / 2)) ≤ 4 * v / N ^ 17 := by
    have hq : d * d * Real.sqrt d * N * s0 ≤ 1 / (N ^ 17 * P ^ 2) := by
      refine empiricalStep_le_of_sq (by positivity) (by positivity) ?_
      have e : (d * d * Real.sqrt d * N * s0) ^ 2 = d ^ 5 * N ^ 2 * v := by
        rw [show d * d * Real.sqrt d * N * s0 = d ^ 2 * N * (Real.sqrt d * s0) by ring, mul_pow,
          mul_pow, mul_pow, Real.sq_sqrt hd0, hs02]
        ring
      rw [e, div_pow, one_pow, le_div_iff₀ (by positivity)]
      calc d ^ 5 * N ^ 2 * v * (N ^ 17 * P ^ 2) ^ 2 ≤ N ^ 5 * N ^ 2 * v * (N ^ 17 * P ^ 2) ^ 2 := by
            gcongr
        _ = v * (N ^ 41 * P ^ 4) := by ring
        _ ≤ 1 := hvμ
    have e : 4 * d * (2 * N) * (P * (d * Real.sqrt d * (v * s0) / 2)) =
        4 * P * v * (d * d * Real.sqrt d * N * s0) := by ring
    rw [e]
    calc 4 * P * v * (d * d * Real.sqrt d * N * s0) ≤ 4 * P * v * (1 / (N ^ 17 * P ^ 2)) := by
          gcongr
      _ = 4 * v / N ^ 17 * (1 / P) := by field_simp
      _ ≤ 4 * v / N ^ 17 * 1 := by
          gcongr
          rw [div_le_one hP0]; exact hP
      _ = _ := mul_one _
  have hb : 4 * d * (2 * N) * (P * (s0 / x * (d * (3 * N) * Real.exp (-x ^ 2 / 2)))) ≤
      1 / (n * N ^ 17) := by
    have e : 4 * d * (2 * N) * (P * (s0 / x * (d * (3 * N) * Real.exp (-x ^ 2 / 2)))) =
        24 * d ^ 2 * N ^ 2 * P * s0 / x * Real.exp (-x ^ 2 / 2) := by ring
    rw [e]
    calc 24 * d ^ 2 * N ^ 2 * P * s0 / x * Real.exp (-x ^ 2 / 2)
        ≤ 24 * d ^ 2 * N ^ 2 * P * s0 / 1 * (1 / (2 * n * d * N ^ 21 * P ^ 2)) := by
          gcongr
      _ = 12 * s0 * (d / (n * N ^ 19 * P)) := by field_simp; ring
      _ ≤ 1 * (N / (n * N ^ 19 * 1)) := by
          gcongr
          linarith
      _ = 1 / (n * N ^ 18) := by field_simp
      _ ≤ 1 / (n * N ^ 17) := by
          gcongr
          norm_num
  have hc : 4 * d * (2 * N) * (P * (v / 2 * (d * (3 * N) * Real.exp (-x ^ 2 / 2)))) ≤
      6 * v / N ^ 17 := by
    calc 4 * d * (2 * N) * (P * (v / 2 * (d * (3 * N) * Real.exp (-x ^ 2 / 2))))
        ≤ 4 * d * (2 * N) * (P * (v / 2 * (d * (3 * N) * (1 / (2 * n * d * N ^ 21 * P ^ 2))))) := by
          gcongr
      _ = 6 * v / N ^ 17 * (d / (n * P * N ^ 2)) := by field_simp; ring
      _ ≤ 6 * v / N ^ 17 * 1 := by
          gcongr
          rw [div_le_one (by positivity)]
          calc d ≤ N := hdN
            _ = 1 * 1 * N := by ring
            _ ≤ n * P * N ^ 2 := by
                gcongr
                exact le_self_pow₀ hN1 (by norm_num)
      _ = _ := mul_one _
  have h1 : 4 * d * (2 * N) * (P * taylorErr d v x) ≤ 4 * d * (2 * N) * (P *
      (d * Real.sqrt d * (v * s0) / 2 + (s0 / x + v / 2) * (d * (3 * N) *
        Real.exp (-x ^ 2 / 2)))) := by gcongr
  have e : 4 * d * (2 * N) * (P * (d * Real.sqrt d * (v * s0) / 2 + (s0 / x + v / 2) *
      (d * (3 * N) * Real.exp (-x ^ 2 / 2)))) =
      4 * d * (2 * N) * (P * (d * Real.sqrt d * (v * s0) / 2)) +
      4 * d * (2 * N) * (P * (s0 / x * (d * (3 * N) * Real.exp (-x ^ 2 / 2)))) +
      4 * d * (2 * N) * (P * (v / 2 * (d * (3 * N) * Real.exp (-x ^ 2 / 2)))) := by ring
  have e2 : 10 * v / N ^ 17 = 4 * v / N ^ 17 + 6 * v / N ^ 17 := by ring
  linarith

/-- The error budget of one step under the mesh `Δ ≤ N^{−41}P^{−4}` and the truncation
`e^{−x²/2} ≤ (2ndN^{21}P²)^{−1}`, `d ≤ N`, `1 ≤ x`, `x² ≤ N`, with `M = 2N`, `K = P`: the step
error is at most `14Δ/N^{18} + 11v/N^{17} + 1/(nN^{17})` and the last-step errors at most
`9/N^{17}`. -/
theorem empiricalStep_err {N P d x v Δ n : ℝ} (hN : 34 ≤ N) (hP : 1 ≤ P) (hd : 1 ≤ d)
    (hdN : d ≤ N) (hx : 1 ≤ x) (hxN : x ^ 2 ≤ N) (hv : 0 ≤ v) (hvΔ : v ≤ Δ)
    (hΔ : Δ * (N ^ 41 * P ^ 4) ≤ 1) (hn : 1 ≤ n)
    (he : Real.exp (-x ^ 2 / 2) * (2 * n * d * N ^ 21 * P ^ 2) ≤ 1) :
    4 * d * (2 * N) * (P * taylorErr d v x + (d + 2) * P * Δ ^ 2) +
        4 * d * (d + 2) ^ 2 * P ^ 2 * Δ ^ 2 + 4 * d * P ^ 2 * Real.sqrt v * x * (d + 2) * Δ +
        8 * d ^ 2 * P ^ 2 * v ^ 2 * x ^ 2 + 4 * d * P ^ 2 * (v * x ^ 2) ^ 2 ≤
      14 * Δ / N ^ 18 + 11 * v / N ^ 17 + 1 / (n * N ^ 17) ∧
    4 * d ^ 2 * P ^ 2 * v + 4 * d ^ 2 * (2 * N) * P * Real.sqrt v * x ≤ 9 / N ^ 17 := by
  have hN1 : 1 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  have hP0 : 0 < P := by linarith
  have hd0 : 0 ≤ d := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hΔ0 : 0 ≤ Δ := hv.trans hvΔ
  set μ := 1 / (N ^ 41 * P ^ 4) with hμ
  have hΔμ : Δ ≤ μ := by rw [hμ, le_div_iff₀ (by positivity)]; exact hΔ
  have hvμ : v ≤ μ := hvΔ.trans hΔμ
  have hvμ' : v * (N ^ 41 * P ^ 4) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hvΔ (by positivity)).trans hΔ
  have htay := empiricalStep_err_taylor hN hP hd hdN hx hxN hv hvμ' hn he
  set s0 := Real.sqrt v with hs0
  have hs00 : 0 ≤ s0 := Real.sqrt_nonneg v
  have hs02 : s0 ^ 2 = v := Real.sq_sqrt hv
  have hsx : s0 * x ≤ 1 / (N ^ 20 * P ^ 2) := by
    refine empiricalStep_le_of_sq (by positivity) (by positivity) ?_
    rw [mul_pow, hs02, div_pow, one_pow, le_div_iff₀ (by positivity)]
    calc v * x ^ 2 * (N ^ 20 * P ^ 2) ^ 2 ≤ v * N * (N ^ 20 * P ^ 2) ^ 2 := by gcongr
      _ = v * (N ^ 41 * P ^ 4) := by ring
      _ ≤ 1 := hvμ'
  have hd2 : d + 2 ≤ 3 * N := by linarith
  have hT2 : 4 * d * (2 * N) * ((d + 2) * P * Δ ^ 2) ≤ Δ / N ^ 18 := by
    calc 4 * d * (2 * N) * ((d + 2) * P * Δ ^ 2) ≤ 4 * N * (2 * N) * (3 * N * P * (Δ * μ)) := by
          gcongr
          rw [sq]; exact mul_le_mul_of_nonneg_left hΔμ hΔ0
      _ = 24 * Δ / (N ^ 38 * P ^ 3) := by rw [hμ]; field_simp; ring
      _ ≤ Δ / N ^ 18 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h1 := empiricalStep_pow_gap hN hP (c := 24) (by norm_num) (a := 18) (b := 38)
            (by norm_num) 3
          calc 24 * Δ * N ^ 18 = Δ * (24 * N ^ 18) := by ring
            _ ≤ Δ * (N ^ 38 * P ^ 3) := mul_le_mul_of_nonneg_left h1 hΔ0
  have hT3 : 4 * d * (d + 2) ^ 2 * P ^ 2 * Δ ^ 2 ≤ Δ / N ^ 18 := by
    calc 4 * d * (d + 2) ^ 2 * P ^ 2 * Δ ^ 2 ≤ 4 * N * (3 * N) ^ 2 * P ^ 2 * (Δ * μ) := by
          gcongr
          rw [sq]; exact mul_le_mul_of_nonneg_left hΔμ hΔ0
      _ = 36 * Δ / (N ^ 38 * P ^ 2) := by rw [hμ]; field_simp; ring
      _ ≤ Δ / N ^ 18 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h1 := empiricalStep_pow_gap hN hP (c := 36) (by norm_num) (a := 18) (b := 38)
            (by norm_num) 2
          calc 36 * Δ * N ^ 18 = Δ * (36 * N ^ 18) := by ring
            _ ≤ Δ * (N ^ 38 * P ^ 2) := mul_le_mul_of_nonneg_left h1 hΔ0
  have hT4 : 4 * d * P ^ 2 * s0 * x * (d + 2) * Δ ≤ 12 * Δ / N ^ 18 := by
    calc 4 * d * P ^ 2 * s0 * x * (d + 2) * Δ = 4 * d * P ^ 2 * (s0 * x) * (d + 2) * Δ := by ring
      _ ≤ 4 * N * P ^ 2 * (1 / (N ^ 20 * P ^ 2)) * (3 * N) * Δ := by gcongr
      _ = 12 * Δ / N ^ 18 := by field_simp; ring
  have hT5 : 8 * d ^ 2 * P ^ 2 * v ^ 2 * x ^ 2 ≤ v / N ^ 18 := by
    calc 8 * d ^ 2 * P ^ 2 * v ^ 2 * x ^ 2 ≤ 8 * N ^ 2 * P ^ 2 * (v * μ) * N := by
          gcongr
          rw [sq]; exact mul_le_mul_of_nonneg_left hvμ hv
      _ = 8 * v / (N ^ 38 * P ^ 2) := by rw [hμ]; field_simp
      _ ≤ v / N ^ 18 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h1 := empiricalStep_pow_gap hN hP (c := 8) (by norm_num) (a := 18) (b := 38)
            (by norm_num) 2
          calc 8 * v * N ^ 18 = v * (8 * N ^ 18) := by ring
            _ ≤ v * (N ^ 38 * P ^ 2) := mul_le_mul_of_nonneg_left h1 hv
  have hT6 : 4 * d * P ^ 2 * (v * x ^ 2) ^ 2 ≤ v / N ^ 18 := by
    have hx4 : (x ^ 2) ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ (by positivity) hxN 2
    calc 4 * d * P ^ 2 * (v * x ^ 2) ^ 2 = 4 * d * P ^ 2 * ((v * v) * (x ^ 2) ^ 2) := by ring
      _ ≤ 4 * N * P ^ 2 * ((v * μ) * N ^ 2) := by
          gcongr
      _ = 4 * v / (N ^ 38 * P ^ 2) := by rw [hμ]; field_simp
      _ ≤ v / N ^ 18 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h1 := empiricalStep_pow_gap hN hP (c := 4) (by norm_num) (a := 18) (b := 38)
            (by norm_num) 2
          calc 4 * v * N ^ 18 = v * (4 * N ^ 18) := by ring
            _ ≤ v * (N ^ 38 * P ^ 2) := mul_le_mul_of_nonneg_left h1 hv
  have h5 : v / N ^ 18 + v / N ^ 18 ≤ v / N ^ 17 := by
    have h6 : v / N ^ 18 * 2 ≤ v / N ^ 18 * N := by
      gcongr; linarith
    have e5 : v / N ^ 18 * N = v / N ^ 17 := by field_simp
    linarith
  refine ⟨?_, ?_⟩
  · have e2 : 4 * d * (2 * N) * (P * taylorErr d v x + (d + 2) * P * Δ ^ 2) =
        4 * d * (2 * N) * (P * taylorErr d v x) + 4 * d * (2 * N) * ((d + 2) * P * Δ ^ 2) := by
      ring
    have e3 : 4 * d * P ^ 2 * Real.sqrt v * x * (d + 2) * Δ =
        4 * d * P ^ 2 * s0 * x * (d + 2) * Δ := rfl
    have e4 : 14 * Δ / N ^ 18 = Δ / N ^ 18 + Δ / N ^ 18 + 12 * Δ / N ^ 18 := by ring
    have e6 : 11 * v / N ^ 17 = 10 * v / N ^ 17 + v / N ^ 17 := by ring
    linarith
  · have hL1 : 4 * d ^ 2 * P ^ 2 * v ≤ 1 / N ^ 17 := by
      calc 4 * d ^ 2 * P ^ 2 * v ≤ 4 * N ^ 2 * P ^ 2 * μ := by gcongr
        _ = 4 / (N ^ 39 * P ^ 2) := by rw [hμ]; field_simp
        _ ≤ 1 / N ^ 17 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
            exact empiricalStep_pow_gap hN hP (c := 4) (by norm_num) (a := 17) (b := 39)
              (by norm_num) 2
    have hL2 : 4 * d ^ 2 * (2 * N) * P * s0 * x ≤ 8 / N ^ 17 := by
      calc 4 * d ^ 2 * (2 * N) * P * s0 * x = 4 * d ^ 2 * (2 * N) * P * (s0 * x) := by ring
        _ ≤ 4 * N ^ 2 * (2 * N) * P * (1 / (N ^ 20 * P ^ 2)) := by gcongr
        _ = 8 / N ^ 17 * (1 / P) := by field_simp; ring
        _ ≤ 8 / N ^ 17 * 1 := by
            gcongr
            rw [div_le_one hP0]; exact hP
        _ = _ := mul_one _
    have e : 9 / N ^ 17 = 1 / N ^ 17 + 8 / N ^ 17 := by ring
    have e3 : 4 * d ^ 2 * (2 * N) * P * Real.sqrt v * x = 4 * d ^ 2 * (2 * N) * P * s0 * x := rfl
    linarith

/-- The smallness conditions of one step under the mesh `Δ ≤ N^{−41}P^{−4}`, `N ≥ 34`,
`2C₁² ≤ N`, `4C₁ ≤ N`, `d ≤ N`, `x² ≤ N`. -/
theorem empiricalStep_small {N P d x v Δ C₁ : ℝ} (hN : 34 ≤ N) (hP : 1 ≤ P) (hd : 1 ≤ d)
    (hdN : d ≤ N) (hx : 1 ≤ x) (hxN : x ^ 2 ≤ N) (hv : 0 ≤ v) (hvΔ : v ≤ Δ)
    (hΔ : Δ * (N ^ 41 * P ^ 4) ≤ 1) (hC : 0 < C₁) (hC1 : 2 * C₁ ^ 2 ≤ N) (hC2 : 4 * C₁ ≤ N) :
    Δ ≤ 1 / 2 ∧ 2 * Δ * C₁ ^ 2 ≤ 1 ∧ 2 * P * Real.sqrt v * x * (2 * d) * C₁ ≤ 1 ∧
      16 * d ^ 2 * P ^ 2 * x ^ 2 * v ≤ 1 := by
  have hN1 : 1 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  have hP0 : 0 < P := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hΔ0 : 0 ≤ Δ := hv.trans hvΔ
  have hNN : N ≤ N ^ 41 * P ^ 4 := by
    have h1 : N ≤ N ^ 41 := le_self_pow₀ hN1 (by norm_num)
    have h2 : 1 ≤ P ^ 4 := one_le_pow₀ hP
    nlinarith [pow_pos hN0 41]
  have hΔN : Δ * N ≤ 1 := (mul_le_mul_of_nonneg_left hNN hΔ0).trans hΔ
  have hvμ' : v * (N ^ 41 * P ^ 4) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hvΔ (by positivity)).trans hΔ
  have hs02 : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv
  have hsx : Real.sqrt v * x ≤ 1 / (N ^ 20 * P ^ 2) := by
    refine empiricalStep_le_of_sq (by positivity) (by positivity) ?_
    rw [mul_pow, hs02, div_pow, one_pow, le_div_iff₀ (by positivity)]
    calc v * x ^ 2 * (N ^ 20 * P ^ 2) ^ 2 ≤ v * N * (N ^ 20 * P ^ 2) ^ 2 := by gcongr
      _ = v * (N ^ 41 * P ^ 4) := by ring
      _ ≤ 1 := hvμ'
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · calc 2 * P * Real.sqrt v * x * (2 * d) * C₁ = (Real.sqrt v * x) * (P * d * (4 * C₁)) := by
          ring
      _ ≤ 1 / (N ^ 20 * P ^ 2) * (P * N * N) := by gcongr
      _ = N ^ 2 / (N ^ 20 * P) := by field_simp
      _ ≤ 1 := by
          rw [div_le_one (by positivity)]
          have h1 : N ^ 2 ≤ N ^ 20 := pow_le_pow_right₀ hN1 (by norm_num)
          nlinarith [pow_pos hN0 20]
  · calc 16 * d ^ 2 * P ^ 2 * x ^ 2 * v ≤ 16 * N ^ 2 * P ^ 2 * N * v := by gcongr
      _ = 16 / (N ^ 38 * P ^ 2) * (v * (N ^ 41 * P ^ 4)) := by field_simp
      _ ≤ 16 / (N ^ 38 * P ^ 2) * 1 := by gcongr
      _ ≤ 1 := by
          rw [mul_one, div_le_one (by positivity)]
          have := empiricalStep_pow_gap hN hP (c := 16) (by norm_num) (a := 0) (b := 38)
            (by norm_num) 2
          simpa using this

/-- The squared bounds of the centered steps sum to at most `N^{−16}`: for `0 ≤ u_j` with
`u_j ≤ N^{−41}P^{−4}` and `Σ_j u_j ≤ 1`, `Σ_j (2 · 2d(4NP + P²) u_j x²)² ≤ N^{−16}`. -/
theorem empiricalStep_ddc {N P d x : ℝ} (hN : 34 ≤ N) (hP : 1 ≤ P) (hd : 1 ≤ d) (hdN : d ≤ N)
    (hx : 1 ≤ x) (hxN : x ^ 2 ≤ N) (u : ℕ → ℝ) (n : ℕ) (hu : ∀ j, 0 ≤ u j)
    (huμ : ∀ j, u j * (N ^ 41 * P ^ 4) ≤ 1) (hsum : ∑ j ∈ Finset.range n, u j ≤ 1) :
    ∑ j ∈ Finset.range n, (2 * (2 * d * (2 * (2 * N) * P + P ^ 2) * (u j * x ^ 2))) ^ 2 ≤
      N ^ (-16 : ℝ) := by
  have hN1 : 1 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  have hP0 : 0 < P := by linarith
  set c := 4 * d * (4 * N * P + P ^ 2) * x ^ 2 with hc
  have hc0 : 0 ≤ c := by
    have : 0 ≤ d := by linarith
    positivity
  have hcb : c ≤ 20 * N ^ 3 * P ^ 2 := by
    have h1 : 4 * N * P + P ^ 2 ≤ 5 * N * P ^ 2 := by
      have : P ≤ P ^ 2 := le_self_pow₀ hP (by norm_num)
      nlinarith
    calc c ≤ 4 * N * (5 * N * P ^ 2) * N := by
          rw [hc]
          gcongr
      _ = 20 * N ^ 3 * P ^ 2 := by ring
  have e : ∀ j, (2 * (2 * d * (2 * (2 * N) * P + P ^ 2) * (u j * x ^ 2))) ^ 2 =
      c ^ 2 * (u j * u j) := fun j => by rw [hc]; ring
  simp only [e]
  rw [← Finset.mul_sum]
  set μ := 1 / (N ^ 41 * P ^ 4) with hμ
  have hu2 : ∑ j ∈ Finset.range n, u j * u j ≤ μ := by
    calc ∑ j ∈ Finset.range n, u j * u j ≤ ∑ j ∈ Finset.range n, u j * μ :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
            (by rw [hμ, le_div_iff₀ (by positivity)]; exact huμ j) (hu j)
      _ = (∑ j ∈ Finset.range n, u j) * μ := by rw [Finset.sum_mul]
      _ ≤ 1 * μ := mul_le_mul_of_nonneg_right hsum (by positivity)
      _ = μ := one_mul _
  have hpow : N ^ (-16 : ℝ) = 1 / N ^ 16 := by
    rw [Real.rpow_neg hN0.le, show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      one_div]
  rw [hpow]
  calc c ^ 2 * ∑ j ∈ Finset.range n, u j * u j ≤ (20 * N ^ 3 * P ^ 2) ^ 2 * μ := by
        gcongr
        exact Finset.sum_nonneg fun j _ => mul_nonneg (hu j) (hu j)
    _ = 400 / (N ^ 35 * P ^ 0) := by rw [hμ]; field_simp; ring
    _ ≤ 1 / N ^ 16 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        have := empiricalStep_pow_gap hN hP (c := 400) (by norm_num) (a := 16) (b := 35)
          (by norm_num) 0
        simpa using this

end Budget

end Anderson2D.Spatial
