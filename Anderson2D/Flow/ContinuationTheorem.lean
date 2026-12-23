module

public import Anderson2D.Flow.RunHyp
public import Anderson2D.Flow.HighImprove
public import Anderson2D.Flow.ContinuationTheoremSteps
public import Anderson2D.Flow.RunCompare

/-!
# The continuation theorem at run level

The stop of the continuation with the compactness test on a finite list of accuracies, its
measurability and stop step, and the continuation theorem of §9.1.2 over the comparison facts
along the run.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Warm

noncomputable section

namespace Anderson2D.Flow

open Anderson2D.Spatial

/-- The violation event of the stop of the continuation (§9.1.3) with the compactness test (9.7)
on a finite list `W` of accuracies: the common tests fail, or the shell bound (6.21) at the
ceilings on `low`, or (9.7) at some `w ∈ W`, fails at node `j`. -/
def contBad' {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (r : Run l n Ωs) (sc : Schedule) (Gs : ℕ → Spatial.CellGrid l) (C₀ η₀ wlen : ℝ)
    (low : Finset ℕ) (Hc Hp : ℕ → ℝ) (env : ℝ → ℝ) (Csh Cε : ℝ) (Rst : ℝ → ℝ) (W : Finset ℝ)
    (j : ℕ) (ω : GridSpace (Site l) n Ωs) : Prop :=
  commonBad r sc Gs C₀ η₀ wlen low Hc Hp env j ω ∨
    ¬ ((∀ j' ∈ low, Shell (r.dat ω j) Csh j' (ceilH (Hc j') (Hp j') (r.t 0) (r.t j))) ∧
      ∀ w ∈ W, Compact (r.dat ω j) (Gs j) (1 / 24) Cε w (Rst w))

section Meas

variable {α : Type*} [MeasurableSpace α] {l : ℕ} [NeZero l]

/-- A predicate closed in a separable variable and measurable at each value of it stays
measurable under the universal quantifier. -/
private theorem ct_forall {X : Type*} [TopologicalSpace X]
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

/-- The masses `c`, the scaled distances `ρ` and the kernel `P` of (5.9) of a measurable state
are measurable. -/
private theorem ct_meas_state {D : α → RespData l} (hD : Measurable (fun a => (D a).m) ∧
      Measurable (fun a => (D a).β) ∧ Measurable (fun a => (D a).G) ∧
      Measurable (fun a => (D a).ν)) :
    (∀ x, Measurable fun a => (D a).mass x) ∧ (∀ x z, Measurable fun a => (D a).rho x z) ∧
      ∀ x z, Measurable fun a => (D a).P x z := by
  obtain ⟨hm, hβ, hG, hν⟩ := hD
  have hmass : ∀ x, Measurable fun a => (D a).mass x := fun x => by
    simp only [RespData.mass, RespData.h, RespData.y]
    fun_prop
  have hC : ∀ x z, Measurable fun a => (D a).C x z := fun x z => by
    simp only [RespData.C, RespData.y, Matrix.of_apply]
    have := hG.eval_matrix (i := x) (j := z)
    fun_prop
  refine ⟨hmass, fun x z => ?_, fun x z => ?_⟩
  · simp only [RespData.rho, RespData.h]
    fun_prop
  · have h1 := hmass x
    have h2 := hmass z
    have h3 := hC x z
    simp only [RespData.P, RespData.D]
    fun_prop

/-- `‖M‖_{L²(c)} ≤ t` is measurable for measurable masses and entries. -/
private theorem ct_meas_L2cLe {c : α → Site l → ℝ} {M : α → Matrix (Site l) (Site l) ℂ}
    (hc : ∀ y, Measurable fun a => c a y) (hM : ∀ x z, Measurable fun a => M a x z) (t : ℝ) :
    Measurable fun a => L2cLe (c a) (M a) t := by
  unfold L2cLe
  refine ct_forall (fun a => ?_) (fun f => ?_)
  · have hcont : Continuous fun f : Site l → ℂ => M a *ᵥ f :=
      continuous_const.matrix_mulVec continuous_id
    exact isClosed_le (continuous_finsetSum _ fun y _ => continuous_const.mul
      ((continuous_norm.comp ((continuous_apply y).comp hcont)).pow 2))
      (continuous_const.mul (continuous_finsetSum _ fun y _ => continuous_const.mul
        ((continuous_norm.comp (continuous_apply y)).pow 2)))
  · have hv : ∀ y, Measurable fun a => (M a *ᵥ f) y := fun y => by
      simp only [Matrix.mulVec, dotProduct]
      have := fun z => hM y z
      fun_prop
    exact measurableSet_setOfPred.1 (measurableSet_le
      (Finset.measurable_sum _ fun y _ => (hc y).mul ((hv y).norm.pow_const 2))
      (measurable_const.mul (Finset.measurable_sum _ fun y _ => (hc y).mul measurable_const)))

/-- A test `∀ R ≥ a, P R` whose failure persists to the left of each `R₀ > a` reduces to `a`
and the rationals above `a`. -/
private theorem ct_left_iff {P : ℝ → Prop} (a : ℝ)
    (hP : ∀ R₀, a < R₀ → ¬ P R₀ → ∀ᶠ R in nhdsWithin R₀ (Set.Iio R₀), ¬ P R) :
    (∀ R, a ≤ R → P R) ↔ P a ∧ ∀ q : ℚ, a < q → P q := by
  refine ⟨fun h => ⟨h a le_rfl, fun q hq => h q hq.le⟩, fun ⟨ha, hq⟩ R₀ hR₀ => ?_⟩
  rcases eq_or_lt_of_le hR₀ with h | h
  · rw [← h]
    exact ha
  by_contra hn
  have hev : ∀ᶠ R in nhdsWithin R₀ (Set.Iio R₀), ¬ P R ∧ a < R :=
    (hP R₀ h hn).and (nhdsWithin_le_nhds (lt_mem_nhds h))
  obtain ⟨u, hu, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hev
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hu
  obtain ⟨e1, e2⟩ := hsub ⟨hq1, hq2⟩
  exact e1 (hq q e2)

/-- A failure of `‖M_R‖_{L²(c)} ≤ t(R)` at `R₀` persists to the left of `R₀` when `M_R` is
constant to the left of `R₀` and `t` is continuous at `R₀`. -/
private theorem ct_L2_left {c : Site l → ℝ} {M : ℝ → Matrix (Site l) (Site l) ℂ} {t : ℝ → ℝ}
    (R₀ : ℝ) (hM : ∀ᶠ R in nhdsWithin R₀ (Set.Iio R₀), M R = M R₀) (ht : ContinuousAt t R₀)
    (h : ¬ L2cLe c (M R₀) (t R₀)) :
    ∀ᶠ R in nhdsWithin R₀ (Set.Iio R₀), ¬ L2cLe c (M R) (t R) := by
  unfold L2cLe at h ⊢
  push Not at h
  obtain ⟨f, hf⟩ := h
  have ht2 : ∀ᶠ R in nhdsWithin R₀ (Set.Iio R₀),
      t R ^ 2 * ∑ a, c a * ‖f a‖ ^ 2 < ∑ a, c a * ‖(M R₀ *ᵥ f) a‖ ^ 2 :=
    nhdsWithin_le_nhds (((ht.pow 2).mul continuousAt_const).eventually (gt_mem_nhds hf))
  filter_upwards [hM, ht2] with R h1 h2
  push Not
  exact ⟨f, by rw [h1]; exact h2⟩

/-- The shell kernel `1_{R ≤ ρ < 2R}P` is constant to the left of each `R₀`. -/
private theorem ct_shell_ev (ρ P : Site l → Site l → ℝ) (R₀ : ℝ) :
    ∀ᶠ R in nhdsWithin R₀ (Set.Iio R₀),
      (of fun a b => ((if R ≤ ρ a b ∧ ρ a b < 2 * R then P a b else 0 : ℝ) : ℂ)) =
        of fun a b => ((if R₀ ≤ ρ a b ∧ ρ a b < 2 * R₀ then P a b else 0 : ℝ) : ℂ) := by
  have hev : ∀ a b, ∀ᶠ R in nhdsWithin R₀ (Set.Iio R₀),
      (if R ≤ ρ a b ∧ ρ a b < 2 * R then P a b else 0) =
        if R₀ ≤ ρ a b ∧ ρ a b < 2 * R₀ then P a b else 0 := by
    intro a b
    by_cases h1 : R₀ ≤ ρ a b ∧ ρ a b < 2 * R₀
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (lt_mem_nhds (show ρ a b / 2 < R₀ by linarith only [h1.2]))]
        with R hR hR2
      have hR' : R < R₀ := hR
      rw [ite_eq_left h1, ite_eq_left ⟨hR'.le.trans h1.1, by linarith only [hR2]⟩]
    · rw [not_and_or, not_le, not_lt] at h1
      rcases h1 with h1 | h1
      · filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds h1)] with R hR
        rw [ite_eq_right (fun h => absurd h.1 (not_le.2 hR)),
          ite_eq_right (fun h => absurd h.1 (not_le.2 h1))]
      · filter_upwards [self_mem_nhdsWithin] with R hR
        have hR' : R < R₀ := hR
        rw [ite_eq_right (fun h => by linarith only [h.2, hR', h1]),
          ite_eq_right (fun h => by linarith only [h.2, h1])]
  filter_upwards [Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => hev a b]
    with R hR
  ext a b
  simp only [Matrix.of_apply, hR a b]

/-- The far kernel `1_{R ≤ ρ}P` is constant to the left of each `R₀`. -/
private theorem ct_far_ev (ρ P : Site l → Site l → ℝ) (R₀ : ℝ) :
    ∀ᶠ R in nhdsWithin R₀ (Set.Iio R₀),
      (of fun a b => ((if R ≤ ρ a b then P a b else 0 : ℝ) : ℂ)) =
        of fun a b => ((if R₀ ≤ ρ a b then P a b else 0 : ℝ) : ℂ) := by
  have hev : ∀ a b, ∀ᶠ R in nhdsWithin R₀ (Set.Iio R₀),
      (if R ≤ ρ a b then P a b else 0) = if R₀ ≤ ρ a b then P a b else 0 := by
    intro a b
    by_cases h1 : R₀ ≤ ρ a b
    · filter_upwards [self_mem_nhdsWithin] with R hR
      have hR' : R < R₀ := hR
      rw [ite_eq_left h1, ite_eq_left (hR'.le.trans h1)]
    · rw [not_le] at h1
      filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds h1)] with R hR
      rw [ite_eq_right (not_le.2 hR), ite_eq_right (not_le.2 h1)]
  filter_upwards [Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => hev a b]
    with R hR
  ext a b
  simp only [Matrix.of_apply, hR a b]

/-- The shell bound (6.21) is measurable in a measurable state. -/
private theorem ct_meas_shell {D : α → RespData l} (hD : Measurable (fun a => (D a).m) ∧
      Measurable (fun a => (D a).β) ∧ Measurable (fun a => (D a).G) ∧
      Measurable (fun a => (D a).ν)) (C : ℝ) (j : ℕ) (K : ℝ) :
    Measurable fun a => Shell (D a) C j K := by
  obtain ⟨hc, hρ, hP⟩ := ct_meas_state hD
  set Mat : α → ℝ → Matrix (Site l) (Site l) ℂ := fun a R =>
    of fun x z => ((if R ≤ (D a).rho x z ∧ (D a).rho x z < 2 * R then (D a).P x z else 0 : ℝ) : ℂ)
    with hMat
  set t : ℝ → ℝ := fun R => C * min 1 (K ^ (1 / 3 : ℝ) * R ^ (-(2 * j : ℝ) / 3)) with ht
  have e : (fun a => Shell (D a) C j K) = fun a => L2cLe (D a).mass (Mat a 1) (t 1) ∧
      ∀ q : ℚ, (1 : ℝ) < q → L2cLe (D a).mass (Mat a q) (t q) := by
    funext a
    refine propext (ct_left_iff (P := fun R => L2cLe (D a).mass (Mat a R) (t R)) 1
      fun R₀ hR₀ hn => ct_L2_left R₀ (ct_shell_ev _ _ R₀) ?_ hn)
    exact continuousAt_const.mul (continuousAt_const.min (continuousAt_const.mul
      (Real.continuousAt_rpow_const _ _ (Or.inl (by linarith only [hR₀])))))
  have hMm : ∀ R x z, Measurable fun a => Mat a R x z := fun R x z => by
    simp only [hMat, Matrix.of_apply]
    exact Complex.measurable_ofReal.comp (Measurable.ite
      ((measurableSet_le measurable_const (hρ x z)).inter
        (measurableSet_lt (hρ x z) measurable_const)) (hP x z) measurable_const)
  rw [e]
  exact (ct_meas_L2cLe hc (hMm 1) _).and (Measurable.forall fun q =>
    measurable_const.imp (ct_meas_L2cLe hc (hMm q) _))

/-- The compactness (9.7) is measurable in a measurable state. -/
private theorem ct_meas_compact {D : α → RespData l} (hD : Measurable (fun a => (D a).m) ∧
      Measurable (fun a => (D a).β) ∧ Measurable (fun a => (D a).G) ∧
      Measurable (fun a => (D a).ν)) (G : Spatial.CellGrid l) (ε Cε w Rst : ℝ) :
    Measurable fun a => Compact (D a) G ε Cε w Rst := by
  obtain ⟨hc, hρ, hP⟩ := ct_meas_state hD
  set Mat : α → ℝ → Matrix (Site l) (Site l) ℂ := fun a R =>
    of fun x z => ((if R ≤ (D a).rho x z then (D a).P x z else 0 : ℝ) : ℂ) with hMat
  have e : (fun a => FarCut (D a) w Rst) = fun a => L2cLe (D a).mass (Mat a Rst) w ∧
      ∀ q : ℚ, Rst < q → L2cLe (D a).mass (Mat a q) w := by
    funext a
    exact propext (ct_left_iff (P := fun R => L2cLe (D a).mass (Mat a R) w) Rst
      fun R₀ _ hn => ct_L2_left (t := fun _ => w) R₀ (ct_far_ev _ _ R₀) continuousAt_const hn)
  have hMm : ∀ R x z, Measurable fun a => Mat a R x z := fun R x z => by
    simp only [hMat, Matrix.of_apply]
    exact Complex.measurable_ofReal.comp (Measurable.ite
      (measurableSet_le measurable_const (hρ x z)) (hP x z) measurable_const)
  have hfar : Measurable fun a => FarCut (D a) w Rst := by
    rw [e]
    exact (ct_meas_L2cLe hc (hMm Rst) _).and (Measurable.forall fun q =>
      measurable_const.imp (ct_meas_L2cLe hc (hMm q) _))
  refine Measurable.and (ct_forall (fun a => ?_) (fun f => ?_)) hfar
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · refine measurableSet_setOfPred.1 (measurableSet_le ?_ ?_)
    · have := fun x z => hP x z
      fun_prop
    · fun_prop

omit [NeZero l] in
/-- The draw of step `k` is measurable for the past at node `k + 1`. -/
private theorem ct_drawAt {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (k : ℕ) : Measurable[gridPast (k + 1)] (fun ω : GridSpace (Site l) n Ωs => drawAt ω k) := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k + 1)
  by_cases h : k < n
  · simp only [drawAt, dite_eq_left h]
    exact Measurable.of_comap_le
      (le_sup_of_le_right (le_iSup₂_of_le (⟨k, h⟩ : Fin n) (Nat.lt_succ_self k) le_rfl))
  · simp only [drawAt, dite_eq_right h]
    exact measurable_const

/-- The frozen run with the history-dependent guard is adapted: the state at relative index `m`
and its alive event are measurable at node `k₀ + m`. -/
private theorem ct_st {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (r : Run l n Ωs)
    (hguard : ∀ k, MeasurableSet {q : {H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      (Site l → ℝ) | q.2 ∈ respGuardSet' q.1.1 r.E r.γ r.gp.q r.gp.J r.gp.Ac r.gp.KV r.gp.K40
        ((l : ℝ) ^ 2) 40 r.g k})
    (hbase : r.BaseOK) (hz : Measurable[gridPast r.k₀] r.z₀) (m : ℕ) :
    Measurable[gridPast (r.k₀ + m)] (fun ω => (r.st ω m).2) ∧
      MeasurableSet[gridPast (r.k₀ + m)] {ω | (r.st ω m).1 = true} := by
  classical
  induction m with
  | zero => exact ⟨hz, @MeasurableSet.const _ (gridPast (r.k₀ + 0)) (true = true)⟩
  | succ m ih =>
    have hle : gridPast (ι := Site l) (n := n) (Ωs := Ωs) (r.k₀ + m) ≤
        gridPast (r.k₀ + (m + 1)) := gridPast_mono (Nat.le_succ _)
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + (m + 1))
    have hZ : Measurable (fun ω => (r.st ω m).2) := ih.1.mono hle le_rfl
    have hdraw : Measurable (fun ω : GridSpace (Site l) n Ωs => drawAt ω (r.k₀ + m)) :=
      ct_drawAt (r.k₀ + m)
    have hH : Measurable fun ω =>
        (⟨r.H0 ω, hbase.2 ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}) :=
      (hbase.1.mono (gridPast_mono (by omega)) le_rfl).subtype_mk
    have hbox : MeasurableSet
        {ω : GridSpace (Site l) n Ωs | ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun y =>
        measurableSet_le (continuous_abs.measurable.comp ((measurable_pi_apply y).comp hdraw))
          measurable_const
    have hgd : MeasurableSet {ω | (r.st ω m).2 ∈ r.guard ω (r.k₀ + m)} :=
      (hH.prodMk hZ) (hguard (r.k₀ + m))
    have hstep : MeasurableSet {ω | (r.st ω m).1 = true ∧ (r.st ω m).2 ∈ r.guard ω (r.k₀ + m) ∧
        ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x} :=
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

end Meas

/-- Each violation event of `contBad'` is measurable at its node, as the tests of §9.1.3. -/
theorem contBad'_measurable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (l : ℕ) [NeZero l] (r : Run l n Ωs) (sc : Schedule) (Gs : ℕ → Spatial.CellGrid l)
    (C₀ η₀ wlen : ℝ) (low : Finset ℕ) (Hc Hp : ℕ → ℝ) (env : ℝ → ℝ) (Csh Cε : ℝ)
    (Rst : ℝ → ℝ) (W : Finset ℝ)
    (hroot : Measurable fun q : {H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      ((Site l → ℝ) × ℝ) => rootField' q.1.1 r.E r.γ q.2)
    (hG : Measurable fun q : {H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      ((Site l → ℝ) × ℝ) => stateG' q.1.1 r.E r.γ q.2)
    (hguard : ∀ k, MeasurableSet {q : {H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      (Site l → ℝ) | q.2 ∈ respGuardSet' q.1.1 r.E r.γ r.gp.q r.gp.J r.gp.Ac r.gp.KV r.gp.K40
        ((l : ℝ) ^ 2) 40 r.g k})
    (hbase : r.BaseOK) (hz : Measurable[gridPast r.k₀] r.z₀) (j : ℕ) :
    MeasurableSet[gridPast (r.k₀ + j)]
      {ω | contBad' r sc Gs C₀ η₀ wlen low Hc Hp env Csh Cε Rst W j ω} := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + j)
  have hcb := commonBad_measurable l r sc Gs C₀ η₀ wlen low Hc Hp env hroot hG hguard hbase hz j
  have hH : Measurable fun ω =>
      (⟨r.H0 ω, hbase.2 ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}) :=
    (hbase.1.mono (gridPast_mono (by omega)) le_rfl).subtype_mk
  have hZ : Measurable fun ω => (r.st ω j).2 := (ct_st r hguard hbase hz j).1
  have hq : Measurable fun ω => ((⟨r.H0 ω, hbase.2 ω⟩ :
      {H : Matrix (Site l) (Site l) ℂ // RealSym H}), ((r.st ω j).2, r.t j)) :=
    hH.prodMk (hZ.prodMk measurable_const)
  have hD : Measurable (fun ω => (r.dat ω j).m) ∧
      Measurable (fun ω => (r.dat ω j).β) ∧ Measurable (fun ω => (r.dat ω j).G) ∧
      Measurable (fun ω => (r.dat ω j).ν) := by
    have h1 := hG.comp hq
    have h2 := hroot.comp hq
    have h3 : Measurable fun _ : GridSpace (Site l) n Ωs => 1 / r.γ := measurable_const
    have h4 : Measurable fun _ : GridSpace (Site l) n Ωs => remVar r.γ (r.t j) :=
      measurable_const
    exact ⟨h3, h4, h1, h2⟩
  have hsh : Measurable fun ω => ∀ j' ∈ low,
      Shell (r.dat ω j) Csh j' (ceilH (Hc j') (Hp j') (r.t 0) (r.t j)) :=
    Measurable.forall fun j' => measurable_const.imp (ct_meas_shell hD _ _ _)
  have hW : Measurable fun ω => ∀ w ∈ W, Compact (r.dat ω j) (Gs j) (1 / 24) Cε w (Rst w) := by
    have e : (fun ω => ∀ w ∈ W, Compact (r.dat ω j) (Gs j) (1 / 24) Cε w (Rst w)) =
        fun ω => ∀ w : W, Compact (r.dat ω j) (Gs j) (1 / 24) Cε w.1 (Rst w.1) := by
      funext ω
      exact propext ⟨fun h w => h w.1 w.2, fun h w hw => h ⟨w, hw⟩⟩
    rw [e]
    exact Measurable.forall fun w => ct_meas_compact hD _ _ _ _ _
  exact measurableSet_setOfPred.2 ((measurableSet_setOfPred.1 hcb).or (hsh.and hW).not)

section StopStep

variable {l : ℕ} [NeZero l]

/-- (6.21) is monotone in its constant for nonnegative masses and `K ≥ 0`. -/
theorem i9_shell_mono {d : RespData l} {C C' K : ℝ} {j : ℕ} (h : Shell d C j K) (hC : 0 ≤ C)
    (hCC : C ≤ C') (hK : 0 ≤ K) (hc : ∀ a, 0 ≤ d.mass a) : Shell d C' j K := by
  intro R hR f
  have h1 := h R hR f
  have hm : 0 ≤ min 1 (K ^ (1 / 3 : ℝ) * R ^ (-(2 * j : ℝ) / 3)) :=
    le_min zero_le_one (mul_nonneg (Real.rpow_nonneg hK _) (Real.rpow_nonneg (by linarith) _))
  have hs : 0 ≤ ∑ a, d.mass a * ‖f a‖ ^ 2 :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hc a) (sq_nonneg _)
  have h2 : (C * min 1 (K ^ (1 / 3 : ℝ) * R ^ (-(2 * j : ℝ) / 3))) ^ 2 ≤
      (C' * min 1 (K ^ (1 / 3 : ℝ) * R ^ (-(2 * j : ℝ) / 3))) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hC hm) (mul_le_mul_of_nonneg_right hCC hm) 2
  exact h1.trans (mul_le_mul_of_nonneg_right h2 hs)

/-- The stop step of the chain: `τ := firstBad contBad' n_T` is a stopping index;
before `τ` every test of `contBad'` holds; on the good events of (6.21) (`RunShell'`) and of
(9.7) on `W` (`RunCompact'`) a stop `τ < n_T` is a failure of the common tests. -/
theorem chain_stop {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (r : Run l n Ωs) (sc : Schedule) (Gs : ℕ → Spatial.CellGrid l) (C₀ η₀ wlen : ℝ)
    (low : Finset ℕ) (Hc Hp : ℕ → ℝ) (env : ℝ → ℝ) (Cshl Cε : ℝ) (Rst : ℝ → ℝ)
    (W : Finset ℝ) (nT : ℕ) (Csh : ℕ → ℝ)
    (hroot : Measurable fun q : {H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      ((Site l → ℝ) × ℝ) => rootField' q.1.1 r.E r.γ q.2)
    (hG : Measurable fun q : {H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      ((Site l → ℝ) × ℝ) => stateG' q.1.1 r.E r.γ q.2)
    (hguard : ∀ k, MeasurableSet {q : {H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      (Site l → ℝ) | q.2 ∈ respGuardSet' q.1.1 r.E r.γ r.gp.q r.gp.J r.gp.Ac r.gp.KV r.gp.K40
        ((l : ℝ) ^ 2) 40 r.g k})
    (hbase : r.BaseOK) (hz : Measurable[gridPast r.k₀] r.z₀) (hn : r.k₀ + nT ≤ n)
    (hHc : ∀ j ∈ low, 0 < Hc j) (hHp : ∀ j ∈ low, 0 ≤ Hp j)
    (hCsh : ∀ j ∈ low, 0 < Csh j ∧ Csh j ≤ Cshl)
    (hmass : ∀ ω j, (r.st ω j).1 = true → (r.st ω j).2 ∈ r.guard ω (r.k₀ + j) →
      ∀ a, 0 ≤ (r.dat ω j).mass a) :
    r.IsStop (firstBad (fun j ω => contBad' r sc Gs C₀ η₀ wlen low Hc Hp env Cshl Cε Rst W j ω)
      nT) ∧
    (∀ ω j, j < firstBad (fun j ω => contBad' r sc Gs C₀ η₀ wlen low Hc Hp env Cshl Cε Rst W j
        ω) nT ω →
      (r.st ω j).1 = true ∧ (r.st ω j).2 ∈ r.guard ω (r.k₀ + j) ∧
      NodeTests sc (r.dat ω j) (r.t j) (r.t 0) (Gs j) C₀ low Hc Hp (env (r.t j)) ∧
      (∀ j' ≤ j, MassPair (r.dat ω j') (r.dat ω j) (r.t j') (r.t j) η₀) ∧
      (∀ j' ≤ j, r.t j - r.t j' ≤ wlen →
        WindowComp sc (r.dat ω j') (r.dat ω j) (r.t j') (r.t j)) ∧
      (∀ j' ∈ low, Shell (r.dat ω j) Cshl j' (ceilH (Hc j') (Hp j') (r.t 0) (r.t j))) ∧
      ∀ w ∈ W, Compact (r.dat ω j) (Gs j) (1 / 24) Cε w (Rst w)) ∧
    ∀ ω, (∀ j ≤ firstBad (fun j ω => contBad' r sc Gs C₀ η₀ wlen low Hc Hp env Cshl Cε Rst W
        j ω) nT ω, (r.st ω j).1 = true → ∀ (j' : ℕ) (K' : ℝ), 0 < K' →
          (r.dat ω j).J j' ≤ K' → Shell (r.dat ω j) (Csh j') j' K') →
      (∀ j ≤ firstBad (fun j ω => contBad' r sc Gs C₀ η₀ wlen low Hc Hp env Cshl Cε Rst W j ω)
        nT ω, (r.st ω j).1 = true → ∀ w ∈ W, Compact (r.dat ω j) (Gs j) (1 / 24) Cε w (Rst w)) →
      firstBad (fun j ω => contBad' r sc Gs C₀ η₀ wlen low Hc Hp env Cshl Cε Rst W j ω) nT ω
        < nT →
      commonBad r sc Gs C₀ η₀ wlen low Hc Hp env
        (firstBad (fun j ω => contBad' r sc Gs C₀ η₀ wlen low Hc Hp env Cshl Cε Rst W j ω) nT
          ω) ω := by
  set bad : ℕ → GridSpace (Site l) n Ωs → Prop :=
    fun j ω => contBad' r sc Gs C₀ η₀ wlen low Hc Hp env Cshl Cε Rst W j ω with hbad
  have hτn : ∀ ω, firstBad bad nT ω ≤ nT := fun ω => firstBad_le _ _ _
  have hgood : ∀ ω j, j < firstBad bad nT ω → ¬ bad j ω := by
    intro ω j hj hb
    have h1 : firstBad bad nT ω ≤ j :=
      (firstBad_le_iff bad nT ω j).2 (Or.inr ⟨j, le_rfl, (hj.trans_le (hτn ω)).le, hb⟩)
    omega
  refine ⟨⟨fun j => firstBad_measurable _ gridPast_mono bad nT r.k₀ (fun j' =>
      contBad'_measurable l r sc Gs C₀ η₀ wlen low Hc Hp env Cshl Cε Rst W hroot hG hguard hbase
        hz j') j, fun ω => (Nat.add_le_add_left (hτn ω) _).trans hn⟩, ?_, ?_⟩
  · intro ω j hj
    have h := hgood ω j hj
    simp only [hbad, contBad', commonBad, not_or, not_not] at h
    obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6, h7⟩ := h
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  · intro ω hS hC hlt
    have hbτ : bad (firstBad bad nT ω) ω := by
      rcases (firstBad_le_iff bad nT ω (firstBad bad nT ω)).1 le_rfl with h | ⟨i, hi, hin, hb⟩
      · omega
      · rcases lt_or_eq_of_le hi with h | h
        · exact absurd hb (hgood ω i h)
        · rwa [h] at hb
    rcases hbτ with h | h
    · exact h
    · by_contra hnc
      simp only [commonBad, not_not] at hnc
      obtain ⟨hal, hgd, hNT, -, -⟩ := hnc
      refine h ⟨fun j' hj' => ?_, hC _ le_rfl hal⟩
      have hceil : 0 < ceilH (Hc j') (Hp j') (r.t 0) (r.t (firstBad bad nT ω)) := by
        unfold ceilH
        have := hHc j' hj'
        have := hHp j' hj'
        positivity
      exact i9_shell_mono (hS _ le_rfl hal j' _ hceil (hNT.1 j' hj')) (hCsh j' hj').1.le
        (hCsh j' hj').2 hceil.le (hmass ω _ hal hgd)

end StopStep

/-- A real symmetric base matrix shifted by a real diagonal is Hermitian. -/
private theorem chain_herm {l : ℕ} [NeZero l] {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    (Z : Site l → ℝ) : (respHam' H0 Z).IsHermitian :=
  hH.1.add (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (Z x)))

/-- A real symmetric base matrix shifted by a real diagonal has real entries. -/
private theorem chain_real {l : ℕ} [NeZero l] {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    (Z : Site l → ℝ) : ∀ x z, (respHam' H0 Z x z).im = 0 := by
  intro x z
  rw [respHam', Matrix.add_apply, Complex.add_im]
  have h2 : (diagonal (fun x => ((Z x : ℝ) : ℂ)) x z).im = 0 := by
    by_cases h : x = z
    · subst h
      simp
    · simp [diagonal_apply_ne _ h]
  rw [hH.2 x z, h2, add_zero]

/-- The state facts of (5.9) at a point of the root domain of `H₀ + diag Z`: positive masses,
`h > 0`, `∑_b P_ab = 1`, `D ≥ 0`, `D` symmetric. -/
private theorem chain_state {l : ℕ} [NeZero l] {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E γ) :
    (∀ a, 0 < (stateData' H0 E γ p).mass a) ∧ 0 < (stateData' H0 E γ p).h ∧
      (∀ a, ∑ b, (stateData' H0 E γ p).P a b = 1) ∧
      (∀ a b, 0 ≤ (stateData' H0 E γ p).D a b) ∧
      ∀ a b, (stateData' H0 E γ p).D a b = (stateData' H0 E γ p).D b a := by
  obtain ⟨ν, q, hν⟩ := hp
  obtain ⟨-, hrf⟩ := rootField_eq' hH hν hγ
  have hm : 0 < (stateData' H0 E γ p).m := by
    show (0 : ℝ) < 1 / γ
    positivity
  have hβ : 0 < (stateData' H0 E γ p).β := by
    show 0 < remVar γ p.2
    unfold remVar
    positivity
  have hpos : IsPositiveRoot (respHam' H0 p.1) E (stateData' H0 E γ p).β
      (stateData' H0 E γ p).ν := by
    show IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) (rootField' H0 E γ p)
    rw [hrf]
    exact hν.1
  have hgap : AnalyticGap (analyticQ (stateData' H0 E γ p).G (stateData' H0 E γ p).β) q := by
    show AnalyticGap (analyticQ (fieldPencil (respHam' H0 p.1) E (remVar γ p.2)
      (rootField' H0 E γ p))⁻¹ (remVar γ p.2)) q
    rw [hrf]
    exact hν.2.2.2
  obtain ⟨hCT, -, -, -, -, hsum, hmass, -⟩ := resp_markov (chain_herm hH p.1) (chain_real hH p.1)
    (stateData' H0 E γ p) hm hβ hpos rfl ⟨hν.2.1, hν.2.2.1⟩ hgap
  have hmp : ∀ a, 0 < (stateData' H0 E γ p).mass a := fun a => (hmass a).1
  have hh : 0 < (stateData' H0 E γ p).h := div_pos hβ hm
  refine ⟨hmp, hh, fun a => hsum a, fun a b => ?_, fun a b => ?_⟩
  · exact div_nonneg (sq_nonneg _) (mul_pos (mul_pos hm (hmp a)) (hmp b)).le
  · have e : (stateData' H0 E γ p).C a b = (stateData' H0 E γ p).C b a := by
      have := congrFun (congrFun hCT b) a
      rw [Matrix.transpose_apply] at this
      exact this
    simp only [RespData.D]
    rw [e]
    ring_nf

/-- `ℓ_s = h^{−1/2}` of the state at time `s` is `𝔪e^{s/2}`, `𝔪 = 1/γ`. -/
private theorem chain_ellOf {l : ℕ} [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ)
    (hγ : 0 < γ) (p : (Site l → ℝ) × ℝ) :
    ellOf (stateData' H0 E γ p) = Spatial.ellAt (1 / γ) p.2 := by
  unfold ellOf Spatial.ellAt
  show 1 / Real.sqrt (remVar γ p.2 / (1 / γ)) = 1 / γ * Real.exp (p.2 / 2)
  have e : remVar γ p.2 / (1 / γ) = (γ * Real.exp (-(p.2 / 2))) ^ 2 := by
    unfold remVar
    rw [mul_pow, ← Real.exp_natCast_mul]
    push_cast
    field_simp
  rw [e, Real.sqrt_sq (by positivity), Real.exp_neg]
  field_simp

/-- `δ ≤ X^{1/(4k)}` gives `δ^{4k} ≤ X` for `δ, X > 0`, `k ≥ 1`. -/
private theorem chain_pow_le {δ X : ℝ} (hδ : 0 < δ) (hX : 0 < X) {k : ℕ} (hk : 0 < k)
    (h : δ ≤ X ^ (1 / (4 * k : ℝ))) : δ ^ (4 * k) ≤ X := by
  have h1 : δ ^ (4 * k) ≤ (X ^ (1 / (4 * k : ℝ))) ^ (4 * k) :=
    pow_le_pow_left₀ hδ.le h _
  rw [← Real.rpow_natCast (X ^ (1 / (4 * k : ℝ))), ← Real.rpow_mul hX.le] at h1
  have e : 1 / (4 * k : ℝ) * ((4 * k : ℕ) : ℝ) = 1 := by
    push_cast
    field_simp
  rwa [e, Real.rpow_one] at h1

/-- The ceiling (9.5) after its start is at most `H° + H⁺`. -/
private theorem chain_ceil_le {Hc Hp i s : ℝ} (hp : 0 ≤ Hp) (hs : i ≤ s) :
    ceilH Hc Hp i s ≤ Hc + Hp := by
  unfold ceilH
  have : Real.exp (-(s - i) / 100) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  nlinarith

/-- The continuation theorem of §9.1.2 at run level, with the comparison facts along the run
given over `ContRun'` (entrance error at most `e_geo/2`) and (9.7) on finite lists of accuracies
(`RunCompact'`): from an entrance at node `k₀` the frozen process stays alive, in the root domain
and in `ContGood` at every node up to `n_T`, outside conditional probability `V^{−D₀}`. -/
theorem flow_continuation_of'' (qin εi Kf Cm ym ρ₀ b B Bw κm κp aH : ℝ) (low : Finset ℕ)
    (K : ℕ → ℝ) (hq : 0 ≤ qin ∧ qin < 1) (hεi : 0 ≤ εi) (hKf : 1 ≤ Kf) (hym : 0 < ym)
    (hρ : 0 < ρ₀ ∧ ρ₀ ≤ 1 / 16) (hb : 0 < b ∧ b ≤ B) (hBw : 0 < Bw) (hκ : 0 < κm ∧ κm ≤ κp)
    (hlow : 0 ∈ low ∧ 60 ∈ low ∧ ∀ j ∈ low, j = 0 ∨ 60 ≤ j) (D0 : ℝ) (hD0 : 0 < D0)
    (kmin : ℕ) (hform : RunForm' qin εi Kf Cm ym ρ₀ b B κm κp aH κm κp low K)
    (hemp : RunEmp' qin εi Kf Cm ym ρ₀ b B κm κp aH κm κp low K)
    (hmass : RunMass' qin εi Kf Cm ym ρ₀ b B κm κp aH κm κp low K)
    (hcells : RunCells' qin εi Kf Cm ym ρ₀ b B κm κp aH κm κp low K)
    (hgap : RunGap' qin εi Kf Cm ym ρ₀ b B κm κp aH κm κp low K)
    (hcomp : RunCompact' qin εi Kf Cm ym ρ₀ b B κm κp aH (1 / 2) 2 low K)
    (hshell : RunShell' qin εi Kf Cm ym ρ₀ b B κm κp aH κm κp low K)
    (hwin : RunWindow' qin εi Kf Cm ym ρ₀ b B κm κp aH κm κp low K) :
    ∃ q J KV K40 : ℝ, qin < q ∧ q < 1 ∧ ∃ bf Bf mlo mhi : ℝ, 0 < bf ∧ bf ≤ Bf ∧
      0 < mlo ∧ mlo ≤ mhi ∧ ∃ Klow : ℕ → ℝ, ∃ k : ℕ, kmin ≤ k ∧ 600 ≤ k ∧ (∀ j ∈ low, j < k) ∧
      ∀ Ck : ℝ, ∃ Ac Chigh C Cs ηin : ℝ, 1 ≤ Ac ∧ 0 < Chigh ∧ 0 < Cs ∧ 0 < ηin ∧
      ∀ ef : ℝ, 0 < ef → ∃ ei cvol : ℝ, 0 < ei ∧ ei ≤ ef / 2 ∧ 0 < cvol ∧
      ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
      ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (E γ : ℝ) (g : GridNodes n)
      (Ng x : ℝ) (k₀ nT : ℕ) (z₀ : GridSpace (Site l) n Ωs → Site l → ℝ)
      (H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ) (i T : ℝ) (m : ℂ)
      (G : Spatial.CellGrid l) (Gs : ℕ → Spatial.CellGrid l) (A : Set (GridSpace (Site l) n Ωs)),
      GridSizes l γ g Ng x N0 AF D0 → |E| ≤ 4 → Window l Bw ηin (1 / γ) i T →
      pVol l ≤ cvol / γ → gridTime g k₀ = i → gridTime g (k₀ + nT) = T → k₀ + nT ≤ n →
      gridTime g n ≤ pVol l →
      (∀ j, (Gs j).Comparable κm κp (Spatial.ellAt (1 / γ) (gridTime g (k₀ + j)))) →
      Measurable[gridPast k₀] z₀ → Measurable[gridPast k₀] H0 →
      (∀ ω, BaseMat (H0 ω) aH ((l : ℝ) ^ 2)) → MeasurableSet[gridPast k₀] A →
      (∀ ω ∈ A, (z₀ ω, i) ∈ rootDomain' (H0 ω) E γ ∧
        EntranceLow (stateData' (H0 ω) E γ (z₀ ω, i)) i qin εi Kf Cm ym m ρ₀ ei b B κm κp G low
          K ∧
        EntranceHigh (stateData' (H0 ω) E γ (z₀ ω, i)) k Ck G) →
      CondFail l (gridMeasure P) A {ω | ∃ j ≤ nT,
        ¬ ((frozenSeq g γ (respGuardSet' (H0 ω) E γ q J Ac KV K40 ((l : ℝ) ^ 2) 40 g)
              x k₀ z₀ ω j).1 = true ∧
          ((frozenSeq g γ (respGuardSet' (H0 ω) E γ q J Ac KV K40 ((l : ℝ) ^ 2) 40 g)
              x k₀ z₀ ω j).2, gridTime g (k₀ + j)) ∈ rootDomain' (H0 ω) E γ ∧
          ContGood (stateData' (H0 ω) E γ ((frozenSeq g γ (respGuardSet' (H0 ω) E γ q J Ac
              KV K40 ((l : ℝ) ^ 2) 40 g) x k₀ z₀ ω j).2, gridTime g (k₀ + j)))
            q m ρ₀ ef bf Bf mlo mhi (Gs j) low Klow k Chigh
            (fieldEnv C εi i Cs (pVol l) (1 / γ) (gridTime g (k₀ + j) - i)))} D0 := by
  -- the early constants of the comparison facts (entrance data only)
  obtain ⟨bf, Bf, hbf, hBf, hform'⟩ := hform
  obtain ⟨mlo, mhi, hmlo, hmhi, hcells'⟩ := hcells
  obtain ⟨Csh, hCsh, hshell'⟩ := hshell
  obtain ⟨Cε, Rst, hCε, hRst, hcomp'⟩ := hcomp
  set Cshl : ℝ := ∑ j ∈ low, Csh j with hCshl
  -- `H°`, `D_j(·)` of the low moments first
  obtain ⟨Hc, hHc, Dj, hLM⟩ := flow_lowMoments' low hlow Cshl Cε Rst (D0 + 2)
    (by linarith only [hD0])
  -- `H⁺`, the guard parameters and `K_low`
  set H0p : ℝ := max 0 (4 * K 0) with hH0p
  set Hp : ℕ → ℝ := fun j => if j = 0 then H0p else
    max (max 0 (4 * K j)) (Dj j (Hc 0 + H0p) * H0p / Hc 0) with hHp_def
  have hHp : ∀ j ∈ low, 0 ≤ Hp j := by
    intro j _
    simp only [hHp_def]
    split_ifs
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_left _ _)
  have hHp4 : ∀ j, 4 * K j ≤ Hp j := by
    intro j
    simp only [hHp_def]
    split_ifs with h
    · subst h
      exact le_max_right _ _
    · exact (le_max_right _ _).trans (le_max_left _ _)
  -- the accuracies of the low moments
  obtain ⟨Wl, -, hWlpos, hLMW⟩ := hLM Hp hHp
  have hHc0 : 0 < Hc 0 := hHc 0 hlow.1
  set q : ℝ := (1 + qin) / 2 with hq_def
  have hq0 : 0 ≤ q := by rw [hq_def]; linarith only [hq.1]
  have hqpos : 0 < q := by rw [hq_def]; linarith only [hq.1]
  have hq1 : q < 1 := by rw [hq_def]; linarith only [hq.2]
  have hqin : qin < q := by rw [hq_def]; linarith only [hq.2]
  set Kκ : ℝ := 1 + 2 * κp / κm + 2 / κm with hKκ
  set KV : ℝ := max 1 (8 * Kκ ^ 2 * mhi) with hKV
  have hKV1 : 1 ≤ KV := le_max_left _ _
  set J : ℝ := max 1 (Hc 0 + Hp 0) with hJ_def
  have hJ1 : 1 ≤ J := le_max_left _ _
  set K60 : ℝ := Hc 60 + Hp 60 with hK60
  have hK600 : 0 ≤ K60 := add_nonneg (hHc 60 hlow.2.1).le (hHp 60 hlow.2.1)
  set Cann : ℝ := 2 * 3 ^ 40 / (1 - 2 ^ (-19 : ℝ)) with hCann
  set K40 : ℝ := 2 ^ 40 + Cann * Real.sqrt (KV * K60) with hK40
  set Klow : ℕ → ℝ := fun j => Hc j + Hp j with hKlow
  -- the improvement on `(1/2, 2)` grids of rectangles, `C₀ = 6`, `C_B = 36K_V`
  have hCB : 1 ≤ 36 * KV := by linarith only [hKV1]
  obtain ⟨D60, -, hLT1⟩ := highImprove_localTests q J K60 KV K40 (36 * KV) 6 (1 / 2) 2
    ⟨hq0, hq1⟩ hJ1 hCB (le_of_eq (by ring)) (by norm_num) ⟨by norm_num, by norm_num⟩
  set H : ℝ := 10 ^ 14 * (1 + J + (1 + D60 ^ 2) * K60) with hH
  obtain ⟨B₀, hB₀, hLT2⟩ := hLT1 H le_rfl
  -- `k`
  have hc0 : (0 : ℝ) < 204800 * 64 * B₀ ^ 2 := by
    have : (0 : ℝ) < B₀ := by linarith only [hB₀]
    positivity
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = C4 (36 * KV) * (512 * H ^ (1 / 4 : ℝ)) ^ 2 + 1 := ⟨_, rfl⟩
  obtain ⟨k, hk_def⟩ : ∃ k : ℕ, k = max (max kmin 600) (max (low.sup id + 1)
    (⌊204800 * 64 * B₀ ^ 2 * X⌋₊ + 1)) := ⟨_, rfl⟩
  have hkmin : kmin ≤ k := by rw [hk_def]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hk600 : 600 ≤ k := by rw [hk_def]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hk0 : 0 < k := by omega
  have hklow : ∀ j ∈ low, j < k := by
    intro j hj
    have h1 : j ≤ low.sup id := Finset.le_sup (f := id) hj
    have h2 : low.sup id + 1 ≤ k := by
      rw [hk_def]
      exact (le_max_left _ _).trans (le_max_right _ _)
    omega
  have hkc : C4 (36 * KV) * (512 * H ^ (1 / 4 : ℝ)) ^ 2 + 1 < k / (204800 * 64 * B₀ ^ 2) := by
    rw [lt_div_iff₀ hc0, ← hX]
    have h1 := Nat.lt_floor_add_one (204800 * 64 * B₀ ^ 2 * X)
    have h2 : ((⌊204800 * 64 * B₀ ^ 2 * X⌋₊ + 1 : ℕ) : ℝ) ≤ k := by
      rw [hk_def]
      exact_mod_cast (le_max_right _ _).trans (le_max_right _ _)
    push_cast at h2
    linarith only [h1, h2]
  refine ⟨q, J, KV, K40, hqin, hq1, bf, Bf, mlo, mhi, hbf, hBf, hmlo, hmhi, Klow, k, hkmin,
    hk600, hklow, fun Ck => ?_⟩
  -- `η` of the improvement and of the singletons, after `k`
  obtain ⟨ηi, hηi, hLT3⟩ := hLT2 k hk600 hkc
  obtain ⟨ηs, hηs, hSG1⟩ := highClosure_singleton q J K60 KV K40 (1 / 2) 2 ⟨hq0, hq1⟩ hJ1
    ⟨by norm_num, by norm_num⟩ k hk600
  -- the moving caps from (9.9) at order `2k`
  obtain ⟨w₀, hw₀, hE0'⟩ := highClosure_etaBound' k (by omega) ηi (hηi k) (Csh (2 * k))
    (hCsh _)
  obtain ⟨Kst₀, hKst₀, hE0⟩ := hE0' (Rst w₀)
  obtain ⟨w₁, hw₁, hE1'⟩ := highClosure_etaBound' k (by omega) ηs (hηs k) (Csh (2 * k))
    (hCsh _)
  obtain ⟨Kst₁, hKst₁, hE1⟩ := hE1' (Rst w₁)
  -- the finite list of accuracies, fixed before `c_vol`
  set W : Finset ℝ := Wl ∪ {w₀, w₁} with hW_def
  have hw₀W : w₀ ∈ W := Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  have hw₁W : w₁ ∈ W :=
    Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hWpos : ∀ w ∈ W, 0 < w := by
    intro w hw
    rcases Finset.mem_union.1 hw with h | h
    · exact hWlpos w h
    · rcases Finset.mem_insert.1 h with h | h
      · rw [h]
        exact hw₀
      · rw [Finset.mem_singleton.1 h]
        exact hw₁
  -- the weight `δ`: start margin at `C_k` and the moving caps
  have hMCk : 0 < max 1 Ck := lt_of_lt_of_le one_pos (le_max_left _ _)
  have h13 : (0 : ℝ) < 10 ^ (-13 : ℤ) := by positivity
  set δ : ℝ := min (min 1 ((10 ^ (-13 : ℤ) / max 1 Ck) ^ (1 / (4 * k : ℝ))))
    (min ((4 / Kst₀) ^ (1 / (4 * k : ℝ))) ((4 / Kst₁) ^ (1 / (4 * k : ℝ)))) with hδ_def
  have hδ : 0 < δ := by
    rw [hδ_def]
    exact lt_min (lt_min one_pos (Real.rpow_pos_of_pos (div_pos h13 hMCk) _))
      (lt_min (Real.rpow_pos_of_pos (div_pos four_pos hKst₀) _)
        (Real.rpow_pos_of_pos (div_pos four_pos hKst₁) _))
  have hδW : δ ^ (4 * k) ≤ 10 ^ (-13 : ℤ) / max 1 Ck :=
    chain_pow_le hδ (div_pos h13 hMCk) hk0 ((min_le_left _ _).trans (min_le_right _ _))
  have hδE0 : Kst₀ * δ ^ (4 * k) ≤ 4 := by
    have := chain_pow_le hδ (div_pos four_pos hKst₀) hk0
      ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ hKst₀] at this
    linarith only [this]
  have hδE1 : Kst₁ * δ ^ (4 * k) ≤ 4 := by
    have := chain_pow_le hδ (div_pos four_pos hKst₁) hk0
      ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ hKst₁] at this
    linarith only [this]
  -- `λ_op` from the global smoothing at `(1/2, 2)` with `ε₀ = 1/64`
  obtain ⟨Bkδ, hBkδ, hsmooth⟩ := highImprove_smooth δ k hk600 hδ
  set e64 : ℝ := (1 / 64 : ℝ) ^ (-dExp / 3) with he64
  have he640 : 0 ≤ e64 := Real.rpow_nonneg (by norm_num) _
  set lamOp : ℝ := min 1 (1 / (4 * Bkδ * (1 + e64))) with hlam
  have hl0 : 0 < lamOp := lt_min one_pos (by positivity)
  have hl1 : lamOp ≤ 1 := min_le_left _ _
  have hθcl : (1 / 64 : ℝ) ^ (1 / 3 : ℝ) + Bkδ * lamOp * (1 + e64) ≤ 1 / 2 := by
    have h1 : (1 / 64 : ℝ) ^ (1 / 3 : ℝ) = 1 / 4 := by
      rw [show (1 / 64 : ℝ) = (1 / 4) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    have h2 : Bkδ * lamOp * (1 + e64) ≤ 1 / 4 := by
      have h3 : lamOp ≤ 1 / (4 * Bkδ * (1 + e64)) := min_le_right _ _
      have h4 : Bkδ * lamOp * (1 + e64) ≤ Bkδ * (1 / (4 * Bkδ * (1 + e64))) * (1 + e64) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hBkδ.le) (by positivity)
      have e : Bkδ * (1 / (4 * Bkδ * (1 + e64))) * (1 + e64) = 1 / 4 := by
        field_simp
      linarith
    rw [h1]
    linarith
  -- `D₁`, `A_min`, the incoming cell constant and `A_i` of the improvement
  obtain ⟨D1, hD1, Amin₁, hLT4⟩ := hLT3 δ lamOp hδ hl0 hl1
  obtain ⟨Amin₃, hSG2⟩ := hSG1 δ lamOp hδ hl0 hl1
  obtain ⟨Cin, As₀, hCin, hstart⟩ := highImprove_start κm κp 6 hκ k hk600 δ lamOp Ck hδ hl0
  obtain ⟨Ai₀, hLT5⟩ := hLT4 Cin
  obtain ⟨Amin₂, hLM2⟩ := hLMW q J KV K40 hq0 hq1 hJ1 (1 / 2) 2 (by norm_num)
    (by norm_num) k δ lamOp hk600 hklow hδ hl0 hl1
  -- the schedules: the stop at `A ≡ A₀`, the improvement at `A ≡ 11A₀/10`; `𝒜 := 2A₀`
  set A₀ : ℝ := 1 + max (max 1 Amin₁) (max (max Amin₂ Amin₃) (max Ai₀ As₀)) with hA₀
  have hM1 : 1 ≤ max (max 1 Amin₁) (max (max Amin₂ Amin₃) (max Ai₀ As₀)) :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hA₀1 : 1 ≤ A₀ := by linarith only [hA₀, hM1]
  have hA₀0 : 0 < A₀ := by linarith only [hA₀1]
  have hA₀m1 : Amin₁ ≤ A₀ := by
    have : Amin₁ ≤ max (max 1 Amin₁) (max (max Amin₂ Amin₃) (max Ai₀ As₀)) :=
      (le_max_right _ _).trans (le_max_left _ _)
    linarith only [this, hA₀, hM1]
  have hA₀m2 : Amin₂ ≤ A₀ := by
    have : Amin₂ ≤ max (max 1 Amin₁) (max (max Amin₂ Amin₃) (max Ai₀ As₀)) :=
      (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
    linarith only [this, hA₀, hM1]
  have hA₀m3 : Amin₃ ≤ A₀ := by
    have : Amin₃ ≤ max (max 1 Amin₁) (max (max Amin₂ Amin₃) (max Ai₀ As₀)) :=
      (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
    linarith only [this, hA₀, hM1]
  have hA₀i : Ai₀ ≤ A₀ := by
    have : Ai₀ ≤ max (max 1 Amin₁) (max (max Amin₂ Amin₃) (max Ai₀ As₀)) :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    linarith only [this, hA₀, hM1]
  have hA₀s : As₀ ≤ A₀ := by
    have : As₀ ≤ max (max 1 Amin₁) (max (max Amin₂ Amin₃) (max Ai₀ As₀)) :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    linarith only [this, hA₀, hM1]
  set A₁ : ℝ := 11 / 10 * A₀ with hA₁
  have hA₀₁ : A₀ ≤ A₁ := by rw [hA₁]; linarith only [hA₀1]
  set sc : Schedule := ⟨k, {k}, fun _ _ => δ, fun _ => A₀, lamOp⟩ with hsc_def
  set sc₁ : Schedule := ⟨k, {k}, fun _ _ => δ, fun _ => A₁, lamOp⟩ with hsc₁_def
  have hsc : sc.Valid δ A₀ := by
    refine ⟨hk600, Or.inl rfl, hδ, fun _ => rfl, ?_, ?_, continuous_const, fun _ _ _ => le_rfl,
      ⟨A₀, ?_⟩, hA₀1, fun _ => le_rfl, hl0, hl1⟩
    · intro m hm hmk
      exact absurd (Finset.mem_singleton.1 hm) hmk
    · intro m hm hmk
      exact absurd (Finset.mem_singleton.1 hm) hmk
    · rintro _ ⟨_, rfl⟩
      exact le_rfl
  have hsc₁ : sc₁.Valid δ A₀ := by
    refine ⟨hk600, Or.inl rfl, hδ, fun _ => rfl, ?_, ?_, continuous_const, fun _ _ _ => le_rfl,
      ⟨A₁, ?_⟩, hA₀1, fun _ => hA₀₁, hl0, hl1⟩
    · intro m hm hmk
      exact absurd (Finset.mem_singleton.1 hm) hmk
    · intro m hm hmk
      exact absurd (Finset.mem_singleton.1 hm) hmk
    · rintro _ ⟨_, rfl⟩
      exact le_rfl
  set Ac : ℝ := 2 * A₀ with hAc
  have hAc1 : 1 ≤ Ac := by rw [hAc]; linarith only [hA₀1]
  have hcompA₁ : ∀ t t' : ℝ, t ≤ t' → t' - t ≤ D1 → sc₁.A t ≤ 2 * sc₁.A t' := by
    intro _ _ _ _
    change A₁ ≤ 2 * A₁
    linarith only [hA₀1, hA₀₁]
  -- after `𝒜`: low moments, singletons, improvement, envelope, root, caps, overshoot
  obtain ⟨t₀, cvol₁, -, hcvol₁, AF₁, hLM3⟩ := hLM2 sc A₀ hsc rfl rfl hA₀m2 Ac aH
  obtain ⟨cvS, hcvS, AFS, hSG3⟩ := hSG2 sc A₀ hsc rfl rfl hA₀m3 Ac aH (D0 + 2) hAc1
    (by linarith only [hD0])
  obtain ⟨cvI, hcvI, AFI, hLT6⟩ := hLT5 sc₁ A₀ hsc₁ rfl rfl hA₀m1 Ac hAc1 hcompA₁ aH (D0 + 2)
    (by linarith only [hD0])
  obtain ⟨C, Cs, hC, hCs, hFE⟩ := flow_fieldEnvelope ⟨q, J, Ac, KV, K40⟩
    ⟨hqpos, hq1, hJ1, hAc1⟩ εi Kf hεi hKf (D0 + 2) (by linarith only [hD0])
  obtain ⟨cS, hcS, a₀S, a₂S, CS, hDS⟩ := derivCaps_state' q ⟨hq0, hq1⟩ aH
  obtain ⟨AF₇, hDC⟩ := flow_derivCap ⟨q, J, Ac, KV, K40⟩ aH cS a₀S a₂S CS hcS
  obtain ⟨Ccell, hCcell, hcellsW⟩ := highImprove_cells κm κp KV 6 hκ (by norm_num) k δ lamOp Ac
    hδ
  obtain ⟨AF₄, hRA⟩ := flow_rootAlong ⟨q, J, Ac, KV, K40⟩ hq1 hq0 aH
  obtain ⟨AF₆, hOS⟩ := highClosure_overshoot q ⟨hq0, hq1⟩ aH (Ac ^ 2)
  set ηin : ℝ := 1 / (4 * C * εi + 4) with hηin
  have hηin0 : 0 < ηin := by rw [hηin]; positivity
  set Chigh : ℝ := max (max (4 * δ ^ (-(4 * k : ℝ))) (Ac ^ 2)) Ccell with hChigh
  have hChigh0 : 0 < Chigh := lt_of_lt_of_le hCcell (le_max_right _ _)
  refine ⟨Ac, Chigh, C, Cs, ηin, hAc1, hChigh0, hCs, hηin0, fun ef hef => ?_⟩
  -- the comparison facts at the stop tolerance `η_st = 1/8`, with `e_f`
  have hst : (0 : ℝ) < 1 / 8 := by norm_num
  have hDp : 0 < D0 + 2 := by linarith only [hD0]
  obtain ⟨cv₁, hcv₁, AG₁, hF⟩ := hform' q J Ac KV K40 (1 / 8) (D0 + 2) hqpos hq1 hJ1 hAc1 hst
    le_rfl hDp
  obtain ⟨cv₂, hcv₂, AG₂, hEm⟩ := hemp q J Ac KV K40 (1 / 8) (D0 + 2) ef hqpos hq1 hJ1 hAc1 hst
    le_rfl hDp hef
  obtain ⟨cv₃, hcv₃, AG₃, hMa⟩ := hmass q J Ac KV K40 (1 / 8) (D0 + 2) hqpos hq1 hJ1 hAc1 hst
    le_rfl hDp
  obtain ⟨cv₄, hcv₄, AG₄, hCe⟩ := hcells' q J Ac KV K40 (1 / 8) (D0 + 2) hqpos hq1 hJ1 hAc1 hst
    le_rfl hDp
  obtain ⟨cv₅, hcv₅, AG₅, hGa⟩ := hgap q J Ac KV K40 (1 / 8) (D0 + 2) hqin hq1 hJ1 hAc1 hst
    le_rfl hDp
  obtain ⟨cv₆, hcv₆, AG₆, hCo⟩ := hcomp' q J Ac KV K40 (1 / 8) (D0 + 2) hqpos hq1 hJ1 hAc1 hst
    le_rfl hDp W hWpos
  obtain ⟨cv₇, hcv₇, AG₇, hSh⟩ := hshell' q J Ac KV K40 (1 / 8) (D0 + 2) hqpos hq1 hJ1 hAc1 hst
    le_rfl hDp
  obtain ⟨cv₈, hcv₈, AG₈, hWi⟩ := hwin q J Ac KV K40 (1 / 8) (D0 + 2) D1 hqpos hq1 hJ1 hAc1 hst
    le_rfl hDp (by linarith only [hD1])
  -- the entrance tolerance `e_i = min(e_f/2, e_geo/2)`
  set ei : ℝ := min (ef / 2) (egeo ym κm κp / 2) with hei_def
  have hei0 : 0 < ei :=
    lt_min (by positivity) (by have := egeo_pos (κp := κp) hym hκ.1; positivity)
  -- `c_vol`: the comparison facts, the low moments, `V ≥ 32` and the envelope (9.4)
  set cF : ℝ := min (1 / (1024 * Cs ^ 2)) (Real.exp (-(8 * C))) with hcF
  have hcF0 : 0 < cF := lt_min (by positivity) (Real.exp_pos _)
  set cvol : ℝ := min cvol₁ (min cvS (min cvI (min (1 / 32) (min cF (min cv₁ (min cv₂
    (min cv₃ (min cv₄ (min cv₅ (min cv₆ (min cv₇ cv₈))))))))))) with hcvol
  have hcvol0 : 0 < cvol := lt_min hcvol₁ (lt_min hcvS (lt_min hcvI (lt_min (by norm_num)
    (lt_min hcF0 (lt_min hcv₁ (lt_min hcv₂ (lt_min hcv₃ (lt_min hcv₄ (lt_min hcv₅ (lt_min hcv₆
      (lt_min hcv₇ hcv₈)))))))))))
  have hcvL : cvol ≤ cvol₁ := by simp only [hcvol, min_le_iff, le_refl, true_or]
  have hcvS' : cvol ≤ cvS := by simp only [hcvol, min_le_iff, le_refl, true_or, or_true]
  have hcvI' : cvol ≤ cvI := by simp only [hcvol, min_le_iff, le_refl, true_or, or_true]
  have hcv32 : cvol ≤ 1 / 32 := by simp only [hcvol, min_le_iff, le_refl, true_or, or_true]
  have hcvF : cvol ≤ cF := by simp only [hcvol, min_le_iff, le_refl, true_or, or_true]
  have hcv1 : cvol ≤ cv₁ := by simp only [hcvol, min_le_iff, le_refl, true_or, or_true]
  have hcv2 : cvol ≤ cv₂ := by simp only [hcvol, min_le_iff, le_refl, true_or, or_true]
  have hcv3 : cvol ≤ cv₃ := by simp only [hcvol, min_le_iff, le_refl, true_or, or_true]
  have hcv4 : cvol ≤ cv₄ := by simp only [hcvol, min_le_iff, le_refl, true_or, or_true]
  have hcv5 : cvol ≤ cv₅ := by simp only [hcvol, min_le_iff, le_refl, true_or, or_true]
  have hcv6 : cvol ≤ cv₆ := by simp only [hcvol, min_le_iff, le_refl, true_or, or_true]
  have hcv7 : cvol ≤ cv₇ := by simp only [hcvol, min_le_iff, le_refl, true_or, or_true]
  have hcv8 : cvol ≤ cv₈ := by simp only [hcvol, min_le_iff, le_refl, or_true]
  -- `A_F⁰` and `N₀`
  set AF0 : ℝ := max D0 (max 0 (max AF₁ (max AFS (max AFI (max AF₄ (max AF₆ (max AF₇
    (max AG₁ (max AG₂ (max AG₃ (max AG₄ (max AG₅ (max AG₆ (max AG₇ AG₈)))))))))))))) with hAF0d
  refine ⟨ei, cvol, hei0, min_le_left _ _, hcvol0, AF0, fun AF hAF => ?_⟩
  have hAFl : ∀ a, a ∈ [D0, 0, AF₁, AFS, AFI, AF₄, AF₆, AF₇, AG₁, AG₂, AG₃, AG₄, AG₅, AG₆, AG₇,
      AG₈] → a ≤ AF := by
    intro a ha
    refine le_trans ?_ hAF
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;> simp only [hAF0d, le_max_iff, le_refl, true_or, or_true]
  have hAF0 : 0 ≤ AF := hAFl 0 (by simp)
  have hAFD : D0 ≤ AF := hAFl D0 (by simp)
  obtain ⟨N₁, hN₁⟩ := hLM3 AF (hAFl AF₁ (by simp))
  obtain ⟨NS, hNS⟩ := hSG3 AF (hAFl AFS (by simp))
  obtain ⟨NI, hNI⟩ := hLT6 AF (hAFl AFI (by simp))
  obtain ⟨Ne, hNe⟩ := hFE AF hAF0
  obtain ⟨Nd, hNd⟩ := hDC AF (hAFl AF₇ (by simp))
  obtain ⟨Nr, hNr⟩ := hRA AF (hAFl AF₄ (by simp))
  obtain ⟨No, hNo⟩ := hOS AF (hAFl AF₆ (by simp))
  obtain ⟨M₁, hM₁⟩ := hF AF (hAFl AG₁ (by simp))
  obtain ⟨M₂, hM₂⟩ := hEm AF (hAFl AG₂ (by simp))
  obtain ⟨M₃, hM₃⟩ := hMa AF (hAFl AG₃ (by simp))
  obtain ⟨M₄, hM₄⟩ := hCe AF (hAFl AG₄ (by simp))
  obtain ⟨M₅, hM₅⟩ := hGa AF (hAFl AG₅ (by simp))
  obtain ⟨M₆, hM₆⟩ := hCo AF (hAFl AG₆ (by simp))
  obtain ⟨M₇, hM₇⟩ := hSh AF (hAFl AG₇ (by simp))
  obtain ⟨M₈, hM₈⟩ := hWi AF (hAFl AG₈ (by simp))
  set N0 : ℝ := max N₁ (max NS (max NI (max Ne (max Nd (max Nr (max No (max M₁ (max M₂
    (max M₃ (max M₄ (max M₅ (max M₆ (max M₇ M₈))))))))))))) with hN0d
  refine ⟨N0, ?_⟩
  intro l _ n Ωs _ P _ E γ g Ng x k₀ nT z₀ H0 i T m G Gs A hsz hE hWin hvol hk₀ hkT hnT hgn hGs
    hz hH0 hbm hA hent
  have hNle : ∀ a, a ∈ [N₁, NS, NI, Ne, Nd, Nr, No, M₁, M₂, M₃, M₄, M₅, M₆, M₇, M₈] →
      a ≤ Ng := by
    intro a ha
    refine le_trans ?_ hsz.2.2.2.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;> simp only [hN0d, le_max_iff, le_refl, true_or, or_true]
  -- the run, its sizes and its start
  set r : Run l n Ωs := ⟨E, γ, ⟨q, J, Ac, KV, K40⟩, g, x, k₀, z₀, H0⟩ with hr
  obtain ⟨hγ, hγ1, hγV, -, hlN, -, -, hcap, -⟩ := id hsz
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := one_le_pow₀ hl1
  have hsz2 : ∀ N, N ≤ Ng → GridSizes l γ g Ng x N AF (D0 + 2) := fun N hN =>
    chain_sizes hsz hN (by linarith only [hAFD]) (D0 + 2) (by linarith only [hAFD])
  have hp1 : 1 ≤ pVol l := by unfold pVol; linarith only [Real.log_nonneg hV1]
  have hγc : γ ≤ cvol := by
    have h := hvol
    rw [le_div_iff₀ hγ] at h
    exact (le_mul_of_one_le_left hγ.le hp1).trans h
  have hV32 : 32 ≤ (l : ℝ) ^ 2 := by
    have h1 : γ ≤ 1 / 32 := hγc.trans hcv32
    have h2 : 32 ≤ 1 / γ := by rw [le_div_iff₀ hγ]; linarith only [h1]
    linarith only [h2, hγV]
  have hNg1 : 1 ≤ Ng := hV1.trans hlN
  have hvol' : ∀ c', cvol ≤ c' → pVol l ≤ c' / γ := fun c' h =>
    hvol.trans (div_le_div_of_nonneg_right h hγ.le)
  have hbase : r.BaseOK := ⟨hH0, fun ω => (hbm ω).1⟩
  have hi0 : 0 ≤ i := hk₀ ▸ chain_time_nonneg g k₀
  have ht0 : r.t 0 = i := by
    show gridTime g (k₀ + 0) = i
    rw [Nat.add_zero, hk₀]
  have htj : ∀ j, i ≤ r.t j := fun j => by
    rw [← ht0]
    exact chain_time_mono g (by omega)
  have hd0 : ∀ ω, r.dat ω 0 = stateData' (H0 ω) E γ (z₀ ω, i) := fun ω => by
    show stateData' (H0 ω) E γ (z₀ ω, r.t 0) = _
    rw [ht0]
  have hell : ∀ ω j, ellOf (r.dat ω j) = Spatial.ellAt (1 / γ) (r.t j) := fun ω j =>
    chain_ellOf (H0 ω) E γ hγ _
  -- the internal grids: non-wrapping rectangles at `(1/2, 2)`
  have hℓ : ∀ j, 1 ≤ Spatial.ellAt (1 / γ) (r.t j) := fun j => by
    unfold Spatial.ellAt
    have h1 : 1 ≤ 1 / γ := by rw [le_div_iff₀ hγ]; linarith only [hγ1]
    have h0 : 0 ≤ r.t j := chain_time_nonneg g (k₀ + j)
    have h2 : 1 ≤ Real.exp (r.t j / 2) := Real.one_le_exp (by linarith only [h0])
    exact one_le_mul_of_one_le_of_one_le h1 h2
  choose G' hG'c hG'r using fun j => highImprove_grid l _ (hℓ j)
  -- the stop of the continuation
  set env : ℝ → ℝ := fun s => fieldEnv C εi i Cs (pVol l) (1 / γ) (s - i) with henv
  set τ : GridSpace (Site l) n Ωs → ℕ := firstBad (fun j ω =>
    contBad' r sc G' 6 (1 / 8) D1 low Hc Hp env Cshl Cε Rst W j ω) nT with hτ
  have hτn : ∀ ω, τ ω ≤ nT := fun ω => firstBad_le _ _ _
  obtain ⟨-, hroot, hGm⟩ := rootField_smooth' (l := l) E γ hγ
  have hguardm : ∀ k', MeasurableSet {p : {M : Matrix (Site l) (Site l) ℂ // RealSym M} ×
      (Site l → ℝ) | p.2 ∈ respGuardSet' p.1.1 E γ q J Ac KV K40 ((l : ℝ) ^ 2) 40 g k'} :=
    fun k' => stopRun_guard_measurable E γ hγ _ _ _ _ _ _ 40 g k'
  have hCshl : ∀ j ∈ low, 0 < Csh j ∧ Csh j ≤ Cshl := fun j hj =>
    ⟨hCsh j, Finset.single_le_sum (f := Csh) (fun j' _ => (hCsh j').le) hj⟩
  obtain ⟨hstop, hpre, hcharge⟩ := chain_stop r sc G' 6 (1 / 8) D1 low Hc Hp env Cshl Cε Rst W
    nT Csh hroot hGm hguardm hbase hz hnT hHc hHp hCshl
    (fun ω j _ hgd a => ((chain_state (hbm ω).1 hγ hgd.1).1 a).le)
  have halive : r.AliveBefore τ := fun ω j hj => ⟨(hpre ω j hj).1, (hpre ω j hj).2.1⟩
  have hJ60 : ∀ ω j, j < τ ω → (r.dat ω j).J 60 ≤ K60 := fun ω j hj => by
    have h1 := (hpre ω j hj).2.2.1.1 60 hlow.2.1
    rw [ht0] at h1
    exact h1.trans (chain_ceil_le (hHp 60 hlow.2.1) (htj j))
  -- the low moments on the run, on the grids `G'`
  have hceil : ∀ j ∈ low, 60 ≤ j → ∀ s, 2 * Hc 0 < ceilH (Hc 0) (Hp 0) i s →
      Dj j (Hc 0 + Hp 0) ≤ ceilH (Hc j) (Hp j) i s := by
    intro j hj h60 s hs
    unfold ceilH at hs ⊢
    have he0 : 0 < Real.exp (-(s - i) / 100) := Real.exp_pos _
    have hj0 : j ≠ 0 := by omega
    have hHp0 : Hp 0 = H0p := by simp [hHp_def]
    have hHpj : Dj j (Hc 0 + H0p) * H0p / Hc 0 ≤ Hp j := by
      simp only [hHp_def, hj0, ↓reduceIte]
      exact le_max_right _ _
    rw [hHp0] at hs ⊢
    have hHcj := hHc j hj
    have hHpjn := hHp j hj
    have h1 : Hc 0 < H0p * Real.exp (-(s - i) / 100) := by linarith only [hs]
    rcases le_or_gt (Dj j (Hc 0 + H0p)) 0 with hD | hD
    · linarith only [hD, hHcj, mul_nonneg hHpjn he0.le]
    · have h2 : Dj j (Hc 0 + H0p) * H0p / Hc 0 * Real.exp (-(s - i) / 100) ≤
          Hp j * Real.exp (-(s - i) / 100) := mul_le_mul_of_nonneg_right hHpj he0.le
      have h3 : Dj j (Hc 0 + H0p) ≤
          Dj j (Hc 0 + H0p) * H0p / Hc 0 * Real.exp (-(s - i) / 100) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hHc0]
        linarith only [mul_lt_mul_of_pos_left h1 hD]
      linarith only [h2, h3, hHcj]
  have hLMr := hN₁ l n Ωs P r Ng i G' τ A (hsz2 N₁ (hNle N₁ (by simp))) hE rfl hbase hbm
    (hvol' cvol₁ hcvL) ht0 hi0 hgn hceil hz hA hstop halive
    (fun ω hω j hj => by
      have h1 : (r.dat ω 0).J j ≤ K j := by
        rw [hd0]
        exact (hent ω hω).2.1.2.2.2.2.2 j hj
      unfold ceilH
      rw [sub_self, neg_zero, zero_div, Real.exp_zero, mul_one]
      linarith only [h1, hHp4 j, hHc j hj])
    (fun ω j hj => by
      obtain ⟨-, -, hNT, -, -, hSh, hCo⟩ := hpre ω j hj
      refine ⟨by rw [hell ω j]; exact hG'c j, hNT.2.1, fun j' hj' => ⟨?_, ?_⟩,
        fun w hw => hCo w (Finset.mem_union_left _ hw)⟩
      · have := hNT.1 j' hj'
        rwa [ht0] at this
      · have := hSh j' hj'
        rwa [ht0] at this)
  -- the moving caps on the good event of (6.21)
  set ℰS : Set (GridSpace (Site l) n Ωs) := {ω | ∀ j ≤ τ ω, (r.st ω j).1 = true →
    ∀ (j' : ℕ) (K' : ℝ), 0 < K' → (r.dat ω j).J j' ≤ K' → Shell (r.dat ω j) (Csh j') j' K'}
    with hℰS
  have hEta : ∀ ω ∈ ℰS, ∀ j < τ ω, EtaBound sc₁ (r.dat ω j) (r.t j) ηi ∧
      EtaBound sc (r.dat ω j) (r.t j) ηs := by
    intro ω hω j hj
    obtain ⟨hal, hgd, hNT, -, -, -, hCo⟩ := hpre ω j hj
    obtain ⟨hcpos, -, hPs, -, hDs⟩ := chain_state (hbm ω).1 hγ hgd.1
    have hp : 0 < δ ^ (4 * k) := pow_pos hδ _
    have hJ : (r.dat ω j).J (2 * k) ≤ 4 / δ ^ (4 * k) := by
      have h1 := hNT.2.1.1 k (Finset.mem_singleton_self k)
      rw [le_div_iff₀ hp, mul_comm]
      exact h1
    have hSh := hω j hj.le hal (2 * k) _ (by positivity) hJ
    exact ⟨hE0 l sc₁ (r.dat ω j) (r.t j) rfl hδ hδE0 hcpos hPs hDs hSh (hCo w₀ hw₀W).2,
      hE1 l sc (r.dat ω j) (r.t j) rfl hδ hδE1 hcpos hPs hDs hSh (hCo w₁ hw₁W).2⟩
  -- the start margin `δ^{4k}J_{2k}(i) ≤ 10^{−12}` from `J_{2k}(i) ≤ C_k`
  have hmargin : ∀ ω ∈ A, δ ^ (4 * k) * (r.dat ω 0).J (2 * k) ≤ 10 ^ (-12 : ℤ) := by
    intro ω hω
    have hJk : (r.dat ω 0).J (2 * k) ≤ Ck := by
      rw [hd0]
      exact (hent ω hω).2.2.1
    have h1 : δ ^ (4 * k) * (r.dat ω 0).J (2 * k) ≤ δ ^ (4 * k) * max 1 Ck :=
      mul_le_mul_of_nonneg_left (hJk.trans (le_max_right _ _)) (by positivity)
    have h2 : δ ^ (4 * k) * max 1 Ck ≤ 10 ^ (-13 : ℤ) := by
      rw [le_div_iff₀ hMCk] at hδW
      linarith only [hδW]
    have h3 : (10 : ℝ) ^ (-13 : ℤ) ≤ 10 ^ (-12 : ℤ) := by norm_num
    linarith only [h1, h2, h3]
  -- the singletons at `A ≡ A₀`
  have hSGr := hNS l n Ωs P r Ng G' τ ℰS A (hsz2 NS (hNle NS (by simp))) hE rfl hbase hbm
    (hvol' cvS hcvS') (by rw [ht0]; exact hi0) hgn hz hA hstop halive
    (fun ω hω m' hm' => by
      rw [Finset.mem_singleton.1 hm']
      exact hmargin ω hω)
    (fun ω _ j hj => ⟨hJ60 ω j hj, by rw [hell ω j]; exact hG'c j, (hpre ω j hj).2.2.1.2.1⟩)
    (fun ω hω j hj => (hEta ω hω j hj).2)
  -- the improvement at `A ≡ 11A₀/10`, with the stop-node items on `ℰ`
  have hA2 : A₀ ^ 2 ≤ A₁ ^ 2 := pow_le_pow_left₀ hA₀0.le hA₀₁ 2
  set ℰW : Set (GridSpace (Site l) n Ωs) := {ω | ∀ j ≤ τ ω, (r.st ω j).1 = true → ∀ j' ≤ j,
    r.t j - r.t j' ≤ D1 → ∀ y, 1 / 2 ≤ (r.dat ω j).y y / (r.dat ω j').y y ∧
      (r.dat ω j).y y / (r.dat ω j').y y ≤ 2} with hℰW
  set Sτ : Set (GridSpace (Site l) n Ωs) := {ω | (r.st ω (τ ω)).1 = true ∧
    (r.st ω (τ ω)).2 ∈ r.guard ω (r.k₀ + τ ω) ∧ (r.dat ω (τ ω)).J 60 ≤ K60 ∧
    (∀ m ∈ sc₁.orders, sc₁.dw m (r.t (τ ω)) ^ (4 * m) * (r.dat ω (τ ω)).J (2 * m) ≤ 4) ∧
    GlobalNorm (r.dat ω (τ ω)) (sc₁.A (r.t (τ ω)) ^ 2)} with hSτ
  have hIMr := hNI l n Ωs P r Ng G' τ (ℰS ∩ ℰW ∩ Sτ) A (hsz2 NI (hNle NI (by simp))) hE rfl
    hbase hbm (hvol' cvI hcvI') (by rw [ht0]; exact hi0) hgn (hA₀i.trans hA₀₁) hz hA hstop
    halive
    (fun ω hω => by
      obtain ⟨hcpos, hh0, -, -, -⟩ := chain_state (hbm ω).1 hγ (hent ω hω).1
      refine ⟨fun m' hm' => ?_, ?_, ?_⟩
      · rw [Finset.mem_singleton.1 hm']
        exact hmargin ω hω
      · rw [hell ω 0]
        exact hG'c 0
      · change InitCells sc₁ (r.dat ω 0) (gridTime g k₀) (G' 0) Cin
        have hG'0 := hG'c 0
        rw [ht0, ← chain_ellOf (H0 ω) E γ hγ (z₀ ω, i)] at hG'0
        rw [hd0]
        exact (hstart l sc₁ _ (gridTime g k₀) A₁ G (G' 0) rfl rfl (fun _ => rfl) rfl
          (fun _ => rfl) (hA₀s.trans hA₀₁) hh0 hcpos (hent ω hω).2.1.2.2.2.1 hG'0
          (hent ω hω).2.2).1)
    (fun ω _ j hj => by
      obtain ⟨-, hgd, hNT, -⟩ := hpre ω j hj
      obtain ⟨hcpos, -, -, -, -⟩ := chain_state (hbm ω).1 hγ hgd.1
      have hc : ∀ a, 0 ≤ (r.dat ω j).mass a := fun a => (hcpos a).le
      refine ⟨hJ60 ω j hj, by rw [hell ω j]; exact hG'c j,
        continuationTheoremSteps_matrixBounds_of (sc := sc) (sc' := sc₁) rfl (fun _ => rfl) hA2
          (fun y => continuationTheoremSteps_LL_mono sc sc₁ rfl hl0.le _ hA₀1 hA₀₁ hc y) hc hNT.2.1,
        continuationTheoremSteps_localTests_of (sc := sc) (sc' := sc₁) (θ' := 1) rfl (fun _ => rfl)
          (fun y => ?_)
          hNT.2.2.1⟩
      rw [one_mul, one_mul]
      exact continuationTheoremSteps_LL_mono sc sc₁ rfl hl0.le _ hA₀1 hA₀₁ hc y)
    (fun ω hω => hω.2)
    (fun ω hω => ⟨fun j hj => (hEta ω hω.1.1 j hj).1, fun j hj j' hj' hD y => by
      have hal : (r.st ω j).1 = true := by
        rcases lt_or_eq_of_le hj with h | h
        · exact (hpre ω j h).1
        · rw [h]
          exact hω.2.1
      exact hω.1.2 j hj hal j' hj' hD y⟩)
  -- the envelope (9.4) on the run, with the derivative caps of the root field
  have hDCr := fun (F : Matrix (Site l) (Site l) ℂ → ℝ → (Site l → ℝ) → ℝ) =>
    hNd l n Ωs r Ng (D0 + 2) F (hsz2 Nd (hNle Nd (by simp))) rfl hbm hgn
  have hJC := fun (H0' : Matrix (Site l) (Site l) ℂ) (s : ℝ) (Z : Site l → ℝ)
      (hB : BaseMat H0' aH ((l : ℝ) ^ 2)) (hs : 0 ≤ s) (hsp : s ≤ pVol l)
      (hcap : CappedPt H0' E γ q ((l : ℝ) ^ 2) Z s) =>
    hDS l H0' E γ ((l : ℝ) ^ 2) s Z hB hE hγ hγ1 hV1 hγV le_rfl hs hsp hcap
  have hFEr := hNe l n Ωs P r Ng i τ A (hsz2 Ne (hNle Ne (by simp))) hE rfl hbase ht0 hi0
    (by show gridTime g n - i ≤ pVol l; linarith only [hgn, hi0]) hz hA hstop halive
    (fun ω hω a => by
      rw [hd0]
      exact ((hent ω hω).2.1.2.1 a).2)
    (fun a => hDCr _ fun H0' s Z hB hs hsp hcap => by
      simpa only [Prod.mk.eta] using (hJC H0' s Z hB hs hsp hcap a a).1)
    (fun a => hDCr _ fun H0' s Z hB hs hsp hcap => by
      simpa only [Prod.mk.eta] using (hJC H0' s Z hB hs hsp hcap a a).2.1)
    (fun a => hDCr _ fun H0' s Z hB hs hsp hcap => by
      simpa only [Prod.mk.eta] using (hJC H0' s Z hB hs hsp hcap a a).2.2.1)
  -- the root continuation and the overshoot of one alive step (deterministic)
  have hRAr := fun ω j => hNr l n Ωs r Ng (D0 + 2) ω j (hsz2 Nr (hNle Nr (by simp))) hE rfl
    (hbm ω) (by rw [ht0]; exact hi0) hgn
  have hOSr := fun ω j C₁ => hNo l n Ωs r Ng (D0 + 2) ω j C₁ (hsz2 No (hNle No (by simp))) hE
    rfl (hbm ω) (by rw [ht0]; exact hi0) hgn
  -- the comparison facts along the run, on the same run and stop
  have hWin' : ∀ ω, ∀ j ≤ τ ω, Spatial.ellAt (1 / r.γ) (r.t j) ≤ l := by
    intro ω j hj
    have h1 : r.t j ≤ T := by
      rw [← hkT]
      exact chain_time_mono g (show k₀ + j ≤ k₀ + nT by have := hτn ω; omega)
    have h3 : Real.exp (r.t j / 2) ≤ Real.exp (T / 2) := Real.exp_le_exp.2 (by linarith only [h1])
    show 1 / γ * Real.exp (r.t j / 2) ≤ l
    exact (mul_le_mul_of_nonneg_left h3 (by positivity)).trans hWin.2.2.2.2
  have hWm : kapW κm ≤ κm := min_le_left _ _
  have hEp : κp ≤ kapE κp := le_max_left _ _
  have hWh : kapW κm ≤ 1 / 2 := (min_le_right _ _).trans (by norm_num)
  have hEh : (2 : ℝ) ≤ kapE κp := (by norm_num : (2 : ℝ) ≤ 4).trans (le_max_right _ _)
  have hCR : ∀ (N' cv' κa κb : ℝ) (Gs' : ℕ → Spatial.CellGrid l), N' ≤ Ng → cvol ≤ cv' →
      (∀ j, (Gs' j).Comparable κa κb (Spatial.ellAt (1 / r.γ) (r.t j))) → kapW κm ≤ κa →
      κa ≤ κb → κb ≤ kapE κp →
      ContRun' qin εi Kf Cm ym ρ₀ ei b B κm κp aH κa κb (1 / 8) low K l r Ng N' AF
        (D0 + 2) cv' i m G Gs' τ A := by
    intro N' cv' κa κb Gs' hN' hcv' hGs' h1 h2 h3
    exact ⟨⟨hsz2 N' hN', hE, hbase, hbm, hvol' cv' hcv', ht0, hi0, hgn, hz, hA, hstop, halive,
      hWin', hGs', fun ω hω => by rw [hd0]; exact (hent ω hω).2.1,
      fun ω j hj j' hj' => (hpre ω j hj).2.2.2.1 j' hj'⟩, min_le_right _ _, h1, h2, h3,
      fun ω hω => (hent ω hω).1⟩
  have hFr := hM₁ l n Ωs P r Ng i ei m G Gs τ A rfl
    (hCR M₁ cv₁ κm κp Gs (hNle M₁ (by simp)) hcv1 hGs hWm hκ.2 hEp)
  have hEmr := hM₂ l n Ωs P r Ng i ei m G Gs τ A rfl (min_le_left _ _)
    (hCR M₂ cv₂ κm κp Gs (hNle M₂ (by simp)) hcv2 hGs hWm hκ.2 hEp)
  have hMar := hM₃ l n Ωs P r Ng i ei m G Gs τ A rfl
    (hCR M₃ cv₃ κm κp Gs (hNle M₃ (by simp)) hcv3 hGs hWm hκ.2 hEp)
  have hCer := hM₄ l n Ωs P r Ng i ei m G Gs τ A rfl
    (hCR M₄ cv₄ κm κp Gs (hNle M₄ (by simp)) hcv4 hGs hWm hκ.2 hEp)
  have hGar := hM₅ l n Ωs P r Ng i ei m G Gs τ A rfl
    (hCR M₅ cv₅ κm κp Gs (hNle M₅ (by simp)) hcv5 hGs hWm hκ.2 hEp)
  have hCor := hM₆ l n Ωs P r Ng i ei m G G' τ A rfl
    (hCR M₆ cv₆ (1 / 2) 2 G' (hNle M₆ (by simp)) hcv6 hG'c hWh (by norm_num) hEh)
  have hShr := hM₇ l n Ωs P r Ng i ei m G Gs τ A rfl
    (hCR M₇ cv₇ κm κp Gs (hNle M₇ (by simp)) hcv7 hGs hWm hκ.2 hEp)
  have hWir := hM₈ l n Ωs P r Ng i ei m G Gs τ A rfl
    (hCR M₈ cv₈ κm κp Gs (hNle M₈ (by simp)) hcv8 hGs hWm hκ.2 hEp)
  -- the future draws of the run stay in `[−x, x]`
  have hBTr : CondFail l (gridMeasure P) A
      {ω | ∃ m' < nT, ¬ ∀ y, |drawAt ω (k₀ + m') y| ≤ x} (D0 + 2) := by
    have hm : D0 + 2 ≤ max (D0 + 2) (AF + 4) := le_max_left _ _
    refine (continuationTheoremSteps_future P k₀ nT hNg1 (by linarith only [hm, hD0]) hcap A
      hA).trans ?_
    gcongr
    calc Ng ^ (-(max (D0 + 2) (AF + 4) + 2)) ≤ Ng ^ (-(D0 + 2)) :=
          Real.rpow_le_rpow_of_exponent_le hNg1 (by linarith only [hm])
      _ ≤ ((l : ℝ) ^ 2) ^ (-(D0 + 2)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hlN (by linarith only [hD0])
  -- the union bound of the thirteen failure events
  refine continuationTheoremSteps_union13 (by linarith only [hV32]) hBTr hFr hEmr hMar hCer hGar
    hCor hShr hWir hFEr hLMr hSGr hIMr ?_
  intro ω hωA hωB
  by_contra hno
  simp only [not_or] at hno
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13⟩ := hno
  -- the good events at `ω`
  have gT : ∀ m' < nT, ∀ y, |drawAt ω (k₀ + m') y| ≤ x := fun m' hm' => by
    by_contra hc
    exact n1 ⟨m', hm', hc⟩
  have gF : ∀ j ≤ τ ω, (r.st ω j).1 = true → ∀ G'' : Spatial.CellGrid l,
      G''.Comparable κm κp (ellOf (r.dat ω j)) → FormBounds (r.dat ω j) G'' bf Bf :=
    fun j hj hal => by
      by_contra hc
      exact n2 ⟨j, hj, hal, hc⟩
  have gEm : ∀ j ≤ τ ω, (r.st ω j).1 = true → EmpErr (r.dat ω j) m ρ₀ ef := fun j hj hal => by
    by_contra hc
    exact n3 ⟨j, hj, hal, hc⟩
  have gMa : ∀ j ≤ τ ω, (r.st ω j).1 = true → ∀ j' ≤ j,
      MassPair (r.dat ω j') (r.dat ω j) (r.t j') (r.t j) (1 / 8 / 2) := fun j hj hal => by
    by_contra hc
    exact n4 ⟨j, hj, hal, hc⟩
  have gCe : ∀ j ≤ τ ω, (r.st ω j).1 = true → ∀ G'' : Spatial.CellGrid l,
      G''.Comparable κm κp (ellOf (r.dat ω j)) → ∀ I : Fin G''.k₁ × Fin G''.k₂,
        mlo ≤ G''.cellMass (r.dat ω j).mass I ∧ G''.cellMass (r.dat ω j).mass I ≤ mhi :=
    fun j hj hal => by
      by_contra hc
      exact n5 ⟨j, hj, hal, hc⟩
  have gGa : ∀ j ≤ τ ω, (r.st ω j).1 = true →
      OpNormLe (analyticQ (r.dat ω j).G (r.dat ω j).β) ((q + max qin (q ^ 2)) / 2) :=
    fun j hj hal => by
      by_contra hc
      exact n6 ⟨j, hj, hal, hc⟩
  have gCo : ∀ j ≤ τ ω, (r.st ω j).1 = true →
      ∀ w ∈ W, Compact (r.dat ω j) (G' j) (1 / 24) Cε w (Rst w) := fun j hj hal => by
    by_contra hc
    exact n7 ⟨j, hj, hal, hc⟩
  have gSh : ω ∈ ℰS := fun j hj hal => by
    by_contra hc
    exact n8 ⟨j, hj, hal, hc⟩
  have gWi : ω ∈ ℰW := fun j hj hal => by
    by_contra hc
    exact n9 ⟨j, hj, hal, hc⟩
  have gFE : ∀ j ≤ τ ω, (r.st ω j).1 = true → ∀ a,
      ‖(r.dat ω j).ν a‖ + 1 / (r.dat ω j).y a ≤ fieldEnv C εi i Cs (pVol l) (1 / γ) (r.t j - i) :=
    fun j hj hal a => by
      by_contra hc
      exact n10 ⟨j, hj, hal, a, not_le.1 hc⟩
  have gLM : ∀ j ≤ τ ω, (r.st ω j).1 = true → ∀ j' ∈ low,
      (r.dat ω j).J j' ≤ ceilH (Hc j') (Hp j') i (r.t j) / 2 := fun j hj hal j' hj' => by
    by_contra hc
    exact n11 ⟨j, hj, hal, j', hj', Or.inl (not_le.1 hc)⟩
  have gSG : ∀ j ≤ τ ω, (r.st ω j).1 = true → δ ^ (4 * k) * (r.dat ω j).J (2 * k) < 2 :=
    fun j hj hal => by
      by_contra hc
      exact n12 ⟨gSh, j, hj, hal, k, Finset.mem_singleton_self k, not_lt.1 hc⟩
  -- the ceilings
  have hceil0 : ∀ j ∈ low, ∀ s, 0 ≤ ceilH (Hc j) (Hp j) i s := fun j hj s =>
    add_nonneg (hHc j hj).le (mul_nonneg (hHp j hj) (Real.exp_pos _).le)
  have hceilK : ∀ j ∈ low, ∀ j'', (r.dat ω j'').J j ≤ ceilH (Hc j) (Hp j) i (r.t j'') / 2 →
      (r.dat ω j'').J j ≤ Hc j + Hp j := fun j hj j'' h =>
    h.trans ((half_le_self (hceil0 j hj _)).trans (chain_ceil_le (hHp j hj) (htj j'')))
  have hτpv : ∀ j ≤ τ ω, r.t j - i ≤ pVol l := fun j hj => by
    have h1 : r.t j ≤ gridTime g n :=
      chain_time_mono g (show k₀ + j ≤ n by have := hτn ω; omega)
    linarith only [h1, hgn, hi0]
  have hKVc : (2 / κm + 2) ^ 2 * mhi ≤ KV := by
    have h1 : 2 ≤ 2 * κp / κm := by rw [le_div_iff₀ hκ.1]; linarith only [hκ.2]
    have h2 : 2 / κm + 2 ≤ Kκ := by rw [hKκ]; linarith only [h1]
    have h3 : (2 / κm + 2) ^ 2 ≤ Kκ ^ 2 :=
      pow_le_pow_left₀ (by have := hκ.1; positivity) h2 2
    have hmhi0 : 0 ≤ mhi := by linarith only [hmlo, hmhi]
    have h4 : 0 ≤ Kκ ^ 2 * mhi := mul_nonneg (sq_nonneg _) hmhi0
    calc (2 / κm + 2) ^ 2 * mhi ≤ Kκ ^ 2 * mhi := mul_le_mul_of_nonneg_right h3 hmhi0
      _ ≤ 8 * Kκ ^ 2 * mhi := by linarith only [h4]
      _ ≤ KV := le_max_right _ _
  have hKVj : ∀ j ≤ τ ω, (r.st ω j).1 = true →
      ((r.st ω j).2, r.t j) ∈ rootDomain' (H0 ω) E γ → MassCap (r.dat ω j) KV := by
    intro j hj hal hrt
    obtain ⟨hcpos, hh, -, -, -⟩ := chain_state (hbm ω).1 hγ hrt
    have hcap' := massCap_of_cells κm κp mhi hκ (by linarith only [hmlo, hmhi]) l (r.dat ω j)
      (Gs j) hcpos hh (by rw [hell ω j]; exact hℓ j) (by rw [hell ω j]; exact hGs j)
      (fun I => (gCe j hj hal (Gs j) (by rw [hell ω j]; exact hGs j) I).2)
    exact continuationTheoremSteps_massCap_mono hcap' hKVc
  -- node `τ`: alive, on the root domain, global bound `A₀² + 2N_g^{−9/2}`
  have hNg92 : 2 * Ng ^ (-(9 / 2) : ℝ) ≤ 1 / 16 := by
    have h1 : Ng ^ (-(9 / 2) : ℝ) ≤ Ng ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hNg1 (by norm_num)
    rw [Real.rpow_neg_one] at h1
    have h2 : Ng⁻¹ ≤ 1 / 32 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (hV32.trans hlN)
    linarith only [h1, h2]
  have hτ3 : (r.st ω (τ ω)).1 = true ∧ ((r.st ω (τ ω)).2, r.t (τ ω)) ∈ rootDomain' (H0 ω) E γ ∧
      GlobalNorm (r.dat ω (τ ω)) (A₀ ^ 2 + 2 * Ng ^ (-(9 / 2) : ℝ)) := by
    rcases Nat.eq_zero_or_pos (τ ω) with h0 | hpos
    · rw [h0]
      obtain ⟨hcpos, hh0, -, -, -⟩ := chain_state (hbm ω).1 hγ (hent ω hωA).1
      have hG'0 := hG'c 0
      rw [ht0, ← chain_ellOf (H0 ω) E γ hγ (z₀ ω, i)] at hG'0
      have hgn0 := (hstart l sc _ (gridTime g k₀) A₀ G (G' 0) rfl rfl (fun _ => rfl) rfl
        (fun _ => rfl) hA₀s hh0 hcpos (hent ω hωA).2.1.2.2.2.1 hG'0 (hent ω hωA).2.2).2.1
      refine ⟨rfl, ?_, ?_⟩
      · rw [ht0]
        exact (hent ω hωA).1
      · rw [hd0]
        have hp92 : 0 ≤ 2 * Ng ^ (-(9 / 2) : ℝ) :=
          mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith only [hNg1]) _)
        exact continuationTheoremSteps_globalNorm_mono (C' := A₀ ^ 2 + 2 * Ng ^ (-(9 / 2) : ℝ)) hgn0
          (by linarith only [hp92]) fun a => (hcpos a).le
    · obtain ⟨m', hm'⟩ : ∃ m', τ ω = m' + 1 := ⟨τ ω - 1, by omega⟩
      have hpm := hpre ω m' (show m' < τ ω by omega)
      have hal : (r.st ω (m' + 1)).1 = true := by
        have hdr := gT m' (by have h1 := hτn ω; rw [hm'] at h1; omega)
        show (frozenSeq r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ ω (m' + 1)).1 = true
        rw [frozenSeq]
        dsimp only
        split_ifs with hc
        · rfl
        · exact absurd ⟨hpm.1, hpm.2.1, hdr⟩ hc
      rw [hm']
      refine ⟨hal, (hRAr ω m' hal).1, ?_⟩
      exact hOSr ω m' (A₀ ^ 2) hal (sq_nonneg _) (by rw [hAc]; nlinarith only [hA₀1])
        fun S hS y => (hpm.2.2.1.2.1.2 S hS).1 y
  obtain ⟨hτal, hτroot, hτG⟩ := hτ3
  obtain ⟨hcτ, hhτ, hPτ, hDτ, -⟩ := chain_state (hbm ω).1 hγ hτroot
  have hcτ' : ∀ a, 0 ≤ (r.dat ω (τ ω)).mass a := fun a => (hcτ a).le
  have hJ60τ : (r.dat ω (τ ω)).J 60 ≤ K60 := hceilK 60 hlow.2.1 _ (gLM _ le_rfl hτal 60 hlow.2.1)
  have hτG₁ : GlobalNorm (r.dat ω (τ ω)) (A₁ ^ 2) :=
    continuationTheoremSteps_globalNorm_mono hτG (by rw [hA₁]; nlinarith only [hNg92, hA₀1]) hcτ'
  have hτGc : GlobalNorm (r.dat ω (τ ω)) (Ac ^ 2) :=
    continuationTheoremSteps_globalNorm_mono hτG (by rw [hAc]; nlinarith only [hNg92, hA₀1]) hcτ'
  -- node `τ` is in the guard: `Q`, `J₀`, `C`, `I₄₀`, mass cap, `1/h`, field cap
  have hτguard : (r.st ω (τ ω)).2 ∈ r.guard ω (r.k₀ + τ ω) := by
    have hKVτ := hKVj _ le_rfl hτal hτroot
    refine ⟨hτroot, ⟨?_, ?_, ?_, ?_, hKVτ, ?_⟩, ?_⟩
    · have h1 : max qin (q ^ 2) ≤ q := max_le hqin.le (by nlinarith only [hq0, hq1])
      exact continuationTheoremSteps_opNorm_mono (gGa _ le_rfl hτal)
        (by have := le_max_left qin (q ^ 2); linarith only [this, hq.1, hq0])
        (by linarith only [h1])
    · exact (hceilK 0 hlow.1 _ (gLM _ le_rfl hτal 0 hlow.1)).trans (le_max_right _ _)
    · exact fun y => hτGc _ (Set.mem_insert _ _) y
    · exact highClosure_I40 (r.dat ω (τ ω)) KV K60 hcτ hDτ hPτ hKVτ hJ60τ
    · have e : ellOf (r.dat ω (τ ω)) = 1 / Real.sqrt (r.dat ω (τ ω)).h := rfl
      have h1 : 1 / Real.sqrt (r.dat ω (τ ω)).h ≤ l := by
        rw [← e, hell]
        exact hWin' ω _ le_rfl
      have h2 : (1 / Real.sqrt (r.dat ω (τ ω)).h) ^ 2 = 1 / (r.dat ω (τ ω)).h := by
        rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hhτ : 0 ≤ (r.dat ω (τ ω)).h)]
      change 1 / (r.dat ω (τ ω)).h ≤ (l : ℝ) ^ 2
      rw [← h2]
      exact pow_le_pow_left₀ (by positivity) h1 2
    · intro a
      exact (gFE _ le_rfl hτal a).trans (continuationTheoremSteps_env_le hC hεi hCs hcv32
        (hcvF.trans (min_le_left _ _)) (hcvF.trans (min_le_right _ _)) hV1 hγ hvol hγV
        hWin.2.2.2.1 (by linarith only [htj (τ ω)]) (hτpv _ le_rfl))
  -- the stop-node items of the improvement hold at `ω`
  have hdwτ : δ ^ (4 * k) * (r.dat ω (τ ω)).J (2 * k) ≤ 4 :=
    (gSG _ le_rfl hτal).le.trans (by norm_num)
  have hωE : ω ∈ ℰS ∩ ℰW ∩ Sτ := ⟨⟨gSh, gWi⟩, hτal, hτguard, hJ60τ, fun m' hm' => by
    rw [Finset.mem_singleton.1 hm']
    exact hdwτ, hτG₁⟩
  have gIM : ∀ j ≤ τ ω, LocalTests sc₁ (r.dat ω j) (r.t j) 6 (1 / 2) := fun j hj => by
    by_contra hc
    exact n13 ⟨hωE, j, hj, hc⟩
  -- the global smoothing at `τ` and the tests at `A ≡ A₀`
  have hLT₁ : LocalTests sc₁ (r.dat ω (τ ω)) (r.t (τ ω)) 6 1 :=
    continuationTheoremSteps_localTests_of (sc := sc₁) (sc' := sc₁) rfl (fun _ => rfl)
      (fun y => continuationTheoremSteps_LL_raise sc₁ hl0.le _ (by positivity) hcτ' y)
      (gIM _ le_rfl)
  have hsm := hsmooth l (H0 ω) E γ ((r.st ω (τ ω)).2, r.t (τ ω)) sc₁ (G' (τ ω)) 6 (1 / 64)
    (hbm ω).1 hγ hτroot rfl (fun _ => rfl) hl0 (hA₀1.trans hA₀₁) (by norm_num) (by norm_num)
    (by norm_num) (by rw [chain_ellOf (H0 ω) E γ hγ]; exact hG'c _) (hG'r _) hLT₁
    (fun y => hτG₁ _ (Set.mem_insert _ _) y)
  have hθ0 : 0 ≤ (1 / 64 : ℝ) ^ (1 / 3 : ℝ) + Bkδ * lamOp * (1 + e64) := by positivity
  have hτG₀ : GlobalNorm (r.dat ω (τ ω)) (A₀ ^ 2) := by
    refine continuationTheoremSteps_globalNorm_mono hsm ?_ hcτ'
    have h1 := mul_le_mul_of_nonneg_right hθcl (sq_nonneg A₁)
    have h2 : A₁ ^ 2 = 121 / 100 * A₀ ^ 2 := by rw [hA₁]; ring
    change ((1 / 64 : ℝ) ^ (1 / 3 : ℝ) + Bkδ * lamOp * (1 + e64)) * A₁ ^ 2 ≤ A₀ ^ 2
    nlinarith only [h1, h2, sq_nonneg A₀]
  have hLTτ : LocalTests sc (r.dat ω (τ ω)) (r.t (τ ω)) 6 1 :=
    continuationTheoremSteps_localTests_of (sc := sc₁) (sc' := sc) rfl (fun _ => rfl)
      (fun y => continuationTheoremSteps_LL_half sc sc₁ A₀ hA₀0 _ rfl rfl rfl hl0.le hcτ' y)
      (gIM _ le_rfl)
  have hMBτ : MatrixBounds sc (r.dat ω (τ ω)) (r.t (τ ω)) (G' (τ ω)) :=
    highImprove_matrixBounds sc _ _ 6 1 _ le_rfl (by norm_num) hl0 hA₀1 hhτ
      (by rw [hell]; exact hG'c _) (hG'r _) hLTτ
      (fun m' hm' => by rw [Finset.mem_singleton.1 hm']; exact hdwτ) hτG₀
  -- the common tests hold at `τ`, so `τ = n_T`
  have hncb : ¬ commonBad r sc G' 6 (1 / 8) D1 low Hc Hp env (τ ω) ω := by
    refine fun h => h ⟨hτal, hτguard, ⟨fun j' hj' => ?_, hMBτ, hLTτ, gFE _ le_rfl hτal⟩,
      fun j' hj' => ?_, fun j' hj' hD => ⟨?_, gWi _ le_rfl hτal j' hj' hD⟩⟩
    · rw [ht0]
      exact (gLM _ le_rfl hτal j' hj').trans (half_le_self (hceil0 j' hj' _))
    · exact continuationTheoremSteps_massPair_mono (gMa _ le_rfl hτal j' hj') (by norm_num)
        (chain_time_mono g (by omega))
    · change A₀ ≤ 2 * A₀
      linarith only [hA₀1]
  have hτeq : τ ω = nT := by
    by_contra hne
    exact hncb (hcharge ω gSh gCo (lt_of_le_of_ne (hτn ω) hne))
  -- every node `j ≤ n_T` is alive, on the root domain and in `ContGood`
  have hnode : ∀ j ≤ τ ω, (r.st ω j).1 = true ∧
      ((r.st ω j).2, r.t j) ∈ rootDomain' (H0 ω) E γ ∧
      MatrixBounds sc (r.dat ω j) (r.t j) (G' j) := by
    intro j hj
    rcases lt_or_eq_of_le hj with h | h
    · obtain ⟨hal, hgd, hNT, -⟩ := hpre ω j h
      exact ⟨hal, hgd.1, hNT.2.1⟩
    · rw [h]
      exact ⟨hτal, hτroot, hMBτ⟩
  obtain ⟨j, hj, hbad⟩ := hωB
  have hj' : j ≤ τ ω := hτeq ▸ hj
  obtain ⟨hal, hrt, hMB⟩ := hnode j hj'
  obtain ⟨hcpos, hh, -, -, -⟩ := chain_state (hbm ω).1 hγ hrt
  have hGsj : (Gs j).Comparable κm κp (ellOf (r.dat ω j)) := by
    rw [hell ω j]
    exact hGs j
  refine hbad ⟨hal, hrt, ?_, gEm j hj' hal, gF j hj' hal (Gs j) hGsj,
    gCe j hj' hal (Gs j) hGsj, fun j' hj'' => hceilK j' hj'' j (gLM j hj' hal j' hj''), ?_, ?_,
    ?_, gFE j hj' hal⟩
  · have h1 : max qin (q ^ 2) ≤ q := max_le hqin.le (by nlinarith only [hq0, hq1])
    exact continuationTheoremSteps_opNorm_mono (gGa j hj' hal)
      (by have := le_max_left qin (q ^ 2); linarith only [this, hq.1, hq0])
      (by linarith only [h1])
  · exact (continuationTheoremSteps_pow_inv hδ k ((gSG j hj' hal).le.trans (by norm_num))).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  · have h1 : A₀ ^ 2 ≤ Ac ^ 2 := by rw [hAc]; nlinarith only [hA₀1]
    exact continuationTheoremSteps_globalNorm_mono (fun S hS y => (hMB.2 S hS).1 y)
      (h1.trans ((le_max_right _ _).trans (le_max_left _ _))) fun a => (hcpos a).le
  · exact continuationTheoremSteps_cellWeighted_mono
      (hcellsW l sc₁ (r.dat ω j) (r.t j) (Gs j) rfl (fun _ => rfl) rfl
      (hA₀1.trans hA₀₁) (by change A₁ ≤ 2 * A₀; rw [hA₁]; linarith only [hA₀1]) hh hcpos hGsj
      (hKVj j hj' hal hrt) (gIM j hj')) (le_max_right _ _) fun a => (hcpos a).le

end Anderson2D.Flow
