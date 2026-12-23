module

public import Anderson2D.Flow.SourceBlock

/-!
# The site pairs of the resolvent derivative, localized

The violation event of the pair stop and its stopping property, and the localized form of (9.13):
the entries of `G'` at every alive node up to the stop, at all site pairs, before which the
order-zero sources of the pair spaces hold.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Grid Anderson2D.Probe

noncomputable section

namespace Anderson2D.Flow

section Objects

variable {l : ℕ} [NeZero l]

/-- The violation event of the pair stop of §9.1.11 at relative index `j` with the
bound `U`: the common stop is reached, the order-zero source bound with constant `C₀` fails on some
pair space `span{e_x, e_y}` restarted at `i`, or `B_s(e_x) > U` at some site. -/
def pairStopBad {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (r : Run l n Ωs) (τ : GridSpace (Site l) n Ωs → ℕ) (Cκ C0 U : ℝ) (j : ℕ)
    (ω : GridSpace (Site l) n Ωs) : Prop :=
  τ ω ≤ j ∨ ¬ ((∀ x y : Site l, SourceBounds (r.dat ω j) (kappaReg Cκ (r.t 0) (r.t j)) 0 0
      (fun _ => C0) (spanOf ![Pi.single x 1, Pi.single y 1])) ∧
    ∀ x : Site l, srcB (r.dat ω j) (kappaReg Cκ (r.t 0) (r.t j)) (Pi.single x 1) ≤ U)

end Objects

/-! ## Continuity and measurability of the order-zero source quantities -/

section Meas

variable {l : ℕ} [NeZero l]

/-- `‖·‖_{p,c}` with `p > 0` is continuous along a continuous family of vectors. -/
private theorem sp_wNorm_cont {X : Type*} [TopologicalSpace X] {p : ℝ} (hp : 0 < p)
    (c : Site l → ℝ) {f : X → Site l → ℂ} (hf : Continuous f) :
    Continuous fun x => wNorm p c (f x) := by
  unfold wNorm
  refine (Real.continuous_rpow_const (by positivity)).comp
    (continuous_finsetSum _ fun a _ => continuous_const.mul
      ((Real.continuous_rpow_const hp.le).comp (continuous_norm.comp
        ((continuous_apply a).comp hf))))

/-- `‖·‖_{p,c}` is measurable in the masses and the vector. -/
private theorem sp_wNorm_meas {α : Type*} [MeasurableSpace α] (p : ℝ) {c : α → Site l → ℝ}
    (hc : ∀ y, Measurable fun a => c a y) {f : α → Site l → ℂ}
    (hf : ∀ y, Measurable fun a => f a y) : Measurable fun a => wNorm p (c a) (f a) := by
  unfold wNorm
  fun_prop

/-- `z_j` is continuous in the vector. -/
private theorem sp_zj_cont {X : Type*} [TopologicalSpace X] (d : RespData l) (w : Site l → ℝ)
    (j : ℕ) (rev : Bool) {f : X → Site l → ℂ} (hf : Continuous f) :
    Continuous fun x => zj d w j rev (f x) := by
  unfold zj
  exact continuous_pi fun y => continuous_const.mul
    ((continuous_apply y).comp (continuous_const.matrix_mulVec hf))

/-- `‖·‖₂²` is continuous. -/
private theorem sp_sqSum_cont {X : Type*} [TopologicalSpace X] {f : X → Site l → ℂ}
    (hf : Continuous f) : Continuous fun x => sqSum (f x) := by
  unfold sqSum
  exact continuous_finsetSum _ fun a _ => (continuous_norm.comp ((continuous_apply a).comp hf)).pow
      2

/-- `B_s` is continuous in the vector. -/
private theorem sp_srcB_cont {X : Type*} [TopologicalSpace X] (d : RespData l) (κ : ℝ)
    {f : X → Site l → ℂ} (hf : Continuous f) : Continuous fun x => srcB d κ (f x) := by
  unfold srcB srcR
  exact (Complex.continuous_im.comp ((continuous_star.comp hf).dotProduct
    (continuous_const.matrix_mulVec hf))).add (continuous_const.mul (sp_sqSum_cont hf))

variable {α : Type*} [MeasurableSpace α] {D : α → RespData l}

/-- The entries of `∂A = [[w], A]`. -/
private theorem sp_commW_apply (w : Site l → ℝ) (M : Matrix (Site l) (Site l) ℂ) (x z : Site l) :
    commW w M x z = (w x : ℂ) * M x z - M x z * (w z : ℂ) := by
  unfold commW
  rw [Matrix.sub_apply, diagonal_mul, mul_diagonal]

/-- The iterated commutators of a measurable matrix with a measurable weight are measurable. -/
private theorem sp_iter_meas {w : α → Site l → ℝ} {M : α → Matrix (Site l) (Site l) ℂ}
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
    exact (funext fun a => (sp_commW_apply (w a) ((commW (w a))^[j] (M a)) x z).symm) ▸ hm

/-- `x ↦ Mx` of a measurable matrix and vector is measurable. -/
private theorem sp_mulVec_meas {M : α → Matrix (Site l) (Site l) ℂ} (hM : Measurable M)
    {ξ : α → Site l → ℂ} (hξ : Measurable ξ) : Measurable fun a => M a *ᵥ ξ a := by
  refine Measurable.of_eval fun y => ?_
  simp only [Matrix.mulVec, dotProduct]
  have := fun z => hM.eval_matrix (i := y) (j := z)
  have := fun z => (measurable_pi_apply z).comp hξ
  fun_prop

/-- `η*Mξ` of a measurable matrix and vectors is measurable. -/
private theorem sp_pairj_meas (M : α → Matrix (Site l) (Site l) ℂ) (hM : Measurable M)
    {η ξ : α → Site l → ℂ} (hη : Measurable η) (hξ : Measurable ξ) :
    Measurable fun a => star (η a) ⬝ᵥ (M a *ᵥ ξ a) := by
  have h1 := fun y => (measurable_pi_apply y).comp (sp_mulVec_meas hM hξ)
  have h2 := fun y => (measurable_pi_apply y).comp hη
  simp only [dotProduct, Pi.star_apply]
  refine Finset.measurable_sum _ fun y _ => ?_
  exact (continuous_star.measurable.comp (h2 y)).mul (h1 y)

/-- `‖·‖₂²` of a measurable vector is measurable. -/
private theorem sp_sqSum_meas {z : α → Site l → ℂ} (hz : Measurable z) :
    Measurable fun a => sqSum (z a) := by
  unfold sqSum
  exact Finset.measurable_sum _ fun b _ => ((measurable_pi_apply b).comp hz).norm.pow_const 2

variable (hD : Measurable (fun a => (D a).m) ∧ Measurable (fun a => (D a).β) ∧
  Measurable (fun a => (D a).G) ∧ Measurable (fun a => (D a).ν))
include hD

/-- `G'` of a measurable state is measurable. -/
private theorem sp_gPr_meas : Measurable fun a => gPr (D a) := by
  unfold gPr
  exact (Complex.measurable_ofReal.comp hD.1).smul hD.2.2.1

/-- The weight `w_s = √h φ` of a measurable state is measurable. -/
private theorem sp_lipW_meas (φ : Site l → ℝ) : Measurable fun a => lipW (D a) φ := by
  obtain ⟨hm, hβ, -, -⟩ := hD
  unfold lipW RespData.h
  exact Measurable.of_eval fun x => by fun_prop

/-- `G'_j` of a measurable state is measurable. -/
private theorem sp_gj_meas (φ : Site l → ℝ) (j : ℕ) (rev : Bool) :
    Measurable fun a => gj (D a) (lipW (D a) φ) j rev := by
  unfold gj
  cases rev
  · exact sp_iter_meas (sp_lipW_meas hD φ) (sp_gPr_meas hD) j
  · refine sp_iter_meas (sp_lipW_meas hD φ) (Measurable.of_eval_matrix _ fun x z => ?_) j
    exact continuous_star.measurable.comp (sp_gPr_meas hD).eval_matrix

/-- `z_j` of a measurable state and vector is measurable. -/
private theorem sp_zj_meas (φ : Site l → ℝ) (j : ℕ) (rev : Bool) {ξ : α → Site l → ℂ}
    (hξ : Measurable ξ) : Measurable fun a => zj (D a) (lipW (D a) φ) j rev (ξ a) := by
  have hmv : Measurable fun a => gj (D a) (lipW (D a) φ) j rev *ᵥ ξ a :=
    sp_mulVec_meas (sp_gj_meas hD φ j rev) hξ
  obtain ⟨hm, hβ, -, hν⟩ := hD
  unfold zj RespData.h RespData.y
  refine Measurable.of_eval fun x => ?_
  have h1 := (measurable_pi_apply x).comp hmv
  have h2 := (measurable_pi_apply x).comp hν
  fun_prop

/-- `B_s` of a measurable state and vector is measurable. -/
private theorem sp_srcB_meas {κ : α → ℝ} (hκ : Measurable κ) {ξ : α → Site l → ℂ}
    (hξ : Measurable ξ) : Measurable fun a => srcB (D a) (κ a) (ξ a) := by
  have h1 := sp_pairj_meas (fun a => gPr (D a)) (sp_gPr_meas hD) hξ hξ
  have h2 : Measurable fun a => ∑ b, ‖ξ a b‖ ^ 2 :=
    Finset.measurable_sum _ fun b _ => ((measurable_pi_apply b).comp hξ).norm.pow_const 2
  unfold srcB srcR
  exact (Complex.measurable_im.comp h1).add (hκ.mul h2)

/-- The masses of a measurable state are measurable. -/
private theorem sp_mass_meas (x : Site l) : Measurable fun a => (D a).mass x := by
  obtain ⟨hm, hβ, -, hν⟩ := hD
  have h2 := (measurable_pi_apply x).comp hν
  unfold RespData.mass RespData.h RespData.y
  fun_prop

end Meas

/-! ## The pair stop is a stopping index -/

section Stop

variable {l : ℕ} [NeZero l]

/-- A predicate closed in a separable variable and measurable at each value of it stays
measurable under the universal quantifier. -/
private theorem sp_forall {α : Type*} [MeasurableSpace α] {X : Type*} [TopologicalSpace X]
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

omit [NeZero l] in
/-- The quantifier over a spanned space is the quantifier over the coefficients. -/
private theorem sp_span_forall {dim : ℕ} (fr : Fin dim → Site l → ℂ)
    (Q : (Site l → ℂ) → Prop) :
    (∀ ξ ∈ spanOf fr, Q ξ) ↔ ∀ c : Fin dim → ℂ, Q (∑ i, c i • fr i) := by
  unfold spanOf
  constructor
  · intro h c
    exact h _ ((Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨c, rfl⟩)
  · intro h ξ hξ
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hξ
    exact h c

/-- The source bounds of order zero, as a condition on the coefficients in a frame. -/
private theorem sp_order0_iff (d : RespData l) (κ C0 : ℝ) {dim : ℕ}
    (fr : Fin dim → Site l → ℂ) :
    SourceBounds d κ 0 0 (fun _ => C0) (spanOf fr) ↔ ∀ c : Fin dim → ℂ, ∀ rev : Bool,
      Real.sqrt (sqSum (zj d (lipW d 0) 0 rev (∑ i, c i • fr i))) +
        wNorm 4 d.mass (zj d (lipW d 0) 0 rev (∑ i, c i • fr i)) ≤
      C0 * Real.sqrt (srcB d κ (∑ i, c i • fr i)) := by
  unfold SourceBounds
  rw [sp_span_forall fr]
  refine forall_congr' fun c => forall_congr' fun rev => ?_
  constructor
  · intro h
    exact h.1 0 le_rfl
  · intro h
    refine ⟨fun j hj => ?_, fun _ _ j h1 h2 => absurd (h1.trans h2) (by norm_num)⟩
    obtain rfl := Nat.le_zero.1 hj
    exact h

/-- The order-zero source bounds of a measurable state on the span of a fixed frame are
measurable. -/
private theorem sp_order0_meas {α : Type*} [MeasurableSpace α] {D : α → RespData l}
    (hD : Measurable (fun a => (D a).m) ∧ Measurable (fun a => (D a).β) ∧
      Measurable (fun a => (D a).G) ∧ Measurable (fun a => (D a).ν)) (κ C0 : ℝ) {dim : ℕ}
    (fr : Fin dim → Site l → ℂ) :
    Measurable fun a => SourceBounds (D a) κ 0 0 (fun _ => C0) (spanOf fr) := by
  simp only [sp_order0_iff]
  have hcomb : Continuous fun c : Fin dim → ℂ => ∑ i, c i • fr i :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const
  refine sp_forall (fun a => ?_) fun c => ?_
  · simp only [Set.ofPred_forall]
    refine isClosed_iInter fun rev => isClosed_le ?_ ?_
    · exact (sp_sqSum_cont (sp_zj_cont (D a) _ 0 rev hcomb)).sqrt.add
        (sp_wNorm_cont (by norm_num) _ (sp_zj_cont (D a) _ 0 rev hcomb))
    · exact continuous_const.mul (sp_srcB_cont (D a) κ hcomb).sqrt
  · refine Measurable.forall fun rev => measurableSet_setOfPred.1 (measurableSet_le ?_ ?_)
    · have hz := sp_zj_meas hD 0 0 rev (ξ := fun _ => ∑ i, c i • fr i) measurable_const
      exact (sp_sqSum_meas hz).sqrt.add (sp_wNorm_meas 4 (sp_mass_meas hD)
        fun y => (measurable_pi_apply y).comp hz)
    · exact measurable_const.mul (sp_srcB_meas hD (κ := fun _ => κ) measurable_const
        (ξ := fun _ => ∑ i, c i • fr i) measurable_const).sqrt

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

omit [NeZero l] in
/-- The draw of step `k` is measurable for the past at node `k + 1`. -/
private theorem sp_drawAt_meas (k : ℕ) :
    Measurable[gridPast (k + 1)] (fun ω : GridSpace (Site l) n Ωs => drawAt ω k) := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k + 1)
  by_cases h : k < n
  · simp only [drawAt, dite_eq_left h]
    exact Measurable.of_comap_le
      (le_sup_of_le_right (le_iSup₂_of_le (⟨k, h⟩ : Fin n) (Nat.lt_succ_self k) le_rfl))
  · simp only [drawAt, dite_eq_right h]
    exact measurable_const

/-- The frozen run with the history-dependent guard is adapted: the potential at relative index
`m` and its alive event are measurable at node `k₀ + m`. -/
private theorem sp_st (r : Run l n Ωs) (hγ : 0 < r.γ) (hbase : r.BaseOK)
    (hz : Measurable[gridPast r.k₀] r.z₀) (m : ℕ) :
    Measurable[gridPast (r.k₀ + m)] (fun ω => (r.st ω m).2) ∧
      MeasurableSet[gridPast (r.k₀ + m)] {ω | (r.st ω m).1 = true} := by
  classical
  have hguard : ∀ k, MeasurableSet {q : {H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      (Site l → ℝ) | q.2 ∈ respGuardSet' q.1.val r.E r.γ r.gp.q r.gp.J r.gp.Ac r.gp.KV r.gp.K40
        ((l : ℝ) ^ 2) 40 r.g k} := fun k =>
    stopRun_guard_measurable _ _ hγ _ _ _ _ _ _ _ _ k
  have hH : ∀ m, Measurable[gridPast (r.k₀ + m)] fun ω =>
      (⟨r.H0 ω, hbase.2 ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}) := fun m =>
    (hbase.1.mono (gridPast_mono (by omega)) le_rfl).subtype_mk
  induction m with
  | zero => exact ⟨hz, @MeasurableSet.const _ (gridPast (r.k₀ + 0)) (true = true)⟩
  | succ m ih =>
    have hle : gridPast (ι := Site l) (n := n) (Ωs := Ωs) (r.k₀ + m) ≤
        gridPast (r.k₀ + (m + 1)) := gridPast_mono (Nat.le_succ _)
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + (m + 1))
    have hZ : Measurable (fun ω => (r.st ω m).2) := ih.1.mono hle le_rfl
    have hdraw : Measurable (fun ω : GridSpace (Site l) n Ωs => drawAt ω (r.k₀ + m)) :=
      sp_drawAt_meas (r.k₀ + m)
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

/-- The state data of the run at relative index `j` are measurable at node `k₀ + j`. -/
private theorem sp_dat_meas (r : Run l n Ωs) (hγ : 0 < r.γ) (hbase : r.BaseOK)
    (hz : Measurable[gridPast r.k₀] r.z₀) (j : ℕ) :
    Measurable[gridPast (r.k₀ + j)] (fun ω => (r.dat ω j).m) ∧
      Measurable[gridPast (r.k₀ + j)] (fun ω => (r.dat ω j).β) ∧
      Measurable[gridPast (r.k₀ + j)] (fun ω => (r.dat ω j).G) ∧
      Measurable[gridPast (r.k₀ + j)] (fun ω => (r.dat ω j).ν) := by
  obtain ⟨-, hroot, hG⟩ := rootField_smooth' (l := l) r.E r.γ hγ
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + j)
  have hH : Measurable fun ω =>
      (⟨r.H0 ω, hbase.2 ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}) :=
    (hbase.1.mono (gridPast_mono (by omega)) le_rfl).subtype_mk
  have hq : Measurable fun ω => ((⟨r.H0 ω, hbase.2 ω⟩ :
      {H : Matrix (Site l) (Site l) ℂ // RealSym H}), ((r.st ω j).2, r.t j)) :=
    hH.prodMk ((sp_st r hγ hbase hz j).1.prodMk measurable_const)
  have h1 := hG.comp hq
  have h2 := hroot.comp hq
  have h3 : Measurable fun _ : GridSpace (Site l) n Ωs => 1 / r.γ := measurable_const
  have h4 : Measurable fun _ : GridSpace (Site l) n Ωs => remVar r.γ (r.t j) :=
    measurable_const
  exact ⟨h3, h4, h1, h2⟩

end Stop

/-- The pair stop of §9.1.11 is a stopping index of the run. -/
theorem flow_pairStop {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (l : ℕ) [NeZero l] (r : Run l n Ωs) (τ : GridSpace (Site l) n Ωs → ℕ) (Cκ C0 U : ℝ)
    (jmax : ℕ) (hγ : 0 < r.γ) (hbase : r.BaseOK) (hz : Measurable[gridPast r.k₀] r.z₀)
    (hτ : r.IsStop τ) (hj : r.k₀ + jmax ≤ n) :
    r.IsStop (firstBad (pairStopBad r τ Cκ C0 U) jmax) := by
  have hbad : ∀ j, MeasurableSet[gridPast (r.k₀ + j)]
      {ω | pairStopBad r τ Cκ C0 U j ω} := by
    intro j
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + j)
    have hD := sp_dat_meas r hγ hbase hz j
    unfold pairStopBad
    refine measurableSet_setOfPred.2 ((measurableSet_setOfPred.1 (hτ.1 j)).or ?_)
    refine ((Measurable.forall fun x => Measurable.forall fun y => ?_).and
      (Measurable.forall fun x => ?_)).not
    · exact sp_order0_meas hD _ C0 ![Pi.single x 1, Pi.single y 1]
    · exact measurableSet_setOfPred.1 (measurableSet_le (sp_srcB_meas hD (κ := fun _ => _)
        measurable_const (ξ := fun _ => Pi.single x 1) measurable_const) measurable_const)
  refine ⟨fun j => firstBad_measurable (fun k => gridPast k) (fun a b h => gridPast_mono h) _
    jmax r.k₀ hbad j, fun ω => ?_⟩
  have := firstBad_le (pairStopBad r τ Cκ C0 U) jmax ω
  omega

/-! ## Entries of `G'`, the root equation and the Ward bound at a state -/

section Entries

variable {l : ℕ} [NeZero l]

/-- The entry `M_xy` is the pairing `e_x*Me_y`. -/
private theorem sp_entry (M : Matrix (Site l) (Site l) ℂ) (x y : Site l) :
    star (Pi.single x 1 : Site l → ℂ) ⬝ᵥ (M *ᵥ Pi.single y 1) = M x y := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- `‖e_x‖₂² = 1`. -/
private theorem sp_unit_sq (x : Site l) : ∑ a, ‖(Pi.single x 1 : Site l → ℂ) a‖ ^ 2 = 1 := by
  rw [Finset.sum_eq_single x (fun b _ hb => by simp [hb]) (by simp)]
  simp

/-- Off the domain the root field vanishes, so `y > 0` at one site puts the state in the
domain. -/
private theorem sp_dom_of_y {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} {p : (Site l → ℝ) × ℝ}
    (a : Site l) (hy : 0 < (stateData' H0 E γ p).y a) : p ∈ rootDomain' H0 E γ := by
  classical
  by_contra hp
  have h0 : rootField' H0 E γ p = 0 := by unfold rootField'; exact dite_eq_right hp
  have : (stateData' H0 E γ p).y a = 0 := by
    change (rootField' H0 E γ p a).im = 0
    rw [h0]
    simp
  linarith

/-- On the domain, `B_s(e_x) = 𝔪 y_x + κ` (the root equation `ν = diag G`). -/
private theorem sp_srcB_unit {H0 : Matrix (Site l) (Site l) ℂ} {E γ s : ℝ} {Z : Site l → ℝ}
    (hH : RealSym H0) (hγ : 0 < γ) (hp : (Z, s) ∈ rootDomain' H0 E γ) (κ : ℝ) (x : Site l) :
    srcB (stateData' H0 E γ (Z, s)) κ (Pi.single x 1) =
      (stateData' H0 E γ (Z, s)).m * (stateData' H0 E γ (Z, s)).y x + κ := by
  obtain ⟨-, -, -, -, hroot, hG⟩ := commOps_root hH hγ hp
  have hν : (stateData' H0 E γ (Z, s)).ν x = (stateData' H0 E γ (Z, s)).G x x := by
    rw [hG]
    exact hroot.2.1 x
  unfold srcB srcR
  rw [sp_entry, sp_unit_sq, mul_one]
  unfold gPr RespData.y
  rw [Matrix.smul_apply, smul_eq_mul, Complex.im_ofReal_mul, hν]

/-- On the domain, `h²y_xy_y|G'_xy|² ≤ 1` (the Ward identity `R_s(e_y) = h∑_x y_x|G'_xy|²`). -/
private theorem sp_ward_entry {H0 : Matrix (Site l) (Site l) ℂ} {E γ s : ℝ} {Z : Site l → ℝ}
    (hH : RealSym H0) (hγ : 0 < γ) (hp : (Z, s) ∈ rootDomain' H0 E γ) (x y : Site l) :
    (stateData' H0 E γ (Z, s)).h ^ 2 * (stateData' H0 E γ (Z, s)).y x *
      (stateData' H0 E γ (Z, s)).y y * ‖gPr (stateData' H0 E γ (Z, s)) x y‖ ^ 2 ≤ 1 := by
  obtain ⟨-, -, hm, hβ, hroot, -⟩ := commOps_root hH hγ hp
  set d := stateData' H0 E γ (Z, s) with hd
  have hh : 0 < d.h := div_pos hβ hm
  have hy : ∀ a, 0 < d.y a := hroot.2.2
  have hW := (srcR_ward hH hγ hp 0 0 false (Pi.single y 1) 0 le_rfl).1
  rw [← hd] at hW
  set g : Site l → ℝ := fun a => ‖gPr d a y‖ with hg
  have hsq : sqSum (zj d 0 0 false (Pi.single y 1)) = ∑ a, d.h * d.y a * g a ^ 2 := by
    unfold sqSum zj
    refine Finset.sum_congr rfl fun a _ => ?_
    have e : (gj d 0 0 false *ᵥ Pi.single y 1) a = gPr d a y := by
      unfold gj
      simp only [Function.iterate_zero, id, Bool.false_eq_true, ite_false]
      rw [mulVec_single_one]
      rfl
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (mul_nonneg hh.le (hy a).le)]
  have hR : srcR d (Pi.single y 1) ≤ g y := by
    unfold srcR
    rw [sp_entry]
    exact (le_abs_self _).trans (Complex.abs_im_le_norm _)
  have hsum : ∀ a, d.h * d.y a * g a ^ 2 ≤ g y := fun a => by
    have h1 : d.h * d.y a * g a ^ 2 ≤ ∑ b, d.h * d.y b * g b ^ 2 :=
      Finset.single_le_sum (f := fun b => d.h * d.y b * g b ^ 2)
        (fun b _ => mul_nonneg (mul_nonneg hh.le (hy b).le) (sq_nonneg _)) (Finset.mem_univ a)
    rw [← hsq, hW] at h1
    linarith
  have hgy0 : 0 ≤ g y := norm_nonneg _
  have hyy : d.h * d.y y * g y ≤ 1 := by
    rcases hgy0.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]
      exact zero_le_one
    · have := hsum y
      by_contra hc
      push Not at hc
      nlinarith
  have hxy := hsum x
  have hwy : 0 ≤ d.h * d.y y := mul_nonneg hh.le (hy y).le
  calc d.h ^ 2 * d.y x * d.y y * g x ^ 2 = (d.h * d.y x * g x ^ 2) * (d.h * d.y y) := by ring
    _ ≤ g y * (d.h * d.y y) := mul_le_mul_of_nonneg_right hxy hwy
    _ = d.h * d.y y * g y := by ring
    _ ≤ 1 := hyy

/-- On the domain with `1/y ≤ K'` at every site, `|G'_xy| ≤ K'/h`. -/
private theorem sp_start_entry {H0 : Matrix (Site l) (Site l) ℂ} {E γ s : ℝ} {Z : Site l → ℝ}
    (hH : RealSym H0) (hγ : 0 < γ) (hp : (Z, s) ∈ rootDomain' H0 E γ) (K' : ℝ)
    (hK : ∀ a, 1 / (stateData' H0 E γ (Z, s)).y a ≤ K') (x y : Site l) :
    ‖gPr (stateData' H0 E γ (Z, s)) x y‖ ≤ K' / (stateData' H0 E γ (Z, s)).h := by
  obtain ⟨-, -, hm, hβ, hroot, -⟩ := commOps_root hH hγ hp
  set d := stateData' H0 E γ (Z, s) with hd
  have hh : 0 < d.h := div_pos hβ hm
  have hy : ∀ a, 0 < d.y a := hroot.2.2
  have hW := sp_ward_entry hH hγ hp x y
  rw [← hd] at hW
  have hKx : 1 ≤ K' * d.y x := by
    have := hK x
    rw [div_le_iff₀ (hy x)] at this
    linarith
  have hKy : 1 ≤ K' * d.y y := by
    have := hK y
    rw [div_le_iff₀ (hy y)] at this
    linarith
  have hK0 : 0 ≤ K' := (one_div_pos.2 (hy x)).le.trans (hK x)
  set g := ‖gPr d x y‖
  have hg0 : 0 ≤ g := norm_nonneg _
  have h1 : (d.h * g) ^ 2 ≤ K' ^ 2 := by
    have h2 : 1 ≤ (K' * d.y x) * (K' * d.y y) := one_le_mul_of_one_le_of_one_le hKx hKy
    have h3 : 0 ≤ (d.h * g) ^ 2 := sq_nonneg _
    calc (d.h * g) ^ 2 ≤ (d.h * g) ^ 2 * ((K' * d.y x) * (K' * d.y y)) :=
          le_mul_of_one_le_right h3 h2
      _ = K' ^ 2 * (d.h ^ 2 * d.y x * d.y y * g ^ 2) := by ring
      _ ≤ K' ^ 2 * 1 := mul_le_mul_of_nonneg_left hW (sq_nonneg _)
      _ = K' ^ 2 := mul_one _
  have h4 : d.h * g ≤ K' := (pow_le_pow_iff_left₀ (mul_nonneg hh.le hg0) hK0 two_ne_zero).1 h1
  rw [le_div_iff₀ hh]
  linarith

end Entries

/-! ## Row P: the arithmetic of the envelope of the site pairs -/

section RowP

/-- `fieldEnv` increases in the elapsed time. -/
private theorem sp_fieldEnv_mono {C εi i Cs p m t t' : ℝ} (hCs : 0 ≤ Cs) (hp : 0 ≤ p)
    (hm : 0 < m) (htt : t ≤ t') : fieldEnv C εi i Cs p m t ≤ fieldEnv C εi i Cs p m t' := by
  unfold fieldEnv
  refine Real.exp_le_exp.2 (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hCs))
  · exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) hp) hm.le)
  · exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

/-- Row P of §9.1.11: at `S ≥ i` and a prefix length `n ≤ 1 + S − i`, with
`U = 𝔪·fieldEnv(n) + e^{C_κ(1+i)}`, the start bound `K'e^{i}/γ²`, twice the drift `C_AU√γ n`, the
threshold `U√(8(C_A+1)(D+4)γnp)` and the grid error `1/N_g ≤ γ` stay below the right side of
(9.13). -/
private theorem sp_rowP {γ i p s C Cse εi Cκ CA D K Ng U : ℝ} {nn : ℕ} (hγ : 0 < γ)
    (hγ1 : γ ≤ 1) (hi : 0 ≤ i) (hp : 1 ≤ p) (hs : i ≤ s) (hn1 : 1 ≤ (nn : ℝ))
    (hn : (nn : ℝ) ≤ 1 + s - i) (hC : 0 ≤ C) (hCse : 0 ≤ Cse) (hεi : 0 ≤ εi) (hCκ : 0 ≤ Cκ)
    (hCA : 0 ≤ CA) (hD : 0 ≤ D) (hK : 1 ≤ K) (hNg : 1 / Ng ≤ γ)
    (hU : U = 1 / γ * fieldEnv C εi i Cse p (1 / γ) nn + Real.exp (Cκ * (1 + i))) :
    K * Real.exp (εi * i) * Real.exp i / γ ^ 2 + 2 * (CA * U * Real.sqrt γ * nn +
      U * Real.sqrt (8 * (CA + 1) * (D + 4) * γ * nn * p) + 1 / Ng) ≤
    pairEnv (Real.log K + εi + CA + Real.sqrt (8 * (CA + 1) * (D + 4)) +
      (C * (1 + εi) + 2 * Cse) + Cκ + 9) i (1 / γ) s p := by
  set m : ℝ := 1 / γ with hm
  have hm0 : 0 < m := one_div_pos.2 hγ
  have hm1 : 1 ≤ m := by rw [hm, le_div_iff₀ hγ]; linarith
  have hlogm : 0 ≤ Real.log m := Real.log_nonneg hm1
  have hsm0 : 0 < Real.sqrt m := Real.sqrt_pos.2 hm0
  have hsg : Real.sqrt γ = 1 / Real.sqrt m := by
    rw [eq_div_iff hsm0.ne', ← Real.sqrt_mul hγ.le, hm, mul_one_div_cancel hγ.ne',
      Real.sqrt_one]
  set X : ℝ := 1 + s - i with hX
  have hX1 : 1 ≤ X := by rw [hX]; linarith
  set Y : ℝ := 1 + i + Real.log m + Real.sqrt (X * p / m) + X / Real.sqrt m with hY
  have hsq0 : 0 ≤ Real.sqrt (X * p / m) := Real.sqrt_nonneg _
  have hXm0 : 0 ≤ X / Real.sqrt m := div_nonneg (by linarith) hsm0.le
  have hY1 : 1 ≤ Y := by rw [hY]; linarith
  have hY0 : 0 ≤ Y := by linarith
  have hYi : 1 + i ≤ Y := by rw [hY]; linarith
  have hYl : Real.log m ≤ Y := by rw [hY]; linarith
  have hYs : Real.sqrt (X * p / m) + X / Real.sqrt m ≤ Y := by rw [hY]; linarith
  have hYX : X / Real.sqrt m ≤ Y := by linarith
  have hYsq : X * p / m ≤ Y ^ 2 := by
    have h1 := pow_le_pow_left₀ hsq0 (show Real.sqrt (X * p / m) ≤ Y by linarith) 2
    rwa [Real.sq_sqrt (by positivity)] at h1
  set a : ℝ := C * (1 + εi) + 2 * Cse with ha
  have ha0 : 0 ≤ a := by positivity
  set K2 : ℝ := Real.sqrt (8 * (CA + 1) * (D + 4)) with hK2
  have hK20 : 0 ≤ K2 := Real.sqrt_nonneg _
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK
  set c : ℝ := Real.log K + εi + CA + K2 + a + Cκ + 6 with hc
  have hcY : 0 ≤ c * Y := mul_nonneg (by positivity) hY0
  -- the envelope at the prefix
  have hF : fieldEnv C εi i Cse p m nn ≤ Real.exp (a * Y) := by
    unfold fieldEnv
    refine Real.exp_le_exp.2 ?_
    have hnX : 1 + (nn : ℝ) ≤ 2 * X := by linarith
    have a1 : Real.sqrt ((1 + nn) * p / m) ≤ 2 * Real.sqrt (X * p / m) := by
      refine (Real.sqrt_le_left (by positivity)).2 ?_
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have : (1 + (nn : ℝ)) * p ≤ 4 * (X * p) := by
        have h := mul_le_mul_of_nonneg_right (show 1 + (nn : ℝ) ≤ 4 * X by linarith)
          (show (0 : ℝ) ≤ p by linarith)
        linarith
      calc (1 + (nn : ℝ)) * p / m ≤ 4 * (X * p) / m := div_le_div_of_nonneg_right this hm0.le
        _ = 2 ^ 2 * (X * p / m) := by ring
    have a2 : (1 + (nn : ℝ)) / Real.sqrt m ≤ 2 * (X / Real.sqrt m) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hnX hsm0.le
    have a3 : C * (1 + εi * i) ≤ C * (1 + εi) * Y := by
      have h1 : εi * i ≤ εi * Y := mul_le_mul_of_nonneg_left (by linarith) hεi
      have h2 : 1 + εi * i ≤ (1 + εi) * Y := by linarith
      calc C * (1 + εi * i) ≤ C * ((1 + εi) * Y) := mul_le_mul_of_nonneg_left h2 hC
        _ = C * (1 + εi) * Y := by ring
    have a4 : Cse * (Real.sqrt ((1 + nn) * p / m) + (1 + nn) / Real.sqrt m) ≤ 2 * Cse * Y := by
      calc Cse * (Real.sqrt ((1 + nn) * p / m) + (1 + nn) / Real.sqrt m) ≤
          Cse * (2 * (Real.sqrt (X * p / m) + X / Real.sqrt m)) :=
            mul_le_mul_of_nonneg_left (by linarith) hCse
        _ ≤ Cse * (2 * Y) := mul_le_mul_of_nonneg_left (by linarith) hCse
        _ = 2 * Cse * Y := by ring
    rw [ha]
    linarith
  -- the bound `U ≤ e^{uY}`
  have he1 : 2 ≤ Real.exp Y := by
    have := Real.add_one_le_exp Y
    linarith
  have hmY : m ≤ Real.exp Y := by
    rw [← Real.exp_log hm0]
    exact Real.exp_le_exp.2 hYl
  set u : ℝ := a + Cκ + 2 with hu
  have hUu : U ≤ Real.exp (u * Y) := by
    have b1 : m * fieldEnv C εi i Cse p m nn ≤ Real.exp ((1 + a + Cκ) * Y) := by
      calc m * fieldEnv C εi i Cse p m nn ≤ Real.exp Y * Real.exp (a * Y) :=
            mul_le_mul hmY hF (Real.exp_pos _).le (Real.exp_pos _).le
        _ = Real.exp ((1 + a) * Y) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp ((1 + a + Cκ) * Y) := Real.exp_le_exp.2 (by
            have := mul_nonneg hCκ hY0
            linarith)
    have b2 : Real.exp (Cκ * (1 + i)) ≤ Real.exp ((1 + a + Cκ) * Y) := by
      refine Real.exp_le_exp.2 ?_
      have h1 := mul_le_mul_of_nonneg_left hYi hCκ
      have h2 := mul_nonneg (show (0 : ℝ) ≤ 1 + a by linarith) hY0
      linarith
    have b3 : Real.exp (u * Y) = Real.exp Y * Real.exp ((1 + a + Cκ) * Y) := by
      rw [← Real.exp_add, hu]; ring_nf
    have b4 := mul_le_mul_of_nonneg_right he1 (Real.exp_pos ((1 + a + Cκ) * Y)).le
    rw [hU, b3]
    linarith
  have hU0 : 0 ≤ U := by
    rw [hU]
    have : 0 ≤ fieldEnv C εi i Cse p (1 / γ) nn := by unfold fieldEnv; positivity
    positivity
  -- the pieces
  have hT0 : K * Real.exp (εi * i) * Real.exp i / γ ^ 2 ≤ Real.exp (c * Y) := by
    have e : K * Real.exp (εi * i) * Real.exp i / γ ^ 2 =
        Real.exp (Real.log K + εi * i + i + 2 * Real.log m) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log (by linarith),
        show 2 * Real.log m = Real.log m + Real.log m by ring, Real.exp_add, Real.exp_log hm0, hm]
      field_simp
    rw [e]
    refine Real.exp_le_exp.2 ?_
    have h1 : Real.log K ≤ Real.log K * Y := le_mul_of_one_le_right hlogK hY1
    have h2 : εi * i ≤ εi * Y := mul_le_mul_of_nonneg_left (by linarith) hεi
    have h3 : 0 ≤ (CA + K2 + a + Cκ + 3) * Y := mul_nonneg (by positivity) hY0
    rw [hc]
    linarith
  have hD1 : CA * U * Real.sqrt γ * nn ≤ Real.exp (c * Y) := by
    have h1 : Real.sqrt γ * nn ≤ Y := by
      rw [hsg, one_div_mul_eq_div]
      exact (div_le_div_of_nonneg_right (by linarith) hsm0.le).trans hYX
    have h2 : CA ≤ Real.exp (CA * Y) := by
      have := Real.add_one_le_exp (CA * Y)
      have := le_mul_of_one_le_right hCA hY1
      linarith
    have h3 : Y ≤ Real.exp Y := by
      have := Real.add_one_le_exp Y
      linarith
    have h4 : 0 ≤ Real.sqrt γ * nn := by positivity
    calc CA * U * Real.sqrt γ * nn = CA * U * (Real.sqrt γ * nn) := by ring
      _ ≤ Real.exp (CA * Y) * Real.exp (u * Y) * Real.exp Y :=
          mul_le_mul (mul_le_mul h2 hUu hU0 (Real.exp_pos _).le) (h1.trans h3) h4
            (by positivity)
      _ = Real.exp ((CA + u + 1) * Y) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (c * Y) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
          (by rw [hc, hu]; linarith) hY0)
  have hL1 : U * Real.sqrt (8 * (CA + 1) * (D + 4) * γ * nn * p) ≤ Real.exp (c * Y) := by
    have h1 : Real.sqrt (8 * (CA + 1) * (D + 4) * γ * nn * p) ≤ K2 * Y := by
      refine (Real.sqrt_le_left (by positivity)).2 ?_
      have hK2sq : K2 ^ 2 = 8 * (CA + 1) * (D + 4) := Real.sq_sqrt (by positivity)
      have hgm : γ * nn * p ≤ X * p / m := by
        have e : X * p / m = X * p * γ := by rw [hm]; field_simp
        rw [e]
        have h := mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ X - nn by linarith)
          (show (0 : ℝ) ≤ p by linarith)) hγ.le
        linarith
      calc 8 * (CA + 1) * (D + 4) * γ * nn * p = K2 ^ 2 * (γ * nn * p) := by rw [hK2sq]; ring
        _ ≤ K2 ^ 2 * Y ^ 2 := mul_le_mul_of_nonneg_left (hgm.trans hYsq) (sq_nonneg _)
        _ = (K2 * Y) ^ 2 := by ring
    have h2 : K2 * Y ≤ Real.exp (K2 * Y) := by
      have := Real.add_one_le_exp (K2 * Y)
      linarith
    calc U * Real.sqrt (8 * (CA + 1) * (D + 4) * γ * nn * p) ≤
        Real.exp (u * Y) * Real.exp (K2 * Y) :=
          mul_le_mul hUu (h1.trans h2) (Real.sqrt_nonneg _) (Real.exp_pos _).le
      _ = Real.exp ((u + K2) * Y) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (c * Y) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
          (by rw [hc, hu]; linarith) hY0)
  have hG : 1 / Ng ≤ Real.exp (c * Y) := hNg.trans (hγ1.trans (Real.one_le_exp hcY))
  -- the sum
  have h7 : 7 ≤ Real.exp (3 * Y) := by
    have h1 := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 3 by norm_num)
    have h2 : Real.exp 3 ≤ Real.exp (3 * Y) := Real.exp_le_exp.2 (by linarith)
    linarith
  have hfin : pairEnv (Real.log K + εi + CA + K2 + a + Cκ + 9) i m s p =
      Real.exp (3 * Y) * Real.exp (c * Y) := by
    unfold pairEnv
    rw [← Real.exp_add]
    congr 1
    rw [hc, hY]
    ring
  rw [hfin]
  have h8 := mul_le_mul_of_nonneg_right h7 (Real.exp_pos (c * Y)).le
  linarith

/-- The count of §9.1.11 for `V ≥ 4`: the envelope at `V^{−D−1}` and `4MV²` oscillation tests of
probability at most `2e^{−(D+4)(1 + log V)}` each, `M ≤ 2 + log V`, give at most `V^{−D}`. -/
private theorem sp_count (V D : ℝ) (M : ℕ) (hV : 4 ≤ V) (hD : 0 < D)
    (hM : (M : ℝ) ≤ 2 + Real.log V) :
    V ^ (-(D + 1)) + (M * V * V * 2) * (2 * Real.exp (-((D + 4) * (1 + Real.log V)))) ≤
      V ^ (-D) := by
  have hV0 : 0 < V := by linarith
  set L := Real.log V with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have hLV : L ≤ V - 1 := Real.log_le_sub_one_of_pos hV0
  set x : ℝ := V ^ (-D) with hx
  have hx0 : 0 < x := Real.rpow_pos_of_pos hV0 _
  set w : ℝ := Real.exp (-L) with hw
  have hwV : w * V = 1 := by
    rw [hw, Real.exp_neg, hL, Real.exp_log hV0, inv_mul_cancel₀ hV0.ne']
  have hw0 : 0 < w := Real.exp_pos _
  have e1 : V ^ (-(D + 1)) = x * w := by
    rw [hx, Real.rpow_def_of_pos hV0, Real.rpow_def_of_pos hV0, hw, ← Real.exp_add, hL]
    ring_nf
  have he4 : Real.exp (-(D + 4)) ≤ 1 / 5 := by
    have h1 := Real.add_one_le_exp 4
    have h2 : Real.exp (-(D + 4)) ≤ Real.exp (-4) := Real.exp_le_exp.2 (by linarith)
    rw [Real.exp_neg 4] at h2
    have h3 : (Real.exp 4)⁻¹ ≤ 1 / 5 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have e2 : Real.exp (-((D + 4) * (1 + L))) = x * w ^ 4 * Real.exp (-(D + 4)) := by
    rw [hx, Real.rpow_def_of_pos hV0, hw, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add,
      hL]
    congr 1
    push_cast
    ring
  have hVw : V * V * w ^ 4 = w ^ 2 := by
    calc V * V * w ^ 4 = (w * V) ^ 2 * w ^ 2 := by ring
      _ = w ^ 2 := by rw [hwV]; ring
  have e3 : ((M : ℝ) * V * V * 2) * (2 * (x * w ^ 4 * Real.exp (-(D + 4)))) =
      x * (4 * (Real.exp (-(D + 4)) * ((M : ℝ) * w ^ 2))) := by
    linear_combination (4 * (M : ℝ) * x * Real.exp (-(D + 4))) * hVw
  have hw4 : w ≤ 1 / 4 := by
    have := mul_le_mul_of_nonneg_left hV hw0.le
    linarith
  have hMw : (M : ℝ) * w ^ 2 ≤ 5 / 16 := by
    have h1 : (M : ℝ) ≤ 1 + V := by linarith
    have h2 : (M : ℝ) * w ^ 2 ≤ (1 + V) * w ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg w)
    have h3 : (1 + V) * w ^ 2 = w ^ 2 + w := by
      calc (1 + V) * w ^ 2 = w ^ 2 + (w * V) * w := by ring
        _ = w ^ 2 + w := by rw [hwV, one_mul]
    have h4 : w ^ 2 ≤ (1 / 4) ^ 2 := pow_le_pow_left₀ hw0.le hw4 2
    linarith
  have h5 : Real.exp (-(D + 4)) * ((M : ℝ) * w ^ 2) ≤ 1 / 5 * (5 / 16) :=
    mul_le_mul he4 hMw (by positivity) (by norm_num)
  rw [e1, e2, e3, ← mul_add]
  have h6 : w + 4 * (Real.exp (-(D + 4)) * ((M : ℝ) * w ^ 2)) ≤ 1 := by linarith
  calc x * (w + 4 * (Real.exp (-(D + 4)) * ((M : ℝ) * w ^ 2))) ≤ x * 1 :=
        mul_le_mul_of_nonneg_left h6 hx0.le
    _ = x := mul_one x

/-- The exponent of one oscillation test of §9.1.11 on a prefix of length `n ≥ 1`, with drift
constant `C_AU`, bracket constant `C_AU²`, `U ≥ 1`, `1/N_g ≤ γ` and the threshold
`λ = U√(8(C_A+1)(D+4)γnp)`, is at least `(D + 4)p`. -/
private theorem sp_testExp {γ CA U D p Ng nn : ℝ} (hγ : 0 < γ) (hCA : 0 ≤ CA) (hU : 1 ≤ U)
    (hD : 0 < D) (hp : 1 ≤ p) (hn : 1 ≤ nn) (hNg : 1 / Ng ≤ γ) (hNg0 : 0 < Ng) :
    -((U * Real.sqrt (8 * (CA + 1) * (D + 4) * γ * nn * p)) ^ 2) /
      (4 * (CA * U ^ 2 * γ * (nn + 1) + 1 / Ng)) ≤ -((D + 4) * p) := by
  set Q : ℝ := U ^ 2 * γ with hQ
  have hU2 : 1 ≤ U ^ 2 := one_le_pow₀ hU
  have hQ0 : 0 ≤ Q := by positivity
  have hQ1 : γ ≤ Q := by
    have := mul_le_mul_of_nonneg_right hU2 hγ.le
    rw [hQ]
    linarith
  have hden0 : 0 < 4 * (CA * U ^ 2 * γ * (nn + 1) + 1 / Ng) := by
    have := one_div_pos.2 hNg0
    positivity
  have hden : 4 * (CA * U ^ 2 * γ * (nn + 1) + 1 / Ng) ≤ 8 * (CA + 1) * nn * Q := by
    have h1 : CA * U ^ 2 * γ * (nn + 1) = CA * Q * (nn + 1) := by rw [hQ]; ring
    have h2 : CA * Q * (nn + 1) ≤ CA * Q * (2 * nn) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hCA hQ0)
    have h3 : Q * 1 ≤ Q * (2 * nn) := mul_le_mul_of_nonneg_left (by linarith) hQ0
    rw [h1]
    linarith
  have hlam2 : (U * Real.sqrt (8 * (CA + 1) * (D + 4) * γ * nn * p)) ^ 2 =
      8 * (CA + 1) * nn * Q * ((D + 4) * p) := by
    rw [mul_pow, Real.sq_sqrt (by positivity), hQ]
    ring
  rw [neg_div, neg_le_neg_iff, le_div_iff₀ hden0, hlam2]
  have hDp : 0 ≤ (D + 4) * p := by positivity
  calc (D + 4) * p * (4 * (CA * U ^ 2 * γ * (nn + 1) + 1 / Ng)) ≤
      (D + 4) * p * (8 * (CA + 1) * nn * Q) := mul_le_mul_of_nonneg_left hden hDp
    _ = 8 * (CA + 1) * nn * Q * ((D + 4) * p) := by ring

end RowP

/-! ## Run tools of the closing step -/

section Close

variable {l : ℕ} [NeZero l]

/-- Grid times are nonnegative. -/
private theorem sp_time_nonneg {n : ℕ} (g : GridNodes n) (k : ℕ) : 0 ≤ gridTime g k := by
  unfold gridTime
  rw [← g.time_zero]
  exact g.strictMono.monotone (Fin.zero_le _)

/-- Grid times are monotone in the node index. -/
private theorem sp_time_mono {n : ℕ} (g : GridNodes n) {a b : ℕ} (h : a ≤ b) :
    gridTime g a ≤ gridTime g b := by
  unfold gridTime
  exact g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n h))

/-- Grid times are at most the final time. -/
private theorem sp_time_le {n : ℕ} (g : GridNodes n) (k : ℕ) : gridTime g k ≤ gridTime g n := by
  unfold gridTime
  exact g.strictMono.monotone (Fin.mk_le_mk.2 (by omega))

/-- `pVol l ≥ 1`. -/
private theorem sp_pVol_ge (l : ℕ) [NeZero l] : 1 ≤ pVol l := by
  have hl : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
  have : 0 ≤ Real.log ((l : ℝ) ^ 2) := Real.log_nonneg (by nlinarith)
  unfold pVol
  linarith

/-- Before the first violation, no violation has occurred. -/
private theorem sp_lt_firstBad {Ω : Type*} (bad : ℕ → Ω → Prop) (jmax : ℕ) (ω : Ω) (j : ℕ)
    (h : j < firstBad bad jmax ω) : j < jmax ∧ ¬ bad j ω := by
  have hle := firstBad_le bad jmax ω
  refine ⟨by omega, fun hb => ?_⟩
  have := (firstBad_le_iff bad jmax ω j).2 (Or.inr ⟨j, le_rfl, by omega, hb⟩)
  omega

/-- With no violation before `j ≤ j_max`, the first violation is at least `j`. -/
private theorem sp_le_firstBad {Ω : Type*} (bad : ℕ → Ω → Prop) (jmax : ℕ) (ω : Ω) (j : ℕ)
    (hj : j ≤ jmax) (h : ∀ j' < j, ¬ bad j' ω) : j ≤ firstBad bad jmax ω := by
  by_contra hc
  push Not at hc
  rcases (firstBad_le_iff bad jmax ω _).1 le_rfl with h1 | ⟨i, hi, -, hb⟩
  · omega
  · exact h i (by omega) hb

/-- The regularizer is positive. -/
private theorem sp_kappa_pos (Cκ sr s : ℝ) : 0 < kappaReg Cκ sr s := by
  unfold kappaReg
  positivity

/-- On the domain every mass `c_a = h y_a²` is positive. -/
private theorem sp_mass_pos {H0 : Matrix (Site l) (Site l) ℂ} {E γ s : ℝ} {Z : Site l → ℝ}
    (hH : RealSym H0) (hγ : 0 < γ) (hp : (Z, s) ∈ rootDomain' H0 E γ) :
    ∀ a, 0 < (stateData' H0 E γ (Z, s)).mass a := by
  obtain ⟨-, -, hm, hβ, hν, -⟩ := commOps_root hH hγ hp
  have hh : 0 < (stateData' H0 E γ (Z, s)).h := div_pos hβ hm
  exact fun a => mul_pos hh (pow_pos (hν.2.2 a) 2)

omit [NeZero l] in
/-- The zero coordinate is 1-Lipschitz. -/
private theorem sp_lip_zero : IsLip (0 : Site l → ℝ) := fun x y => by simp

/-- The order-zero source bound with constant `C₀` gives `F₀/B² ≤ C₀⁴` (§9.1.11). -/
private theorem sp_normF_le (d : RespData l) (κ C0 : ℝ) (φ : Site l → ℝ)
    (V : Submodule ℂ (Site l → ℂ)) (h : SourceBounds d κ φ 0 (fun _ => C0) V)
    (hc : ∀ a, 0 ≤ d.mass a) (ξ : Site l → ℂ) (hξ : ξ ∈ V) (hB : 0 < srcB d κ ξ) (rev : Bool) :
    normF d κ φ 0 rev ξ ≤ C0 ^ 4 := by
  have h0 := (h ξ hξ rev).1 0 le_rfl
  have hW : 0 ≤ wNorm 4 d.mass (zj d (lipW d φ) 0 rev ξ) :=
    Real.rpow_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (hc a) _)
      (by positivity)) _
  have hW' : wNorm 4 d.mass (zj d (lipW d φ) 0 rev ξ) ≤ C0 * Real.sqrt (srcB d κ ξ) := by
    have := Real.sqrt_nonneg (sqSum (zj d (lipW d φ) 0 rev ξ))
    linarith
  have h4 := pow_le_pow_left₀ hW hW' 4
  have e : (C0 * Real.sqrt (srcB d κ ξ)) ^ 4 = C0 ^ 4 * srcB d κ ξ ^ 2 := by
    rw [mul_pow, show Real.sqrt (srcB d κ ξ) ^ 4 = (Real.sqrt (srcB d κ ξ) ^ 2) ^ 2 by ring,
      Real.sq_sqrt hB.le]
  unfold normF
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- The bracket rate is nonnegative for `γ ≥ 0`. -/
private theorem sp_bracket_nonneg (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ)
    (Φ : RespData l → ℝ) (Z : Site l → ℝ) (s : ℝ) (hγ : 0 ≤ γ) : 0 ≤ bracketAt H0 E γ Φ Z s := by
  unfold bracketAt remVar
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

omit [NeZero l] in
/-- The real part is at most the modulus. -/
private theorem sp_re_le (a b : ℝ) : |a| ≤ ‖(a : ℂ) + (b : ℂ) * Complex.I‖ := by
  have := Complex.abs_re_le_norm ((a : ℂ) + (b : ℂ) * Complex.I)
  simpa using this

omit [NeZero l] in
/-- The imaginary part is at most the modulus. -/
private theorem sp_im_le (a b : ℝ) : |b| ≤ ‖(a : ℂ) + (b : ℂ) * Complex.I‖ := by
  have := Complex.abs_im_le_norm ((a : ℂ) + (b : ℂ) * Complex.I)
  simpa using this

omit [NeZero l] in
/-- The union bound over a finite family with a common conditional bound `c`. -/
private theorem sp_union {Ω X : Type*} [MeasurableSpace Ω] [Fintype X] (μ : Measure Ω)
    (S : X → Set Ω) (B : Set Ω) (c : ℝ) (h : ∀ x, μ (S x) ≤ ENNReal.ofReal c * μ B) :
    μ (⋃ x, S x) ≤ ENNReal.ofReal (Fintype.card X * c) * μ B := by
  refine (measure_iUnion_fintype_le μ S).trans ((Finset.sum_le_sum fun x _ => h x).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

end Close

/-- The localized form of (9.13), for `ε_i ≥ 0`, localized by the order-zero
sources of the pair spaces `span{e_x, e_y}` restarted at `i` (§9.1.11), with a start state of
positive `y` on `A`: at every alive node `≤ τ` before which these sources hold with constant `C₀`,
and at all site pairs,
`|G'_{xy}(s)| ≤ exp[C_{*,D}(1 + i + log 𝔪 + √((1+s−i)p/𝔪) + (1+s−i)/√𝔪)]`. -/
theorem flow_sitePairsLoc (gp : GuardPar)
    (hgp : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac)
    (εi Kf Cκ C0 D aH : ℝ) (hεi : 0 ≤ εi) (hCκ : 0 < Cκ) (hC0 : 0 < C0) (hD : 0 < D) :
    ∀ κm κp : ℝ, 0 < κm → κm ≤ κp → ∀ (sc : Schedule) (δ Amin : ℝ), sc.Valid δ Amin →
    3 ≤ sc.k → ∃ Cs : ℝ, 0 < Cs ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
      ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs) (Ng i : ℝ)
      (Gs : ℕ → Spatial.CellGrid l) (τ : GridSpace (Site l) n Ωs → ℕ)
      (A : Set (GridSpace (Site l) n Ωs)),
      GridSizes l r.γ r.g Ng r.x N0 AF D → |r.E| ≤ 4 → r.gp = gp → r.BaseOK →
      (∀ ω, BaseMat (r.H0 ω) aH ((l : ℝ) ^ 2)) → r.t 0 = i → 0 ≤ i → gridTime r.g n ≤ pVol l →
      Measurable[gridPast r.k₀] r.z₀ → MeasurableSet[gridPast r.k₀] A → r.IsStop τ →
      r.AliveBefore τ →
      (∀ ω ∈ A, ∀ a, ‖(r.dat ω 0).ν a‖ + 1 / (r.dat ω 0).y a ≤ Kf * Real.exp (εi * i)) →
      (∀ ω ∈ A, ∀ a, 0 < (r.dat ω 0).y a) →
      (∀ ω j, j < τ ω → (Gs j).Comparable κm κp (ellOf (r.dat ω j)) ∧
        MatrixBounds sc (r.dat ω j) (r.t j) (Gs j)) →
      CondFail l (gridMeasure P) A {ω | ∃ j ≤ τ ω, (r.st ω j).1 = true ∧
        (∀ j' < j, ∀ x y : Site l, SourceBounds (r.dat ω j') (kappaReg Cκ i (r.t j')) 0 0
          (fun _ => C0) (spanOf ![Pi.single x 1, Pi.single y 1])) ∧
        ∃ x y, pairEnv Cs i (1 / r.γ) (r.t j) (pVol l) < ‖gPr (r.dat ω j) x y‖} D := by
  intro κm κp hκm hκp sc δ Amin hv hk
  have _hC0 : 0 < C0 := hC0
  have hq0 : 0 ≤ gp.q := hgp.1.le
  have hq1 : gp.q < 1 := hgp.2.1
  -- (9.4) at `D + 1` and its caps
  obtain ⟨Cenv, Csenv, hCenv, hCsenv, HENV⟩ :=
    flow_fieldEnvelope gp hgp εi (max Kf 1) hεi (le_max_right _ _) (D + 1) (by linarith)
  obtain ⟨cE, hcE, aE0, aE2, CE, HCE⟩ := derivCaps_state' gp.q ⟨hq0, hq1⟩ aH
  obtain ⟨AF1, HAF1⟩ := flow_derivCap gp aH cE aE0 aE2 CE hcE
  -- (9.16) at `j = 0` for `G'_{xy}`, with `N₀/B ≤ 1` and `F₀/B² ≤ C₀⁴`
  obtain ⟨CA, hCA, HA⟩ := flow_Adrift gp 0 (fun _ => 1) (fun _ => C0 ^ 4) sc δ Amin κm κp hv hq0
    hq1 hκm hκp (by omega)
  -- the caps of the pairings and the oscillation test
  obtain ⟨cP, hcP, aP0, aP2, CP, HCP⟩ := derivCaps_srcR' gp.q ⟨hq0, hq1⟩ aH
  obtain ⟨AF2, HAF2⟩ := flow_derivCap gp aH cP aP0 aP2 CP hcP
  obtain ⟨AF3, HAF3⟩ := flow_srcOsc D hD
  set K : ℝ := max Kf 1 with hKdef
  have hK1 : 1 ≤ K := le_max_right _ _
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK1
  refine ⟨Real.log K + εi + CA + Real.sqrt (8 * (CA + 1) * (D + 4)) +
    (Cenv * (1 + εi) + 2 * Csenv) + Cκ + 9, by positivity,
    max (max AF1 AF2) (max AF3 (max (D - 1) 0)), ?_⟩
  intro AF hAF
  have hAF1 : AF1 ≤ AF := (le_max_left _ _).trans ((le_max_left _ _).trans hAF)
  have hAF2 : AF2 ≤ AF := (le_max_right _ _).trans ((le_max_left _ _).trans hAF)
  have hAF3 : AF3 ≤ AF := (le_max_left _ _).trans ((le_max_right _ _).trans hAF)
  have hAFD : D - 1 ≤ AF :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hAF))
  have hAF0 : 0 ≤ AF :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hAF))
  obtain ⟨N1, HN1⟩ := HAF1 AF hAF1
  obtain ⟨N2, HN2⟩ := HAF2 AF hAF2
  obtain ⟨N3, HN3⟩ := HAF3 AF hAF3
  obtain ⟨N4, HN4⟩ := HENV AF hAF0
  refine ⟨max (max N1 N2) (max N3 N4), ?_⟩
  intro l _ n Ωs _ P _ r Ng i Gs τ A hsz hE hgp hbase hBM ht0 hi0 hTp hz hA hτ halive henv0 hy0
    hnode
  obtain ⟨hγ0, hγ1, hγV, hN0, hlV, hmesh, hx1, htr, hx2⟩ := hsz
  have hsz' : ∀ N, N ≤ max (max N1 N2) (max N3 N4) → GridSizes l r.γ r.g Ng r.x N AF D :=
    fun N hN => ⟨hγ0, hγ1, hγV, hN.trans hN0, hlV, hmesh, hx1, htr, hx2⟩
  have hl1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l))
  -- the caps of the root field (`flow_fieldEnvelope` inputs)
  have hcapE : ∀ a, (r.DerivCap Ng AF fun H s Z => Real.log (rootField' H r.E r.γ (Z, s) a).im) ∧
      (r.DerivCap Ng AF fun H s Z => (rootField' H r.E r.γ (Z, s) a).re) ∧
      (r.DerivCap Ng AF fun H s Z => (rootField' H r.E r.γ (Z, s) a).im) := fun a => by
    have hc := fun H0 s Z (hB : BaseMat H0 aH ((l : ℝ) ^ 2)) (hs0 : 0 ≤ s) (hsp : s ≤ pVol l)
        (hcap : CappedPt H0 r.E r.γ gp.q ((l : ℝ) ^ 2) Z s) =>
      HCE l H0 r.E r.γ ((l : ℝ) ^ 2) s Z hB hE hγ0 hγ1 hl1 hγV le_rfl hs0 hsp hcap a a
    have hs1 := hsz' N1 ((le_max_left _ _).trans (le_max_left _ _))
    exact ⟨HN1 l n Ωs r Ng D _ hs1 hgp hBM hTp fun H0 s Z hB hs0 hsp hcap =>
        (hc H0 s Z hB hs0 hsp hcap).1,
      HN1 l n Ωs r Ng D _ hs1 hgp hBM hTp fun H0 s Z hB hs0 hsp hcap =>
        (hc H0 s Z hB hs0 hsp hcap).2.1,
      HN1 l n Ωs r Ng D _ hs1 hgp hBM hTp fun H0 s Z hB hs0 hsp hcap =>
        (hc H0 s Z hB hs0 hsp hcap).2.2.1⟩
  -- (9.4) on the run, at `D + 1`
  have hmx : max (D + 1 + 2) (AF + 4) = max (D + 2) (AF + 4) := by
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
  have hszE : GridSizes l r.γ r.g Ng r.x N4 AF (D + 1) :=
    ⟨hγ0, hγ1, hγV, (le_max_right _ _).trans ((le_max_right _ _).trans hN0), hlV, hmesh, hx1,
      by rw [hmx]; exact htr, hx2⟩
  have henv := HN4 l n Ωs P r Ng i τ A hszE hE hgp hbase ht0 hi0 (by linarith) hz hA hτ
    halive (fun ω hω a => (henv0 ω hω a).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)) (fun a => (hcapE a).1)
    (fun a => (hcapE a).2.1) (fun a => (hcapE a).2.2)
  -- the node facts before `τ`
  have hnodeF : ∀ ω j, j < τ ω → RealSym (r.H0 ω) ∧
      ((r.st ω j).2, r.t j) ∈ rootDomain' (r.H0 ω) r.E r.γ ∧
      RespGuard (stateData' (r.H0 ω) r.E r.γ ((r.st ω j).2, r.t j)) gp.q gp.J gp.Ac gp.KV gp.K40
        40 := by
    intro ω j hj
    have hg := (halive ω j hj).2
    simp only [Run.guard, respGuardSet', hgp, Set.mem_ofPred_eq] at hg
    exact ⟨hbase.2 ω, hg.1, hg.2.1⟩
  -- the pair stops (`flow_pairStop`), one per bound `U`
  set σ : ℝ → GridSpace (Site l) n Ωs → ℕ := fun U => firstBad (pairStopBad r τ Cκ C0 U)
    (n - r.k₀) with hσdef
  have hk0n : r.k₀ ≤ n := by
    have hne : Nonempty (GridSpace (Site l) n Ωs) :=
      ⟨(fun k => (nonempty_of_isProbabilityMeasure (P k)).some, 0, 0)⟩
    have := hτ.2 hne.some
    omega
  have hσstop : ∀ U, r.IsStop (σ U) := fun U =>
    flow_pairStop l r τ Cκ C0 U (n - r.k₀) hγ0 hbase hz hτ (by omega)
  have hσgood : ∀ U ω j', j' < σ U ω → j' < τ ω ∧
      (∀ x y : Site l, SourceBounds (r.dat ω j') (kappaReg Cκ (r.t 0) (r.t j')) 0 0 (fun _ => C0)
        (spanOf ![Pi.single x 1, Pi.single y 1])) ∧
      ∀ x : Site l, srcB (r.dat ω j') (kappaReg Cκ (r.t 0) (r.t j')) (Pi.single x 1) ≤ U := by
    intro U ω j' hj'
    have h := (sp_lt_firstBad _ _ ω j' hj').2
    refine ⟨not_le.1 fun h' => h (Or.inl h'), ?_⟩
    by_contra hc
    exact h (Or.inr hc)
  have hσalive : ∀ U, r.AliveBefore (σ U) := fun U ω j' hj' =>
    halive ω j' (hσgood U ω j' hj').1
  -- the oscillation tests of both parts of `G'_{xy}` on the prefix `[i, i + L]`
  have hosc : ∀ (U L lam : ℝ) (im : Bool) (x y : Site l), 0 < U → 0 < L → 0 < lam →
      gridMeasure P (A ∩ {ω | (Pi.single x 1 : Site l → ℂ) ≠ 0 ∧
          (Pi.single y 1 : Site l → ℂ) ≠ 0 ∧ ∃ j' ≤ σ U ω, r.k₀ ≤ r.k₀ + j' ∧
          r.t j' ≤ gridTime r.g r.k₀ + L ∧ (r.st ω j').1 = true ∧
          CA * U * Real.sqrt r.γ * (r.t j' - gridTime r.g r.k₀) + lam + 1 / Ng <
            |pairVar (r.dat ω j') im (Pi.single x 1) (Pi.single y 1) -
              pairVar (r.dat ω (r.k₀ - r.k₀)) im (Pi.single x 1) (Pi.single y 1)|}) ≤
        ENNReal.ofReal (2 * Real.exp (-(lam ^ 2) /
          (4 * (CA * U ^ 2 * r.γ * (L + 1) + 1 / Ng)))) * gridMeasure P A := by
    intro U L lam im x y hU hL hlam
    have hex : ∑ a, ‖(Pi.single x 1 : Site l → ℂ) a‖ ^ 2 ≤ (l : ℝ) ^ 2 := by
      rw [sp_unit_sq]
      exact hl1
    have hey : ∑ a, ‖(Pi.single y 1 : Site l → ℂ) a‖ ^ 2 ≤ (l : ℝ) ^ 2 := by
      rw [sp_unit_sq]
      exact hl1
    refine HN3 l n Ωs P r Ng (CA * U) (CA * U ^ 2) lam L im (σ U) r.k₀ A
      (dim := 0) (fun _ => 0) (fun _ => (Pi.single x 1, Pi.single y 1)) _
      (hsz' N3 ((le_max_left _ _).trans (le_max_right _ _))) hTp hbase hz (hσstop U) (hσalive U)
      le_rfl hA measurable_const measurable_const (fun ω => rfl) (by positivity) hlam hL
      (fun ω _ _ _ => ⟨hex, hey⟩)
      (fun η ξ hη hξ => HN2 l n Ωs r Ng D _
        (hsz' N2 ((le_max_right _ _).trans (le_max_left _ _))) hgp hBM hTp
        fun H0 s Z hB hs0 hsp hcap =>
          HCP l H0 r.E r.γ ((l : ℝ) ^ 2) s Z hB hE hγ0 hγ1 hl1 hγV le_rfl hs0 hsp hcap im η ξ hη
            hξ) ?_
    intro ω j' hj' _ _ hx hy
    obtain ⟨hτj, hSB, hUb⟩ := hσgood U ω j' hj'
    obtain ⟨hsym, hdom, hg⟩ := hnodeF ω j' hτj
    obtain ⟨hcomp, hmb⟩ := hnode ω j' hτj
    have hκ := sp_kappa_pos Cκ (r.t 0) (r.t j')
    have hR : ∀ v, 0 ≤ srcR (r.dat ω j') v := fun v =>
      (srcR_ward hsym hγ0 hdom 0 0 false v 1 zero_le_one).2.1
    have hBpos : ∀ v : Site l → ℂ, v ≠ 0 →
        0 < srcB (r.dat ω j') (kappaReg Cκ (r.t 0) (r.t j')) v := fun v hv => by
      have hS : 0 < ∑ a, ‖v a‖ ^ 2 := by
        obtain ⟨a, ha⟩ := Function.ne_iff.1 hv
        exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 ha) 2) (Finset.single_le_sum
          (f := fun a => ‖v a‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a))
      exact add_pos_of_nonneg_of_pos (hR v) (mul_pos hκ hS)
    have hmem : ∀ z ∈ ({Pi.single x 1, Pi.single y 1} : Set (Site l → ℂ)),
        z ∈ spanOf ![(Pi.single x 1 : Site l → ℂ), Pi.single y 1] := by
      intro z hz
      rcases hz with hz | hz
      · subst hz
        exact Submodule.subset_span ⟨0, rfl⟩
      · rw [Set.mem_singleton_iff] at hz
        subst hz
        exact Submodule.subset_span ⟨1, rfl⟩
    obtain ⟨h1, h2⟩ := HA l (r.H0 ω) r.E r.γ (r.t j') (kappaReg Cκ (r.t 0) (r.t j'))
      (r.st ω j').2 0 false (Pi.single x 1) (Pi.single y 1) (Gs j') hsym hE hγ0 hγ1
      (sp_time_nonneg _ _) hκ hx hy sp_lip_zero hdom hg hcomp hmb
      (fun d' hd' rev' v hv => by
        have hd0 : d' = 0 := Nat.le_zero.1 hd'
        subst hd0
        have hv0 : v ≠ 0 := by
          rcases hv with hv | hv
          · rw [hv]
            exact hx
          · rw [Set.mem_singleton_iff.1 hv]
            exact hy
        have hN := (srcR_ward hsym hγ0 hdom (lipW (r.dat ω j') 0) 0 rev' v
          (kappaReg Cκ (r.t 0) (r.t j')) hκ.le).2.2
        have hF := sp_normF_le (r.dat ω j') (kappaReg Cκ (r.t 0) (r.t j')) C0 0 _ (hSB x y)
          (fun a => (sp_mass_pos hsym hγ0 hdom a).le) v (hmem v hv) (hBpos v hv0) rev'
        exact ⟨hN, hF⟩)
    simp only [Nat.cast_zero, zero_div, zero_mul, add_zero] at h1 h2
    have hBx := hUb x
    have hBy := hUb y
    have hBB2 : srcB (stateData' (r.H0 ω) r.E r.γ ((r.st ω j').2, r.t j'))
        (kappaReg Cκ (r.t 0) (r.t j')) (Pi.single x 1) *
        srcB (stateData' (r.H0 ω) r.E r.γ ((r.st ω j').2, r.t j'))
        (kappaReg Cκ (r.t 0) (r.t j')) (Pi.single y 1) ≤ U ^ 2 := by
      rw [sq]
      exact mul_le_mul hBx hBy (hBpos _ hy).le hU.le
    have hBB : Real.sqrt (srcB (stateData' (r.H0 ω) r.E r.γ ((r.st ω j').2, r.t j'))
        (kappaReg Cκ (r.t 0) (r.t j')) (Pi.single x 1) *
        srcB (stateData' (r.H0 ω) r.E r.γ ((r.st ω j').2, r.t j'))
        (kappaReg Cκ (r.t 0) (r.t j')) (Pi.single y 1)) ≤ U :=
      (Real.sqrt_le_sqrt hBB2).trans_eq (Real.sqrt_sq hU.le)
    have hsq := Real.sqrt_nonneg r.γ
    have hb1 := sp_bracket_nonneg (r.H0 ω) r.E r.γ
      (fun d => (star (Pi.single x 1 : Site l → ℂ) ⬝ᵥ (gj d (lipW d 0) 0 false).mulVec
        (Pi.single y 1)).re) (r.st ω j').2 (r.t j') hγ0.le
    have hb2 := sp_bracket_nonneg (r.H0 ω) r.E r.γ
      (fun d => (star (Pi.single x 1 : Site l → ℂ) ⬝ᵥ (gj d (lipW d 0) 0 false).mulVec
        (Pi.single y 1)).im) (r.st ω j').2 (r.t j') hγ0.le
    have hg1 : CA * Real.sqrt (srcB (stateData' (r.H0 ω) r.E r.γ ((r.st ω j').2, r.t j'))
        (kappaReg Cκ (r.t 0) (r.t j')) (Pi.single x 1) *
        srcB (stateData' (r.H0 ω) r.E r.γ ((r.st ω j').2, r.t j'))
        (kappaReg Cκ (r.t 0) (r.t j')) (Pi.single y 1)) * Real.sqrt r.γ ≤
        CA * U * Real.sqrt r.γ := by gcongr
    have hg2 : CA * (srcB (stateData' (r.H0 ω) r.E r.γ ((r.st ω j').2, r.t j'))
        (kappaReg Cκ (r.t 0) (r.t j')) (Pi.single x 1) *
        srcB (stateData' (r.H0 ω) r.E r.γ ((r.st ω j').2, r.t j'))
        (kappaReg Cκ (r.t 0) (r.t j')) (Pi.single y 1)) * r.γ ≤ CA * U ^ 2 * r.γ := by gcongr
    cases im
    · refine ⟨((sp_re_le _ _).trans h1).trans hg1, ?_⟩
      change bracketAt (r.H0 ω) r.E r.γ
        (fun d => (star (Pi.single x 1 : Site l → ℂ) ⬝ᵥ (gj d (lipW d 0) 0 false).mulVec
          (Pi.single y 1)).re) (r.st ω j').2 (r.t j') ≤ _
      linarith
    · refine ⟨((sp_im_le _ _).trans h1).trans hg1, ?_⟩
      change bracketAt (r.H0 ω) r.E r.γ
        (fun d => (star (Pi.single x 1 : Site l → ℂ) ⬝ᵥ (gj d (lipW d 0) 0 false).mulVec
          (Pi.single y 1)).im) (r.st ω j').2 (r.t j') ≤ _
      linarith
  -- closing step: the union bound over the envelope and over prefixes, pairs and both parts
  unfold CondFail
  rcases Nat.lt_or_ge l 2 with hl2 | hl2
  · have hl : (l : ℝ) = 1 := by
      have : l = 1 := by have := NeZero.ne l; omega
      exact_mod_cast this
    rw [hl, one_pow, Real.one_rpow, ENNReal.ofReal_one, one_mul]
    exact measure_mono Set.inter_subset_left
  have hV4 : (4 : ℝ) ≤ (l : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ l := by exact_mod_cast hl2
    nlinarith
  set V : ℝ := (l : ℝ) ^ 2 with hVdef
  set p : ℝ := pVol l with hpdef
  have hp1 : 1 ≤ p := sp_pVol_ge l
  have hpV : p = 1 + Real.log V := rfl
  set M : ℕ := ⌈p⌉₊ with hMdef
  have hM : (M : ℝ) ≤ 2 + Real.log V := by
    have := Nat.ceil_lt_add_one (show 0 ≤ p by linarith)
    rw [← hMdef, hpV] at this
    linarith
  have hNg : 1 / Ng ≤ r.γ := by
    have h1 : 1 / r.γ ≤ Ng := hγV.trans hlV
    rw [div_le_iff₀ (by linarith [one_div_pos.2 hγ0])]
    rw [div_le_iff₀ hγ0] at h1
    linarith
  have hNg0 : 0 < Ng := lt_of_lt_of_le (one_div_pos.2 hγ0) (hγV.trans hlV)
  -- the prefix bounds `U_n` and thresholds `λ_n`
  set U : ℕ → ℝ := fun nn => 1 / r.γ * fieldEnv Cenv εi i Csenv p (1 / r.γ) nn +
    Real.exp (Cκ * (1 + i)) with hUdef
  have hU1 : ∀ nn, 1 ≤ U nn := fun nn => by
    have h1 : 0 ≤ 1 / r.γ * fieldEnv Cenv εi i Csenv p (1 / r.γ) nn := by
      unfold fieldEnv
      have := one_div_pos.2 hγ0
      positivity
    have h2 : 1 ≤ Real.exp (Cκ * (1 + i)) := Real.one_le_exp (by positivity)
    simp only [hUdef]
    linarith
  have hlam0 : ∀ nn : ℕ, 1 ≤ nn →
      0 < U nn * Real.sqrt (8 * (CA + 1) * (D + 4) * r.γ * nn * p) := fun nn hnn => by
    have : (1 : ℝ) ≤ nn := by exact_mod_cast hnn
    exact mul_pos (by linarith [hU1 nn]) (Real.sqrt_pos.2 (by positivity))
  -- the test events
  set Tset : ℕ → Site l → Site l → Bool → Set (GridSpace (Site l) n Ωs) :=
    fun nn x y im => A ∩ {ω | (Pi.single x 1 : Site l → ℂ) ≠ 0 ∧
      (Pi.single y 1 : Site l → ℂ) ≠ 0 ∧ ∃ j' ≤ σ (U nn) ω, r.k₀ ≤ r.k₀ + j' ∧
      r.t j' ≤ gridTime r.g r.k₀ + (nn : ℝ) ∧ (r.st ω j').1 = true ∧
      CA * U nn * Real.sqrt r.γ * (r.t j' - gridTime r.g r.k₀) +
          U nn * Real.sqrt (8 * (CA + 1) * (D + 4) * r.γ * nn * p) + 1 / Ng <
        |pairVar (r.dat ω j') im (Pi.single x 1) (Pi.single y 1) -
          pairVar (r.dat ω (r.k₀ - r.k₀)) im (Pi.single x 1) (Pi.single y 1)|} with hTset
  set T : Fin M × Site l × Site l × Bool → Set (GridSpace (Site l) n Ωs) :=
    fun q => Tset ((q.1 : ℕ) + 1) q.2.1 q.2.2.1 q.2.2.2 with hTdef
  set c : ℝ := 2 * Real.exp (-((D + 4) * (1 + Real.log V))) with hcdef
  have hT : ∀ q, gridMeasure P (T q) ≤ ENNReal.ofReal c * gridMeasure P A := by
    intro q
    set nn : ℕ := (q.1 : ℕ) + 1 with hnn
    have hn1 : (1 : ℝ) ≤ nn := by rw [hnn]; push_cast; linarith
    refine (hosc (U nn) nn _ q.2.2.2 q.2.1 q.2.2.1 (by linarith [hU1 nn]) (by linarith)
      (hlam0 nn (by omega))).trans ?_
    refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
    rw [hcdef]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
    exact sp_testExp hγ0 hCA.le (hU1 nn) hD hp1 hn1 hNg hNg0
  -- the count
  have hcard : (Fintype.card (Fin M × Site l × Site l × Bool) : ℝ) = M * V * V * 2 := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Site, ZMod.card]
    rw [hVdef]
    push_cast
    ring
  have hc0 : 0 ≤ c := by positivity
  have hVD1 : 0 ≤ V ^ (-(D + 1)) := Real.rpow_nonneg (by linarith) _
  set Ebad : Set (GridSpace (Site l) n Ωs) := {ω | ∃ j ≤ τ ω, (r.st ω j).1 = true ∧ ∃ a,
    fieldEnv Cenv εi i Csenv p (1 / r.γ) (r.t j - i) < ‖(r.dat ω j).ν a‖ + 1 / (r.dat ω j).y a}
    with hEbad
  have hbound : gridMeasure P ((A ∩ Ebad) ∪ ⋃ q, T q) ≤
      ENNReal.ofReal (V ^ (-D)) * gridMeasure P A := by
    refine (measure_union_le _ _).trans ?_
    refine (add_le_add henv (sp_union _ T A c hT)).trans ?_
    rw [← add_mul, ← ENNReal.ofReal_add hVD1 (mul_nonneg (Nat.cast_nonneg _) hc0)]
    refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
    rw [hcard, hcdef]
    exact sp_count V D M hV4 hD hM
  refine (measure_mono (t := (A ∩ Ebad) ∪ ⋃ q, T q) ?_).trans hbound
  -- the inclusion: outside the failure events, every node obeys (9.13)
  have htk0 : gridTime r.g r.k₀ = i := ht0
  have htmono : ∀ a b, a ≤ b → r.t a ≤ r.t b := fun a b hab => sp_time_mono r.g (by omega)
  have hti : ∀ j, i ≤ r.t j := fun j => ht0 ▸ htmono 0 j (Nat.zero_le j)
  rintro ω ⟨hωA, j, hjτ, halj, hloc, x, y, hlt⟩
  by_contra hcon
  simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hcon
  obtain ⟨hE', hT'⟩ := hcon
  have henvω : ∀ j'' ≤ τ ω, (r.st ω j'').1 = true → ∀ a,
      ‖(r.dat ω j'').ν a‖ + 1 / (r.dat ω j'').y a ≤
        fieldEnv Cenv εi i Csenv p (1 / r.γ) (r.t j'' - i) := by
    intro j'' hj'' hal a
    by_contra hc
    exact hE' ⟨hωA, j'', hj'', hal, a, not_le.1 hc⟩
  -- the prefix of the node
  have his : i ≤ r.t j := hti j
  set nn : ℕ := max 1 ⌈r.t j - i⌉₊ with hnn
  have hnn1 : 1 ≤ nn := le_max_left _ _
  have hnnR1 : (1 : ℝ) ≤ nn := by exact_mod_cast hnn1
  have hsnn : r.t j - i ≤ nn := by
    have h1 := Nat.le_ceil (r.t j - i)
    have h2 : (⌈r.t j - i⌉₊ : ℝ) ≤ nn := by exact_mod_cast le_max_right _ _
    linarith
  have hnnX : (nn : ℝ) ≤ 1 + r.t j - i := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ r.t j - i by linarith)
    rw [hnn, Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith) (by linarith)
  have hnnM : nn ≤ M := by
    refine max_le (Nat.one_le_ceil_iff.2 (by linarith)) (Nat.ceil_mono ?_)
    have := sp_time_le r.g (r.k₀ + j)
    change r.t j ≤ gridTime r.g n at this
    linarith
  -- the node is before the pair stop at `U_n`
  have hjσ : j ≤ σ (U nn) ω := by
    refine sp_le_firstBad _ _ ω j (by have := hτ.2 ω; omega) fun j' hj' hb => ?_
    have hj'τ : j' < τ ω := by omega
    rcases hb with hb | hb
    · omega
    refine hb ⟨fun x' y' => ?_, fun x' => ?_⟩
    · rw [ht0]
      exact hloc j' hj' x' y'
    · obtain ⟨hsym, hdom, -⟩ := hnodeF ω j' hj'τ
      have hyx : 0 < (r.dat ω j').y x' := (commOps_root hsym hγ0 hdom).2.2.2.2.1.2.2 x'
      have hB := sp_srcB_unit hsym hγ0 hdom (kappaReg Cκ (r.t 0) (r.t j')) x'
      have he := henvω j' hj'τ.le (halive ω j' hj'τ).1 x'
      have hmono : fieldEnv Cenv εi i Csenv p (1 / r.γ) (r.t j' - i) ≤
          fieldEnv Cenv εi i Csenv p (1 / r.γ) nn :=
        sp_fieldEnv_mono hCsenv.le (by linarith) (one_div_pos.2 hγ0)
          (by linarith [htmono j' j hj'.le])
      have hyle : (r.dat ω j').y x' ≤ ‖(r.dat ω j').ν x'‖ :=
        (le_abs_self _).trans (Complex.abs_im_le_norm _)
      have hinv : 0 ≤ 1 / (r.dat ω j').y x' := (one_div_pos.2 hyx).le
      have hyF : (r.dat ω j').y x' ≤ fieldEnv Cenv εi i Csenv p (1 / r.γ) nn := by linarith
      have hκ : kappaReg Cκ (r.t 0) (r.t j') ≤ Real.exp (Cκ * (1 + i)) := by
        unfold kappaReg
        rw [ht0]
        refine mul_le_of_le_one_right (Real.exp_pos _).le (Real.exp_le_one_iff.2 ?_)
        have := hti j'
        have : 0 ≤ r.t j' - i := by linarith
        have : 0 ≤ (r.t j' - i) / 100 := by positivity
        linarith
      calc srcB (r.dat ω j') (kappaReg Cκ (r.t 0) (r.t j')) (Pi.single x' 1) =
          1 / r.γ * (r.dat ω j').y x' + kappaReg Cκ (r.t 0) (r.t j') := hB
        _ ≤ 1 / r.γ * fieldEnv Cenv εi i Csenv p (1 / r.γ) nn + Real.exp (Cκ * (1 + i)) :=
          add_le_add (mul_le_mul_of_nonneg_left hyF (one_div_pos.2 hγ0).le) hκ
  -- both parts of `G'_{xy}` move by at most the test bound
  have hΔ : ∀ im : Bool, |pairVar (r.dat ω j) im (Pi.single x 1) (Pi.single y 1) -
      pairVar (r.dat ω 0) im (Pi.single x 1) (Pi.single y 1)| ≤
        CA * U nn * Real.sqrt r.γ * nn +
          U nn * Real.sqrt (8 * (CA + 1) * (D + 4) * r.γ * nn * p) + 1 / Ng := by
    intro im
    by_contra hc
    push Not at hc
    have hq := hT' (⟨nn - 1, by omega⟩, x, y, im)
    apply hq
    have e : nn - 1 + 1 = nn := by omega
    change ω ∈ Tset (nn - 1 + 1) x y im
    rw [e]
    have hd : CA * U nn * Real.sqrt r.γ * (r.t j - i) ≤ CA * U nn * Real.sqrt r.γ * nn :=
      mul_le_mul_of_nonneg_left hsnn (by have := hU1 nn; positivity)
    refine ⟨hωA, by simp, by simp, j, hjσ, Nat.le_add_right _ _, ?_, halj, ?_⟩
    · rw [htk0]
      linarith
    · rw [Nat.sub_self, htk0]
      linarith
  -- the start bound at node `0` from `y > 0` on `A` and the entrance envelope
  have hdom0 : ((r.st ω 0).2, r.t 0) ∈ rootDomain' (r.H0 ω) r.E r.γ :=
    sp_dom_of_y (H0 := r.H0 ω) (E := r.E) (γ := r.γ) (p := ((r.st ω 0).2, r.t 0)) x
      (hy0 ω hωA x)
  have hK' : ∀ a, 1 / (stateData' (r.H0 ω) r.E r.γ ((r.st ω 0).2, r.t 0)).y a ≤
      K * Real.exp (εi * i) := fun a => by
    have h1 := henv0 ω hωA a
    have h2 : Kf * Real.exp (εi * i) ≤ K * Real.exp (εi * i) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    have h3 := norm_nonneg ((r.dat ω 0).ν a)
    change 1 / (r.dat ω 0).y a ≤ _
    linarith
  have hG0 := sp_start_entry (hbase.2 ω) hγ0 hdom0 _ hK' x y
  have hh : (stateData' (r.H0 ω) r.E r.γ ((r.st ω 0).2, r.t 0)).h = r.γ ^ 2 * Real.exp (-i) := by
    change remVar r.γ (r.t 0) / (1 / r.γ) = _
    rw [ht0]
    unfold remVar
    field_simp
  have hG0' : ‖gPr (r.dat ω 0) x y‖ ≤ K * Real.exp (εi * i) * Real.exp i / r.γ ^ 2 := by
    refine hG0.trans (le_of_eq ?_)
    rw [hh, Real.exp_neg]
    field_simp
  -- the triangle inequality and row P
  have hre := hΔ false
  have him := hΔ true
  simp only [pairVar, Bool.cond_false, Bool.cond_true, sp_entry] at hre him
  have h1 := norm_le_insert' (gPr (r.dat ω j) x y) (gPr (r.dat ω 0) x y)
  have h2 := Complex.norm_le_abs_re_add_abs_im (gPr (r.dat ω j) x y - gPr (r.dat ω 0) x y)
  rw [Complex.sub_re, Complex.sub_im] at h2
  have hfin := sp_rowP (U := U nn) (nn := nn) hγ0 hγ1 hi0 hp1 his hnnR1 hnnX hCenv.le hCsenv.le
    hεi hCκ.le hCA.le hD.le hK1 hNg rfl
  linarith


end Anderson2D.Flow
