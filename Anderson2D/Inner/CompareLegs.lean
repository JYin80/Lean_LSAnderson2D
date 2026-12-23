module

public import Anderson2D.Unif.UniformCompare
public import Anderson2D.Unif.UnifEstimates

/-!
# One comparison along the returns

(33.18) [low:I:14] for an arbitrary finite sequence of charges, §33.7.
-/

@[expose] public section

open Filter Topology
open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif
open Anderson2D.Probe

noncomputable section

namespace Anderson2D.Inner

section Run

variable {L : ℕ} [NeZero L] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The time of the return `j`. -/
def tN (R : LegRun L n Ωs) (j : ℕ) : ℝ := gridTime (R.leg 0).g (R.ret j)

end Run

/-- One comparison on a prefix with an arbitrary finite sequence of jump charges `κ_i/K`. If every
accepted jump before the return `i` obeys (10.9)–(10.12) with charge `κ_{i'}/K`, `Σκ_{i'} ≤ δ_jK`,
`p ≤ c_pK`, the error in (9.2) is at most `e` and the gap at most `3/32` at every return reached
before the stop. -/
def CompareStmt : Prop :=
  ∀ (gp : GuardPar) (aH κm κp ρ₀ D b B Cm cK εi Kf : ℝ) (k : ℕ) (Hn An Cj Ak ε₁ τ α : ℝ),
    0 < gp.q ∧ gp.q ≤ 1 / 8 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac → 0 < κm ∧ κm ≤ 1 / 4 ∧ 4 ≤ κp →
    0 < ρ₀ ∧ ρ₀ ≤ 1 / 2 → 80 ≤ D → 0 < b ∧ b ≤ B → 600 ≤ k → 0 < Hn → 0 < An → 0 < α →
    0 < τ → α ≤ τ / 100 → τ ≤ 1 / 40000 →
  ∃ C1₀ : ℝ, ∀ C₁ Rs : ℝ, C1₀ ≤ C₁ → 2 ≤ Rs → ∀ e : ℝ, 0 < e →
  ∃ e₀ cp δj : ℝ, 0 < e₀ ∧ 0 < cp ∧ 0 < δj ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
  ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
    (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (R : LegRun l n Ωs) (Ng : ℝ)
    (cg : ℕ → Spatial.CellGrid l) (G0 : Spatial.CellGrid l) (m : ℂ)
    (A : Set (GridSpace (Site l) n Ωs)) (κ : ℕ → ℝ),
    R.OK → (∀ i, RunHyps (R.leg i) gp aH Ng N0 AF D) →
    (∀ i ω, HopRange ((R.leg i).H0 ω) ((1 / (R.leg 0).γ) ^ cK)) →
    Real.log (1 / (R.leg 0).γ) ≤ tN R 0 → C₁ * (1 + tN R 0) ≤ tN R 1 →
    (∀ i, 1 ≤ i → i < R.J → Rs * tN R i ≤ tN R (i + 1)) → tN R R.J ≤ pVol l / 100 →
    1 / (R.leg 0).γ ≤ l → pVol l * (R.leg 0).γ ≤ cp → (∀ i, 0 ≤ κ i) →
    (∑ i ∈ Finset.Icc 1 R.J, κ i) * (R.leg 0).γ ≤ δj →
    (∀ i, (cg i).Comparable κm κp (Spatial.ellAt (1 / (R.leg 0).γ) (tN R i))) →
    MeasurableSet[gridPast (R.ret 0)] A →
    (∀ ω ∈ A, EntranceLow (R.datAt ω 0 (R.ret 0)) (tN R 0) (1 / 32) εi Kf Cm 1 m ρ₀ e₀ b B κm κp
        G0 {0, 60} (fun _ => Hn) ∧
      ∀ a, ‖(R.datAt ω 0 (R.ret 0)).ν a - m‖ ≤ e₀) →
    CondFail l (gridMeasure P) A {ω | ∃ i ∈ Finset.Icc 1 R.J, R.ret i - R.ret 0 ≤ R.uStop ω ∧
      (∀ i', 1 ≤ i' → i' ≤ i →
        UnifGood (R.datAt ω (i' - 1) (R.ret i')) (cg i') 0 (fun _ => 0) α (tN R i') gp.q Hn An
          (4 * k) (k + 10) (fun _ => Hn) m ρ₀ (1 / 4)) ∧
      (∀ i', 1 ≤ i' → i' < i →
        TransferConcl (cg i') (R.datAt ω (i' - 1) (R.ret i')) (R.datAt ω i' (R.ret i')) k Cj
          (κ i' * (R.leg 0).γ) ρ₀ τ (tN R i') (fun _ => Cj) Ak ε₁) ∧
      ¬ (EmpErr (R.datAt ω (i - 1) (R.ret i)) m ρ₀ e ∧
        OpNormLe (analyticQ (R.datAt ω (i - 1) (R.ret i)).G (R.datAt ω (i - 1) (R.ret i)).β)
          (3 / 32))} (D - 5)

/-- One comparison on a prefix with an arbitrary finite sequence of jump charges `κ_i/K`. If every
accepted jump before the return `i` obeys (10.9)–(10.12) with charge `κ_{i'}/K`, `Σκ_{i'} ≤ δ_jK`,
`p ≤ c_pK`, the error in (9.2) is at most `e` and the gap at most `3/32` at every return reached
before the stop. -/
def CompareStmt' : Prop :=
  ∃ C1₀ : ℝ, ∀ (gp : GuardPar) (aH κm κp ρ₀ D b B Cm cK εi Kf : ℝ) (k : ℕ) (Hn An Cj Ak ε₁ τ α : ℝ),
    0 < gp.q ∧ gp.q ≤ 1 / 8 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac → 0 < κm ∧ κm ≤ 1 / 4 ∧ 4 ≤ κp →
    0 < ρ₀ ∧ ρ₀ ≤ 1 / 2 → 80 ≤ D → 0 < b ∧ b ≤ B → 600 ≤ k → 0 < Hn → 0 < An → 0 < α →
    0 < τ → α ≤ τ / 100 → τ ≤ 1 / 40000 →
  ∀ C₁ Rs : ℝ, C1₀ ≤ C₁ → 2 ≤ Rs → ∀ e : ℝ, 0 < e →
  ∃ e₀ cp δj : ℝ, 0 < e₀ ∧ 0 < cp ∧ 0 < δj ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
  ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
    (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (R : LegRun l n Ωs) (Ng : ℝ)
    (cg : ℕ → Spatial.CellGrid l) (G0 : Spatial.CellGrid l) (m : ℂ)
    (A : Set (GridSpace (Site l) n Ωs)) (κ : ℕ → ℝ),
    R.OK → (∀ i, RunHyps (R.leg i) gp aH Ng N0 AF D) →
    (∀ i ω, HopRange ((R.leg i).H0 ω) ((1 / (R.leg 0).γ) ^ cK)) →
    Real.log (1 / (R.leg 0).γ) ≤ tN R 0 → C₁ * (1 + tN R 0) ≤ tN R 1 →
    (∀ i, 1 ≤ i → i < R.J → Rs * tN R i ≤ tN R (i + 1)) → tN R R.J ≤ pVol l / 100 →
    1 / (R.leg 0).γ ≤ l → pVol l * (R.leg 0).γ ≤ cp → (∀ i, 0 ≤ κ i) →
    (∑ i ∈ Finset.Icc 1 R.J, κ i) * (R.leg 0).γ ≤ δj →
    (∀ i, (cg i).Comparable κm κp (Spatial.ellAt (1 / (R.leg 0).γ) (tN R i))) →
    MeasurableSet[gridPast (R.ret 0)] A →
    (∀ ω ∈ A, EntranceLow (R.datAt ω 0 (R.ret 0)) (tN R 0) (1 / 32) εi Kf Cm 1 m ρ₀ e₀ b B κm κp
        G0 {0, 60} (fun _ => Hn) ∧
      ∀ a, ‖(R.datAt ω 0 (R.ret 0)).ν a - m‖ ≤ e₀) →
    CondFail l (gridMeasure P) A {ω | ∃ i ∈ Finset.Icc 1 R.J, R.ret i - R.ret 0 ≤ R.uStop ω ∧
      (∀ i', 1 ≤ i' → i' ≤ i →
        UnifGood (R.datAt ω (i' - 1) (R.ret i')) (cg i') 0 (fun _ => 0) α (tN R i') gp.q Hn An
          (4 * k) (k + 10) (fun _ => Hn) m ρ₀ (1 / 4)) ∧
      (∀ i', 1 ≤ i' → i' < i →
        TransferConcl (cg i') (R.datAt ω (i' - 1) (R.ret i')) (R.datAt ω i' (R.ret i')) k Cj
          (κ i' * (R.leg 0).γ) ρ₀ τ (tN R i') (fun _ => Cj) Ak ε₁) ∧
      ¬ (EmpErr (R.datAt ω (i - 1) (R.ret i)) m ρ₀ e ∧
        OpNormLe (analyticQ (R.datAt ω (i - 1) (R.ret i)).G (R.datAt ω (i - 1) (R.ret i)).β)
          (3 / 32))} (D - 5)

/-! ### Operator bounds and measurability -/

/-- `‖M‖ ≤ t` and `|t| ≤ s` give `‖M‖ ≤ s`. -/
private theorem inner_opNorm_mono {l : ℕ} [NeZero l] {M : Matrix (Site l) (Site l) ℂ} {s t : ℝ}
    (h : OpNormLe M t) (hts : |t| ≤ s) : OpNormLe M s := by
  intro x
  refine (h x).trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  rw [← sq_abs t]
  exact pow_le_pow_left₀ (abs_nonneg _) hts 2

/-- The matrices with a given operator bound form a measurable set. -/
private theorem inner_opNorm_meas {l : ℕ} [NeZero l] (t : ℝ) :
    MeasurableSet {M : Matrix (Site l) (Site l) ℂ | OpNormLe M t} := by
  have e : {M : Matrix (Site l) (Site l) ℂ | OpNormLe M t} =
      ⋂ v : Site l → ℂ, {M | ∑ a, ‖(M *ᵥ v) a‖ ^ 2 ≤ t ^ 2 * ∑ a, ‖v a‖ ^ 2} := by
    ext M
    simp only [OpNormLe, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [e]
  refine IsClosed.measurableSet (isClosed_iInter fun v => isClosed_le ?_ continuous_const)
  simp only [Matrix.mulVec, dotProduct]
  fun_prop

section Legs

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The analytic matrix of the state of leg `i` at a node `k ≥ ret i` is measurable for the past
at `k`. -/
private theorem inner_legQ_meas (R : LegRun l n Ωs) (hR : R.OK) {gp : GuardPar}
    {aH Ng N0 AF D : ℝ} (hH : ∀ i, RunHyps (R.leg i) gp aH Ng N0 AF D) {i k : ℕ}
    (hik : R.ret i ≤ k) : Measurable[gridPast k] fun ω => R.legQ ω i k := by
  have hγ : 0 < (R.leg i).γ := (hH i).2.2.2.2.1.1
  have hB := (hH i).2.1
  obtain ⟨-, -, hG⟩ := rootField_smooth' (l := l) (R.leg i).E (R.leg i).γ hγ
  have hk : (R.leg i).k₀ + (k - R.ret i) = k := by rw [hR.2.1 i, Nat.add_sub_cancel' hik]
  have hst := Spatial.empiricalLineRun_state_meas (g := (R.leg i).g) (γ := (R.leg i).γ)
    (G := Spatial.runFam (l := l) (R.leg i).E (R.leg i).γ (R.leg i).gp.q (R.leg i).gp.J
      (R.leg i).gp.Ac (R.leg i).gp.KV (R.leg i).gp.K40 (R.leg i).g)
    (x := (R.leg i).x) (k₀ := (R.leg i).k₀) (z₀ := (R.leg i).z₀) (H0 := (R.leg i).H0)
    hB.2 hB.1 (hH i).2.2.1
    (fun j => stopRun_guard_measurable (l := l) (R.leg i).E (R.leg i).γ hγ (R.leg i).gp.q
      (R.leg i).gp.J (R.leg i).gp.Ac (R.leg i).gp.KV (R.leg i).gp.K40 ((l : ℝ) ^ 2) 40
      (R.leg i).g j)
    (k - R.ret i)
  rw [hk] at hst
  have hGm : Measurable[gridPast k] fun ω => (R.datAt ω i k).G := by
    have hc := hG.comp (hst.1.prodMk (hst.2.1.prodMk
      (measurable_const (a := (R.leg i).t (k - R.ret i)))))
    exact hc
  have hβ : ∀ ω, (R.datAt ω i k).β = remVar (R.leg i).γ ((R.leg i).t (k - R.ret i)) :=
    fun _ => rfl
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k
  refine Measurable.of_eval_matrix _ fun a b => ?_
  change Measurable fun ω => ((R.datAt ω i k).β : ℂ) * (R.datAt ω i k).G a b ^ 2
  simp only [hβ]
  exact measurable_const.mul (hGm.eval_matrix.pow_const 2)

/-- The bound on the change of `Q` at the return `ret(i + 1)` is an event of the past there. -/
private theorem inner_qJump_meas (R : LegRun l n Ωs) (hR : R.OK) {gp : GuardPar}
    {aH Ng N0 AF D : ℝ} (hH : ∀ i, RunHyps (R.leg i) gp aH Ng N0 AF D) (i : ℕ) (c : ℝ) :
    MeasurableSet[gridPast (R.ret (i + 1))]
      {ω | OpNormLe (R.legQ ω (i + 1) (R.ret (i + 1)) - R.legQ ω i (R.ret (i + 1))) c} := by
  have h1 := inner_legQ_meas R hR hH (le_refl (R.ret (i + 1)))
  have h2 := inner_legQ_meas R hR hH (hR.1.monotone (Nat.le_succ i))
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (R.ret (i + 1))
  have h : Measurable fun ω =>
      R.legQ ω (i + 1) (R.ret (i + 1)) - R.legQ ω i (R.ret (i + 1)) := by
    refine Measurable.of_eval_matrix _ fun a b => ?_
    simp only [Matrix.sub_apply]
    exact h1.eval_matrix.sub h2.eval_matrix
  exact h (inner_opNorm_meas c)

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- At a return `ret(p + 1)` reached before the joint stop the leg `p` is alive. -/
private theorem inner_alive (R : LegRun l n Ωs) (hret : StrictMono R.ret)
    {ω : GridSpace (Site l) n Ωs} {p : ℕ} (hp : p < R.J)
    (hreach : R.ret (p + 1) - R.ret 0 ≤ R.uStop ω) : R.AliveTo ω p (R.ret (p + 1)) := by
  have h0p : R.ret 0 ≤ R.ret p := hret.monotone (Nat.zero_le _)
  have hpp : R.ret p < R.ret (p + 1) := hret (Nat.lt_succ_self p)
  obtain ⟨j, hj⟩ : ∃ j, j = R.ret (p + 1) - R.ret 0 - 1 := ⟨_, rfl⟩
  have hju : j < R.uStop ω := by omega
  have hcap : R.uStop ω ≤ min (R.ret (R.J + 1)) n - R.ret 0 := by
    unfold LegRun.uStop
    exact firstBad_le _ _ _
  have hnot : ¬ R.uStop ω ≤ j := by omega
  unfold LegRun.uStop at hnot
  rw [firstBad_le_iff] at hnot
  push Not at hnot
  have h := hnot.2 j le_rfl (by omega)
  have hidx : R.legIdx (R.ret 0 + j) = p := by
    have h2 := (uniform_legIdx_ret R hret hp).2
    have e : R.ret 0 + (R.ret (p + 1) - R.ret 0) - 1 = R.ret 0 + j := by omega
    rwa [e] at h2
  have e2 : R.ret 0 + j + 1 = R.ret (p + 1) := by omega
  rwa [hidx, e2] at h

/-- The run hypotheses are monotone in the threshold `N₀`. -/
private theorem inner_runHyps_mono {r : Run l n Ωs} {gp : GuardPar} {aH Ng N0 N0' AF D : ℝ}
    (h : RunHyps r gp aH Ng N0 AF D) (hN : N0' ≤ N0) : RunHyps r gp aH Ng N0' AF D := by
  obtain ⟨h1, h2, h3, h4, ⟨s1, s2, s3, s4, s5⟩, h6, h7⟩ := h
  exact ⟨h1, h2, h3, h4, ⟨s1, s2, s3, hN.trans s4, s5⟩, h6, h7⟩

end Legs

/-! ### Scalar rows -/

/-- The ranks `⌈κ_{i+1}⌉` of the returns before `p ≤ J` cost at most `δ_j + u/100`, from
`Σκ_i γ ≤ δ_j`, `J ≤ P/100` and `Pγ ≤ u`. -/
private theorem inner_rankSum (κ : ℕ → ℝ) (hκ : ∀ i, 0 ≤ κ i) {γ δj P u : ℝ} (hγ : 0 < γ)
    {J p : ℕ} (hp : p ≤ J) (hsum : (∑ i ∈ Finset.Icc 1 J, κ i) * γ ≤ δj) (hJ : (J : ℝ) ≤ P / 100)
    (hP : P * γ ≤ u) :
    (∑ i ∈ Finset.range p, (⌈κ (i + 1)⌉₊ : ℝ)) * γ ≤ δj + u / 100 := by
  have h1 : ∀ J : ℕ, ∑ i ∈ Finset.range J, (⌈κ (i + 1)⌉₊ : ℝ) ≤
      (∑ i ∈ Finset.Icc 1 J, κ i) + J := by
    intro J
    induction J with
    | zero => simp
    | succ J ih =>
      rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (by omega)]
      have := (Nat.ceil_lt_add_one (hκ (J + 1))).le
      push_cast
      linarith
  have h2 : ∑ i ∈ Finset.range p, (⌈κ (i + 1)⌉₊ : ℝ) ≤
      ∑ i ∈ Finset.range J, (⌈κ (i + 1)⌉₊ : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hp) fun _ _ _ => Nat.cast_nonneg _
  have h3 := mul_le_mul_of_nonneg_right (h2.trans (h1 J)) hγ.le
  have h4 := mul_le_mul_of_nonneg_right hJ hγ.le
  rw [add_mul] at h3
  have e : P / 100 * γ = P * γ / 100 := by ring
  linarith

/-- The return times of §18.2 [re:uniform]: `T_i ≥ 834` and `T_i ≥ i` for `1 ≤ i ≤ J`, and
consecutive times differ by at least `1`. -/
private theorem inner_timeRows (T : ℕ → ℝ) (J : ℕ) {C1 Rs : ℝ} (hC1 : 834 ≤ C1) (hRs : 2 ≤ Rs)
    (h0 : 0 ≤ T 0) (h1 : C1 * (1 + T 0) ≤ T 1)
    (hstep : ∀ i, 1 ≤ i → i < J → Rs * T i ≤ T (i + 1)) :
    (∀ i, 1 ≤ i → i ≤ J → 834 ≤ T i ∧ (i : ℝ) ≤ T i) ∧ ∀ i < J, 1 ≤ T (i + 1) - T i := by
  have hT1 : 834 + T 0 ≤ T 1 := by
    have h := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ C1 by linarith) h0
    have e : C1 * (1 + T 0) = C1 + C1 * T 0 := by ring
    linarith
  have hA : ∀ i, 1 ≤ i → i ≤ J → 834 ≤ T i ∧ (i : ℝ) ≤ T i := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base =>
      intro _
      push_cast
      constructor <;> linarith
    | succ i hi ih =>
      intro hiJ
      obtain ⟨h834, hii⟩ := ih (by omega)
      have hs := hstep i hi (by omega)
      have : 2 * T i ≤ Rs * T i := mul_le_mul_of_nonneg_right hRs (by linarith)
      push_cast
      constructor <;> linarith
  refine ⟨hA, fun i hi => ?_⟩
  cases i with
  | zero => rw [zero_add]; linarith
  | succ i =>
    have hs := hstep (i + 1) (by omega) hi
    obtain ⟨h834, -⟩ := hA (i + 1) (by omega) (by omega)
    have : 2 * T (i + 1) ≤ Rs * T (i + 1) := mul_le_mul_of_nonneg_right hRs (by linarith)
    linarith

/-- Two failure events of conditional probability `V^{−D}` cover an event of conditional
probability `V^{−(D−5)}`, `V = L² ≥ 4`. -/
private theorem inner_union {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (l : ℕ)
    (hl : 2 ≤ (l : ℝ)) {A bad B1 B2 : Set Ω} {D : ℝ} (h1 : CondFail l μ A B1 D)
    (h2 : CondFail l μ A B2 D) (hsub : ∀ ω ∈ A, ω ∈ bad → ω ∈ B1 ∨ ω ∈ B2) :
    CondFail l μ A bad (D - 5) := by
  unfold CondFail at h1 h2 ⊢
  have hsub' : A ∩ bad ⊆ (A ∩ B1) ∪ (A ∩ B2) := fun ω h =>
    (hsub ω h.1 h.2).imp (fun h' => ⟨h.1, h'⟩) (fun h' => ⟨h.1, h'⟩)
  have hV : 4 ≤ (l : ℝ) ^ 2 := by nlinarith
  have hV0 : 0 < (l : ℝ) ^ 2 := by linarith
  have hx : 0 ≤ ((l : ℝ) ^ 2) ^ (-D) := Real.rpow_nonneg hV0.le _
  refine (measure_mono hsub').trans ((measure_union_le _ _).trans ((add_le_add h1 h2).trans ?_))
  rw [← add_mul, ← ENNReal.ofReal_add hx hx]
  gcongr ENNReal.ofReal ?_ * _
  rw [show -(D - 5) = -D + 5 by ring, Real.rpow_add hV0]
  have h5 : (2 : ℝ) ≤ ((l : ℝ) ^ 2) ^ (5 : ℝ) := by
    calc (2 : ℝ) ≤ (l : ℝ) ^ 2 := by linarith
      _ = ((l : ℝ) ^ 2) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have := mul_le_mul_of_nonneg_left h5 hx
  linarith

/-! ### The empirical comparison and the analytic gap at a return -/

/-- (9.2) at the incoming trace of the return `ret(p + 1)`, from (18.4) [re:masses] with the
jump ranks `⌈κ_{i+1}⌉`. -/
private theorem inner_empPart (gp : GuardPar) (hgp : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac)
    (aH D ρ₀ Cj e : ℝ) (hD : 0 < D) (hρ : 0 < ρ₀ ∧ ρ₀ ≤ 1 / 2) (he : 0 < e) :
    ∃ cp δj : ℝ, 0 < cp ∧ cp ≤ 1 / 2 ∧ 0 < δj ∧
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (R : LegRun l n Ωs)
      (Ng : ℝ) (m : ℂ) (κ : ℕ → ℝ) (A : Set (GridSpace (Site l) n Ωs)),
      R.OK → (∀ i, RunHyps (R.leg i) gp aH Ng N0 AF D) → pVol l * (R.leg 0).γ ≤ cp →
      (∀ i, 0 ≤ κ i) → (∑ i ∈ Finset.Icc 1 R.J, κ i) * (R.leg 0).γ ≤ δj →
      (R.J : ℝ) ≤ pVol l / 100 → MeasurableSet[gridPast (R.ret 0)] A →
      (∀ ω ∈ A, ∀ a, ‖(R.datAt ω 0 (R.ret 0)).ν a - m‖ ≤ e / 4) →
      ∃ bad : Set (GridSpace (Site l) n Ωs), CondFail l (gridMeasure P) A bad D ∧
        ∀ ω ∈ A, ω ∉ bad → ∀ p < R.J, R.AliveTo ω p (R.ret (p + 1)) →
          (∀ i < p, ∀ (x₀ y₀ : ZMod l) (Rr : ℕ),
            ρ₀ * ellOf (R.datAt ω i (R.ret (i + 1))) ≤ Rr →
            Real.sqrt (∑ a ∈ sqrW x₀ y₀ Rr, ‖(R.datAt ω (i + 1) (R.ret (i + 1))).ν a -
              (R.datAt ω i (R.ret (i + 1))).ν a‖ ^ 2) ≤
              Cj * (κ (i + 1) * (R.leg 0).γ) * Rr) →
          EmpErr (R.datAt ω p (R.ret (p + 1))) m ρ₀ e := by
  obtain ⟨Cs, hCs, cvol, hcvol, AF0, hM⟩ := masses_returns' gp hgp aH D ρ₀ |Cj| hD hρ
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = min (1 / 2) (min cvol (e / (8 * Cs))) := ⟨_, rfl⟩
  have hu0 : 0 < u := by
    rw [hu]; exact lt_min (by norm_num) (lt_min hcvol (by positivity))
  have hu2 : u ≤ 1 / 2 := by rw [hu]; exact min_le_left _ _
  have huv : u ≤ cvol := by rw [hu]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hue : u ≤ e / (8 * Cs) := by rw [hu]; exact (min_le_right _ _).trans (min_le_right _ _)
  have huu : u ^ 2 ≤ u := by
    rw [sq]
    exact mul_le_of_le_one_right hu0.le (by linarith)
  refine ⟨u ^ 2, e / (8 * Cs), by positivity, huu.trans hu2, by positivity, AF0,
    fun AF hAF => ?_⟩
  obtain ⟨N0, hN0⟩ := hM AF hAF
  refine ⟨N0, ?_⟩
  intro l _ n Ωs _ P _ R Ng m κ A hR hH hcp hκ hsum hJp hAm hA0
  have hγ : 0 < (R.leg 0).γ := (hH 0).2.2.2.2.1.1
  have hPγ : pVol l * (R.leg 0).γ ≤ u := hcp.trans huu
  have hvol : pVol l ≤ cvol / (R.leg 0).γ := by
    rw [le_div_iff₀ hγ]; exact hPγ.trans huv
  have key := hN0 l n Ωs P R Ng (e / 4) m (fun i => ⌈κ (i + 1)⌉₊)
    (fun i => {ω | ∀ (x₀ y₀ : ZMod l) (Rr : ℕ),
      ρ₀ * ellOf (R.datAt ω i (R.ret (i + 1))) ≤ Rr →
      Real.sqrt (∑ a ∈ sqrW x₀ y₀ Rr, ‖(R.datAt ω (i + 1) (R.ret (i + 1))).ν a -
        (R.datAt ω i (R.ret (i + 1))).ν a‖ ^ 2) ≤
        |Cj| * ((⌈κ (i + 1)⌉₊ : ℝ) * (R.leg 0).γ) * Rr}) A hR hH hvol
    (fun i => uniform_jump_meas R hR gp aH Ng N0 AF D hH ρ₀ |Cj| (fun i => ⌈κ (i + 1)⌉₊) i)
    (fun _ _ h => h) hAm hA0
  refine ⟨_, key, fun ω _ hnot p hp hal hjmp => ?_⟩
  have hS := inner_rankSum κ hκ hγ hp.le hsum hJp hPγ
  have hsqrt : Real.sqrt (pVol l * (R.leg 0).γ) ≤ u :=
    (Real.sqrt_le_sqrt hcp).trans_eq (Real.sqrt_sq hu0.le)
  have hbound : e / 4 + Cs * (Real.sqrt (pVol l * (R.leg 0).γ) +
      (∑ i' ∈ Finset.range p, (⌈κ (i' + 1)⌉₊ : ℝ)) * (R.leg 0).γ) ≤ e := by
    have h1 : Cs * u ≤ e / 8 := by
      have h := (le_div_iff₀ (show 0 < 8 * Cs by positivity)).1 hue
      linarith
    have h2 : Cs * (e / (8 * Cs)) = e / 8 := by field_simp
    have h3 : Cs * (Real.sqrt (pVol l * (R.leg 0).γ) +
        (∑ i' ∈ Finset.range p, (⌈κ (i' + 1)⌉₊ : ℝ)) * (R.leg 0).γ) ≤
        Cs * (u + (e / (8 * Cs) + u / 100)) :=
      mul_le_mul_of_nonneg_left (add_le_add hsqrt hS) hCs.le
    have h4 : Cs * (u + (e / (8 * Cs) + u / 100)) =
        Cs * u + Cs * (e / (8 * Cs)) + Cs * u / 100 := by ring
    linarith
  have hE : EmpErr (R.datAt ω p (R.ret (p + 1))) m ρ₀ (e / 4 + Cs *
      (Real.sqrt (pVol l * (R.leg 0).γ) +
        (∑ i' ∈ Finset.range p, (⌈κ (i' + 1)⌉₊ : ℝ)) * (R.leg 0).γ)) := by
    by_contra h
    refine hnot ⟨p, hp.le, R.ret (p + 1), (hR.1 (Nat.lt_succ_self p)).le, le_rfl,
      fun i' hi' => ?_, hal, h⟩
    intro x₀ y₀ Rr hRr
    refine (hjmp i' hi' x₀ y₀ Rr hRr).trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    exact mul_le_mul (le_abs_self _) (mul_le_mul_of_nonneg_right (Nat.le_ceil _) hγ.le)
      (mul_nonneg (hκ _) hγ.le) (abs_nonneg _)
  exact fun x₀ y₀ Rr hRr =>
    (hE x₀ y₀ Rr hRr).trans (mul_le_mul_of_nonneg_right hbound (Nat.cast_nonneg _))

/-- The gap at most `3/32` at the incoming trace of the return `ret(p + 1)`, from gap `1/32` at
the start: for `q ≤ 3/32` by the incoming bound `q`, else by line 2 of (6.23) along the legs. -/
private theorem inner_gapPart (gp : GuardPar) (hgp : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac)
    (hq8 : gp.q ≤ 1 / 8) (aH D Cj : ℝ) (hD : 0 < D) :
    ∃ cp δj : ℝ, 0 < cp ∧ 0 < δj ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (R : LegRun l n Ωs)
      (Ng : ℝ) (κ : ℕ → ℝ) (A : Set (GridSpace (Site l) n Ωs)),
      R.OK → (∀ i, RunHyps (R.leg i) gp aH Ng N0 AF D) → pVol l * (R.leg 0).γ ≤ cp →
      (∀ i, 0 ≤ κ i) → (∑ i ∈ Finset.Icc 1 R.J, κ i) * (R.leg 0).γ ≤ δj →
      (R.J : ℝ) ≤ pVol l / 100 → (R.J : ℝ) + 1 ≤ (l : ℝ) ^ 2 →
      (∀ i < R.J, 1 ≤ (R.leg (i + 1)).t 0 - (R.leg i).t 0) →
      MeasurableSet[gridPast (R.ret 0)] A →
      (∀ ω ∈ A, OpNormLe (R.legQ ω 0 (R.ret 0)) (1 / 32)) →
      ∃ bad : Set (GridSpace (Site l) n Ωs), CondFail l (gridMeasure P) A bad D ∧
        ∀ ω ∈ A, ω ∉ bad → ∀ p < R.J, R.AliveTo ω p (R.ret (p + 1)) →
          (∀ i < p, OpNormLe (R.legQ ω (i + 1) (R.ret (i + 1)) - R.legQ ω i (R.ret (i + 1)))
            (Cj * (κ (i + 1) * (R.leg 0).γ))) →
          OpNormLe (R.legQ ω p (R.ret (p + 1))) gp.q →
          OpNormLe (R.legQ ω p (R.ret (p + 1))) (3 / 32) := by
  by_cases hq : gp.q ≤ 3 / 32
  · refine ⟨1, 1, one_pos, one_pos, 0, fun AF _ => ⟨0, ?_⟩⟩
    intro l _ n Ωs _ P _ R Ng κ A _ _ _ _ _ _ _ _ _ _
    refine ⟨∅, by simp [CondFail], fun ω _ _ p _ _ _ h => ?_⟩
    exact inner_opNorm_mono h (by rw [abs_of_pos hgp.1]; exact hq)
  rw [not_le] at hq
  obtain ⟨Cs, CG, hCs, hCG, hGap⟩ := legs_gapLine gp hgp aH D 1 |Cj| hD one_pos (abs_nonneg _)
  obtain ⟨AF0, hGap⟩ := hGap (1 / 32) (by norm_num) (by linarith)
  have hJ0 : 0 < gp.J := by linarith [hgp.2.2.1]
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = min (min (1 / 2) (1 / (64 * CG)))
      (min (1 / (64 * (Cs * gp.J))) (1 / (128 * (|Cj| + 1)))) := ⟨_, rfl⟩
  have hu0 : 0 < u := by
    rw [hu]
    exact lt_min (lt_min (by norm_num) (by positivity)) (lt_min (by positivity) (by positivity))
  have hu2 : u ≤ 1 / 2 := by rw [hu]; exact (min_le_left _ _).trans (min_le_left _ _)
  have huG : u ≤ 1 / (64 * CG) := by rw [hu]; exact (min_le_left _ _).trans (min_le_right _ _)
  have huS : u ≤ 1 / (64 * (Cs * gp.J)) := by
    rw [hu]; exact (min_le_right _ _).trans (min_le_left _ _)
  have huj : u ≤ 1 / (128 * (|Cj| + 1)) := by
    rw [hu]; exact (min_le_right _ _).trans (min_le_right _ _)
  have huu : u ^ 2 ≤ u := by
    rw [sq]
    exact mul_le_of_le_one_right hu0.le (by linarith)
  refine ⟨u ^ 2, 1 / (128 * (|Cj| + 1)), by positivity, by positivity, AF0, fun AF hAF => ?_⟩
  obtain ⟨N0, hN0⟩ := hGap AF hAF
  refine ⟨N0, ?_⟩
  intro l _ n Ωs _ P _ R Ng κ A hR hH hcp hκ hsum hJp hJl hgaps hAm hA0
  have hγ : 0 < (R.leg 0).γ := (hH 0).2.2.2.2.1.1
  have key := hN0 l n Ωs P R Ng (fun i => ⌈κ (i + 1)⌉₊)
    (fun i => {ω | OpNormLe (R.legQ ω (i + 1) (R.ret (i + 1)) - R.legQ ω i (R.ret (i + 1)))
      (|Cj| * ((⌈κ (i + 1)⌉₊ : ℝ) * (R.leg 0).γ))}) A hR hH hJl hgaps
    (fun i => inner_qJump_meas R hR hH i _) (fun _ _ h => h) hAm hA0
  refine ⟨_, key, fun ω _ hnot p hp hal hjmp _ => ?_⟩
  have hPγ : pVol l * (R.leg 0).γ ≤ u := hcp.trans huu
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
  have hp1 : 1 ≤ pVol l := by
    unfold pVol
    have := Real.log_nonneg (one_le_pow₀ (n := 2) hl1)
    linarith
  have hsqrtP : Real.sqrt (pVol l * (R.leg 0).γ) ≤ u :=
    (Real.sqrt_le_sqrt hcp).trans_eq (Real.sqrt_sq hu0.le)
  have hsqrtγ : Real.sqrt (R.leg 0).γ ≤ u :=
    (Real.sqrt_le_sqrt (le_mul_of_one_le_left hγ.le hp1)).trans hsqrtP
  have hS := inner_rankSum κ hκ hγ hp.le hsum hJp hPγ
  have hS0 : 0 ≤ (∑ i' ∈ Finset.range p, (⌈κ (i' + 1)⌉₊ : ℝ)) * (R.leg 0).γ :=
    mul_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) hγ.le
  have hΔ : 0 ≤ gridTime (R.leg 0).g (R.ret (p + 1)) - gridTime (R.leg 0).g (R.ret 0) :=
    sub_nonneg.2 (Spatial.empiricalStep_time_mono _ (hR.1.monotone (Nat.zero_le _)))
  set E := Real.exp (-(gridTime (R.leg 0).g (R.ret (p + 1)) - gridTime (R.leg 0).g (R.ret 0)))
    with hEd
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hE1 : E ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  set X := gp.q ^ 2 + Cs * gp.J * Real.sqrt (R.leg 0).γ with hXd
  have hX0 : 0 ≤ X := by positivity
  have hX : X ≤ 1 / 32 := by
    have h1 : gp.q ^ 2 ≤ (1 / 8) ^ 2 := pow_le_pow_left₀ hgp.1.le hq8 2
    have h2 : Cs * gp.J * Real.sqrt (R.leg 0).γ ≤ 1 / 64 := by
      have h := (le_div_iff₀ (show 0 < 64 * (Cs * gp.J) by positivity)).1 huS
      have := mul_le_mul_of_nonneg_left hsqrtγ (show 0 ≤ Cs * gp.J by positivity)
      linarith
    rw [hXd]
    norm_num at h1
    linarith
  have hG : CG * Real.sqrt (pVol l * (R.leg 0).γ) ≤ 1 / 64 := by
    have h := (le_div_iff₀ (show 0 < 64 * CG by positivity)).1 huG
    have := mul_le_mul_of_nonneg_left hsqrtP hCG.le
    linarith
  have hJ : |Cj| * (∑ i' ∈ Finset.range p, (⌈κ (i' + 1)⌉₊ : ℝ)) * (R.leg 0).γ ≤ 1 / 64 := by
    have h1 : (∑ i' ∈ Finset.range p, (⌈κ (i' + 1)⌉₊ : ℝ)) * (R.leg 0).γ ≤
        2 * (1 / (128 * (|Cj| + 1))) := by
      have : 0 ≤ 1 / (128 * (|Cj| + 1)) := by positivity
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg Cj)
    have h3 : |Cj| * (2 * (1 / (128 * (|Cj| + 1)))) ≤ 1 / 64 := by
      have h4 : |Cj| * (2 * (1 / (128 * (|Cj| + 1)))) = |Cj| / (|Cj| + 1) * (1 / 64) := by
        field_simp
        ring
      rw [h4]
      have h5 : |Cj| / (|Cj| + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      linarith
    rw [mul_assoc]
    exact h2.trans h3
  have hJ0' : 0 ≤ |Cj| * (∑ i' ∈ Finset.range p, (⌈κ (i' + 1)⌉₊ : ℝ)) * (R.leg 0).γ := by
    rw [mul_assoc]
    exact mul_nonneg (abs_nonneg _) hS0
  have hb : OpNormLe (R.legQ ω p (R.ret (p + 1)))
      (E * (1 / 32) + (1 - E) * X + CG * Real.sqrt (pVol l * (R.leg 0).γ) +
        |Cj| * (∑ i' ∈ Finset.range p, (⌈κ (i' + 1)⌉₊ : ℝ)) * (R.leg 0).γ) := by
    by_contra h
    refine hnot ⟨p, hp.le, R.ret (p + 1), (hR.1 (Nat.lt_succ_self p)).le, le_rfl,
      fun i' hi' => ?_, hal, h⟩
    refine inner_opNorm_mono (hjmp i' hi') ?_
    rw [abs_mul, abs_of_nonneg (mul_nonneg (hκ _) hγ.le)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Nat.le_ceil _) hγ.le)
      (abs_nonneg _)
  refine inner_opNorm_mono hb ?_
  have h1 : 0 ≤ (1 - E) * X := mul_nonneg (by linarith) hX0
  have h2 : (1 - E) * X ≤ (1 - E) * (1 / 32) := mul_le_mul_of_nonneg_left hX (by linarith)
  have h3 : 0 ≤ CG * Real.sqrt (pVol l * (R.leg 0).γ) := by positivity
  rw [abs_of_nonneg (by linarith)]
  linarith

/-! ### The comparison -/

/-- The comparison with arbitrary jump charges. -/
theorem inner_compareStmt' : CompareStmt' := by
  refine ⟨834, ?_⟩
  intro gp aH _ _ ρ₀ D _ _ _ _ _ _ _ Hn _ Cj _ _ _ _ hgp _ hρ hD _ _ _ _ _ _ _ _
  obtain ⟨hq0, hq8, hJ1, hAc⟩ := hgp
  have hgp' : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac := ⟨hq0, by linarith, hJ1, hAc⟩
  have hD0 : 0 < D := by linarith
  intro C1 Rs hC1 hRs e he
  obtain ⟨cpE, δE, hcpE, hcpE2, hδE, AFE, hE⟩ := inner_empPart gp hgp' aH D ρ₀ Cj e hD0 hρ he
  obtain ⟨cpG, δG, hcpG, hδG, AFG, hG⟩ := inner_gapPart gp hgp' hq8 aH D Cj hD0
  refine ⟨e / 4, min cpE cpG, min δE δG, by positivity, lt_min hcpE hcpG, lt_min hδE hδG,
    max AFE AFG, fun AF hAF => ?_⟩
  obtain ⟨N1, hE⟩ := hE AF ((le_max_left _ _).trans hAF)
  obtain ⟨N2, hG⟩ := hG AF ((le_max_right _ _).trans hAF)
  refine ⟨max N1 N2, ?_⟩
  intro l _ n Ωs _ P _ R Ng cg _ m A κ hR hH _ hlog hT1 hstep hTJ hγl hcp hκ hsum _ hAm hent
  obtain ⟨hγ, hγ1, -⟩ := (hH 0).2.2.2.2.1
  have hret : StrictMono R.ret := hR.1
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
  have hp1 : 1 ≤ pVol l := by
    unfold pVol
    have := Real.log_nonneg (one_le_pow₀ (n := 2) hl1)
    linarith
  have hγh : (R.leg 0).γ ≤ 1 / 2 :=
    (le_mul_of_one_le_left hγ.le hp1).trans (hcp.trans ((min_le_left _ _).trans hcpE2))
  have hl2 : (2 : ℝ) ≤ l := by
    refine le_trans ?_ hγl
    rw [le_div_iff₀ hγ]
    linarith
  have hT0 : 0 ≤ tN R 0 :=
    (Real.log_nonneg (by rw [le_div_iff₀ hγ]; linarith)).trans hlog
  obtain ⟨hTi, hTgap⟩ := inner_timeRows (tN R) R.J hC1 hRs hT0 hT1 hstep
  have hJp : (R.J : ℝ) ≤ pVol l / 100 := by
    rcases Nat.eq_zero_or_pos R.J with h0 | h0
    · rw [h0, Nat.cast_zero]
      linarith
    · exact (hTi R.J h0 le_rfl).2.trans hTJ
  have hJl : (R.J : ℝ) + 1 ≤ (l : ℝ) ^ 2 := by
    have h := uniform_returns_le l C1 Rs (tN R 0) (tN R) R.J (by linarith) hT0 hT1 hRs hstep hTJ
    exact h.trans (le_self_pow₀ hl1 two_ne_zero)
  have hgaps : ∀ i < R.J, 1 ≤ (R.leg (i + 1)).t 0 - (R.leg i).t 0 := by
    intro i hi
    have htime : ∀ i, (R.leg i).t 0 = tN R i := fun i => by
      unfold Run.t tN
      rw [(hR.2.2.1 i).2.2.2.1, hR.2.1 i, Nat.add_zero]
    rw [htime, htime]
    exact hTgap i hi
  obtain ⟨B1, hB1, h1⟩ := hE l n Ωs P R Ng m κ A hR
    (fun i => inner_runHyps_mono (hH i) (le_max_left _ _)) (hcp.trans (min_le_left _ _)) hκ
    (hsum.trans (min_le_left _ _)) hJp hAm (fun ω hω => (hent ω hω).2)
  obtain ⟨B2, hB2, h2⟩ := hG l n Ωs P R Ng κ A hR
    (fun i => inner_runHyps_mono (hH i) (le_max_right _ _)) (hcp.trans (min_le_right _ _)) hκ
    (hsum.trans (min_le_right _ _)) hJp hJl hgaps hAm (fun ω hω => (hent ω hω).1.1)
  refine inner_union (gridMeasure P) l hl2 hB1 hB2 fun ω hω hbad => ?_
  obtain ⟨i, hi, hreach, hUG, hTr, hfail⟩ := hbad
  rw [Finset.mem_Icc] at hi
  obtain ⟨p, rfl⟩ : ∃ p, i = p + 1 := ⟨i - 1, by omega⟩
  have hp : p < R.J := by omega
  by_contra hnot
  rw [not_or] at hnot
  have hal := inner_alive R hret hp hreach
  have hUp := hUG (p + 1) (by omega) le_rfl
  refine hfail ⟨?_, ?_⟩
  · refine h1 ω hω hnot.1 p hp hal fun i' hi' => ?_
    have h := hTr (i' + 1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at h
    exact h.2.2.2.2.2.2.1
  · refine h2 ω hω hnot.2 p hp hal (fun i' hi' => ?_) hUp.2.1.1
    have h := hTr (i' + 1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at h
    exact h.2.2.2.1

end Anderson2D.Inner
