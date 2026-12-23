module

public import Anderson2D.Unif.LegRecovery

/-!
# The amplitude on the plateau of a leg

The recovery of §9.2 at one order with a fixed weight, from the plateau of the high weight on: the
terminal amplitude does not depend on the size of the starting data.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif
open Anderson2D.Lists
open Anderson2D.Probe
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Anderson2D.Trans

/-- The schedule at the single order `k` with the fixed weight `δ_k` and the amplitude (9.19)
[eq-B19-19-707] from the time `i` on. -/
def legPlateau_sched (k : ℕ) (δk i A0 Ap lamA lamOp : ℝ) : Schedule where
  k := k
  orders := {k}
  dw := fun _ _ => δk
  A := fun s => AWeight A0 Ap lamA i (max s i)
  lamOp := lamOp

/-! ### The schedule of a leg -/

/-- The cap `A(0) ≤ A∘ + A₊` of the schedule of (9.18)–(9.19) at every entrance `i`. -/
private theorem legPlateau_cap (k : ℕ) (δk i A0 Ap lamA lamOp : ℝ) (hAp : 0 ≤ Ap)
    (hlam : 0 ≤ lamA) : (legPlateau_sched k δk i A0 Ap lamA lamOp).A 0 ≤ A0 + Ap := by
  change A0 + Ap * Real.exp (-(lamA * (max 0 i - i))) ≤ A0 + Ap
  have h1 : Real.exp (-(lamA * (max 0 i - i))) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [le_max_right 0 i])
  nlinarith [mul_le_mul_of_nonneg_left h1 hAp]

/-- The schedule at one order is valid. -/
theorem legPlateau_valid (k : ℕ) (δk i A0 Ap lamA lamOp : ℝ) (hk : 600 ≤ k) (hδk : 0 < δk)
    (hA0 : 1 ≤ A0) (hAp : 0 ≤ Ap) (hlam : 0 ≤ lamA) (hl : 0 < lamOp ∧ lamOp ≤ 1) :
    (legPlateau_sched k δk i A0 Ap lamA lamOp).Valid δk A0 := by
  have hv := legSched_valid k δk 1 2 i A0 Ap lamA lamOp hk hδk ⟨one_pos, le_rfl⟩ hA0 hAp hlam hl
  obtain ⟨h1, -, h3, -, -, -, h7, h8, h9, h10, h11, h12, h13⟩ := hv
  exact ⟨h1, Or.inl rfl, h3, fun _ => rfl, fun m hm hne => absurd (Finset.mem_singleton.1 hm) hne,
    fun m hm hne => absurd (Finset.mem_singleton.1 hm) hne, h7, h8, h9, h10, h11, h12, h13⟩

/-- The `D₁`-doubling (7.18) of the amplitude (9.19) of a leg, at every entrance `i`. -/
private theorem legPlateau_doubling (k : ℕ) (δk i A0 Ap lamA lamOp D1 : ℝ)
    (hA0 : 0 ≤ A0) (hAp : 0 ≤ Ap) (hlam : 0 ≤ lamA) (hD : lamA * D1 ≤ Real.log 2) :
    ∀ t t' : ℝ, t ≤ t' → t' - t ≤ D1 →
      (legPlateau_sched k δk i A0 Ap lamA lamOp).A t ≤
        2 * (legPlateau_sched k δk i A0 Ap lamA lamOp).A t' := by
  intro t t' htt hD1
  refine AWeight_doubling A0 Ap lamA D1 i (max t i) (max t' i) hA0 hAp hlam hD ?_
  have : max t' i - max t i ≤ t' - t := by
    rcases le_total t i with h | h <;> rcases le_total t' i with h' | h' <;>
      simp [h, h'] <;> linarith
  linarith

/-- The amplitude (9.19) at `(11A∘/10, 11A₊/10)` is `11/10` times the amplitude at `(A∘, A₊)`. -/
private theorem legPlateau_A11 (k : ℕ) (δk i A0 Ap lamA lamOp s : ℝ) :
    (legPlateau_sched k δk i (11 * A0 / 10) (11 * Ap / 10) lamA lamOp).A s =
      11 / 10 * (legPlateau_sched k δk i A0 Ap lamA lamOp).A s := by
  change AWeight _ _ _ _ _ = 11 / 10 * AWeight _ _ _ _ _
  unfold AWeight
  ring

/-- One step of the amplitude (9.19): `A(a) ≤ e^{λ_A(b − a)}A(b)` for `a ≤ b`. -/
private theorem legPlateau_A_step (k : ℕ) (δk i A0 Ap lamA lamOp a b : ℝ) (hA0 : 0 ≤ A0)
    (hAp : 0 ≤ Ap) (hlam : 0 ≤ lamA) (hab : a ≤ b) :
    (legPlateau_sched k δk i A0 Ap lamA lamOp).A a ≤
      Real.exp (lamA * (b - a)) * (legPlateau_sched k δk i A0 Ap lamA lamOp).A b := by
  change A0 + Ap * Real.exp (-(lamA * (max a i - i))) ≤
    Real.exp (lamA * (b - a)) * (A0 + Ap * Real.exp (-(lamA * (max b i - i))))
  have hm : max b i - max a i ≤ b - a := by
    rcases le_total a i with h | h <;> rcases le_total b i with h' | h' <;>
      simp [h, h'] <;> linarith
  have hm0 : max a i ≤ max b i := max_le_max hab le_rfl
  have h1 : 1 ≤ Real.exp (lamA * (b - a)) := Real.one_le_exp (by nlinarith)
  have h2 : Real.exp (-(lamA * (max a i - i))) ≤
      Real.exp (lamA * (b - a)) * Real.exp (-(lamA * (max b i - i))) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  nlinarith [mul_le_mul_of_nonneg_left h2 hAp, mul_le_mul_of_nonneg_right h1 hA0]

/-- The amplitude (9.19) of a leg lies in `[A∘, A∘ + A₊]`. -/
private theorem legPlateau_A_bounds (k : ℕ) (δk i A0 Ap lamA lamOp s : ℝ) (hAp : 0 ≤ Ap)
    (hlam : 0 ≤ lamA) :
    A0 ≤ (legPlateau_sched k δk i A0 Ap lamA lamOp).A s ∧
      (legPlateau_sched k δk i A0 Ap lamA lamOp).A s ≤ A0 + Ap := by
  change A0 ≤ A0 + Ap * Real.exp (-(lamA * (max s i - i))) ∧
    A0 + Ap * Real.exp (-(lamA * (max s i - i))) ≤ A0 + Ap
  have h1 : Real.exp (-(lamA * (max s i - i))) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [le_max_right s i])
  exact ⟨by nlinarith [Real.exp_pos (-(lamA * (max s i - i)))],
    by nlinarith [mul_le_mul_of_nonneg_left h1 hAp]⟩

/-! ### The scalar inequalities of the closure at the internal stop -/

/-- The overshoot at an internal stop of §9.2.2 [sc-B19-4]: one alive step at `λ_AΔ ≤ 1/32`
with overshoot `ε ≤ 1/16` stays below `(11/10)²A(t_σ)²`, since `A(t_{σ−1}) ≤ e^{λ_AΔ}A(t_σ)`
gives `A(t_{σ−1})² + ε ≤ (121/100)A(t_σ)²`. -/
private theorem legPlateau_C1 {x ε A B : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 32) (hε : ε ≤ 1 / 16)
    (hA : 1 ≤ A) (hB0 : 0 ≤ B) (hB : B ≤ Real.exp x * A) : B ^ 2 + ε ≤ 121 / 100 * A ^ 2 := by
  have he := Real.abs_exp_sub_one_le (x := x) (by rw [abs_of_nonneg hx0]; linarith)
  rw [abs_of_nonneg hx0] at he
  have he' : Real.exp x ≤ 17 / 16 := by
    have := (abs_le.1 he).2
    linarith
  have hB' : B ≤ 17 / 16 * A := hB.trans (mul_le_mul_of_nonneg_right he' (by linarith))
  have hB2 : B ^ 2 ≤ (17 / 16 * A) ^ 2 := pow_le_pow_left₀ hB0 hB' 2
  nlinarith

/-- The smoothing at an internal stop of §9.2.2 [sc-B19-4]: a factor `θ ≤ 1/2` absorbs the
factor `121/100` of the improvement schedule, `θ(121/100)X ≤ X` for `X ≥ 0`. -/
private theorem legPlateau_C2 {θ X : ℝ} (hθ : θ ≤ 1 / 2) (hX : 0 ≤ X) :
    θ * (121 / 100 * X) ≤ X := by
  nlinarith

/-! ### Transfers between schedules -/

/-- (7.1)–(7.2) pass to a schedule with fewer orders, the same weights on them, a larger
global amplitude and a dominating bound `L(s)Λ_s`, for nonnegative masses. -/
private theorem legPlateau_matrixBounds_sub {l : ℕ} [NeZero l] {sc sc' : Schedule} {d : RespData l}
    {s : ℝ} {G : Spatial.CellGrid l} (hord : sc'.orders ⊆ sc.orders)
    (hdw : ∀ m ∈ sc'.orders, sc'.dw m s = sc.dw m s) (hA : sc.A s ^ 2 ≤ sc'.A s ^ 2)
    (hb : ∀ x, sc.Lfun s * sc.Lam d.mass s x ≤ sc'.Lfun s * sc'.Lam d.mass s x)
    (hc : ∀ a, 0 ≤ d.mass a) (hM : MatrixBounds sc d s G) : MatrixBounds sc' d s G := by
  obtain ⟨h1, h2⟩ := hM
  refine ⟨fun m hm => ?_, fun S hS => ⟨fun x => ?_, fun I x m hm => ?_⟩⟩
  · rw [hdw m hm]
    exact h1 m (hord hm)
  · exact ((h2 S hS).1 x).trans
      (mul_le_mul_of_nonneg_right hA (continuationTheoremSteps_wNorm_nonneg _ hc x))
  · rw [hdw m hm]
    exact ((h2 S hS).2 I x m (hord hm)).trans (hb _)

/-- The local tests (7.17) pass to a schedule with fewer orders, the same weights on them and a
dominating bound `θ'L(s)Λ_s`. -/
private theorem legPlateau_localTests_sub {l : ℕ} [NeZero l] {sc sc' : Schedule} {d : RespData l}
    {s C₀ θ θ' : ℝ} (hord : sc'.orders ⊆ sc.orders)
    (hdw : ∀ m ∈ sc'.orders, sc'.dw m s = sc.dw m s)
    (hb : ∀ x, θ * sc.Lfun s * sc.Lam d.mass s x ≤ θ' * sc'.Lfun s * sc'.Lam d.mass s x)
    (hT : LocalTests sc d s C₀ θ) : LocalTests sc' d s C₀ θ' := by
  intro B hB hdiam x hx S hS
  obtain ⟨h1, h2⟩ := hT B hB hdiam x hx S hS
  refine ⟨h1.trans (hb x), fun m hm => ?_⟩
  rw [hdw m hm]
  exact (h2 m (hord hm)).trans (hb x)

/-! ### State facts -/

/-- A real symmetric base matrix shifted by a real diagonal is Hermitian. -/
private theorem legPlateau_herm {l : ℕ} [NeZero l] {H0 : Matrix (Site l) (Site l) ℂ}
    (hH : RealSym H0) (Z : Site l → ℝ) : (respHam' H0 Z).IsHermitian :=
  hH.1.add (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (Z x)))

/-- A real symmetric base matrix shifted by a real diagonal has real entries. -/
private theorem legPlateau_real {l : ℕ} [NeZero l] {H0 : Matrix (Site l) (Site l) ℂ}
    (hH : RealSym H0) (Z : Site l → ℝ) : ∀ x z, (respHam' H0 Z x z).im = 0 := by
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
theorem legPlateau_state {l : ℕ} [NeZero l] {H0 : Matrix (Site l) (Site l) ℂ}
    (hH : RealSym H0) {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) :
    (∀ a, 0 < (stateData' H0 E γ p).mass a) ∧ 0 < (stateData' H0 E γ p).h ∧
      (∀ a, ∑ b, (stateData' H0 E γ p).P a b = 1) ∧
      (∀ a b, 0 ≤ (stateData' H0 E γ p).D a b) ∧
      ∀ a b, (stateData' H0 E γ p).D a b = (stateData' H0 E γ p).D b a := by
  obtain ⟨ν, q, hν⟩ := hp
  obtain ⟨-, hrf⟩ := rootField_eq' hH hν hγ
  have hm : 0 < (stateData' H0 E γ p).m := by
    change (0 : ℝ) < 1 / γ
    positivity
  have hβ : 0 < (stateData' H0 E γ p).β := by
    change 0 < remVar γ p.2
    unfold remVar
    positivity
  have hpos : IsPositiveRoot (respHam' H0 p.1) E (stateData' H0 E γ p).β
      (stateData' H0 E γ p).ν := by
    change IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) (rootField' H0 E γ p)
    rw [hrf]
    exact hν.1
  have hgap : AnalyticGap (analyticQ (stateData' H0 E γ p).G (stateData' H0 E γ p).β) q := by
    change AnalyticGap (analyticQ (fieldPencil (respHam' H0 p.1) E (remVar γ p.2)
      (rootField' H0 E γ p))⁻¹ (remVar γ p.2)) q
    rw [hrf]
    exact hν.2.2.2
  obtain ⟨hCT, -, -, -, -, hsum, hmass, -⟩ := resp_markov (legPlateau_herm hH p.1)
    (legPlateau_real hH p.1) (stateData' H0 E γ p) hm hβ hpos rfl ⟨hν.2.1, hν.2.2.1⟩ hgap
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

/-! ### Adaptedness of the run and measurability of the node tests -/

section Meas

variable {l : ℕ} [NeZero l]

omit [NeZero l] in
/-- The draw of step `k` is measurable for the past at node `k + 1`. -/
private theorem legPlateau_drawAt {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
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
theorem legPlateau_st {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (r : Run l n Ωs)
    (hguard : ∀ k, MeasurableSet {q : {H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      (Site l → ℝ) | q.2 ∈ respGuardSet' q.1.val r.E r.γ r.gp.q r.gp.J r.gp.Ac r.gp.KV r.gp.K40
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
      legPlateau_drawAt (r.k₀ + m)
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

/-- The ceiling (9.5) started at `i` is the ceiling started at `s` with `H⁺e^{−(s−i)/100}`. -/
private theorem legPlateau_ceil_shift (Hc Hp i s : ℝ) :
    ceilH Hc (Hp * Real.exp (-(s - i) / 100)) s s = ceilH Hc Hp i s := by
  unfold ceilH
  rw [sub_self, neg_zero, zero_div, Real.exp_zero, mul_one]

/-- The node tests (9.5)–(9.6) inside the guard at relative index `j` are measurable at node
`k₀ + j`, through the common stop of the run restarted at `k₀ + j`. -/
theorem legPlateau_nodeMeas {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (r : Run l n Ωs) (sc : Schedule) (G : Spatial.CellGrid l) (C₀ i : ℝ) (low : Finset ℕ)
    (Hc Hp : ℕ → ℝ) (env : ℝ) (hγ : 0 < r.γ) (hbase : r.BaseOK)
    (hz : Measurable[gridPast r.k₀] r.z₀) (j : ℕ) :
    MeasurableSet[gridPast (r.k₀ + j)] {ω | ¬ ((r.st ω j).2 ∈ r.guard ω (r.k₀ + j) ∧
      NodeTests sc (r.dat ω j) (r.t j) i G C₀ low Hc Hp env)} := by
  obtain ⟨-, hroot, hGm⟩ := rootField_smooth' (l := l) r.E r.γ hγ
  have hguard : ∀ k, MeasurableSet {q : {H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      (Site l → ℝ) | q.2 ∈ respGuardSet' q.1.val r.E r.γ r.gp.q r.gp.J r.gp.Ac r.gp.KV r.gp.K40
        ((l : ℝ) ^ 2) 40 r.g k} :=
    fun k => stopRun_guard_measurable r.E r.γ hγ _ _ _ _ _ _ 40 r.g k
  set rj : Run l n Ωs := { r with k₀ := r.k₀ + j, z₀ := fun ω => (r.st ω j).2 } with hrj
  have hbj : rj.BaseOK := ⟨hbase.1.mono (gridPast_mono (Nat.le_add_right _ _)) le_rfl, hbase.2⟩
  have hzj : Measurable[gridPast rj.k₀] rj.z₀ := (legPlateau_st r hguard hbase hz j).1
  have hm := commonBad_measurable l rj sc (fun _ => G) C₀ 0 (-1) low Hc
    (fun j' => Hp j' * Real.exp (-(r.t j - i) / 100)) (fun _ => env) hroot hGm hguard hbj hzj 0
  convert hm using 1
  ext ω
  simp only [Set.mem_ofPred_eq, commonBad]
  have e1 : rj.st ω 0 = (true, (r.st ω j).2) := rfl
  have e2 : rj.dat ω 0 = r.dat ω j := rfl
  have e3 : rj.t 0 = r.t j := rfl
  have e4 : rj.guard ω (rj.k₀ + 0) = r.guard ω (r.k₀ + j) := rfl
  rw [e1, e2, e3, e4]
  have hNT : NodeTests sc (r.dat ω j) (r.t j) (r.t j) G C₀ low Hc
      (fun j' => Hp j' * Real.exp (-(r.t j - i) / 100)) env ↔
      NodeTests sc (r.dat ω j) (r.t j) i G C₀ low Hc Hp env := by
    unfold NodeTests
    simp only [legPlateau_ceil_shift]
  have hMP : ∀ j' ≤ (0 : ℕ), MassPair (rj.dat ω j') (r.dat ω j) (rj.t j') (r.t j) 0 := by
    intro j' hj'
    rw [Nat.le_zero.1 hj', e2, e3]
    intro a
    simp
  have hWC : ∀ j' ≤ (0 : ℕ), r.t j - rj.t j' ≤ -1 →
      WindowComp sc (rj.dat ω j') (r.dat ω j) (rj.t j') (r.t j) := by
    intro j' hj' h
    rw [Nat.le_zero.1 hj', e3] at h
    linarith
  rw [hNT]
  tauto

end Meas

/-! ### Small facts along a run -/

/-- `ℓ_s = h^{−1/2}` of the state at time `s` is `𝔪e^{s/2}`, `𝔪 = 1/γ`. -/
theorem legPlateau_ellOf {l : ℕ} [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ)
    (hγ : 0 < γ) (p : (Site l → ℝ) × ℝ) :
    ellOf (stateData' H0 E γ p) = Spatial.ellAt (1 / γ) p.2 := by
  unfold ellOf Spatial.ellAt
  change 1 / Real.sqrt (remVar γ p.2 / (1 / γ)) = 1 / γ * Real.exp (p.2 / 2)
  have e : remVar γ p.2 / (1 / γ) = (γ * Real.exp (-(p.2 / 2))) ^ 2 := by
    unfold remVar
    rw [mul_pow, ← Real.exp_natCast_mul]
    push_cast
    field_simp
  rw [e, Real.sqrt_sq (by positivity), Real.exp_neg]
  field_simp

/-- `1/h ≤ L²` gives `ℓ = h^{−1/2} ≤ L`. -/
private theorem legPlateau_ell_le {l : ℕ} [NeZero l] (d : RespData l) (h : 1 / d.h ≤ (l : ℝ) ^ 2) :
    ellOf d ≤ l := by
  unfold ellOf
  rw [one_div, ← Real.sqrt_inv, ← one_div]
  calc Real.sqrt (1 / d.h) ≤ Real.sqrt ((l : ℝ) ^ 2) := Real.sqrt_le_sqrt h
    _ = l := Real.sqrt_sq (Nat.cast_nonneg l)

/-- `δ ≤ X^{1/(4k)}` gives `δ^{4k} ≤ X` for `δ, X > 0`, `k ≥ 1`. -/
private theorem legPlateau_pow_le {δ X : ℝ} (hδ : 0 < δ) (hX : 0 < X) {k : ℕ} (hk : 0 < k)
    (h : δ ≤ X ^ (1 / (4 * k : ℝ))) : δ ^ (4 * k) ≤ X := by
  have h1 : δ ^ (4 * k) ≤ (X ^ (1 / (4 * k : ℝ))) ^ (4 * k) :=
    pow_le_pow_left₀ hδ.le h _
  rw [← Real.rpow_natCast (X ^ (1 / (4 * k : ℝ))), ← Real.rpow_mul hX.le] at h1
  have e : 1 / (4 * k : ℝ) * ((4 * k : ℕ) : ℝ) = 1 := by
    push_cast
    field_simp
  rwa [e, Real.rpow_one] at h1

/-- The ceiling (9.5) after its start is at most `H° + H⁺`. -/
theorem legPlateau_ceil_le {Hc Hp i s : ℝ} (hp : 0 ≤ Hp) (hs : i ≤ s) :
    ceilH Hc Hp i s ≤ Hc + Hp := by
  unfold ceilH
  have : Real.exp (-(s - i) / 100) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  nlinarith

/-- The masses `c = hy²` of a state of a run are nonnegative. -/
theorem legPlateau_mass_nonneg {l : ℕ} [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ)
    (E γ : ℝ) (hγ : 0 < γ) (p : (Site l → ℝ) × ℝ) : ∀ a, 0 ≤ (stateData' H0 E γ p).mass a := by
  intro a
  change 0 ≤ remVar γ p.2 / (1 / γ) * (rootField' H0 E γ p a).im ^ 2
  unfold remVar
  positivity

/-- The moving cap of (7.1) at one order `m` of a schedule, from the η-bound at order `m`
(`highClosure_etaBound'`) applied to the restriction of the schedule to `{m}`. -/
private theorem legPlateau_eta_order {l : ℕ} [NeZero l] (sc : Schedule) (d : RespData l) (s : ℝ)
    (m : ℕ) (η : ℕ → ℝ) (Csh w Rs Kst : ℝ)
    (hE : ∀ (sc' : Schedule) (d' : RespData l) (s' : ℝ), sc'.orders = {m} →
      0 < sc'.dw m s' → Kst * sc'.dw m s' ^ (4 * m) ≤ 4 → (∀ a, 0 < d'.mass a) →
      (∀ a, ∑ b, d'.P a b = 1) → (∀ a b, d'.D a b = d'.D b a) →
      Shell d' Csh (2 * m) (4 / sc'.dw m s' ^ (4 * m)) → FarCut d' w Rs →
      EtaBound sc' d' s' η)
    (hdw : 0 < sc.dw m s) (hK : Kst * sc.dw m s ^ (4 * m) ≤ 4) (hc : ∀ a, 0 < d.mass a)
    (hP : ∀ a, ∑ b, d.P a b = 1) (hD : ∀ a b, d.D a b = d.D b a)
    (hSh : ∀ K : ℝ, 0 ≤ K → d.J (2 * m) ≤ K → Shell d Csh (2 * m) K)
    (hJ : sc.dw m s ^ (4 * m) * d.J (2 * m) ≤ 4) (hFar : FarCut d w Rs) :
    Warm.L2cLe d.mass (of fun a b => (((sc.dw m s * d.rho a b) ^ m * d.P a b : ℝ) : ℂ)) (η m) := by
  have hp : 0 < sc.dw m s ^ (4 * m) := pow_pos hdw _
  have hJ' : d.J (2 * m) ≤ 4 / sc.dw m s ^ (4 * m) := by
    rw [le_div_iff₀ hp, mul_comm]
    exact hJ
  exact hE ⟨m, {m}, sc.dw, sc.A, sc.lamOp⟩ d s rfl hdw hK hc hP hD
    (hSh _ (by positivity) hJ') hFar m (Finset.mem_singleton_self m)

/-! ### The second comparison (7.18) along a stopped run -/

/-- A conditional failure bound passes to an event contained in the failure event on `A`. -/
private theorem legPlateau_condFail_mono {l : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A S S' : Set Ω} {D : ℝ} (h : CondFail l μ A S D) (hS : ∀ ω ∈ A, ω ∈ S' → ω ∈ S) :
    CondFail l μ A S' D :=
  le_trans (measure_mono (show A ∩ S' ⊆ A ∩ S from fun ω hω => ⟨hω.1, hS ω hω.1 hω.2⟩)) h

/-- Between two nodes of a run the mass at a site changes by `e^{−(t−t′)}` times the square of
the ratio of `y`, since `h = γ²e^{−t}`. -/
private theorem legPlateau_mass_ratio {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (r : Run l n Ωs) (hγ : 0 < r.γ) (ω : GridSpace (Site l) n Ωs)
    (j j' : ℕ) (a : Site l) (hy : 0 < (r.dat ω j').y a) :
    (r.dat ω j).mass a / (r.dat ω j').mass a =
      Real.exp (-(r.t j - r.t j')) * ((r.dat ω j).y a / (r.dat ω j').y a) ^ 2 := by
  have e1 : (r.dat ω j).mass a =
      r.γ * Real.exp (-r.t j) / (1 / r.γ) * (r.dat ω j).y a ^ 2 := rfl
  have e2 : (r.dat ω j').mass a =
      r.γ * Real.exp (-r.t j') / (1 / r.γ) * (r.dat ω j').y a ^ 2 := rfl
  have e3 : Real.exp (-(r.t j - r.t j')) = Real.exp (-r.t j) / Real.exp (-r.t j') := by
    rw [← Real.exp_sub]
    ring_nf
  rw [e1, e2, e3]
  have := Real.exp_pos (-r.t j')
  field_simp

/-- (7.18) along a stopped run (second comparison): for a window length `D₁ > 0`, from the
stopped (6.1) (`spatial_massDrift_resp'`) and `h_t/h_{t′} = e^{−(t−t′)}`, outside conditional
probability `V^{−D}` every alive node `≤ τ` has `1/2 ≤ y_x(t)/y_x(t′) ≤ 2` against every earlier
node within `D₁`, given the root domain at the alive nodes `≤ τ` on `A`. -/
private theorem legPlateau_window (q J Ac KV K40 aH D D1 : ℝ) (hq : 0 < q ∧ q < 1) (hJ : 1 ≤ J)
    (hA : 1 ≤ Ac) (hD : 0 < D) (hD1 : 0 < D1) :
    ∃ cvol : ℝ, 0 < cvol ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs) (Ng : ℝ)
      (τ : GridSpace (Site l) n Ωs → ℕ) (A : Set (GridSpace (Site l) n Ωs)),
      GridSizes l r.γ r.g Ng r.x N0 AF D → |r.E| ≤ 4 → r.gp = ⟨q, J, Ac, KV, K40⟩ →
      r.BaseOK → (∀ ω, BaseMat (r.H0 ω) aH ((l : ℝ) ^ 2)) → pVol l ≤ cvol / r.γ →
      gridTime r.g n ≤ pVol l → Measurable[gridPast r.k₀] r.z₀ →
      MeasurableSet[gridPast r.k₀] A → r.IsStop τ → r.AliveBefore τ →
      (∀ ω ∈ A, ∀ j ≤ τ ω, (r.st ω j).1 = true →
        ((r.st ω j).2, r.t j) ∈ rootDomain' (r.H0 ω) r.E r.γ) →
      CondFail l (gridMeasure P) A {ω | ∃ j ≤ τ ω, (r.st ω j).1 = true ∧
        ¬ ∀ j' ≤ j, r.t j - r.t j' ≤ D1 → ∀ y,
          1 / 2 ≤ (r.dat ω j).y y / (r.dat ω j').y y ∧
            (r.dat ω j).y y / (r.dat ω j').y y ≤ 2} D := by
  obtain ⟨CY, hCY, hMD⟩ := Spatial.spatial_massDrift_resp' q J Ac KV K40 D hq hJ hA hD
  obtain ⟨AFc, hcap⟩ := i9_capLogIm q ⟨hq.1.le, hq.2⟩ aH
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc0 : 0 < Real.log 2 / (1 + D1) := div_pos hl2 (by linarith)
  refine ⟨((Real.log 2 / (1 + D1)) / (4 * CY * J + 1)) ^ 2, by positivity, max AFc 0,
    fun AF hAF => ?_⟩
  obtain ⟨N1, h1⟩ := hMD AF ((le_max_right _ _).trans hAF)
  obtain ⟨N2, h2⟩ := hcap AF ((le_max_left _ _).trans hAF)
  refine ⟨max N1 N2, ?_⟩
  rintro l _ n Ωs _ P _ ⟨E, γ, gp, g, x, k₀, z₀, H0⟩ Ng τ A hsz hE hgp hbase hbm hvol hgn hz hAm
    hstop halive hroot
  subst hgp
  obtain ⟨hγ, hγ1, hγV, hN, hlN, -, hx, -, hxN⟩ := id hsz
  obtain ⟨-, hmesh10, htr4⟩ := i9_probeSizes hsz
  have hcaps := h2 l n Ωs g H0 E γ Ng x J Ac KV K40 hγ hγ1 hγV ((le_max_right _ _).trans hN)
    hlN hmesh10 hxN hE hbm hgn
  have e1 := h1 l E γ n Ωs P g Ng x k₀ z₀ H0 (Spatial.runFam E γ q J Ac KV K40 g) τ A hγ hγ1 hγV
    ((le_max_left _ _).trans hN) hlN hmesh10 hx htr4 hxN hz hbase.1 hbase.2
    (fun ω k => i9_guard_order (H0 ω) E γ q J Ac KV K40 _ hγ g k) (i9_logV g k₀ hgn) hstop.2
    halive hroot hAm hcaps.1 hcaps.2
  set r : Run l n Ωs := ⟨E, γ, ⟨q, J, Ac, KV, K40⟩, g, x, k₀, z₀, H0⟩ with hr
  have hp1 : 1 ≤ pVol l := by
    have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
    have := Real.log_nonneg (one_le_pow₀ (n := 2) hl1)
    unfold pVol
    linarith
  have hX : pVol l * γ ≤ ((Real.log 2 / (1 + D1)) / (4 * CY * J + 1)) ^ 2 :=
    (le_div_iff₀ hγ).1 hvol
  have hη0 := i9_small2 hCY.le hJ hγ.le hp1 hc0.le hX
  refine legPlateau_condFail_mono e1 fun ω hωA ⟨j, hj, hal, hbad⟩ => ?_
  push Not at hbad
  obtain ⟨j', hj', hD', y, hy'⟩ := hbad
  have hal' : (r.st ω j').1 = true := by
    rcases hj'.eq_or_lt with rfl | hlt
    · exact hal
    · exact (halive ω j' (lt_of_lt_of_le hlt hj)).1
  refine ⟨j', j, hj', hj, hal, fun hmp => ?_⟩
  have hyj := i9_y_pos (hbm ω).1 hγ (hroot ω hωA j hj hal) y
  have hyj' := i9_y_pos (hbm ω).1 hγ (hroot ω hωA j' (hj'.trans hj) hal') y
  have hu : 0 < (r.dat ω j).y y / (r.dat ω j').y y := div_pos hyj hyj'
  have hm := hmp y
  have hratio := legPlateau_mass_ratio r hγ ω j j' y hyj'
  change |Real.log ((r.dat ω j).mass y / (r.dat ω j').mass y) + (r.t j - r.t j')| ≤ _ at hm
  rw [hratio, Real.log_mul (Real.exp_pos _).ne' (pow_pos hu 2).ne', Real.log_exp,
    Real.log_pow] at hm
  have hΔ0 : 0 ≤ r.t j - r.t j' := sub_nonneg.2 (chain_time_mono g (Nat.add_le_add_left hj' k₀))
  have hlog : |2 * Real.log ((r.dat ω j).y y / (r.dat ω j').y y)| ≤ Real.log 2 := by
    have h1 : |2 * Real.log ((r.dat ω j).y y / (r.dat ω j').y y)| ≤
        2 * CY * (Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) * J * γ) + J * Real.sqrt γ) *
          (1 + (r.t j - r.t j')) := by
      refine le_trans (le_of_eq ?_) hm
      congr 1
      push_cast
      ring
    refine h1.trans ?_
    have h2 : 2 * CY * (Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) * J * γ) +
        J * Real.sqrt γ) * (1 + (r.t j - r.t j')) ≤ Real.log 2 / (1 + D1) * (1 + D1) :=
      mul_le_mul hη0 (by linarith) (by linarith) hc0.le
    rwa [div_mul_cancel₀ _ (by linarith : (1 + D1) ≠ 0)] at h2
  rw [abs_le] at hlog
  refine absurd (hy' ?_) (not_lt.2 ?_)
  · rw [← Real.log_le_log_iff (by norm_num) hu, one_div, Real.log_inv]
    linarith [hlog.1]
  · rw [← Real.log_le_log_iff hu (by norm_num)]
    linarith [hlog.2]

/-- Four conditional failure bounds at `D + 2` give the bound at `D` of an event they cover on
`A`, for `V = l² ≥ 4`. -/
private theorem legPlateau_union4 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {l : ℕ}
    {A B S1 S2 S3 S4 : Set Ω} {D : ℝ} (hV : 4 ≤ (l : ℝ) ^ 2) (h1 : CondFail l μ A S1 (D + 2))
    (h2 : CondFail l μ A S2 (D + 2)) (h3 : CondFail l μ A S3 (D + 2))
    (h4 : CondFail l μ A S4 (D + 2))
    (hB : ∀ ω ∈ A, ω ∈ B → ω ∈ S1 ∨ ω ∈ S2 ∨ ω ∈ S3 ∨ ω ∈ S4) : CondFail l μ A B D := by
  have h0 : ∀ D', CondFail l μ A (∅ : Set Ω) D' := fun D' => by
    unfold CondFail
    rw [Set.inter_empty, measure_empty]
    exact bot_le
  exact continuationTheoremSteps_union13 hV h1 h2 h3 h4 (h0 _) (h0 _) (h0 _) (h0 _) (h0 _)
    (h0 _) (h0 _) (h0 _) (h0 _) fun ω hω hb => by
      rcases hB ω hω hb with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))

set_option maxHeartbeats 400000 in
-- the internal stop and the closure at the stop are one argument in one context
/-- The recovery of §9.2 at the single order `k` with a fixed weight `δ_k`: from a start with
the node tests at the amplitude `A∘ + A₊` they hold at every node before the stop with the
amplitude (9.19) [eq-B19-19-707], and `A∘` depends on the ceilings, the order and `δ_k` only. -/
theorem legPlateau_recovery (aH D κm κp mlo mhi b B C₀ Cε : ℝ) (Rst : ℝ → ℝ) (hD : 0 < D)
    (hκ : 0 < κm ∧ κm ≤ 1 / 4 ∧ 4 ≤ κp) (hm : 0 < mlo ∧ mlo ≤ mhi) (hb : 0 < b ∧ b ≤ B)
    (hC₀ : 5 < C₀) (_hCε : 0 < Cε) (_hRst : ∀ w, 1 ≤ Rst w) :
    ∃ Hc : ℕ → ℝ, (∀ j ∈ ({0, 60, 120} : Finset ℕ), 0 < Hc j) ∧
    ∃ Dj : ℕ → ℝ → ℝ,
    ∀ Hp : ℕ → ℝ, (∀ j ∈ ({0, 60, 120} : Finset ℕ), 0 ≤ Hp j) →
    ∀ q J KV K40 : ℝ, 0 < q → q < 1 → 1 ≤ J →
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → 600 ≤ k →
    ∃ W : Finset ℝ, 1 ∈ W ∧ (∀ w ∈ W, 0 < w) ∧
    ∃ δk0 : ℝ, 0 < δk0 ∧ ∀ δk : ℝ, 0 < δk → δk ≤ δk0 →
    ∃ lamOp D1 lamA : ℝ, 0 < lamOp ∧ lamOp ≤ 1 ∧ 0 < lamA ∧
      lamA * D1 ≤ Real.log 2 ∧ ∃ A0 : ℝ, 1 ≤ A0 ∧ ∀ Cin : ℝ, ∃ Ap0 : ℝ, ∀ Ap : ℝ, Ap0 ≤ Ap →
    ∀ gp : GuardPar, gp.q = q → gp.J = J → gp.KV = KV → gp.K40 = K40 → 1 ≤ gp.Ac →
    ∃ cvol : ℝ, 0 < cvol ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs) (Ng i : ℝ)
      (τ : GridSpace (Site l) n Ωs → ℕ) (Gs : ℕ → Spatial.CellGrid l) (env : ℕ → ℝ)
      (A : Set (GridSpace (Site l) n Ωs)),
      RunHyps r gp aH Ng N0 AF D → pVol l ≤ cvol / r.γ → r.IsStop τ → r.AliveBefore τ →
      r.t 0 = i → Real.log (1 / r.γ) ≤ i →
      (∀ j, (Gs j).Comparable (1 / 2) 2 (Spatial.ellAt (1 / r.γ) (r.t j)) ∧
        ∀ I, IsRect (cellSet (Gs j) I)) →
      (∀ j ∈ ({60, 120} : Finset ℕ), ∀ s, 2 * Hc 0 < ceilH (Hc 0) (Hp 0) i s →
        Dj j (Hc 0 + Hp 0) ≤ ceilH (Hc j) (Hp j) i s) →
      MeasurableSet[gridPast r.k₀] A →
      (∀ ω ∈ A, NodeTests (legPlateau_sched k δk i A0 Ap lamA lamOp) (r.dat ω 0) i i (Gs 0) C₀
          {0, 60, 120} Hc Hp (env 0) ∧
        (∀ j ∈ ({0, 60, 120} : Finset ℕ),
          (r.dat ω 0).J j ≤ ceilH (Hc j) (Hp j) i i / 4) ∧
        δk ^ (4 * k) * (r.dat ω 0).J (2 * k) ≤ 1 / 10 ^ 12 ∧
        InitCells (legPlateau_sched k δk i A0 Ap lamA lamOp) (r.dat ω 0) i (Gs 0) Cin) →
      (∀ ω ∈ A, ∀ j < τ ω,
        LegComp (r.dat ω j) (Spatial.ellAt (1 / r.γ) (r.t j)) (Gs j) κm κp mlo mhi b B Cε Rst W ∧
        ∀ a, ‖(r.dat ω j).ν a‖ + 1 / (r.dat ω j).y a ≤ env j) →
      CondFail l (gridMeasure P) A {ω | ∃ j < τ ω,
        ¬ NodeTests (legPlateau_sched k δk i A0 Ap lamA lamOp) (r.dat ω j) (r.t j) i (Gs j) C₀
          {0, 60, 120} Hc Hp (env j)} D := by
  classical
  set low : Finset ℕ := {0, 60, 120} with hlow_def
  have hlow : 0 ∈ low ∧ 60 ∈ low ∧ ∀ j ∈ low, j = 0 ∨ 60 ≤ j := by
    refine ⟨by simp [hlow_def], by simp [hlow_def], fun j hj => ?_⟩
    simp only [hlow_def, Finset.mem_insert, Finset.mem_singleton] at hj
    omega
  -- the shell constant of (6.21) and the low moments
  obtain ⟨Csh, hCsh, hshell⟩ := Spatial.spatial_shell_resp κm κp mlo mhi b B hκ hm hb
  obtain ⟨Hc, hHc, Dj, hLM⟩ := flow_lowMoments' low hlow Csh Cε Rst (D + 2) (by linarith)
  -- the ceilings `H°` are fixed here; the order enters below
  refine ⟨Hc, hHc, Dj, fun Hp hHp q J KV K40 hq0 hq1 hJ1 => ?_⟩
  have hHp0 : 0 ≤ Hp 0 := hHp 0 (by simp [hlow_def])
  have hHp60 : 0 ≤ Hp 60 := hHp 60 (by simp [hlow_def])
  have hHc60 : 0 < Hc 60 := hHc 60 (by simp [hlow_def])
  set K60 : ℝ := Hc 60 + Hp 60 with hK60
  have hK600 : 0 ≤ K60 := by rw [hK60]; linarith
  -- the improvement constants and `k`
  set CB : ℝ := max 1 (KV * C₀ ^ 2) with hCB
  obtain ⟨D60, -, hLT1⟩ := highImprove_localTests' q J K60 KV K40 CB C₀ (1 / 2) 2
    ⟨hq0.le, hq1⟩ hJ1 (le_max_left _ _) (le_max_right _ _) hC₀ ⟨by norm_num, by norm_num⟩
  set H : ℝ := 10 ^ 14 * (1 + J + (1 + D60 ^ 2) * K60) with hH
  obtain ⟨B₀, hB₀, hLT2⟩ := hLT1 H le_rfl
  have hc0 : (0 : ℝ) < 204800 * 64 * B₀ ^ 2 := by
    have : (0 : ℝ) < B₀ := by linarith only [hB₀]
    positivity
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = C4 CB * (512 * H ^ (1 / 4 : ℝ)) ^ 2 + 1 := ⟨_, rfl⟩
  refine ⟨⌊204800 * 64 * B₀ ^ 2 * X⌋₊ + 1, fun k hk hk600 => ?_⟩
  have hk0 : 0 < k := by omega
  have hklow : ∀ j ∈ low, j < k := by
    intro j hj
    simp only [hlow_def, Finset.mem_insert, Finset.mem_singleton] at hj
    omega
  have hkc : C4 CB * (512 * H ^ (1 / 4 : ℝ)) ^ 2 + 1 < k / (204800 * 64 * B₀ ^ 2) := by
    rw [lt_div_iff₀ hc0, ← hX]
    have h1 := Nat.lt_floor_add_one (204800 * 64 * B₀ ^ 2 * X)
    have h2 : ((⌊204800 * 64 * B₀ ^ 2 * X⌋₊ + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
    push_cast at h2
    linarith only [h1, h2]
  obtain ⟨ηi, hηi, hLT3⟩ := hLT2 k hk600 hkc
  obtain ⟨ηs, hηs, hSG1⟩ := highClosure_singleton' q J K60 KV K40 (1 / 2) 2
    ⟨hq0.le, hq1⟩ hJ1 ⟨by norm_num, by norm_num⟩ k hk600
  obtain ⟨Wl, hW1, hWlpos, hLMW⟩ := hLM Hp hHp
  -- the moving caps at order `k`
  obtain ⟨wI, hwI, hEI'⟩ := highClosure_etaBound' k (by omega) ηi (hηi _) Csh hCsh
  obtain ⟨KI, hKI, hEI⟩ := hEI' (Rst wI)
  obtain ⟨wS, hwS, hES'⟩ := highClosure_etaBound' k (by omega) ηs (hηs _) Csh hCsh
  obtain ⟨KS, hKS, hES⟩ := hES' (Rst wS)
  set W : Finset ℝ := Wl ∪ {wI, wS} with hW_def
  have hWm : ∀ w ∈ ({wI, wS} : Finset ℝ), w ∈ W := fun w hw =>
    Finset.mem_union_right _ hw
  have hWpos : ∀ w ∈ W, 0 < w := by
    intro w hw
    rcases Finset.mem_union.1 hw with h | h
    · exact hWlpos w h
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl <;> assumption
  refine ⟨W, Finset.mem_union_left _ hW1, hWpos, ?_⟩
  set δk0 : ℝ := min (1 / 2) (min ((4 / KI) ^ (1 / (4 * k : ℝ))) ((4 / KS) ^ (1 / (4 * k : ℝ))))
    with hδk0_def
  have hδk00 : 0 < δk0 := lt_min (by norm_num) (lt_min (Real.rpow_pos_of_pos (by positivity) _)
    (Real.rpow_pos_of_pos (by positivity) _))
  have hδkI0 : KI * δk0 ^ (4 * k) ≤ 4 := by
    have := legPlateau_pow_le hδk00 (div_pos four_pos hKI) hk0
      ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ hKI] at this
    linarith only [this]
  have hδkS0 : KS * δk0 ^ (4 * k) ≤ 4 := by
    have := legPlateau_pow_le hδk00 (div_pos four_pos hKS) hk0
      ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ hKS] at this
    linarith only [this]
  refine ⟨δk0, hδk00, fun δk hδk0 hδkle => ?_⟩
  have hδkpow : δk ^ (4 * k) ≤ δk0 ^ (4 * k) := pow_le_pow_left₀ hδk0.le hδkle _
  have hδkI : KI * δk ^ (4 * k) ≤ 4 :=
    (mul_le_mul_of_nonneg_left hδkpow hKI.le).trans hδkI0
  have hδkS : KS * δk ^ (4 * k) ≤ 4 :=
    (mul_le_mul_of_nonneg_left hδkpow hKS.le).trans hδkS0
  -- `λ_op` from the global smoothing at `(1/2, 2)` with `ε₀ = 1/64`
  obtain ⟨Bkδ, hBkδ, hsmooth⟩ := highImprove_smooth δk k hk600 hδk0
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
  have hθ0 : 0 ≤ (1 / 64 : ℝ) ^ (1 / 3 : ℝ) + Bkδ * lamOp * (1 + e64) := by positivity
  obtain ⟨D1, hD1, Amin₁, hLT4⟩ := hLT3 δk lamOp hδk0 hl0 hl1
  obtain ⟨Amin₃, hSG2⟩ := hSG1 δk lamOp hδk0 hl0 hl1
  obtain ⟨Amin₂, hLM2⟩ := hLMW q J KV K40 hq0.le hq1 hJ1 (1 / 2) 2 (by norm_num)
    (by norm_num) k δk lamOp hk600 hklow hδk0 hl0 hl1
  set lamA : ℝ := Real.log 2 / (2 * D1) with hlamA
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlamA0 : 0 < lamA := div_pos hlog2 (by linarith)
  have hlamAD : lamA * D1 ≤ Real.log 2 := by
    rw [hlamA, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  have hlamA1 : lamA ≤ 1 := by
    have h2 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9
      linarith
    rw [hlamA, div_le_iff₀ (by linarith)]
    linarith
  refine ⟨lamOp, D1, lamA, hl0, hl1, hlamA0, hlamAD, ?_⟩
  set A0 : ℝ := 1 + max 1 (max Amin₁ (max Amin₂ Amin₃)) with hA0
  have hM1 : 1 ≤ max 1 (max Amin₁ (max Amin₂ Amin₃)) := le_max_left _ _
  have hA01 : 1 ≤ A0 := by linarith only [hA0, hM1]
  have hA0m1 : Amin₁ ≤ A0 := by
    have : Amin₁ ≤ max 1 (max Amin₁ (max Amin₂ Amin₃)) :=
      (le_max_left _ _).trans (le_max_right _ _)
    linarith only [this, hA0, hM1]
  have hA0m2 : Amin₂ ≤ A0 := by
    have : Amin₂ ≤ max 1 (max Amin₁ (max Amin₂ Amin₃)) :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    linarith only [this, hA0, hM1]
  have hA0m3 : Amin₃ ≤ A0 := by
    have : Amin₃ ≤ max 1 (max Amin₁ (max Amin₂ Amin₃)) :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    linarith only [this, hA0, hM1]
  refine ⟨A0, hA01, fun Cin => ?_⟩
  obtain ⟨Ai₀, hLT5⟩ := hLT4 Cin
  refine ⟨max 0 Ai₀, fun Ap hAp gp e1 e2 e3 e4 hAc1 => ?_⟩
  subst e1 e2 e3 e4
  have hAp0 : 0 ≤ Ap := (le_max_left _ _).trans hAp
  have hApi : Ai₀ ≤ Ap := (le_max_right _ _).trans hAp
  -- the constant schedule of the low moments, at the cap `A∘ + A₊`
  set scL : Schedule := ⟨k, {k}, fun _ _ => δk, fun _ => A0 + Ap, lamOp⟩ with hscL_def
  have hscL : scL.Valid δk A0 := by
    refine ⟨hk600, Or.inl rfl, hδk0, fun _ => rfl, ?_, ?_, continuous_const,
      fun _ _ _ => le_rfl, ⟨A0 + Ap, ?_⟩, hA01, fun _ => ?_, hl0, hl1⟩
    · intro m hm hmk
      exact absurd (Finset.mem_singleton.1 hm) hmk
    · intro m hm hmk
      exact absurd (Finset.mem_singleton.1 hm) hmk
    · rintro _ ⟨_, rfl⟩
      exact le_rfl
    · change A0 ≤ A0 + Ap
      linarith
  have hAbar : 1 ≤ A0 + Ap := by linarith
  have hAbar₁ : 1 ≤ 11 / 10 * (A0 + Ap) := by linarith
  obtain ⟨t₀, cvL, -, hcvL, AFL, hLM3⟩ := hLM2 scL A0 hscL rfl rfl hA0m2 gp.Ac aH
  obtain ⟨cvS, hcvS, AFS, hSG3⟩ := hSG2 gp.Ac aH (D + 2) hAc1 (by linarith) (A0 + Ap) hAbar
  obtain ⟨cvI, hcvI, AFI, hLT6⟩ := hLT5 gp.Ac hAc1 aH (D + 2) (by linarith)
    (11 / 10 * (A0 + Ap)) hAbar₁
  obtain ⟨cvW, hcvW, AFW, hWin⟩ := legPlateau_window gp.q gp.J gp.Ac gp.KV gp.K40 aH (D + 2) D1
    ⟨hq0, hq1⟩ hJ1 hAc1 (by linarith) (by linarith)
  obtain ⟨AFr, hRA⟩ := i9_rootDom gp hq1 hq0.le aH
  obtain ⟨AFo, hOS⟩ := highClosure_overshoot gp.q ⟨hq0.le, hq1⟩ aH ((A0 + Ap) ^ 2)
  set cvol : ℝ := min cvL (min cvS (min cvI (min cvW (1 / 32)))) with hcvol
  have hcvol0 : 0 < cvol :=
    lt_min hcvL (lt_min hcvS (lt_min hcvI (lt_min hcvW (by norm_num))))
  have hcvL' : cvol ≤ cvL := min_le_left _ _
  have hcvS' : cvol ≤ cvS := (min_le_right _ _).trans (min_le_left _ _)
  have hcvI' : cvol ≤ cvI := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcvW' : cvol ≤ cvW := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hcv32 : cvol ≤ 1 / 32 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  set AF0 : ℝ := max D (max 0 (max AFL (max AFS (max AFI (max AFW (max AFr AFo)))))) with hAF0d
  refine ⟨cvol, hcvol0, AF0, fun AF hAF => ?_⟩
  have hAFl : ∀ a, a ∈ [D, 0, AFL, AFS, AFI, AFW, AFr, AFo] → a ≤ AF := by
    intro a ha
    refine le_trans ?_ hAF
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [hAF0d, le_max_iff, le_refl, true_or, or_true]
  have hAF0 : 0 ≤ AF := hAFl 0 (by simp)
  have hAFD : D ≤ AF := hAFl D (by simp)
  obtain ⟨NL, hNL⟩ := hLM3 AF (hAFl AFL (by simp))
  obtain ⟨NS, hNS⟩ := hSG3 AF (hAFl AFS (by simp))
  obtain ⟨NI, hNI⟩ := hLT6 AF (hAFl AFI (by simp))
  obtain ⟨NW, hNW⟩ := hWin AF (hAFl AFW (by simp))
  obtain ⟨Nr, hNr⟩ := hRA AF (hAFl AFr (by simp))
  obtain ⟨No, hNo⟩ := hOS AF (hAFl AFo (by simp))
  set N0 : ℝ := max NL (max NS (max NI (max NW (max Nr No)))) with hN0d
  refine ⟨N0, ?_⟩
  intro l _ n Ωs _ P _ r Ng i τ Gs env A hRH hvol hstop halive ht0 hlogi hGs hcompat hAm hent hleg
  have hNle : ∀ a, a ∈ [NL, NS, NI, NW, Nr, No] → a ≤ Ng := by
    intro a ha
    refine le_trans ?_ hRH.2.2.2.2.1.2.2.2.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [hN0d, le_max_iff, le_refl, true_or, or_true]
  obtain ⟨hgpr, hbase, hz, hbm, hsz, hE, hgn⟩ := hRH
  have hgpr' : r.gp = ⟨gp.q, gp.J, gp.Ac, gp.KV, gp.K40⟩ := hgpr
  have hgpq : r.gp.q = gp.q := by rw [hgpr]
  obtain ⟨hγ, hγ1, hγV, -, hlN, hmesh, -, -, -⟩ := id hsz
  have hlr1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := one_le_pow₀ hlr1
  have hsz2 : ∀ N, N ≤ Ng → GridSizes l r.γ r.g Ng r.x N AF (D + 2) := fun N hN =>
    chain_sizes hsz hN (by linarith only [hAFD, hD]) (D + 2) (by linarith only [hAFD])
  have hp1 : 1 ≤ pVol l := by unfold pVol; linarith only [Real.log_nonneg hV1]
  have hγc : r.γ ≤ cvol := by
    have h := hvol
    rw [le_div_iff₀ hγ] at h
    exact (le_mul_of_one_le_left hγ.le hp1).trans h
  have hV32 : 32 ≤ (l : ℝ) ^ 2 := by
    have h1 : r.γ ≤ 1 / 32 := hγc.trans hcv32
    have h2 : 32 ≤ 1 / r.γ := by rw [le_div_iff₀ hγ]; linarith only [h1]
    linarith only [h2, hγV]
  have hNg32 : 32 ≤ Ng := hV32.trans hlN
  have hNg1 : 1 ≤ Ng := by linarith only [hNg32]
  have hvol' : ∀ c', cvol ≤ c' → pVol l ≤ c' / r.γ := fun c' h =>
    hvol.trans (div_le_div_of_nonneg_right h hγ.le)
  have hi0 : 0 ≤ i := by
    have : 0 ≤ Real.log (1 / r.γ) :=
      Real.log_nonneg (by rw [le_div_iff₀ hγ]; linarith only [hγ1])
    linarith only [this, hlogi]
  have ht00 : 0 ≤ r.t 0 := by rw [ht0]; exact hi0
  have htj : ∀ j, i ≤ r.t j := fun j => by
    rw [← ht0]
    exact chain_time_mono r.g (by omega)
  have htnn : ∀ j, 0 ≤ r.t j := fun j => chain_time_nonneg r.g _
  have hell : ∀ ω j, ellOf (r.dat ω j) = Spatial.ellAt (1 / r.γ) (r.t j) := fun ω j =>
    legPlateau_ellOf (r.H0 ω) r.E r.γ hγ _
  have hGc : ∀ ω j, (Gs j).Comparable (1 / 2) 2 (ellOf (r.dat ω j)) := fun ω j => by
    rw [hell ω j]
    exact (hGs j).1
  have hcnn : ∀ ω j, ∀ a, 0 ≤ (r.dat ω j).mass a := fun ω j =>
    legPlateau_mass_nonneg (r.H0 ω) r.E r.γ hγ _
  -- the schedules of the stop (`A`) and of the improvement (`11A/10`)
  set sc : Schedule := legPlateau_sched k δk i A0 Ap lamA lamOp with hsc_def
  set sc₁ : Schedule := legPlateau_sched k δk i (11 * A0 / 10) (11 * Ap / 10) lamA lamOp
    with hsc₁_def
  have hsc : sc.Valid δk A0 :=
    legPlateau_valid k δk i A0 Ap lamA lamOp hk600 hδk0 hA01 hAp0 hlamA0.le ⟨hl0, hl1⟩
  have hsc₁ : sc₁.Valid δk (11 * A0 / 10) :=
    legPlateau_valid k δk i (11 * A0 / 10) (11 * Ap / 10) lamA lamOp hk600 hδk0
      (by linarith) (by linarith) hlamA0.le ⟨hl0, hl1⟩
  have hA11 : ∀ s, sc₁.A s = 11 / 10 * sc.A s := fun s =>
    legPlateau_A11 k δk i A0 Ap lamA lamOp s
  have hAb : ∀ s, 1 ≤ sc.A s ∧ sc.A s ≤ A0 + Ap := fun s => by
    obtain ⟨h1, h2⟩ := legPlateau_A_bounds k δk i A0 Ap lamA lamOp s hAp0 hlamA0.le
    exact ⟨hA01.trans h1, h2⟩
  have hAA₁ : ∀ s, sc.A s ≤ sc₁.A s := fun s => by
    rw [hA11]
    linarith only [(hAb s).1]
  have hA2₁ : ∀ s, sc.A s ^ 2 ≤ sc₁.A s ^ 2 := fun s =>
    pow_le_pow_left₀ (by linarith only [(hAb s).1]) (hAA₁ s) 2
  have hdwk : ∀ s, sc.dw k s = δk := fun s => by simp [hsc_def, legPlateau_sched]
  have hord : sc.orders = {k} := rfl
  -- the internal stop: the first node outside `A ∩ {τ > 0}`, at `τ`, or failing the tests
  set A' : Set (GridSpace (Site l) n Ωs) := A ∩ {ω | 0 < τ ω} with hA'_def
  set NT : ℕ → GridSpace (Site l) n Ωs → Prop := fun j ω =>
    NodeTests sc (r.dat ω j) (r.t j) i (Gs j) C₀ low Hc Hp (env j) with hNT_def
  set bad : ℕ → GridSpace (Site l) n Ωs → Prop := fun j ω =>
    ω ∉ A' ∨ τ ω ≤ j ∨ ¬ ((r.st ω j).2 ∈ r.guard ω (r.k₀ + j) ∧ NT j ω) with hbad_def
  set σ : GridSpace (Site l) n Ωs → ℕ := firstBad bad (n - r.k₀) with hσ_def
  have hτn : ∀ ω, τ ω ≤ n - r.k₀ := fun ω => by have := hstop.2 ω; omega
  have hσlt : ∀ ω j, j < σ ω → ω ∈ A' ∧ j < τ ω ∧
      (r.st ω j).2 ∈ r.guard ω (r.k₀ + j) ∧ NT j ω := by
    intro ω j hj
    have hjm : j ≤ n - r.k₀ := (hj.trans_le (firstBad_le _ _ _)).le
    have hnb : ¬ bad j ω := fun hb => absurd ((firstBad_le_iff bad _ ω j).2
      (Or.inr ⟨j, le_rfl, hjm, hb⟩)) (not_le.2 hj)
    simp only [hbad_def, not_or, not_not, not_le] at hnb
    exact ⟨hnb.1, hnb.2.1, hnb.2.2.1, hnb.2.2.2⟩
  have hστ : ∀ ω, σ ω ≤ τ ω := fun ω =>
    (firstBad_le_iff bad _ ω (τ ω)).2 (Or.inr ⟨τ ω, le_rfl, hτn ω, Or.inr (Or.inl le_rfl)⟩)
  have hσbad : ∀ ω ∈ A', σ ω < τ ω → ¬ NT (σ ω) ω := by
    intro ω hω hlt hNT
    rcases (firstBad_le_iff bad _ ω (σ ω)).1 le_rfl with h | ⟨i', hi', hi'm, hb⟩
    · have := hτn ω
      omega
    · rcases lt_or_eq_of_le hi' with h' | h'
      · obtain ⟨-, -, -, -⟩ := hσlt ω i' h'
        have hσ' := hσlt ω i' h'
        simp only [hbad_def] at hb
        rcases hb with hb | hb | hb
        · exact hb hσ'.1
        · omega
        · exact hb ⟨hσ'.2.2.1, hσ'.2.2.2⟩
      · subst h'
        simp only [hbad_def] at hb
        rcases hb with hb | hb | hb
        · exact hb hω
        · omega
        · exact hb ⟨(halive ω _ hlt).2, hNT⟩
  have hA'm : MeasurableSet[gridPast r.k₀] A' := by
    have h0 := hstop.1 0
    rw [Nat.add_zero] at h0
    have : {ω | 0 < τ ω} = {ω | τ ω ≤ 0}ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
    rw [hA'_def, this]
    exact hAm.inter h0.compl
  have hσstop : r.IsStop σ := by
    refine ⟨fun j => firstBad_measurable gridPast gridPast_mono bad _ r.k₀ (fun j' => ?_) j,
      fun ω => by have := hστ ω; have := hstop.2 ω; omega⟩
    have h1 : MeasurableSet[gridPast (r.k₀ + j')] {ω | ω ∉ A'} :=
      (gridPast_mono (Nat.le_add_right _ _) _ hA'm).compl
    have h3 := legPlateau_nodeMeas r sc (Gs j') C₀ i low Hc Hp (env j') hγ hbase hz j'
    exact h1.union ((hstop.1 j').union h3)
  have hσalive : r.AliveBefore σ := fun ω j hj => halive ω j ((hj.trans_le (hστ ω)))
  -- node facts before `σ`
  have hnode : ∀ ω j, j < σ ω →
      ((r.st ω j).2, r.t j) ∈ rootDomain' (r.H0 ω) r.E r.γ ∧ (∀ a, 0 < (r.dat ω j).mass a) ∧
      0 < (r.dat ω j).h ∧ (∀ a, ∑ b, (r.dat ω j).P a b = 1) ∧
      (∀ a b, (r.dat ω j).D a b = (r.dat ω j).D b a) ∧
      (∀ (j' : ℕ) (K : ℝ), 0 ≤ K → (r.dat ω j).J j' ≤ K → Shell (r.dat ω j) Csh j' K) ∧
      LegComp (r.dat ω j) (Spatial.ellAt (1 / r.γ) (r.t j)) (Gs j) κm κp mlo mhi b B Cε Rst W ∧
      (∀ a, ‖(r.dat ω j).ν a‖ + 1 / (r.dat ω j).y a ≤ env j) := by
    intro ω j hj
    obtain ⟨hωA', hjτ, hgd, -⟩ := hσlt ω j hj
    obtain ⟨hc, hh, hP, hD0, hDs⟩ := legPlateau_state (hbm ω).1 hγ hgd.1
    obtain ⟨hLC, henv⟩ := hleg ω hωA'.1 j hjτ
    refine ⟨hgd.1, hc, hh, hP, hDs, fun j' K hK hJ => ?_, hLC, henv⟩
    refine hshell l (r.dat ω j) hh (i9_markov _ hc hP hD0 hDs) ?_
      (legPlateau_ell_le _ hgd.2.1.2.2.2.2.2) ?_ j' K hK hJ
    · rw [hell ω j]
      exact i9_ell_two hγ (hvol' _ le_rfl) (hcv32.trans (by norm_num)) (htnn j)
    · rw [hell ω j]
      exact hLC.1
  -- the moving caps before `σ`
  have hEta : ∀ ω j, j < σ ω → EtaBound sc (r.dat ω j) (r.t j) ηi ∧
      EtaBound sc (r.dat ω j) (r.t j) ηs := by
    intro ω j hj
    obtain ⟨-, hc, -, hP, hDs, hSh, hLC, -⟩ := hnode ω j hj
    have hMB := (hσlt ω j hj).2.2.2.2.1
    have hFar : ∀ w ∈ ({wI, wS} : Finset ℝ), FarCut (r.dat ω j) w (Rst w) :=
      fun w hw => (hLC.2 w (hWm w hw)).2
    have hk1 : (0 : ℝ) < sc.dw k (r.t j) := by rw [hdwk]; exact hδk0
    have hKk : ∀ Kst, Kst * δk ^ (4 * k) ≤ 4 → Kst * sc.dw k (r.t j) ^ (4 * k) ≤ 4 :=
      fun Kst h => by rw [hdwk]; exact h
    have hJk := hMB.1 k (by simp [hord])
    refine ⟨fun m hm => ?_, fun m hm => ?_⟩
    · rw [Finset.mem_singleton.1 hm]
      exact legPlateau_eta_order sc _ _ k ηi Csh wI (Rst wI) KI (hEI l) hk1 (hKk KI hδkI) hc hP
        hDs (hSh _) hJk (hFar wI (by simp))
    · rw [Finset.mem_singleton.1 hm]
      exact legPlateau_eta_order sc _ _ k ηs Csh wS (Rst wS) KS (hES l) hk1 (hKk KS hδkS) hc hP
        hDs (hSh _) hJk (hFar wS (by simp))
  -- the low moments on the run up to `σ`, at the constant schedule `A∘ + A₊`
  have hceil0 : ∀ j ∈ low, ∀ s, 0 ≤ ceilH (Hc j) (Hp j) i s := fun j hj s =>
    add_nonneg (hHc j hj).le (mul_nonneg (hHp j hj) (Real.exp_pos _).le)
  have hceil : ∀ j ∈ low, 60 ≤ j → ∀ s, 2 * Hc 0 < ceilH (Hc 0) (Hp 0) i s →
      Dj j (Hc 0 + Hp 0) ≤ ceilH (Hc j) (Hp j) i s := by
    intro j hj h60 s hs
    have hj' : j ∈ ({60, 120} : Finset ℕ) := by
      simp only [hlow_def, Finset.mem_insert, Finset.mem_singleton] at hj
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    exact hcompat j hj' s hs
  have hLMr := hNL l n Ωs P r Ng i Gs σ A' (hsz2 NL (hNle NL (by simp))) hE hgpr' hbase hbm
    (hvol' cvL hcvL') ht0 hi0 hgn hceil hz hA'm hσstop hσalive
    (fun ω hω j hj => (hent ω hω.1).2.1 j hj)
    (fun ω j hj => by
      obtain ⟨-, -, -, -, -, hSh, hLC, -⟩ := hnode ω j hj
      have hNTj := (hσlt ω j hj).2.2.2
      refine ⟨hGc ω j, ?_, fun j' hj' => ⟨hNTj.1 j' hj', hSh j' _ (hceil0 j' hj' _)
        (hNTj.1 j' hj')⟩, fun w hw => hLC.2 w (Finset.mem_union_left _ hw)⟩
      exact legPlateau_matrixBounds_sub (sc := sc) (sc' := scL)
        (Finset.singleton_subset_iff.2 (by simp [hord]))
        (fun m hm => by rw [Finset.mem_singleton.1 hm]; exact (hdwk _).symm)
        (pow_le_pow_left₀ (by linarith only [(hAb (r.t j)).1]) (hAb _).2 2)
        (fun x => continuationTheoremSteps_LL_mono sc scL rfl hl0.le _ (hAb _).1 (hAb _).2
          (hcnn ω j) x) (hcnn ω j) hNTj.2.1)
  -- the singletons at `A`
  have hmarg : ∀ ω ∈ A', ∀ m ∈ sc.orders,
      sc.dw m (r.t 0) ^ (4 * m) * (r.dat ω 0).J (2 * m) ≤ 10 ^ (-12 : ℤ) := by
    intro ω hω m hm
    rw [ht0]
    have e : (1 : ℝ) / 10 ^ 12 = 10 ^ (-12 : ℤ) := by norm_num
    rw [← e]
    rw [Finset.mem_singleton.1 hm]
    exact (hent ω hω.1).2.2.1
  have hJ60 : ∀ ω j, j < σ ω → (r.dat ω j).J 60 ≤ K60 := fun ω j hj => by
    have h1 := (hσlt ω j hj).2.2.2.1 60 (by simp [hlow_def])
    exact h1.trans (legPlateau_ceil_le hHp60 (htj j))
  have hcap : sc.A 0 ≤ A0 + Ap := legPlateau_cap k δk i A0 Ap lamA lamOp hAp0 hlamA0.le
  have hSGr := hNS sc A0 hsc rfl rfl hA0m3 hcap l n Ωs P r Ng Gs σ Set.univ A'
    (hsz2 NS (hNle NS (by simp))) hE hgpr' hbase hbm (hvol' cvS hcvS') ht00 hgn hz hA'm hσstop
    hσalive hmarg (fun ω _ j hj => ⟨hJ60 ω j hj, hGc ω j, (hσlt ω j hj).2.2.2.2.1⟩)
    (fun ω _ j hj => (hEta ω j hj).2)
  -- the second comparison (7.18) up to `σ`
  have hRAr := hNr l n Ωs r Ng (D + 2) A' (hsz2 Nr (hNle Nr (by simp))) hE hgpr hbm ht00 hgn
    (fun ω hω => (halive ω 0 hω.2).2.1)
  have hWr := hNW l n Ωs P r Ng σ A' (hsz2 NW (hNle NW (by simp))) hE hgpr' hbase hbm
    (hvol' cvW hcvW') hgn hz hA'm hσstop hσalive (fun ω hω j _ hal => hRAr ω hω j hal)
  -- the global norm at `σ` after one alive step
  have hNg92 : 2 * Ng ^ (-(9 / 2) : ℝ) ≤ 1 / 16 := by
    have h1 : Ng ^ (-(9 / 2) : ℝ) ≤ Ng ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hNg1 (by norm_num)
    rw [Real.rpow_neg_one] at h1
    have h2 : Ng⁻¹ ≤ 1 / 32 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hNg32
    linarith only [h1, h2]
  have hmesh1 : r.g.mesh ≤ 1 / 32 := by
    have hm' : r.g.mesh ≤ Ng ^ (-(2 * AF + 36)) := hmesh
    have h1 : Ng ^ (-(2 * AF + 36)) ≤ Ng ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hNg1 (by linarith only [hAF0])
    rw [Real.rpow_neg_one] at h1
    have h2 : Ng⁻¹ ≤ 1 / 32 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hNg32
    linarith only [hm', h1, h2]
  have hNT0 : ∀ ω ∈ A, NT 0 ω := fun ω hω => by
    change NodeTests sc (r.dat ω 0) (r.t 0) i (Gs 0) C₀ low Hc Hp (env 0)
    rw [ht0]
    exact (hent ω hω).1
  have hGσ : ∀ ω ∈ A', σ ω < τ ω → GlobalNorm (r.dat ω (σ ω)) (sc₁.A (r.t (σ ω)) ^ 2) := by
    intro ω hω hlt
    have hσ0 : σ ω ≠ 0 := by
      intro h0
      apply hσbad ω hω hlt
      rw [h0]
      exact hNT0 ω hω.1
    obtain ⟨m', hm'⟩ : ∃ m', σ ω = m' + 1 := ⟨σ ω - 1, by omega⟩
    have hm'σ : m' < σ ω := by omega
    have hNTm := (hσlt ω m' hm'σ).2.2.2
    have hal : (r.st ω (m' + 1)).1 = true := by rw [← hm']; exact (halive ω _ hlt).1
    have hGm : GlobalNorm (r.dat ω m') (sc.A (r.t m') ^ 2) := fun S hS y =>
      (hNTm.2.1.2 S hS).1 y
    have hAm0 : 0 ≤ sc.A (r.t m') := by linarith only [(hAb (r.t m')).1]
    have hos := hNo l n Ωs r Ng (D + 2) ω m' (sc.A (r.t m') ^ 2) (hsz2 No (hNle No (by simp)))
      hE hgpq (hbm ω) ht00 hgn hal (sq_nonneg _) (pow_le_pow_left₀ hAm0 (hAb _).2 2) hGm
    rw [hm']
    refine continuationTheoremSteps_globalNorm_mono hos ?_ (hcnn ω _)
    have hstep : r.t (m' + 1) - r.t m' ≤ 1 / 32 :=
      le_trans (Spatial.empiricalStep_step_le_mesh r.g (r.k₀ + m')) hmesh1
    have hmono : r.t m' ≤ r.t (m' + 1) := chain_time_mono r.g (by omega)
    have hAstep := legPlateau_A_step k δk i A0 Ap lamA lamOp (r.t m') (r.t (m' + 1))
      (by linarith only [hA01]) hAp0 hlamA0.le hmono
    have hx0 : 0 ≤ lamA * (r.t (m' + 1) - r.t m') := mul_nonneg hlamA0.le (by linarith)
    have hx1 : lamA * (r.t (m' + 1) - r.t m') ≤ 1 / 32 := by
      have := mul_le_mul hlamA1 hstep (by linarith) zero_le_one
      linarith only [this]
    have hC1 := legPlateau_C1 hx0 hx1 hNg92 (hAb _).1 hAm0 hAstep
    rw [hA11]
    have e : (11 / 10 * sc.A (r.t (m' + 1))) ^ 2 = 121 / 100 * sc.A (r.t (m' + 1)) ^ 2 := by
      ring
    rw [e]
    exact hC1
  -- the improvement at `11A/10`, with the stop-node items on `ℰ`
  set ℰI : Set (GridSpace (Site l) n Ωs) := {ω | ω ∈ A' ∧ σ ω < τ ω ∧
    (∀ j ≤ σ ω, (r.st ω j).1 = true → ∀ j' ∈ low,
      (r.dat ω j).J j' ≤ ceilH (Hc j') (Hp j') i (r.t j) / 2) ∧
    (∀ j ≤ σ ω, (r.st ω j).1 = true → ∀ m ∈ sc.orders,
      sc.dw m (r.t j) ^ (4 * m) * (r.dat ω j).J (2 * m) < 2) ∧
    (∀ j ≤ σ ω, (r.st ω j).1 = true → ∀ j' ≤ j, r.t j - r.t j' ≤ D1 → ∀ y,
      1 / 2 ≤ (r.dat ω j).y y / (r.dat ω j').y y ∧
        (r.dat ω j).y y / (r.dat ω j').y y ≤ 2)} with hℰI
  have hcap₁ : sc₁.A 0 ≤ 11 / 10 * (A0 + Ap) := by rw [hA11]; linarith only [hcap]
  have hdbl := legPlateau_doubling k δk i (11 * A0 / 10) (11 * Ap / 10) lamA lamOp D1
    (by linarith only [hA01]) (by linarith only [hAp0]) hlamA0.le hlamAD
  have hAi : Ai₀ ≤ sc₁.A (r.t 0) := by
    rw [hA11, ht0]
    have e : sc.A i = A0 + Ap := by
      change A0 + Ap * Real.exp (-(lamA * (max i i - i))) = A0 + Ap
      simp
    rw [e]
    linarith only [hApi, hA01, hAp0]
  have hIMr := hNI sc₁ (11 * A0 / 10) hsc₁ rfl rfl (by linarith only [hA0m1, hA01]) hcap₁ hdbl
    l n Ωs P r Ng Gs σ ℰI A' (hsz2 NI (hNle NI (by simp))) hE hgpr' hbase hbm
    (hvol' cvI hcvI') ht00 hgn hAi hz hA'm hσstop hσalive
    (fun ω hω => ⟨hmarg ω hω, hGc ω 0, by rw [ht0]; exact (hent ω hω.1).2.2.2⟩)
    (fun ω _ j hj => by
      have hNTj := (hσlt ω j hj).2.2.2
      refine ⟨hJ60 ω j hj, hGc ω j,
        continuationTheoremSteps_matrixBounds_of (sc := sc) (sc' := sc₁) rfl (fun _ => rfl)
          (hA2₁ _) (fun y => continuationTheoremSteps_LL_mono sc sc₁ rfl hl0.le _ (hAb _).1
            (hAA₁ _) (hcnn ω j) y) (hcnn ω j) hNTj.2.1,
        continuationTheoremSteps_localTests_of (sc := sc) (sc' := sc₁) (θ' := 1) rfl
          (fun _ => rfl) (fun y => ?_) hNTj.2.2.1⟩
      rw [one_mul, one_mul]
      exact continuationTheoremSteps_LL_mono sc sc₁ rfl hl0.le _ (hAb _).1 (hAA₁ _) (hcnn ω j) y)
    (fun ω hω => by
      obtain ⟨hωA', hlt, hLMg, hSGg, -⟩ := hω
      have hal := (halive ω _ hlt).1
      refine ⟨hal, (halive ω _ hlt).2, ?_,
        fun m hm => (hSGg _ le_rfl hal m hm).le.trans (by norm_num), hGσ ω hωA' hlt⟩
      have h1 := hLMg _ le_rfl hal 60 (by simp [hlow_def])
      have h2 := half_le_self (hceil0 60 (by simp [hlow_def]) (r.t (σ ω)))
      exact h1.trans (h2.trans (legPlateau_ceil_le hHp60 (htj _))))
    (fun ω hω => by
      obtain ⟨-, hlt, -, -, hWg⟩ := hω
      refine ⟨fun j hj => (hEta ω j hj).1, fun j hj => ?_⟩
      have hal : (r.st ω j).1 = true := by
        rcases lt_or_eq_of_le hj with h | h
        · exact (hσalive ω j h).1
        · rw [h]
          exact (halive ω _ hlt).1
      exact hWg j hj hal)
  -- the union of the four failure events, and the tests at `σ` off it
  have hV4 : 4 ≤ (l : ℝ) ^ 2 := by linarith only [hV32]
  have hkey : CondFail l (gridMeasure P) A' {ω | ∃ j < τ ω, ¬ NT j ω} D := by
    refine legPlateau_union4 hV4 hLMr hSGr hIMr hWr ?_
    intro ω hω hB
    by_contra hno
    simp only [not_or] at hno
    obtain ⟨n1, n2, n3, n4⟩ := hno
    obtain ⟨j, hj, hbj⟩ := hB
    have hlt : σ ω < τ ω := by
      by_contra hge
      push Not at hge
      exact hbj (hσlt ω j (lt_of_lt_of_le hj hge)).2.2.2
    have gLM : ∀ j ≤ σ ω, (r.st ω j).1 = true → ∀ j' ∈ low,
        (r.dat ω j).J j' ≤ ceilH (Hc j') (Hp j') i (r.t j) / 2 := fun j hj hal j' hj' => by
      by_contra hc
      exact n1 ⟨j, hj, hal, j', hj', Or.inl (not_le.1 hc)⟩
    have gSG : ∀ j ≤ σ ω, (r.st ω j).1 = true → ∀ m ∈ sc.orders,
        sc.dw m (r.t j) ^ (4 * m) * (r.dat ω j).J (2 * m) < 2 := fun j hj hal m hm => by
      by_contra hc
      exact n2 ⟨Set.mem_univ _, j, hj, hal, m, hm, not_lt.1 hc⟩
    have gWi : ∀ j ≤ σ ω, (r.st ω j).1 = true → ∀ j' ≤ j, r.t j - r.t j' ≤ D1 → ∀ y,
        1 / 2 ≤ (r.dat ω j).y y / (r.dat ω j').y y ∧
          (r.dat ω j).y y / (r.dat ω j').y y ≤ 2 := fun j hj hal => by
      by_contra hc
      exact n4 ⟨j, hj, hal, hc⟩
    have hωE : ω ∈ ℰI := ⟨hω, hlt, gLM, gSG, gWi⟩
    have gIM : ∀ t ≤ σ ω, LocalTests sc₁ (r.dat ω t) (r.t t) C₀ (1 / 2) := fun t ht => by
      by_contra hc
      exact n3 ⟨hωE, t, ht, hc⟩
    have hal := (halive ω (σ ω) hlt).1
    have hgd := (halive ω (σ ω) hlt).2
    obtain ⟨-, hhσ, -, -, -⟩ := legPlateau_state (hbm ω).1 hγ hgd.1
    have hcσ' := hcnn ω (σ ω)
    have hAσ := hAb (r.t (σ ω))
    have hG₁ := hGσ ω hω hlt
    -- (7.17) at `θ = 1` for the restriction of the improvement schedule to `{k}`
    set sc1k : Schedule := ⟨k, {k}, sc₁.dw, sc₁.A, lamOp⟩ with hsc1k
    have hLT1k : LocalTests sc1k (r.dat ω (σ ω)) (r.t (σ ω)) C₀ 1 :=
      legPlateau_localTests_sub (sc := sc₁) (sc' := sc1k) (θ := 1 / 2) (θ' := 1)
        (Finset.singleton_subset_iff.2 (by simp [hsc₁_def, legPlateau_sched])) (fun m _ => rfl)
        (fun y => continuationTheoremSteps_LL_raise sc₁ hl0.le _
          (by linarith only [hAσ.1, hAA₁ (r.t (σ ω))]) hcσ' y) (gIM _ le_rfl)
    have hdw1k : ∀ t, sc1k.dw k t = δk := fun t => by simp [hsc1k, hsc₁_def, legPlateau_sched]
    have hsm := hsmooth l (r.H0 ω) r.E r.γ ((r.st ω (σ ω)).2, r.t (σ ω)) sc1k (Gs (σ ω)) C₀
      (1 / 64) (hbm ω).1 hγ hgd.1 rfl hdw1k hl0 (by linarith only [hAσ.1, hAA₁ (r.t (σ ω))])
      (by linarith only [hC₀]) (by norm_num) (by norm_num) (hGc ω (σ ω)) (hGs (σ ω)).2 hLT1k
      (fun y => hG₁ _ (Set.mem_insert _ _) y)
    -- the global norm and the local tests at `A`
    have hG0 : GlobalNorm (r.dat ω (σ ω)) (sc.A (r.t (σ ω)) ^ 2) := by
      refine continuationTheoremSteps_globalNorm_mono hsm ?_ hcσ'
      have h2 : sc₁.A (r.t (σ ω)) ^ 2 = 121 / 100 * sc.A (r.t (σ ω)) ^ 2 := by
        rw [hA11]
        ring
      change ((1 / 64 : ℝ) ^ (1 / 3 : ℝ) + Bkδ * lamOp * (1 + e64)) *
        sc₁.A (r.t (σ ω)) ^ 2 ≤ sc.A (r.t (σ ω)) ^ 2
      rw [h2]
      exact legPlateau_C2 hθcl (sq_nonneg _)
    have hLTσ : LocalTests sc (r.dat ω (σ ω)) (r.t (σ ω)) C₀ 1 :=
      continuationTheoremSteps_localTests_of (sc := sc₁) (sc' := sc) rfl (fun _ => rfl)
        (fun y => continuationTheoremSteps_LL_half sc sc₁ (sc.A (r.t (σ ω)))
          (by linarith only [hAσ.1]) _ rfl (hA11 _) rfl hl0.le hcσ' y) (gIM _ le_rfl)
    have hdwσ : ∀ m ∈ sc.orders,
        sc.dw m (r.t (σ ω)) ^ (4 * m) * (r.dat ω (σ ω)).J (2 * m) ≤ 4 := fun m hm =>
      (gSG _ le_rfl hal m hm).le.trans (by norm_num)
    have hMBσ : MatrixBounds sc (r.dat ω (σ ω)) (r.t (σ ω)) (Gs (σ ω)) :=
      highImprove_matrixBounds sc _ _ C₀ 1 _ le_rfl (by linarith only [hC₀]) hl0 hAσ.1 hhσ
        (hGc ω (σ ω)) (hGs (σ ω)).2 hLTσ hdwσ hG0
    apply hσbad ω hω hlt
    exact ⟨fun j' hj' => (gLM _ le_rfl hal j' hj').trans (half_le_self (hceil0 j' hj' _)),
      hMBσ, hLTσ, (hleg ω hω.1 (σ ω) hlt).2⟩
  have hsub : A ∩ {ω | ∃ j < τ ω, ¬ NT j ω} ⊆ A' ∩ {ω | ∃ j < τ ω, ¬ NT j ω} := by
    rintro ω ⟨hA, hB⟩
    obtain ⟨j, hj, hj'⟩ := hB
    exact ⟨⟨hA, (Nat.zero_le j).trans_lt hj⟩, j, hj, hj'⟩
  unfold CondFail at hkey ⊢
  calc (gridMeasure P) (A ∩ {ω | ∃ j < τ ω, ¬ NT j ω}) ≤
        (gridMeasure P) (A' ∩ {ω | ∃ j < τ ω, ¬ NT j ω}) := measure_mono hsub
    _ ≤ _ := hkey
    _ ≤ _ := by gcongr; exact Set.inter_subset_left


/-! ### From the plateau of the high weight to one order -/

/-- `‖x‖_{p,c}` is monotone in the moduli of the entries. -/
private theorem legPlateau_wNorm_mono {l : ℕ} [NeZero l] {p : ℝ} (hp : 0 < p) {c : Site l → ℝ}
    (hc : ∀ a, 0 ≤ c a) {x y : Site l → ℂ} (h : ∀ a, ‖x a‖ ≤ ‖y a‖) :
    wNorm p c x ≤ wNorm p c y := by
  unfold wNorm
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun a _ =>
    mul_nonneg (Real.rpow_nonneg (hc a) _) (Real.rpow_nonneg (norm_nonneg _) _)) ?_ (by positivity)
  exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg _) (h a) hp.le) (Real.rpow_nonneg (hc a) _)

/-- A smaller nonnegative weight gives a smaller weighted norm. -/
theorem legPlateau_weight_mono {l : ℕ} [NeZero l] {c : Site l → ℝ} (hc : ∀ a, 0 ≤ c a)
    {u v : Site l → ℝ} (hu : ∀ a, 0 ≤ u a) (huv : ∀ a, u a ≤ v a) (x : Site l → ℂ) :
    wNorm 4 c (fun a => (u a : ℂ) * x a) ≤ wNorm 4 c (fun a => (v a : ℂ) * x a) := by
  refine legPlateau_wNorm_mono (by norm_num) hc fun a => ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hu a),
    Real.norm_of_nonneg ((hu a).trans (huv a))]
  exact mul_le_mul_of_nonneg_right (huv a) (norm_nonneg _)

/-- The bound `λA^{2+d}(a + A^{−d}b)` at `λ₁ ≤ 1`, `A₁ ≥ 1` is at most the bound at `λ₂ ≤ 1`,
`A₂` once `A₁ ≤ λ₂A₂`. -/
private theorem legPlateau_bound {lam₁ lam₂ A₁ A₂ a b : ℝ} (h1 : 0 ≤ lam₁) (h1' : lam₁ ≤ 1)
    (hA₁ : 1 ≤ A₁) (h2 : 0 < lam₂) (h2' : lam₂ ≤ 1) (hA : A₁ ≤ lam₂ * A₂) (ha : 0 ≤ a)
    (hb : 0 ≤ b) : lam₁ * A₁ ^ (2 + dExp) * (a + A₁ ^ (-dExp) * b) ≤
      lam₂ * A₂ ^ (2 + dExp) * (a + A₂ ^ (-dExp) * b) := by
  have hA10 : 0 < A₁ := by linarith
  have hA20 : 0 < A₂ := by
    by_contra h
    push Not at h
    nlinarith
  have hd : (0 : ℝ) ≤ 2 + dExp := by norm_num [dExp]
  rw [mul_assoc, mul_assoc, continuationTheoremSteps_split A₁ a b hA10,
    continuationTheoremSteps_split A₂ a b hA20]
  have e1 : A₁ ^ (2 + dExp) ≤ lam₂ * A₂ ^ (2 + dExp) := by
    refine (Real.rpow_le_rpow hA10.le hA hd).trans ?_
    rw [Real.mul_rpow h2.le hA20.le]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hA20.le _)
    have := Real.rpow_le_rpow_of_exponent_ge h2 h2' (show (1 : ℝ) ≤ 2 + dExp by norm_num [dExp])
    rwa [Real.rpow_one] at this
  have e2 : A₁ ^ 2 ≤ lam₂ * A₂ ^ 2 := by
    refine (pow_le_pow_left₀ hA10.le hA 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  have h0 : 0 ≤ A₁ ^ (2 + dExp) * a + A₁ ^ 2 * b := by positivity
  calc lam₁ * (A₁ ^ (2 + dExp) * a + A₁ ^ 2 * b) ≤ 1 * (A₁ ^ (2 + dExp) * a + A₁ ^ 2 * b) :=
        mul_le_mul_of_nonneg_right h1' h0
    _ ≤ lam₂ * A₂ ^ (2 + dExp) * a + lam₂ * A₂ ^ 2 * b := by
        rw [one_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right e1 ha) (mul_le_mul_of_nonneg_right e2 hb)
    _ = _ := by ring

/-- The local tests (7.17) at one of the orders of a schedule, at half the bound of the fixed
schedule with a larger amplitude and `2λ_op`. -/
theorem legPlateau_half {l : ℕ} [NeZero l] {sc : Schedule} {d : RespData l} {s C₀ δ A : ℝ}
    {m : ℕ} (hm : m ∈ sc.orders) (hdw : sc.dw m s = δ) (hA1 : 1 ≤ sc.A s) (hA : sc.A s ≤ A)
    (hl : 0 ≤ sc.lamOp) (hc : ∀ a, 0 ≤ d.mass a) (hT : LocalTests sc d s C₀ 1) :
    LocalTests ⟨m, {m}, fun _ _ => δ, fun _ => A, 2 * sc.lamOp⟩ d s C₀ (1 / 2) := by
  have hb : ∀ x : Site l → ℂ, 1 * sc.Lfun s * sc.Lam d.mass s x ≤
      1 / 2 * (⟨m, {m}, fun _ _ => δ, fun _ => A, 2 * sc.lamOp⟩ : Schedule).Lfun s *
        (⟨m, {m}, fun _ _ => δ, fun _ => A, 2 * sc.lamOp⟩ : Schedule).Lam d.mass s x := by
    intro x
    unfold Schedule.Lfun Schedule.Lam
    refine (le_of_eq ?_).trans ((continuationTheoremSteps_bound_mono hl hA1 hA
      (continuationTheoremSteps_wNorm_nonneg bStar hc x)
      (continuationTheoremSteps_wNorm_nonneg (4 / 3) hc x)).trans (le_of_eq ?_))
    · ring
    · ring
  intro B hB hdiam x hx S hS
  obtain ⟨h1, h2⟩ := hT B hB hdiam x hx S hS
  refine ⟨h1.trans (hb x), fun m' hm' => ?_⟩
  rw [Finset.mem_singleton.1 hm']
  have h3 := h2 m hm
  rw [hdw] at h3
  exact h3.trans (hb x)

/-- (9.3) at order `n` gives the incoming cell bounds of the schedule at the single order `n` with
a weight at most one. -/
theorem legPlateau_init {l : ℕ} [NeZero l] {d : RespData l} (hc : ∀ a, 0 ≤ d.mass a)
    {n : ℕ} {G : Spatial.CellGrid l} {C δ i A0 Ap lamA lamOp s : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (h : CellWeighted d n C G) :
    InitCells (legPlateau_sched n δ i A0 Ap lamA lamOp) d s G C := by
  intro S hS I x
  have hρ := afterJump_rhoSet_nonneg d (cellSet G I)
  refine ⟨le_trans ?_ (h S hS I x), fun m hm => ?_⟩
  · have := legPlateau_weight_mono hc (u := fun _ => 1)
      (v := fun y => (1 + rhoSet d (cellSet G I) y) ^ n) (fun _ => zero_le_one)
      (fun y => one_le_pow₀ (by linarith [hρ y])) (S *ᵥ restrictTo (cellSet G I) x)
    simpa using this
  · rw [Finset.mem_singleton.1 hm]
    refine le_trans ?_ (h S hS I x)
    refine legPlateau_weight_mono hc (u := fun y => (δ * rhoSet d (cellSet G I) y) ^ n)
      (v := fun y => (1 + rhoSet d (cellSet G I) y) ^ n)
      (fun y => pow_nonneg (mul_nonneg hδ (hρ y)) _) (fun y => ?_) _
    refine pow_le_pow_left₀ (mul_nonneg hδ (hρ y)) ?_ _
    nlinarith [hρ y, mul_le_mul_of_nonneg_right hδ1 (hρ y)]

/-- The matrix bounds and the local tests at an order `n` with weight `δ` carry over to the
schedule at the single order `n` with a smaller weight and a large starting amplitude. -/
theorem legPlateau_pass {l : ℕ} [NeZero l] {sc : Schedule} {d : RespData l}
    {G : Spatial.CellGrid l} {n : ℕ} {s C₀ δ δ₂ B0 Bp lA lam₂ : ℝ} (hn : n ∈ sc.orders)
    (hdw : sc.dw n s = δ) (hA1 : 1 ≤ sc.A s) (hl : 0 ≤ sc.lamOp) (hl' : sc.lamOp ≤ 1)
    (h2 : 0 < lam₂) (h2' : lam₂ ≤ 1) (hA : sc.A s ≤ lam₂ * (B0 + Bp)) (hδ₂ : 0 ≤ δ₂)
    (hδ : δ₂ ≤ δ) (hc : ∀ a, 0 ≤ d.mass a) (hJ : δ₂ ^ (4 * n) * d.J (2 * n) ≤ 1 / 10 ^ 12)
    (hM : MatrixBounds sc d s G) (hT : LocalTests sc d s C₀ 1) :
    MatrixBounds (legPlateau_sched n δ₂ s B0 Bp lA lam₂) d s G ∧
      LocalTests (legPlateau_sched n δ₂ s B0 Bp lA lam₂) d s C₀ 1 := by
  obtain ⟨sc₂, hsc₂⟩ : ∃ sc₂, sc₂ = legPlateau_sched n δ₂ s B0 Bp lA lam₂ := ⟨_, rfl⟩
  have hA2 : sc₂.A s = B0 + Bp := by
    rw [hsc₂]
    change B0 + Bp * Real.exp (-(lA * (max s s - s))) = B0 + Bp
    simp
  have hl2 : sc₂.lamOp = lam₂ := by rw [hsc₂]; rfl
  have hb : ∀ x : Site l → ℂ, sc.Lfun s * sc.Lam d.mass s x ≤
      sc₂.Lfun s * sc₂.Lam d.mass s x := by
    intro x
    unfold Schedule.Lfun Schedule.Lam
    rw [hA2, hl2]
    exact legPlateau_bound hl hl' hA1 h2 h2' hA
      (continuationTheoremSteps_wNorm_nonneg bStar hc x)
      (continuationTheoremSteps_wNorm_nonneg (4 / 3) hc x)
  have hAA : sc.A s ≤ B0 + Bp := by
    have h3 : 0 < B0 + Bp := by
      by_contra h
      push Not at h
      nlinarith
    nlinarith
  have hw : ∀ (B : Finset (Site l)) (v : Site l → ℂ),
      wNorm 4 d.mass (fun y => ((sc₂.dw n s * rhoSet d B y) ^ n : ℝ) * v y) ≤
        wNorm 4 d.mass (fun y => ((sc.dw n s * rhoSet d B y) ^ n : ℝ) * v y) := by
    intro B v
    have hρ := afterJump_rhoSet_nonneg d B
    have e : sc₂.dw n s = δ₂ := by rw [hsc₂]; rfl
    rw [e, hdw]
    exact legPlateau_weight_mono hc (fun y => pow_nonneg (mul_nonneg hδ₂ (hρ y)) _)
      (fun y => pow_le_pow_left₀ (mul_nonneg hδ₂ (hρ y))
        (mul_le_mul_of_nonneg_right hδ (hρ y)) _) v
  have hord : ∀ m ∈ sc₂.orders, m = n := by
    rw [hsc₂]
    exact fun m hm => Finset.mem_singleton.1 hm
  rw [← hsc₂]
  refine ⟨⟨fun m hm => ?_, fun S hS => ⟨fun x => ?_, fun I x m hm => ?_⟩⟩,
    fun B hB hdiam x hx S hS => ⟨?_, fun m hm => ?_⟩⟩
  · rw [hord m hm, hsc₂]
    exact hJ.trans (by norm_num)
  · refine ((hM.2 S hS).1 x).trans (mul_le_mul_of_nonneg_right ?_
      (continuationTheoremSteps_wNorm_nonneg _ hc x))
    rw [hA2]
    exact pow_le_pow_left₀ (by linarith) hAA 2
  · rw [hord m hm]
    exact (hw _ _).trans (((hM.2 S hS).2 I x n hn).trans (hb _))
  · have h3 := (hT B hB hdiam x hx S hS).1
    rw [one_mul] at h3 ⊢
    exact h3.trans (hb x)
  · rw [hord m hm]
    have h3 := (hT B hB hdiam x hx S hS).2 n hn
    rw [one_mul] at h3 ⊢
    exact (hw _ _).trans (h3.trans (hb x))


end Anderson2D.Trans
