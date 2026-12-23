module

public import Anderson2D.Growth.Plateau
public import Anderson2D.Inner.LegOrder
public import Anderson2D.Legs.LastEntry
public import Anderson2D.Trans.LegCompare
public import Anderson2D.Trans.LegPlateau
public import Anderson2D.Unif.Envelope
public import Anderson2D.Unif.RestartEntry
public import Anderson2D.Unif.StepCarry

/-!
# One leg from its start to its end node

The recovery of §9.2 with the entry logarithm (34.13) [trn:logs] and the envelope on one leg, and
the bounds on its terminal part with constants free of the starting data.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif
open Anderson2D.Lists Anderson2D.Probe Anderson2D.Growth Anderson2D.RLists Anderson2D.Inner
open scoped Matrix.Norms.L2Operator

namespace Anderson2D.Trans

/-! ### Events and stops -/

/-- Two events of conditional probability at most `V^{−D}` cover one at `V^{−(D−1)}`, `V ≥ 2`. -/
theorem legReturns_union {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {l : ℕ}
    {A B S₁ S₂ : Set Ω} {D : ℝ} (hV : 2 ≤ (l : ℝ) ^ 2) (h1 : CondFail l μ A S₁ D)
    (h2 : CondFail l μ A S₂ D) (hB : ∀ ω ∈ A, ω ∈ B → ω ∈ S₁ ∨ ω ∈ S₂) :
    CondFail l μ A B (D - 1) := by
  have hV0 : 0 < (l : ℝ) ^ 2 := by linarith
  have hsub : A ∩ B ⊆ (A ∩ S₁) ∪ (A ∩ S₂) := fun ω ⟨ha, hb⟩ =>
    (hB ω ha hb).imp (fun h => ⟨ha, h⟩) fun h => ⟨ha, h⟩
  have h3 : ((l : ℝ) ^ 2) ^ (-D) + ((l : ℝ) ^ 2) ^ (-D) ≤ ((l : ℝ) ^ 2) ^ (-(D - 1)) := by
    rw [show -(D - 1) = -D + 1 by ring, Real.rpow_add hV0, Real.rpow_one]
    nlinarith [Real.rpow_pos_of_pos hV0 (-D)]
  have h0 : 0 ≤ ((l : ℝ) ^ 2) ^ (-D) := (Real.rpow_pos_of_pos hV0 _).le
  unfold CondFail at *
  calc μ (A ∩ B) ≤ μ (A ∩ S₁) + μ (A ∩ S₂) := (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ _ := add_le_add h1 h2
    _ = ENNReal.ofReal (((l : ℝ) ^ 2) ^ (-D) + ((l : ℝ) ^ 2) ^ (-D)) * μ A := by
        rw [ENNReal.ofReal_add h0 h0, add_mul]
    _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal h3) _

/-- A bound on a subset of the start event is a bound on the event. -/
theorem legReturns_condFail_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {l : ℕ}
    {A A' S B : Set Ω} {D : ℝ} (h : CondFail l μ A' S D) (hA : A' ⊆ A)
    (hB : ∀ ω ∈ A, ω ∈ B → ω ∈ A' ∧ ω ∈ S) : CondFail l μ A B D := by
  unfold CondFail at *
  exact (measure_mono fun ω (hω : ω ∈ A ∩ B) => hB ω hω.1 hω.2).trans
    (h.trans (mul_le_mul_right (measure_mono hA) _))

/-- The first bad node and its two properties. -/
private theorem legReturns_firstBad {Ω : Type*} (bad : ℕ → Ω → Prop) (jmax : ℕ) (ω : Ω) :
    (∀ j < firstBad bad jmax ω, ¬ bad j ω) ∧
      ∀ j ≤ jmax, (∀ j' < j, ¬ bad j' ω) → j ≤ firstBad bad jmax ω := by
  refine ⟨fun j hj hb => ?_, fun j hj h => ?_⟩
  · have hle := firstBad_le bad jmax ω
    have := (firstBad_le_iff bad jmax ω j).2 (Or.inr ⟨j, le_rfl, by omega, hb⟩)
    omega
  · by_contra hc
    push Not at hc
    rcases (firstBad_le_iff bad jmax ω _).1 le_rfl with h1 | ⟨i, hi, -, hb⟩
    · omega
    · exact h i (by omega) hb

section Run

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The hypotheses of a run are monotone in the threshold `N₀`. -/
theorem legReturns_runHyps_mono {r : Run l n Ωs} {gp : GuardPar} {aH Ng N0 N0' AF D : ℝ}
    (h : RunHyps r gp aH Ng N0 AF D) (hN : N0' ≤ N0) : RunHyps r gp aH Ng N0' AF D := by
  obtain ⟨h1, h2, h3, h4, ⟨s1, s2, s3, s4, s5⟩, h6, h7⟩ := h
  exact ⟨h1, h2, h3, h4, ⟨s1, s2, s3, hN.trans s4, s5⟩, h6, h7⟩

/-- The minimum of a stop and a first bad node is a stop. -/
private theorem legReturns_min_stop (r : Run l n Ωs) {τ : GridSpace (Site l) n Ωs → ℕ}
    (hτ : r.IsStop τ) (bad : ℕ → GridSpace (Site l) n Ωs → Prop)
    (hbad : ∀ j, MeasurableSet[gridPast (r.k₀ + j)] {ω | bad j ω}) (jmax : ℕ) :
    r.IsStop fun ω => min (τ ω) (firstBad bad jmax ω) := by
  refine ⟨fun j => ?_, fun ω => (Nat.add_le_add_left (min_le_left _ _) _).trans (hτ.2 ω)⟩
  have h2 := firstBad_measurable gridPast gridPast_mono bad jmax r.k₀ hbad j
  have e : {ω | min (τ ω) (firstBad bad jmax ω) ≤ j} =
      {ω | τ ω ≤ j} ∪ {ω | firstBad bad jmax ω ≤ j} := by
    ext ω
    simp [min_le_iff]
  rw [e]
  exact (hτ.1 j).union h2

/-- The first node at which a condition measurable at its node fails, capped after `N`, is a stop.
-/
theorem legReturns_stop (r : Run l n Ωs) (Q : ℕ → GridSpace (Site l) n Ωs → Prop)
    (hQ : ∀ j, MeasurableSet[gridPast (r.k₀ + j)] {ω | Q j ω}) (N : ℕ) (hN : r.k₀ + N < n) :
    ∃ τ : GridSpace (Site l) n Ωs → ℕ, r.IsStop τ ∧ (∀ ω j, j < τ ω → Q j ω) ∧
      ∀ ω j, (∀ j' ≤ j, Q j' ω) → j ≤ N → j < τ ω := by
  refine ⟨firstBad (fun j ω => ¬ Q j ω) (N + 1), ⟨firstBad_measurable gridPast gridPast_mono _
    (N + 1) r.k₀ fun j => (hQ j).compl, fun ω => ?_⟩, fun ω j hj => ?_, fun ω j h hj => ?_⟩
  · have := firstBad_le (fun j ω => ¬ Q j ω) (N + 1) ω
    omega
  · exact not_not.1 ((legReturns_firstBad _ _ ω).1 j hj)
  · exact (legReturns_firstBad (fun j ω => ¬ Q j ω) (N + 1) ω).2 (j + 1) (by omega)
      fun j' hj' => not_not.2 (h j' (by omega))

/-- The run restarted at the relative node `j'` with the frozen potential there. -/
def legReturns_shift (r : Run l n Ωs) (j' : ℕ) : Run l n Ωs :=
  { r with k₀ := r.k₀ + j', z₀ := fun ω => (r.st ω j').2 }

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The restarted run follows the run from `j'` on where that is alive at `j'`. -/
private theorem legReturns_shift_st (r : Run l n Ωs) (j' : ℕ) (ω : GridSpace (Site l) n Ωs)
    (h : (r.st ω j').1 = true) (m : ℕ) : (legReturns_shift r j').st ω m = r.st ω (j' + m) := by
  induction m with
  | zero =>
    simp only [legReturns_shift, Run.st, frozenSeq, Nat.add_zero]
    exact Prod.ext h.symm rfl
  | succ m ih =>
    simp only [legReturns_shift, Run.st] at ih ⊢
    rw [show j' + (m + 1) = (j' + m) + 1 by omega]
    simp only [frozenSeq]
    rw [ih, show r.k₀ + j' + m = r.k₀ + (j' + m) by omega]
    rfl

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The node times of the restarted run. -/
private theorem legReturns_shift_t (r : Run l n Ωs) (j' m : ℕ) :
    (legReturns_shift r j').t m = r.t (j' + m) := by
  simp only [legReturns_shift, Run.t]
  rw [Nat.add_assoc]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The state data of the restarted run. -/
private theorem legReturns_shift_dat (r : Run l n Ωs) (j' : ℕ) (ω : GridSpace (Site l) n Ωs)
    (h : (r.st ω j').1 = true) (m : ℕ) :
    (legReturns_shift r j').dat ω m = r.dat ω (j' + m) := by
  have h1 := legReturns_shift_st r j' ω h m
  have h2 := legReturns_shift_t r j' m
  simp only [Run.dat]
  rw [h1, h2]
  rfl

end Run

/-! ### The entry logarithm on one leg -/

/-- (34.13) [trn:logs] on one leg from any starting logarithm `i'`, with one constant for every
leg schedule of order `k`, weight `δ` and amplitude at most `A_max`. -/
theorem legReturns_entry (gp : GuardPar) (hgp : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac)
    (aH D : ℝ) (hD : 0 < D) (K0 K60 K120 κm κp : ℝ) (hκ : 0 < κm) (hκ' : κm ≤ κp) (k : ℕ)
    (hk : 600 ≤ k) (δ Amin Amax : ℝ) (hδ : 0 < δ) (hA : 1 ≤ Amax) (Ck : ℝ) :
    ∃ C cvol : ℝ, 0 < C ∧ 0 < cvol ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs) (Ng : ℝ)
      (τ : GridSpace (Site l) n Ωs → ℕ) (j' : ℕ) (i' : ℝ) (Gs : ℕ → Spatial.CellGrid l)
      (A : Set (GridSpace (Site l) n Ωs)) (sc : Schedule),
      sc.Valid δ Amin → sc.k = k → (∀ s, sc.A s ≤ Amax) →
      RunHyps r gp aH Ng N0 AF D → pVol l ≤ cvol / r.γ → r.IsStop τ → r.AliveBefore τ →
      Real.log (1 / r.γ) ≤ i' → MeasurableSet[gridPast (r.k₀ + j')] A →
      (∀ ω ∈ A, j' < τ ω ∧ LogCapLe (r.dat ω j') i') →
      (∀ ω j, j' ≤ j → j < τ ω → (Gs j).Comparable κm κp (ellOf (r.dat ω j)) ∧
        (r.dat ω j).J 0 ≤ K0 ∧ (r.dat ω j).J 60 ≤ K60 ∧ (r.dat ω j).J 120 ≤ K120 ∧
        (r.dat ω j).J (2 * k) ≤ Ck ∧ MatrixBounds sc (r.dat ω j) (r.t j) (Gs j)) →
      JointFailureBound (gridMeasure P) (gridPast (r.k₀ + j'))
        (A ∩ {ω | ∃ j, j' ≤ j ∧ j < τ ω ∧ ¬ LogCapLe (r.dat ω j)
          (35 * (1 + i') + C * (√(1 + (r.t j - r.t j')) +
            (r.t j - r.t j') * √r.γ + Real.log (2 + (r.t j - r.t j'))))})
        (2 * ((l : ℝ) ^ 2) ^ (-D)) := by
  obtain ⟨C, cv, hC, hcv, AF0, H⟩ := RLists.last_entry gp hgp aH D hD K0 K60 K120 κm κp hκ hκ'
    (refSched k δ Amax) δ Amax (refSched_valid hk hδ hA) (show 264 < k by omega) Ck
  refine ⟨C, cv, hC, hcv, AF0, fun AF hAF => ?_⟩
  obtain ⟨N0, H⟩ := H AF hAF
  refine ⟨N0, ?_⟩
  intro l _ n Ωs _ P _ r Ng τ j' i' Gs A sc hv hk' hAm hR hvol hτ hal hi hA' hst hnode
  refine H l n Ωs P r Ng τ j' i' Gs A hR hvol hτ hal hi hA' hst fun ω j hj hjτ => ?_
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hnode ω j hj hjτ
  have hc := (unifLegGood_guard_pos r hR.2.1 hR.2.2.2.2.1.1 ω j (hal ω j hjτ).2).2.1
  have := plateau_point l sc δ Amin Amax (r.t j) (r.dat ω j) (Gs j) hv (hAm _) hc n6
  rw [hk'] at this
  exact ⟨n1, n2, n3, n4, n5, this⟩

/-- The bound of (34.13) [trn:logs] after the time `v` from the starting logarithm `i'`. -/
def legReturns_log (C i' v γ : ℝ) : ℝ :=
  35 * (1 + i') + C * (√(1 + v) + v * √γ + Real.log (2 + v))

/-- The bound increases in the elapsed time. -/
theorem legReturns_log_mono {C i' v v' γ : ℝ} (hC : 0 ≤ C) (hv : 0 ≤ v) (h : v ≤ v') :
    legReturns_log C i' v γ ≤ legReturns_log C i' v' γ := by
  unfold legReturns_log
  have h1 : √(1 + v) ≤ √(1 + v') := Real.sqrt_le_sqrt (by linarith)
  have h2 : v * √γ ≤ v' * √γ := mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)
  have h3 : Real.log (2 + v) ≤ Real.log (2 + v') := Real.log_le_log (by linarith) (by linarith)
  have := mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1 h2) h3) hC
  linarith

set_option maxHeartbeats 1000000 in
-- the recovery and the entry logarithm share one chain of constants
/-- The leg recovery of §9.2 with the entry logarithm (34.13) [trn:logs] on one leg: outside
conditional probability `V^{−(D−2)}` the node tests hold with the ceilings `H_j°` fixed before the
order, and the entry logarithm is at most `35(1 + i') + C(√(1 + v) + v√γ + log(2 + v))` after the
time `v`. -/
theorem legReturns_first (aH D κm κp mlo mhi b B Cinit Cε : ℝ) (Rst : ℝ → ℝ) (hD : 0 < D)
    (hκ : 0 < κm ∧ κm ≤ 1 / 4 ∧ 4 ≤ κp) (hm : 0 < mlo ∧ mlo ≤ mhi) (hb : 0 < b ∧ b ≤ B)
    (hC : 2 ≤ Cinit) (hCε : 0 < Cε) (hRst : ∀ w, 1 ≤ Rst w) :
    ∃ Hc : ℕ → ℝ, (∀ j ∈ ({0, 60, 120} : Finset ℕ), 0 < Hc j) ∧ ∃ Dj : ℕ → ℝ → ℝ,
    ∀ Hp : ℕ → ℝ, (∀ j ∈ ({0, 60} : Finset ℕ), 0 ≤ Hp j) →
    ∀ q J KV K40 : ℝ, 0 < q → q < 1 → 1 ≤ J →
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → 600 ≤ k → ∃ δn : ℝ, 0 < δn ∧ δn ≤ 1 ∧ ∀ H120p : ℝ, 0 ≤ H120p →
    ∃ W : Finset ℝ, 1 ∈ W ∧ (∀ w ∈ W, 0 < w) ∧
    ∃ δk0 : ℝ, 0 < δk0 ∧ ∀ δk : ℝ, 0 < δk → δk ≤ δk0 →
    ∃ lamOp lamA : ℝ, 0 < lamOp ∧ lamOp ≤ 1 ∧ 0 < lamA ∧ ∃ A0 : ℝ, 1 ≤ A0 ∧
    ∀ Cin : ℝ, ∃ Ap0 : ℝ, 0 ≤ Ap0 ∧ ∀ Ap : ℝ, Ap0 ≤ Ap →
    ∀ gp : GuardPar, gp.q = q → gp.J = J → gp.KV = KV → gp.K40 = K40 → 1 ≤ gp.Ac →
    ∃ C cvol : ℝ, 0 < C ∧ 0 < cvol ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs) (Ng i i' : ℝ)
      (τ : GridSpace (Site l) n Ωs → ℕ) (Gs : ℕ → Spatial.CellGrid l)
      (A : Set (GridSpace (Site l) n Ωs)),
      2 ≤ (l : ℝ) ^ 2 → RunHyps r gp aH Ng N0 AF D → pVol l ≤ cvol / r.γ → r.IsStop τ →
      r.AliveBefore τ → r.t 0 = i → Real.log (1 / r.γ) ≤ i → Real.log (1 / r.γ) ≤ i' →
      (∀ j, (Gs j).Comparable (1 / 2) 2 (Spatial.ellAt (1 / r.γ) (r.t j)) ∧
        ∀ I, IsRect (cellSet (Gs j) I)) →
      (∀ j ∈ ({60, 120} : Finset ℕ), ∀ s, 2 * Hc 0 < ceilH (Hc 0) (Hp 0) i s →
        Dj j (Hc 0 + Hp 0) ≤ ceilH (Hc j) (Function.update Hp 120 H120p j) i s) →
      MeasurableSet[gridPast r.k₀] A →
      (∀ ω ∈ A, 0 < τ ω ∧ LogCapLe (r.dat ω 0) i' ∧
        LegEntry (legSched k δk δn Cinit i A0 Ap lamA lamOp) (r.dat ω 0) i (Gs 0) 6 Hc
          (Function.update Hp 120 H120p) ((l : ℝ) ^ 2) Cin k) →
      (∀ ω ∈ A, ∀ j < τ ω, legCompare_trkAt r κm κp mlo mhi b B Cε Rst W j ω) →
      CondFail l (gridMeasure P) A {ω | ∃ j < τ ω,
        ¬ (NodeTests (legSched k δk δn Cinit i A0 Ap lamA lamOp) (r.dat ω j) (r.t j) i (Gs j) 6
            {0, 60, 120} Hc (Function.update Hp 120 H120p) ((l : ℝ) ^ 2) ∧
          LogCapLe (r.dat ω j) (legReturns_log C i' (r.t j - i) r.γ))} (D - 2) := by
  classical
  obtain ⟨Hc, hHc, Dj, H⟩ := leg_recovery_all' aH D κm κp mlo mhi b B Cinit 6 Cε Rst hD hκ hm hb
    hC (by norm_num) hCε hRst
  refine ⟨Hc, hHc, Dj, fun Hp hHp q J KV K40 hq0 hq1 hJ => ?_⟩
  obtain ⟨k₀, H⟩ := H Hp hHp q J KV K40 hq0 hq1 hJ
  refine ⟨k₀, fun k hk hk6 => ?_⟩
  obtain ⟨δn, hδn, hδn1, H⟩ := H k hk hk6
  refine ⟨δn, hδn, hδn1, fun H120p hH120 => ?_⟩
  obtain ⟨W, hW1, hW, δk0, hδk0, H⟩ := H H120p hH120
  refine ⟨W, hW1, hW, δk0, hδk0, fun δk hδk hδk1 => ?_⟩
  obtain ⟨lamOp, D1, lamA, hl, hl1, hlA, -, A0, hA0, H⟩ := H δk hδk hδk1
  refine ⟨lamOp, lamA, hl, hl1, hlA, A0, hA0, fun Cin => ?_⟩
  obtain ⟨Ap0, H⟩ := H Cin
  refine ⟨max Ap0 0, le_max_right _ _, fun Ap hAp gp h1 h2 h3 h4 h5 => ?_⟩
  have hAp0 : 0 ≤ Ap := (le_max_right _ _).trans hAp
  obtain ⟨cv₁, hcv₁, AF₁, H⟩ := H Ap ((le_max_left _ _).trans hAp) gp h1 h2 h3 h4 h5
  set Hq : ℕ → ℝ := Function.update Hp 120 H120p with hHq
  have hHq0 : ∀ j ∈ ({0, 60, 120} : Finset ℕ), 0 ≤ Hq j := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    · rw [hHq, Function.update_of_ne (by norm_num)]; exact hHp 0 (by simp)
    · rw [hHq, Function.update_of_ne (by norm_num)]; exact hHp 60 (by simp)
    · rw [hHq, Function.update_self]; exact hH120
  obtain ⟨C, cv₂, hC0, hcv₂, AF₂, E⟩ := legReturns_entry gp ⟨by rw [h1]; exact hq0,
    by rw [h1]; exact hq1, by rw [h2]; exact hJ, h5⟩ aH D hD (Hc 0 + Hq 0) (Hc 60 + Hq 60)
    (Hc 120 + Hq 120) (1 / 2) 2 (by norm_num) (by norm_num) k hk6 δk A0 (A0 + Ap) hδk
    (by linarith) (4 / δk ^ (4 * k))
  refine ⟨C, min cv₁ cv₂, hC0, lt_min hcv₁ hcv₂, max AF₁ AF₂, fun AF hAF => ?_⟩
  obtain ⟨N₁, H⟩ := H AF ((le_max_left _ _).trans hAF)
  obtain ⟨N₂, E⟩ := E AF ((le_max_right _ _).trans hAF)
  refine ⟨max N₁ N₂, ?_⟩
  intro l _ n Ωs _ P _ r Ng i i' τ Gs A hV hR hvol hτ hal ht0 hlog hlog' hGs hceil hA hstart hcomp
  have hγ : 0 < r.γ := hR.2.2.2.2.1.1
  set sc := legSched k δk δn Cinit i A0 Ap lamA lamOp with hsc
  have hti : ∀ j, i ≤ r.t j := fun j => by
    rw [← ht0]
    exact chain_time_mono r.g (by omega)
  -- the node tests before the stop
  have F1 := H l n Ωs P r Ng i τ Gs (fun _ => (l : ℝ) ^ 2) A
    (legReturns_runHyps_mono hR (le_max_left _ _))
    (hvol.trans (div_le_div_of_nonneg_right (min_le_left _ _) hγ.le)) hτ hal ht0 hlog hGs hceil hA
    (fun ω hω => (hstart ω hω).2.2)
    (fun ω hω j hj => ⟨hcomp ω hω j hj (Gs j) (hGs j).1, (hal ω j hj).2.2.2⟩)
  -- the stop at the first failure of a test
  set bad : ℕ → GridSpace (Site l) n Ωs → Prop := fun j ω =>
    ¬ ((r.st ω j).2 ∈ r.guard ω (r.k₀ + j) ∧
      NodeTests sc (r.dat ω j) (r.t j) i (Gs j) 6 {0, 60, 120} Hc Hq ((l : ℝ) ^ 2)) with hbad
  have hstop := legReturns_min_stop r hτ bad (fun j => legPlateau_nodeMeas r sc (Gs j) 6 i
    {0, 60, 120} Hc Hq ((l : ℝ) ^ 2) hγ hR.2.1 hR.2.2.1 j) n
  set τ' : GridSpace (Site l) n Ωs → ℕ := fun ω => min (τ ω) (firstBad bad n ω) with hτ'
  have hτ'1 : ∀ ω j, j < τ' ω → j < τ ω ∧
      NodeTests sc (r.dat ω j) (r.t j) i (Gs j) 6 {0, 60, 120} Hc Hq ((l : ℝ) ^ 2) := by
    intro ω j hj
    have h := (legReturns_firstBad bad n ω).1 j (hj.trans_le (min_le_right _ _))
    exact ⟨hj.trans_le (min_le_left _ _), (not_not.1 h).2⟩
  have hvalid : sc.Valid δk A0 :=
    legSched_valid k δk δn Cinit i A0 Ap lamA lamOp hk6 hδk ⟨hδn, hδn1⟩ hA0 hAp0 hlA.le ⟨hl, hl1⟩
  have hAmax : ∀ s, sc.A s ≤ A0 + Ap := by
    intro s
    change A0 + Ap * Real.exp (-(lamA * (max s i - i))) ≤ _
    have h1 : Real.exp (-(lamA * (max s i - i))) ≤ 1 := Real.exp_le_one_iff.2 (by
      have : 0 ≤ lamA * (max s i - i) := mul_nonneg hlA.le (by linarith [le_max_right s i])
      linarith)
    linarith [mul_le_mul_of_nonneg_left h1 hAp0]
  have F2 := E l n Ωs P r Ng τ' 0 i' Gs A sc hvalid rfl hAmax
    (legReturns_runHyps_mono hR (le_max_right _ _))
    (hvol.trans (div_le_div_of_nonneg_right (min_le_right _ _) hγ.le)) hstop
    (fun ω j hj => hal ω j (hτ'1 ω j hj).1) hlog' hA
    (fun ω hω => by
      obtain ⟨a1, a2, a3⟩ := hstart ω hω
      refine ⟨lt_min a1 ?_, a2⟩
      refine (legReturns_firstBad bad n ω).2 1 ?_ fun j' hj' => ?_
      · have := hτ.2 ω
        omega
      · obtain rfl : j' = 0 := by omega
        rw [hbad]
        refine not_not.2 ⟨(hal ω 0 a1).2, ?_⟩
        rw [ht0]
        exact a3.1)
    (fun ω j _ hj => by
      obtain ⟨-, c1, c2, -⟩ := hτ'1 ω j hj
      have hell : ellOf (r.dat ω j) = Spatial.ellAt (1 / r.γ) (r.t j) :=
        legPlateau_ellOf _ _ _ hγ _
      have hJ' : ∀ jj ∈ ({0, 60, 120} : Finset ℕ), (r.dat ω j).J jj ≤ Hc jj + Hq jj :=
        fun jj hjj => (c1 jj hjj).trans (legPlateau_ceil_le (hHq0 jj hjj) (hti j))
      refine ⟨by rw [hell]; exact (hGs j).1, hJ' 0 (by simp), hJ' 60 (by simp),
        hJ' 120 (by simp), ?_, c2⟩
      have h6 := c2.1 k (by simp [hsc, legSched])
      have h7 : sc.dw k (r.t j) = δk := by simp [hsc, legSched]
      rw [h7] at h6
      rw [le_div_iff₀ (by positivity)]
      linarith)
  -- the union
  have hF2 : CondFail l (gridMeasure P) A (A ∩ {ω | ∃ j, 0 ≤ j ∧ j < τ' ω ∧ ¬ LogCapLe (r.dat ω j)
      (35 * (1 + i') + C * (√(1 + (r.t j - r.t 0)) + (r.t j - r.t 0) * √r.γ +
        Real.log (2 + (r.t j - r.t 0))))}) (D - 1) := by
    have h := F2 A hA
    unfold CondFail
    refine h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    have hV0 : 0 < (l : ℝ) ^ 2 := by linarith
    rw [show -(D - 1) = -D + 1 by ring, Real.rpow_add hV0, Real.rpow_one]
    nlinarith [Real.rpow_pos_of_pos hV0 (-D)]
  have hF1 : CondFail l (gridMeasure P) A {ω | ∃ j < τ ω, ¬ NodeTests sc (r.dat ω j) (r.t j) i
      (Gs j) 6 {0, 60, 120} Hc Hq ((l : ℝ) ^ 2)} D := F1
  have h2D := legReturns_union hV (legCompare_condFail_exp (by linarith) (by linarith) hF1) hF2
    (B := {ω | ∃ j < τ ω, ¬ (NodeTests sc (r.dat ω j) (r.t j) i (Gs j) 6 {0, 60, 120} Hc Hq
      ((l : ℝ) ^ 2) ∧ LogCapLe (r.dat ω j) (legReturns_log C i' (r.t j - i) r.γ))}) ?_
  · rwa [show D - 1 - 1 = D - 2 by ring] at h2D
  rintro ω hω ⟨j, hj, hnot⟩
  by_contra hno
  rw [not_or] at hno
  obtain ⟨g1, g2⟩ := hno
  have hNT : ∀ j < τ ω, NodeTests sc (r.dat ω j) (r.t j) i (Gs j) 6 {0, 60, 120} Hc Hq
      ((l : ℝ) ^ 2) := fun j hj => by
    by_contra h
    exact g1 ⟨j, hj, h⟩
  refine hnot ⟨hNT j hj, ?_⟩
  by_contra h
  refine g2 ⟨hω, j, Nat.zero_le _, lt_min hj ?_, ?_⟩
  · refine (legReturns_firstBad bad n ω).2 (j + 1) ?_ fun j' hj' => ?_
    · have := hτ.2 ω
      omega
    · exact not_not.2 ⟨(hal ω j' (by omega)).2, hNT j' (by omega)⟩
  · rw [ht0]
    exact h

/-! ### Terminal bounds -/

/-- The premise on the ceilings of the leg recovery from one inequality on the excesses. -/
theorem legReturns_ceil {Hc0 Hp0 D Hcj Hpj : ℝ} (h0 : 0 < Hc0) (h0' : 0 < Hp0) (hj : 0 ≤ Hcj)
    (h : max D 0 * Hp0 / Hc0 ≤ Hpj) (i s : ℝ) (hs : 2 * Hc0 < ceilH Hc0 Hp0 i s) :
    D ≤ ceilH Hcj Hpj i s := by
  unfold ceilH at hs ⊢
  set e := Real.exp (-(s - i) / 100)
  have he : 0 < e := Real.exp_pos _
  have h1 : Hc0 / Hp0 ≤ e := by
    rw [div_le_iff₀ h0']
    linarith
  have h2 : max D 0 ≤ Hpj * e := by
    calc max D 0 = max D 0 * Hp0 / Hc0 * (Hc0 / Hp0) := by field_simp
      _ ≤ Hpj * e := mul_le_mul h h1 (by positivity)
          ((div_nonneg (mul_nonneg (le_max_right _ _) h0'.le) h0.le).trans h)
  linarith [le_max_left D 0]

/-- An excess is at most `1` after a long time. -/
theorem legReturns_decay (a lam : ℝ) (hlam : 0 < lam) :
    ∃ T₀ : ℝ, 0 ≤ T₀ ∧ ∀ x, T₀ ≤ x → a * Real.exp (-(lam * x)) ≤ 1 := by
  refine ⟨|a| / lam, by positivity, fun x hx => ?_⟩
  rw [div_le_iff₀ hlam] at hx
  have h1 : a ≤ Real.exp (lam * x) := by
    have := Real.add_one_le_exp (lam * x)
    linarith [le_abs_self a]
  rw [Real.exp_neg]
  exact (mul_inv_le_iff₀ (Real.exp_pos _)).2 (by linarith)

/-- The plateau bounds at one order and a fixed weight on a comparable grid: from the node tests
of the schedule at the single order `k` and an amplitude at most `B_m`, the matrix bounds of the
reference schedule with weight `1/H` and amplitude `H` for every large `H`. -/
private theorem legReturns_terminal (κm κp KV : ℝ) (hκ : 0 < κm ∧ κm ≤ κp) (k : ℕ)
    (δ lam Bm : ℝ) (hδ : 0 < δ) (hl : 0 < lam) (hB : 1 ≤ Bm) :
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ Bm ≤ H₀ ∧ ∀ H : ℝ, H₀ ≤ H → ∀ (l : ℕ) [NeZero l] (d : RespData l)
      (G Gl : Spatial.CellGrid l) (s i A0 Ap lamA env : ℝ) (low : Finset ℕ) (Hc Hp : ℕ → ℝ),
      0 < d.h → (∀ a, 0 < d.mass a) → MassCap d KV → Gl.Comparable κm κp (ellOf d) →
      NodeTests (legPlateau_sched k δ i A0 Ap lamA lam) d s i G 6 low Hc Hp env →
      1 ≤ (legPlateau_sched k δ i A0 Ap lamA lam).A s →
      (legPlateau_sched k δ i A0 Ap lamA lam).A s ≤ Bm →
      d.J (2 * k) ≤ H ∧ GlobalNorm d (Bm ^ 2) ∧ MatrixBounds (refSched k (1 / H) H) d s Gl := by
  obtain ⟨Cc, hCc, hcell⟩ := highImprove_cells κm κp KV 6 hκ (by norm_num) k δ (2 * lam) Bm hδ
  refine ⟨max (max 1 Bm) (max Cc (4 / δ ^ (4 * k))), (le_max_left _ _).trans (le_max_left _ _),
    (le_max_right _ _).trans (le_max_left _ _), fun H hH => ?_⟩
  simp only [max_le_iff] at hH
  obtain ⟨⟨hH1, hHB⟩, hHC, hHJ⟩ := hH
  intro l _ d G Gl s i A0 Ap lamA env low Hc Hp hh hc hcap hGl hN hA1 hA
  set sc := legPlateau_sched k δ i A0 Ap lamA lam with hsc
  have hc0 : ∀ a, 0 ≤ d.mass a := fun a => (hc a).le
  obtain ⟨-, ⟨hJ, hM⟩, hT, -⟩ := hN
  have hJ1 := hJ k (Finset.mem_singleton_self k)
  have hJk : d.J (2 * k) ≤ 4 / δ ^ (4 * k) := by
    rw [le_div_iff₀ (by positivity)]
    have : sc.dw k s = δ := rfl
    rw [this] at hJ1
    linarith
  have hGN : GlobalNorm d (Bm ^ 2) :=
    continuationTheoremSteps_globalNorm_mono (fun S hS x => (hM S hS).1 x)
      (pow_le_pow_left₀ (by linarith) hA 2) hc0
  have hH0 : 0 < H := by linarith
  have hcw := hcell l ⟨k, {k}, fun _ _ => δ, fun _ => Bm, 2 * sc.lamOp⟩ d s Gl rfl (fun _ => rfl)
    rfl hB le_rfl hh hc hGl hcap (legPlateau_half (Finset.mem_singleton_self k) rfl hA1 hA hl.le
      hc0 hT)
  have hJ0 : 0 ≤ d.J (2 * k) := detect_J_nonneg d hc _
  have hH1' : 1 / H ≤ 1 := by rw [div_le_one hH0]; exact hH1
  have hH0' : 0 ≤ 1 / H := by positivity
  refine ⟨hJk.trans hHJ, hGN, fun m hm => ?_, fun S hS => ⟨fun x => ?_, fun I x m hm => ?_⟩⟩
  · obtain rfl : m = k := Finset.mem_singleton.1 hm
    change (1 / H) ^ (4 * m) * d.J (2 * m) ≤ 4
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0
      simp only [mul_zero, pow_zero, one_mul]
      simp only [mul_zero, pow_zero, div_one] at hJk
      exact hJk
    · have h1 : (1 / H) ^ (4 * m) ≤ 1 / H := by
        calc (1 / H) ^ (4 * m) ≤ (1 / H) ^ 1 := pow_le_pow_of_le_one hH0' hH1' (by omega)
          _ = 1 / H := pow_one _
      calc (1 / H) ^ (4 * m) * d.J (2 * m) ≤ 1 / H * H :=
            mul_le_mul h1 (hJk.trans hHJ) hJ0 hH0'
        _ ≤ 4 := by rw [one_div_mul_cancel hH0.ne']; norm_num
  · refine (hGN S hS x).trans (mul_le_mul_of_nonneg_right ?_
      (continuationTheoremSteps_wNorm_nonneg _ hc0 x))
    exact pow_le_pow_left₀ (by linarith) hHB 2
  · obtain rfl : m = k := Finset.mem_singleton.1 hm
    have hρ := afterJump_rhoSet_nonneg d (cellSet Gl I)
    have hx := continuationTheoremSteps_wNorm_nonneg (4 / 3) hc0 (restrictTo (cellSet Gl I) x)
    have hx' := continuationTheoremSteps_wNorm_nonneg bStar hc0 (restrictTo (cellSet Gl I) x)
    refine (le_trans ?_ (hcw S hS I x)).trans ?_
    · refine legPlateau_weight_mono hc0 (u := fun y => (1 / H * rhoSet d (cellSet Gl I) y) ^ m)
        (v := fun y => (1 + rhoSet d (cellSet Gl I) y) ^ m)
        (fun y => pow_nonneg (mul_nonneg hH0' (hρ y)) _) (fun y => ?_) _
      refine pow_le_pow_left₀ (mul_nonneg hH0' (hρ y)) ?_ _
      nlinarith [hρ y, mul_le_mul_of_nonneg_right hH1' (hρ y)]
    · unfold Schedule.Lfun Schedule.Lam
      change _ ≤ 1 * H ^ (2 + dExp) * (_ + H ^ (-dExp) * _)
      have hpow : H ^ (2 + dExp) * H ^ (-dExp) = H ^ 2 := by
        rw [← Real.rpow_add hH0, show (2 : ℝ) + dExp + -dExp = 2 by ring, Real.rpow_two]
      have h1 : 0 ≤ H ^ (2 + dExp) := (Real.rpow_pos_of_pos hH0 _).le
      calc Cc * wNorm (4 / 3) d.mass (restrictTo (cellSet Gl I) x)
          ≤ H ^ 2 * wNorm (4 / 3) d.mass (restrictTo (cellSet Gl I) x) :=
            mul_le_mul_of_nonneg_right (by nlinarith) hx
        _ = H ^ (2 + dExp) *
              (H ^ (-dExp) * wNorm (4 / 3) d.mass (restrictTo (cellSet Gl I) x)) := by
            rw [← mul_assoc, hpow]
        _ ≤ _ := by
            rw [one_mul]
            exact mul_le_mul_of_nonneg_left (by linarith) h1

/-- The volume bounds at a time `t ≤ p/100` with `log 𝔪 ≤ t`, for `l ≥ 32`: `𝔪²e^t ≤ l²/2`. -/
private theorem legReturns_volume {l : ℕ} {γ t : ℝ} (hγ : 0 < γ) (hl : (32 : ℝ) ≤ l)
    (hlog : Real.log (1 / γ) ≤ t) (ht : t ≤ pVol l / 100) :
    (1 / γ) ^ 2 * Real.exp t ≤ (l : ℝ) ^ 2 / 2 := by
  have hm : 0 < 1 / γ := by positivity
  have hV : 0 < (l : ℝ) ^ 2 := by positivity
  have hlogV : 0 ≤ Real.log ((l : ℝ) ^ 2) := Real.log_nonneg (by nlinarith)
  have h1 : 1 / γ ≤ Real.exp t := (Real.log_le_iff_le_exp hm).1 hlog
  have hlog2 : Real.log 1024 ≤ Real.log ((l : ℝ) ^ 2) :=
    Real.log_le_log (by norm_num) (by nlinarith)
  have hl2 : Real.log 1024 = 10 * Real.log 2 := by
    rw [show (1024 : ℝ) = 2 ^ 10 by norm_num, Real.log_pow]
    push_cast
    ring
  have h2 : 3 * t + Real.log 2 ≤ Real.log ((l : ℝ) ^ 2) := by
    unfold pVol at ht
    have := Real.log_two_gt_d9
    linarith
  have h3 : 2 * Real.exp (3 * t) ≤ (l : ℝ) ^ 2 := by
    rw [← Real.exp_log hV]
    refine le_trans (le_of_eq ?_) (Real.exp_le_exp.2 h2)
    rw [Real.exp_add, Real.exp_log two_pos]
    ring
  have h4 : (1 / γ) ^ 2 * Real.exp t ≤ Real.exp (3 * t) := by
    calc (1 / γ) ^ 2 * Real.exp t ≤ Real.exp t ^ 2 * Real.exp t :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm.le h1 2) (Real.exp_pos _).le
      _ = Real.exp (3 * t) := by
          rw [← pow_succ, ← Real.exp_natCast_mul]
          norm_num
  linarith

set_option maxHeartbeats 400000 in
-- the six conditions of the guard are checked in one context
/-- The end node of a leg: from the node before it, in the guard `(q, c, H₂, K_V, c)`, with
`J₀ + J₆₀ ≤ S`, the global norm at most `B_m²` and an entry logarithm at most `log(l²/4)`, an alive
node with gap `q` and cell masses at most `m_hi` lies in the guard. -/
private theorem legReturns_guard (q aH Bm : ℝ) (hq : 0 < q ∧ q < 1) (gp : GuardPar)
    (hgp : gp.q = q) :
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ, ∀ (l : ℕ) [NeZero l] (n : ℕ)
      (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (r : Run l n Ωs) (Ng D S mhi : ℝ)
      (ω : GridSpace (Site l) n Ωs) (m : ℕ) (G : Spatial.CellGrid l),
      RunHyps r gp aH Ng N0 AF D → (32 : ℝ) ≤ l → 1 ≤ S → 0 ≤ mhi → 0 ≤ Bm →
      Real.log (1 / r.γ) ≤ r.t (m + 1) → r.t (m + 1) ≤ pVol l / 100 →
      (r.st ω m).2 ∈ r.guard ω (r.k₀ + m) → (r.dat ω m).J 0 + (r.dat ω m).J 60 ≤ S →
      GlobalNorm (r.dat ω m) (Bm ^ 2) → LogCapLe (r.dat ω m) (Real.log ((l : ℝ) ^ 2 / 4)) →
      (r.st ω (m + 1)).1 = true →
      OpNormLe (analyticQ (r.dat ω (m + 1)).G (r.dat ω (m + 1)).β) q →
      G.Comparable (1 / 2) 2 (Spatial.ellAt (1 / r.γ) (r.t (m + 1))) →
      (∀ I, G.cellMass (r.dat ω (m + 1)).mass I ≤ mhi) → 36 * mhi ≤ gp.KV → 2 * S ≤ gp.J →
      Bm + 1 ≤ gp.Ac →
      2 ^ 40 + 2 * 3 ^ 40 / (1 - 2 ^ (-19 : ℝ)) * √(gp.KV * (2 * S)) ≤ gp.K40 →
      (r.st ω (m + 1)).2 ∈ r.guard ω (r.k₀ + (m + 1)) := by
  obtain ⟨AF₂, hSC⟩ := uniform_stepCarry q ⟨hq.1.le, hq.2⟩ aH 30 0
  obtain ⟨AF₃, hOS⟩ := highClosure_overshoot q ⟨hq.1.le, hq.2⟩ aH (Bm ^ 2)
  obtain ⟨AF₄, hRA⟩ := flow_rootAlong gp (by rw [hgp]; exact hq.2) (by rw [hgp]; exact hq.1.le) aH
  refine ⟨max AF₂ (max AF₃ AF₄), fun AF hAF => ?_⟩
  simp only [max_le_iff] at hAF
  obtain ⟨N₂, hSC⟩ := hSC AF hAF.1
  obtain ⟨N₃, hOS⟩ := hOS AF hAF.2.1
  obtain ⟨N₄, hRA⟩ := hRA AF hAF.2.2
  refine ⟨max N₂ (max N₃ N₄), ?_⟩
  intro l _ n Ωs _ r Ng D S mhi ω m G hR hl hS hmhi hBm hlog htN hg hJ hGN hcap hal hgap hG hmass
    hKV hcJ hcA hcI
  have hR3 := legReturns_runHyps_mono hR ((le_max_left _ _).trans (le_max_right N₂ _))
  have hR4 := legReturns_runHyps_mono hR ((le_max_right _ _).trans (le_max_right N₂ _))
  obtain ⟨hgpr, hbase, hz, hbm, hsz, hE, hgn⟩ := id hR
  obtain ⟨hγ, hγ1, hγV, hNg, hlN, -⟩ := id hsz
  have hV1 : (1024 : ℝ) ≤ (l : ℝ) ^ 2 := by nlinarith
  have hq' : r.gp.q = q := by rw [hgpr, hgp]
  have h00 : 0 ≤ r.t 0 := chain_time_nonneg r.g _
  have hlp : Real.log ((l : ℝ) ^ 2 / 4) ≤ pVol l := by
    have : Real.log ((l : ℝ) ^ 2 / 4) ≤ Real.log ((l : ℝ) ^ 2) :=
      Real.log_le_log (by linarith) (by linarith)
    unfold pVol
    linarith
  obtain ⟨s1, -, s3, -⟩ := hSC l n Ωs r Ng _ D ω m ((le_max_left _ _).trans hNg) hsz hE hq'
    (hbm ω) hgn hg _ hlp hcap
  have hdom := (hRA l n Ωs r Ng D ω m hR4.2.2.2.2.1 hE hgpr (hbm ω) h00 hgn hal).1
  have hGN' := hOS l n Ωs r Ng D ω m _ hR3.2.2.2.2.1 hE hq' (hbm ω) h00 hgn hal (sq_nonneg _)
    le_rfl hGN
  have hJ' := s3 S hS hJ
  obtain ⟨hcp, hh0, hP, hD0, -⟩ := legPlateau_state (hbase.2 ω) hγ hdom
  have hcp' : ∀ a, 0 < (r.dat ω (m + 1)).mass a := hcp
  have hJ0 := detect_J_nonneg (r.dat ω (m + 1)) hcp' 0
  have hJ60 := detect_J_nonneg (r.dat ω (m + 1)) hcp' 60
  have hell : ellOf (r.dat ω (m + 1)) = Spatial.ellAt (1 / r.γ) (r.t (m + 1)) :=
    legPlateau_ellOf _ _ _ hγ _
  have hmc : MassCap (r.dat ω (m + 1)) gp.KV := by
    have h1 := massCap_of_cells (1 / 2) 2 mhi (by norm_num) hmhi l (r.dat ω (m + 1)) G hcp' hh0
      (by rw [hell]; exact i9_ell_one hγ hγ1 (chain_time_nonneg r.g _)) (by rw [hell]; exact hG)
      hmass
    exact continuationTheoremSteps_massCap_mono h1 (by linarith)
  have he : 2 * Ng ^ (-(9 / 2 : ℝ)) ≤ 1 := by
    have h0 : 0 < Ng := by linarith
    have h1 : Ng ^ (-(9 / 2) : ℝ) ≤ Ng ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [Real.rpow_neg_one] at h1
    have h2 : Ng⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  change (r.st ω (m + 1)).2 ∈ respGuardSet' _ _ _ _ _ _ _ _ _ _ _ _
  rw [hgpr]
  refine ⟨hdom, ⟨by rw [hgp]; exact hgap, ?_, fun x => ?_, ?_, hmc, ?_⟩, fun a => ?_⟩
  · change (r.dat ω (m + 1)).J 0 ≤ gp.J
    linarith
  · refine (hGN' _ (Set.mem_insert _ _) x).trans (mul_le_mul_of_nonneg_right ?_
      (continuationTheoremSteps_wNorm_nonneg _ (fun a => (hcp' a).le) x))
    have h1 : (Bm + 1) ^ 2 ≤ gp.Ac ^ 2 := pow_le_pow_left₀ (by linarith) hcA 2
    nlinarith
  · exact (highClosure_I40 (r.dat ω (m + 1)) gp.KV (2 * S) hcp' hD0 hP hmc
      (by linarith)).trans hcI
  · have h1 := legReturns_volume hγ hl hlog htN
    have h2 : 1 / (r.dat ω (m + 1)).h = (1 / r.γ) ^ 2 * Real.exp (r.t (m + 1)) := by
      change 1 / (remVar r.γ (r.t (m + 1)) / (1 / r.γ)) = _
      unfold remVar
      rw [Real.exp_neg]
      have := Real.exp_pos (r.t (m + 1))
      field_simp
    change 1 / (r.dat ω (m + 1)).h ≤ _
    rw [h2]
    linarith
  · have h1 := (le_max_left _ _).trans ((le_max_right _ _).trans (s1 a a a))
    rw [Real.exp_add, Real.exp_log (by linarith), Real.exp_log two_pos] at h1
    refine h1.trans ?_
    linarith

/-! ### One leg -/

section Leg

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The premises on a leg through its end node `N`: alive and in the guard before `N`, alive at `N`
with gap `q`, and the comparisons at every node. -/
def legReturns_reach (r : Run l n Ωs) (q κm κp mlo mhi b B Cε : ℝ) (Rst : ℝ → ℝ) (W : Finset ℝ)
    (N : ℕ) (ω : GridSpace (Site l) n Ωs) : Prop :=
  (∀ j < N, (r.st ω j).1 = true ∧ (r.st ω j).2 ∈ r.guard ω (r.k₀ + j)) ∧ (r.st ω N).1 = true ∧
    (∀ j ≤ N, legCompare_trkAt r κm κp mlo mhi b B Cε Rst W j ω) ∧
    OpNormLe (analyticQ (r.dat ω N).G (r.dat ω N).β) q

/-- The bounds at a node of a leg started at `i`: alive and in the guard, the entry logarithm
(34.13) [trn:logs], the envelope, and the high bounds on the terminal part `t ≥ 203i`. -/
def legReturns_good (r : Run l n Ωs) (κm κp KV H C CX i i' ie : ℝ) (k : ℕ)
    (Gl : ℕ → Spatial.CellGrid l) (ω : GridSpace (Site l) n Ωs) (j : ℕ) : Prop :=
  ((r.st ω j).1 = true ∧ (r.st ω j).2 ∈ r.guard ω (r.k₀ + j)) ∧
    LogCapLe (r.dat ω j) (legReturns_log C i' (r.t j - i) r.γ) ∧
    EnvLe (r.dat ω j) (ie + CX * (√(1 + (r.t j - r.t 0)) + (r.t j - r.t 0) * √r.γ))
      (CX * (1 + Real.log (2 + (r.t j - r.t 0)))) ∧
    (203 * i ≤ r.t j → (Gl j).Comparable κm κp (ellOf (r.dat ω j)) ∧ (r.dat ω j).J 0 ≤ KV ∧
      (r.dat ω j).J 60 ≤ KV ∧ (r.dat ω j).J 120 ≤ KV ∧ (r.dat ω j).J (2 * k) ≤ H ∧
      MatrixBounds (refSched k (1 / H) H) (r.dat ω j) (r.t j) (Gl j) ∧
      ∀ G : Spatial.CellGrid l, G.Comparable κm κp (ellOf (r.dat ω j)) →
        CellWeighted (r.dat ω j) k H G)

end Leg

set_option maxHeartbeats 1000000 in
-- the two recoveries, the logarithm, the envelope and the end node share one chain of constants
/-- §9.2 and (34.13) [trn:logs] on one leg, its end node included: outside conditional probability
`V^{−(D−3)}` the premises of the leg give its bounds at every node. The bounds on the terminal part
have constants chosen before the starting data. -/
theorem legReturns_leg (aH D κm κp mlo mhi b B Cε : ℝ) (Rst : ℝ → ℝ) (hD : 0 < D)
    (hκ : 0 < κm ∧ κm ≤ 1 / 4 ∧ 4 ≤ κp) (hm : 0 < mlo ∧ mlo ≤ mhi) (hb : 0 < b ∧ b ≤ B)
    (hCε : 0 < Cε) (hRst : ∀ w, 1 ≤ Rst w) :
    ∃ Hc : ℕ → ℝ, (∀ j ∈ ({0, 60, 120} : Finset ℕ), 0 < Hc j) ∧ ∃ (Dj : ℕ → ℝ → ℝ) (Kt : ℝ),
    1 ≤ Kt ∧ ∀ KV : ℝ, Kt ≤ KV → ∀ q : ℝ, 0 < q → q < 1 →
    ∃ c₀ : ℝ, 1 ≤ c₀ ∧ ∀ c : ℝ, c₀ ≤ c → ∃ CX : ℝ, 0 < CX ∧
    ∀ Hp : ℕ → ℝ, (∀ j ∈ ({0, 60} : Finset ℕ), 0 ≤ Hp j) → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → 600 ≤ k →
      ∃ δn : ℝ, 0 < δn ∧ δn ≤ 1 ∧
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H : ℝ, H₀ ≤ H → ∀ H120p : ℝ, 0 ≤ H120p →
    ∃ W : Finset ℝ, 1 ∈ W ∧ (∀ w ∈ W, 0 < w) ∧
    ∃ δk0 : ℝ, 0 < δk0 ∧ ∀ δk : ℝ, 0 < δk → δk ≤ δk0 →
    ∃ lamOp lamA : ℝ, 0 < lamOp ∧ lamOp ≤ 1 ∧ 0 < lamA ∧ ∃ A0 : ℝ, 1 ≤ A0 ∧
    ∀ Cin : ℝ, ∃ Ap0 : ℝ, 0 ≤ Ap0 ∧ ∀ Ap : ℝ, Ap0 ≤ Ap →
    ∃ C T₀ cvol : ℝ, 0 < C ∧ 0 < cvol ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs)
      (Ng i i' ie : ℝ) (N : ℕ) (Gl : ℕ → Spatial.CellGrid l) (A : Set (GridSpace (Site l) n Ωs)),
      (32 : ℝ) ≤ l → RunHyps r ⟨q, c, H, KV, c⟩ aH Ng N0 AF D → pVol l ≤ cvol / r.γ →
      r.k₀ + N < n → r.t 0 = i → Real.log (1 / r.γ) ≤ i → Real.log (1 / r.γ) ≤ i' → T₀ ≤ i →
      203 * i + 1 ≤ r.t N → r.t N ≤ pVol l / 100 →
      legReturns_log C i' (r.t N - i) r.γ ≤ Real.log ((l : ℝ) ^ 2 / 4) →
      (∀ j, (Gl j).Comparable κm κp (Spatial.ellAt (1 / r.γ) (r.t j))) →
      (∀ j ∈ ({60, 120} : Finset ℕ), ∀ s, 2 * Hc 0 < ceilH (Hc 0) (Hp 0) i s →
        Dj j (Hc 0 + Hp 0) ≤ ceilH (Hc j) (Function.update Hp 120 H120p j) i s) →
      MeasurableSet[gridPast r.k₀] A →
      (∀ ω ∈ A, LogCapLe (r.dat ω 0) i' ∧
        (∀ x, max ‖(r.dat ω 0).ν x‖ (1 / (r.dat ω 0).y x) ≤ Real.exp ie) ∧
        ∀ G : Spatial.CellGrid l, G.Comparable (1 / 2) 2 (Spatial.ellAt (1 / r.γ) i) →
          (∀ I, IsRect (cellSet G I)) →
          LegEntry (legSched k δk δn 2 i A0 Ap lamA lamOp) (r.dat ω 0) i G 6 Hc
            (Function.update Hp 120 H120p) ((l : ℝ) ^ 2) Cin k) →
      CondFail l (gridMeasure P) A {ω | legReturns_reach r q κm κp mlo mhi b B Cε Rst W N ω ∧
        ¬ ∀ j ≤ N, legReturns_good r κm κp KV H C CX i i' ie (4 * k) Gl ω j} (D - 3) := by
  classical
  obtain ⟨Hc, hHc, Dj, F⟩ := legReturns_first aH D κm κp mlo mhi b B 2 Cε Rst hD hκ hm hb le_rfl
    hCε hRst
  obtain ⟨Hd, hHd, Dd, G⟩ := legPlateau_recovery aH D κm κp mlo mhi b B 6 Cε Rst hD hκ hm hb
    (by norm_num) hCε hRst
  have hmhi : 0 ≤ mhi := by linarith [hm.1, hm.2]
  have hHc0 := hHc 0 (by simp)
  have hHc60 := hHc 60 (by simp)
  have hHc120 := hHc 120 (by simp)
  have hHd0 := hHd 0 (by simp)
  have hHd60 := hHd 60 (by simp)
  have hHd120 := hHd 120 (by simp)
  refine ⟨Hc, hHc, Dj, max (max 1 (36 * mhi)) (max (Hd 0 + 1) (max (Hd 60 + 1) (Hd 120 + 1))),
    (le_max_left _ _).trans (le_max_left _ _), fun KV hKV q hq0 hq1 => ?_⟩
  simp only [max_le_iff] at hKV
  obtain ⟨⟨hKV1, hKVm⟩, hKV0, hKV60, hKV120⟩ := hKV
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = 2 * KV := ⟨_, rfl⟩
  have hS1 : 1 ≤ S := by rw [hS]; linarith
  refine ⟨max 1 (max (2 * S) (2 ^ 40 + 2 * 3 ^ 40 / (1 - 2 ^ (-19 : ℝ)) * √(KV * (2 * S)))),
    le_max_left _ _, fun c hc => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨hc1, hcS, hcI⟩ := hc
  obtain ⟨CX, hCX, cv₃, hcv₃, E⟩ := restart_envelope' q c KV c ⟨hq0, hq1⟩ hc1 aH D hD
  refine ⟨CX, hCX, fun Hp hHp => ?_⟩
  have hHp0 : 0 ≤ Hp 0 := hHp 0 (by simp)
  have hHp60 : 0 ≤ Hp 60 := hHp 60 (by simp)
  -- the excesses of the second recovery
  obtain ⟨X0, hX0⟩ : ∃ X0 : ℝ, X0 = 4 * (Hc 0 + 1) := ⟨_, rfl⟩
  have hX00 : 0 < X0 := by rw [hX0]; linarith
  obtain ⟨Hx, hHx⟩ : ∃ Hx : ℕ → ℝ, Hx = fun j => if j = 0 then X0 else
      max (4 * (Hc j + 1)) (max (Dd j (Hd 0 + X0)) 0 * X0 / Hd 0) := ⟨_, rfl⟩
  have hHx0 : Hx 0 = X0 := by rw [hHx]; simp
  have hHxj : ∀ j ∈ ({60, 120} : Finset ℕ), 4 * (Hc j + 1) ≤ Hx j ∧
      max (Dd j (Hd 0 + X0)) 0 * X0 / Hd 0 ≤ Hx j := by
    intro j hj
    have : j ≠ 0 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      omega
    rw [hHx]
    simp only [this, ite_false]
    exact ⟨le_max_left _ _, le_max_right _ _⟩
  have hHx4 : ∀ j ∈ ({0, 60, 120} : Finset ℕ), 4 * (Hc j + 1) ≤ Hx j := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    · rw [hHx0, hX0]
    · exact (hHxj 60 (by simp)).1
    · exact (hHxj 120 (by simp)).1
  have hHxn : ∀ j ∈ ({0, 60, 120} : Finset ℕ), 0 ≤ Hx j := fun j hj => by
    have := hHx4 j hj
    have := hHc j hj
    linarith
  obtain ⟨k₁, F⟩ := F Hp hHp q c KV c hq0 hq1 hc1
  obtain ⟨k₂, G⟩ := G Hx hHxn q c KV c hq0 hq1 hc1
  refine ⟨max k₁ k₂, fun k hk hk6 => ?_⟩
  obtain ⟨δn, hδn, hδn1, F⟩ := F k ((le_max_left _ _).trans hk) hk6
  obtain ⟨W₂, -, hW₂, δm, hδm, G⟩ := G (4 * k) (by have := (le_max_right k₁ k₂).trans hk; omega)
    (by omega)
  obtain ⟨δ₂, hδ₂⟩ : ∃ δ₂ : ℝ, δ₂ = min δm (δn / 10) := ⟨_, rfl⟩
  have hδ₂0 : 0 < δ₂ := by rw [hδ₂]; exact lt_min hδm (by positivity)
  have hδ₂n : δ₂ ≤ δn / 10 := by rw [hδ₂]; exact min_le_right _ _
  obtain ⟨lam₂, -, lamB, hl₂, hl₂1, hlB, -, B0, hB0, G⟩ := G δ₂ hδ₂0
    (by rw [hδ₂]; exact min_le_left _ _)
  obtain ⟨H₁, hH₁1, hH₁B, hterm⟩ := legReturns_terminal κm κp KV
    ⟨hκ.1, by linarith [hκ.2.1, hκ.2.2]⟩ (4 * k) δ₂ lam₂ (B0 + 1) hδ₂0 hl₂ (by linarith)
  obtain ⟨Cw, hCw, hcell₂⟩ := highImprove_cells κm κp KV 6 ⟨hκ.1, by linarith [hκ.2.1, hκ.2.2]⟩
    (by norm_num) (4 * k) δ₂ (2 * lam₂) (B0 + 1) hδ₂0
  refine ⟨δn, hδn, hδn1, H₁ + 1 + Cw, by linarith, fun H hH H120p hH120 => ?_⟩
  obtain ⟨W₁, hW₁1, hW₁, δk0, hδk0, F⟩ := F H120p hH120
  refine ⟨W₁ ∪ W₂, Finset.mem_union_left _ hW₁1, fun w hw => (Finset.mem_union.1 hw).elim (hW₁ w)
    (hW₂ w), δk0, hδk0, fun δk hδk hδk1 => ?_⟩
  obtain ⟨lamOp, lamA, hl, hl1, hlA, A0, hA0, F⟩ := F δk hδk hδk1
  refine ⟨lamOp, lamA, hl, hl1, hlA, A0, hA0, fun Cin => ?_⟩
  obtain ⟨Ap0, hAp00, F⟩ := F Cin
  refine ⟨Ap0, hAp00, fun Ap hAp => ?_⟩
  have hApn : 0 ≤ Ap := hAp00.trans hAp
  obtain ⟨Cc, hCc, hcell⟩ := highImprove_cells (1 / 2) 2 KV 6 (by norm_num) (by norm_num) (4 * k)
    δn (2 * lamOp) (A0 + Ap) hδn
  obtain ⟨Bp0, G⟩ := G Cc
  obtain ⟨Bp, hBp⟩ : ∃ Bp : ℝ, Bp = max Bp0 ((A0 + Ap) / lam₂) := ⟨_, rfl⟩
  have hBpA : A0 + Ap ≤ lam₂ * Bp := by
    have : (A0 + Ap) / lam₂ ≤ Bp := by rw [hBp]; exact le_max_right _ _
    rw [div_le_iff₀ hl₂] at this
    linarith
  have hBpn : 0 ≤ Bp := by
    rw [hBp]
    exact (div_nonneg (by linarith) hl₂.le).trans (le_max_right _ _)
  obtain ⟨C, cv₁, hC, hcv₁, AF₁, F⟩ := F Ap hAp ⟨q, c, H, KV, c⟩ rfl rfl rfl rfl
    (by change 1 ≤ H; linarith)
  obtain ⟨cv₂, hcv₂, AF₂, G⟩ := G Bp (by rw [hBp]; exact le_max_left _ _) ⟨q, c, H, KV, c⟩ rfl rfl
    rfl rfl (by change 1 ≤ H; linarith)
  obtain ⟨AF₃, E⟩ := E ⟨q, c, H, KV, c⟩ rfl rfl rfl rfl
  obtain ⟨AF₄, Gd⟩ := legReturns_guard q aH (B0 + 1) ⟨hq0, hq1⟩ ⟨q, c, H, KV, c⟩ rfl
  -- the threshold of the starting time
  obtain ⟨Hq, hHq⟩ : ∃ Hq : ℕ → ℝ, Hq = Function.update Hp 120 H120p := ⟨_, rfl⟩
  have hHq0 : Hq 0 = Hp 0 := by rw [hHq, Function.update_of_ne (by norm_num)]
  have hHq60 : Hq 60 = Hp 60 := by rw [hHq, Function.update_of_ne (by norm_num)]
  have hHq120 : Hq 120 = H120p := by rw [hHq, Function.update_self]
  have hHqn : ∀ j ∈ ({0, 60, 120} : Finset ℕ), 0 ≤ Hq j := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    · rw [hHq0]; exact hHp0
    · rw [hHq60]; exact hHp60
    · rw [hHq120]; exact hH120
  obtain ⟨T₁, hT₁, hdec₁⟩ := legReturns_decay (Hq 0 + Hq 60 + Hq 120 + (Hx 0 + Hx 60 + Hx 120))
    (1 / 100) (by norm_num)
  obtain ⟨T₂, hT₂, hdec₂⟩ := legReturns_decay Bp lamB hlB
  have hdec : ∀ (f : ℕ → ℝ), (∀ j ∈ ({0, 60, 120} : Finset ℕ), f j ≤ Hq 0 + Hq 60 + Hq 120 +
      (Hx 0 + Hx 60 + Hx 120)) → ∀ j ∈ ({0, 60, 120} : Finset ℕ), ∀ (Hz i₀ s : ℝ), T₁ ≤ s - i₀ →
      ceilH Hz (f j) i₀ s ≤ Hz + 1 := by
    intro f hf j hj Hz i₀ s hs
    unfold ceilH
    have h1 := hdec₁ (s - i₀) hs
    rw [show -(1 / 100 * (s - i₀)) = -(s - i₀) / 100 by ring] at h1
    linarith [mul_le_mul_of_nonneg_right (hf j hj) (Real.exp_pos (-(s - i₀) / 100)).le]
  have hsum : ∀ j ∈ ({0, 60, 120} : Finset ℕ), Hq j ≤ Hq 0 + Hq 60 + Hq 120 +
      (Hx 0 + Hx 60 + Hx 120) ∧ Hx j ≤ Hq 0 + Hq 60 + Hq 120 + (Hx 0 + Hx 60 + Hx 120) := by
    have a1 := hHqn 0 (by simp)
    have a2 := hHqn 60 (by simp)
    have a3 := hHqn 120 (by simp)
    have a4 := hHxn 0 (by simp)
    have a5 := hHxn 60 (by simp)
    have a6 := hHxn 120 (by simp)
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl <;> constructor <;> linarith
  refine ⟨C, max 2 (max T₁ T₂), min cv₁ (min cv₂ cv₃), hC, lt_min hcv₁ (lt_min hcv₂ hcv₃),
    max 0 (max AF₁ (max AF₂ (max AF₃ AF₄))), fun AF hAF => ?_⟩
  simp only [max_le_iff] at hAF
  obtain ⟨hAF0, hAF⟩ := hAF
  obtain ⟨N₁, F⟩ := F AF hAF.1
  obtain ⟨N₂, G⟩ := G AF hAF.2.1
  obtain ⟨N₃, E⟩ := E AF hAF.2.2.1
  obtain ⟨N₄, Gd⟩ := Gd AF hAF.2.2.2
  refine ⟨max N₁ (max N₂ (max N₃ N₄)), ?_⟩
  intro l _ n Ωs _ P _ r Ng i i' ie N Gl A hl32 hR hvol hNn ht0 hlog hlog' hT0 h203 htN hcapN hGl
    hceil hA hstart
  have hR1 := legReturns_runHyps_mono hR (le_max_left _ _)
  have hR2 := legReturns_runHyps_mono hR ((le_max_left _ _).trans (le_max_right N₁ _))
  have hR3 := legReturns_runHyps_mono hR
    ((le_max_left _ _).trans ((le_max_right N₂ _).trans (le_max_right N₁ _)))
  have hR4 := legReturns_runHyps_mono hR
    ((le_max_right _ _).trans ((le_max_right N₂ _).trans (le_max_right N₁ _)))
  obtain ⟨hgp, hbase, hz, hbm, hsz, hEr, hTp⟩ := id hR
  obtain ⟨hγ, hγ1, -, -, hlN, hmesh, -⟩ := id hsz
  simp only [max_le_iff] at hT0
  obtain ⟨hi2, hiT₁, hiT₂⟩ := hT0
  have hV2 : 2 ≤ (l : ℝ) ^ 2 := by nlinarith
  have hvol' : ∀ x, min cv₁ (min cv₂ cv₃) ≤ x → pVol l ≤ x / r.γ := fun x hx =>
    hvol.trans (div_le_div_of_nonneg_right hx hγ.le)
  have hti : ∀ j, i ≤ r.t j := fun j => by
    rw [← ht0]
    exact chain_time_mono r.g (by omega)
  have hmono : ∀ {a b : ℕ}, a ≤ b → r.t a ≤ r.t b := fun h => chain_time_mono r.g (by omega)
  have hstep : ∀ j, r.t (j + 1) ≤ r.t j + 1 := fun j => by
    have h1 := (Spatial.empiricalStep_step_le_mesh r.g (r.k₀ + j)).trans
      (hmesh.trans (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)))
    change gridTime r.g (r.k₀ + (j + 1)) ≤ gridTime r.g (r.k₀ + j) + 1
    rw [← Nat.add_assoc]
    linarith
  choose Gs hGs using fun j => highImprove_grid l _
    (i9_ell_one hγ hγ1 (chain_time_nonneg r.g (r.k₀ + j)))
  have hell : ∀ ω j, ellOf (r.dat ω j) = Spatial.ellAt (1 / r.γ) (r.t j) := fun ω j =>
    legPlateau_ellOf _ _ _ hγ _
  have hNpos : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h, ht0] at h203
      linarith
    · exact h
  -- the common stop
  obtain ⟨Qn, hQn⟩ : ∃ Qn : ℕ → GridSpace (Site l) n Ωs → Prop, Qn = fun j ω =>
      ((r.st ω j).1 = true ∧ (r.st ω j).2 ∈ r.guard ω (r.k₀ + j)) ∧
        legCompare_trkAt r κm κp mlo mhi b B Cε Rst (W₁ ∪ W₂) j ω := ⟨_, rfl⟩
  obtain ⟨τ, hτ, hτQ, hτle⟩ := legReturns_stop r Qn (fun j => by
    rw [hQn]
    exact (unifLegGood_aliveGuard_meas r _ aH Ng _ AF D hR j).inter
      (legCompare_trkAt_meas r _ aH Ng _ AF D hR j κm κp mlo mhi b B Cε Rst _)) N hNn
  rw [hQn] at hτQ hτle
  have hτal : r.AliveBefore τ := fun ω j hj => (hτQ ω j hj).1
  have hcompW : ∀ (W : Finset ℝ), W ⊆ W₁ ∪ W₂ → ∀ ω j, j < τ ω →
      legCompare_trkAt r κm κp mlo mhi b B Cε Rst W j ω := fun W hW ω j hj G hG =>
    ⟨((hτQ ω j hj).2 G hG).1, fun w hw => ((hτQ ω j hj).2 G hG).2 w (hW hw)⟩
  obtain ⟨A₁, hA₁⟩ : ∃ A₁, A₁ = A ∩ {ω | 0 < τ ω} := ⟨_, rfl⟩
  have hA₁m : MeasurableSet[gridPast r.k₀] A₁ := by
    rw [hA₁]
    exact hA.inter (unifLegGood_lt_meas r hτ 0)
  -- the first recovery with the logarithm
  obtain ⟨sc, hsc⟩ : ∃ sc, sc = legSched k δk δn 2 i A0 Ap lamA lamOp := ⟨_, rfl⟩
  have F1 := F l n Ωs P r Ng i i' τ Gs A₁ hV2 hR1 (hvol' _ (min_le_left _ _)) hτ hτal ht0 hlog
    hlog' hGs hceil hA₁m
    (fun ω hω => by
      rw [hA₁] at hω
      obtain ⟨a1, -, a3⟩ := hstart ω hω.1
      exact ⟨hω.2, a1, a3 (Gs 0) (by rw [← ht0]; exact (hGs 0).1) (hGs 0).2⟩)
    (fun ω _ j hj => hcompW W₁ Finset.subset_union_left ω j hj)
  rw [← hsc, ← hHq] at F1
  -- the envelope
  have E1 := E l n Ωs P r Ng τ 0 ie A₁ hR3
    (hvol' _ ((min_le_right _ _).trans (min_le_right _ _))) hτ hτal hA₁m (fun ω hω => by
      rw [hA₁] at hω
      exact ⟨hω.2, (hstart ω hω.1).2.1⟩)
  -- the restart node
  have hex : ∃ j, 201 * i ≤ r.t j := ⟨N, by linarith⟩
  obtain ⟨j₂, hj₂d⟩ : ∃ j₂, j₂ = Nat.find hex := ⟨_, rfl⟩
  have hj₂ : 201 * i ≤ r.t j₂ := by rw [hj₂d]; exact Nat.find_spec hex
  have hj₂u : r.t j₂ ≤ 201 * i + 1 := by
    rcases Nat.eq_zero_or_pos j₂ with h | h
    · rw [h, ht0]
      linarith
    · obtain ⟨m, rfl⟩ : ∃ m, j₂ = m + 1 := ⟨j₂ - 1, by omega⟩
      have h1 := Nat.find_min hex (m := m) (by omega)
      push Not at h1
      linarith [hstep m]
  have hN1 : 203 * i ≤ r.t (N - 1) := by
    have := hstep (N - 1)
    rw [Nat.sub_add_cancel hNpos] at this
    linarith
  have hlt₂ : ∀ {j}, 203 * i ≤ r.t j → j₂ ≤ j := fun {j} h => by
    by_contra hc
    push Not at hc
    have := hmono hc.le
    linarith
  obtain ⟨A₂, hA₂⟩ : ∃ A₂, A₂ = A₁ ∩ ({ω | j₂ < τ ω} ∩ {ω | (r.st ω j₂).2 ∈
      r.guard ω (r.k₀ + j₂) ∧ NodeTests sc (r.dat ω j₂) (r.t j₂) i (Gs j₂) 6 {0, 60, 120} Hc Hq
        ((l : ℝ) ^ 2)}) := ⟨_, rfl⟩
  have hA₂m : MeasurableSet[gridPast (r.k₀ + j₂)] A₂ := by
    rw [hA₂]
    refine (gridPast_mono (Nat.le_add_right _ _) _ hA₁m).inter
      ((unifLegGood_lt_meas r hτ j₂).inter ?_)
    have := (legPlateau_nodeMeas r sc (Gs j₂) 6 i {0, 60, 120} Hc Hq ((l : ℝ) ^ 2) hγ hbase hz
      j₂).compl
    convert this using 1
    ext ω
    simp
  -- the second recovery
  obtain ⟨r₂, hr₂⟩ : ∃ r₂, r₂ = legReturns_shift r j₂ := ⟨_, rfl⟩
  have hr₂t : ∀ m, r₂.t m = r.t (j₂ + m) := fun m => by rw [hr₂]; exact legReturns_shift_t r j₂ m
  have hr₂d : ∀ ω, (r.st ω j₂).1 = true → ∀ m, r₂.dat ω m = r.dat ω (j₂ + m) := fun ω h m => by
    rw [hr₂]
    exact legReturns_shift_dat r j₂ ω h m
  have hr₂γ : r₂.γ = r.γ := by rw [hr₂]; rfl
  have hr₂k : r₂.k₀ = r.k₀ + j₂ := by rw [hr₂]; rfl
  have hstmeas := legPlateau_st r (fun k => stopRun_guard_measurable r.E r.γ hγ _ _ _ _ _ _ 40 r.g
    k) hbase hz j₂
  have hRr₂ : RunHyps r₂ ⟨q, c, H, KV, c⟩ aH Ng N₂ AF D := by
    rw [hr₂]
    obtain ⟨-, -, -, -, h5, -, -⟩ := hR2
    exact ⟨hgp, ⟨hbase.1.mono (gridPast_mono (Nat.le_add_right _ _)) le_rfl, hbase.2⟩, hstmeas.1,
      hbm, h5, hEr, hTp⟩
  have hj₂N : j₂ ≤ N - 1 := hlt₂ hN1
  have hτ₂ : r₂.IsStop fun ω => τ ω - j₂ := by
    refine ⟨fun jj => ?_, fun ω => ?_⟩
    · have e : {ω | τ ω - j₂ ≤ jj} = {ω | τ ω ≤ j₂ + jj} := by
        ext ω
        simp only [Set.mem_ofPred_eq]
        omega
      rw [e, hr₂k]
      have := hτ.1 (j₂ + jj)
      rwa [← Nat.add_assoc] at this
    · rw [hr₂k]
      change r.k₀ + j₂ + (τ ω - j₂) ≤ n
      have := hτ.2 ω
      omega
  have hτal₂ : r₂.AliveBefore fun ω => τ ω - j₂ := by
    intro ω jj hjj
    change jj < τ ω - j₂ at hjj
    have h1 := hτal ω j₂ (by omega)
    have h2 := hτal ω (j₂ + jj) (by omega)
    have h3 : r₂.st ω jj = r.st ω (j₂ + jj) := by
      rw [hr₂]
      exact legReturns_shift_st r j₂ ω h1.1 jj
    rw [h3, hr₂k, Nat.add_assoc, hr₂]
    exact h2
  obtain ⟨sd, hsd⟩ : ∃ sd, sd = legPlateau_sched (4 * k) δ₂ (r.t j₂) B0 Bp lamB lam₂ := ⟨_, rfl⟩
  have hscv := legSched_valid k δk δn 2 i A0 Ap lamA lamOp hk6 hδk ⟨hδn, hδn1⟩ hA0 hApn hlA.le
    ⟨hl, hl1⟩
  have hscA : ∀ s, 1 ≤ sc.A s ∧ sc.A s ≤ A0 + Ap := by
    intro s
    rw [hsc]
    change 1 ≤ A0 + Ap * Real.exp (-(lamA * (max s i - i))) ∧ _ ≤ _
    have h1 : Real.exp (-(lamA * (max s i - i))) ≤ 1 := Real.exp_le_one_iff.2 (by
      have : 0 ≤ lamA * (max s i - i) := mul_nonneg hlA.le (by linarith [le_max_right s i])
      linarith)
    have h2 := mul_nonneg hApn (Real.exp_pos (-(lamA * (max s i - i)))).le
    refine ⟨by linarith, ?_⟩
    change A0 + Ap * Real.exp (-(lamA * (max s i - i))) ≤ _
    linarith [mul_le_mul_of_nonneg_left h1 hApn]
  have G1 := G l n Ωs P r₂ Ng (r.t j₂) (fun ω => τ ω - j₂) (fun jj => Gs (j₂ + jj))
    (fun _ => (l : ℝ) ^ 2) A₂ hRr₂
    (by rw [hr₂γ]; exact hvol' _ ((min_le_right _ _).trans (min_le_left _ _))) hτ₂ hτal₂
    (by rw [hr₂t, Nat.add_zero]) (by rw [hr₂γ]; exact hlog.trans (hti _))
    (fun jj => by rw [hr₂γ, hr₂t]; exact hGs _)
    (fun j hj s hs => by
      rw [hHx0] at hs ⊢
      have hj3 : j ∈ ({0, 60, 120} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj ⊢
        omega
      exact legReturns_ceil hHd0 hX00 (hHd j hj3).le (hHxj j hj).2 _ s hs)
    (by rw [hr₂k]; exact hA₂m)
    (fun ω hω => by
      rw [hA₂] at hω
      obtain ⟨-, hjτ, hg, n1, n2, n3, -⟩ := hω
      have hal := hτal ω j₂ hjτ
      obtain ⟨-, hcp, hh, hmc⟩ := unifLegGood_guard_pos r hbase hγ ω j₂ hg
      rw [hgp] at hmc
      have hc0 : ∀ a, 0 ≤ (r.dat ω j₂).mass a := fun a => (hcp a).le
      rw [hr₂d ω hal.1 0, Nat.add_zero, ← hsd]
      have h4k : 4 * k ≠ k := by omega
      have hdw : sc.dw (4 * k) (r.t j₂) = δn := by
        rw [hsc]
        simp only [legSched, h4k, ite_false]
        exact unifLegGood_dWeight_plat hδn1 (by linarith)
      have hmem : 4 * k ∈ sc.orders := by rw [hsc]; simp [legSched]
      have hlop : sc.lamOp = lamOp := by rw [hsc]; rfl
      have hJ8 := n2.1 (4 * k) hmem
      rw [hdw] at hJ8
      have hJ0 : 0 ≤ (r.dat ω j₂).J (2 * (4 * k)) := detect_J_nonneg _ hcp _
      have hJ9 : δ₂ ^ (4 * (4 * k)) * (r.dat ω j₂).J (2 * (4 * k)) ≤ 1 / 10 ^ 12 := by
        have h1 : δ₂ ^ (4 * (4 * k)) ≤ (1 / 10) ^ 13 * δn ^ (4 * (4 * k)) := by
          calc δ₂ ^ (4 * (4 * k)) ≤ (δn / 10) ^ (4 * (4 * k)) :=
                pow_le_pow_left₀ hδ₂0.le hδ₂n _
            _ = (1 / 10) ^ (4 * (4 * k)) * δn ^ (4 * (4 * k)) := by rw [← mul_pow]; ring_nf
            _ ≤ _ := mul_le_mul_of_nonneg_right
                (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by positivity)
        calc _ ≤ (1 / 10) ^ 13 * δn ^ (4 * (4 * k)) * (r.dat ω j₂).J (2 * (4 * k)) :=
              mul_le_mul_of_nonneg_right h1 hJ0
          _ = (1 / 10) ^ 13 * (δn ^ (4 * (4 * k)) * (r.dat ω j₂).J (2 * (4 * k))) := by ring
          _ ≤ (1 / 10) ^ 13 * 4 := mul_le_mul_of_nonneg_left hJ8 (by norm_num)
          _ ≤ _ := by norm_num
      have hpass := legPlateau_pass (lA := lamB) (B0 := B0) (Bp := Bp) hmem hdw (hscA _).1
        (by rw [hlop]; exact hl.le) (by rw [hlop]; exact hl1) hl₂ hl₂1
        ((hscA _).2.trans (by nlinarith)) hδ₂0.le (by linarith) hc0 hJ9 n2 n3
      rw [← hsd] at hpass
      have hcw := hcell l ⟨4 * k, {4 * k}, fun _ _ => δn, fun _ => A0 + Ap, 2 * sc.lamOp⟩
        (r.dat ω j₂) (r.t j₂) (Gs j₂) rfl (fun _ => rfl) (by rw [hlop])
        (by change 1 ≤ A0 + Ap; linarith) le_rfl hh hcp (by rw [hell]; exact (hGs j₂).1) hmc
        (legPlateau_half hmem hdw (hscA _).1 (hscA _).2 (by rw [hlop]; exact hl.le) hc0 n3)
      have hJc : ∀ j ∈ ({0, 60, 120} : Finset ℕ), 4 * (r.dat ω j₂).J j ≤
          ceilH (Hd j) (Hx j) (r.t j₂) (r.t j₂) := by
        intro j hj
        have h1 := (n1 j hj).trans (hdec Hq (fun j hj => (hsum j hj).1) j hj (Hc j) i (r.t j₂)
          (by linarith))
        have h2 := hHx4 j hj
        have h3 := hHd j hj
        simp only [ceilH, sub_self, neg_zero, zero_div, Real.exp_zero, mul_one]
        linarith
      refine ⟨⟨fun j hj => ?_, hpass.1, hpass.2, hg.2.2⟩, fun j hj => ?_, hJ9, ?_⟩
      · have := hJc j hj
        have := detect_J_nonneg _ hcp j
        linarith
      · linarith [hJc j hj]
      · rw [hsd]
        exact legPlateau_init hc0 hδ₂0.le (by linarith) hcw)
    (fun ω hω jj hjj => by
      rw [hA₂] at hω
      change jj < τ ω - j₂ at hjj
      have hal := hτal ω j₂ hω.2.1
      rw [hr₂d ω hal.1, hr₂γ, hr₂t]
      have h := hτal ω (j₂ + jj) (by omega)
      exact ⟨hcompW W₂ Finset.subset_union_right ω (j₂ + jj) (by omega) _ (hGs _).1, h.2.2.2⟩)
  rw [← hsd] at G1
  -- the exceptional set
  have hsub₁ : A₁ ⊆ A := by rw [hA₁]; exact Set.inter_subset_left
  have hsub₂ : A₂ ⊆ A := by rw [hA₂]; exact Set.inter_subset_left.trans hsub₁
  have U1 := legReturns_union (B := (A₂ ∩ _) ∪ (A₁ ∩ _)) hV2
    (legReturns_condFail_sub (B := A₂ ∩ _) G1 hsub₂ (fun _ _ h => h))
    (legReturns_condFail_sub (B := A₁ ∩ _) E1 hsub₁ (fun _ _ h => h)) (fun ω _ h => h)
  have U2 := legReturns_union hV2
    (legReturns_condFail_sub (B := A₁ ∩ _) F1 hsub₁ (fun _ _ h => h))
    (legCompare_condFail_exp (by linarith) (show D - 2 ≤ D - 1 by linarith) U1)
    (B := {ω | legReturns_reach r q κm κp mlo mhi b B Cε Rst (W₁ ∪ W₂) N ω ∧
        ¬ ∀ j ≤ N, legReturns_good r κm κp KV H C CX i i' ie (4 * k) Gl ω j}) ?_
  · rwa [show D - 2 - 1 = D - 3 by ring] at U2
  rintro ω hω ⟨⟨hre, hreN, htr, hgap⟩, hnot⟩
  by_contra hno
  rw [not_or] at hno
  obtain ⟨g1, g23⟩ := hno
  have g2 : ¬ (ω ∈ A₂ ∧ _) := fun h => g23 (Or.inl h)
  have g3 : ¬ (ω ∈ A₁ ∧ _) := fun h => g23 (Or.inr h)
  have hltN : ∀ j < N, j < τ ω := fun j hj =>
    hτle ω j (fun j' hj' => ⟨hre j' (by omega), htr j' (by omega)⟩) hj.le
  have hωA₁ : ω ∈ A₁ := by rw [hA₁]; exact ⟨hω, hltN 0 hNpos⟩
  have r1 : ∀ j < τ ω, NodeTests sc (r.dat ω j) (r.t j) i (Gs j) 6 {0, 60, 120} Hc Hq
      ((l : ℝ) ^ 2) ∧ LogCapLe (r.dat ω j) (legReturns_log C i' (r.t j - i) r.γ) := fun j hj => by
    by_contra h
    exact g1 ⟨hωA₁, j, hj, h⟩
  have hωA₂ : ω ∈ A₂ := by
    rw [hA₂]
    exact ⟨hωA₁, hltN j₂ (by omega), (hre j₂ (by omega)).2, (r1 j₂ (hltN j₂ (by omega))).1⟩
  have hal₂ := (hre j₂ (by omega)).1
  have r2 : ∀ j, j₂ ≤ j → j < τ ω → NodeTests sd (r.dat ω j) (r.t j) (r.t j₂) (Gs j) 6
      {0, 60, 120} Hd Hx ((l : ℝ) ^ 2) := fun j h1 h2 => by
    by_contra h
    refine g2 ⟨hωA₂, j - j₂, ?_, ?_⟩
    · omega
    · rw [hr₂d ω hal₂, hr₂t, Nat.add_sub_cancel' h1]
      exact h
  have r3 : ∀ j < τ ω, EnvLe (r.dat ω j) (ie + CX * (√(1 + (r.t j - r.t 0)) +
      (r.t j - r.t 0) * √r.γ)) (CX * (1 + Real.log (2 + (r.t j - r.t 0)))) := fun j hj => by
    by_contra h
    exact g3 ⟨hωA₁, j, Nat.zero_le _, hj, h⟩
  have hsdA : ∀ s, 203 * i ≤ s → 1 ≤ sd.A s ∧ sd.A s ≤ B0 + 1 := by
    intro s hs
    rw [hsd]
    change 1 ≤ B0 + Bp * Real.exp (-(lamB * (max s (r.t j₂) - r.t j₂))) ∧
      B0 + Bp * Real.exp (-(lamB * (max s (r.t j₂) - r.t j₂))) ≤ B0 + 1
    rw [max_eq_left (by linarith)]
    have h1 := hdec₂ (s - r.t j₂) (by linarith)
    have h2 := mul_nonneg hBpn (Real.exp_pos (-(lamB * (s - r.t j₂)))).le
    constructor <;> linarith
  have hterm' : ∀ j, 203 * i ≤ r.t j → j < τ ω → _ := fun j h1 h2 => by
    have hg := (hτal ω j h2).2
    obtain ⟨-, hcp, hh, hmc⟩ := unifLegGood_guard_pos r hbase hγ ω j hg
    rw [hgp] at hmc
    have hN2 := r2 j (hlt₂ h1) h2
    rw [hsd] at hN2
    have hA' := hsdA _ h1
    rw [hsd] at hA'
    exact hterm H (by linarith) l (r.dat ω j) (Gs j) (Gl j) (r.t j) (r.t j₂) B0 Bp lamB
      ((l : ℝ) ^ 2) {0, 60, 120} Hd Hx hh hcp hmc (by rw [hell]; exact hGl j) hN2 hA'.1 hA'.2
  -- the end node
  have hNτ : N < τ ω := by
    refine hτle ω N (fun j hj => ⟨?_, htr j hj⟩) le_rfl
    rcases hj.lt_or_eq with h | rfl
    · exact hre j h
    refine ⟨hreN, ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    rw [Nat.add_sub_cancel] at hN1
    have hmτ := hltN m (by omega)
    obtain ⟨n1, n2⟩ := r1 m hmτ
    have hGm := htr (m + 1) le_rfl (Gs (m + 1)) (hGs (m + 1)).1
    refine Gd l n Ωs r Ng D S mhi ω m (Gs (m + 1)) hR4 hl32 hS1 hmhi (by linarith)
      (hlog.trans (hti _)) htN (hre m (by omega)).2 ?_ (hterm' m hN1 hmτ).2.1 ?_ hreN hgap
      (hGs (m + 1)).1 (fun I => ((hGm.1 (Gs (m + 1)) (i9_comp_mono _ (zero_le_one.trans
        (i9_ell_one hγ hγ1 (chain_time_nonneg r.g _))) (by linarith [hκ.2.1])
          (by linarith [hκ.2.2]) (hGs (m + 1)).1)).1 I).2) hKVm hcS
      (by change B0 + 1 + 1 ≤ H; linarith) hcI
    · have h := fun jj hjj => ((r2 m (hlt₂ hN1) hmτ).1 jj hjj).trans (hdec Hx
        (fun j hj => (hsum j hj).2) jj hjj (Hd jj) _ _ (by linarith))
      linarith [h 0 (by simp), h 60 (by simp)]
    · intro x x' z
      refine (n2 x x' z).trans (Real.exp_le_exp.2 ((legReturns_log_mono hC.le ?_ ?_).trans hcapN))
      · linarith [hti m]
      · linarith [hmono (Nat.le_succ m)]
  refine hnot fun j hj => ?_
  have hjτ : j < τ ω := by omega
  refine ⟨hτal ω j hjτ, (r1 j hjτ).2, r3 j hjτ, fun h203j => ?_⟩
  obtain ⟨t1, -, t3⟩ := hterm' j h203j hjτ
  have hJ : ∀ jj ∈ ({0, 60, 120} : Finset ℕ), (r.dat ω j).J jj ≤ Hd jj + 1 := fun jj hjj =>
    ((r2 j (hlt₂ h203j) hjτ).1 jj hjj).trans (hdec Hx (fun j hj => (hsum j hj).2) jj hjj (Hd jj) _ _
      (by linarith))
  refine ⟨by rw [hell]; exact hGl j, (hJ 0 (by simp)).trans hKV0, (hJ 60 (by simp)).trans hKV60,
    (hJ 120 (by simp)).trans hKV120, t1, t3, fun G' hG' => ?_⟩
  obtain ⟨-, hcp, hh, hmc⟩ := unifLegGood_guard_pos r hbase hγ ω j (hτal ω j hjτ).2
  rw [hgp] at hmc
  have hc0 : ∀ a, 0 ≤ (r.dat ω j).mass a := fun a => (hcp a).le
  have hsd4 : 4 * k ∈ sd.orders ∧ sd.dw (4 * k) (r.t j) = δ₂ ∧ sd.lamOp = lam₂ := by
    rw [hsd]; exact ⟨Finset.mem_singleton_self _, rfl, rfl⟩
  exact continuationTheoremSteps_cellWeighted_mono (hcell₂ l ⟨4 * k, {4 * k}, fun _ _ => δ₂,
    fun _ => B0 + 1, 2 * sd.lamOp⟩ (r.dat ω j) (r.t j) G' rfl (fun _ => rfl) (by rw [hsd4.2.2])
    (by change 1 ≤ B0 + 1; linarith) le_rfl hh hcp hG' hmc (legPlateau_half hsd4.1 hsd4.2.1
      (hsdA _ h203j).1 (hsdA _ h203j).2 (by rw [hsd4.2.2]; exact hl₂.le) hc0
      (r2 j (hlt₂ h203j) hjτ).2.2.1)) (by linarith) hc0

end Anderson2D.Trans

end
