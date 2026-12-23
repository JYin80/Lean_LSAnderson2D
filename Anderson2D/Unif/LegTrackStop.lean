module

public import Anderson2D.Unif.LegTrack

/-!
# The stopped comparison across returns with a predictable guard

(6.3) with (6.14) along the track of the legs, for a stopping index whose guard reads the leg in
force at the node itself; the discrete form of the paper's continuous stopping.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Lists
open Anderson2D.Probe

noncomputable section

namespace Anderson2D.Unif

/-- The predictable guard at the node `ret 0 + j` (the discrete form of the stopping at a common
stopping time, §6.2.1 [sc-B3-1]): the leg in force at that node is active at its local node, that
is, alive there with its state in its guard. -/
def LegRun.ActAt {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (R : LegRun l n Ωs) (ω : GridSpace (Site l) n Ωs) (j : ℕ) :
    Prop :=
  frozenActive (R.leg 0).g (R.leg 0).γ
    (Spatial.runFam (l := l) (R.leg 0).E (R.leg 0).γ (R.leg 0).gp.q (R.leg 0).gp.J
      (R.leg 0).gp.Ac (R.leg 0).gp.KV (R.leg 0).gp.K40 (R.leg 0).g
      ((R.leg (R.legIdx (R.ret 0 + j))).H0 ω))
    (R.leg 0).x (R.ret (R.legIdx (R.ret 0 + j))) (R.leg (R.legIdx (R.ret 0 + j))).z₀
    (R.ret 0 + j - R.ret (R.legIdx (R.ret 0 + j))) ω

section Track

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The leg in force at a node `k ≥ ret 0` starts at or before `k` and ends after `k`. -/
private theorem legStop_idx_spec {ret : ℕ → ℕ} (hret : StrictMono ret) {k : ℕ}
    (hk : ret 0 ≤ k) : ret (returns_idx ret k) ≤ k ∧ k < ret (returns_idx ret k + 1) := by
  have hne : ({i | k < ret (i + 1)} : Set ℕ).Nonempty :=
    ⟨k, lt_of_lt_of_le (Nat.lt_succ_self k) (hret.id_le (k + 1))⟩
  have hmem : k < ret (returns_idx ret k + 1) := Nat.sInf_mem hne
  refine ⟨?_, hmem⟩
  rcases Nat.eq_zero_or_pos (returns_idx ret k) with h0 | hpos
  · rw [h0]
    exact hk
  · obtain ⟨i, hi⟩ : ∃ i, returns_idx ret k = i + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
    have hnot : i ∉ {i | k < ret (i + 1)} :=
      Nat.notMem_of_lt_sInf (by unfold returns_idx at hi; omega)
    rw [hi]
    simpa only [Set.mem_ofPred_eq, not_lt] using hnot

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The leg in force at a node `k ≥ ret 0` starts at or before `k`. -/
private theorem legStop_ret_legIdx (R : LegRun l n Ωs) (hret : StrictMono R.ret) {k : ℕ}
    (h0 : R.ret 0 ≤ k) : R.ret (R.legIdx k) ≤ k :=
  (hret.monotone (show min (returns_idx R.ret k) R.J ≤ returns_idx R.ret k from
    min_le_left _ _)).trans (legStop_idx_spec hret h0).1

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- Before the end node of the last leg the leg in force is not capped: it is the leg `i` with
`ret i ≤ k < ret (i + 1)`. -/
private theorem legStop_legIdx_spec (R : LegRun l n Ωs) (hret : StrictMono R.ret) {k : ℕ}
    (h0 : R.ret 0 ≤ k) (hJ : k < R.ret (R.J + 1)) :
    R.legIdx k = returns_idx R.ret k ∧ R.ret (R.legIdx k) ≤ k ∧
      k < R.ret (R.legIdx k + 1) := by
  have hle : returns_idx R.ret k ≤ R.J := Nat.sInf_le hJ
  have he : R.legIdx k = returns_idx R.ret k := min_eq_left hle
  rw [he]
  exact ⟨rfl, legStop_idx_spec hret h0⟩

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The frozen state of a run is that of its guard family. -/
private theorem legStop_run_st (r : Run l n Ωs) {gp : GuardPar} (hgp : r.gp = gp)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) :
    r.st ω j = Spatial.famSt r.g r.γ
      (Spatial.runFam r.E r.γ gp.q gp.J gp.Ac gp.KV gp.K40 r.g) r.x r.k₀ r.z₀ r.H0 ω j := by
  subst hgp
  rfl

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The state data of a run are those of its guard family. -/
private theorem legStop_run_dat (r : Run l n Ωs) {gp : GuardPar} (hgp : r.gp = gp)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) :
    r.dat ω j = Spatial.famDat r.E r.γ r.g
      (Spatial.runFam r.E r.γ gp.q gp.J gp.Ac gp.KV gp.K40 r.g) r.x r.k₀ r.z₀ r.H0 ω j := by
  subst hgp
  rfl

/-- The state of leg `i` at the absolute node `k` is the state of the guard family of leg `i`
on the energy, clock, grid and truncation level of leg `0`. -/
private theorem legStop_datAt (R : LegRun l n Ωs) {gp : GuardPar} (hR : R.OK)
    (hgp : ∀ i, (R.leg i).gp = gp) (ω : GridSpace (Site l) n Ωs) (i k : ℕ) :
    R.datAt ω i k = Spatial.famDat (R.leg 0).E (R.leg 0).γ (R.leg 0).g
      (Spatial.runFam (R.leg 0).E (R.leg 0).γ gp.q gp.J gp.Ac gp.KV gp.K40 (R.leg 0).g)
      (R.leg 0).x (R.ret i) (R.leg i).z₀ (R.leg i).H0 ω (k - R.ret i) := by
  unfold LegRun.datAt
  rw [legStop_run_dat (R.leg i) (hgp i)]
  obtain ⟨-, hk, hc, -⟩ := hR
  obtain ⟨h1, h2, -, h4, h5⟩ := hc i
  rw [h1, h2, h4, h5, hk i]

/-- The frozen state of leg `i` is that of the guard family of leg `i` on the energy, clock, grid
and truncation level of leg `0`. -/
private theorem legStop_leg_st (R : LegRun l n Ωs) {gp : GuardPar} (hR : R.OK)
    (hgp : ∀ i, (R.leg i).gp = gp) (ω : GridSpace (Site l) n Ωs) (i j : ℕ) :
    (R.leg i).st ω j = Spatial.famSt (R.leg 0).g (R.leg 0).γ
      (Spatial.runFam (R.leg 0).E (R.leg 0).γ gp.q gp.J gp.Ac gp.KV gp.K40 (R.leg 0).g)
      (R.leg 0).x (R.ret i) (R.leg i).z₀ (R.leg i).H0 ω j := by
  rw [legStop_run_st (R.leg i) (hgp i)]
  obtain ⟨-, hk, hc, -⟩ := hR
  obtain ⟨h1, h2, -, h4, h5⟩ := hc i
  rw [h1, h2, h4, h5, hk i]

/-! ### The predictable guard and the joint stop -/

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- A step of the frozen process is taken alive exactly when the process is active at the node
and the draw lies in the box. -/
private theorem legStop_alive_succ (g : GridNodes n) (γ : ℝ) (G : ℕ → Set (Site l → ℝ))
    (x : ℝ) (k₀ : ℕ) (z₀ : GridSpace (Site l) n Ωs → Site l → ℝ) (ω : GridSpace (Site l) n Ωs)
    (m : ℕ) :
    (frozenSeq g γ G x k₀ z₀ ω (m + 1)).1 = true ↔
      frozenActive g γ G x k₀ z₀ m ω ∧ ∀ y, |drawAt ω (k₀ + m) y| ≤ x := by
  refine ⟨fun h => Spatial.empiricalStep_alive g γ G x k₀ z₀ ω (m + 1) h m (Nat.lt_succ_self m),
    fun ⟨⟨h1, h2⟩, h3⟩ => ?_⟩
  simp only [frozenSeq]
  split_ifs with h
  · rfl
  · exact absurd ⟨h1, h2, h3⟩ h

/-- The alive flag of a run at the relative node `t` is known at the node `k₀ + t`. -/
private theorem legStop_alive_meas (r : Run l n Ωs) (hB : r.BaseOK)
    (hz : Measurable[gridPast r.k₀] r.z₀) (hγ : 0 < r.γ) (t : ℕ) :
    MeasurableSet[gridPast (r.k₀ + t)] {ω | (r.st ω t).1 = true} := by
  rcases t with _ | m
  · convert MeasurableSet.univ using 1
    ext ω
    simp [Run.st, frozenSeq]
  · have hact := (Spatial.empiricalLineRun_state_meas (γ := r.γ) (g := r.g)
      (G := Spatial.runFam (l := l) r.E r.γ r.gp.q r.gp.J r.gp.Ac r.gp.KV r.gp.K40 r.g)
      (x := r.x) hB.2 hB.1 hz
      (fun k => stopRun_guard_measurable r.E r.γ hγ r.gp.q r.gp.J r.gp.Ac r.gp.KV r.gp.K40
        ((l : ℝ) ^ 2) 40 r.g k) m).2.2.2
    have hbox : MeasurableSet[gridPast (r.k₀ + m + 1)]
        {ω : GridSpace (Site l) n Ωs | ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x} := by
      let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + m + 1)
      have hd : Measurable (fun ω : GridSpace (Site l) n Ωs => drawAt ω (r.k₀ + m)) :=
        Spatial.empiricalStep_drawAt_meas (r.k₀ + m)
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun y =>
        measurableSet_le (continuous_abs.measurable.comp ((measurable_pi_apply y).comp hd))
          measurable_const
    have e : {ω | (r.st ω (m + 1)).1 = true} =
        {ω | frozenActive r.g r.γ (Spatial.runFam (l := l) r.E r.γ r.gp.q r.gp.J r.gp.Ac r.gp.KV
          r.gp.K40 r.g (r.H0 ω)) r.x r.k₀ r.z₀ m ω} ∩
        {ω | ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x} := by
      ext ω
      exact legStop_alive_succ _ _ _ _ _ _ ω m
    rw [e]
    exact (gridPast_mono (Nat.le_succ _) _ hact).inter hbox

/-- Alive through leg `i` up to the node `k`, with `ret i < k`, is known at the node `k`. -/
private theorem legStop_aliveTo_meas (R : LegRun l n Ωs) {gp : GuardPar} {aH Ng N0 AF D : ℝ}
    (hR : R.OK) (hH : ∀ i, RunHyps (R.leg i) gp aH Ng N0 AF D) (i k : ℕ) (hik : R.ret i < k) :
    MeasurableSet[gridPast k] {ω | R.AliveTo ω i k} := by
  have e : {ω | R.AliveTo ω i k} = ⋂ i' : ℕ, ⋂ j' : ℕ, {ω | i' ≤ i → R.ret i' ≤ j' →
      j' ≤ (if i' < i then R.ret (i' + 1) + 1 else min (R.ret (i' + 1)) k) →
      ((R.leg i').st ω (j' - R.ret i')).1 = true} := by
    ext ω
    simp only [LegRun.AliveTo, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h a b h1 => h a h1 b, fun h a h1 b => h a b h1⟩
  rw [e]
  refine MeasurableSet.iInter fun i' => MeasurableSet.iInter fun j' => ?_
  by_cases hc : i' ≤ i ∧ R.ret i' ≤ j' ∧
      j' ≤ (if i' < i then R.ret (i' + 1) + 1 else min (R.ret (i' + 1)) k)
  · have hjk : j' ≤ k := by
      obtain ⟨h1, h2, h3⟩ := hc
      split_ifs at h3 with hlt
      · have := hR.1.monotone (show i' + 1 ≤ i by omega)
        omega
      · omega
    obtain ⟨-, hB, hz, -, hsz, -, -⟩ := hH i'
    have hm := legStop_alive_meas (R.leg i') hB hz hsz.1 (j' - R.ret i')
    rw [hR.2.1 i', Nat.add_sub_cancel' hc.2.1] at hm
    convert gridPast_mono hjk _ hm using 1
    ext ω
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun h => h hc.1 hc.2.1 hc.2.2, fun h _ _ _ => h⟩
  · convert MeasurableSet.univ using 1
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    intro h1 h2 h3
    exact absurd ⟨h1, h2, h3⟩ hc

/-- The violation of the joint stop at `j` (the leg in force at `ret 0 + j` not alive through
`ret 0 + j + 1`) is known at the node `ret 0 + 1 + j`. -/
private theorem legStop_bad_meas (R : LegRun l n Ωs) {gp : GuardPar} {aH Ng N0 AF D : ℝ}
    (hR : R.OK) (hH : ∀ i, RunHyps (R.leg i) gp aH Ng N0 AF D) (j : ℕ) :
    MeasurableSet[gridPast (R.ret 0 + 1 + j)]
      {ω | ¬ R.AliveTo ω (R.legIdx (R.ret 0 + j)) (R.ret 0 + j + 1)} := by
  have hle := legStop_ret_legIdx R hR.1 (k := R.ret 0 + j) (Nat.le_add_right _ _)
  have h := legStop_aliveTo_meas R hR hH (R.legIdx (R.ret 0 + j)) (R.ret 0 + j + 1) (by omega)
  rw [show R.ret 0 + 1 + j = R.ret 0 + j + 1 by omega]
  exact h.compl

/-- The predictable guard is known at its node: `{ω | ActAt ω j}` is measurable for the past at
the node `ret 0 + j`. -/
theorem leg_actAt_meas (R : LegRun l n Ωs) (gp : GuardPar) (aH Ng N0 AF D : ℝ) (hR : R.OK)
    (hH : ∀ i, RunHyps (R.leg i) gp aH Ng N0 AF D) (j : ℕ) :
    MeasurableSet[gridPast (R.ret 0 + j)] {ω | R.ActAt ω j} := by
  have hle := legStop_ret_legIdx R hR.1 (k := R.ret 0 + j) (Nat.le_add_right _ _)
  obtain ⟨-, ⟨hH0m, hsym⟩, hzm, -, -, -, -⟩ := hH (R.legIdx (R.ret 0 + j))
  rw [hR.2.1] at hH0m hzm
  have hγ0 : 0 < (R.leg 0).γ := (hH 0).2.2.2.2.1.1
  have h := (Spatial.empiricalLineRun_state_meas (γ := (R.leg 0).γ)
    (g := (R.leg 0).g)
    (G := Spatial.runFam (l := l) (R.leg 0).E (R.leg 0).γ (R.leg 0).gp.q (R.leg 0).gp.J
      (R.leg 0).gp.Ac (R.leg 0).gp.KV (R.leg 0).gp.K40 (R.leg 0).g)
    (x := (R.leg 0).x) hsym hH0m hzm
    (fun k => stopRun_guard_measurable (R.leg 0).E (R.leg 0).γ hγ0 (R.leg 0).gp.q
      (R.leg 0).gp.J (R.leg 0).gp.Ac (R.leg 0).gp.KV (R.leg 0).gp.K40 ((l : ℝ) ^ 2) 40
      (R.leg 0).g k)
    (R.ret 0 + j - R.ret (R.legIdx (R.ret 0 + j)))).2.2.2
  rw [Nat.add_sub_cancel' hle] at h
  exact h

/-- The predictable guard gives the step of the leg in force at the node `ret 0 + j < n`: that leg
is active at its local node `ret 0 + j − ret i` for the guard family of leg `0`, and that local node
lies before `n`. -/
theorem leg_actAt_active (R : LegRun l n Ωs) (gp : GuardPar) (hR : R.OK)
    (hgp : (R.leg 0).gp = gp) (ω : GridSpace (Site l) n Ωs) (j : ℕ) (hact : R.ActAt ω j)
    (hjn : R.ret 0 + j < n) :
    frozenActive (R.leg 0).g (R.leg 0).γ
      (Spatial.runFam (l := l) (R.leg 0).E (R.leg 0).γ gp.q gp.J gp.Ac gp.KV gp.K40 (R.leg 0).g
        ((R.leg (R.legIdx (R.ret 0 + j))).H0 ω))
      (R.leg 0).x (R.ret (R.legIdx (R.ret 0 + j))) (R.leg (R.legIdx (R.ret 0 + j))).z₀
      (R.ret 0 + j - R.ret (R.legIdx (R.ret 0 + j))) ω ∧
    R.ret (R.legIdx (R.ret 0 + j)) + (R.ret 0 + j - R.ret (R.legIdx (R.ret 0 + j))) < n := by
  have hle := legStop_ret_legIdx R hR.1 (k := R.ret 0 + j) (Nat.le_add_right _ _)
  subst hgp
  exact ⟨hact, by omega⟩

/-- The fed index `τ♭ = min(τ*, U + 1)` of the predictable guard (§6.2.1 [sc-B3-1], §10.3.2
[sc-B22-2]). With `cap = min(ret(J+1), n) − ret 0`, `τ*` the first `j ≤ cap` at which the leg in
force is not active at the node `ret 0 + j`, and `U` the joint stop (the first `j ≤ cap` at which
the leg in force is not alive through `ret 0 + j + 1`): `{τ♭ ≤ j}` and `{U + 1 ≤ j}` are known at
`ret 0 + j`, `ret 0 + τ♭ ≤ n`, `ret 0 + τ♭ ≤ ret(J+1)`, the leg in force is active at the node
`ret 0 + j` for `j < τ♭`, and `U ≤ τ♭`. -/
theorem leg_tauFlat_feeds (R : LegRun l n Ωs) (gp : GuardPar) (aH Ng N0 AF D : ℝ) (hR : R.OK)
    (hH : ∀ i, RunHyps (R.leg i) gp aH Ng N0 AF D) (h0n : R.ret 0 ≤ n)
    (τs U τf : GridSpace (Site l) n Ωs → ℕ)
    (hτs : ∀ ω, τs ω = firstBad (fun j ω => ¬ R.ActAt ω j) (min (R.ret (R.J + 1)) n - R.ret 0) ω)
    (hU : ∀ ω, U ω = firstBad
      (fun j ω => ¬ R.AliveTo ω (R.legIdx (R.ret 0 + j)) (R.ret 0 + j + 1))
      (min (R.ret (R.J + 1)) n - R.ret 0) ω)
    (hτf : ∀ ω, τf ω = min (τs ω) (U ω + 1)) :
    (∀ j, MeasurableSet[gridPast (R.ret 0 + j)] {ω | τf ω ≤ j}) ∧
      (∀ j, MeasurableSet[gridPast (R.ret 0 + j)] {ω | U ω + 1 ≤ j}) ∧
      (∀ ω, R.ret 0 + τf ω ≤ n) ∧ (∀ ω, R.ret 0 + τf ω ≤ R.ret (R.J + 1)) ∧
      (∀ ω j, j < τf ω → R.ActAt ω j) ∧ ∀ ω, U ω ≤ τf ω := by
  have hret : StrictMono R.ret := hR.1
  have hr0J : R.ret 0 ≤ R.ret (R.J + 1) := hret.monotone (Nat.zero_le _)
  set cap := min (R.ret (R.J + 1)) n - R.ret 0 with hcap
  -- measurability of the two stops and of the fed index
  have hτsm : ∀ j, MeasurableSet[gridPast (R.ret 0 + j)] {ω | τs ω ≤ j} := by
    intro j
    have h := firstBad_measurable gridPast gridPast_mono (fun j ω => ¬ R.ActAt ω j) cap (R.ret 0)
      (fun j => (leg_actAt_meas R gp aH Ng N0 AF D hR hH j).compl) j
    simp only [hτs]
    exact h
  have hUm : ∀ j, MeasurableSet[gridPast (R.ret 0 + 1 + j)] {ω | U ω ≤ j} := by
    intro j
    have h := firstBad_measurable gridPast gridPast_mono _ cap (R.ret 0 + 1)
      (legStop_bad_meas R hR hH) j
    simp only [hU]
    exact h
  have hU1m : ∀ j, MeasurableSet[gridPast (R.ret 0 + j)] {ω | U ω + 1 ≤ j} := by
    intro j
    rcases j with _ | j
    · convert MeasurableSet.empty using 1
      ext ω
      simp
    · have h := hUm j
      rw [show R.ret 0 + 1 + j = R.ret 0 + (j + 1) by omega] at h
      have e : {ω | U ω + 1 ≤ j + 1} = {ω | U ω ≤ j} := by
        ext ω
        simp only [Set.mem_ofPred_eq]
        omega
      rw [e]
      exact h
  have hτfm : ∀ j, MeasurableSet[gridPast (R.ret 0 + j)] {ω | τf ω ≤ j} := by
    intro j
    have e : {ω | τf ω ≤ j} = {ω | τs ω ≤ j} ∪ {ω | U ω + 1 ≤ j} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_union, hτf, min_le_iff]
    rw [e]
    exact (hτsm j).union (hU1m j)
  -- the order of the indices
  have hτs_le : ∀ ω, τs ω ≤ cap := fun ω => by
    rw [hτs]
    exact firstBad_le _ _ _
  have hτf_le : ∀ ω, τf ω ≤ τs ω := fun ω => by
    rw [hτf]
    exact min_le_left _ _
  have hactS : ∀ ω j, j < τs ω → R.ActAt ω j := by
    intro ω j hj
    by_contra hna
    have : τs ω ≤ j := by
      rw [hτs]
      exact (firstBad_le_iff _ _ _ _).2 (Or.inr ⟨j, le_rfl, by have := hτs_le ω; omega, hna⟩)
    omega
  -- before the joint stop the leg in force is active at the node
  have hUS : ∀ ω, U ω ≤ τs ω := by
    intro ω
    have hUc : U ω ≤ cap := by
      rw [hU]
      exact firstBad_le _ _ _
    have hgood : ∀ j, j < U ω → R.ActAt ω j := by
      intro j hj
      have hal : R.AliveTo ω (R.legIdx (R.ret 0 + j)) (R.ret 0 + j + 1) := by
        by_contra hb
        have : U ω ≤ j := by
          rw [hU]
          exact (firstBad_le_iff _ _ _ _).2 (Or.inr ⟨j, le_rfl, by omega, hb⟩)
        omega
      have hjJ : R.ret 0 + j < R.ret (R.J + 1) := by omega
      obtain ⟨-, hle, hlt⟩ := legStop_legIdx_spec R hret (k := R.ret 0 + j)
        (Nat.le_add_right _ _) hjJ
      have h1 := hal (R.legIdx (R.ret 0 + j)) le_rfl (R.ret 0 + j + 1) (by omega)
        (by simp only [lt_irrefl, ↓reduceIte]; omega)
      rw [show R.ret 0 + j + 1 - R.ret (R.legIdx (R.ret 0 + j)) =
          R.ret 0 + j - R.ret (R.legIdx (R.ret 0 + j)) + 1 by omega,
        legStop_leg_st R hR (fun i => (hR.2.2.1 i).2.2.1) ω] at h1
      exact (Spatial.empiricalStep_alive _ _ _ _ _ _ ω _ h1 _ (Nat.lt_succ_self _)).1
    by_contra hlt
    push Not at hlt
    have h := (firstBad_le_iff (fun j ω => ¬ R.ActAt ω j) cap ω (τs ω)).1
      (le_of_eq (hτs ω).symm)
    rcases h with h | ⟨i, hi, -, hb⟩
    · omega
    · exact hb (hgood i (by omega))
  refine ⟨hτfm, hU1m, fun ω => ?_, fun ω => ?_,
    fun ω j hj => hactS ω j (lt_of_lt_of_le hj (hτf_le ω)), fun ω => ?_⟩
  · have := hτf_le ω
    have := hτs_le ω
    omega
  · have := hτf_le ω
    have := hτs_le ω
    omega
  · rw [hτf]
    exact le_min (hUS ω) (Nat.le_succ _)

end Track

/-! ### Monotonicity in the end node and the steps of the legs -/

section Steps

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The return errors of (6.2) are nonnegative. -/
private theorem legStop_lam_nonneg {G : Spatial.CellGrid l} {dm dp : Spatial.SpatialData l}
    {lam : ℝ} (h : G.ReturnHyp dm dp lam) : 0 ≤ lam :=
  (Real.sqrt_nonneg _).trans (h.1 (G.cell 0))

/-- The basic data up to node `k` hold up to every earlier node. -/
private theorem legStop_basic_mono {T : Spatial.Track l} {m κm κp mlo mhi bin Bin J0 J60 : ℝ}
    {t k : ℕ} (h : T.BasicHyp m κm κp mlo mhi bin Bin J0 J60 k) (htk : t ≤ k) (hm : 0 ≤ m)
    (hs : T.s t ≤ T.s k) : T.BasicHyp m κm κp mlo mhi bin Bin J0 J60 t := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun j hj => h1 j (hj.trans htk), fun j hj => h2 j (hj.trans htk), h3, ?_, h5⟩
  refine le_trans ?_ h4
  unfold Spatial.ellAt
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hm

/-- (6.1) up to node `k` holds up to every earlier node. -/
private theorem legStop_drift_mono {T : Spatial.Track l} {η : ℝ} {t k : ℕ}
    (h : T.MassDrift η k) (htk : t ≤ k) : T.MassDrift η t :=
  fun v u hvu hut hno a => h v u hvu (hut.trans htk) hno a

/-- The returns reached by node `k` give the returns reached by every earlier node `t`, and the
errors of the returns before `t` add up to at most `Λ`. -/
private theorem legStop_returns_mono {T : Spatial.Track l} {m κm κp d₀ Λ : ℝ} {lam : ℕ → ℝ}
    {t k : ℕ} (h : T.Returns m κm κp d₀ Λ lam k) (htk : t ≤ k) :
    T.Returns m κm κp d₀ Λ lam t ∧
      ∑ j ∈ T.ret.filter (fun j => 0 < j ∧ j < t), lam j ≤ Λ := by
  obtain ⟨h1, h2, h3⟩ := h
  have hle : ∀ s : Finset ℕ, s ⊆ T.ret.filter (fun j => 0 < j ∧ j ≤ k) →
      ∑ j ∈ s, lam j ≤ Λ := fun s hs =>
    (Finset.sum_le_sum_of_subset_of_nonneg hs fun j hj _ => by
      rw [Finset.mem_filter] at hj
      exact legStop_lam_nonneg (h1 j hj.1 hj.2.1 hj.2.2).2).trans h3
  refine ⟨⟨fun j hj h0 hjt => h1 j hj h0 (hjt.trans htk), h2, hle _ ?_⟩, hle _ ?_⟩
  · intro j hj
    simp only [Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, hj.2.1, hj.2.2.trans htk⟩
  · intro j hj
    simp only [Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, hj.2.1, by omega⟩

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The step decomposition (6.3) at node `j` of a track whose step `j` is step `jr` of the frozen
process of a guard family from `k₀'`, with `k₀ + j = k₀' + jr`. -/
private theorem legStop_stepDecomp {E γ x : ℝ} {g : GridNodes n}
    {G : Matrix (Site l) (Site l) ℂ → ℕ → Set (Site l → ℝ)} {k₀ k₀' j jr : ℕ}
    {z₀ : GridSpace (Site l) n Ωs → Site l → ℝ}
    {H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ} (hsym : ∀ ω, RealSym (H0 ω))
    (T : Spatial.Track l) (ω : GridSpace (Site l) n Ωs) (hk : k₀ + j = k₀' + jr)
    (hdat : T.dat j = Spatial.SpatialData.ofResp (Spatial.famDat E γ g G x k₀' z₀ H0 ω jr))
    (hpre : T.pre (j + 1) =
      Spatial.SpatialData.ofResp (Spatial.famDat E γ g G x k₀' z₀ H0 ω (jr + 1)))
    (hs0 : T.s j = gridTime g (k₀' + jr)) (hs1 : T.s (j + 1) = gridTime g (k₀' + (jr + 1))) :
    Spatial.StepDecomp g γ x k₀ T (Spatial.stoppedRunSteps_R E γ g G x k₀' z₀ H0 jr ω)
      (fun y => Spatial.stoppedRunSteps_B E γ g G x k₀' z₀ H0 jr y ω)
      (Spatial.stoppedRunSteps_dd E γ g G x k₀' z₀ H0 hsym jr ω)
      (Spatial.stoppedRunSteps_ee E γ g G x k₀' z₀ H0 hsym jr ω) ω j := by
  unfold Spatial.StepDecomp Spatial.stoppedRunSteps_ee
  rw [hdat, hpre, hs0, hs1, hk]
  abel

/-- The operator norm of a linear functional on `ℝ^Λ` with the sup norm is at most the sum of its
values on the coordinate vectors. -/
private theorem legStop_opNorm_le (L : (Site l → ℝ) →L[ℝ] ℝ) :
    ‖L‖ ≤ ∑ y, |L (Pi.single y 1)| := by
  refine ContinuousLinearMap.opNorm_le_bound L (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    fun v => ?_
  have e := LinearMap.pi_apply_eq_sum_univ (L : (Site l → ℝ) →ₗ[ℝ] ℝ) v
  have e' : ∀ i : Site l, (fun j => if i = j then (1 : ℝ) else 0) = Pi.single i 1 := fun i => by
    funext j
    simp [Pi.single_apply, eq_comm]
  simp only [ContinuousLinearMap.coe_coe, e'] at e
  rw [e, Real.norm_eq_abs, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  rw [smul_eq_mul, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs (v y)) ▸ norm_le_pi_norm v y) (abs_nonneg _)

end Steps

/-- The drift bounds of §6.2.4 at node `j` of a track whose step `j` is the active step `jr` of
the frozen process of the order-40 guard family from `k₀'`, `k₀ + j = k₀' + jr`. -/
private theorem legStop_bounds (q J Ac KV KI κm κp : ℝ) (hq : 0 ≤ q ∧ q < 1) (hJ : 1 ≤ J)
    (hA : 1 ≤ Ac) (hκp : 0 ≤ κp) :
    ∃ Cs Cr Cq m₀ : ℝ, 0 < Cs ∧ 0 ≤ Cr ∧ 0 < Cq ∧ ∀ (l : ℕ) [NeZero l] (n : ℕ)
      (Ωs : Fin (n + 1) → Type) (g : GridNodes n) (E γ x : ℝ) (k₀ k₀' j jr : ℕ)
      (z₀ : GridSpace (Site l) n Ωs → Site l → ℝ)
      (H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ) (T : Spatial.Track l)
      (ω : GridSpace (Site l) n Ωs), k₀ + j = k₀' + jr → RealSym (H0 ω) → 0 < γ →
      m₀ ≤ 1 / γ →
      frozenActive g γ (Spatial.runFam E γ q J Ac KV KI g (H0 ω)) x k₀' z₀ jr ω →
      (∀ a b, DifferentiableAt ℝ
        (fun Z' => (stateData' (H0 ω) E γ (Z', gridTime g (k₀' + jr))).Lap a b)
        (Spatial.famSt g γ (Spatial.runFam E γ q J Ac KV KI g) x k₀' z₀ H0 ω jr).2) →
      T.dat j = Spatial.SpatialData.ofResp
        (Spatial.famDat E γ g (Spatial.runFam E γ q J Ac KV KI g) x k₀' z₀ H0 ω jr) →
      T.s j = gridTime g (k₀ + j) → T.s (j + 1) = gridTime g (k₀ + j + 1) →
      Spatial.StepBounds g γ k₀ T (1 / γ) κm κp ((Cq * (Real.sqrt J * Ac ^ 2 + J) + 1) * γ)
        (Cs * Real.sqrt (J * γ)) (Cr * γ) KI
        (Spatial.stoppedRunSteps_R E γ g (Spatial.runFam E γ q J Ac KV KI g) x k₀' z₀ H0 jr ω)
        (fun y => Spatial.stoppedRunSteps_B E γ g (Spatial.runFam E γ q J Ac KV KI g) x k₀' z₀
          H0 jr y ω) j := by
  obtain ⟨Cs, Cr, Cq, m₀, hCs, hCr, hCq, hBd⟩ :=
    Spatial.stoppedRunSteps_bounds q J Ac KV KI κm κp hq hJ hA hκp
  refine ⟨Cs, Cr, Cq, m₀, hCs, hCr, hCq, ?_⟩
  intro l _ n Ωs g E γ x k₀ k₀' j jr z₀ H0 T ω hk hsym hγ hm hact hd hdat hs0 hs1
  have hZ := hact.2
  refine hBd l n g (H0 ω) E γ T k₀ j
    (Spatial.famSt g γ (Spatial.runFam E γ q J Ac KV KI g) x k₀' z₀ H0 ω jr).2 _ _ hsym hγ hm
    (by rw [hk]; exact hZ.1) (by rw [hk]; exact hZ.2.1) (by rw [hdat, hk]; rfl) hs0 hs1
    (fun a b => ?_) (fun a b => by rw [hk]; exact hd a b) (fun y a b => ?_)
  · unfold Spatial.stoppedRunSteps_R
    simp only [Matrix.of_apply, hact, ↓reduceIte]
    rw [hk]
  · rw [Spatial.stoppedRunSteps_B_eq hact (hd a b) y, hk]

section Meas

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The leg in force at the node before `ret 0 + j` starts at or before `ret 0 + j`. -/
private theorem legStop_ret_legIdx_pred (R : LegRun l n Ωs) (hret : StrictMono R.ret) (j : ℕ) :
    R.ret (R.legIdx (R.ret 0 + j - 1)) ≤ R.ret 0 + j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have h0 : returns_idx R.ret (R.ret 0 + 0 - 1) = 0 :=
      Nat.eq_zero_of_le_zero (Nat.sInf_le (show R.ret 0 + 0 - 1 < R.ret (0 + 1) by
        rw [zero_add]; have := hret Nat.zero_lt_one; omega))
    unfold LegRun.legIdx
    rw [h0, min_eq_left (Nat.zero_le _)]
    exact Nat.le_add_right _ _
  · exact (legStop_ret_legIdx R hret (by omega)).trans (by omega)

/-- The masses and densities of leg `i` at a node `k ≥ ret i` are `ℱ_k`-measurable. -/
private theorem legStop_datAt_meas (R : LegRun l n Ωs) {gp : GuardPar} {aH Ng N0 AF D : ℝ}
    (hR : R.OK) (hH : ∀ i, RunHyps (R.leg i) gp aH Ng N0 AF D) {i k : ℕ} (hik : R.ret i ≤ k)
    (a b : Site l) :
    Measurable[gridPast k] (fun ω => (R.datAt ω i k).mass a) ∧
      Measurable[gridPast k] (fun ω => (R.datAt ω i k).D a b) := by
  obtain ⟨-, ⟨hH0m, hsym⟩, hzm, -, -, -, -⟩ := hH i
  have hgp : ∀ i, (R.leg i).gp = gp := fun i => (hH i).1
  have hki : (R.leg i).k₀ = R.ret i := hR.2.1 i
  rw [hki] at hH0m hzm
  have hγ0 : 0 < (R.leg 0).γ := (hH 0).2.2.2.2.1.1
  have h := Spatial.stoppedRunSteps_dat_meas (x := (R.leg 0).x) (g := (R.leg 0).g)
    (E := (R.leg 0).E) (G := Spatial.runFam (l := l) (R.leg 0).E (R.leg 0).γ gp.q gp.J gp.Ac
      gp.KV gp.K40 (R.leg 0).g) hγ0 hsym hH0m hzm
    (fun k => stopRun_guard_measurable (R.leg 0).E (R.leg 0).γ hγ0 gp.q gp.J gp.Ac gp.KV gp.K40
      ((l : ℝ) ^ 2) 40 (R.leg 0).g k) (k - R.ret i) a b
  rw [Nat.add_sub_cancel' hik] at h
  have e : ∀ ω, R.datAt ω i k = Spatial.famDat (R.leg 0).E (R.leg 0).γ (R.leg 0).g
      (Spatial.runFam (R.leg 0).E (R.leg 0).γ gp.q gp.J gp.Ac gp.KV gp.K40 (R.leg 0).g)
      (R.leg 0).x (R.ret i) (R.leg i).z₀ (R.leg i).H0 ω (k - R.ret i) := fun ω =>
    legStop_datAt R hR hgp ω i k
  simp only [e]
  exact h

end Meas

/-! ### The stop at the incoming trace -/

/-- The track stopped at the incoming trace of node `k`: the data on the step at `k` is the
incoming trace at `k`; every other field is unchanged. -/
def trackStopAt {l : ℕ} [NeZero l] (T : Spatial.Track l) (k : ℕ) : Spatial.Track l :=
  { T with dat := Function.update T.dat k (T.pre k) }

section StopAt

variable {l : ℕ} [NeZero l]

/-- Below the stopping node the stopped track has the data of the track. -/
private theorem legStopAt_dat_of_ne (T : Spatial.Track l) {k j : ℕ} (h : j ≠ k) :
    (trackStopAt T k).dat j = T.dat j :=
  Function.update_of_ne h _ _

/-- At the stopping node the data of the stopped track is the incoming trace. -/
private theorem legStopAt_dat_self (T : Spatial.Track l) (k : ℕ) :
    (trackStopAt T k).dat k = T.pre k :=
  Function.update_self _ _ _

/-- The stopped track of a consistent track is consistent. -/
private theorem legStopAt_consistent {T : Spatial.Track l} (h : T.Consistent) (k : ℕ) :
    (trackStopAt T k).Consistent := by
  intro j hj
  by_cases hjk : j = k
  · subst hjk
    exact (legStopAt_dat_self T j).symm
  · rw [legStopAt_dat_of_ne T hjk]
    exact h j hj

/-- At a node `0 < t ≤ k` a path is admissible for the stopped track exactly when it is
admissible for the track. -/
private theorem legStopAt_admissible (T : Spatial.Track l) {k t : ℕ} (htk : t ≤ k)
    (z : ℕ → ℝ → Site l → ℝ) : (trackStopAt T k).Admissible t z ↔ T.Admissible t z := by
  have hd : ∀ j < t, (trackStopAt T k).dat j = T.dat j := fun j hj =>
    legStopAt_dat_of_ne T (by omega)
  refine ⟨fun ⟨h1, h2⟩ => ⟨h1, fun j hj0 hjt => ?_⟩, fun ⟨h1, h2⟩ => ⟨h1, fun j hj0 hjt => ?_⟩⟩
  · have h := h2 j hj0 hjt
    rw [hd j hjt] at h
    exact h
  · rw [hd j hjt]
    exact h2 j hj0 hjt

/-- At a node `0 < t ≤ k` the action of the stopped track is that of the track. -/
private theorem legStopAt_action (T : Spatial.Track l) {k t : ℕ} (ht0 : 0 < t) (htk : t ≤ k)
    (z : ℕ → ℝ → Site l → ℝ) : (trackStopAt T k).action t z = T.action t z := by
  unfold Spatial.Track.action
  rw [legStopAt_dat_of_ne T (show 0 ≠ k by omega)]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [legStopAt_dat_of_ne T (show j ≠ k by have := Finset.mem_range.1 hj; omega)]
  rfl

/-- At a node `t ≤ k` the node pairing of the stopped track is that of the track. -/
private theorem legStopAt_gridMart (T : Spatial.Track l) {k t : ℕ} (htk : t ≤ k)
    (w z : ℕ → ℝ → Site l → ℝ) : (trackStopAt T k).gridMart t w z = T.gridMart t w z := by
  unfold Spatial.Track.gridMart
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [legStopAt_dat_of_ne T (show j ≠ k by have := Finset.mem_range.1 hj; omega)]
  rfl

/-- At a node `t ≤ k` the jump pairing of the stopped track is that of the track. -/
private theorem legStopAt_jumpPair (T : Spatial.Track l) {k t : ℕ} (htk : t ≤ k)
    (w z : ℕ → ℝ → Site l → ℝ) : (trackStopAt T k).jumpPair t w z = T.jumpPair t w z := by
  unfold Spatial.Track.jumpPair
  refine Finset.sum_congr rfl fun j hj => ?_
  have := Finset.mem_range.1 (Finset.mem_filter.1 hj).1
  rw [legStopAt_dat_of_ne T (show j ≠ k by omega)]
  rfl

/-- (6.2) for the identity jump: `ReturnHyp d d 0` for data with positive masses; hence the
returns (6.2) of a stopped track ask nothing of a jump at the stopping node. -/
theorem leg_returnHyp_self (G : Spatial.CellGrid l) (d : Spatial.SpatialData l)
    (hd : ∀ a, 0 < d.c a) : G.ReturnHyp d d 0 ∧ ∀ (T : Spatial.Track l) (k : ℕ),
      (∀ a, 0 < (T.pre k).c a) →
      G.ReturnHyp ((trackStopAt T k).pre k) ((trackStopAt T k).dat k) 0 := by
  have key : ∀ d : Spatial.SpatialData l, (∀ a, 0 < d.c a) → G.ReturnHyp d d 0 := by
    intro d hd
    refine ⟨fun I => by simp, fun f => ?_⟩
    have e : G.jumpMap d.c d.c f = f := by
      funext a
      unfold Spatial.CellGrid.jumpMap
      rw [div_self (Real.sqrt_pos.2 (hd a)).ne']
      ring
    rw [e, sub_self, abs_zero, zero_mul]
  refine ⟨key d hd, fun T k hk => ?_⟩
  rw [legStopAt_dat_self]
  exact key _ hk

end StopAt

section Circ

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The stop at the first forbidden return is at most `ret i − ret 0` for every `1 ≤ i ≤ J` with
`ω ∈ Bd i`. -/
private theorem legStop_sigma_le (R : LegRun l n Ωs) (hret : StrictMono R.ret)
    (Bd : ℕ → Set (GridSpace (Site l) n Ωs)) (σ : GridSpace (Site l) n Ωs → ℕ)
    (hσ1 : ∀ ω i, 1 ≤ i → i ≤ R.J → ω ∈ Bd i → (∀ i', 1 ≤ i' → i' < i → ω ∉ Bd i') →
      σ ω = R.ret i - R.ret 0)
    (ω : GridSpace (Site l) n Ωs) (i : ℕ) (hi1 : 1 ≤ i) (hiJ : i ≤ R.J) (hω : ω ∈ Bd i) :
    σ ω ≤ R.ret i - R.ret 0 := by
  classical
  have hex : ∃ i, 1 ≤ i ∧ i ≤ R.J ∧ ω ∈ Bd i := ⟨i, hi1, hiJ, hω⟩
  have hs := Nat.find_spec hex
  have hle : Nat.find hex ≤ i := Nat.find_min' hex ⟨hi1, hiJ, hω⟩
  rw [hσ1 ω (Nat.find hex) hs.1 hs.2.1 hs.2.2 fun i' h1 h2 hb =>
    Nat.find_min hex h2 ⟨h1, by omega, hb⟩]
  have := hret.monotone hle
  omega

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- With no forbidden return before `i`, the stop at the first forbidden return is at least
`ret i − ret 0`, or it is the cap. -/
private theorem legStop_sigma_ge (R : LegRun l n Ωs) (hret : StrictMono R.ret)
    (Bd : ℕ → Set (GridSpace (Site l) n Ωs)) (σ : GridSpace (Site l) n Ωs → ℕ)
    (hσ0 : ∀ ω, (∀ i, 1 ≤ i → i ≤ R.J → ω ∉ Bd i) → σ ω = min (R.ret (R.J + 1)) n - R.ret 0)
    (hσ1 : ∀ ω i, 1 ≤ i → i ≤ R.J → ω ∈ Bd i → (∀ i', 1 ≤ i' → i' < i → ω ∉ Bd i') →
      σ ω = R.ret i - R.ret 0)
    (ω : GridSpace (Site l) n Ωs) (i : ℕ) (hfree : ∀ i', 1 ≤ i' → i' < i → ω ∉ Bd i') :
    R.ret i - R.ret 0 ≤ σ ω ∨ σ ω = min (R.ret (R.J + 1)) n - R.ret 0 := by
  classical
  by_cases hex : ∃ i, 1 ≤ i ∧ i ≤ R.J ∧ ω ∈ Bd i
  · left
    have hs := Nat.find_spec hex
    have hge : i ≤ Nat.find hex := by
      by_contra hlt
      exact hfree _ hs.1 (not_le.1 hlt) hs.2.2
    rw [hσ1 ω (Nat.find hex) hs.1 hs.2.1 hs.2.2 fun i' h1 h2 hb =>
      Nat.find_min hex h2 ⟨h1, by omega, hb⟩]
    have := hret.monotone hge
    omega
  · right
    exact hσ0 ω fun i h1 h2 hb => hex ⟨i, h1, h2, hb⟩

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The stop at the first forbidden return exists: for every family `Bd` there is `σ` with
`σ = ret i − ret 0` for the least `1 ≤ i ≤ J` with `ω ∈ Bd i`, and
`σ = cap = min(ret(J+1), n) − ret 0` if there is none. -/
theorem leg_tauCirc_sigma (R : LegRun l n Ωs) (Bd : ℕ → Set (GridSpace (Site l) n Ωs)) :
    ∃ σ : GridSpace (Site l) n Ωs → ℕ,
      (∀ ω, (∀ i, 1 ≤ i → i ≤ R.J → ω ∉ Bd i) → σ ω = min (R.ret (R.J + 1)) n - R.ret 0) ∧
      ∀ ω i, 1 ≤ i → i ≤ R.J → ω ∈ Bd i → (∀ i', 1 ≤ i' → i' < i → ω ∉ Bd i') →
        σ ω = R.ret i - R.ret 0 := by
  classical
  refine ⟨fun ω => if h : ∃ i, 1 ≤ i ∧ i ≤ R.J ∧ ω ∈ Bd i then R.ret (Nat.find h) - R.ret 0
    else min (R.ret (R.J + 1)) n - R.ret 0, fun ω hω => ?_, fun ω i hi1 hiJ hω hfree => ?_⟩
  · dsimp only
    rw [dite_eq_right fun ⟨i, h1, h2, hb⟩ => hω i h1 h2 hb]
  · have hex : ∃ i, 1 ≤ i ∧ i ≤ R.J ∧ ω ∈ Bd i := ⟨i, hi1, hiJ, hω⟩
    have hfi : Nat.find hex = i := by
      refine le_antisymm (Nat.find_min' hex ⟨hi1, hiJ, hω⟩) ?_
      by_contra hlt
      have hs := Nat.find_spec hex
      exact hfree _ hs.1 (not_le.1 hlt) hs.2.2
    dsimp only
    rw [dite_eq_left hex, hfi]

/-- The fed index with a stop at the incoming trace of the first forbidden return (§6.2.1
[sc-B3-1], §10.3.2 [sc-B22-2]). With `τ♭ = min(τ*, U + 1)` as in `leg_tauFlat_feeds`, events
`Bd i` known at the node `ret i` (`i ≥ 1`), `σ = ret i − ret 0` for the least `1 ≤ i ≤ J` with
`ω ∈ Bd i` (`cap = min(ret(J+1), n) − ret 0` if there is none) and `τ° = min(τ♭, σ)`:
`{τ° ≤ j}` is known at `ret 0 + j`, `ret 0 + τ° ≤ n`, `ret 0 + τ° ≤ ret(J+1)`, the leg in force
is active at the node `ret 0 + j` for `j < τ°`, and `ω ∉ Bd i` at every return `i ≥ 1` with
`ret i − ret 0 < τ°`. -/
theorem leg_tauCirc_feeds (R : LegRun l n Ωs) (gp : GuardPar) (aH Ng N0 AF D : ℝ) (hR : R.OK)
    (hH : ∀ i, RunHyps (R.leg i) gp aH Ng N0 AF D) (h0n : R.ret 0 ≤ n)
    (τs U τf : GridSpace (Site l) n Ωs → ℕ)
    (hτs : ∀ ω, τs ω = firstBad (fun j ω => ¬ R.ActAt ω j) (min (R.ret (R.J + 1)) n - R.ret 0) ω)
    (hU : ∀ ω, U ω = firstBad
      (fun j ω => ¬ R.AliveTo ω (R.legIdx (R.ret 0 + j)) (R.ret 0 + j + 1))
      (min (R.ret (R.J + 1)) n - R.ret 0) ω)
    (hτf : ∀ ω, τf ω = min (τs ω) (U ω + 1)) (Bd : ℕ → Set (GridSpace (Site l) n Ωs))
    (hBd : ∀ i, 1 ≤ i → MeasurableSet[gridPast (R.ret i)] (Bd i))
    (σ τc : GridSpace (Site l) n Ωs → ℕ)
    (hσ0 : ∀ ω, (∀ i, 1 ≤ i → i ≤ R.J → ω ∉ Bd i) → σ ω = min (R.ret (R.J + 1)) n - R.ret 0)
    (hσ1 : ∀ ω i, 1 ≤ i → i ≤ R.J → ω ∈ Bd i → (∀ i', 1 ≤ i' → i' < i → ω ∉ Bd i') →
      σ ω = R.ret i - R.ret 0)
    (hτc : ∀ ω, τc ω = min (τf ω) (σ ω)) :
    (∀ j, MeasurableSet[gridPast (R.ret 0 + j)] {ω | τc ω ≤ j}) ∧
      (∀ ω, R.ret 0 + τc ω ≤ n) ∧ (∀ ω, R.ret 0 + τc ω ≤ R.ret (R.J + 1)) ∧
      (∀ ω j, j < τc ω → R.ActAt ω j) ∧
      ∀ ω i, 1 ≤ i → R.ret i - R.ret 0 < τc ω → ω ∉ Bd i := by
  have hret : StrictMono R.ret := hR.1
  obtain ⟨hm, -, hn', hJ', hact, -⟩ :=
    leg_tauFlat_feeds R gp aH Ng N0 AF D hR hH h0n τs U τf hτs hU hτf
  have hcle : ∀ ω, τc ω ≤ τf ω := fun ω => by
    rw [hτc]
    exact min_le_left _ _
  have hfcap : ∀ ω, τf ω ≤ min (R.ret (R.J + 1)) n - R.ret 0 := fun ω => by
    have := hn' ω
    have := hJ' ω
    omega
  refine ⟨fun j => ?_, fun ω => (Nat.add_le_add_left (hcle ω) _).trans (hn' ω),
    fun ω => (Nat.add_le_add_left (hcle ω) _).trans (hJ' ω),
    fun ω j hj => hact ω j (lt_of_lt_of_le hj (hcle ω)), fun ω i hi1 hlt hω => ?_⟩
  · have e : {ω | τc ω ≤ j} = {ω | τf ω ≤ j} ∪
        ⋃ i, ⋃ (_ : 1 ≤ i ∧ i ≤ R.J ∧ R.ret i ≤ R.ret 0 + j), Bd i := by
      ext ω
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, hτc, min_le_iff, exists_prop]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · by_cases hτj : τf ω ≤ j
          · exact Or.inl hτj
          · right
            classical
            by_cases hex : ∃ i, 1 ≤ i ∧ i ≤ R.J ∧ ω ∈ Bd i
            · have hs := Nat.find_spec hex
              have he := hσ1 ω (Nat.find hex) hs.1 hs.2.1 hs.2.2 fun i' h1 h2 hb =>
                Nat.find_min hex h2 ⟨h1, by omega, hb⟩
              have := hret.monotone (Nat.zero_le (Nat.find hex))
              exact ⟨Nat.find hex, ⟨hs.1, hs.2.1, by omega⟩, hs.2.2⟩
            · have := hσ0 ω fun i h1 h2 hb => hex ⟨i, h1, h2, hb⟩
              have := hfcap ω
              omega
      · rintro (h | ⟨i, ⟨hi1, hiJ, hij⟩, hω⟩)
        · exact Or.inl h
        · right
          have := legStop_sigma_le R hret Bd σ hσ1 ω i hi1 hiJ hω
          omega
    rw [e]
    exact (hm j).union (MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun h =>
      gridPast_mono h.2.2 _ (hBd i h.1))
  · have h2 : τc ω ≤ σ ω := by
      rw [hτc]
      exact min_le_right _ _
    by_cases hiJ : i ≤ R.J
    · have h1 := legStop_sigma_le R hret Bd σ hσ1 ω i hi1 hiJ hω
      omega
    · have := hret.monotone (show R.J + 1 ≤ i by omega)
      have := hJ' ω
      have := hcle ω
      omega

/-- The lower bound of the fed index `τ° = min(τ♭, σ)` of `leg_tauCirc_feeds`: on
`{ret i − ret 0 ≤ U}` with `ω ∉ Bd i'` for every `1 ≤ i' < i`, `τ° ≥ ret i − ret 0`, so the
comparison stopped at `τ°` reaches the incoming trace of return `i`. -/
theorem leg_tauCirc_lower (R : LegRun l n Ωs) (gp : GuardPar) (aH Ng N0 AF D : ℝ) (hR : R.OK)
    (hH : ∀ i, RunHyps (R.leg i) gp aH Ng N0 AF D) (h0n : R.ret 0 ≤ n)
    (τs U τf : GridSpace (Site l) n Ωs → ℕ)
    (hτs : ∀ ω, τs ω = firstBad (fun j ω => ¬ R.ActAt ω j) (min (R.ret (R.J + 1)) n - R.ret 0) ω)
    (hU : ∀ ω, U ω = firstBad
      (fun j ω => ¬ R.AliveTo ω (R.legIdx (R.ret 0 + j)) (R.ret 0 + j + 1))
      (min (R.ret (R.J + 1)) n - R.ret 0) ω)
    (hτf : ∀ ω, τf ω = min (τs ω) (U ω + 1)) (Bd : ℕ → Set (GridSpace (Site l) n Ωs))
    (σ τc : GridSpace (Site l) n Ωs → ℕ)
    (hσ0 : ∀ ω, (∀ i, 1 ≤ i → i ≤ R.J → ω ∉ Bd i) → σ ω = min (R.ret (R.J + 1)) n - R.ret 0)
    (hσ1 : ∀ ω i, 1 ≤ i → i ≤ R.J → ω ∈ Bd i → (∀ i', 1 ≤ i' → i' < i → ω ∉ Bd i') →
      σ ω = R.ret i - R.ret 0)
    (hτc : ∀ ω, τc ω = min (τf ω) (σ ω)) (ω : GridSpace (Site l) n Ωs) (i : ℕ)
    (hiU : R.ret i - R.ret 0 ≤ U ω) (hfree : ∀ i', 1 ≤ i' → i' < i → ω ∉ Bd i') :
    R.ret i - R.ret 0 ≤ τc ω := by
  obtain ⟨-, -, -, -, -, hUf⟩ := leg_tauFlat_feeds R gp aH Ng N0 AF D hR hH h0n τs U τf hτs hU hτf
  have hUc : U ω ≤ min (R.ret (R.J + 1)) n - R.ret 0 := by
    rw [hU]
    exact firstBad_le _ _ _
  rw [hτc]
  refine le_min (hiU.trans (hUf ω)) ?_
  rcases legStop_sigma_ge R hR.1 Bd σ hσ0 hσ1 ω i hfree with h | h
  · exact h
  · rw [h]
    omega

end Circ

set_option maxHeartbeats 1000000 in
-- the proof assembles the inputs of every step of the track in one context
/-- (6.3) on the track of the legs stopped at the incoming trace of the node `τ` (§6.2.1
[sc-B3-1], §10.3.2 [sc-B22-2]): with the basic data, (6.1) and the returns (6.2) asked of the
stopped track, outside conditional probability `V^{−D}`, at every node `0 < t ≤ τ` and for all
admissible paths of the stopped track, `|𝔐_t(w, z)| ≤ C(√(pγ) + pγ)√(A_t(w)A_t(z))`. -/
private theorem legStopAt_mart (gp : GuardPar) (hgp : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac)
    (aH κm κp mlo mhi bin Bin J0 J60 d₀ D : ℝ) (hκ : 0 < κm ∧ κm ≤ 1 / 4 ∧ 4 ≤ κp)
    (hm : 0 < mlo ∧ mlo ≤ mhi) (hb : 0 < bin ∧ bin ≤ Bin) (hd₀ : 0 < d₀) (hD : 0 < D) :
    ∃ η₀ Λ₀ CM m₀ : ℝ, 0 < η₀ ∧ 0 < Λ₀ ∧ 0 < CM ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (R : LegRun l n Ωs)
      (Ng η Λ : ℝ) (Gr : ℕ → Spatial.CellGrid l) (lam : ℕ → GridSpace (Site l) n Ωs → ℝ)
      (τ : GridSpace (Site l) n Ωs → ℕ) (A : Set (GridSpace (Site l) n Ωs)),
      R.OK → (∀ i, RunHyps (R.leg i) gp aH Ng N0 AF D) → m₀ ≤ 1 / (R.leg 0).γ →
      0 ≤ η → η ≤ η₀ → 0 ≤ Λ → Λ ≤ Λ₀ →
      (∀ j, MeasurableSet[gridPast (R.ret 0 + j)] {ω | τ ω ≤ j}) → (∀ ω, R.ret 0 + τ ω ≤ n) →
      (∀ ω, R.ret 0 + τ ω ≤ R.ret (R.J + 1)) →
      (∀ ω j, j < τ ω → R.ActAt ω j) →
      (∀ j, Measurable[gridPast (R.ret 0 + j)] (lam j)) →
      MeasurableSet[gridPast (R.ret 0)] A →
      (∀ ω ∈ A, (trackStopAt (R.legTrack Gr ω) (τ ω)).BasicHyp
        (1 / (R.leg 0).γ) κm κp mlo mhi bin Bin J0 J60 (τ ω)) →
      (∀ ω ∈ A, (trackStopAt (R.legTrack Gr ω) (τ ω)).MassDrift η (τ ω)) →
      (∀ ω ∈ A, (trackStopAt (R.legTrack Gr ω) (τ ω)).Returns
        (1 / (R.leg 0).γ) κm κp d₀ Λ (fun j => lam j ω) (τ ω)) →
      CondFail l (gridMeasure P) A {ω | ∃ t, 0 < t ∧ t ≤ τ ω ∧ ∃ w z,
        (trackStopAt (R.legTrack Gr ω) (τ ω)).Admissible t w ∧
        (trackStopAt (R.legTrack Gr ω) (τ ω)).Admissible t z ∧
        CM * (Real.sqrt (pVol l * (R.leg 0).γ) + pVol l * (R.leg 0).γ) *
          Real.sqrt ((trackStopAt (R.legTrack Gr ω) (τ ω)).action t w *
            (trackStopAt (R.legTrack Gr ω) (τ ω)).action t z) <
          |(trackStopAt (R.legTrack Gr ω) (τ ω)).gridMart t w z|} D := by
  obtain ⟨hq0, hq1, hJ1, hAc⟩ := hgp
  obtain ⟨Cs, Cr, Cq, m₁, hCs, hCr, hCq, hBd⟩ :=
    legStop_bounds gp.q gp.J gp.Ac gp.KV gp.K40 κm κp ⟨hq0.le, hq1⟩ hJ1 hAc
      (by linarith [hκ.2.2])
  obtain ⟨η₀, Λ₀, hη₀, hΛ₀, hmain⟩ :=
    Spatial.spatial_stoppedCompare κm κp mlo mhi bin Bin J0 J60 d₀ hκ hm hb hd₀
  obtain ⟨CD, N0', hCD, hrest⟩ := hmain gp.K40 D hD
  obtain ⟨cL, hcL, a₀L, a₂L, CL, hDL⟩ := derivCaps_lap gp.q ⟨hq0.le, hq1⟩ aH
  obtain ⟨AFg, hDG⟩ := derivCaps_grid cL a₀L a₂L CL hcL
  set Cv := Cq * (Real.sqrt gp.J * gp.Ac ^ 2 + gp.J) + 1 with hCv
  have hCv1 : 1 ≤ Cv := by
    have : 0 ≤ Cq * (Real.sqrt gp.J * gp.Ac ^ 2 + gp.J) := by positivity
    linarith
  refine ⟨η₀, Λ₀, CD * (Real.sqrt Cv + Cs * Real.sqrt gp.J + Cr), m₁, hη₀, hΛ₀, by positivity,
    max 13 (AFg + 14), fun AF hAF => ?_⟩
  have hA3 : 13 ≤ AF := le_trans (le_max_left _ _) hAF
  have hA4 : AFg + 14 ≤ AF := le_trans (le_max_right _ _) hAF
  obtain ⟨N3, hDG3⟩ := hDG (AF - 13) (by linarith)
  obtain ⟨N4, hDG4⟩ := hDG (AF - 14) (by linarith)
  refine ⟨max (max N0' 16) (max N3 N4), ?_⟩
  intro l _ n Ωs _ P _ R Ng η Λ Gr lam τ A hR hH hm₀ hη0 hηη hΛ0 hΛΛ hτ hτn _ hal hlam hAm
    hbasic hdrift hrets
  classical
  have hret : StrictMono R.ret := hR.1
  have hk : ∀ i, (R.leg i).k₀ = R.ret i := hR.2.1
  have hgp : ∀ i, (R.leg i).gp = gp := fun i => (hH i).1
  have hsymL : ∀ i ω, RealSym ((R.leg i).H0 ω) := fun i => (hH i).2.1.2
  have hbmL : ∀ i ω, BaseMat ((R.leg i).H0 ω) aH ((l : ℝ) ^ 2) := fun i => (hH i).2.2.2.1
  have hH0L : ∀ i, Measurable[gridPast (R.ret i)] (R.leg i).H0 := fun i => by
    rw [← hk i]
    exact (hH i).2.1.1
  have hzL : ∀ i, Measurable[gridPast (R.ret i)] (R.leg i).z₀ := fun i => by
    rw [← hk i]
    exact (hH i).2.2.1
  obtain ⟨-, -, -, -, hsz, hE, hgn⟩ := hH 0
  obtain ⟨hγ, hγ1, hγV, hNr, hlN, hmesh, hx1, -, hxN⟩ := id hsz
  obtain ⟨hNg1, -, htr4⟩ := i9_probeSizes hsz
  have hN16 : 16 ≤ Ng := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hNr
  have hN0' : 0 < Ng := by linarith
  have hl1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
    nlinarith
  have hcard : ((Fintype.card (Site l) : ℕ) : ℝ) = (l : ℝ) ^ 2 := Spatial.empiricalLineRun_card
  set g := (R.leg 0).g with hg
  set γ := (R.leg 0).γ with hγdef
  set x := (R.leg 0).x with hxdef
  set E := (R.leg 0).E with hEdef
  set G := Spatial.runFam (l := l) E γ gp.q gp.J gp.Ac gp.KV gp.K40 g with hG
  have hK1 : 1 ≤ Ng ^ (AF - 13) := Real.one_le_rpow hNg1 (by linarith)
  have hμ : Ng ^ (AF - 13) * Ng ^ (AF - 13) * Ng ^ (-(2 * (AF - 13) + 36)) = 1 / Ng ^ 36 :=
    Spatial.stoppedRunSteps_mesh hN0'
  have hΔμ : ∀ k, gridTime g (k + 1) - gridTime g k ≤ Ng ^ (-(2 * (AF - 13) + 36)) := fun k =>
    (Spatial.empiricalStep_step_le_mesh g k).trans
      (hmesh.trans (Real.rpow_le_rpow_of_exponent_le hNg1 (by linarith)))
  have hμ1 : Ng ^ (-(2 * (AF - 13) + 36)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hNg1 (by linarith)
  have hspan : gridTime g n - gridTime g (R.ret 0) ≤ 1 + Real.log ((l : ℝ) ^ 2) :=
    i9_logV g (R.ret 0) hgn
  have hspanN : gridTime g n - gridTime g (R.ret 0) ≤ Ng := by
    have h := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (l : ℝ) ^ 2)
    linarith
  have hvΔ : ∀ k, g.stepVarN γ k ≤ gridTime g (k + 1) - gridTime g k := fun k => by
    have h1 := (Spatial.empiricalStep_stepVar_le g hγ.le k).2
    have h2 : 0 ≤ gridTime g (k + 1) - gridTime g k :=
      sub_nonneg.2 (Spatial.empiricalStep_time_mono g (Nat.le_succ k))
    nlinarith
  -- the caps of `𝓛` on the guard family of every leg
  have hJL : ∀ i ω k, ∀ Z ∈ G ((R.leg i).H0 ω) k, ∀ a b, JointCap
      (fun p => (fun s Z'' => (stateData' ((R.leg i).H0 ω) E γ (Z'', s)).Lap a b) p.2 p.1) Z
      (gridTime g k) (cL * ((l : ℝ) ^ 2) ^ (-a₀L)) (CL * ((l : ℝ) ^ 2) ^ a₂L) := by
    intro i ω k Z hZ a b
    have hs0 : 0 ≤ gridTime g k := chain_time_nonneg g k
    have hsp : gridTime g k ≤ 1 + Real.log ((l : ℝ) ^ 2) := (i9_time_le_end g k).trans hgn
    simpa only [Prod.mk.eta] using hDL l ((R.leg i).H0 ω) E γ ((l : ℝ) ^ 2) (gridTime g k) Z
      (hbmL i ω) hE hγ hγ1 hl1 hγV le_rfl hs0 hsp ⟨hZ.1, hZ.2.1.1, hZ.2.2⟩ a b
  have hcapL : ∀ i a b, Spatial.FamCap g γ x Ng (AF - 13) G (R.leg i).H0
      fun H s Z => (stateData' H E γ (Z, s)).Lap a b := by
    intro i a b ω k Z hZ
    obtain ⟨h1, h2, h3, -, -⟩ := hDG3 l n g γ Ng x (G ((R.leg i).H0 ω))
      (fun s Z'' => (stateData' ((R.leg i).H0 ω) E γ (Z'', s)).Lap a b) hγ hγ1
      ((le_trans (le_max_left _ _) (le_max_right _ _)).trans hNr) hlN
      (hmesh.trans (Real.rpow_le_rpow_of_exponent_le hNg1 (by linarith))) hxN
      (fun k Z hZ => hJL i ω k Z hZ a b) k Z hZ
    exact ⟨h1, h2, h3⟩
  have hB1L : ∀ i a b ω k, ∀ Z ∈ G ((R.leg i).H0 ω) k,
      DifferentiableAt ℝ (fun Z' => (stateData' ((R.leg i).H0 ω) E γ (Z', gridTime g k)).Lap a b)
        Z ∧
      ‖fderiv ℝ (fun Z' => (stateData' ((R.leg i).H0 ω) E γ (Z', gridTime g (k + 1))).Lap a b) Z -
          fderiv ℝ (fun Z' => (stateData' ((R.leg i).H0 ω) E γ (Z', gridTime g k)).Lap a b) Z‖ ≤
        Ng ^ (AF - 13) * (gridTime g (k + 1) - gridTime g k) := by
    intro i a b ω k Z hZ
    obtain ⟨-, -, -, h4y, h5⟩ := hDG4 l n g γ Ng x (G ((R.leg i).H0 ω))
      (fun s Z'' => (stateData' ((R.leg i).H0 ω) E γ (Z'', s)).Lap a b) hγ hγ1
      ((le_trans (le_max_right _ _) (le_max_right _ _)).trans hNr) hlN
      (hmesh.trans (Real.rpow_le_rpow_of_exponent_le hNg1 (by linarith))) hxN
      (fun k Z hZ => hJL i ω k Z hZ a b) k Z hZ
    have hΔ0 : 0 ≤ gridTime g (k + 1) - gridTime g k :=
      sub_nonneg.2 (chain_time_mono g (Nat.le_succ k))
    refine ⟨(h5 Z (Metric.mem_closedBall_self le_rfl)).1.differentiableAt (by norm_num), ?_⟩
    refine (legStop_opNorm_le _).trans ?_
    have hsum : ∑ y : Site l, |(fderiv ℝ (fun Z' => (stateData' ((R.leg i).H0 ω) E γ
        (Z', gridTime g (k + 1))).Lap a b) Z - fderiv ℝ (fun Z' => (stateData' ((R.leg i).H0 ω)
          E γ (Z', gridTime g k)).Lap a b) Z) (Pi.single y 1)| ≤
        ∑ _y : Site l, Ng ^ (AF - 14) * (gridTime g (k + 1) - gridTime g k) :=
      Finset.sum_le_sum fun y _ => by
        rw [sub_apply]
        exact h4y y
    refine hsum.trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    have e : Ng ^ (AF - 13) = Ng * Ng ^ (AF - 14) := by
      rw [show AF - 13 = 1 + (AF - 14) by ring, Real.rpow_add hN0', Real.rpow_one]
    rw [e, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlN (by positivity)) hΔ0
  have hdomL : ∀ i ω k, ∀ Z ∈ G ((R.leg i).H0 ω) k,
      (Z, gridTime g k) ∈ rootDomain' ((R.leg i).H0 ω) E γ := fun _ _ _ _ hZ => hZ.1
  have hGm : ∀ k, MeasurableSet {p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      (Site l → ℝ) | p.2 ∈ G p.1.val k} := fun k =>
    stopRun_guard_measurable E γ hγ gp.q gp.J gp.Ac gp.KV gp.K40 ((l : ℝ) ^ 2) 40 g k
  -- the leg in force at step `j` and the index of step `j` in that leg
  obtain ⟨ii, hii⟩ : ∃ f : ℕ → ℕ, ∀ j, f j = R.legIdx (R.ret 0 + j) := ⟨_, fun _ => rfl⟩
  have hrl : ∀ j, R.ret (ii j) ≤ R.ret 0 + j := fun j => by
    rw [hii]
    exact legStop_ret_legIdx R hret (by omega)
  obtain ⟨jr, hjr⟩ : ∃ f : ℕ → ℕ, ∀ j, R.ret (ii j) + f j = R.ret 0 + j :=
    ⟨fun j => R.ret 0 + j - R.ret (ii j), fun j => by have := hrl j; dsimp only; omega⟩
  have hTdat : ∀ ω j, (R.legTrack Gr ω).dat j = Spatial.SpatialData.ofResp
      (Spatial.famDat E γ g G x (R.ret (ii j)) (R.leg (ii j)).z₀ (R.leg (ii j)).H0 ω (jr j)) := by
    intro ω j
    change Spatial.SpatialData.ofResp (R.datAt ω (R.legIdx (R.ret 0 + j)) (R.ret 0 + j)) = _
    rw [← hii, legStop_datAt R hR hgp, ← hjr j, Nat.add_sub_cancel_left]
  have hTpre : ∀ ω j, (R.legTrack Gr ω).pre (j + 1) = Spatial.SpatialData.ofResp
      (Spatial.famDat E γ g G x (R.ret (ii j)) (R.leg (ii j)).z₀ (R.leg (ii j)).H0 ω
        (jr j + 1)) := by
    intro ω j
    change Spatial.SpatialData.ofResp (R.datAt ω (R.legIdx (R.ret 0 + (j + 1) - 1))
      (R.ret 0 + (j + 1))) = _
    rw [show R.ret 0 + (j + 1) - 1 = R.ret 0 + j by omega, ← hii, legStop_datAt R hR hgp,
      show R.ret 0 + (j + 1) - R.ret (ii j) = jr j + 1 by have := hjr j; omega]
  -- the stopped track: its data below `τ` are those of the track, and at `τ` the incoming trace
  have hTdat' : ∀ ω j, j < τ ω → (trackStopAt (R.legTrack Gr ω) (τ ω)).dat j =
      Spatial.SpatialData.ofResp (Spatial.famDat E γ g G x (R.ret (ii j)) (R.leg (ii j)).z₀
        (R.leg (ii j)).H0 ω (jr j)) := fun ω j hj => by
    rw [legStopAt_dat_of_ne _ (show j ≠ τ ω by omega)]
    exact hTdat ω j
  have hτeq : ∀ j, MeasurableSet[gridPast (R.ret 0 + j)] {ω | τ ω = j} := by
    intro j
    rcases j with _ | j
    · convert hτ 0 using 1
      ext ω
      simp only [Set.mem_ofPred_eq]
      omega
    · have e : {ω | τ ω = j + 1} = {ω | τ ω ≤ j + 1} \ {ω | τ ω ≤ j} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_sdiff]
        omega
      rw [e]
      exact (hτ (j + 1)).diff (gridPast_mono (by omega) _ (hτ j))
  have hdatS : ∀ j (f : Spatial.SpatialData l → ℝ),
      Measurable[gridPast (R.ret 0 + j)] (fun ω => f ((R.legTrack Gr ω).dat j)) →
      Measurable[gridPast (R.ret 0 + j)] (fun ω => f ((R.legTrack Gr ω).pre j)) →
      Measurable[gridPast (R.ret 0 + j)]
        (fun ω => f ((trackStopAt (R.legTrack Gr ω) (τ ω)).dat j)) := by
    intro j f hd hp
    have e : (fun ω => f ((trackStopAt (R.legTrack Gr ω) (τ ω)).dat j)) = fun ω =>
        if τ ω = j then f ((R.legTrack Gr ω).pre j) else f ((R.legTrack Gr ω).dat j) := by
      funext ω
      split_ifs with h
      · rw [← h, legStopAt_dat_self]
      · rw [legStopAt_dat_of_ne _ (Ne.symm h)]
    rw [e]
    exact Measurable.ite (hτeq j) hp hd
  -- the step of the leg in force is active before `τ`
  have hactL : ∀ ω j, j < τ ω → frozenActive g γ (G ((R.leg (ii j)).H0 ω)) x (R.ret (ii j))
      (R.leg (ii j)).z₀ (jr j) ω ∧ R.ret (ii j) + jr j < n := by
    intro ω j hj
    have hjn : R.ret 0 + j < n := by have := hτn ω; omega
    obtain ⟨h1, h2⟩ := leg_actAt_active R gp hR (hgp 0) ω j (hal ω j hj) hjn
    rw [← hii j, show R.ret 0 + j - R.ret (ii j) = jr j by have := hjr j; omega] at h1 h2
    exact ⟨h1, h2⟩
  have hddL := fun j => Spatial.stoppedRunSteps_dd_props P hγ hN0'.le hx1 (hsymL (ii j))
    (hH0L (ii j)) (hzL (ii j)) hGm (hdomL (ii j)) (hcapL (ii j)) (hB1L (ii j)) (jr j)
  have hBRm := fun j => Spatial.stoppedRunSteps_BR_meas (x := x) hγ (hsymL (ii j))
    (hH0L (ii j)) (hzL (ii j)) hGm (hdomL (ii j)) (jr j)
  have key := hrest l n Ωs P g γ (1 / γ) x Ng (Cv * γ) (Cs * Real.sqrt (gp.J * γ)) (Cr * γ) Λ
    (R.ret 0) (fun ω => trackStopAt (R.legTrack Gr ω) (τ ω)) τ lam
    (fun j ω => Spatial.stoppedRunSteps_R E γ g G x (R.ret (ii j)) (R.leg (ii j)).z₀
      (R.leg (ii j)).H0 (jr j) ω)
    (fun j ω => Spatial.stoppedRunSteps_dd E γ g G x (R.ret (ii j)) (R.leg (ii j)).z₀
      (R.leg (ii j)).H0 (hsymL (ii j)) (jr j) ω)
    (fun j ω => Spatial.stoppedRunSteps_ee E γ g G x (R.ret (ii j)) (R.leg (ii j)).z₀
      (R.leg (ii j)).H0 (hsymL (ii j)) (jr j) ω)
    (fun j y ω => Spatial.stoppedRunSteps_B E γ g G x (R.ret (ii j)) (R.leg (ii j)).z₀
      (R.leg (ii j)).H0 (jr j) y ω)
    (fun j => Spatial.stoppedRunSteps_ddc g γ x ((l : ℝ) ^ 2) Ng (AF - 13) (R.ret 0) j) A
    hγ hγ1 rfl ((le_trans (le_max_left _ _) (le_max_left _ _)).trans hNr) hlN
    (hmesh.trans (Real.rpow_le_rpow_of_exponent_le hNg1 (by linarith))) hx1
    (by
      have h1 : 1 / Ng ≤ γ := by
        rw [div_le_iff₀ hN0']
        rw [div_le_iff₀ hγ] at hγV
        nlinarith
      rw [inv_eq_one_div]
      nlinarith)
    (by positivity) (by positivity) hΛ0 hΛΛ hspan (fun _ _ => rfl)
    (fun _ _ => Eq.trans (b := (Finset.range R.J).image fun i => R.ret (i + 1) - R.ret 0) rfl rfl)
    (fun ω => legStopAt_consistent
      (R.legTrack_consistent Gr gp aH Ng _ AF D hR (hH 0) (by linarith) ω).1 _)
    (fun j a => hdatS j (fun d => d.c a)
      (legStop_datAt_meas R hR hH (by rw [← hii]; exact hrl j) a a).1
      (legStop_datAt_meas R hR hH (legStop_ret_legIdx_pred R hret j) a a).1)
    (fun j a b => hdatS j (fun d => d.D a b)
      (legStop_datAt_meas R hR hH (by rw [← hii]; exact hrl j) a b).2
      (legStop_datAt_meas R hR hH (legStop_ret_legIdx_pred R hret j) a b).2)
    (fun j a => (legStop_datAt_meas R hR hH (legStop_ret_legIdx_pred R hret j) a a).1)
    (fun j a b => (legStop_datAt_meas R hR hH (legStop_ret_legIdx_pred R hret j) a b).2)
    (fun j a b => by
      have h := (hBRm j).2.1 a b
      rw [hjr j] at h
      exact h)
    (fun j y a b => by
      have h := (hBRm j).1 y a b
      rw [hjr j] at h
      exact h)
    hlam hτ hτn hAm hbasic (fun ω hω => ⟨η, hη0, Or.inl hηη, hdrift ω hω⟩) hrets
    (fun ω _ j hj => by
      obtain ⟨hact, -⟩ := hactL ω j hj
      refine ⟨legStop_stepDecomp (hsymL (ii j)) _ ω (hjr j).symm (hTdat' ω j hj) (hTpre ω j)
        (by
          change gridTime g (R.ret 0 + j) = _
          rw [hjr j])
        (by
          change gridTime g (R.ret 0 + (j + 1)) = _
          congr 1
          have := hjr j
          omega), ?_⟩
      exact hBd l n Ωs g E γ x (R.ret 0) (R.ret (ii j)) j (jr j) (R.leg (ii j)).z₀
        (R.leg (ii j)).H0 (trackStopAt (R.legTrack Gr ω) (τ ω)) ω (hjr j).symm (hsymL _ ω) hγ
        hm₀ hact (fun a b => (hB1L (ii j) a b ω _ _ hact.2).1) (hTdat' ω j hj) rfl rfl)
    (fun j ω => (hddL j).1 ω)
    (fun j a b => by
      have h := (hddL j).2.1 a b
      rw [hjr j] at h
      exact h)
    (fun j a b => by
      have h := (hddL j).2.2.1 a b
      rw [hjr j] at h
      exact h)
    (fun j ω => by
      have h := (hddL j).2.2.2 ω
      unfold Spatial.stoppedRunSteps_ddc at h ⊢
      rw [hjr j] at h
      exact h)
    (by
      have h := Spatial.stoppedRunSteps_budget_dd hN16 hl1 hlN hx1 hxN hK1 hμ n
        (fun j => g.stepVarN γ (R.ret 0 + j))
        (fun j => gridTime g (R.ret 0 + j + 1) - gridTime g (R.ret 0 + j))
        (fun j => (Spatial.empiricalStep_stepVar_le g hγ.le (R.ret 0 + j)).1)
        (fun j => hvΔ (R.ret 0 + j)) (fun j => hΔμ (R.ret 0 + j))
        ((Spatial.stoppedRunSteps_sumΔ g (R.ret 0) n).trans hspanN)
      have e : Ng ^ (-24 : ℝ) = 1 / Ng ^ 24 := by
        rw [Real.rpow_neg hN0'.le, one_div]
        norm_cast
      rw [e]
      exact h)
    (fun ω hω => by
      have hτn' : τ ω ≤ n := le_trans (Nat.le_add_left _ _) (hτn ω)
      have he : Real.exp (-x ^ 2 / 2) *
          (2 * n * (Fintype.card (Site l) : ℝ) * Ng ^ 19 * Ng ^ (AF - 13)) ≤ 1 := by
        rcases Nat.eq_zero_or_pos n with hn | hn
        · subst hn
          simp
        · exact Spatial.stoppedRunSteps_tail hn Fintype.card_pos hNg1 (by linarith)
            (by rw [show AF - 13 + 17 = AF + 4 by ring]; exact htr4)
      have h := Spatial.stoppedRunSteps_budget_ee hN16 (by rw [hcard]; exact hl1)
        (by rw [hcard]; exact hlN) hx1 hxN hK1 hμ hτn' he
        (fun j => g.stepVarN γ (R.ret 0 + j))
        (fun j => gridTime g (R.ret 0 + j + 1) - gridTime g (R.ret 0 + j))
        (fun j => (Spatial.empiricalStep_stepVar_le g hγ.le (R.ret 0 + j)).1)
        (fun j => hvΔ (R.ret 0 + j)) (fun j => hΔμ (R.ret 0 + j))
        ((Spatial.stoppedRunSteps_sumv g hγ.le (R.ret 0) (τ ω)).trans hγ1)
        ((Spatial.stoppedRunSteps_sumΔ g (R.ret 0) (τ ω)).trans hspanN)
      have e : Ng ^ (-14 : ℝ) = 1 / Ng ^ 14 := by
        rw [Real.rpow_neg hN0'.le, one_div]
        norm_cast
      rw [e]
      refine le_trans (Finset.sum_le_sum fun j hj => ?_) h
      have hj' : j < τ ω := Finset.mem_range.1 hj
      obtain ⟨hact, hkn⟩ := hactL ω j hj'
      have hent := fun a b => Spatial.stoppedRunSteps_ee_le hγ hγ1 hN0'.le hx1 (hsymL (ii j))
        (hdomL (ii j)) (hcapL (ii j)) (hB1L (ii j)) hact hkn ((hΔμ _).trans hμ1) a b
      simp only [hjr j] at hent
      calc ∑ a, ∑ b, |Spatial.stoppedRunSteps_ee E γ g G x (R.ret (ii j)) (R.leg (ii j)).z₀
            (R.leg (ii j)).H0 (hsymL (ii j)) (jr j) ω a b| ≤
            ∑ _a : Site l, ∑ _b : Site l,
              (Ng ^ (AF - 13) * taylorErr (Fintype.card (Site l)) (g.stepVarN γ (R.ret 0 + j)) x +
                ((Fintype.card (Site l) : ℝ) + 2) * Ng ^ (AF - 13) *
                  (gridTime g (R.ret 0 + j + 1) - gridTime g (R.ret 0 + j)) ^ 2) :=
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hent a b
        _ = _ := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring)
    (fun ω _ j hj a => by
      have hZ := (hactL ω j hj).1.2
      rw [hTdat' ω j hj]
      exact Spatial.stoppedRunSteps_mass_ge hγ hZ.1 hZ.2.1 hZ.2.2 hlN a)
  unfold CondFail at key ⊢
  refine le_trans (measure_mono (Set.inter_subset_inter_right _ ?_)) key
  intro ω hω
  obtain ⟨t, ht0, htτ, w, z, hw, hz, hlt⟩ := hω
  refine ⟨t, ht0, htτ, w, z, hw, hz, lt_of_le_of_lt ?_ hlt⟩
  have hL : 0 ≤ 1 + Real.log ((l : ℝ) ^ 2) := by
    have := Real.log_nonneg hl1
    linarith
  set Lg := 1 + Real.log ((l : ℝ) ^ 2) with hLg
  have hS : 0 ≤ Real.sqrt ((trackStopAt (R.legTrack Gr ω) (τ ω)).action t w *
      (trackStopAt (R.legTrack Gr ω) (τ ω)).action t z) := Real.sqrt_nonneg _
  refine mul_le_mul_of_nonneg_right ?_ hS
  have e1 : Real.sqrt (Cv * γ * Lg) = Real.sqrt Cv * Real.sqrt (Lg * γ) := by
    rw [← Real.sqrt_mul (by linarith)]
    ring_nf
  have e2 : Cs * Real.sqrt (gp.J * γ) * Real.sqrt Lg =
      Cs * Real.sqrt gp.J * Real.sqrt (Lg * γ) := by
    rw [Real.sqrt_mul (by linarith), Real.sqrt_mul hL]
    ring
  have hq0' : 0 ≤ Real.sqrt (Lg * γ) := Real.sqrt_nonneg _
  have hq1' : 0 ≤ Lg * γ := mul_nonneg hL hγ.le
  have hsC : 0 ≤ Real.sqrt Cv := Real.sqrt_nonneg _
  have hsJ : 0 ≤ Real.sqrt gp.J := Real.sqrt_nonneg _
  have hin : Real.sqrt Cv * Real.sqrt (Lg * γ) + Cs * Real.sqrt gp.J * Real.sqrt (Lg * γ) +
      Cr * γ * Lg ≤ (Real.sqrt Cv + Cs * Real.sqrt gp.J + Cr) * (Real.sqrt (Lg * γ) + Lg * γ) := by
    nlinarith [mul_nonneg hsC hq1', mul_nonneg (mul_nonneg hCs.le hsJ) hq1',
      mul_nonneg hCr hq0']
  have hpV : pVol l * γ = Lg * γ := rfl
  rw [hpV]
  calc CD * (Real.sqrt (Cv * γ * Lg) + Cs * Real.sqrt (gp.J * γ) * Real.sqrt Lg +
        Cr * γ * Lg) =
        CD * (Real.sqrt Cv * Real.sqrt (Lg * γ) + Cs * Real.sqrt gp.J * Real.sqrt (Lg * γ) +
          Cr * γ * Lg) := by rw [e1, e2]
    _ ≤ CD * ((Real.sqrt Cv + Cs * Real.sqrt gp.J + Cr) * (Real.sqrt (Lg * γ) + Lg * γ)) :=
        mul_le_mul_of_nonneg_left hin hCD.le
    _ = _ := by ring

/-- (6.3) with (6.14) across returns with a predictable guard and a stop at the incoming
trace (§6.2.1 [sc-B3-1], §10.3.2 [sc-B22-2]). The basic data, (6.1) and the returns (6.2) are
asked only of the stopped track, whose data on the step at the
stopping node is its incoming trace, so no jump executed at the stopping node is read. -/
theorem legs_stoppedCompare'' (gp : GuardPar) (hgp : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac)
    (aH κm κp mlo mhi bin Bin J0 J60 d₀ D : ℝ) (hκ : 0 < κm ∧ κm ≤ 1 / 4 ∧ 4 ≤ κp)
    (hm : 0 < mlo ∧ mlo ≤ mhi) (hb : 0 < bin ∧ bin ≤ Bin) (hd₀ : 0 < d₀) (hD : 0 < D) :
    ∃ η₀ Λ₀ CM m₀ : ℝ, 0 < η₀ ∧ 0 < Λ₀ ∧ 0 < CM ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (R : LegRun l n Ωs)
      (Ng η Λ : ℝ) (Gr : ℕ → Spatial.CellGrid l) (lam : ℕ → GridSpace (Site l) n Ωs → ℝ)
      (τ : GridSpace (Site l) n Ωs → ℕ) (A : Set (GridSpace (Site l) n Ωs)),
      R.OK → (∀ i, RunHyps (R.leg i) gp aH Ng N0 AF D) → m₀ ≤ 1 / (R.leg 0).γ →
      0 ≤ η → η ≤ η₀ → 0 ≤ Λ → Λ ≤ Λ₀ →
      (∀ j, MeasurableSet[gridPast (R.ret 0 + j)] {ω | τ ω ≤ j}) → (∀ ω, R.ret 0 + τ ω ≤ n) →
      (∀ ω, R.ret 0 + τ ω ≤ R.ret (R.J + 1)) →
      (∀ ω j, j < τ ω → R.ActAt ω j) →
      (∀ j, Measurable[gridPast (R.ret 0 + j)] (lam j)) →
      MeasurableSet[gridPast (R.ret 0)] A →
      (∀ ω ∈ A, (trackStopAt (R.legTrack Gr ω) (τ ω)).BasicHyp
        (1 / (R.leg 0).γ) κm κp mlo mhi bin Bin J0 J60 (τ ω)) →
      (∀ ω ∈ A, (trackStopAt (R.legTrack Gr ω) (τ ω)).MassDrift η (τ ω)) →
      (∀ ω ∈ A, (trackStopAt (R.legTrack Gr ω) (τ ω)).Returns
        (1 / (R.leg 0).γ) κm κp d₀ Λ (fun j => lam j ω) (τ ω)) →
      CondFail l (gridMeasure P) A {ω | ¬ (R.legTrack Gr ω).CompareHyp
        (CM * (Real.sqrt (pVol l * (R.leg 0).γ) + pVol l * (R.leg 0).γ + Λ)) (τ ω)} D := by
  obtain ⟨η₁, Λ₁, CM₁, m₀, hη₁, hΛ₁, hCM₁, AF0, hM⟩ :=
    legStopAt_mart gp hgp aH κm κp mlo mhi bin Bin J0 J60 d₀ D hκ hm hb hd₀ hD
  obtain ⟨Cj, η₂, Λ₂, hCj, hη₂, hΛ₂, hJP⟩ :=
    Spatial.spatial_jumpPair_le κm κp mlo mhi bin Bin J0 J60 d₀ hκ hm hb hd₀
  refine ⟨min η₁ η₂, min Λ₁ Λ₂, CM₁ + Cj, m₀, lt_min hη₁ hη₂, lt_min hΛ₁ hΛ₂, by positivity,
    max AF0 0, fun AF hAF => ?_⟩
  obtain ⟨N0, hN⟩ := hM AF (le_trans (le_max_left _ _) hAF)
  refine ⟨N0, ?_⟩
  intro l _ n Ωs _ P _ R Ng η Λ Gr lam τ A hR hH hm₀ hη0 hηη hΛ0 hΛΛ hτ hτn hτJ hal hlam hAm
    hbasic hdrift hrets
  have key := hN l n Ωs P R Ng η Λ Gr lam τ A hR hH hm₀ hη0 (hηη.trans (min_le_left _ _)) hΛ0
    (hΛΛ.trans (min_le_left _ _)) hτ hτn hτJ hal hlam hAm hbasic hdrift hrets
  unfold CondFail at key ⊢
  refine le_trans (measure_mono ?_) key
  rintro ω ⟨hωA, hbad⟩
  refine ⟨hωA, ?_⟩
  simp only [Spatial.Track.CompareHyp, not_forall, exists_prop] at hbad
  obtain ⟨t, ht0, htτ, w, z, hw, hz, hnot⟩ := hbad
  have hw' := (legStopAt_admissible (R.legTrack Gr ω) htτ w).2 hw
  have hz' := (legStopAt_admissible (R.legTrack Gr ω) htτ z).2 hz
  refine ⟨t, ht0, htτ, w, z, hw', hz', ?_⟩
  rw [legStopAt_action _ ht0 htτ, legStopAt_action _ ht0 htτ, legStopAt_gridMart _ htτ]
  by_contra hle
  rw [not_lt] at hle
  apply hnot
  have hγ : 0 < (R.leg 0).γ := (hH 0).2.2.2.2.1.1
  have hAF0 : 0 ≤ AF := le_trans (le_max_right _ _) hAF
  obtain ⟨hcons, hstep⟩ := R.legTrack_consistent Gr gp aH Ng N0 AF D hR (hH 0) hAF0 ω
  have hτn' := hτn ω
  have hsmono : (trackStopAt (R.legTrack Gr ω) (τ ω)).s t ≤
      (trackStopAt (R.legTrack Gr ω) (τ ω)).s (τ ω) :=
    chain_time_mono _ (by omega)
  obtain ⟨hRt, hsum⟩ := legStop_returns_mono (hrets ω hωA) htτ
  have hJ := hJP l (trackStopAt (R.legTrack Gr ω) (τ ω)) (1 / (R.leg 0).γ) η Λ
    (fun j => lam j ω) t (legStopAt_consistent hcons _) ht0
    (fun j hj => (hstep j (by omega)).1) (fun j hj => (hstep j (by omega)).2)
    (legStop_basic_mono (hbasic ω hωA) htτ (by positivity) hsmono) hη0
    (Or.inl (hηη.trans (min_le_right _ _))) (legStop_drift_mono (hdrift ω hωA) htτ) hΛ0
    (hΛΛ.trans (min_le_right _ _)) hRt w z hw' hz'
  rw [legStopAt_jumpPair _ htτ, legStopAt_action _ ht0 htτ, legStopAt_action _ ht0 htτ] at hJ
  have hS : 0 ≤ Real.sqrt ((R.legTrack Gr ω).action t w * (R.legTrack Gr ω).action t z) :=
    Real.sqrt_nonneg _
  have hp : 0 ≤ Real.sqrt (pVol l * (R.leg 0).γ) + pVol l * (R.leg 0).γ := by
    have hl1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
      nlinarith
    have : 0 ≤ pVol l := by
      unfold pVol
      have := Real.log_nonneg hl1
      linarith
    positivity
  set S := Real.sqrt ((R.legTrack Gr ω).action t w * (R.legTrack Gr ω).action t z) with hSdef
  set X := Real.sqrt (pVol l * (R.leg 0).γ) + pVol l * (R.leg 0).γ with hX
  have hJ' : |(R.legTrack Gr ω).jumpPair t w z| ≤ Cj * Λ * S :=
    hJ.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hCj.le) hS)
  have e : (CM₁ + Cj) * (Real.sqrt (pVol l * (R.leg 0).γ) + pVol l * (R.leg 0).γ + Λ) * S =
      CM₁ * X * S + Cj * Λ * S + (CM₁ * Λ * S + Cj * X * S) := by
    rw [hX]
    ring
  have h1 : 0 ≤ CM₁ * Λ * S + Cj * X * S := by positivity
  rw [e]
  calc |(R.legTrack Gr ω).gridMart t w z + (R.legTrack Gr ω).jumpPair t w z| ≤
        |(R.legTrack Gr ω).gridMart t w z| + |(R.legTrack Gr ω).jumpPair t w z| :=
        abs_add_le _ _
    _ ≤ CM₁ * X * S + Cj * Λ * S := add_le_add hle hJ'
    _ ≤ _ := by linarith

end Anderson2D.Unif
