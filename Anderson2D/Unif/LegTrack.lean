module

public import Anderson2D.Unif.Returns
public import Anderson2D.Unif.LegWeights
public import Anderson2D.Unif.Envelope
public import Anderson2D.Flow.Continuation9
public import Anderson2D.Flow.LowMoments
public import Anderson2D.Flow.HighImprove
public import Anderson2D.Spatial.Stopped
public import Anderson2D.Spatial.StoppedRun
public import Anderson2D.Spatial.EmpiricalRun
public import Anderson2D.Spatial.Endpoint
public import Anderson2D.Spatial.FormEquiv
public import Anderson2D.Spatial.FarCut
public import Anderson2D.Return.AfterJump
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The track of the legs across returns

The leg in force at a node, the node track of the legs from the original entrance, and the gap
line, the mass drift and the stopped comparison across returns.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Lists
open Anderson2D.Probe

noncomputable section

namespace Anderson2D.Unif

section Track

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The leg in force at the absolute node `k` (§10.3.2 [sc-B22-2]): the least `i` with
`k < ret(i+1)`, capped at the last leg `J`. -/
def LegRun.legIdx (R : LegRun l n Ωs) (k : ℕ) : ℕ := min (returns_idx R.ret k) R.J

/-- `Q` of (6.23) at the state of leg `i` at the absolute node `j`. -/
def LegRun.legQ (R : LegRun l n Ωs) (ω : GridSpace (Site l) n Ωs) (i j : ℕ) :
    Matrix (Site l) (Site l) ℂ :=
  analyticQ (R.datAt ω i j).G (R.datAt ω i j).β

/-- The node track of the legs from `ret 0` (§6.2.1 [sc-B3-1], §10.3.2 [sc-B22-2]): node `j` is
the absolute node `ret 0 + j`; the step data is the leg in force (the outgoing leg at a return);
the incoming trace is the state, at that node, of the leg in force at the previous node; the
returns are `ret i − ret 0`, `1 ≤ i ≤ J`; `Gr` gives the grid of each jump map. -/
def LegRun.legTrack (R : LegRun l n Ωs) (Gr : ℕ → Spatial.CellGrid l)
    (ω : GridSpace (Site l) n Ωs) : Spatial.Track l where
  dat j := Spatial.SpatialData.ofResp (R.datAt ω (R.legIdx (R.ret 0 + j)) (R.ret 0 + j))
  pre j := Spatial.SpatialData.ofResp (R.datAt ω (R.legIdx (R.ret 0 + j - 1)) (R.ret 0 + j))
  s j := gridTime (R.leg 0).g (R.ret 0 + j)
  ret := (Finset.range R.J).image fun i => R.ret (i + 1) - R.ret 0
  grid := Gr

/-! ### The leg in force -/

/-- The leg in force at a node `k ≥ ret 0` starts at or before `k` and ends after `k`. -/
private theorem legTrack_idx_spec {ret : ℕ → ℕ} (hret : StrictMono ret) {k : ℕ}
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

/-- The leg in force at `k` is the leg `i` with `ret i ≤ k < ret (i + 1)`. -/
private theorem legTrack_idx_eq {ret : ℕ → ℕ} (hret : StrictMono ret) {i k : ℕ}
    (h1 : ret i ≤ k) (h2 : k < ret (i + 1)) : returns_idx ret k = i := by
  refine le_antisymm (Nat.sInf_le h2) ?_
  by_contra hlt
  rw [not_le] at hlt
  have hmem : k < ret (returns_idx ret k + 1) :=
    Nat.sInf_mem (s := {i | k < ret (i + 1)}) ⟨i, h2⟩
  have : ret (returns_idx ret k + 1) ≤ ret i := hret.monotone (by omega)
  omega

/-- The leg in force does not decrease along the nodes. -/
private theorem legTrack_idx_mono {ret : ℕ → ℕ} (hret : StrictMono ret) {k k' : ℕ}
    (hk : k ≤ k') : returns_idx ret k ≤ returns_idx ret k' := by
  have hne : ({i | k' < ret (i + 1)} : Set ℕ).Nonempty :=
    ⟨k', lt_of_lt_of_le (Nat.lt_succ_self k') (hret.id_le (k' + 1))⟩
  exact Nat.sInf_le (show k < ret (returns_idx ret k' + 1) from
    lt_of_le_of_lt hk (Nat.sInf_mem hne))

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The leg in force at a node `k ≥ ret 0` starts at or before `k`. -/
private theorem legTrack_ret_legIdx (R : LegRun l n Ωs) (hret : StrictMono R.ret) {k : ℕ}
    (h0 : R.ret 0 ≤ k) : R.ret (R.legIdx k) ≤ k :=
  (hret.monotone (show min (returns_idx R.ret k) R.J ≤ returns_idx R.ret k from
    min_le_left _ _)).trans (legTrack_idx_spec hret h0).1

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- Before the end node of the last leg the leg in force is not capped: it is the leg `i` with
`ret i ≤ k < ret (i + 1)`. -/
private theorem legTrack_legIdx_spec (R : LegRun l n Ωs) (hret : StrictMono R.ret) {k : ℕ}
    (h0 : R.ret 0 ≤ k) (hJ : k < R.ret (R.J + 1)) :
    R.legIdx k = returns_idx R.ret k ∧ R.ret (R.legIdx k) ≤ k ∧
      k < R.ret (R.legIdx k + 1) := by
  have hle : returns_idx R.ret k ≤ R.J := Nat.sInf_le hJ
  have he : R.legIdx k = returns_idx R.ret k := min_eq_left hle
  rw [he]
  exact ⟨rfl, legTrack_idx_spec hret h0⟩

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- A leg below the last one is the leg in force at `k` only if `k` lies before its end node. -/
private theorem legTrack_legIdx_lt (R : LegRun l n Ωs) (hret : StrictMono R.ret) {k : ℕ}
    (h0 : R.ret 0 ≤ k) (hJ : R.legIdx k < R.J) : k < R.ret (R.legIdx k + 1) := by
  have he : R.legIdx k = returns_idx R.ret k := by
    unfold LegRun.legIdx at hJ ⊢
    rcases le_total (returns_idx R.ret k) R.J with h | h
    · exact min_eq_left h
    · rw [min_eq_right h] at hJ
      omega
  rw [he]
  exact (legTrack_idx_spec hret h0).2

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- Off the track returns the leg in force at the previous node is the leg in force. -/
private theorem legTrack_legIdx_pred (R : LegRun l n Ωs) (hret : StrictMono R.ret) {j : ℕ}
    (hj : j ∉ (Finset.range R.J).image fun i => R.ret (i + 1) - R.ret 0) :
    R.legIdx (R.ret 0 + j - 1) = R.legIdx (R.ret 0 + j) := by
  unfold LegRun.legIdx
  have h01 : R.ret 0 < R.ret 1 := hret Nat.zero_lt_one
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · have h1 : returns_idx R.ret (R.ret 0 + 0 - 1) = 0 :=
      Nat.eq_zero_of_le_zero (Nat.sInf_le (show R.ret 0 + 0 - 1 < R.ret (0 + 1) by
        rw [zero_add]; omega))
    have h2 : returns_idx R.ret (R.ret 0 + 0) = 0 :=
      Nat.eq_zero_of_le_zero (Nat.sInf_le (show R.ret 0 + 0 < R.ret (0 + 1) by
        rw [zero_add]; omega))
    rw [h1, h2]
  · obtain ⟨ha1, ha2⟩ := legTrack_idx_spec hret (show R.ret 0 ≤ R.ret 0 + j - 1 by omega)
    rcases Nat.lt_or_ge (R.ret 0 + j) (R.ret (returns_idx R.ret (R.ret 0 + j - 1) + 1))
      with hlt | hge
    · rw [legTrack_idx_eq hret (show R.ret (returns_idx R.ret (R.ret 0 + j - 1)) ≤ R.ret 0 + j by
        omega) hlt]
    · have hka : R.ret 0 + j = R.ret (returns_idx R.ret (R.ret 0 + j - 1) + 1) := by omega
      have hb : returns_idx R.ret (R.ret 0 + j) = returns_idx R.ret (R.ret 0 + j - 1) + 1 :=
        legTrack_idx_eq hret (by omega) (lt_of_eq_of_lt hka (hret (Nat.lt_succ_self _)))
      rw [hb]
      rcases Nat.lt_or_ge (returns_idx R.ret (R.ret 0 + j - 1)) R.J with haJ | haJ
      · exact absurd (Finset.mem_image.2 ⟨_, Finset.mem_range.2 haJ, by omega⟩) hj
      · rw [min_eq_right haJ, min_eq_right (by omega)]

/-! ### The states of the legs -/

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- After the last node the frozen state keeps its value. -/
private theorem legTrack_frozen_late (g : GridNodes n) (γ : ℝ) (G : ℕ → Set (Site l → ℝ))
    (x : ℝ) (k₀ : ℕ) (z₀ : GridSpace (Site l) n Ωs → Site l → ℝ) (ω : GridSpace (Site l) n Ωs)
    {m m' : ℕ} (hm : n ≤ k₀ + m) (hmm : m ≤ m') :
    (frozenSeq g γ G x k₀ z₀ ω m').2 = (frozenSeq g γ G x k₀ z₀ ω m).2 := by
  induction m', hmm using Nat.le_induction with
  | base => rfl
  | succ m' hm' ih =>
    have hv : g.stepVarN γ (k₀ + m') = 0 := by
      unfold GridNodes.stepVarN
      split_ifs with h
      · omega
      · rfl
    have hd : drawAt ω (k₀ + m') = 0 := by
      unfold drawAt
      split_ifs with h
      · omega
      · rfl
    rw [← ih]
    simp only [frozenSeq]
    split_ifs <;> simp [hv, hd]

/-- Node times after the last node are the last node time. -/
private theorem legTrack_time_late (g : GridNodes n) {k : ℕ} (hk : n ≤ k) :
    gridTime g k = gridTime g n := by
  unfold gridTime
  congr 1
  exact Fin.ext (show min k n = min n n by omega)

/-- The node time at `min k n` is the node time at `k`. -/
private theorem legTrack_time_min (g : GridNodes n) (k : ℕ) :
    gridTime g (min k n) = gridTime g k := by
  unfold gridTime
  congr 1
  exact Fin.ext (show min (min k n) n = min k n by omega)

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The frozen state of a run is that of its guard family. -/
private theorem legTrack_run_st (r : Run l n Ωs) {gp : GuardPar} (hgp : r.gp = gp)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) :
    r.st ω j = Spatial.famSt r.g r.γ
      (Spatial.runFam r.E r.γ gp.q gp.J gp.Ac gp.KV gp.K40 r.g) r.x r.k₀ r.z₀ r.H0 ω j := by
  subst hgp
  rfl

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The state data of a run are those of its guard family. -/
private theorem legTrack_run_dat (r : Run l n Ωs) {gp : GuardPar} (hgp : r.gp = gp)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) :
    r.dat ω j = Spatial.famDat r.E r.γ r.g
      (Spatial.runFam r.E r.γ gp.q gp.J gp.Ac gp.KV gp.K40 r.g) r.x r.k₀ r.z₀ r.H0 ω j := by
  subst hgp
  rfl

/-- The state of leg `i` at the absolute node `k` is the state of the guard family of leg `i`
on the energy, clock, grid and truncation level of leg `0`. -/
private theorem legTrack_datAt (R : LegRun l n Ωs) {gp : GuardPar} (hR : R.OK)
    (hgp : ∀ i, (R.leg i).gp = gp) (ω : GridSpace (Site l) n Ωs) (i k : ℕ) :
    R.datAt ω i k = Spatial.famDat (R.leg 0).E (R.leg 0).γ (R.leg 0).g
      (Spatial.runFam (R.leg 0).E (R.leg 0).γ gp.q gp.J gp.Ac gp.KV gp.K40 (R.leg 0).g)
      (R.leg 0).x (R.ret i) (R.leg i).z₀ (R.leg i).H0 ω (k - R.ret i) := by
  unfold LegRun.datAt
  rw [legTrack_run_dat (R.leg i) (hgp i)]
  obtain ⟨-, hk, hc, -⟩ := hR
  obtain ⟨h1, h2, -, h4, h5⟩ := hc i
  rw [h1, h2, h4, h5, hk i]

/-- The frozen state of leg `i` is that of the guard family of leg `i` on the energy, clock, grid
and truncation level of leg `0`. -/
private theorem legTrack_leg_st (R : LegRun l n Ωs) {gp : GuardPar} (hR : R.OK)
    (hgp : ∀ i, (R.leg i).gp = gp) (ω : GridSpace (Site l) n Ωs) (i j : ℕ) :
    (R.leg i).st ω j = Spatial.famSt (R.leg 0).g (R.leg 0).γ
      (Spatial.runFam (R.leg 0).E (R.leg 0).γ gp.q gp.J gp.Ac gp.KV gp.K40 (R.leg 0).g)
      (R.leg 0).x (R.ret i) (R.leg i).z₀ (R.leg i).H0 ω j := by
  rw [legTrack_run_st (R.leg i) (hgp i)]
  obtain ⟨-, hk, hc, -⟩ := hR
  obtain ⟨h1, h2, -, h4, h5⟩ := hc i
  rw [h1, h2, h4, h5, hk i]

/-- After the last node the state of leg `i` is frozen. -/
private theorem legTrack_datAt_late (R : LegRun l n Ωs) (hR : R.OK)
    (ω : GridSpace (Site l) n Ωs) (i : ℕ) {k₁ k₂ : ℕ} (h0 : R.ret i ≤ k₁) (hn : n ≤ k₁)
    (h12 : k₁ ≤ k₂) : R.datAt ω i k₂ = R.datAt ω i k₁ := by
  have hk : (R.leg i).k₀ = R.ret i := hR.2.1 i
  unfold LegRun.datAt Run.dat Run.st Run.t
  rw [legTrack_frozen_late (R.leg i).g (R.leg i).γ ((R.leg i).guard ω) (R.leg i).x (R.leg i).k₀
      (R.leg i).z₀ ω (m := k₁ - R.ret i) (by rw [hk]; omega) (by omega),
    legTrack_time_late _ (show n ≤ (R.leg i).k₀ + (k₂ - R.ret i) by rw [hk]; omega),
    legTrack_time_late _ (show n ≤ (R.leg i).k₀ + (k₁ - R.ret i) by rw [hk]; omega)]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- Alive at a node, a run is alive at every earlier node. -/
private theorem legTrack_alive_mono (r : Run l n Ωs) (ω : GridSpace (Site l) n Ωs) {t t' : ℕ}
    (h : (r.st ω t').1 = true) (htt : t ≤ t') : (r.st ω t).1 = true := by
  rcases htt.lt_or_eq with hlt | rfl
  · exact (Spatial.empiricalStep_alive r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ ω t' h t hlt).1.1
  · exact h

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- Alive at a node after the start, a run starts inside its guard. -/
private theorem legTrack_alive_start (r : Run l n Ωs) (ω : GridSpace (Site l) n Ωs) {t : ℕ}
    (h : (r.st ω t).1 = true) (ht : 0 < t) : r.z₀ ω ∈ r.guard ω r.k₀ :=
  (Spatial.empiricalStep_alive r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ ω t h 0 ht).1.2

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- `Q` of (6.23) at the start node of leg `i` is a function of the base matrix and the start
point of leg `i`. -/
private theorem legTrack_legQ_start (R : LegRun l n Ωs) (ω : GridSpace (Site l) n Ωs) (i : ℕ) :
    R.legQ ω i (R.ret i) = analyticQ (stateG' ((R.leg i).H0 ω) (R.leg i).E (R.leg i).γ
      ((R.leg i).z₀ ω, gridTime (R.leg i).g ((R.leg i).k₀ + 0)))
      (remVar (R.leg i).γ (gridTime (R.leg i).g ((R.leg i).k₀ + 0))) := by
  unfold LegRun.legQ LegRun.datAt
  rw [Nat.sub_self]
  simp only [Run.dat, Run.st, Run.t, frozenSeq, stateData']

/-! ### Operator bounds and the union over legs -/

/-- Minkowski's inequality for the `ℓ²` norm over a finite set of sites. -/
private theorem legTrack_l2_triangle {ι : Type*} (s : Finset ι) (u v : ι → ℂ) :
    Real.sqrt (∑ a ∈ s, ‖u a + v a‖ ^ 2) ≤
      Real.sqrt (∑ a ∈ s, ‖u a‖ ^ 2) + Real.sqrt (∑ a ∈ s, ‖v a‖ ^ 2) := by
  have h := Real.Lp_add_le_of_nonneg (p := 2) s (f := fun a => ‖u a‖) (g := fun a => ‖v a‖)
    (by norm_num) (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)
  simp only [Real.rpow_two, Real.sqrt_eq_rpow] at h ⊢
  refine le_trans (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity) ?_
    (by norm_num)) h
  exact Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2

/-- An operator bound at a nonnegative bound holds at every larger bound. -/
private theorem legTrack_opNorm_mono {M : Matrix (Site l) (Site l) ℂ} {a b : ℝ}
    (h : OpNormLe M a) (ha : 0 ≤ a) (hab : a ≤ b) : OpNormLe M b := fun x =>
  (h x).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab 2)
    (Finset.sum_nonneg fun _ _ => by positivity))

/-- The triangle inequality for operator bounds. -/
private theorem legTrack_opNorm_add {M N : Matrix (Site l) (Site l) ℂ} {a b : ℝ}
    (hM : OpNormLe M a) (hN : OpNormLe N b) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    OpNormLe (M + N) (a + b) := by
  intro x
  have hS : 0 ≤ ∑ c, ‖x c‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  have h1 : Real.sqrt (∑ c, ‖(M *ᵥ x) c‖ ^ 2) ≤ a * Real.sqrt (∑ c, ‖x c‖ ^ 2) := by
    rw [← Real.sqrt_sq ha, ← Real.sqrt_mul (sq_nonneg a)]
    exact Real.sqrt_le_sqrt (hM x)
  have h2 : Real.sqrt (∑ c, ‖(N *ᵥ x) c‖ ^ 2) ≤ b * Real.sqrt (∑ c, ‖x c‖ ^ 2) := by
    rw [← Real.sqrt_sq hb, ← Real.sqrt_mul (sq_nonneg b)]
    exact Real.sqrt_le_sqrt (hN x)
  have h3 := legTrack_l2_triangle Finset.univ (M *ᵥ x) (N *ᵥ x)
  have h4 : Real.sqrt (∑ c, ‖((M + N) *ᵥ x) c‖ ^ 2) ≤ (a + b) * Real.sqrt (∑ c, ‖x c‖ ^ 2) := by
    rw [Matrix.add_mulVec]
    simp only [Pi.add_apply]
    linarith
  have h5 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h4 2
  rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity), mul_pow, Real.sq_sqrt hS] at h5

/-- The sets of matrices with a given operator bound are measurable. -/
private theorem legTrack_opNorm_meas (b : ℝ) :
    MeasurableSet {M : Matrix (Site l) (Site l) ℂ | OpNormLe M b} := by
  have e : {M : Matrix (Site l) (Site l) ℂ | OpNormLe M b} =
      ⋂ v : Site l → ℂ, {M | ∑ a, ‖(M *ᵥ v) a‖ ^ 2 ≤ b ^ 2 * ∑ a, ‖v a‖ ^ 2} := by
    ext M
    simp only [OpNormLe, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [e]
  refine IsClosed.measurableSet (isClosed_iInter fun v => isClosed_le ?_ continuous_const)
  simp only [Matrix.mulVec, dotProduct]
  fun_prop

omit [NeZero l] in
/-- The union over the `J + 1` legs: events of conditional probability `V^{−D−1}` each, inside
`A`, cover an event of conditional probability `V^{−D}` once `J + 1 ≤ V`. -/
private theorem legTrack_union {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A bad : Set Ω) (D : ℝ) (J : ℕ) (hJ : (J : ℝ) + 1 ≤ (l : ℝ) ^ 2) (S : ℕ → Set Ω)
    (hS : A ∩ bad ⊆ ⋃ i ∈ Finset.range (J + 1), S i)
    (hb : ∀ i ≤ J, μ (S i) ≤ ENNReal.ofReal (((l : ℝ) ^ 2) ^ (-(D + 1))) * μ A) :
    CondFail l μ A bad D := by
  unfold CondFail
  refine (measure_mono hS).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun i hi => hb i (by rw [Finset.mem_range] at hi; omega)).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
  gcongr ?_ * _
  have hV : 0 < (l : ℝ) ^ 2 := by
    have := (Nat.cast_nonneg J : (0 : ℝ) ≤ J)
    linarith
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [show -(D + 1) = -D - 1 by ring, Real.rpow_sub hV, Real.rpow_one]
  have hp : 0 ≤ ((l : ℝ) ^ 2) ^ (-D) := Real.rpow_nonneg hV.le _
  have e : ((J + 1 : ℕ) : ℝ) * (((l : ℝ) ^ 2) ^ (-D) / (l : ℝ) ^ 2) =
      ((l : ℝ) ^ 2) ^ (-D) * (((J : ℝ) + 1) / (l : ℝ) ^ 2) := by
    push_cast
    ring
  rw [e]
  calc ((l : ℝ) ^ 2) ^ (-D) * (((J : ℝ) + 1) / (l : ℝ) ^ 2) ≤ ((l : ℝ) ^ 2) ^ (-D) * 1 :=
        mul_le_mul_of_nonneg_left ((div_le_one hV).2 hJ) hp
    _ = ((l : ℝ) ^ 2) ^ (-D) := mul_one _

/-! ### Consistency -/

/-- The track of the legs is consistent (the incoming trace is the step data off the returns),
with strictly increasing node times and steps of length at most one before node `n`. -/
theorem LegRun.legTrack_consistent (R : LegRun l n Ωs) (Gr : ℕ → Spatial.CellGrid l)
    (gp : GuardPar) (aH Ng N0 AF D : ℝ) (hR : R.OK) (hH : RunHyps (R.leg 0) gp aH Ng N0 AF D)
    (hAF : 0 ≤ AF)
    (ω : GridSpace (Site l) n Ωs) :
    (R.legTrack Gr ω).Consistent ∧ ∀ j, R.ret 0 + j < n →
      (R.legTrack Gr ω).s j < (R.legTrack Gr ω).s (j + 1) ∧
        (R.legTrack Gr ω).s (j + 1) - (R.legTrack Gr ω).s j ≤ 1 := by
  have hret : StrictMono R.ret := hR.1
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · change Spatial.SpatialData.ofResp (R.datAt ω (R.legIdx (R.ret 0 + j - 1)) (R.ret 0 + j)) =
      Spatial.SpatialData.ofResp (R.datAt ω (R.legIdx (R.ret 0 + j)) (R.ret 0 + j))
    rw [legTrack_legIdx_pred R hret hj]
  · obtain ⟨-, -, -, -, hsz, -, -⟩ := hH
    obtain ⟨hNg1, -, -⟩ := i9_probeSizes hsz
    have hmesh : (R.leg 0).g.mesh ≤ Ng ^ (-(2 * AF + 36)) := hsz.2.2.2.2.2.1
    change gridTime (R.leg 0).g (R.ret 0 + j) < gridTime (R.leg 0).g (R.ret 0 + (j + 1)) ∧
      gridTime (R.leg 0).g (R.ret 0 + (j + 1)) - gridTime (R.leg 0).g (R.ret 0 + j) ≤ 1
    refine ⟨?_, ?_⟩
    · unfold gridTime
      exact (R.leg 0).g.strictMono (Fin.mk_lt_mk.2 (by omega))
    · have h1 := Spatial.empiricalStep_step_le_mesh (R.leg 0).g (R.ret 0 + j)
      have h2 : Ng ^ (-(2 * AF + 36)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hNg1 (by linarith)
      rw [← add_assoc]
      linarith

end Track

/-! ### Monotonicity in the end node and the steps of the legs -/

section Steps

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The return errors of (6.2) are nonnegative. -/
private theorem legTrack_lam_nonneg {G : Spatial.CellGrid l} {dm dp : Spatial.SpatialData l}
    {lam : ℝ} (h : G.ReturnHyp dm dp lam) : 0 ≤ lam :=
  (Real.sqrt_nonneg _).trans (h.1 (G.cell 0))

/-- The basic data up to node `k` hold up to every earlier node. -/
private theorem legTrack_basic_mono {T : Spatial.Track l} {m κm κp mlo mhi bin Bin J0 J60 : ℝ}
    {t k : ℕ} (h : T.BasicHyp m κm κp mlo mhi bin Bin J0 J60 k) (htk : t ≤ k) (hm : 0 ≤ m)
    (hs : T.s t ≤ T.s k) : T.BasicHyp m κm κp mlo mhi bin Bin J0 J60 t := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun j hj => h1 j (hj.trans htk), fun j hj => h2 j (hj.trans htk), h3, ?_, h5⟩
  refine le_trans ?_ h4
  unfold Spatial.ellAt
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hm

/-- (6.1) up to node `k` holds up to every earlier node. -/
private theorem legTrack_drift_mono {T : Spatial.Track l} {η : ℝ} {t k : ℕ}
    (h : T.MassDrift η k) (htk : t ≤ k) : T.MassDrift η t :=
  fun v u hvu hut hno a => h v u hvu (hut.trans htk) hno a

/-- The returns reached by node `k` give the returns reached by every earlier node `t`, and the
errors of the returns before `t` add up to at most `Λ`. -/
private theorem legTrack_returns_mono {T : Spatial.Track l} {m κm κp d₀ Λ : ℝ} {lam : ℕ → ℝ}
    {t k : ℕ} (h : T.Returns m κm κp d₀ Λ lam k) (htk : t ≤ k) :
    T.Returns m κm κp d₀ Λ lam t ∧
      ∑ j ∈ T.ret.filter (fun j => 0 < j ∧ j < t), lam j ≤ Λ := by
  obtain ⟨h1, h2, h3⟩ := h
  have hle : ∀ s : Finset ℕ, s ⊆ T.ret.filter (fun j => 0 < j ∧ j ≤ k) →
      ∑ j ∈ s, lam j ≤ Λ := fun s hs =>
    (Finset.sum_le_sum_of_subset_of_nonneg hs fun j hj _ => by
      rw [Finset.mem_filter] at hj
      exact legTrack_lam_nonneg (h1 j hj.1 hj.2.1 hj.2.2).2).trans h3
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
private theorem legTrack_stepDecomp {E γ x : ℝ} {g : GridNodes n}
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
private theorem legTrack_opNorm_le (L : (Site l → ℝ) →L[ℝ] ℝ) :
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
private theorem legTrack_bounds (q J Ac KV KI κm κp : ℝ) (hq : 0 ≤ q ∧ q < 1) (hJ : 1 ≤ J)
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
private theorem legTrack_ret_legIdx_pred (R : LegRun l n Ωs) (hret : StrictMono R.ret) (j : ℕ) :
    R.ret (R.legIdx (R.ret 0 + j - 1)) ≤ R.ret 0 + j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have h0 : returns_idx R.ret (R.ret 0 + 0 - 1) = 0 :=
      Nat.eq_zero_of_le_zero (Nat.sInf_le (show R.ret 0 + 0 - 1 < R.ret (0 + 1) by
        rw [zero_add]; have := hret Nat.zero_lt_one; omega))
    unfold LegRun.legIdx
    rw [h0, min_eq_left (Nat.zero_le _)]
    exact Nat.le_add_right _ _
  · exact (legTrack_ret_legIdx R hret (by omega)).trans (by omega)

/-- The masses and densities of leg `i` at a node `k ≥ ret i` are `ℱ_k`-measurable. -/
private theorem legTrack_datAt_meas (R : LegRun l n Ωs) {gp : GuardPar} {aH Ng N0 AF D : ℝ}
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
    legTrack_datAt R hR hgp ω i k
  simp only [e]
  exact h

end Meas

/-- Line 2 of (6.23) across returns: from
`‖Q(ret 0)‖ ≤ q_in`, return gaps at least `d₀`, and the return increments (6.22)
`‖Q⁺ − Q⁻‖ ≤ C_j r_i γ` on events `Gj i` adapted at `ret(i+1)`, on `⋂_{i'<i} Gj i'` and outside
conditional probability `V^{−D}`, at every alive node of every leg `i ≤ J`,
`‖Q‖ ≤ e^{−(t − t_{ret 0})}q_in + (1 − e^{−(t − t_{ret 0})})(q² + C_s J√γ) + C_G√(pγ) +
C_j Σ_{i'<i} r_{i'}γ`, with `C_s`, `C_G` independent of `q_in`, `J` and the schedule. -/
theorem legs_gapLine (gp : GuardPar) (hgp : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac)
    (aH D d₀ Cj : ℝ) (hD : 0 < D) (hd₀ : 0 < d₀) (hCj : 0 ≤ Cj) :
    ∃ Cs CG : ℝ, 0 < Cs ∧ 0 < CG ∧ ∀ qin : ℝ, 0 ≤ qin → qin < gp.q →
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (R : LegRun l n Ωs)
      (Ng : ℝ) (rk : ℕ → ℕ) (Gj : ℕ → Set (GridSpace (Site l) n Ωs))
      (A : Set (GridSpace (Site l) n Ωs)),
      R.OK → (∀ i, RunHyps (R.leg i) gp aH Ng N0 AF D) → (R.J : ℝ) + 1 ≤ (l : ℝ) ^ 2 →
      (∀ i < R.J, d₀ ≤ (R.leg (i + 1)).t 0 - (R.leg i).t 0) →
      (∀ i, MeasurableSet[gridPast (R.ret (i + 1))] (Gj i)) →
      (∀ i, ∀ ω ∈ Gj i, OpNormLe (R.legQ ω (i + 1) (R.ret (i + 1)) - R.legQ ω i (R.ret (i + 1)))
        (Cj * ((rk i : ℝ) * (R.leg 0).γ))) →
      MeasurableSet[gridPast (R.ret 0)] A →
      (∀ ω ∈ A, OpNormLe (R.legQ ω 0 (R.ret 0)) qin) →
      CondFail l (gridMeasure P) A {ω | ∃ i ≤ R.J, ∃ j, R.ret i ≤ j ∧ j ≤ R.ret (i + 1) ∧
        (∀ i' < i, ω ∈ Gj i') ∧ R.AliveTo ω i j ∧
        ¬ OpNormLe (R.legQ ω i j)
          (Real.exp (-(gridTime (R.leg 0).g j - gridTime (R.leg 0).g (R.ret 0))) * qin +
            (1 - Real.exp (-(gridTime (R.leg 0).g j - gridTime (R.leg 0).g (R.ret 0)))) *
              (gp.q ^ 2 + Cs * gp.J * Real.sqrt (R.leg 0).γ) +
            CG * Real.sqrt (pVol l * (R.leg 0).γ) +
            Cj * (∑ i' ∈ Finset.range i, (rk i' : ℝ)) * (R.leg 0).γ)} D := by
  obtain ⟨hq0, hq1, hJ1, hAc⟩ := hgp
  obtain ⟨Cs, CD, hCs, hCD, hGL⟩ :=
    Spatial.spatial_gapLine_resp' gp.q gp.J gp.Ac gp.KV gp.K40 (D + 1) ⟨hq0, hq1⟩ hJ1 hAc
      (by linarith)
  obtain ⟨AFq, hQ⟩ := derivCaps_qGrid gp.q ⟨hq0.le, hq1⟩ aH
  have hE1 : Real.exp (-d₀) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hK1 : 0 < 1 - Real.exp (-d₀) := by linarith
  set K := 1 / (1 - Real.exp (-d₀)) with hK
  have hK0 : 0 < K := by positivity
  have hJ4 : 0 < gp.J ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hAc0 : 0 < gp.Ac := by linarith
  refine ⟨Cs, CD * gp.Ac * gp.J ^ (1 / 4 : ℝ) * (1 + K), hCs, by positivity,
    fun qin hqin _ => ⟨max AFq 0, fun AF hAF => ?_⟩⟩
  have hAF0 : 0 ≤ AF := le_trans (le_max_right _ _) hAF
  obtain ⟨N1, h1⟩ := hGL AF hAF0
  obtain ⟨N2, h2⟩ := hQ AF (le_trans (le_max_left _ _) hAF)
  refine ⟨max N1 N2, ?_⟩
  intro l _ n Ωs _ P _ R Ng rk Gj A hR hH hJl hgap hGjm hGj hAm hA0
  classical
  have hret : StrictMono R.ret := hR.1
  have hk : ∀ i, (R.leg i).k₀ = R.ret i := hR.2.1
  have hc := hR.2.2.1
  have hγ : 0 < (R.leg 0).γ := (hH 0).2.2.2.2.1.1
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := one_le_pow₀ hl1
  have htime : ∀ i t, (R.leg i).t t = gridTime (R.leg 0).g (R.ret i + t) := fun i t => by
    unfold Run.t
    rw [(hc i).2.2.2.1, hk i]
  set X := gp.q ^ 2 + Cs * gp.J * Real.sqrt (R.leg 0).γ with hX
  set c := CD * gp.Ac * gp.J ^ (1 / 4 : ℝ) * Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) *
    (R.leg 0).γ) with hcdef
  have hX0 : 0 ≤ X := by positivity
  have hc0 : 0 ≤ c := by positivity
  -- one leg: line 2 of (6.23) along leg `i` from a start bound `q₀`
  have hleg : ∀ i (q₀ : ℝ), 0 ≤ q₀ → ∀ (T : ℕ) (B : Set (GridSpace (Site l) n Ωs)),
      R.ret i + T ≤ n → MeasurableSet[gridPast (R.ret i)] B →
      (∀ ω ∈ B, OpNormLe (R.legQ ω i (R.ret i)) q₀) →
      gridMeasure P (B ∩ {ω | ∃ t ≤ T, ((R.leg i).st ω t).1 = true ∧
        ¬ OpNormLe (R.legQ ω i (R.ret i + t))
          (Real.exp (-(gridTime (R.leg 0).g (R.ret i + t) - gridTime (R.leg 0).g (R.ret i))) *
              q₀ +
            (1 - Real.exp (-(gridTime (R.leg 0).g (R.ret i + t) -
              gridTime (R.leg 0).g (R.ret i)))) * X + c)}) ≤
        ENNReal.ofReal (((l : ℝ) ^ 2) ^ (-(D + 1))) * gridMeasure P B := by
    intro i q₀ hq₀ T B hT hBm hB0
    obtain ⟨hgpi, ⟨hH0m, hsym⟩, hzm, hbm, hsz, hE, hgn⟩ := hH i
    obtain ⟨hγr, hγ1r, hγVr, hNr, hlNr, -, hxr, -, hxNr⟩ := id hsz
    obtain ⟨-, hmesh10, htr4⟩ := i9_probeSizes hsz
    have hki := hk i
    set G := Spatial.runFam (l := l) (R.leg i).E (R.leg i).γ gp.q gp.J gp.Ac gp.KV gp.K40
      (R.leg i).g with hG
    let τ : GridSpace (Site l) n Ωs → ℕ := fun ω => Nat.findGreatest (fun t =>
      (Spatial.famSt (R.leg i).g (R.leg i).γ G (R.leg i).x (R.leg i).k₀ (R.leg i).z₀
        (R.leg i).H0 ω t).1 = true) T
    have hτal : ∀ ω, (Spatial.famSt (R.leg i).g (R.leg i).γ G (R.leg i).x (R.leg i).k₀
        (R.leg i).z₀ (R.leg i).H0 ω (τ ω)).1 = true := fun ω =>
      Nat.findGreatest_spec (P := fun t => (Spatial.famSt (R.leg i).g (R.leg i).γ G (R.leg i).x
        (R.leg i).k₀ (R.leg i).z₀ (R.leg i).H0 ω t).1 = true) (Nat.zero_le T) rfl
    have hQr := fun (ω : GridSpace (Site l) n Ωs) => h2 l n (R.leg i).g ((R.leg i).H0 ω)
      (R.leg i).E (R.leg i).γ Ng (R.leg i).x gp.J gp.Ac gp.KV gp.K40 8 (hbm ω) hE hγr hγ1r hγVr
      ((le_max_right _ _).trans hNr) hlNr hmesh10 hxNr hgn
    have key := h1 q₀ hq₀ l (R.leg i).E (R.leg i).γ n Ωs P (R.leg i).g Ng (R.leg i).x
      (R.leg i).k₀ (R.leg i).z₀ (R.leg i).H0 G τ B hγr hγ1r hγVr
      ((le_max_left _ _).trans hNr) hlNr hmesh10 hxr htr4 hxNr hzm hH0m hsym
      (fun ω k => i9_guard_order ((R.leg i).H0 ω) (R.leg i).E (R.leg i).γ gp.q gp.J gp.Ac gp.KV
        gp.K40 _ hγr (R.leg i).g k)
      (i9_logV (R.leg i).g (R.leg i).k₀ hgn)
      (fun ω => by
        have : τ ω ≤ T := Nat.findGreatest_le T
        omega)
      (fun ω t ht => (Spatial.empiricalStep_alive _ _ _ _ _ _ ω _ (hτal ω) t ht).1)
      (by rw [hki]; exact hBm)
      (fun ω hω => by
        have h := hB0 ω hω
        unfold LegRun.legQ LegRun.datAt at h
        rw [Nat.sub_self] at h
        exact h)
      (fun ω k a b Z hZ => (hQr ω k a b Z hZ).1) (fun ω k a b Z hZ => (hQr ω k a b Z hZ).2)
    unfold CondFail at key
    refine le_trans (measure_mono ?_) (key.trans (le_of_eq ?_))
    · rintro ω ⟨hωB, t, htT, hal, hnot⟩
      rw [legTrack_run_st (R.leg i) hgpi] at hal
      refine ⟨hωB, t, Nat.le_findGreatest htT hal, hal, fun hop => hnot ?_⟩
      have e1 : R.legQ ω i (R.ret i + t) =
          analyticQ ((R.leg i).dat ω t).G ((R.leg i).dat ω t).β := by
        unfold LegRun.legQ LegRun.datAt
        rw [Nat.add_sub_cancel_left]
      rw [e1, legTrack_run_dat (R.leg i) hgpi]
      convert hop using 2 <;> simp only [hcdef, hX, (hc i).2.1, (hc i).2.2.2.1, hki]
    · rfl
  -- the deterministic start bounds of the legs
  set t0 := gridTime (R.leg 0).g (R.ret 0) with ht0
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℝ, ∀ i, S i = ∑ i' ∈ Finset.range i, (rk i' : ℝ) :=
    ⟨fun i => ∑ i' ∈ Finset.range i, (rk i' : ℝ), fun _ => rfl⟩
  have hS0 : ∀ i, 0 ≤ S i := fun i => by
    rw [hS]
    positivity
  obtain ⟨qs, hqs⟩ : ∃ qs : ℕ → ℝ, ∀ i, qs i = X + Real.exp (-(gridTime (R.leg 0).g (R.ret i) -
      t0)) * (qin - X) + c * K + Cj * S i * (R.leg 0).γ :=
    ⟨fun i => X + Real.exp (-(gridTime (R.leg 0).g (R.ret i) - t0)) * (qin - X) + c * K +
      Cj * S i * (R.leg 0).γ, fun _ => rfl⟩
  have htmono : ∀ {a b : ℕ}, a ≤ b → gridTime (R.leg 0).g a ≤ gridTime (R.leg 0).g b :=
    fun h => chain_time_mono _ h
  have hqs0 : ∀ i, 0 ≤ qs i := fun i => by
    rw [hqs]
    have he1 : Real.exp (-(gridTime (R.leg 0).g (R.ret i) - t0)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by have := htmono (hret.monotone (Nat.zero_le i)); linarith)
    have he0 := Real.exp_pos (-(gridTime (R.leg 0).g (R.ret i) - t0))
    have : 0 ≤ Cj * S i * (R.leg 0).γ := by have := hS0 i; positivity
    nlinarith [mul_nonneg he0.le hqin, mul_nonneg (sub_nonneg.2 he1) hX0]
  set Ai : ℕ → Set (GridSpace (Site l) n Ωs) := fun i =>
    A ∩ {ω | ∀ i' < i, ω ∈ Gj i'} ∩ {ω | OpNormLe (R.legQ ω i (R.ret i)) (qs i)} with hAi
  set Bi : ℕ → Set (GridSpace (Site l) n Ωs) := fun i =>
    {ω | ∃ t ≤ min (R.ret (i + 1)) n - R.ret i, ((R.leg i).st ω t).1 = true ∧
      ¬ OpNormLe (R.legQ ω i (R.ret i + t))
        (Real.exp (-(gridTime (R.leg 0).g (R.ret i + t) - gridTime (R.leg 0).g (R.ret i))) *
            qs i +
          (1 - Real.exp (-(gridTime (R.leg 0).g (R.ret i + t) -
            gridTime (R.leg 0).g (R.ret i)))) * X + c)} with hBi
  -- measurability of the conditioning events
  have hAim : ∀ i, MeasurableSet[gridPast (R.ret i)] (Ai i) := by
    intro i
    obtain ⟨-, ⟨hH0m, hsym⟩, hzm, -, hsz, -, -⟩ := hH i
    have hγi : 0 < (R.leg i).γ := hsz.1
    have hki := hk i
    rw [hki] at hH0m hzm
    have hA' : MeasurableSet[gridPast (R.ret i)] A :=
      gridPast_mono (hret.monotone (Nat.zero_le i)) _ hAm
    have hG' : MeasurableSet[gridPast (R.ret i)] {ω | ∀ i' < i, ω ∈ Gj i'} := by
      have e : {ω | ∀ i' < i, ω ∈ Gj i'} = ⋂ i' ∈ Finset.range i, Gj i' := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range]
      rw [e]
      exact Finset.measurableSet_biInter _ fun i' hi' =>
        gridPast_mono (hret.monotone (by rw [Finset.mem_range] at hi'; omega)) _ (hGjm i')
    have hGm := (rootField_smooth' (l := l) (R.leg i).E (R.leg i).γ hγi).2.2
    have hf : Measurable[gridPast (R.ret i)] fun ω =>
        (((⟨(R.leg i).H0 ω, hsym ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H})),
          ((R.leg i).z₀ ω, gridTime (R.leg i).g ((R.leg i).k₀ + 0))) :=
      (Measurable.subtype_mk hH0m).prodMk (hzm.prodMk measurable_const)
    have hFm : Measurable fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
        ((Site l → ℝ) × ℝ) => analyticQ (stateG' p.1.val (R.leg i).E (R.leg i).γ p.2)
          (remVar (R.leg i).γ (gridTime (R.leg i).g ((R.leg i).k₀ + 0))) := by
      refine Measurable.of_eval_matrix _ fun a b => ?_
      exact measurable_const.mul ((hGm.eval_matrix (i := a) (j := b)).pow_const 2)
    have hQm : Measurable[gridPast (R.ret i)] fun ω => R.legQ ω i (R.ret i) := by
      have e : (fun ω => R.legQ ω i (R.ret i)) = fun ω =>
          analyticQ (stateG' ((R.leg i).H0 ω) (R.leg i).E (R.leg i).γ
            ((R.leg i).z₀ ω, gridTime (R.leg i).g ((R.leg i).k₀ + 0)))
            (remVar (R.leg i).γ (gridTime (R.leg i).g ((R.leg i).k₀ + 0))) :=
        funext fun ω => legTrack_legQ_start R ω i
      have hcomp := hFm.comp hf
      rw [e]
      exact hcomp
    exact (hA'.inter hG').inter ((legTrack_opNorm_meas (qs i)).preimage hQm)
  -- leg `i` is alive at the nodes of its own interval up to `j`
  have hstate : ∀ ω i, ∀ {k₁ k₂ : ℕ}, R.ret i ≤ k₁ → n ≤ k₁ → k₁ ≤ k₂ →
      R.legQ ω i k₂ = R.legQ ω i k₁ := fun ω i _ _ h0 hn h12 => by
    unfold LegRun.legQ
    rw [legTrack_datAt_late R hR ω i h0 hn h12]
  have hgridl : ∀ {k₁ k₂ : ℕ}, n ≤ k₁ → k₁ ≤ k₂ →
      gridTime (R.leg 0).g k₂ = gridTime (R.leg 0).g k₁ := fun hn h12 => by
    rw [legTrack_time_late _ hn, legTrack_time_late _ (hn.trans h12)]
  refine legTrack_union (gridMeasure P) A _ D R.J hJl (fun i => Ai i ∩ Bi i) ?_ ?_
  · rintro ω ⟨hωA, i, hiJ, j, hj1, hj2, hG, hal, hnot⟩
    by_contra hno
    simp only [Set.mem_iUnion, Finset.mem_range, exists_prop, not_exists, not_and] at hno
    -- the start bounds along the legs
    have hstart : ∀ m ≤ i, OpNormLe (R.legQ ω m (R.ret m)) (qs m) := by
      intro m hm
      induction m with
      | zero =>
        refine legTrack_opNorm_mono (hA0 ω hωA) hqin ?_
        rw [hqs, hS, Finset.range_zero, Finset.sum_empty, sub_self, neg_zero, Real.exp_zero]
        have : 0 ≤ c * K := by positivity
        linarith
      | succ m ih =>
        have hmi : m < i := by omega
        have hAm' : ω ∈ Ai m := ⟨⟨hωA, fun i' hi' => hG i' (by omega)⟩, ih (by omega)⟩
        have hBm' : ω ∉ Bi m := fun hB => hno m (by omega) ⟨hAm', hB⟩
        simp only [hBi, Set.mem_ofPred_eq, not_exists, not_and, not_not] at hBm'
        have hgm := hgap m (lt_of_lt_of_le hmi hiJ)
        rw [htime, htime, add_zero, add_zero] at hgm
        have hmn : R.ret m < n := by
          by_contra hmn
          have := hgridl (not_lt.1 hmn) (hret.monotone (Nat.le_succ m))
          linarith
        have hmm1 : R.ret m < R.ret (m + 1) := hret (Nat.lt_succ_self m)
        have hal' := hal m hmi.le (min (R.ret (m + 1)) n) (by omega)
          (by simp only [hmi, ↓reduceIte]; omega)
        have hb := hBm' (min (R.ret (m + 1)) n - R.ret m) le_rfl hal'
        rw [show R.ret m + (min (R.ret (m + 1)) n - R.ret m) = min (R.ret (m + 1)) n by omega,
          legTrack_time_min] at hb
        have heq : R.legQ ω m (R.ret (m + 1)) = R.legQ ω m (min (R.ret (m + 1)) n) := by
          rcases le_or_gt (R.ret (m + 1)) n with h | h
          · rw [min_eq_left h]
          · rw [min_eq_right h.le]
            exact hstate ω m hmn.le le_rfl h.le
        rw [← heq] at hb
        set E := Real.exp (-(gridTime (R.leg 0).g (R.ret (m + 1)) -
          gridTime (R.leg 0).g (R.ret m))) with hEdef
        have hE0 : 0 < E := Real.exp_pos _
        have hEd : E ≤ Real.exp (-d₀) := Real.exp_le_exp.2 (by linarith)
        have hline0 : 0 ≤ E * qs m + (1 - E) * X + c := by
          have := hqs0 m
          have : 0 ≤ 1 - E := by linarith
          positivity
        have hj0 : 0 ≤ Cj * ((rk m : ℝ) * (R.leg 0).γ) := by positivity
        have hjump := hGj m ω (hG m hmi)
        have hsum := legTrack_opNorm_add hjump hb hj0 hline0
        rw [sub_add_cancel] at hsum
        refine legTrack_opNorm_mono hsum (by linarith) ?_
        have hEm : Real.exp (-(gridTime (R.leg 0).g (R.ret (m + 1)) - t0)) =
            E * Real.exp (-(gridTime (R.leg 0).g (R.ret m) - t0)) := by
          rw [hEdef, ← Real.exp_add]
          ring_nf
        have hKE : 1 ≤ (1 - E) * K := by
          rw [hK, mul_one_div, le_div_iff₀ hK1]
          linarith
        have e : qs (m + 1) - (Cj * ((rk m : ℝ) * (R.leg 0).γ) + (E * qs m + (1 - E) * X + c)) =
            (1 - E) * K * c - c + (1 - E) * (Cj * S m * (R.leg 0).γ) := by
          rw [hqs, hqs, hEm, hS, hS, Finset.sum_range_succ]
          ring
        have h1 := mul_le_mul_of_nonneg_right hKE hc0
        have h2 : 0 ≤ (1 - E) * (Cj * S m * (R.leg 0).γ) := by
          have := hS0 m
          have : 0 ≤ 1 - E := by linarith
          positivity
        linarith
    -- the final leg
    have hAi' : ω ∈ Ai i := ⟨⟨hωA, hG⟩, hstart i le_rfl⟩
    have hBi' : ω ∉ Bi i := fun hB => hno i (by omega) ⟨hAi', hB⟩
    simp only [hBi, Set.mem_ofPred_eq, not_exists, not_and, not_not] at hBi'
    have hal' := hal i le_rfl (R.ret i + (min j n - R.ret i)) (by omega)
      (by simp only [lt_irrefl, ↓reduceIte]; omega)
    rw [Nat.add_sub_cancel_left] at hal'
    have hb := hBi' (min j n - R.ret i) (by omega) hal'
    have hQe : R.legQ ω i j = R.legQ ω i (R.ret i + (min j n - R.ret i)) := by
      rcases le_or_gt j n with h | h
      · congr 1
        omega
      · exact hstate ω i (by omega) (by omega) (by omega)
    have hte : gridTime (R.leg 0).g j = gridTime (R.leg 0).g (R.ret i + (min j n - R.ret i)) := by
      rcases le_or_gt j n with h | h
      · congr 1
        omega
      · exact hgridl (by omega) (by omega)
    rw [← hQe, ← hte] at hb
    apply hnot
    set E := Real.exp (-(gridTime (R.leg 0).g j - gridTime (R.leg 0).g (R.ret i))) with hEdef
    have hE0 : 0 < E := Real.exp_pos _
    have hE1 : E ≤ 1 := Real.exp_le_one_iff.2 (by have := htmono hj1; linarith)
    have hline0 : 0 ≤ E * qs i + (1 - E) * X + c := by
      have := hqs0 i
      have : 0 ≤ 1 - E := by linarith
      positivity
    refine legTrack_opNorm_mono hb hline0 ?_
    have hEm : Real.exp (-(gridTime (R.leg 0).g j - t0)) =
        E * Real.exp (-(gridTime (R.leg 0).g (R.ret i) - t0)) := by
      rw [hEdef, ← Real.exp_add]
      ring_nf
    have hpV : Real.sqrt (pVol l * (R.leg 0).γ) =
        Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) * (R.leg 0).γ) := rfl
    have e : Real.exp (-(gridTime (R.leg 0).g j - t0)) * qin +
        (1 - Real.exp (-(gridTime (R.leg 0).g j - t0))) * X +
        CD * gp.Ac * gp.J ^ (1 / 4 : ℝ) * (1 + K) * Real.sqrt (pVol l * (R.leg 0).γ) +
        Cj * (∑ i' ∈ Finset.range i, (rk i' : ℝ)) * (R.leg 0).γ -
          (E * qs i + (1 - E) * X + c) = (1 - E) * (c * K + Cj * S i * (R.leg 0).γ) := by
      rw [hEm, hpV, hqs, hS, hcdef]
      ring
    have h2 : 0 ≤ (1 - E) * (c * K + Cj * S i * (R.leg 0).γ) := by
      have := hS0 i
      have : 0 ≤ 1 - E := by linarith
      positivity
    linarith
  · intro i hi
    rcases le_or_gt (R.ret i) n with hin | hin
    · refine (hleg i (qs i) (hqs0 i) (min (R.ret (i + 1)) n - R.ret i) (Ai i) (by omega)
        (hAim i) fun ω hω => hω.2).trans ?_
      gcongr _ * ?_
      exact measure_mono fun ω hω => hω.1.1
    · have hemp : Ai i ∩ Bi i = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun ω ⟨hA', t, ht, _, hnot⟩ => hnot ?_
        have ht0 : t = 0 := by omega
        subst ht0
        simp only [add_zero, sub_self, neg_zero, Real.exp_zero, one_mul, zero_mul]
        exact legTrack_opNorm_mono hA'.2 (hqs0 i) (by linarith)
      rw [hemp, measure_empty]
      exact bot_le

set_option maxHeartbeats 1000000 in
-- the proof treats every leg and the union over the legs in one context
/-- (6.1) across returns: outside conditional
probability `V^{−D}`, at every alive node of every leg `i ≤ J`, the track of the legs satisfies
the mass drift up to that node with `η = C_M(√(pγ) + √γ)`, `C_M` independent of `J`. -/
theorem legs_massDrift (gp : GuardPar) (hgp : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac)
    (aH D : ℝ) (hD : 0 < D) :
    ∃ CM : ℝ, 0 < CM ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (R : LegRun l n Ωs)
      (Ng : ℝ) (Gr : ℕ → Spatial.CellGrid l) (A : Set (GridSpace (Site l) n Ωs)),
      R.OK → (∀ i, RunHyps (R.leg i) gp aH Ng N0 AF D) → (R.J : ℝ) + 1 ≤ (l : ℝ) ^ 2 →
      MeasurableSet[gridPast (R.ret 0)] A →
      CondFail l (gridMeasure P) A {ω | ∃ i ≤ R.J, ∃ j, R.ret i ≤ j ∧ j ≤ R.ret (i + 1) ∧
        R.AliveTo ω i j ∧ ¬ (R.legTrack Gr ω).MassDrift
          (CM * (Real.sqrt (pVol l * (R.leg 0).γ) + Real.sqrt (R.leg 0).γ)) (j - R.ret 0)} D := by
  obtain ⟨hq0, hq1, hJ1, hAc⟩ := hgp
  obtain ⟨CD, hCD, hMD⟩ := Spatial.spatial_massDrift_resp' gp.q gp.J gp.Ac gp.KV gp.K40 (D + 1)
    ⟨hq0, hq1⟩ hJ1 hAc (by linarith)
  obtain ⟨AFc, hcap⟩ := i9_capLogIm gp.q ⟨hq0.le, hq1⟩ aH
  obtain ⟨AFr, hroot⟩ := i9_rootDom gp hq1 hq0.le aH
  have hJ0 : 0 < gp.J := by linarith
  refine ⟨2 * CD * gp.J, by positivity, max (max AFc AFr) 0, fun AF hAF => ?_⟩
  obtain ⟨N1, h1⟩ := hMD AF (le_trans (le_max_right _ _) hAF)
  obtain ⟨N2, h2⟩ := hcap AF (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hAF)
  obtain ⟨N3, h3⟩ := hroot AF (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hAF)
  refine ⟨max N1 (max N2 N3), ?_⟩
  intro l _ n Ωs _ P _ R Ng Gr A hR hH hJl hAm
  classical
  have hret : StrictMono R.ret := hR.1
  have hk : ∀ i, (R.leg i).k₀ = R.ret i := hR.2.1
  have hc := hR.2.2.1
  have hγ0 : 0 < (R.leg 0).γ := (hH 0).2.2.2.2.1.1
  set η' := 2 * CD * (Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) * gp.J * (R.leg 0).γ) +
    gp.J * Real.sqrt (R.leg 0).γ) with hη'
  have hη'0 : 0 ≤ η' := by positivity
  set Ai : ℕ → Set (GridSpace (Site l) n Ωs) := fun i =>
    A ∩ {ω | (R.leg i).z₀ ω ∈ (R.leg i).guard ω (R.leg i).k₀} with hAi
  set Bi : ℕ → Set (GridSpace (Site l) n Ωs) := fun i => {ω | ∃ a b : ℕ, a ≤ b ∧
    R.ret i + b ≤ n ∧ ((R.leg i).st ω b).1 = true ∧
    ¬ MassPair ((R.leg i).dat ω a) ((R.leg i).dat ω b) ((R.leg i).t a) ((R.leg i).t b) η'}
    with hBi
  -- one leg: (6.1) along leg `i`
  have hleg : ∀ i, gridMeasure P (Ai i ∩ Bi i) ≤
      ENNReal.ofReal (((l : ℝ) ^ 2) ^ (-(D + 1))) * gridMeasure P A := by
    intro i
    rcases lt_or_ge n (R.ret i) with hin | hin
    · have hemp : Ai i ∩ Bi i = ∅ :=
        Set.eq_empty_of_forall_notMem fun ω ⟨_, a, b, _, hb, _⟩ => by omega
      rw [hemp, measure_empty]
      exact bot_le
    obtain ⟨hgpi, ⟨hH0m, hsym⟩, hzm, hbm, hsz, hE, hgn⟩ := hH i
    obtain ⟨hγr, hγ1r, hγVr, hNr, hlNr, -, hxr, -, hxNr⟩ := id hsz
    obtain ⟨-, hmesh10, htr4⟩ := i9_probeSizes hsz
    have hki := hk i
    have hcaps := h2 l n Ωs (R.leg i).g (R.leg i).H0 (R.leg i).E (R.leg i).γ Ng (R.leg i).x gp.J
      gp.Ac gp.KV gp.K40 hγr hγ1r hγVr ((le_max_left _ _).trans ((le_max_right _ _).trans hNr))
      hlNr hmesh10 hxNr hE hbm hgn
    have hrd := h3 l n Ωs (R.leg i) Ng D (Ai i)
      (i9_sizesAF hsz ((le_max_right _ _).trans ((le_max_right _ _).trans hNr)) le_rfl) hE hgpi
      hbm (chain_time_nonneg _ _) hgn (fun ω hω => hω.2.1)
    have hst := legTrack_run_st (R.leg i) hgpi
    have hdt := legTrack_run_dat (R.leg i) hgpi
    let τ : GridSpace (Site l) n Ωs → ℕ := fun ω => Nat.findGreatest (fun t =>
      (Spatial.famSt (R.leg i).g (R.leg i).γ
        (Spatial.runFam (l := l) (R.leg i).E (R.leg i).γ gp.q gp.J gp.Ac gp.KV gp.K40
          (R.leg i).g) (R.leg i).x (R.leg i).k₀ (R.leg i).z₀ (R.leg i).H0 ω t).1 = true)
      (n - R.ret i)
    have hτal : ∀ ω, (Spatial.famSt (R.leg i).g (R.leg i).γ
        (Spatial.runFam (l := l) (R.leg i).E (R.leg i).γ gp.q gp.J gp.Ac gp.KV gp.K40
          (R.leg i).g) (R.leg i).x (R.leg i).k₀ (R.leg i).z₀ (R.leg i).H0 ω (τ ω)).1 = true :=
      fun ω => Nat.findGreatest_spec (P := fun t => (Spatial.famSt (R.leg i).g (R.leg i).γ
        (Spatial.runFam (l := l) (R.leg i).E (R.leg i).γ gp.q gp.J gp.Ac gp.KV gp.K40
          (R.leg i).g) (R.leg i).x (R.leg i).k₀ (R.leg i).z₀ (R.leg i).H0 ω t).1 = true)
        (Nat.zero_le _) rfl
    have hAim : MeasurableSet[gridPast (R.leg i).k₀] (Ai i) := by
      rw [hki] at hH0m hzm ⊢
      have hA' : MeasurableSet[gridPast (R.ret i)] A :=
        gridPast_mono (hret.monotone (Nat.zero_le i)) _ hAm
      have hf : Measurable[gridPast (R.ret i)] fun ω =>
          ((⟨(R.leg i).H0 ω, hsym ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}),
            (R.leg i).z₀ ω) :=
        (Measurable.subtype_mk hH0m).prodMk hzm
      exact hA'.inter ((stopRun_guard_measurable (l := l) (R.leg i).E (R.leg i).γ hγr
        (R.leg i).gp.q (R.leg i).gp.J (R.leg i).gp.Ac (R.leg i).gp.KV (R.leg i).gp.K40
        ((l : ℝ) ^ 2) 40 (R.leg i).g (R.leg i).k₀).preimage hf)
    have key := h1 l (R.leg i).E (R.leg i).γ n Ωs P (R.leg i).g Ng (R.leg i).x (R.leg i).k₀
      (R.leg i).z₀ (R.leg i).H0
      (Spatial.runFam (l := l) (R.leg i).E (R.leg i).γ gp.q gp.J gp.Ac gp.KV gp.K40 (R.leg i).g)
      τ (Ai i) hγr hγ1r hγVr ((le_max_left _ _).trans hNr) hlNr hmesh10 hxr htr4 hxNr hzm hH0m
      hsym
      (fun ω k => i9_guard_order ((R.leg i).H0 ω) (R.leg i).E (R.leg i).γ gp.q gp.J gp.Ac gp.KV
        gp.K40 _ hγr (R.leg i).g k)
      (i9_logV (R.leg i).g (R.leg i).k₀ hgn)
      (fun ω => by
        have : τ ω ≤ n - R.ret i := Nat.findGreatest_le _
        omega)
      (fun ω t ht => (Spatial.empiricalStep_alive _ _ _ _ _ _ ω _ (hτal ω) t ht).1)
      (fun ω hω t _ hal => by
        rw [← hst] at hal ⊢
        exact hrd ω hω t hal)
      hAim hcaps.1 hcaps.2
    unfold CondFail at key
    refine le_trans (measure_mono ?_) (key.trans ?_)
    · rintro ω ⟨hωA, a, b, hab, hbn, hal, hnot⟩
      rw [hst] at hal
      refine ⟨hωA, a, b, hab, Nat.le_findGreatest (by omega) hal, hal, fun hmp => hnot ?_⟩
      rw [hdt, hdt]
      convert hmp using 1 <;> first | rfl | rw [hη', (hc i).2.1]
    · gcongr _ * ?_
      exact measure_mono fun ω hω => hω.1
  refine legTrack_union (gridMeasure P) A _ D R.J hJl (fun i => Ai i ∩ Bi i) ?_
    fun i _ => hleg i
  rintro ω ⟨hωA, i, hiJ, j, hj1, hj2, hal, hnot⟩
  simp only [Spatial.Track.MassDrift, not_forall, exists_prop] at hnot
  obtain ⟨v, u, hvu, huk, hno, a, ha⟩ := hnot
  dsimp only [LegRun.legTrack, Spatial.SpatialData.ofResp] at ha hno
  have hr0j : R.ret 0 ≤ j := (hret.monotone (Nat.zero_le i)).trans hj1
  have hbJ : R.legIdx (R.ret 0 + u - 1) ≤ R.J := min_le_right _ _
  have hbret : R.ret (R.legIdx (R.ret 0 + u - 1)) ≤ R.ret 0 + u - 1 :=
    legTrack_ret_legIdx R hret (by omega)
  -- no return between `v` and `u`: the same leg
  have hbv : R.legIdx (R.ret 0 + v) = R.legIdx (R.ret 0 + u - 1) := by
    apply le_antisymm
    · exact min_le_min_right _ (legTrack_idx_mono hret (by omega))
    · by_contra hlt
      rw [not_le] at hlt
      have h1 := legTrack_legIdx_lt R hret (k := R.ret 0 + v) (by omega) (by omega)
      have h3 : R.ret (R.legIdx (R.ret 0 + v) + 1) ≤ R.ret (R.legIdx (R.ret 0 + u - 1)) :=
        hret.monotone (by omega)
      exact hno (R.ret (R.legIdx (R.ret 0 + v) + 1) - R.ret 0)
        (Finset.mem_image.2 ⟨R.legIdx (R.ret 0 + v), Finset.mem_range.2 (by omega), rfl⟩)
        ⟨by omega, by omega⟩
  rw [hbv] at ha
  have hblt : R.legIdx (R.ret 0 + u - 1) < R.J →
      R.ret 0 + u - 1 < R.ret (R.legIdx (R.ret 0 + u - 1) + 1) :=
    legTrack_legIdx_lt R hret (by omega)
  have hbv' : R.ret (R.legIdx (R.ret 0 + u - 1)) ≤ R.ret 0 + v := by
    have := legTrack_ret_legIdx R hret (k := R.ret 0 + v) (by omega)
    rwa [hbv] at this
  generalize R.legIdx (R.ret 0 + u - 1) = b at hbJ hbret hblt hbv' ha
  have hbi : b ≤ i := by
    by_contra hbi
    have : R.ret (i + 1) ≤ R.ret b := hret.monotone (by omega)
    omega
  -- leg `b` is alive at the node `ret 0 + u`
  have halb : ((R.leg b).st ω (R.ret 0 + u - R.ret b)).1 = true := by
    refine hal b hbi (R.ret 0 + u) (by omega) ?_
    rcases hbi.lt_or_eq with hlt | heq
    · have := hblt (by omega)
      simp only [hlt, ↓reduceIte]
      omega
    · simp only [heq, lt_irrefl, ↓reduceIte]
      omega
  have hgb : (R.leg b).g = (R.leg 0).g := (hc b).2.2.2.1
  have hkb : (R.leg b).k₀ = R.ret b := hk b
  have htmono : ∀ {a b : ℕ}, a ≤ b → gridTime (R.leg 0).g a ≤ gridTime (R.leg 0).g b :=
    fun h => chain_time_mono _ h
  have hηle : η' ≤ 2 * CD * gp.J * (Real.sqrt (pVol l * (R.leg 0).γ) +
      Real.sqrt (R.leg 0).γ) := by
    have hsJ : Real.sqrt gp.J ≤ gp.J := by
      calc Real.sqrt gp.J ≤ Real.sqrt (gp.J ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = gp.J := Real.sqrt_sq hJ0.le
    have e : Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) * gp.J * (R.leg 0).γ) =
        Real.sqrt gp.J * Real.sqrt (pVol l * (R.leg 0).γ) := by
      rw [← Real.sqrt_mul hJ0.le]
      unfold pVol
      ring_nf
    rw [hη', e]
    have := Real.sqrt_nonneg (pVol l * (R.leg 0).γ)
    have := mul_le_mul_of_nonneg_right hsJ this
    nlinarith [Real.sqrt_nonneg (R.leg 0).γ]
  rcases le_or_gt n (R.ret 0 + v) with hvn | hvn
  · -- past the last node the data and the times are frozen
    exfalso
    apply ha
    rw [legTrack_datAt_late R hR ω b (k₁ := R.ret 0 + v) (k₂ := R.ret 0 + u) (by omega) hvn
      (by omega), legTrack_time_late _ hvn, legTrack_time_late _ (by omega : n ≤ R.ret 0 + u),
      sub_self, add_zero, add_zero, mul_one]
    have hlog : Real.log ((R.datAt ω b (R.ret 0 + v)).mass a /
        (R.datAt ω b (R.ret 0 + v)).mass a) = 0 := by
      rcases eq_or_ne ((R.datAt ω b (R.ret 0 + v)).mass a) 0 with h | h
      · rw [h, div_zero, Real.log_zero]
      · rw [div_self h, Real.log_one]
    rw [hlog, abs_zero]
    positivity
  · -- the pair of nodes `ret 0 + v < min (ret 0 + u) n` of leg `b`
    refine Set.mem_iUnion₂.2 ⟨b, Finset.mem_range.2 (by omega), ?_⟩
    refine ⟨⟨hωA, legTrack_alive_start (R.leg b) ω halb (by omega)⟩,
      R.ret 0 + v - R.ret b, min (R.ret 0 + u) n - R.ret b, by omega, by omega,
      legTrack_alive_mono (R.leg b) ω halb (by omega), fun hmp => ha ?_⟩
    have hU : R.datAt ω b (R.ret 0 + u) = R.datAt ω b (min (R.ret 0 + u) n) := by
      rcases le_or_gt (R.ret 0 + u) n with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h.le]
        exact legTrack_datAt_late R hR ω b (by omega) le_rfl h.le
    have ht : ∀ k, (R.leg b).t (k - R.ret b) = gridTime (R.leg 0).g (R.ret b + (k - R.ret b)) :=
      fun k => by
        unfold Run.t
        rw [hgb, hkb]
    rw [ht, ht, show R.ret b + (R.ret 0 + v - R.ret b) = R.ret 0 + v by omega,
      show R.ret b + (min (R.ret 0 + u) n - R.ret b) = min (R.ret 0 + u) n by omega,
      legTrack_time_min] at hmp
    have h1 := hmp a
    rw [hU]
    unfold LegRun.datAt
    have hd0 : 0 ≤ gridTime (R.leg 0).g (R.ret 0 + u) - gridTime (R.leg 0).g (R.ret 0 + v) := by
      have := htmono (show R.ret 0 + v ≤ R.ret 0 + u by omega)
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_right hηle (by linarith))

set_option maxHeartbeats 1000000 in
-- the proof assembles the inputs of every step of the track in one context
/-- (6.3) on the track of the legs (§6.2.1 [sc-B3-1], §10.3.2 [sc-B22-2]): step `j` of the track
is the step of the leg in force at the node `ret 0 + j`; outside conditional probability `V^{−D}`,
at every node `0 < t ≤ τ` and for all admissible paths,
`|𝔐_t(w, z)| ≤ C(√(pγ) + pγ)√(A_t(w)A_t(z))`. -/
private theorem legTrack_mart (gp : GuardPar) (hgp : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac)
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
      (∀ ω j, j < τ ω → R.AliveTo ω (R.legIdx (R.ret 0 + j)) (R.ret 0 + j + 1)) →
      (∀ j, Measurable[gridPast (R.ret 0 + j)] (lam j)) →
      MeasurableSet[gridPast (R.ret 0)] A →
      (∀ ω ∈ A, (R.legTrack Gr ω).BasicHyp (1 / (R.leg 0).γ) κm κp mlo mhi bin Bin J0 J60
        (τ ω)) →
      (∀ ω ∈ A, (R.legTrack Gr ω).MassDrift η (τ ω)) →
      (∀ ω ∈ A, (R.legTrack Gr ω).Returns (1 / (R.leg 0).γ) κm κp d₀ Λ (fun j => lam j ω)
        (τ ω)) →
      CondFail l (gridMeasure P) A {ω | ∃ t, 0 < t ∧ t ≤ τ ω ∧ ∃ w z,
        (R.legTrack Gr ω).Admissible t w ∧ (R.legTrack Gr ω).Admissible t z ∧
        CM * (Real.sqrt (pVol l * (R.leg 0).γ) + pVol l * (R.leg 0).γ) *
          Real.sqrt ((R.legTrack Gr ω).action t w * (R.legTrack Gr ω).action t z) <
          |(R.legTrack Gr ω).gridMart t w z|} D := by
  obtain ⟨hq0, hq1, hJ1, hAc⟩ := hgp
  obtain ⟨Cs, Cr, Cq, m₁, hCs, hCr, hCq, hBd⟩ :=
    legTrack_bounds gp.q gp.J gp.Ac gp.KV gp.K40 κm κp ⟨hq0.le, hq1⟩ hJ1 hAc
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
  intro l _ n Ωs _ P _ R Ng η Λ Gr lam τ A hR hH hm₀ hη0 hηη hΛ0 hΛΛ hτ hτn hτJ hal hlam hAm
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
    refine (legTrack_opNorm_le _).trans ?_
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
    exact legTrack_ret_legIdx R hret (by omega)
  obtain ⟨jr, hjr⟩ : ∃ f : ℕ → ℕ, ∀ j, R.ret (ii j) + f j = R.ret 0 + j :=
    ⟨fun j => R.ret 0 + j - R.ret (ii j), fun j => by have := hrl j; dsimp only; omega⟩
  have hTdat : ∀ ω j, (R.legTrack Gr ω).dat j = Spatial.SpatialData.ofResp
      (Spatial.famDat E γ g G x (R.ret (ii j)) (R.leg (ii j)).z₀ (R.leg (ii j)).H0 ω (jr j)) := by
    intro ω j
    change Spatial.SpatialData.ofResp (R.datAt ω (R.legIdx (R.ret 0 + j)) (R.ret 0 + j)) = _
    rw [← hii, legTrack_datAt R hR hgp, ← hjr j, Nat.add_sub_cancel_left]
  have hTpre : ∀ ω j, (R.legTrack Gr ω).pre (j + 1) = Spatial.SpatialData.ofResp
      (Spatial.famDat E γ g G x (R.ret (ii j)) (R.leg (ii j)).z₀ (R.leg (ii j)).H0 ω
        (jr j + 1)) := by
    intro ω j
    change Spatial.SpatialData.ofResp (R.datAt ω (R.legIdx (R.ret 0 + (j + 1) - 1))
      (R.ret 0 + (j + 1))) = _
    rw [show R.ret 0 + (j + 1) - 1 = R.ret 0 + j by omega, ← hii, legTrack_datAt R hR hgp,
      show R.ret 0 + (j + 1) - R.ret (ii j) = jr j + 1 by have := hjr j; omega]
  -- the step of the leg in force is active before `τ`
  have hactL : ∀ ω j, j < τ ω → frozenActive g γ (G ((R.leg (ii j)).H0 ω)) x (R.ret (ii j))
      (R.leg (ii j)).z₀ (jr j) ω ∧ R.ret (ii j) + jr j < n := by
    intro ω j hj
    have hjn : R.ret 0 + j < n := by have := hτn ω; omega
    have hjJ : R.ret 0 + j < R.ret (R.J + 1) := by have := hτJ ω; omega
    obtain ⟨-, -, hlt⟩ := legTrack_legIdx_spec R hret (k := R.ret 0 + j) (by omega) hjJ
    rw [← hii] at hlt
    have hjr1 := hjr j
    have halj : R.AliveTo ω (ii j) (R.ret 0 + j + 1) := by
      rw [hii]
      exact hal ω j hj
    have h1 := halj (ii j) le_rfl (R.ret 0 + j + 1) (by omega)
      (by simp only [lt_irrefl, ↓reduceIte]; omega)
    rw [show R.ret 0 + j + 1 - R.ret (ii j) = jr j + 1 by omega,
      legTrack_leg_st R hR hgp] at h1
    exact ⟨(Spatial.empiricalStep_alive _ _ _ _ _ _ ω _ h1 (jr j) (Nat.lt_succ_self _)).1,
      by omega⟩
  have hddL := fun j => Spatial.stoppedRunSteps_dd_props P hγ hN0'.le hx1 (hsymL (ii j))
    (hH0L (ii j)) (hzL (ii j)) hGm (hdomL (ii j)) (hcapL (ii j)) (hB1L (ii j)) (jr j)
  have hBRm := fun j => Spatial.stoppedRunSteps_BR_meas (x := x) hγ (hsymL (ii j))
    (hH0L (ii j)) (hzL (ii j)) hGm (hdomL (ii j)) (jr j)
  have key := hrest l n Ωs P g γ (1 / γ) x Ng (Cv * γ) (Cs * Real.sqrt (gp.J * γ)) (Cr * γ) Λ
    (R.ret 0) (fun ω => R.legTrack Gr ω) τ lam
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
    (fun ω => (R.legTrack_consistent Gr gp aH Ng _ AF D hR (hH 0) (by linarith) ω).1)
    (fun j a => (legTrack_datAt_meas R hR hH (by rw [← hii]; exact hrl j) a a).1)
    (fun j a b => (legTrack_datAt_meas R hR hH (by rw [← hii]; exact hrl j) a b).2)
    (fun j a => (legTrack_datAt_meas R hR hH (legTrack_ret_legIdx_pred R hret j) a a).1)
    (fun j a b => (legTrack_datAt_meas R hR hH (legTrack_ret_legIdx_pred R hret j) a b).2)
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
      refine ⟨legTrack_stepDecomp (hsymL (ii j)) _ ω (hjr j).symm (hTdat ω j) (hTpre ω j)
        (by
          change gridTime g (R.ret 0 + j) = _
          rw [hjr j])
        (by
          change gridTime g (R.ret 0 + (j + 1)) = _
          congr 1
          have := hjr j
          omega), ?_⟩
      exact hBd l n Ωs g E γ x (R.ret 0) (R.ret (ii j)) j (jr j) (R.leg (ii j)).z₀
        (R.leg (ii j)).H0 (R.legTrack Gr ω) ω (hjr j).symm (hsymL _ ω) hγ hm₀ hact
        (fun a b => (hB1L (ii j) a b ω _ _ hact.2).1) (hTdat ω j) rfl rfl)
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
      rw [hTdat]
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
  have hS : 0 ≤ Real.sqrt ((R.legTrack Gr ω).action t w * (R.legTrack Gr ω).action t z) :=
    Real.sqrt_nonneg _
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

/-- (6.3) with (6.14) across returns (§6.2.1 [sc-B3-1], §10.3.2 [sc-B22-2]): for
a stopping index `τ` before the stop of the legs (leg in force alive at the next node, earlier legs
alive through their incoming traces), with the basic data of the original entrance at `ret 0`,
(6.1) at `η ≤ η₀` and the returns (6.2) with `Σλ ≤ Λ ≤ Λ₀` as stopped inputs, outside
conditional probability `V^{−D}` the track of the legs satisfies (6.14) up to `τ` with
`e = C_M(√(pγ) + pγ + Λ)`, `C_M` independent of `J`, once `𝔪 ≥ m₀`. -/
theorem legs_stoppedCompare (gp : GuardPar) (hgp : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac)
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
      (∀ ω j, j < τ ω → R.AliveTo ω (R.legIdx (R.ret 0 + j)) (R.ret 0 + j + 1)) →
      (∀ j, Measurable[gridPast (R.ret 0 + j)] (lam j)) →
      MeasurableSet[gridPast (R.ret 0)] A →
      (∀ ω ∈ A, (R.legTrack Gr ω).BasicHyp (1 / (R.leg 0).γ) κm κp mlo mhi bin Bin J0 J60
        (τ ω)) →
      (∀ ω ∈ A, (R.legTrack Gr ω).MassDrift η (τ ω)) →
      (∀ ω ∈ A, (R.legTrack Gr ω).Returns (1 / (R.leg 0).γ) κm κp d₀ Λ (fun j => lam j ω)
        (τ ω)) →
      CondFail l (gridMeasure P) A {ω | ¬ (R.legTrack Gr ω).CompareHyp
        (CM * (Real.sqrt (pVol l * (R.leg 0).γ) + pVol l * (R.leg 0).γ + Λ)) (τ ω)} D := by
  obtain ⟨η₁, Λ₁, CM₁, m₀, hη₁, hΛ₁, hCM₁, AF0, hM⟩ :=
    legTrack_mart gp hgp aH κm κp mlo mhi bin Bin J0 J60 d₀ D hκ hm hb hd₀ hD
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
  refine ⟨t, ht0, htτ, w, z, hw, hz, ?_⟩
  by_contra hle
  rw [not_lt] at hle
  apply hnot
  have hγ : 0 < (R.leg 0).γ := (hH 0).2.2.2.2.1.1
  have hAF0 : 0 ≤ AF := le_trans (le_max_right _ _) hAF
  obtain ⟨hcons, hstep⟩ := R.legTrack_consistent Gr gp aH Ng N0 AF D hR (hH 0) hAF0 ω
  have hτn' := hτn ω
  have hsmono : (R.legTrack Gr ω).s t ≤ (R.legTrack Gr ω).s (τ ω) :=
    chain_time_mono _ (by omega)
  obtain ⟨hRt, hsum⟩ := legTrack_returns_mono (hrets ω hωA) htτ
  have hJ := hJP l (R.legTrack Gr ω) (1 / (R.leg 0).γ) η Λ (fun j => lam j ω) t hcons ht0
    (fun j hj => (hstep j (by omega)).1) (fun j hj => (hstep j (by omega)).2)
    (legTrack_basic_mono (hbasic ω hωA) htτ (by positivity) hsmono) hη0
    (Or.inl (hηη.trans (min_le_right _ _))) (legTrack_drift_mono (hdrift ω hωA) htτ) hΛ0
    (hΛΛ.trans (min_le_right _ _)) hRt w z hw hz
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
