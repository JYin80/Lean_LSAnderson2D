module

public import Anderson2D.Inner.LowOrder
public import Anderson2D.Native.Initial

/-!
# The guard with a margin

The guard of a run with a strict margin in each condition, and the returns that are reached while
every leg stays in it, §9.1.2 and §33.7.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif

noncomputable section

namespace Anderson2D.Inner

/-! ### The guard with a margin -/

section Run

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The guard of a run with a strict margin in each condition: three quarters of the gap, half of
the ceilings `J`, `K_V`, `K₄₀`, of the field cap and of `ℓ² ≤ L²`, and `A_c − 1/2`. -/
def innerGuard (r : Run l n Ωs) (ω : GridSpace (Site l) n Ωs) (k : ℕ) : Set (Site l → ℝ) :=
  {Z | Z ∈ respGuardSet' (r.H0 ω) r.E r.γ (3 / 4 * r.gp.q) (r.gp.J / 2) (r.gp.Ac - 1 / 2)
      (r.gp.KV / 2) (r.gp.K40 / 2) ((l : ℝ) ^ 2 / 2) 40 r.g k ∧
    1 / (stateData' (r.H0 ω) r.E r.γ (Z, gridTime r.g k)).h ≤ (l : ℝ) ^ 2 / 2}

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The margin guard lies in the guard, for positive masses. -/
theorem innerGuard_subset (r : Run l n Ωs) (hr : ∀ ω, RealSym (r.H0 ω)) (hγ : 0 < r.γ)
    (hq : 0 ≤ r.gp.q) (hJ : 0 ≤ r.gp.J) (hA : 1 ≤ r.gp.Ac) (hV : 0 ≤ r.gp.KV) (hK : 0 ≤ r.gp.K40)
    (ω : GridSpace (Site l) n Ωs) (k : ℕ) : innerGuard r ω k ⊆ r.guard ω k := by
  rintro Z ⟨⟨h1, ⟨g1, g2, g3, g4, g5, g6⟩, h3⟩, -⟩
  have hm : ∀ a, 0 ≤ (stateData' (r.H0 ω) r.E r.γ (Z, gridTime r.g k)).mass a := fun a => by
    change 0 ≤ remVar r.γ _ / (1 / r.γ) * _ ^ 2
    unfold remVar
    positivity
  refine ⟨h1, ⟨continuationTheoremSteps_opNorm_mono g1 (by linarith) (by linarith), by linarith,
    fun x => (g3 x).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by linarith) (by linarith) 2)
      (continuationTheoremSteps_wNorm_nonneg _ hm x)), by linarith, fun a R hR =>
    (g5 a R hR).trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)), g6⟩,
    fun a => (h3 a).trans ?_⟩
  have : (0 : ℝ) ≤ (l : ℝ) ^ 2 := sq_nonneg _
  linarith

end Run

/-- Every node of leg `p`, the start and the end node included, is alive and lies in the guard with
the margin. The end node of leg `p` and the start node of leg `p + 1` are the two sides of the
return `p + 1`. -/
def CenHost.LegIn (h : CenHost) (p : ℕ) (ω : h.Ω) : Prop :=
  ∀ j ≤ h.R.ret (p + 1) - h.R.ret p, ((h.R.leg p).st ω j).1 = true ∧
    ((h.R.leg p).st ω j).2 ∈ innerGuard (h.R.leg p) ω (h.R.ret p + j)

/-- Before the end node of the last leg, the leg in force at `k` starts at or before `k` and ends
after `k`. -/
private theorem guardMargin_legIdx {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    (R : LegRun l n Ωs) (hret : StrictMono R.ret) {k : ℕ} (h0 : R.ret 0 ≤ k)
    (hJ : k < R.ret (R.J + 1)) : R.ret (R.legIdx k) ≤ k ∧ k < R.ret (R.legIdx k + 1) := by
  have he : R.legIdx k = returns_idx R.ret k := min_eq_left (Nat.sInf_le hJ)
  have hmem : k < R.ret (returns_idx R.ret k + 1) :=
    Nat.sInf_mem (s := {i | k < R.ret (i + 1)}) ⟨R.J, hJ⟩
  rw [he]
  refine ⟨?_, hmem⟩
  rcases Nat.eq_zero_or_pos (returns_idx R.ret k) with h | h
  · rw [h]
    exact h0
  · obtain ⟨i, hi⟩ : ∃ i, returns_idx R.ret k = i + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h).symm⟩
    have hnot : i ∉ {i | k < R.ret (i + 1)} :=
      Nat.notMem_of_lt_sInf (by unfold returns_idx at hi; omega)
    rw [hi]
    simpa only [Set.mem_ofPred_eq, not_lt] using hnot

/-- If the legs before `i` stay in the guard up to their end nodes, the return `i` is reached. -/
theorem reach_of_guard {h : CenHost} (hR : h.R.OK) (ω : h.Ω) {i : ℕ} (hi : i ≤ h.R.J)
    (hn : h.R.ret i ≤ h.n)
    (H : ∀ p < i, ∀ j ≤ h.R.ret (p + 1) - h.R.ret p, ((h.R.leg p).st ω j).1 = true ∧
      ((h.R.leg p).st ω j).2 ∈ (h.R.leg p).guard ω (h.R.ret p + j)) : h.Reach ω i := by
  have hret := hR.1
  unfold CenHost.Reach
  by_contra hc
  have h0i : h.R.ret 0 ≤ h.R.ret i := hret.monotone (Nat.zero_le _)
  have hJ : h.R.ret i < h.R.ret (h.R.J + 1) := hret (by omega)
  have hu : h.R.uStop ω ≤ h.R.ret i - h.R.ret 0 - 1 := by omega
  unfold LegRun.uStop at hu
  rw [firstBad_le_iff] at hu
  rcases hu with hu | ⟨j, hj, -, hb⟩
  · omega
  refine hb fun p' hp' j' h1 h2 => ?_
  have hk : h.R.ret 0 + j < h.R.ret i := by omega
  obtain ⟨s1, s2⟩ := guardMargin_legIdx h.R hret (k := h.R.ret 0 + j) (by omega)
    (hk.trans hJ)
  set p := h.R.legIdx (h.R.ret 0 + j)
  have hpi : p < i := hret.lt_iff_lt.1 (lt_of_le_of_lt s1 hk)
  split_ifs at h2 with hlt
  · rcases h2.eq_or_lt with he | hl
    · have hlen : h.R.ret p' < h.R.ret (p' + 1) := hret (by omega)
      obtain ⟨a1, a2⟩ := H p' (by omega) (h.R.ret (p' + 1) - h.R.ret p') le_rfl
      have hlen' : h.R.ret (p' + 1) < h.R.ret (p' + 1 + 1) := hret (by omega)
      obtain ⟨b1, -⟩ := H (p' + 1) (by omega) 1 (by omega)
      have hd := (Spatial.empiricalStep_alive _ _ _ _ _ _ ω 1 b1 0 one_pos).2
      have hk0 := hR.2.1 p'
      have hk1 := hR.2.1 (p' + 1)
      have hx : (h.R.leg (p' + 1)).x = (h.R.leg p').x :=
        (hR.2.2.1 (p' + 1)).2.2.2.2.trans (hR.2.2.1 p').2.2.2.2.symm
      have e1 : (h.R.leg p').k₀ + (h.R.ret (p' + 1) - h.R.ret p') = h.R.ret (p' + 1) := by omega
      have e2 : j' - h.R.ret p' = (h.R.ret (p' + 1) - h.R.ret p') + 1 := by omega
      rw [e2]
      unfold Run.st
      rw [Spatial.empiricalStep_move _ _ _ _ _ _ ω _ ⟨a1, by
        rw [show (h.R.leg p').k₀ + (h.R.ret (p' + 1) - h.R.ret p') =
          h.R.ret p' + (h.R.ret (p' + 1) - h.R.ret p') by rw [hk0]]
        exact a2⟩ (fun y => by
        have := hd y
        rw [hk1, hx, add_zero] at this
        rw [e1]
        exact this)]
    · exact (H p' (by omega) _ (by omega)).1
  · have hpp : p' = p := by omega
    rw [hpp] at h1 h2 ⊢
    exact (H p hpi _ (by omega)).1

/-- The same from the margin guard, on the legs of a host. -/
theorem reach_of_legIn {h : CenHost} (hR : h.R.OK) {gp : GuardPar} {aH Ng N0 AF D : ℝ}
    (hN : ∀ i, RunHyps (h.R.leg i) gp aH Ng N0 AF D) (hq : 0 ≤ gp.q) (hJ : 0 ≤ gp.J)
    (hA : 1 ≤ gp.Ac) (hV : 0 ≤ gp.KV) (hK : 0 ≤ gp.K40) (ω : h.Ω) {i : ℕ} (hi : i ≤ h.R.J)
    (hn : h.R.ret i ≤ h.n) (H : ∀ p < i, h.LegIn p ω) : h.Reach ω i :=
  reach_of_guard hR ω hi hn fun p hp j hj => ⟨(H p hp j hj).1, by
    obtain ⟨e, hB, -, -, hs, -⟩ := hN p
    exact innerGuard_subset (h.R.leg p) hB.2 hs.1 (by rw [e]; exact hq) (by rw [e]; exact hJ)
      (by rw [e]; exact hA) (by rw [e]; exact hV) (by rw [e]; exact hK) ω _ (H p hp j hj).2⟩

end Anderson2D.Inner
