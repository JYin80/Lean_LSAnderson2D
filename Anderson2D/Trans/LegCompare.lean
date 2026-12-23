module

public import Anderson2D.Inner.RunLeg
public import Anderson2D.Unif.UnifEstimates

/-!
# The comparisons with the entrance on every leg

The node comparisons of §9.2.4 [sc-B19-12] along the legs of §18.2 [re:uniform] and §34, for jumps
at the returns with any charges.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Lists
open Anderson2D.Unif Anderson2D.Probe

noncomputable section

namespace Anderson2D.Trans

/-! ### The leg in force and the track stopped at a node -/

section Tools

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The run-level hypotheses are monotone in the threshold `N₀`. -/
private theorem legCompare_runHyps_mono {r : Run l n Ωs} {gp : GuardPar} {aH Ng N0 N0' AF D : ℝ}
    (h : RunHyps r gp aH Ng N0 AF D) (hN : N0' ≤ N0) : RunHyps r gp aH Ng N0' AF D := by
  obtain ⟨h1, h2, h3, h4, ⟨s1, s2, s3, s4, s5⟩, h6, h7⟩ := h
  exact ⟨h1, h2, h3, h4, ⟨s1, s2, s3, hN.trans s4, s5⟩, h6, h7⟩

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- Alive through leg `i` up to `j` gives alive through leg `i` up to every `j' ≤ j`. -/
private theorem legCompare_aliveTo_mono (R : LegRun l n Ωs) {ω : GridSpace (Site l) n Ωs}
    {i j j' : ℕ} (h : R.AliveTo ω i j) (hj : j' ≤ j) : R.AliveTo ω i j' := by
  intro i' hi' j'' h1 h2
  refine h i' hi' j'' h1 (h2.trans ?_)
  split_ifs
  · exact le_rfl
  · exact min_le_min_left _ hj

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- Before the joint stop the leg in force is alive through the next node. -/
private theorem legCompare_alive_of_uStop (R : LegRun l n Ωs) (ω : GridSpace (Site l) n Ωs)
    {j : ℕ} (hj : j < R.uStop ω) :
    R.AliveTo ω (R.legIdx (R.ret 0 + j)) (R.ret 0 + j + 1) := by
  have hcap : R.uStop ω ≤ min (R.ret (R.J + 1)) n - R.ret 0 := by
    unfold LegRun.uStop
    exact firstBad_le _ _ _
  have hnot : ¬ R.uStop ω ≤ j := by omega
  unfold LegRun.uStop at hnot
  rw [firstBad_le_iff] at hnot
  push Not at hnot
  exact hnot.2 j le_rfl (by omega)

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The leg in force at a node `k ≥ ret 0` starts at or before `k`. -/
private theorem legCompare_ret_legIdx (R : LegRun l n Ωs) (hret : StrictMono R.ret) {k : ℕ}
    (h0 : R.ret 0 ≤ k) : R.ret (R.legIdx k) ≤ k := by
  refine (hret.monotone (min_le_left (returns_idx R.ret k) R.J)).trans ?_
  rcases Nat.eq_zero_or_pos (returns_idx R.ret k) with hz | hpos
  · rw [hz]
    exact h0
  · obtain ⟨i, hi⟩ : ∃ i, returns_idx R.ret k = i + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
    have hnot : i ∉ {i | k < R.ret (i + 1)} :=
      Nat.notMem_of_lt_sInf (by unfold returns_idx at hi; omega)
    rw [hi]
    simpa only [Set.mem_ofPred_eq, not_lt] using hnot

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The leg in force is at most `J`, and before the end node of the last leg it ends after `k`. -/
private theorem legCompare_legIdx_spec (R : LegRun l n Ωs) (hret : StrictMono R.ret) {k : ℕ}
    (h0 : R.ret 0 ≤ k) (hJ : k < R.ret (R.J + 1)) :
    R.legIdx k ≤ R.J ∧ R.ret (R.legIdx k) ≤ k ∧ k < R.ret (R.legIdx k + 1) := by
  have hle : returns_idx R.ret k ≤ R.J := Nat.sInf_le hJ
  have he : R.legIdx k = returns_idx R.ret k := min_eq_left hle
  refine ⟨min_le_right _ _, legCompare_ret_legIdx R hret h0, ?_⟩
  rw [he]
  exact Nat.sInf_mem (s := {i | k < R.ret (i + 1)}) ⟨R.J, hJ⟩

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- Before the first return the leg in force is leg `0`. -/
private theorem legCompare_legIdx_zero (R : LegRun l n Ωs) {k : ℕ} (hk : k < R.ret 1) :
    R.legIdx k = 0 := by
  unfold LegRun.legIdx
  have : returns_idx R.ret k = 0 :=
    Nat.eq_zero_of_le_zero (Nat.sInf_le (show k < R.ret (0 + 1) by rwa [zero_add]))
  rw [this]
  exact Nat.zero_min _

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The leg in force at a node of `[ret p, ret (p + 1))`, `p ≤ J`, is `p`. -/
private theorem legCompare_legIdx_eq (R : LegRun l n Ωs) (hret : StrictMono R.ret) {p k : ℕ}
    (hpJ : p ≤ R.J) (h1 : R.ret p ≤ k) (h2 : k < R.ret (p + 1)) : R.legIdx k = p := by
  unfold LegRun.legIdx
  rw [uniform_returnsIdx_eq hret h1 h2]
  exact min_eq_left hpJ

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The band (9.2), (6.1) at every track node before a reached return `i ≤ J` (§18.2
[re:uniform], (18.4) [re:masses]): if the band holds at node `0`, the earlier returns `i' + 1 < i`
lie in the events `G_j`, and the point avoids the failure events of (18.4) (with rates at most
`1/4`) and of (6.1) (with tolerance `η_d ≤ η`) at the alive nodes of the legs, then the band holds
at every node `j < ret i − ret 0`. -/
private theorem legCompare_band (R : LegRun l n Ωs) (hret : StrictMono R.ret)
    (Gr : ℕ → Spatial.CellGrid l) (m : ℂ) (ρ₁ η ηd : ℝ) (rate : ℕ → ℝ)
    (Gj : ℕ → Set (GridSpace (Site l) n Ωs)) (ω : GridSpace (Site l) n Ωs) (i : ℕ)
    (hiJ : i ≤ R.J) (hreach : R.ret i - R.ret 0 ≤ R.uStop ω)
    (hGj : ∀ i', i' + 1 < i → ω ∈ Gj i') (hband0 : uniform_band R m ρ₁ η 0 ω)
    (hrate : ∀ i' ≤ R.J, rate i' ≤ 1 / 4) (hηd : ηd ≤ η)
    (hMR : ¬ ∃ i' ≤ R.J, ∃ j, R.ret i' ≤ j ∧ j ≤ R.ret (i' + 1) ∧ (∀ i'' < i', ω ∈ Gj i'') ∧
      R.AliveTo ω i' j ∧ ¬ EmpErr (R.datAt ω i' j) m ρ₁ (rate i'))
    (hMD : ¬ ∃ i' ≤ R.J, ∃ j, R.ret i' ≤ j ∧ j ≤ R.ret (i' + 1) ∧ R.AliveTo ω i' j ∧
      ¬ (R.legTrack Gr ω).MassDrift ηd (j - R.ret 0)) :
    ∀ j < R.ret i - R.ret 0, uniform_band R m ρ₁ η j ω := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨j₁, hj₁i, hbad⟩ := hcon
  have hex : ∃ j, j < R.ret i - R.ret 0 ∧ ¬ uniform_band R m ρ₁ η j ω := ⟨j₁, hj₁i, hbad⟩
  -- the first node where the band fails
  obtain ⟨hfi, hfbad⟩ := Nat.find_spec hex
  have hbefore : ∀ j < Nat.find hex, uniform_band R m ρ₁ η j ω := fun j hj => by
    have h := Nat.find_min hex hj
    push Not at h
    exact h (by omega)
  have hJJ : R.ret R.J < R.ret (R.J + 1) := hret (Nat.lt_succ_self _)
  have hiJr : R.ret i ≤ R.ret R.J := hret.monotone hiJ
  have h0i : R.ret 0 ≤ R.ret i := hret.monotone (Nat.zero_le _)
  rcases Nat.eq_zero_or_pos (Nat.find hex) with hj0 | hjpos
  · rw [hj0] at hfbad
    exact hfbad hband0
  obtain ⟨p, hp⟩ : ∃ p, Nat.find hex = p + 1 := ⟨Nat.find hex - 1, by omega⟩
  rw [hp] at hfi hfbad hbefore
  have hpi : R.ret 0 + (p + 1) < R.ret i := by omega
  have hpU : p + 1 < R.uStop ω := by omega
  obtain ⟨hi₂J, hi₂lo, hi₂hi⟩ := legCompare_legIdx_spec R hret (k := R.ret 0 + p) (by omega)
    (by omega)
  have hal2 : R.AliveTo ω (R.legIdx (R.ret 0 + p)) (R.ret 0 + (p + 1)) := by
    have := legCompare_alive_of_uStop R ω (j := p) (by omega)
    rwa [show R.ret 0 + p + 1 = R.ret 0 + (p + 1) by omega] at this
  have hpidx : R.ret 0 + (p + 1) - 1 = R.ret 0 + p := by omega
  have hGlt : ∀ i'', R.ret (i'' + 1) ≤ R.ret 0 + (p + 1) → ω ∈ Gj i'' := fun i'' hle =>
    hGj i'' (hret.lt_iff_lt.1 (lt_of_le_of_lt hle hpi))
  by_cases hE2 : EmpErr (R.datAt ω (R.legIdx (R.ret 0 + (p + 1) - 1)) (R.ret 0 + (p + 1))) m ρ₁
    (1 / 4)
  · by_cases hE1 : EmpErr (R.datAt ω (R.legIdx (R.ret 0 + (p + 1))) (R.ret 0 + (p + 1))) m ρ₁
      (1 / 4)
    · -- (6.1) leaves the band
      apply hMD
      refine ⟨R.legIdx (R.ret 0 + p), hi₂J, R.ret 0 + (p + 1), by omega, by omega, hal2, ?_⟩
      intro hMDt
      apply hfbad
      refine ⟨hE1, hE2, fun v hv hnr a => ?_⟩
      rw [show R.ret 0 + (p + 1) - R.ret 0 = p + 1 by omega] at hMDt
      have hnr' : ∀ j ∈ (R.legTrack Gr ω).ret, ¬ (v < j ∧ j < p + 1) := by
        intro j hj
        obtain ⟨i', hi', rfl⟩ := Finset.mem_image.1 hj
        exact hnr i' (Finset.mem_range.1 hi')
      have h := hMDt v (p + 1) hv le_rfl hnr' a
      have hΔ : 0 ≤ gridTime (R.leg 0).g (R.ret 0 + (p + 1)) -
          gridTime (R.leg 0).g (R.ret 0 + v) :=
        sub_nonneg.2 (chain_time_mono _ (by omega))
      change |Real.log ((R.datAt ω (R.legIdx (R.ret 0 + (p + 1) - 1)) (R.ret 0 + (p + 1))).mass a /
          (R.datAt ω (R.legIdx (R.ret 0 + v)) (R.ret 0 + v)).mass a) +
        (gridTime (R.leg 0).g (R.ret 0 + (p + 1)) - gridTime (R.leg 0).g (R.ret 0 + v))| ≤
        ηd * (1 + (gridTime (R.leg 0).g (R.ret 0 + (p + 1)) -
          gridTime (R.leg 0).g (R.ret 0 + v))) at h
      exact h.trans (mul_le_mul_of_nonneg_right hηd (by linarith))
    · -- (9.2) fails for the step datum: the failure of (18.4) on the leg in force
      apply hMR
      obtain ⟨hi₁J, hi₁lo, hi₁hi⟩ := legCompare_legIdx_spec R hret (k := R.ret 0 + (p + 1))
        (by omega) (by omega)
      have hal1 : R.AliveTo ω (R.legIdx (R.ret 0 + (p + 1))) (R.ret 0 + (p + 1)) :=
        legCompare_aliveTo_mono R (legCompare_alive_of_uStop R ω (j := p + 1) hpU) (by omega)
      refine ⟨R.legIdx (R.ret 0 + (p + 1)), hi₁J, R.ret 0 + (p + 1), hi₁lo, hi₁hi.le,
        fun i' hi' => hGlt i' ?_, hal1, fun hE => hE1 (i9_empErr_mono hE (hrate _ hi₁J))⟩
      exact (hret.monotone (show i' + 1 ≤ R.legIdx (R.ret 0 + (p + 1)) by omega)).trans hi₁lo
  · -- (9.2) fails for the incoming trace: the failure of (18.4) on the previous leg
    apply hMR
    refine ⟨R.legIdx (R.ret 0 + p), hi₂J, R.ret 0 + (p + 1), by omega, by omega,
      fun i' hi' => hGlt i' ?_, hal2, fun hE => hE2 ?_⟩
    · exact ((hret.monotone (show i' + 1 ≤ R.legIdx (R.ret 0 + p) by omega)).trans hi₂lo).trans
        (by omega)
    · rw [hpidx]
      exact i9_empErr_mono hE (hrate _ hi₂J)

/-- The track stopped at the incoming trace of node `k` has the data of the track below `k`. -/
private theorem legCompare_stop_dat (T : Spatial.Track l) {k j : ℕ} (h : j ≠ k) :
    (trackStopAt T k).dat j = T.dat j := by
  unfold trackStopAt
  exact Function.update_of_ne h _ _

/-- The track stopped at a node of a consistent track is consistent. -/
private theorem legCompare_stop_consistent {T : Spatial.Track l} (h : T.Consistent) (k : ℕ) :
    (trackStopAt T k).Consistent := by
  intro j hj
  by_cases hjk : j = k
  · subst hjk
    change T.pre j = Function.update T.dat j (T.pre j) j
    exact (Function.update_self (f := T.dat) j (T.pre j)).symm
  · rw [legCompare_stop_dat T hjk]
    exact h j hj

/-- (6.14) up to node `k` passes from a track to the track stopped at the incoming trace of a
later node `k' ≥ k`, with the same error (§6.2.1 [sc-B3-1]). -/
private theorem legCompare_stop_compare (T : Spatial.Track l) {e : ℝ} {k k' K : ℕ}
    (hkk : k ≤ k') (hk0 : 0 < k')
    (hkK : k ≤ K) (h : T.CompareHyp e K) : (trackStopAt T k').CompareHyp e k := by
  have hd : ∀ j, j < k' → (trackStopAt T k').dat j = T.dat j := fun j hj =>
    legCompare_stop_dat T (by omega)
  have hadm : ∀ t ≤ k, ∀ z, (trackStopAt T k').Admissible t z ↔ T.Admissible t z := by
    intro t ht z
    refine ⟨fun ⟨h1, h2⟩ => ⟨h1, fun j hj0 hjt => ?_⟩, fun ⟨h1, h2⟩ => ⟨h1, fun j hj0 hjt => ?_⟩⟩
    · have h := h2 j hj0 hjt
      rw [hd j (by omega)] at h
      exact h
    · rw [hd j (by omega)]
      exact h2 j hj0 hjt
  have hact : ∀ t ≤ k, ∀ z, (trackStopAt T k').action t z = T.action t z := by
    intro t ht z
    unfold Spatial.Track.action
    rw [hd 0 (by omega)]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hd j (by have := Finset.mem_range.1 hj; omega)]
    rfl
  have hmart : ∀ t ≤ k, ∀ w z, (trackStopAt T k').gridMart t w z = T.gridMart t w z := by
    intro t ht w z
    unfold Spatial.Track.gridMart
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hd j (by have := Finset.mem_range.1 hj; omega)]
    rfl
  have hjump : ∀ t ≤ k, ∀ w z, (trackStopAt T k').jumpPair t w z = T.jumpPair t w z := by
    intro t ht w z
    unfold Spatial.Track.jumpPair
    refine Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_range.1 (Finset.mem_filter.1 hj).1
    rw [hd j (by omega)]
    rfl
  intro t ht0 htk w z hw hz
  rw [hmart t htk, hjump t htk, hact t htk, hact t htk]
  exact h t ht0 (htk.trans hkK) w z ((hadm t htk w).1 hw) ((hadm t htk z).1 hz)

/-- The basic data of §6.1.3 up to node `k + 1` give them up to node `k` when the scale is
monotone along the nodes. -/
private theorem legCompare_basic_pred (T : Spatial.Track l) {m κm κp mlo mhi bin Bin J0 J60 : ℝ}
    {k : ℕ} (hm : 0 ≤ m) (hs : T.s k ≤ T.s (k + 1))
    (h : T.BasicHyp m κm κp mlo mhi bin Bin J0 J60 (k + 1)) :
    T.BasicHyp m κm κp mlo mhi bin Bin J0 J60 k := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨fun j hj => h1 j (by omega), fun j hj => h2 j (by omega), h3, le_trans ?_ h4, h5, h6⟩
  unfold Spatial.ellAt
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hm

/-- (6.1) up to node `k + 1` gives (6.1) up to node `k`. -/
private theorem legCompare_drift_pred (T : Spatial.Track l) {η : ℝ} {k : ℕ}
    (h : T.MassDrift η (k + 1)) : T.MassDrift η k :=
  fun v u hvu hu hr a => h v u hvu (by omega) hr a

/-- The returns (6.2) up to node `k + 1` with nonnegative errors give them up to node `k`. -/
private theorem legCompare_returns_pred (T : Spatial.Track l) {m κm κp d₀ Λ : ℝ} {lam : ℕ → ℝ}
    {k : ℕ} (hlam : ∀ j, 0 ≤ lam j) (h : T.Returns m κm κp d₀ Λ lam (k + 1)) :
    T.Returns m κm κp d₀ Λ lam k := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun j hj hj0 hjk => h1 j hj hj0 (by omega), h2, le_trans ?_ h3⟩
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j _ _ => hlam j
  simp only [Finset.mem_filter] at hj ⊢
  exact ⟨hj.1, hj.2.1, by omega⟩

omit [NeZero l] in
/-- A grid comparable at `(1/2, 2)` is comparable at `(κ₋, κ₊)` for `κ₋ ≤ 1/2 ≤ 2 ≤ κ₊`. -/
private theorem legCompare_comparable_mono (G : Spatial.CellGrid l) {κm κp ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (h1 : κm ≤ 1 / 2) (h2 : 2 ≤ κp) (hG : G.Comparable (1 / 2) 2 ℓ) :
    G.Comparable κm κp ℓ := by
  have key : ∀ {k : ℕ} (cz : ZMod l → Fin k), Spatial.ArcComparable cz (1 / 2) 2 ℓ →
      Spatial.ArcComparable cz κm κp ℓ := fun cz h i => by
    obtain ⟨a, len, h0, hl, hm, hlo, hhi⟩ := h i
    refine ⟨a, len, h0, hl, hm, ?_, ?_⟩
    · rcases hlo with h | h
      · exact Or.inl (le_trans (mul_le_mul_of_nonneg_right h1 hℓ) h)
      · exact Or.inr h
    · exact hhi.trans (mul_le_mul_of_nonneg_right h2 hℓ)
  exact ⟨key _ hG.1, key _ hG.2⟩

/-- The cell grids on the side-`L` torus form a countable type. -/
theorem legCompare_cellGrid_countable : Countable (Spatial.CellGrid l) := by
  refine Function.Injective.countable (f := fun G : Spatial.CellGrid l =>
    ((⟨G.k₁, G.cx⟩ : Σ k : ℕ, ZMod l → Fin k), (⟨G.k₂, G.cy⟩ : Σ k : ℕ, ZMod l → Fin k))) ?_
  rintro ⟨k₁, k₂, cx, cy⟩ ⟨k₁', k₂', cx', cy'⟩ h
  simp only [Prod.mk.injEq, Sigma.mk.injEq] at h
  obtain ⟨⟨rfl, h1⟩, ⟨rfl, h2⟩⟩ := h
  rw [eq_of_heq h1, eq_of_heq h2]

/-- The comparisons `LegComp` at the step datum of node `k` of a track, at every accuracy of `W`
(§9.2.4 [sc-B19-12], §6.1.3): from the node comparisons of each accuracy `w ∈ W` applied to the
track stopped at the incoming trace of node `k + 1`, whose basic data, (6.1) and returns (6.2)
hold up to `k + 1`, and from (6.14) for the track up to a node `K ≥ k + 1`. -/
private theorem legCompare_nodeComp {l : ℕ} [NeZero l]
    (κm κp mlo mhi bin Bin J0 J60 mlo' mhi' b' B' Cε : ℝ) (W : Finset ℝ) (hW : (1 : ℝ) ∈ W)
    (RsF e0F η0F Λ0F Rst : ℝ → ℝ) (hκ : κm ≤ 1 / 2 ∧ 2 ≤ κp)
    (hNC : ∀ w ∈ W, ∀ (T : Spatial.Track l) (m η Λ e : ℝ) (lam : ℕ → ℝ) (k : ℕ),
      T.Consistent → (∀ j < k, T.s j < T.s (j + 1)) → (∀ j < k, T.s (j + 1) - T.s j ≤ 1) →
      T.BasicHyp m κm κp mlo mhi bin Bin J0 J60 k → 0 ≤ η → η ≤ η0F w → T.MassDrift η k →
      0 ≤ Λ → Λ ≤ Λ0F w → T.Returns m κm κp 1 Λ lam k → 0 ≤ e → e ≤ e0F w →
      T.CompareHyp e k →
      ∀ d : RespData l, Spatial.SpatialData.ofResp d = T.dat k → 0 < d.h →
        ellOf d = Spatial.ellAt m (T.s k) → ∀ G : Spatial.CellGrid l,
          G.Comparable κm κp (ellOf d) →
          LegComp d (ellOf d) G κm κp mlo' mhi' b' B' Cε (fun _ => RsF w) {w})
    (hRst : ∀ w ∈ W, Rst w = RsF w) (T : Spatial.Track l) (m η Λ e : ℝ) (lam : ℕ → ℝ)
    (k K : ℕ) (hm : 0 ≤ m) (hcons : T.Consistent) (hs : ∀ j < k, T.s j < T.s (j + 1))
    (hs1 : ∀ j < k, T.s (j + 1) - T.s j ≤ 1) (hsk : T.s k ≤ T.s (k + 1))
    (hB : (trackStopAt T (k + 1)).BasicHyp m κm κp mlo mhi bin Bin J0 J60 (k + 1))
    (hη0 : 0 ≤ η) (hηW : ∀ w ∈ W, η ≤ η0F w) (hMD : (trackStopAt T (k + 1)).MassDrift η (k + 1))
    (hΛ0 : 0 ≤ Λ) (hΛW : ∀ w ∈ W, Λ ≤ Λ0F w) (hlam : ∀ j, 0 ≤ lam j)
    (hRet : (trackStopAt T (k + 1)).Returns m κm κp 1 Λ lam (k + 1)) (he0 : 0 ≤ e)
    (heW : ∀ w ∈ W, e ≤ e0F w) (hCH : T.CompareHyp e K) (hkK : k + 1 ≤ K) (d : RespData l)
    (hd : Spatial.SpatialData.ofResp d = T.dat k) (hh : 0 < d.h)
    (hℓ : ellOf d = Spatial.ellAt m (T.s k)) :
    ∀ G : Spatial.CellGrid l, G.Comparable (1 / 2) 2 (ellOf d) →
      LegComp d (ellOf d) G κm κp mlo' mhi' b' B' Cε Rst W := by
  have hcons' := legCompare_stop_consistent hcons (k + 1)
  have hB' := legCompare_basic_pred (trackStopAt T (k + 1)) hm hsk hB
  have hMD' := legCompare_drift_pred (trackStopAt T (k + 1)) hMD
  have hRet' := legCompare_returns_pred (trackStopAt T (k + 1)) hlam hRet
  have hCH' := legCompare_stop_compare T (Nat.le_succ k) (Nat.succ_pos k) (by omega) hCH
  have hd' : Spatial.SpatialData.ofResp d = (trackStopAt T (k + 1)).dat k := by
    rw [legCompare_stop_dat T (Nat.succ_ne_self k).symm]
    exact hd
  intro G hG
  have hℓ0 : 0 ≤ ellOf d := by unfold ellOf; positivity
  have hGκ := legCompare_comparable_mono G hℓ0 hκ.1 hκ.2 hG
  have hw : ∀ w ∈ W, LegComp d (ellOf d) G κm κp mlo' mhi' b' B' Cε (fun _ => RsF w) {w} :=
    fun w hw => hNC w hw (trackStopAt T (k + 1)) m η Λ e lam k hcons' hs hs1 hB' hη0 (hηW w hw)
      hMD' hΛ0 (hΛW w hw) hRet' he0 (heW w hw) hCH' d hd' hh hℓ G hGκ
  refine ⟨(hw 1 hW).1, fun w hwW => ?_⟩
  have h := (hw w hwW).2 w (Finset.mem_singleton_self w)
  rw [hRst w hwW]
  exact h

end Tools

/-! ### Measurable events -/

section CompMeas

variable {l : ℕ} [NeZero l] {Ω : Type*} [MeasurableSpace Ω]

/-- The cell form (9.1) of a grid is continuous in the test vector. -/
private theorem legCompare_form_cont (G : Spatial.CellGrid l) (c : Site l → ℝ) :
    Continuous fun f => G.form c f := by
  have hmean : ∀ I, Continuous fun f : Site l → ℝ => G.cellMean c f I := fun I => by
    unfold Spatial.CellGrid.cellMean
    refine Continuous.div_const (continuous_finsetSum _ fun a _ => ?_) _
    by_cases h : G.cell a = I
    · simp only [h, ite_true]
      fun_prop
    · simp only [h, ite_false]
      exact continuous_const
  unfold Spatial.CellGrid.form
  refine (continuous_finsetSum _ fun a _ => ?_).add
    (continuous_finsetSum _ fun I _ => continuous_finsetSum _ fun I' _ => ?_)
  · exact continuous_const.mul (((continuous_apply a).sub (hmean _)).pow 2)
  · by_cases h : G.Adj I I'
    · simp only [h, ite_true]
      exact ((hmean I).sub (hmean I')).pow 2
    · simp only [h, ite_false]
      exact continuous_const

/-- The cell masses of a grid are measurable in measurable masses. -/
private theorem legCompare_cellMass_meas (G : Spatial.CellGrid l) {c : Ω → Site l → ℝ}
    (hc : Measurable c) (I : Fin G.k₁ × Fin G.k₂) : Measurable fun ω => G.cellMass (c ω) I := by
  unfold Spatial.CellGrid.cellMass
  refine Finset.measurable_sum _ fun a _ => ?_
  by_cases h : G.cell a = I
  · simp only [h, ite_true]
    exact (measurable_pi_apply a).comp hc
  · simp only [h, ite_false]
    exact measurable_const

/-- The cell form (9.1) of a grid is measurable in measurable masses. -/
private theorem legCompare_form_meas (G : Spatial.CellGrid l) {c : Ω → Site l → ℝ}
    (hc : Measurable c) (f : Site l → ℝ) : Measurable fun ω => G.form (c ω) f := by
  have hca : ∀ a, Measurable fun ω => c ω a := fun a => (measurable_pi_apply a).comp hc
  have hmean : ∀ I, Measurable fun ω => G.cellMean (c ω) f I := fun I => by
    unfold Spatial.CellGrid.cellMean
    refine Measurable.div (Finset.measurable_sum _ fun a _ => ?_) (legCompare_cellMass_meas G hc I)
    by_cases h : G.cell a = I
    · simp only [h, ite_true]
      exact (hca a).mul_const _
    · simp only [h, ite_false]
      exact measurable_const
  unfold Spatial.CellGrid.form
  refine (Finset.measurable_sum _ fun a _ => ?_).add
    (Finset.measurable_sum _ fun I _ => Finset.measurable_sum _ fun I' _ => ?_)
  · exact (hca a).mul ((measurable_const.sub (hmean _)).pow_const 2)
  · by_cases h : G.Adj I I'
    · simp only [h, ite_true]
      exact ((hmean I).sub (hmean I')).pow_const 2
    · simp only [h, ite_false]
      exact measurable_const

/-- An event `p → Q(ω)` with a deterministic premise `p` is measurable when `Q` is under `p`. -/
private theorem legCompare_imp_meas {p : Prop} {Q : Ω → Prop} (h : p → MeasurableSet {ω | Q ω}) :
    MeasurableSet {ω | p → Q ω} := by
  by_cases hp : p
  · simpa only [hp, forall_const] using h hp
  · simp only [hp, IsEmpty.forall_iff, Set.ofPred_true, MeasurableSet.univ]

variable (m₀ β₀ : ℝ) {Gf : Ω → Matrix (Site l) (Site l) ℂ} {ν : Ω → Site l → ℂ}

/-- `D_ab` of (5.9) at a measurable family of states is measurable. -/
private theorem legCompare_D_meas (hG : Measurable Gf) (hν : Measurable ν) (a b : Site l) :
    Measurable fun ω => (uniform_dat m₀ β₀ Gf ν ω).D a b := by
  have hC : Measurable fun ω => (uniform_dat m₀ β₀ Gf ν ω).C a b :=
    (uniform_C_meas m₀ β₀ hG hν).eval_matrix
  have hc := uniform_mass_meas m₀ β₀ (G := Gf) hν
  have hca : ∀ a, Measurable fun ω => (uniform_dat m₀ β₀ Gf ν ω).mass a := fun a =>
    (measurable_pi_apply a).comp hc
  unfold RespData.D
  exact (hC.norm.pow_const 2).div ((measurable_const.mul (hca a)).mul (hca b))

/-- The Laplacian `𝓛` at a measurable family of states is measurable entrywise. -/
private theorem legCompare_Lap_meas (hG : Measurable Gf) (hν : Measurable ν) (a b : Site l) :
    Measurable fun ω => (uniform_dat m₀ β₀ Gf ν ω).Lap a b := by
  have hC : Measurable fun ω => (uniform_dat m₀ β₀ Gf ν ω).C a b :=
    (uniform_C_meas m₀ β₀ hG hν).eval_matrix
  have hc := uniform_mass_meas m₀ β₀ (G := Gf) hν
  unfold RespData.Lap RespData.T0
  simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases h : a = b
  · subst h
    simp only [ite_true]
    exact ((measurable_pi_apply a).comp hc).sub ((hC.norm.pow_const 2).div_const _)
  · simp only [h, ite_false]
    exact measurable_const.sub ((hC.norm.pow_const 2).div_const _)

/-- `‖M‖_{L²(c)} ≤ t` for measurable masses and a measurable matrix is a measurable event. -/
private theorem legCompare_l2c_meas {c : Ω → Site l → ℝ} {M : Ω → Matrix (Site l) (Site l) ℂ}
    (hc : Measurable c) (hM : ∀ a b, Measurable fun ω => M ω a b) (t : ℝ) :
    MeasurableSet {ω | Anderson2D.Warm.L2cLe (c ω) (M ω) t} := by
  have hca : ∀ a, Measurable fun ω => c ω a := fun a => (measurable_pi_apply a).comp hc
  unfold Anderson2D.Warm.L2cLe
  refine uniform_meas_forall (X := Site l → ℂ) _ _ (fun f => ?_) (fun f => ?_) (fun ω => ?_)
    (fun ω => ?_)
  · refine Finset.measurable_sum _ fun a _ => (hca a).mul ?_
    simp only [Matrix.mulVec, dotProduct]
    exact (Finset.measurable_sum _ fun b _ => (hM a b).mul_const _).norm.pow_const 2
  · exact measurable_const.mul (Finset.measurable_sum _ fun a _ => (hca a).mul_const _)
  · refine continuous_finsetSum _ fun a _ => continuous_const.mul ?_
    exact ((continuous_apply a).comp (continuous_const.matrix_mulVec continuous_id)).norm.pow 2
  · fun_prop

/-- The comparisons `LegComp` with the original entrance, on every grid `(1/2, 2)`-comparable at
the deterministic scale `ℓ`, at a measurable family of states, are a measurable event. -/
private theorem legCompare_legComp_meas (hG : Measurable Gf) (hν : Measurable ν)
    (ℓ κm κp mlo mhi b B Cε : ℝ) (Rst : ℝ → ℝ) (W : Finset ℝ) :
    MeasurableSet {ω | ∀ G : Spatial.CellGrid l, G.Comparable (1 / 2) 2 ℓ →
      LegComp (uniform_dat m₀ β₀ Gf ν ω) ℓ G κm κp mlo mhi b B Cε Rst W} := by
  classical
  have := legCompare_cellGrid_countable (l := l)
  have hc := uniform_mass_meas m₀ β₀ (G := Gf) hν
  have hca : ∀ a, Measurable fun ω => (uniform_dat m₀ β₀ Gf ν ω).mass a := fun a =>
    (measurable_pi_apply a).comp hc
  have hP : ∀ a b, Measurable fun ω => (uniform_dat m₀ β₀ Gf ν ω).P a b := fun a b =>
    (hca b).mul (legCompare_D_meas m₀ β₀ hG hν a b)
  have hlap : ∀ f, Measurable fun ω => lapForm (uniform_dat m₀ β₀ Gf ν ω) f := fun f => by
    unfold lapForm
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum _ fun a _ => measurable_const.mul
      (Finset.measurable_sum _ fun b _ => (legCompare_Lap_meas m₀ β₀ hG hν a b).mul_const _)
  have hlapc : ∀ ω, Continuous fun f => lapForm (uniform_dat m₀ β₀ Gf ν ω) f := fun ω => by
    unfold lapForm
    exact continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  -- the first clause: masses and form bounds on every comparable grid
  have h1 : MeasurableSet {ω | ∀ G' : Spatial.CellGrid l, G'.Comparable κm κp ℓ →
      (∀ I, mlo ≤ G'.cellMass (uniform_dat m₀ β₀ Gf ν ω).mass I ∧
        G'.cellMass (uniform_dat m₀ β₀ Gf ν ω).mass I ≤ mhi) ∧
      FormBounds (uniform_dat m₀ β₀ Gf ν ω) G' b B} := by
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun G' => legCompare_imp_meas fun _ => ?_
    rw [Set.ofPred_and, Set.ofPred_forall]
    refine (MeasurableSet.iInter fun I => ?_).inter ?_
    · rw [Set.ofPred_and]
      exact (measurableSet_le measurable_const (legCompare_cellMass_meas G' hc I)).inter
        (measurableSet_le (legCompare_cellMass_meas G' hc I) measurable_const)
    · unfold FormBounds
      simp only [forall_and, Set.ofPred_and]
      exact (uniform_meas_forall _ _ (fun f => (legCompare_form_meas G' hc f).const_mul b) hlap
        (fun ω => (legCompare_form_cont G' _).const_mul b) hlapc).inter
        (uniform_meas_forall _ _ hlap (fun f => (legCompare_form_meas G' hc f).const_mul B) hlapc
          (fun ω => (legCompare_form_cont G' _).const_mul B))
  -- the compactness (9.7) at one accuracy
  have h2 : ∀ (G : Spatial.CellGrid l) (w : ℝ), MeasurableSet {ω |
      Compact (uniform_dat m₀ β₀ Gf ν ω) G (1 / 24) Cε w (Rst w)} := by
    intro G w
    unfold Compact
    rw [Set.ofPred_and]
    refine MeasurableSet.inter ?_ ?_
    · refine uniform_meas_forall _ _ (fun f => ?_) (fun f => ?_) (fun ω => ?_) (fun ω => ?_)
      · exact Finset.measurable_sum _ fun a _ => ((hca a).mul_const _).mul
          (Finset.measurable_sum _ fun b _ => (hP a b).mul_const _)
      · exact (measurable_const.mul (Finset.measurable_sum _ fun a _ => (hca a).mul_const _)).add
          (measurable_const.mul (Finset.measurable_sum _ fun I _ =>
            (Finset.measurable_sum _ fun a _ => (hca a).mul_const _).pow_const 2))
      · fun_prop
      · fun_prop
    · -- the cut at `ρ ≥ R` reads `R` only through the finite set of pairs it keeps
      set pat : ℝ → Finset (Site l × Site l) := fun R => Finset.univ.filter fun p =>
        R ≤ (torusDist p.1 p.2 : ℝ) * Real.sqrt (β₀ / m₀) with hpat
      have e : {ω | FarCut (uniform_dat m₀ β₀ Gf ν ω) w (Rst w)} =
          ⋂ (S : Finset (Site l × Site l)) (_ : ∃ R, Rst w ≤ R ∧ pat R = S),
            {ω | Anderson2D.Warm.L2cLe (uniform_dat m₀ β₀ Gf ν ω).mass (Matrix.of fun a b =>
              (((if (a, b) ∈ S then (uniform_dat m₀ β₀ Gf ν ω).P a b else 0 : ℝ)) : ℂ)) w} := by
        ext ω
        simp only [FarCut, Set.mem_ofPred_eq, Set.mem_iInter]
        constructor
        · rintro h S ⟨R, hR, rfl⟩
          have hR' := h R hR
          convert hR' using 4 with a b
          simp only [hpat, Finset.mem_filter, Finset.mem_univ, true_and]
          rfl
        · intro h R hR
          have hR' := h (pat R) ⟨R, hR, rfl⟩
          convert hR' using 4 with a b
          simp only [hpat, Finset.mem_filter, Finset.mem_univ, true_and]
          rfl
      rw [e]
      refine MeasurableSet.iInter fun S => MeasurableSet.iInter fun _ => ?_
      refine legCompare_l2c_meas hc (fun a b => ?_) w
      simp only [Matrix.of_apply]
      by_cases h : (a, b) ∈ S
      · simp only [h, ite_true]
        exact Complex.measurable_ofReal.comp (hP a b)
      · simp only [h, ite_false]
        exact measurable_const
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun G => legCompare_imp_meas fun _ => ?_
  unfold LegComp
  rw [Set.ofPred_and]
  refine h1.inter ?_
  simp only [Set.ofPred_forall]
  exact Finset.measurableSet_biInter _ fun w _ => h2 G w

/-- The cell mean is continuous in the test vector. -/
private theorem legCompare_mean_cont (G : Spatial.CellGrid l) (c : Site l → ℝ)
    (I : Fin G.k₁ × Fin G.k₂) : Continuous fun f : Site l → ℝ => G.cellMean c f I := by
  unfold Spatial.CellGrid.cellMean
  refine Continuous.div_const (continuous_finsetSum _ fun a _ => ?_) _
  by_cases h : G.cell a = I
  · simp only [h, ite_true]
    fun_prop
  · simp only [h, ite_false]
    exact continuous_const

/-- The cell mean is measurable in measurable masses. -/
private theorem legCompare_mean_meas (G : Spatial.CellGrid l) {c : Ω → Site l → ℝ}
    (hc : Measurable c) (f : Site l → ℝ) (I : Fin G.k₁ × Fin G.k₂) :
    Measurable fun ω => G.cellMean (c ω) f I := by
  unfold Spatial.CellGrid.cellMean
  refine Measurable.div (Finset.measurable_sum _ fun a _ => ?_) (legCompare_cellMass_meas G hc I)
  by_cases h : G.cell a = I
  · simp only [h, ite_true]
    exact ((measurable_pi_apply a).comp hc).mul_const _
  · simp only [h, ite_false]
    exact measurable_const

/-- (6.2) at two measurable families of states is a measurable event. -/
private theorem legCompare_returnHyp_meas (G : Spatial.CellGrid l)
    {Gf' : Ω → Matrix (Site l) (Site l) ℂ} {ν' : Ω → Site l → ℂ} (hG : Measurable Gf)
    (hν : Measurable ν) (hG' : Measurable Gf') (hν' : Measurable ν') (c : ℝ) :
    MeasurableSet {ω | G.ReturnHyp (Spatial.SpatialData.ofResp (uniform_dat m₀ β₀ Gf ν ω))
      (Spatial.SpatialData.ofResp (uniform_dat m₀ β₀ Gf' ν' ω)) c} := by
  have hc := uniform_mass_meas m₀ β₀ (G := Gf) hν
  have hc' := uniform_mass_meas m₀ β₀ (G := Gf') hν'
  have hca : ∀ a, Measurable fun ω => (uniform_dat m₀ β₀ Gf ν ω).mass a := fun a =>
    (measurable_pi_apply a).comp hc
  have hca' : ∀ a, Measurable fun ω => (uniform_dat m₀ β₀ Gf' ν' ω).mass a := fun a =>
    (measurable_pi_apply a).comp hc'
  have hL : ∀ {G₀ : Ω → Matrix (Site l) (Site l) ℂ} {ν₀ : Ω → Site l → ℂ}, Measurable G₀ →
      Measurable ν₀ → ∀ a b, Measurable fun ω =>
        (Spatial.SpatialData.ofResp (uniform_dat m₀ β₀ G₀ ν₀ ω)).Lap a b := by
    intro G₀ ν₀ h1 h2 a b
    have hm : ∀ a, Measurable fun ω => (uniform_dat m₀ β₀ G₀ ν₀ ω).mass a := fun a =>
      (measurable_pi_apply a).comp (uniform_mass_meas m₀ β₀ (G := G₀) h2)
    have hD := legCompare_D_meas m₀ β₀ h1 h2 a b
    simp only [Spatial.SpatialData.Lap, Spatial.SpatialData.ofResp, Matrix.sub_apply,
      Matrix.of_apply, Matrix.diagonal_apply]
    by_cases h : a = b
    · subst h
      simp only [ite_true]
      exact (hm a).sub (((hm a).mul hD).mul (hm a))
    · simp only [h, ite_false]
      exact measurable_const.sub (((hm a).mul hD).mul (hm b))
  have hJ : ∀ f a, Measurable fun ω => G.jumpMap (uniform_dat m₀ β₀ Gf ν ω).mass
      (uniform_dat m₀ β₀ Gf' ν' ω).mass f a := by
    intro f a
    unfold Spatial.CellGrid.jumpMap
    have h1 := legCompare_mean_meas G hc' f (G.cell a)
    exact h1.add (((hca' a).sqrt.div (hca a).sqrt).mul (measurable_const.sub h1))
  have hJc : ∀ ω, Continuous fun f => G.jumpMap (uniform_dat m₀ β₀ Gf ν ω).mass
      (uniform_dat m₀ β₀ Gf' ν' ω).mass f := by
    intro ω
    refine continuous_pi fun a => ?_
    unfold Spatial.CellGrid.jumpMap
    have h1 := legCompare_mean_cont G (uniform_dat m₀ β₀ Gf' ν' ω).mass (G.cell a)
    exact h1.add (continuous_const.mul ((continuous_apply a).sub h1))
  unfold Spatial.CellGrid.ReturnHyp
  rw [Set.ofPred_and, Set.ofPred_forall]
  refine MeasurableSet.inter (MeasurableSet.iInter fun I => ?_) ?_
  · refine measurableSet_le (Finset.measurable_sum _ fun a _ => ?_).sqrt measurable_const
    by_cases h : G.cell a = I
    · simp only [h, ite_true]
      exact ((hca' a).sqrt.sub (hca a).sqrt).pow_const 2
    · simp only [h, ite_false]
      exact measurable_const
  · refine uniform_meas_forall _ _ (fun f => ?_) (fun f => ?_) (fun ω => ?_) (fun ω => ?_)
    · refine continuous_abs.measurable.comp (Measurable.sub ?_ ?_)
      · unfold Spatial.SpatialData.energy
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.measurable_sum _ fun a _ => measurable_const.mul
          (Finset.measurable_sum _ fun b _ => (hL hG' hν' a b).mul_const _)
      · unfold Spatial.SpatialData.energy
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.measurable_sum _ fun a _ => (hJ f a).mul
          (Finset.measurable_sum _ fun b _ => (hL hG hν a b).mul (hJ f b))
    · exact (legCompare_form_meas G hc' f).const_mul c
    · refine continuous_abs.comp (Continuous.sub ?_ ?_)
      · unfold Spatial.SpatialData.energy
        exact continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
      · unfold Spatial.SpatialData.energy
        exact (hJc ω).dotProduct (continuous_const.matrix_mulVec (hJc ω))
    · exact (legCompare_form_cont G _).const_mul c

end CompMeas

section RunMeas

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

omit [NeZero l] in
/-- The draw of step `k` at a site is measurable for the past at any node `K > k`. -/
private theorem legCompare_draw_meas (k K : ℕ) (hk : k < K) (y : Site l) :
    Measurable[gridPast K] fun ω : GridSpace (Site l) n Ωs => drawAt ω k y := by
  by_cases hn : k < n
  · have e : (fun ω : GridSpace (Site l) n Ωs => drawAt ω k y) = fun ω => ω.2.1 ⟨k, hn⟩ y := by
      funext ω
      simp [drawAt, hn]
    rw [e]
    have h : Measurable[gridPast K] fun ω : GridSpace (Site l) n Ωs => ω.2.1 ⟨k, hn⟩ :=
      Measurable.of_comap_le (le_sup_of_le_right (le_iSup₂_of_le ⟨k, hn⟩ hk le_rfl))
    exact (measurable_pi_apply y).comp h
  · have e : (fun ω : GridSpace (Site l) n Ωs => drawAt ω k y) = fun _ => 0 := by
      funext ω
      simp [drawAt, hn]
    rw [e]
    exact measurable_const

/-- The frozen potential of a run with a measurable base and start is adapted. -/
private theorem legCompare_state_adapted (r : Run l n Ωs) (hγ : 0 < r.γ) (hB : r.BaseOK)
    (hz : Measurable[gridPast r.k₀] r.z₀) (m : ℕ) :
    Measurable[gridPast (r.k₀ + m)] (fun ω => (r.st ω m).2) := by
  classical
  have hθ : ∀ m, Measurable[gridPast (r.k₀ + m)] fun ω =>
      (⟨r.H0 ω, hB.2 ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}) := fun m =>
    (hB.1.mono (gridPast_mono (Nat.le_add_right _ _)) le_rfl).subtype_mk
  have hguard := fun k => stopRun_guard_measurable (l := l) r.E r.γ hγ r.gp.q r.gp.J r.gp.Ac
    r.gp.KV r.gp.K40 ((l : ℝ) ^ 2) 40 r.g k
  have hgd : ∀ m, Measurable[gridPast (r.k₀ + m)] (fun ω => (r.st ω m).2) →
      MeasurableSet[gridPast (r.k₀ + m)] {ω | (r.st ω m).2 ∈ r.guard ω (r.k₀ + m)} :=
    fun m hZ => ((hθ m).prodMk hZ) (hguard (r.k₀ + m))
  have key : ∀ m, Measurable[gridPast (r.k₀ + m)] (fun ω => (r.st ω m).2) ∧
      MeasurableSet[gridPast (r.k₀ + m)] {ω | (r.st ω m).1 = true} := by
    intro m
    induction m with
    | zero => exact ⟨hz, @MeasurableSet.const _ (gridPast (r.k₀ + 0)) (true = true)⟩
    | succ m ih =>
      have hle : gridPast (ι := Site l) (n := n) (Ωs := Ωs) (r.k₀ + m) ≤
          gridPast (r.k₀ + (m + 1)) := gridPast_mono (Nat.le_succ _)
      have hg := hgd m ih.1
      let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + (m + 1))
      have hZ : Measurable (fun ω => (r.st ω m).2) := ih.1.mono hle le_rfl
      have hdraw : Measurable (fun ω : GridSpace (Site l) n Ωs => drawAt ω (r.k₀ + m)) :=
        Measurable.of_eval fun y =>
          legCompare_draw_meas (n := n) (Ωs := Ωs) (r.k₀ + m) (r.k₀ + (m + 1)) (by omega) y
      have hbox : MeasurableSet
          {ω : GridSpace (Site l) n Ωs | ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x} := by
        rw [Set.ofPred_forall]
        exact MeasurableSet.iInter fun y =>
          measurableSet_le (continuous_abs.measurable.comp ((measurable_pi_apply y).comp hdraw))
            measurable_const
      have hstep : MeasurableSet {ω | (r.st ω m).1 = true ∧
          (r.st ω m).2 ∈ r.guard ω (r.k₀ + m) ∧ ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x} :=
        (hle _ ih.2).inter ((hle _ hg).inter hbox)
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
  exact (key m).1

/-- The resolvent of the state of a run at relative node `j` is measurable for the past at
`k₀ + j`. -/
theorem legCompare_datG_meas (r : Run l n Ωs) (gp : GuardPar) (aH Ng N0 AF D : ℝ)
    (h : RunHyps r gp aH Ng N0 AF D) (j : ℕ) :
    Measurable[gridPast (r.k₀ + j)] fun ω => (r.dat ω j).G := by
  have hγ : 0 < r.γ := h.2.2.2.2.1.1
  obtain ⟨-, -, hG⟩ := rootField_smooth' (l := l) r.E r.γ hγ
  have hB := h.2.1
  have hθ : Measurable[gridPast (r.k₀ + j)] fun ω =>
      (⟨r.H0 ω, hB.2 ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}) :=
    (hB.1.mono (gridPast_mono (Nat.le_add_right _ _)) le_rfl).subtype_mk
  have hst := legCompare_state_adapted r hγ hB h.2.2.1 j
  have hc := hG.comp (hθ.prodMk (hst.prodMk (measurable_const (a := r.t j))))
  exact hc

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The state of a run with `γ > 0` has `h = β/𝔪 > 0`. -/
private theorem legCompare_dat_h (r : Run l n Ωs) (hγ : 0 < r.γ) (ω : GridSpace (Site l) n Ωs)
    (j : ℕ) : 0 < (r.dat ω j).h := by
  change 0 < remVar r.γ (r.t j) / (1 / r.γ)
  unfold remVar
  positivity

/-- The time of node `j` of leg `i` is the grid time of the absolute node `ret i + j`. -/
private theorem legCompare_leg_t (R : LegRun l n Ωs) (hR : R.OK) (i j : ℕ) :
    (R.leg i).t j = gridTime (R.leg 0).g (R.ret i + j) := by
  unfold Run.t
  rw [(hR.2.2.1 i).2.2.2.1, hR.2.1 i]

/-- The comparisons `LegComp` at every node `j < ret (p + 1) − ret p` of a leg `p < J` reached
before the joint stop (§9.2.4 [sc-B19-12], §18.2 [re:uniform]), at every accuracy of `W` and on
every grid `(1/2, 2)`-comparable at the node scale: from the node comparisons of §6.1.3 applied to
the track of the legs stopped at the incoming trace of node `ret p − ret 0 + j + 1`, given the
basic data, (6.1) with tolerance `η₀` and the returns (6.2) of the stopped tracks up to the
incoming trace of `ret (p + 1)`, and (6.14) with error `e₀` up to `ret (p + 1)`. -/
private theorem legCompare_trk
    (κm κp mlo mhi bin Bin J0 J60 mlo' mhi' b' B' Cε η₀ Λ e₀ : ℝ) (W : Finset ℝ)
    (hW : (1 : ℝ) ∈ W) (RsF e0F η0F Λ0F Rst : ℝ → ℝ) (hκ : 0 < κm ∧ κm ≤ 1 / 4 ∧ 4 ≤ κp)
    (hNC : ∀ w ∈ W, ∀ (T : Spatial.Track l) (m η Λ e : ℝ) (lam : ℕ → ℝ) (k : ℕ),
      T.Consistent → (∀ j < k, T.s j < T.s (j + 1)) → (∀ j < k, T.s (j + 1) - T.s j ≤ 1) →
      T.BasicHyp m κm κp mlo mhi bin Bin J0 J60 k → 0 ≤ η → η ≤ η0F w → T.MassDrift η k →
      0 ≤ Λ → Λ ≤ Λ0F w → T.Returns m κm κp 1 Λ lam k → 0 ≤ e → e ≤ e0F w →
      T.CompareHyp e k →
      ∀ d : RespData l, Spatial.SpatialData.ofResp d = T.dat k → 0 < d.h →
        ellOf d = Spatial.ellAt m (T.s k) → ∀ G : Spatial.CellGrid l,
          G.Comparable κm κp (ellOf d) →
          LegComp d (ellOf d) G κm κp mlo' mhi' b' B' Cε (fun _ => RsF w) {w})
    (hRst : ∀ w ∈ W, Rst w = RsF w) (hη₀ : 0 ≤ η₀) (hηW : ∀ w ∈ W, η₀ ≤ η0F w) (hΛ0 : 0 ≤ Λ)
    (hΛW : ∀ w ∈ W, Λ ≤ Λ0F w) (he₀ : 0 ≤ e₀) (heW : ∀ w ∈ W, e₀ ≤ e0F w)
    (R : LegRun l n Ωs) (hR : R.OK) (hγ : 0 < (R.leg 0).γ) (Gr : ℕ → Spatial.CellGrid l)
    (lam : ℕ → ℝ) (hlam : ∀ j, 0 ≤ lam j) (ω : GridSpace (Site l) n Ωs) (p : ℕ)
    (hp : p < R.J) (hreach : R.ret (p + 1) - R.ret 0 ≤ R.uStop ω)
    (hcons : (R.legTrack Gr ω).Consistent)
    (hsn : ∀ j, R.ret 0 + j < n → (R.legTrack Gr ω).s j < (R.legTrack Gr ω).s (j + 1) ∧
      (R.legTrack Gr ω).s (j + 1) - (R.legTrack Gr ω).s j ≤ 1)
    (hB : ∀ k, R.ret 0 + k ≤ R.ret (p + 1) → (trackStopAt (R.legTrack Gr ω) k).BasicHyp
      (1 / (R.leg 0).γ) κm κp mlo mhi bin Bin J0 J60 k)
    (hMD : ∀ k, R.ret 0 + k ≤ R.ret (p + 1) →
      (trackStopAt (R.legTrack Gr ω) k).MassDrift η₀ k)
    (hRet : ∀ k, R.ret 0 + k ≤ R.ret (p + 1) →
      (trackStopAt (R.legTrack Gr ω) k).Returns (1 / (R.leg 0).γ) κm κp 1 Λ lam k)
    (hCH : (R.legTrack Gr ω).CompareHyp e₀ (R.ret (p + 1) - R.ret 0)) :
    ∀ j < R.ret (p + 1) - R.ret p, ∀ G : Spatial.CellGrid l,
      G.Comparable (1 / 2) 2 (Spatial.ellAt (1 / (R.leg 0).γ) ((R.leg p).t j)) →
      LegComp ((R.leg p).dat ω j) (Spatial.ellAt (1 / (R.leg 0).γ) ((R.leg p).t j)) G κm κp
        mlo' mhi' b' B' Cε Rst W := by
  intro j hj G hG
  have hret : StrictMono R.ret := hR.1
  have h0p : R.ret 0 ≤ R.ret p := hret.monotone (Nat.zero_le _)
  have hpp : R.ret p < R.ret (p + 1) := hret (Nat.lt_succ_self p)
  have hU : R.uStop ω ≤ min (R.ret (R.J + 1)) n - R.ret 0 := by
    unfold LegRun.uStop
    exact firstBad_le _ _ _
  have hn : R.ret (p + 1) ≤ n := by
    have := min_le_right (R.ret (R.J + 1)) n
    omega
  obtain ⟨k, hkd⟩ : ∃ k, k = R.ret p - R.ret 0 + j := ⟨_, rfl⟩
  have hk : R.ret 0 + k = R.ret p + j := by omega
  have hk1 : k + 1 ≤ R.ret (p + 1) - R.ret 0 := by omega
  have hs : ∀ j' < k, (R.legTrack Gr ω).s j' < (R.legTrack Gr ω).s (j' + 1) :=
    fun j' hj' => (hsn j' (by omega)).1
  have hs1 : ∀ j' < k, (R.legTrack Gr ω).s (j' + 1) - (R.legTrack Gr ω).s j' ≤ 1 :=
    fun j' hj' => (hsn j' (by omega)).2
  have hsk : (R.legTrack Gr ω).s k ≤ (R.legTrack Gr ω).s (k + 1) := (hsn k (by omega)).1.le
  have hidx : R.legIdx (R.ret 0 + k) = p := legCompare_legIdx_eq R hret hp.le (by omega) (by omega)
  have hdat : (R.leg p).dat ω j = R.datAt ω p (R.ret p + j) := by
    unfold LegRun.datAt
    rw [Nat.add_sub_cancel_left]
  have hd : Spatial.SpatialData.ofResp ((R.leg p).dat ω j) = (R.legTrack Gr ω).dat k := by
    change _ = Spatial.SpatialData.ofResp (R.datAt ω (R.legIdx (R.ret 0 + k)) (R.ret 0 + k))
    rw [hidx, hk, hdat]
  have hγp : 0 < (R.leg p).γ := by rw [(hR.2.2.1 p).2.1]; exact hγ
  have hh : 0 < ((R.leg p).dat ω j).h := legCompare_dat_h (R.leg p) hγp ω j
  have hℓt : ellOf ((R.leg p).dat ω j) = Spatial.ellAt (1 / (R.leg 0).γ) ((R.leg p).t j) := by
    rw [hdat, uniform_ellOf_datAt R hR hγ (Nat.le_add_right _ _), legCompare_leg_t R hR]
  have hℓ : ellOf ((R.leg p).dat ω j) =
      Spatial.ellAt (1 / (R.leg 0).γ) ((R.legTrack Gr ω).s k) := by
    rw [hℓt, legCompare_leg_t R hR]
    change _ = Spatial.ellAt (1 / (R.leg 0).γ) (gridTime (R.leg 0).g (R.ret 0 + k))
    rw [hk]
  rw [← hℓt] at hG ⊢
  exact legCompare_nodeComp κm κp mlo mhi bin Bin J0 J60 mlo' mhi' b' B' Cε W hW RsF e0F η0F Λ0F
    Rst ⟨by linarith [hκ.2.1], by linarith [hκ.2.2]⟩ hNC hRst (R.legTrack Gr ω)
    (1 / (R.leg 0).γ) η₀ Λ e₀ lam k (R.ret (p + 1) - R.ret 0) (by positivity) hcons hs hs1 hsk
    (hB (k + 1) (by omega)) hη₀ hηW (hMD (k + 1) (by omega)) hΛ0 hΛW hlam
    (hRet (k + 1) (by omega)) he₀ heW hCH hk1 _ hd hh hℓ G hG

/-- The premises of the node comparisons along leg `p < J` (§6.1.3, §6.2.1 [sc-B3-1], §18.2
[re:uniform]): with the leg in force active and the band (9.2), (6.1) of tolerance `η₀/2` at every
node before `ret (p + 1)`, the one-step bound with `3ε ≤ log 2` and `4ε ≤ η₀`, the warm entrance,
and no forbidden return among `1, …, p`, the track of the legs stopped at the incoming trace of
any node `k` with `ret 0 + k ≤ ret (p + 1)` has the basic data, (6.1) with tolerance `η₀` and
the returns (6.2) with gap `1`. -/
private theorem legCompare_stopHyps (R : LegRun l n Ωs) (hR : R.OK) (hγ : 0 < (R.leg 0).γ)
    (Gr : ℕ → Spatial.CellGrid l) (ω : GridSpace (Site l) n Ωs) (m : ℂ)
    (ρ₁ η₀ ε tw qin εi Kf Cm ym ρ₀ b B κm κp Λ : ℝ) (G0 : Spatial.CellGrid l)
    (low : Finset ℕ) (K : ℕ → ℝ) (lam : ℕ → ℝ) (Bd : ℕ → Set (GridSpace (Site l) n Ωs))
    (p : ℕ) (hp : p < R.J) (hκ : 0 < κm ∧ κm ≤ 1 / 4 ∧ 4 ≤ κp) (hρ₁ : 0 < ρ₁ ∧ ρ₁ ≤ κm)
    (hym : 1 ≤ ym) (hγ1 : 1 ≤ ρ₁ * (1 / (R.leg 0).γ)) (hγ2 : 2 ≤ 1 / (R.leg 0).γ)
    (hlog : Real.log (1 / (R.leg 0).γ) ≤ gridTime (R.leg 0).g (R.ret R.J))
    (hTJ : gridTime (R.leg 0).g (R.ret R.J) ≤ pVol l / 100) (hl2 : 2 ≤ (l : ℝ))
    (hε0 : 0 ≤ ε) (hε3 : 3 * ε ≤ Real.log 2) (hε2 : 2 * ε ≤ η₀ / 2)
    (hact : ∀ j < R.ret (p + 1) - R.ret 0, R.ActAt ω j)
    (hband : ∀ j < R.ret (p + 1) - R.ret 0, uniform_band R m ρ₁ (η₀ / 2) j ω)
    (hstep : ∀ j, R.ActAt ω j →
      0 ≤ (R.legTrack Gr ω).s (j + 1) - (R.legTrack Gr ω).s j ∧
      (R.legTrack Gr ω).s (j + 1) - (R.legTrack Gr ω).s j ≤ ε ∧
      (∀ a, |Real.log (((R.legTrack Gr ω).pre (j + 1)).c a / ((R.legTrack Gr ω).dat j).c a) +
        ((R.legTrack Gr ω).s (j + 1) - (R.legTrack Gr ω).s j)| ≤ 2 * ε) ∧
      ((R.legTrack Gr ω).dat j).IsMarkov ∧ ((R.legTrack Gr ω).pre (j + 1)).IsMarkov)
    (hent : EntranceLow (R.datAt ω 0 (R.ret 0)) tw qin εi Kf Cm ym m ρ₀ (1 / 8) b B κm κp G0
      low K ∧ ∀ a, ‖(R.datAt ω 0 (R.ret 0)).ν a - m‖ ≤ 1 / 8)
    (hroot : (((R.leg 0).st ω 0).2, (R.leg 0).t 0) ∈
      rootDomain' ((R.leg 0).H0 ω) (R.leg 0).E (R.leg 0).γ)
    (hRS : RealSym ((R.leg 0).H0 ω)) (hlow : 0 ∈ low ∧ 60 ∈ low)
    (hcons : (R.legTrack Gr ω).Consistent) (hlam : ∀ j, 0 ≤ lam j)
    (hsum : ∑ j ∈ (R.legTrack Gr ω).ret, lam j ≤ Λ)
    (hGr : ∀ i < R.J, (Gr (R.ret (i + 1) - R.ret 0)).Comparable κm κp
      (Spatial.ellAt (1 / (R.leg 0).γ)
        (gridTime (R.leg 0).g (R.ret 0 + (R.ret (i + 1) - R.ret 0)))))
    (hgap : ∀ i i', i < R.J → i' < R.J → i < i' →
      1 ≤ gridTime (R.leg 0).g (R.ret 0 + (R.ret (i' + 1) - R.ret 0)) -
        gridTime (R.leg 0).g (R.ret 0 + (R.ret (i + 1) - R.ret 0)))
    (hfree : ∀ i, 1 ≤ i → i ≤ p → ω ∉ Bd i)
    (hRH : ∀ i < R.J, ω ∉ Bd (i + 1) →
      EmpErr (R.datAt ω (R.legIdx (R.ret 0 + (R.ret (i + 1) - R.ret 0) - 1))
        (R.ret 0 + (R.ret (i + 1) - R.ret 0))) m ρ₁ (1 / 4) →
      (Gr (R.ret (i + 1) - R.ret 0)).ReturnHyp ((R.legTrack Gr ω).pre (R.ret (i + 1) - R.ret 0))
        ((R.legTrack Gr ω).dat (R.ret (i + 1) - R.ret 0)) (lam (R.ret (i + 1) - R.ret 0))) :
    (∀ k, R.ret 0 + k ≤ R.ret (p + 1) → (trackStopAt (R.legTrack Gr ω) k).BasicHyp
      (1 / (R.leg 0).γ) κm κp (9 / 32 * ρ₁ ^ 2) (2 * (Cm + 1) ^ 2 * (2 * κp + 1) ^ 2) b B
      (K 0) (K 60) k) ∧
    (∀ k, R.ret 0 + k ≤ R.ret (p + 1) → (trackStopAt (R.legTrack Gr ω) k).MassDrift η₀ k) ∧
    (∀ k, R.ret 0 + k ≤ R.ret (p + 1) →
      (trackStopAt (R.legTrack Gr ω) k).Returns (1 / (R.leg 0).γ) κm κp 1 Λ lam k) := by
  have hret : StrictMono R.ret := hR.1
  have hpJ : R.ret (p + 1) ≤ R.ret R.J := hret.monotone hp
  have hB : ∀ k, R.ret 0 + k ≤ R.ret (p + 1) → (trackStopAt (R.legTrack Gr ω) k).BasicHyp
      (1 / (R.leg 0).γ) κm κp (9 / 32 * ρ₁ ^ 2) (2 * (Cm + 1) ^ 2 * (2 * κp + 1) ^ 2) b B
      (K 0) (K 60) k := fun k hk =>
    uniform_stop_basic R hR hγ Gr ω k m ρ₁ (η₀ / 2) ε tw qin εi Kf Cm ym ρ₀ b B κm κp G0 low K
      hκ hρ₁ hym hγ1 hγ2 hlog hTJ hl2 hε3 (hk.trans hpJ) (fun j hj => hact j (by omega))
      (fun j hj => hband j (by omega)) hstep hent hroot hRS hlow
  refine ⟨hB, fun k hk => ?_, fun k hk => ?_⟩
  · have h := uniform_stop_drift R Gr ω k m ρ₁ (η₀ / 2) ε hε0 hε2 hcons
      (fun j hj => hact j (by omega)) (fun j hj => hband j (by omega)) hstep
    rwa [show 2 * (η₀ / 2) = η₀ by ring] at h
  · have hM := ((hB k hk).1 k le_rfl).2
    refine uniform_stop_returns R hret Gr ω k m ρ₁ (η₀ / 2) κm κp 1 Λ lam Bd hlam hsum hGr hgap
      (fun i hi hlt => hfree i hi ?_) (fun j hj => hband j (by omega)) hRH hM.1
    by_contra hcon
    have := hret.monotone (show p + 1 ≤ i by omega)
    omega

/-- The comparisons at the incoming trace of the return `p + 1` reached before the joint stop, from
the track stopped there. -/
private theorem legCompare_trk_end
    (κm κp mlo mhi bin Bin J0 J60 mlo' mhi' b' B' Cε η₀ Λ e₀ : ℝ) (W : Finset ℝ)
    (hW : (1 : ℝ) ∈ W) (RsF e0F η0F Λ0F Rst : ℝ → ℝ) (hκ : 0 < κm ∧ κm ≤ 1 / 4 ∧ 4 ≤ κp)
    (hNC : ∀ w ∈ W, ∀ (T : Spatial.Track l) (m η Λ e : ℝ) (lam : ℕ → ℝ) (k : ℕ),
      T.Consistent → (∀ j < k, T.s j < T.s (j + 1)) → (∀ j < k, T.s (j + 1) - T.s j ≤ 1) →
      T.BasicHyp m κm κp mlo mhi bin Bin J0 J60 k → 0 ≤ η → η ≤ η0F w → T.MassDrift η k →
      0 ≤ Λ → Λ ≤ Λ0F w → T.Returns m κm κp 1 Λ lam k → 0 ≤ e → e ≤ e0F w →
      T.CompareHyp e k →
      ∀ d : RespData l, Spatial.SpatialData.ofResp d = T.dat k → 0 < d.h →
        ellOf d = Spatial.ellAt m (T.s k) → ∀ G : Spatial.CellGrid l,
          G.Comparable κm κp (ellOf d) →
          LegComp d (ellOf d) G κm κp mlo' mhi' b' B' Cε (fun _ => RsF w) {w})
    (hRst : ∀ w ∈ W, Rst w = RsF w) (hη₀ : 0 ≤ η₀) (hηW : ∀ w ∈ W, η₀ ≤ η0F w) (hΛ0 : 0 ≤ Λ)
    (hΛW : ∀ w ∈ W, Λ ≤ Λ0F w) (he₀ : 0 ≤ e₀) (heW : ∀ w ∈ W, e₀ ≤ e0F w)
    (R : LegRun l n Ωs) (hR : R.OK) (hγ : 0 < (R.leg 0).γ) (Gr : ℕ → Spatial.CellGrid l)
    (lam : ℕ → ℝ) (ω : GridSpace (Site l) n Ωs) (p : ℕ)
    (hp : p < R.J) (hreach : R.ret (p + 1) - R.ret 0 ≤ R.uStop ω)
    (hcons : (R.legTrack Gr ω).Consistent)
    (hsn : ∀ j, R.ret 0 + j < n → (R.legTrack Gr ω).s j < (R.legTrack Gr ω).s (j + 1) ∧
      (R.legTrack Gr ω).s (j + 1) - (R.legTrack Gr ω).s j ≤ 1)
    (hB : ∀ k, R.ret 0 + k ≤ R.ret (p + 1) → (trackStopAt (R.legTrack Gr ω) k).BasicHyp
      (1 / (R.leg 0).γ) κm κp mlo mhi bin Bin J0 J60 k)
    (hMD : ∀ k, R.ret 0 + k ≤ R.ret (p + 1) →
      (trackStopAt (R.legTrack Gr ω) k).MassDrift η₀ k)
    (hRet : ∀ k, R.ret 0 + k ≤ R.ret (p + 1) →
      (trackStopAt (R.legTrack Gr ω) k).Returns (1 / (R.leg 0).γ) κm κp 1 Λ lam k)
    (hCH : (R.legTrack Gr ω).CompareHyp e₀ (R.ret (p + 1) - R.ret 0)) :
    ∀ G : Spatial.CellGrid l, G.Comparable (1 / 2) 2
        (Spatial.ellAt (1 / (R.leg 0).γ) ((R.leg p).t (R.ret (p + 1) - R.ret p))) →
      LegComp ((R.leg p).dat ω (R.ret (p + 1) - R.ret p))
        (Spatial.ellAt (1 / (R.leg 0).γ) ((R.leg p).t (R.ret (p + 1) - R.ret p))) G κm κp
        mlo' mhi' b' B' Cε Rst W := by
  intro G hG
  have hret : StrictMono R.ret := hR.1
  have h0p : R.ret 0 ≤ R.ret p := hret.monotone (Nat.zero_le _)
  have hpp : R.ret p < R.ret (p + 1) := hret (Nat.lt_succ_self p)
  have hU : R.uStop ω ≤ min (R.ret (R.J + 1)) n - R.ret 0 := by
    unfold LegRun.uStop
    exact firstBad_le _ _ _
  have hn : R.ret (p + 1) ≤ n := by
    have := min_le_right (R.ret (R.J + 1)) n
    omega
  obtain ⟨k, hkd⟩ : ∃ k, k = R.ret (p + 1) - R.ret 0 := ⟨_, rfl⟩
  obtain ⟨j, hjd⟩ : ∃ j, j = R.ret (p + 1) - R.ret p := ⟨_, rfl⟩
  rw [← hjd] at hG ⊢
  have hk : R.ret 0 + k = R.ret p + j := by omega
  have hk0 : 0 < k := by omega
  have hidx : R.legIdx (R.ret 0 + k - 1) = p := by
    rw [hkd]; exact (uniform_legIdx_ret R hret hp).2
  have hdat : (R.leg p).dat ω j = R.datAt ω p (R.ret p + j) := by
    unfold LegRun.datAt
    rw [Nat.add_sub_cancel_left]
  have hd : Spatial.SpatialData.ofResp ((R.leg p).dat ω j) =
      (trackStopAt (R.legTrack Gr ω) k).dat k := by
    have e : (trackStopAt (R.legTrack Gr ω) k).dat k = (R.legTrack Gr ω).pre k :=
      Function.update_self (f := (R.legTrack Gr ω).dat) k _
    rw [e]
    change _ = Spatial.SpatialData.ofResp (R.datAt ω (R.legIdx (R.ret 0 + k - 1)) (R.ret 0 + k))
    rw [hidx, hk, hdat]
  have hγp : 0 < (R.leg p).γ := by rw [(hR.2.2.1 p).2.1]; exact hγ
  have hh : 0 < ((R.leg p).dat ω j).h := legCompare_dat_h (R.leg p) hγp ω j
  have hℓt : ellOf ((R.leg p).dat ω j) = Spatial.ellAt (1 / (R.leg 0).γ) ((R.leg p).t j) := by
    rw [hdat, uniform_ellOf_datAt R hR hγ (Nat.le_add_right _ _), legCompare_leg_t R hR]
  have hℓ : ellOf ((R.leg p).dat ω j) =
      Spatial.ellAt (1 / (R.leg 0).γ) ((trackStopAt (R.legTrack Gr ω) k).s k) := by
    rw [hℓt, legCompare_leg_t R hR]
    change _ = Spatial.ellAt (1 / (R.leg 0).γ) (gridTime (R.leg 0).g (R.ret 0 + k))
    rw [hk]
  rw [← hℓt] at hG ⊢
  have hℓ0 : 0 ≤ ellOf ((R.leg p).dat ω j) := by unfold ellOf; positivity
  have hGκ := legCompare_comparable_mono G hℓ0 (by linarith [hκ.2.1] : κm ≤ 1 / 2)
    (by linarith [hκ.2.2] : 2 ≤ κp) hG
  have hCH' := legCompare_stop_compare (R.legTrack Gr ω) (le_refl k) hk0 hkd.le hCH
  have hw : ∀ w ∈ W, LegComp ((R.leg p).dat ω j) (ellOf ((R.leg p).dat ω j)) G κm κp mlo' mhi' b'
      B' Cε (fun _ => RsF w) {w} := fun w hw =>
    hNC w hw (trackStopAt (R.legTrack Gr ω) k) (1 / (R.leg 0).γ) η₀ Λ e₀ lam k
      (legCompare_stop_consistent hcons k) (fun j' hj' => (hsn j' (by omega)).1)
      (fun j' hj' => (hsn j' (by omega)).2) (hB k (by omega)) hη₀ (hηW w hw) (hMD k (by omega))
      hΛ0 (hΛW w hw) (hRet k (by omega)) he₀ (heW w hw) hCH' _ hd hh hℓ G hGκ
  refine ⟨(hw 1 hW).1, fun w hwW => ?_⟩
  have h := (hw w hwW).2 w (Finset.mem_singleton_self w)
  rw [hRst w hwW]
  exact h

end RunMeas

/-! ### The jumps -/

/-- (6.2) and the change of the field on the squares at a return, with cost `c`. -/
def legCompare_jump {l : ℕ} [NeZero l] (cg : Spatial.CellGrid l) (ρ₁ c : ℝ) (d ds : RespData l) :
    Prop :=
  cg.ReturnHyp (Spatial.SpatialData.ofResp d) (Spatial.SpatialData.ofResp ds) c ∧
    ∀ (x₀ y₀ : ZMod l) (Rr : ℕ), ρ₁ * ellOf d ≤ Rr →
      Real.sqrt (∑ a ∈ sqrW x₀ y₀ Rr, ‖ds.ν a - d.ν a‖ ^ 2) ≤ c * Rr

/-- The comparisons `LegComp` at a node of a run, on every grid comparable at the node scale. -/
def legCompare_trkAt {l n : ℕ} [NeZero l] {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (r : Run l n Ωs) (κm κp mlo mhi b B Cε : ℝ) (Rst : ℝ → ℝ) (W : Finset ℝ) (j : ℕ)
    (ω : GridSpace (Site l) n Ωs) : Prop :=
  ∀ G : Spatial.CellGrid l, G.Comparable (1 / 2) 2 (Spatial.ellAt (1 / r.γ) (r.t j)) →
    LegComp (r.dat ω j) (Spatial.ellAt (1 / r.γ) (r.t j)) G κm κp mlo mhi b B Cε Rst W

/-- A positive number below finitely many positive numbers. -/
theorem legCompare_small (L : List ℝ) (hL : ∀ x ∈ L, 0 < x) : ∃ u : ℝ, 0 < u ∧ ∀ x ∈ L, u ≤ x := by
  induction L with
  | nil => exact ⟨1, one_pos, fun x hx => by simp at hx⟩
  | cons a L ih =>
    obtain ⟨u, hu, h⟩ := ih fun x hx => hL x (List.mem_cons_of_mem _ hx)
    refine ⟨min a u, lt_min (hL a List.mem_cons_self) hu, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (h x hx)

/-- A positive number below a positive function on a finite set. -/
private theorem legCompare_smallOn (W : Finset ℝ) (f : ℝ → ℝ) (hf : ∀ w ∈ W, 0 < f w) :
    ∃ u : ℝ, 0 < u ∧ ∀ w ∈ W, u ≤ f w := by
  obtain ⟨u, hu, h⟩ := legCompare_small (W.toList.map f) fun x hx => by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    exact hf w (Finset.mem_toList.1 hw)
  exact ⟨u, hu, fun w hw => h _ (List.mem_map.2 ⟨w, Finset.mem_toList.2 hw, rfl⟩)⟩

/-- Three failure events of conditional probability `V^{−(D−1)}` cover an event of conditional
probability `V^{−(D−3)}`, `V ≥ 4`. -/
private theorem legCompare_union3 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {l : ℕ}
    {A S S1 S2 S3 : Set Ω} {D : ℝ} (hV : 4 ≤ (l : ℝ) ^ 2) (h1 : CondFail l μ A S1 (D - 1))
    (h2 : CondFail l μ A S2 (D - 1)) (h3 : CondFail l μ A S3 (D - 1))
    (hS : ∀ ω ∈ A, ω ∈ S → ω ∈ S1 ∨ ω ∈ S2 ∨ ω ∈ S3) : CondFail l μ A S (D - 3) := by
  have h0 : ∀ D', CondFail l μ A (∅ : Set Ω) D' := fun D' => by
    unfold CondFail
    rw [Set.inter_empty, measure_empty]
    exact bot_le
  have e : D - 1 = D - 3 + 2 := by ring
  rw [e] at h1 h2 h3
  exact continuationTheoremSteps_union13 hV h1 h2 h3 (h0 _) (h0 _) (h0 _) (h0 _) (h0 _) (h0 _)
    (h0 _) (h0 _) (h0 _) (h0 _) fun ω hω hb => by
      rcases hS ω hω hb with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))

/-- A conditional failure bound is monotone in the exponent, `V ≥ 1`. -/
theorem legCompare_condFail_exp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {l : ℕ}
    {A S : Set Ω} {D D' : ℝ} (hV : 1 ≤ (l : ℝ) ^ 2) (hD : D' ≤ D) (h : CondFail l μ A S D) :
    CondFail l μ A S D' := by
  unfold CondFail at h ⊢
  refine h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  exact Real.rpow_le_rpow_of_exponent_le hV (by linarith)

section Main

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The jump event at a return is an event of the past there. -/
theorem legCompare_jump_meas (R : LegRun l n Ωs) (hR : R.OK) (gp : GuardPar)
    (aH Ng N0 AF D : ℝ) (hH : ∀ i, RunHyps (R.leg i) gp aH Ng N0 AF D)
    (cg : Spatial.CellGrid l) (ρ₁ : ℝ) (rk : ℕ → ℕ) (i : ℕ) :
    MeasurableSet[gridPast (R.ret (i + 1))] {ω | legCompare_jump cg ρ₁
      ((rk i : ℝ) * (R.leg 0).γ) (R.datAt ω i (R.ret (i + 1)))
      (R.datAt ω (i + 1) (R.ret (i + 1)))} := by
  have hret : StrictMono R.ret := hR.1
  have hle : R.ret i ≤ R.ret (i + 1) := hret.monotone (Nat.le_succ i)
  have h2 := uniform_jump_meas R hR gp aH Ng N0 AF D hH ρ₁ 1 rk i
  have hG := legCompare_datG_meas (R.leg i) gp aH Ng N0 AF D (hH i) (R.ret (i + 1) - R.ret i)
  have hν := uniform_datν_meas (R.leg i) gp aH Ng N0 AF D (hH i) (R.ret (i + 1) - R.ret i)
  have hG' := legCompare_datG_meas (R.leg (i + 1)) gp aH Ng N0 AF D (hH (i + 1))
    (R.ret (i + 1) - R.ret (i + 1))
  have hν' := uniform_datν_meas (R.leg (i + 1)) gp aH Ng N0 AF D (hH (i + 1))
    (R.ret (i + 1) - R.ret (i + 1))
  rw [hR.2.1 i, Nat.add_sub_cancel' hle] at hG hν
  rw [hR.2.1 (i + 1), Nat.sub_self, Nat.add_zero] at hG' hν'
  have hγi := (hR.2.2.1 i).2.1
  have hγs := (hR.2.2.1 (i + 1)).2.1
  have ht : (R.leg (i + 1)).t 0 = (R.leg i).t (R.ret (i + 1) - R.ret i) := by
    rw [legCompare_leg_t R hR, legCompare_leg_t R hR, Nat.add_sub_cancel' hle, Nat.add_zero]
  have h1 := @legCompare_returnHyp_meas l _ (GridSpace (Site l) n Ωs) (gridPast (R.ret (i + 1)))
    (1 / (R.leg i).γ) (remVar (R.leg i).γ ((R.leg i).t (R.ret (i + 1) - R.ret i)))
    (fun ω => ((R.leg i).dat ω (R.ret (i + 1) - R.ret i)).G)
    (fun ω => ((R.leg i).dat ω (R.ret (i + 1) - R.ret i)).ν) cg
    (fun ω => ((R.leg (i + 1)).dat ω 0).G) (fun ω => ((R.leg (i + 1)).dat ω 0).ν) hG hν hG' hν'
    ((rk i : ℝ) * (R.leg 0).γ)
  have e : ∀ ω, R.datAt ω (i + 1) (R.ret (i + 1)) = uniform_dat (1 / (R.leg i).γ)
      (remVar (R.leg i).γ ((R.leg i).t (R.ret (i + 1) - R.ret i)))
      (fun ω => ((R.leg (i + 1)).dat ω 0).G) (fun ω => ((R.leg (i + 1)).dat ω 0).ν) ω := by
    intro ω
    unfold LegRun.datAt
    rw [Nat.sub_self, ← ht, hγi, ← hγs]
    rfl
  refine (h1.inter h2).congr ?_
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, legCompare_jump, one_mul]
  rw [← e ω]
  exact Iff.rfl

/-- The comparisons at a node of a leg are an event of the past there. -/
theorem legCompare_trkAt_meas (r : Run l n Ωs) (gp : GuardPar) (aH Ng N0 AF D : ℝ)
    (hH : RunHyps r gp aH Ng N0 AF D) (j : ℕ) (κm κp mlo mhi b B Cε : ℝ) (Rst : ℝ → ℝ)
    (W : Finset ℝ) : MeasurableSet[gridPast (r.k₀ + j)]
      {ω | legCompare_trkAt r κm κp mlo mhi b B Cε Rst W j ω} := by
  have hG := legCompare_datG_meas r gp aH Ng N0 AF D hH j
  have hν := uniform_datν_meas r gp aH Ng N0 AF D hH j
  exact @legCompare_legComp_meas l _ _ (gridPast (r.k₀ + j)) (1 / r.γ)
    (remVar r.γ (r.t j)) (fun ω => (r.dat ω j).G) (fun ω => (r.dat ω j).ν) hG hν _ κm κp mlo mhi
    b B Cε Rst W

end Main

set_option maxHeartbeats 1000000 in
-- the constants and the three failure events of the comparison are one argument in one context
open scoped Classical in
/-- The node comparisons of §9.2.4 [sc-B19-12] along the legs, for jumps with any charges: with the
constants fixed by the entrance alone, outside conditional probability `V^{−(D−3)}` they hold
at every node, both ends included, of a leg whose end is reached before the joint stop and whose
earlier jumps obey (6.2) with the charges `r_i/𝔪` of small sum. -/
theorem legCompare_nodes (κm κp ρ₁ Cm b B : ℝ) (K : ℕ → ℝ)
    (hκ : 0 < κm ∧ κm ≤ 1 / 4 ∧ 4 ≤ κp)
    (hρ₁ : 0 < ρ₁ ∧ ρ₁ ≤ κm) (hCm : 0 ≤ Cm) (hb : 0 < b ∧ b ≤ B) :
    ∃ mlo mhi b' B' Cε : ℝ, 0 < mlo ∧ mlo ≤ mhi ∧ 0 < b' ∧ b' ≤ B' ∧ 0 < Cε ∧
    ∃ Rst : ℝ → ℝ, (∀ w, 1 ≤ Rst w) ∧
    ∀ W : Finset ℝ, 1 ∈ W → (∀ w ∈ W, 0 < w) →
    ∀ (gp : GuardPar), (0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac) → ∀ aH D : ℝ, 0 < D →
    ∃ cp δj : ℝ, 0 < cp ∧ 0 < δj ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (R : LegRun l n Ωs)
      (Ng tw qin εi Kf ym ρ₀ : ℝ) (rk : ℕ → ℕ) (cg : ℕ → Spatial.CellGrid l)
      (G0 : Spatial.CellGrid l) (m : ℂ) (A : Set (GridSpace (Site l) n Ωs)),
      R.OK → (∀ i, RunHyps (R.leg i) gp aH Ng N0 AF D) →
      (∀ i i', 1 ≤ i → i < i' → i' ≤ R.J →
        1 ≤ gridTime (R.leg 0).g (R.ret i') - gridTime (R.leg 0).g (R.ret i)) →
      (R.J : ℝ) + 1 ≤ (l : ℝ) ^ 2 →
      Real.log (1 / (R.leg 0).γ) ≤ gridTime (R.leg 0).g (R.ret R.J) →
      gridTime (R.leg 0).g (R.ret R.J) ≤ pVol l / 100 → 1 / (R.leg 0).γ ≤ l →
      pVol l * (R.leg 0).γ ≤ cp →
      (∑ i ∈ Finset.range R.J, (rk i : ℝ)) * (R.leg 0).γ ≤ δj →
      (∀ i, 1 ≤ i → i ≤ R.J → (cg i).Comparable κm κp
        (Spatial.ellAt (1 / (R.leg 0).γ) (gridTime (R.leg 0).g (R.ret i)))) →
      MeasurableSet[gridPast (R.ret 0)] A → 1 ≤ ym →
      (∀ ω ∈ A, EntranceLow (R.datAt ω 0 (R.ret 0)) tw qin εi Kf Cm ym m ρ₀ (1 / 8) b B κm κp G0
          {0, 60} K ∧ ∀ a, ‖(R.datAt ω 0 (R.ret 0)).ν a - m‖ ≤ 1 / 8) →
      CondFail l (gridMeasure P) A {ω | ∃ p < R.J, R.ret (p + 1) - R.ret 0 ≤ R.uStop ω ∧
        (∀ i < p, legCompare_jump (cg (i + 1)) ρ₁ ((rk i : ℝ) * (R.leg 0).γ)
          (R.datAt ω i (R.ret (i + 1))) (R.datAt ω (i + 1) (R.ret (i + 1)))) ∧
        ∃ j ≤ R.ret (p + 1) - R.ret p,
          ¬ legCompare_trkAt (R.leg p) κm κp mlo mhi b' B' Cε Rst W j ω} (D - 3) := by
  have hκ' := hκ
  obtain ⟨hκ0, hκ14, hκp⟩ := hκ
  have hmlo : 0 < 9 / 32 * ρ₁ ^ 2 ∧ 9 / 32 * ρ₁ ^ 2 ≤ 2 * (Cm + 1) ^ 2 * (2 * κp + 1) ^ 2 := by
    refine ⟨by have := hρ₁.1; positivity, ?_⟩
    have h1 : ρ₁ ^ 2 ≤ 1 := by nlinarith [hρ₁.1, hρ₁.2]
    have h2 : (1 : ℝ) ≤ (Cm + 1) ^ 2 := by nlinarith
    have h3 : (1 : ℝ) ≤ (2 * κp + 1) ^ 2 := by nlinarith
    nlinarith [mul_le_mul h2 h3 zero_le_one (by positivity)]
  obtain ⟨mlo', mhi', b', B', hm0, hmm, hb0, hbB, Cε, hCε, hNC⟩ := legs_nodeComp κm κp
    (9 / 32 * ρ₁ ^ 2) (2 * (Cm + 1) ^ 2 * (2 * κp + 1) ^ 2) b B (K 0) (K 60) 1 hκ' hmlo hb one_pos
  choose! RsF e0F η0F Λ0F hNC using hNC
  refine ⟨mlo', mhi', b', B', Cε, hm0, hmm, hb0, hbB, hCε, fun w => max (RsF w) 1,
    fun w => le_max_right _ _, fun W hW1 hWpos gp hgp aH D hD => ?_⟩
  obtain ⟨e₀, he₀, he₀W⟩ := legCompare_smallOn W e0F fun w hw => (hNC w (hWpos w hw)).2.1
  obtain ⟨ηw, hηw, hηwW⟩ := legCompare_smallOn W η0F fun w hw => (hNC w (hWpos w hw)).2.2.1
  obtain ⟨Λw, hΛw, hΛwW⟩ := legCompare_smallOn W Λ0F fun w hw => (hNC w (hWpos w hw)).2.2.2.1
  obtain ⟨ηC, ΛC, CM, m₀, CsC, CMC, cvC, hηC, hΛC, hCM, hCsC, hCMC, hcvC, AFa, hCL⟩ :=
    uniform_compare gp hgp aH κm κp ρ₁ Cm b B 1 D 1 K hκ' hρ₁ hCm hb one_pos hD
  obtain ⟨Cs, hCs, cvM, hcvM, AFb, hMR⟩ := masses_returns' gp hgp aH D ρ₁ 1 hD
    ⟨hρ₁.1, by linarith [hρ₁.2]⟩
  obtain ⟨CMd, hCMd, AFc, hMD⟩ := legs_massDrift gp hgp aH D hD
  obtain ⟨AFd, hOS⟩ := uniform_oneStep_leg gp.q ⟨hgp.1.le, hgp.2.1⟩ aH
  obtain ⟨u, hu0, hu⟩ := legCompare_small [1 / 2, ρ₁, cvC, cvM, 1 / (|m₀| + 1), 1 / (16 * CsC),
    1 / (16 * Cs), ηC / (4 * CMC), ηw / (4 * CMd), e₀ / (4 * CM)] (by
      have := hρ₁.1
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨by norm_num, this, hcvC, hcvM, by positivity, by positivity, by positivity,
        by positivity, by positivity, by positivity⟩)
  obtain ⟨δj, hδ0, hδ⟩ := legCompare_small [ΛC, Λw, 1 / (16 * CsC), 1 / (16 * Cs), e₀ / (4 * CM)]
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨hΛC, hΛw, by positivity, by positivity, by positivity⟩)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hu hδ
  obtain ⟨hu2, huρ, hucC, hucM, hum, husC, hus, huηC, huηw, hue⟩ := hu
  obtain ⟨hδΛC, hδΛw, hδsC, hδs, hδe⟩ := hδ
  refine ⟨u ^ 2, δj, by positivity, hδ0, max (max (max AFa AFb) (max AFc AFd)) 0,
    fun AF hAF => ?_⟩
  have hAF0 : 0 ≤ AF := (le_max_right _ _).trans hAF
  have hAFm : max (max AFa AFb) (max AFc AFd) ≤ AF := (le_max_left _ _).trans hAF
  obtain ⟨Na, hNa⟩ := hCL AF (((le_max_left _ _).trans (le_max_left _ _)).trans hAFm)
  obtain ⟨Nb, hNb⟩ := hMR AF (((le_max_right _ _).trans (le_max_left _ _)).trans hAFm)
  obtain ⟨Nc, hNc⟩ := hMD AF (((le_max_left _ _).trans (le_max_right _ _)).trans hAFm)
  obtain ⟨Nd, hNd⟩ := hOS AF (((le_max_right _ _).trans (le_max_right _ _)).trans hAFm)
  refine ⟨max (max (max Na Nb) (max Nc Nd)) (max 5 (4 / ηw)), ?_⟩
  intro l _ n Ωs _ P _ R Ng tw qin εi Kf ym ρ₀ rk cg G0 m A hR hH hgap hJl hlogJ hTJ hγl hcpγ hδjγ
    hcg hAm hym hent
  have hret : StrictMono R.ret := hR.1
  have hHa : ∀ i, RunHyps (R.leg i) gp aH Ng Na AF D := fun i => legCompare_runHyps_mono (hH i)
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
  have hHb : ∀ i, RunHyps (R.leg i) gp aH Ng Nb AF D := fun i => legCompare_runHyps_mono (hH i)
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
  have hHc : ∀ i, RunHyps (R.leg i) gp aH Ng Nc AF D := fun i => legCompare_runHyps_mono (hH i)
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
  have hHd : ∀ i, RunHyps (R.leg i) gp aH Ng Nd AF D := fun i => legCompare_runHyps_mono (hH i)
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
  obtain ⟨-, hBase, -, -, ⟨hγ0, hγ1, -, hN0Ng, -⟩, -, -⟩ := hH 0
  have hNg5 : 5 ≤ Ng := ((le_max_left _ _).trans (le_max_right _ _)).trans hN0Ng
  have hNgη : 4 / ηw ≤ Ng := ((le_max_right _ _).trans (le_max_right _ _)).trans hN0Ng
  obtain ⟨γ, hγd⟩ : ∃ γ, γ = (R.leg 0).γ := ⟨_, rfl⟩
  -- the scalars
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
  have hp1 : 1 ≤ pVol l := by
    unfold pVol
    have := Real.log_nonneg (one_le_pow₀ (n := 2) hl1)
    linarith only [this]
  have huu : u ^ 2 ≤ u := by nlinarith only [hu0, hu2]
  have hpγu : pVol l * (R.leg 0).γ ≤ u := hcpγ.trans huu
  have hγp : (R.leg 0).γ ≤ pVol l * (R.leg 0).γ := le_mul_of_one_le_left hγ0.le hp1
  have hγu : (R.leg 0).γ ≤ u := hγp.trans hpγu
  have hinv : ∀ x : ℝ, 0 < x → (R.leg 0).γ ≤ 1 / x → x ≤ 1 / (R.leg 0).γ := fun x hx h => by
    rw [le_div_iff₀ hγ0]
    rw [le_div_iff₀ hx] at h
    linarith only [h]
  have hsq : Real.sqrt (pVol l * (R.leg 0).γ) ≤ u := by
    have := Real.sqrt_le_sqrt hcpγ
    rwa [Real.sqrt_sq hu0.le] at this
  have hsqγ : Real.sqrt (R.leg 0).γ ≤ u := (Real.sqrt_le_sqrt hγp).trans hsq
  have h2γ : 2 ≤ 1 / (R.leg 0).γ := hinv 2 (by norm_num) (hγu.trans hu2)
  have hργ : 1 ≤ ρ₁ * (1 / (R.leg 0).γ) := by
    rw [mul_one_div, le_div_iff₀ hγ0]
    linarith only [hγu, huρ]
  have hm₀ : m₀ ≤ 1 / (R.leg 0).γ := by
    have := hinv _ (by positivity) (hγu.trans hum)
    linarith only [le_abs_self m₀, this]
  have hvC : pVol l ≤ cvC / (R.leg 0).γ := by
    rw [le_div_iff₀ hγ0]; linarith only [hpγu, hucC]
  have hvM : pVol l ≤ cvM / (R.leg 0).γ := by
    rw [le_div_iff₀ hγ0]; linarith only [hpγu, hucM]
  have hl2 : (2 : ℝ) ≤ l := h2γ.trans hγl
  have hsum0 : 0 ≤ (∑ i ∈ Finset.range R.J, (rk i : ℝ)) * (R.leg 0).γ :=
    mul_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) hγ0.le
  have hfr : ∀ {C x : ℝ}, 0 < C → 0 < x → ∀ {y : ℝ}, y ≤ x / (4 * C) → C * y ≤ x / 4 := by
    intro C x hC hx y hy
    have := mul_le_mul_of_nonneg_left hy hC.le
    have e : C * (x / (4 * C)) = x / 4 := by field_simp
    linarith only [this, e]
  have hfr' : ∀ {C : ℝ}, 0 < C → ∀ {y : ℝ}, y ≤ 1 / (16 * C) → C * y ≤ 1 / 16 := by
    intro C hC y hy
    have := mul_le_mul_of_nonneg_left hy hC.le
    have e : C * (1 / (16 * C)) = 1 / 16 := by field_simp
    linarith only [this, e]
  have hk : ∀ i, R.ret 0 + (R.ret i - R.ret 0) = R.ret i := fun i =>
    Nat.add_sub_cancel' (hret.monotone (Nat.zero_le _))
  have hrateM : ∀ i' ≤ R.J, 1 / 8 + Cs * (Real.sqrt (pVol l * (R.leg 0).γ) +
      (∑ i'' ∈ Finset.range i', (rk i'' : ℝ)) * (R.leg 0).γ) ≤ 1 / 4 := by
    intro i' hi'
    have hs : (∑ i'' ∈ Finset.range i', (rk i'' : ℝ)) ≤ ∑ i'' ∈ Finset.range R.J, (rk i'' : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hi')
        fun _ _ _ => Nat.cast_nonneg _
    have h1 := hfr' hCs (((mul_le_mul_of_nonneg_right hs hγ0.le).trans hδjγ).trans hδs)
    have h2 := hfr' hCs (hsq.trans hus)
    rw [mul_add]
    linarith only [h1, h2]
  have hηd : CMd * (Real.sqrt (pVol l * (R.leg 0).γ) + Real.sqrt (R.leg 0).γ) ≤ ηw / 2 := by
    have h1 := hfr hCMd hηw (hsq.trans huηw)
    have h2 := hfr hCMd hηw (hsqγ.trans huηw)
    rw [mul_add]
    linarith only [h1, h2]
  have hNg0 : 0 < Ng := by linarith only [hNg5]
  have hε0 : 0 ≤ Ng ^ (-(17 : ℝ)) := Real.rpow_nonneg hNg0.le _
  have hεinv : Ng ^ (-(17 : ℝ)) ≤ Ng⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hNg5]) (by norm_num)
  have hinv5 : Ng⁻¹ ≤ 1 / 5 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hNg5
  have hinvη : Ng⁻¹ ≤ ηw / 4 := by
    rw [inv_eq_one_div, div_le_iff₀ hNg0]
    have := (div_le_iff₀ hηw).1 hNgη
    linarith only [this]
  have hε3 : 3 * Ng ^ (-(17 : ℝ)) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith only [this, hεinv, hinv5]
  have hε2 : 2 * Ng ^ (-(17 : ℝ)) ≤ ηw / 2 := by linarith only [hεinv, hinvη]
  -- the charges at the returns of the track
  obtain ⟨lam, hlamd⟩ : ∃ lam : ℕ → ℝ, lam = fun j =>
      (rk (R.legIdx (R.ret 0 + j) - 1) : ℝ) * (R.leg 0).γ := ⟨_, rfl⟩
  have hlam : ∀ j, 0 ≤ lam j := fun j => by
    rw [hlamd]
    exact mul_nonneg (Nat.cast_nonneg _) hγ0.le
  have hlamj : ∀ i < R.J, lam (R.ret (i + 1) - R.ret 0) = (rk i : ℝ) * (R.leg 0).γ := by
    intro i hi
    rw [hlamd]
    dsimp only
    rw [(uniform_legIdx_ret R hret hi).1, Nat.add_sub_cancel]
  obtain ⟨Λ, hΛd⟩ : ∃ Λ : ℝ, Λ = (∑ i ∈ Finset.range R.J, (rk i : ℝ)) * (R.leg 0).γ := ⟨_, rfl⟩
  have hΛ0 : 0 ≤ Λ := by rw [hΛd]; exact hsum0
  have hΛδ : Λ ≤ δj := by rw [hΛd]; exact hδjγ
  have hsum : ∑ j ∈ (Finset.range R.J).image (fun i => R.ret (i + 1) - R.ret 0), lam j ≤ Λ := by
    rw [Finset.sum_image]
    · rw [Finset.sum_congr rfl fun i hi => hlamj i (Finset.mem_range.1 hi), hΛd, Finset.sum_mul]
    · intro a _ b _ hab
      have ha' : R.ret 0 ≤ R.ret (a + 1) := hret.monotone (Nat.zero_le _)
      have hb' : R.ret 0 ≤ R.ret (b + 1) := hret.monotone (Nat.zero_le _)
      have : R.ret (a + 1) = R.ret (b + 1) := by simp only at hab; omega
      have := hret.injective this
      omega
  obtain ⟨Gr, hGrd⟩ : ∃ Gr : ℕ → Spatial.CellGrid l, Gr = fun j => cg (R.legIdx (R.ret 0 + j)) :=
    ⟨_, rfl⟩
  have hGrj : ∀ i < R.J, Gr (R.ret (i + 1) - R.ret 0) = cg (i + 1) := by
    intro i hi
    rw [hGrd]
    dsimp only
    rw [(uniform_legIdx_ret R hret hi).1]
  have hGr : ∀ i < R.J, (Gr (R.ret (i + 1) - R.ret 0)).Comparable κm κp
      (Spatial.ellAt (1 / (R.leg 0).γ)
        (gridTime (R.leg 0).g (R.ret 0 + (R.ret (i + 1) - R.ret 0)))) := by
    intro i hi
    rw [hGrj i hi, hk]
    exact hcg (i + 1) (by omega) (by omega)
  have hgap1 : ∀ i i', i < R.J → i' < R.J → i < i' →
      1 ≤ gridTime (R.leg 0).g (R.ret 0 + (R.ret (i' + 1) - R.ret 0)) -
        gridTime (R.leg 0).g (R.ret 0 + (R.ret (i + 1) - R.ret 0)) := by
    intro i i' hi hi' hii'
    rw [hk, hk]
    exact hgap (i + 1) (i' + 1) (by omega) (by omega) (by omega)
  -- the jump events
  obtain ⟨Gj, hGjd⟩ : ∃ Gj : ℕ → Set (GridSpace (Site l) n Ωs), Gj = fun i =>
      {ω | legCompare_jump (cg (i + 1)) ρ₁ ((rk i : ℝ) * (R.leg 0).γ)
        (R.datAt ω i (R.ret (i + 1))) (R.datAt ω (i + 1) (R.ret (i + 1)))} := ⟨_, rfl⟩
  have hGjm : ∀ i, MeasurableSet[gridPast (R.ret (i + 1))] (Gj i) := fun i => by
    rw [hGjd]
    exact legCompare_jump_meas R hR gp aH Ng _ AF D hH (cg (i + 1)) ρ₁ rk i
  have hGjmem : ∀ i ω, ω ∈ Gj i ↔ legCompare_jump (cg (i + 1)) ρ₁ ((rk i : ℝ) * (R.leg 0).γ)
      (R.datAt ω i (R.ret (i + 1))) (R.datAt ω (i + 1) (R.ret (i + 1))) := fun i ω => by
    rw [hGjd]; exact Iff.rfl
  obtain ⟨Bd, hBdd⟩ : ∃ Bd : ℕ → Set (GridSpace (Site l) n Ωs), Bd = fun i => (Gj (i - 1))ᶜ :=
    ⟨_, rfl⟩
  have hBdm : ∀ i, 1 ≤ i → MeasurableSet[gridPast (R.ret i)] (Bd i) := by
    intro i hi
    rw [hBdd]
    have h := hGjm (i - 1)
    rw [Nat.sub_add_cancel hi] at h
    exact h.compl
  have hRH : ∀ ω, ∀ i < R.J, ω ∉ Bd (i + 1) →
      (Gr (R.ret (i + 1) - R.ret 0)).ReturnHyp ((R.legTrack Gr ω).pre (R.ret (i + 1) - R.ret 0))
          ((R.legTrack Gr ω).dat (R.ret (i + 1) - R.ret 0)) (lam (R.ret (i + 1) - R.ret 0)) ∧
        ∀ (x₀ y₀ : ZMod l) (Rr : ℕ), ρ₁ * ellOf (R.datAt ω i (R.ret (i + 1))) ≤ Rr →
          Real.sqrt (∑ a ∈ sqrW x₀ y₀ Rr, ‖(R.datAt ω (i + 1) (R.ret (i + 1))).ν a -
            (R.datAt ω i (R.ret (i + 1))).ν a‖ ^ 2) ≤ 1 * ((rk i : ℝ) * (R.leg 0).γ) * Rr := by
    intro ω i hi hB
    rw [hBdd] at hB
    have h := (hGjmem i ω).1 (not_not.1 hB)
    have e1 : (R.legTrack Gr ω).pre (R.ret (i + 1) - R.ret 0) =
        Spatial.SpatialData.ofResp (R.datAt ω i (R.ret (i + 1))) := by
      change Spatial.SpatialData.ofResp (R.datAt ω
        (R.legIdx (R.ret 0 + (R.ret (i + 1) - R.ret 0) - 1))
        (R.ret 0 + (R.ret (i + 1) - R.ret 0))) = _
      rw [(uniform_legIdx_ret R hret hi).2, hk]
    have e2 : (R.legTrack Gr ω).dat (R.ret (i + 1) - R.ret 0) =
        Spatial.SpatialData.ofResp (R.datAt ω (i + 1) (R.ret (i + 1))) := by
      change Spatial.SpatialData.ofResp (R.datAt ω
        (R.legIdx (R.ret 0 + (R.ret (i + 1) - R.ret 0)))
        (R.ret 0 + (R.ret (i + 1) - R.ret 0))) = _
      rw [(uniform_legIdx_ret R hret hi).1, hk]
    rw [hGrj i hi, hlamj i hi, e1, e2, one_mul]
    exact h
  -- the three failure events
  have hCLr := hNa l n Ωs P R Ng Λ Gr lam rk m Bd A tw qin εi Kf ym ρ₀ G0 {0, 60} hR hHa hm₀ hvC
    hJl hl2 hΛ0 (hΛδ.trans hδΛC) (by
      have h1 := hfr' hCsC (hsq.trans husC)
      have h2 := hfr' hCsC (hδjγ.trans hδsC)
      rw [mul_add]
      linarith only [h1, h2]) (by
      have h1 := hfr hCMC hηC (hsq.trans huηC)
      have h2 := hfr hCMC hηC (hsqγ.trans huηC)
      rw [mul_add]
      linarith only [h1, h2]) hργ h2γ hlogJ hTJ hlam hsum hGr hgap1 hBdm
    (fun ω i hi hB _ => hRH ω i hi hB) hAm hym (by simp) hent
  have hMRr := hNb l n Ωs P R Ng (1 / 8) m rk Gj A hR hHb hvM hGjm
    (fun i ω hω => by
      have h := ((hGjmem i ω).1 hω).2
      simpa only [one_mul] using h) hAm (fun ω hω => (hent ω hω).2)
  have hMDr := hNc l n Ωs P R Ng Gr A hR hHc hJl hAm
  have hV : 4 ≤ (l : ℝ) ^ 2 := by nlinarith only [hl2]
  have hV1 : 1 ≤ (l : ℝ) ^ 2 := by linarith only [hV]
  refine legCompare_union3 hV hCLr (legCompare_condFail_exp hV1 (by linarith) hMRr)
    (legCompare_condFail_exp hV1 (by linarith) hMDr) ?_
  rintro ω hωA ⟨p, hpJ, hreach, hjmp, j, hj, hnot⟩
  by_contra hG
  simp only [not_or] at hG
  obtain ⟨hn1, hn2, hn3⟩ := hG
  apply hnot
  have hGjω : ∀ i' < p, ω ∈ Gj i' := fun i' hi' => (hGjmem i' ω).2 (hjmp i' hi')
  obtain ⟨hentL, hpt⟩ := hent ω hωA
  have hroot := uniform_entrance_root R A tw qin εi Kf Cm ym m ρ₀ (1 / 8) b B κm κp G0 {0, 60} K
    (fun ω hω => (hent ω hω).1) ω hωA
  have hU : R.uStop ω ≤ min (R.ret (R.J + 1)) n - R.ret 0 := by
    unfold LegRun.uStop
    exact firstBad_le _ _ _
  have h01 : R.ret 0 < R.ret (p + 1) := hret (Nat.succ_pos p)
  have h0n : R.ret 0 ≤ n := by
    have := min_le_right (R.ret (R.J + 1)) n
    omega
  have hflat := (uniform_tauFlat_feeds R gp aH Ng _ AF D hR hH).2 h0n
  have hact : ∀ j < R.ret (p + 1) - R.ret 0, R.ActAt ω j := fun j hj =>
    hflat.2.2.2.1 ω j (lt_of_lt_of_le hj (hflat.2.2.2.2 ω (p + 1) hreach))
  have hband0 : uniform_band R m ρ₁ (ηw / 2) 0 ω := by
    have h1 : R.ret 0 < R.ret 1 := hret Nat.zero_lt_one
    have hE : EmpErr (R.datAt ω 0 (R.ret 0)) m ρ₁ (1 / 4) :=
      i9_empErr_mono (uniform_empErr_of_pointwise _ m ρ₁ (1 / 8) (by norm_num) hpt)
        (by norm_num)
    refine ⟨?_, ?_, fun v hv => absurd hv (Nat.not_lt_zero v)⟩
    · rw [legCompare_legIdx_zero R (show R.ret 0 + 0 < R.ret 1 by omega)]
      exact hE
    · rw [legCompare_legIdx_zero R (show R.ret 0 + 0 - 1 < R.ret 1 by omega)]
      exact hE
  have hband := legCompare_band R hret Gr m ρ₁ (ηw / 2)
    (CMd * (Real.sqrt (pVol l * (R.leg 0).γ) + Real.sqrt (R.leg 0).γ))
    (fun i => 1 / 8 + Cs * (Real.sqrt (pVol l * (R.leg 0).γ) +
      (∑ i' ∈ Finset.range i, (rk i' : ℝ)) * (R.leg 0).γ)) Gj ω (p + 1) hpJ hreach
    (fun i' h => hGjω i' (by omega)) hband0 hrateM hηd hn2 hn3
  have hfree : ∀ i', 1 ≤ i' → i' ≤ p → ω ∉ Bd i' := fun i' h1 h2 hB => by
    rw [hBdd] at hB
    exact hB (hGjω (i' - 1) (by omega))
  obtain ⟨hcons, hsn⟩ := R.legTrack_consistent Gr gp aH Ng _ AF D hR (hH 0) hAF0 ω
  obtain ⟨hBs, hMDs, hRets⟩ := legCompare_stopHyps R hR hγ0 Gr ω m ρ₁ ηw (Ng ^ (-(17 : ℝ))) tw qin
    εi Kf Cm ym ρ₀ b B κm κp Λ G0 {0, 60} K lam Bd p hpJ hκ' hρ₁ hym hργ h2γ hlogJ hTJ hl2 hε0 hε3
    hε2 hact hband (fun j hj => hNd l n Ωs R gp Ng D Gr ω j hR hHd rfl hj) (hent ω hωA) hroot
    (hBase.2 ω) (by simp) hcons hlam hsum hGr hgap1 hfree (fun i hi hB _ => (hRH ω i hi hB).1)
  have hCH : (R.legTrack Gr ω).CompareHyp e₀ (R.ret (p + 1) - R.ret 0) := by
    by_contra hCH
    refine hn1 ⟨p + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, hreach,
      fun i' h1 h2 => hfree i' h1 (by omega), fun hc => hCH ?_⟩
    have hle : CM * (Real.sqrt (pVol l * (R.leg 0).γ) + pVol l * (R.leg 0).γ + Λ) ≤ e₀ := by
      have h1 := hfr hCM he₀ (hsq.trans hue)
      have h2 := hfr hCM he₀ (hpγu.trans hue)
      have h3 := hfr hCM he₀ (hΛδ.trans hδe)
      rw [mul_add, mul_add]
      linarith only [h1, h2, h3, he₀]
    intro t ht0 htk w z hw hz
    exact (hc t ht0 htk w z hw hz).trans (mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _))
  have hRstW : ∀ w ∈ W, (fun w => max (RsF w) 1) w = RsF w := fun w hw =>
    max_eq_left (hNC w (hWpos w hw)).1
  have hγp : (R.leg p).γ = (R.leg 0).γ := (hR.2.2.1 p).2.1
  unfold legCompare_trkAt
  rw [hγp]
  rcases hj.lt_or_eq with hlt | rfl
  · exact legCompare_trk κm κp (9 / 32 * ρ₁ ^ 2) (2 * (Cm + 1) ^ 2 * (2 * κp + 1) ^ 2) b B (K 0)
      (K 60) mlo' mhi' b' B' Cε ηw Λ e₀ W hW1 RsF e0F η0F Λ0F _ hκ'
      (fun w hw => (hNC w (hWpos w hw)).2.2.2.2 l) hRstW hηw.le hηwW hΛ0
      (fun w hw => (hΛδ.trans hδΛw).trans (hΛwW w hw)) he₀.le he₀W R hR hγ0 Gr lam hlam ω p hpJ
      hreach hcons hsn hBs hMDs hRets hCH j hlt
  · exact legCompare_trk_end κm κp (9 / 32 * ρ₁ ^ 2) (2 * (Cm + 1) ^ 2 * (2 * κp + 1) ^ 2) b B
      (K 0) (K 60) mlo' mhi' b' B' Cε ηw Λ e₀ W hW1 RsF e0F η0F Λ0F _ hκ'
      (fun w hw => (hNC w (hWpos w hw)).2.2.2.2 l) hRstW hηw.le hηwW hΛ0
      (fun w hw => (hΛδ.trans hδΛw).trans (hΛwW w hw)) he₀.le he₀W R hR hγ0 Gr lam ω p hpJ
      hreach hcons hsn hBs hMDs hRets hCH

end Anderson2D.Trans
