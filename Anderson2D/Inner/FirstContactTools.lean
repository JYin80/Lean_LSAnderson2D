module

public import Anderson2D.Inner.RunLeg
public import Anderson2D.Unif.UnifEstimates

/-!
# Tools for the first contact

The leg in force, the band, the comparisons at the nodes of a leg, and the scalar rows of the
constants, along the legs of §18.2 [re:uniform].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Lists
open Anderson2D.Unif Anderson2D.Probe

noncomputable section

namespace Anderson2D.Inner

/-! ### The leg in force, the alive flags and the stop at a node

Facts on the track of the legs of §10.3.2 [sc-B22-2] used along the legs of §18.2
[re:uniform]: the leg in force at a node, the alive flags before the joint stop, the track stopped
at the incoming trace of a node, and the comparability of the cell grids. -/

section Tools

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The run-level hypotheses are monotone in the threshold `N₀`. -/
theorem first_runHyps_mono {r : Run l n Ωs} {gp : GuardPar} {aH Ng N0 N0' AF D : ℝ}
    (h : RunHyps r gp aH Ng N0 AF D) (hN : N0' ≤ N0) : RunHyps r gp aH Ng N0' AF D := by
  obtain ⟨h1, h2, h3, h4, ⟨s1, s2, s3, s4, s5⟩, h6, h7⟩ := h
  exact ⟨h1, h2, h3, h4, ⟨s1, s2, s3, hN.trans s4, s5⟩, h6, h7⟩

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- Alive through leg `i` up to `j` gives alive through leg `i` up to every `j' ≤ j`. -/
theorem first_aliveTo_mono (R : LegRun l n Ωs) {ω : GridSpace (Site l) n Ωs}
    {i j j' : ℕ} (h : R.AliveTo ω i j) (hj : j' ≤ j) : R.AliveTo ω i j' := by
  intro i' hi' j'' h1 h2
  refine h i' hi' j'' h1 (h2.trans ?_)
  split_ifs
  · exact le_rfl
  · exact min_le_min_left _ hj

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- Before the joint stop the leg in force is alive through the next node. -/
theorem first_alive_of_uStop (R : LegRun l n Ωs) (ω : GridSpace (Site l) n Ωs)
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
theorem first_ret_legIdx (R : LegRun l n Ωs) (hret : StrictMono R.ret) {k : ℕ}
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
theorem first_legIdx_spec (R : LegRun l n Ωs) (hret : StrictMono R.ret) {k : ℕ}
    (h0 : R.ret 0 ≤ k) (hJ : k < R.ret (R.J + 1)) :
    R.legIdx k ≤ R.J ∧ R.ret (R.legIdx k) ≤ k ∧ k < R.ret (R.legIdx k + 1) := by
  have hle : returns_idx R.ret k ≤ R.J := Nat.sInf_le hJ
  have he : R.legIdx k = returns_idx R.ret k := min_eq_left hle
  refine ⟨min_le_right _ _, first_ret_legIdx R hret h0, ?_⟩
  rw [he]
  exact Nat.sInf_mem (s := {i | k < R.ret (i + 1)}) ⟨R.J, hJ⟩

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- Before the first return the leg in force is leg `0`. -/
theorem first_legIdx_zero (R : LegRun l n Ωs) {k : ℕ} (hk : k < R.ret 1) :
    R.legIdx k = 0 := by
  unfold LegRun.legIdx
  have : returns_idx R.ret k = 0 :=
    Nat.eq_zero_of_le_zero (Nat.sInf_le (show k < R.ret (0 + 1) by rwa [zero_add]))
  rw [this]
  exact Nat.zero_min _

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The leg in force at a node of `[ret p, ret (p + 1))`, `p ≤ J`, is `p`. -/
theorem first_legIdx_eq (R : LegRun l n Ωs) (hret : StrictMono R.ret) {p k : ℕ}
    (hpJ : p ≤ R.J) (h1 : R.ret p ≤ k) (h2 : k < R.ret (p + 1)) : R.legIdx k = p := by
  unfold LegRun.legIdx
  rw [uniform_returnsIdx_eq hret h1 h2]
  exact min_eq_left hpJ

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The band (9.2), (6.1) at every track node before a node `K` with `K ≤ ret J − ret 0` that is
reached before the joint stop (§18.2 [re:uniform], (18.4) [re:masses]): if the band holds at node
`0`, the returns before `K` lie in the events `G_j`, and the point avoids the failure events of
(18.4) (with rates at most `1/4`) and of (6.1) (with tolerance `η_d ≤ η`) at the alive nodes of the
legs, then the band holds at every node `j < K`. -/
theorem first_band (R : LegRun l n Ωs) (hret : StrictMono R.ret)
    (Gr : ℕ → Spatial.CellGrid l) (m : ℂ) (ρ₁ η ηd : ℝ) (rate : ℕ → ℝ)
    (Gj : ℕ → Set (GridSpace (Site l) n Ωs)) (ω : GridSpace (Site l) n Ωs) (K : ℕ)
    (hKJ : R.ret 0 + K ≤ R.ret R.J) (hreach : K ≤ R.uStop ω)
    (hGj : ∀ i', R.ret (i' + 1) < R.ret 0 + K → ω ∈ Gj i') (hband0 : uniform_band R m ρ₁ η 0 ω)
    (hrate : ∀ i' ≤ R.J, rate i' ≤ 1 / 4) (hηd : ηd ≤ η)
    (hMR : ¬ ∃ i' ≤ R.J, ∃ j, R.ret i' ≤ j ∧ j ≤ R.ret (i' + 1) ∧ (∀ i'' < i', ω ∈ Gj i'') ∧
      R.AliveTo ω i' j ∧ ¬ EmpErr (R.datAt ω i' j) m ρ₁ (rate i'))
    (hMD : ¬ ∃ i' ≤ R.J, ∃ j, R.ret i' ≤ j ∧ j ≤ R.ret (i' + 1) ∧ R.AliveTo ω i' j ∧
      ¬ (R.legTrack Gr ω).MassDrift ηd (j - R.ret 0)) :
    ∀ j < K, uniform_band R m ρ₁ η j ω := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨j₁, hj₁i, hbad⟩ := hcon
  have hex : ∃ j, j < K ∧ ¬ uniform_band R m ρ₁ η j ω := ⟨j₁, hj₁i, hbad⟩
  -- the first node where the band fails
  obtain ⟨hfi, hfbad⟩ := Nat.find_spec hex
  have hbefore : ∀ j < Nat.find hex, uniform_band R m ρ₁ η j ω := fun j hj => by
    have h := Nat.find_min hex hj
    push Not at h
    exact h (by omega)
  have hJJ : R.ret R.J < R.ret (R.J + 1) := hret (Nat.lt_succ_self _)
  rcases Nat.eq_zero_or_pos (Nat.find hex) with hj0 | hjpos
  · rw [hj0] at hfbad
    exact hfbad hband0
  obtain ⟨p, hp⟩ : ∃ p, Nat.find hex = p + 1 := ⟨Nat.find hex - 1, by omega⟩
  rw [hp] at hfi hfbad hbefore
  have hpi : R.ret 0 + (p + 1) < R.ret 0 + K := by omega
  have hpU : p + 1 < R.uStop ω := by omega
  obtain ⟨hi₂J, hi₂lo, hi₂hi⟩ := first_legIdx_spec R hret (k := R.ret 0 + p) (by omega)
    (by omega)
  have hal2 : R.AliveTo ω (R.legIdx (R.ret 0 + p)) (R.ret 0 + (p + 1)) := by
    have := first_alive_of_uStop R ω (j := p) (by omega)
    rwa [show R.ret 0 + p + 1 = R.ret 0 + (p + 1) by omega] at this
  have hpidx : R.ret 0 + (p + 1) - 1 = R.ret 0 + p := by omega
  have hGlt : ∀ i'', R.ret (i'' + 1) ≤ R.ret 0 + (p + 1) → ω ∈ Gj i'' := fun i'' hle =>
    hGj i'' (lt_of_le_of_lt hle hpi)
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
      obtain ⟨hi₁J, hi₁lo, hi₁hi⟩ := first_legIdx_spec R hret (k := R.ret 0 + (p + 1))
        (by omega) (by omega)
      have hal1 : R.AliveTo ω (R.legIdx (R.ret 0 + (p + 1))) (R.ret 0 + (p + 1)) :=
        first_aliveTo_mono R (first_alive_of_uStop R ω (j := p + 1) hpU) (by omega)
      refine ⟨R.legIdx (R.ret 0 + (p + 1)), hi₁J, R.ret 0 + (p + 1), hi₁lo, hi₁hi.le,
        fun i' hi' => hGlt i' ?_, hal1, fun hE => hE1 (i9_empErr_mono hE (hrate _ hi₁J))⟩
      exact (hret.monotone (show i' + 1 ≤ R.legIdx (R.ret 0 + (p + 1)) by omega)).trans hi₁lo
  · -- (9.2) fails for the incoming trace: the failure of (18.4) on the leg before
    apply hMR
    refine ⟨R.legIdx (R.ret 0 + p), hi₂J, R.ret 0 + (p + 1), by omega, by omega,
      fun i' hi' => hGlt i' ?_, hal2, fun hE => hE2 ?_⟩
    · exact ((hret.monotone (show i' + 1 ≤ R.legIdx (R.ret 0 + p) by omega)).trans hi₂lo).trans
        (by omega)
    · rw [hpidx]
      exact i9_empErr_mono hE (hrate _ hi₂J)

/-- The track stopped at the incoming trace of node `k` has the data of the track below `k`. -/
theorem first_stop_dat (T : Spatial.Track l) {k j : ℕ} (h : j ≠ k) :
    (trackStopAt T k).dat j = T.dat j := by
  unfold trackStopAt
  exact Function.update_of_ne h _ _

/-- The track stopped at a node of a consistent track is consistent. -/
theorem first_stop_consistent {T : Spatial.Track l} (h : T.Consistent) (k : ℕ) :
    (trackStopAt T k).Consistent := by
  intro j hj
  by_cases hjk : j = k
  · subst hjk
    change T.pre j = Function.update T.dat j (T.pre j) j
    exact (Function.update_self (f := T.dat) j (T.pre j)).symm
  · rw [first_stop_dat T hjk]
    exact h j hj

/-- (6.14) up to node `k` passes from a track to the track stopped at the incoming trace of a
node `k' ≥ k`, with the same error (§6.2.1 [sc-B3-1]). -/
theorem first_stop_compare (T : Spatial.Track l) {e : ℝ} {k k' K : ℕ} (hkk : k ≤ k')
    (hkK : k ≤ K) (h : T.CompareHyp e K) : (trackStopAt T k').CompareHyp e k := by
  have hd : ∀ j, j < k' → (trackStopAt T k').dat j = T.dat j := fun j hj =>
    first_stop_dat T (by omega)
  have hadm : ∀ t ≤ k, ∀ z, (trackStopAt T k').Admissible t z ↔ T.Admissible t z := by
    intro t ht z
    refine ⟨fun ⟨h1, h2⟩ => ⟨h1, fun j hj0 hjt => ?_⟩, fun ⟨h1, h2⟩ => ⟨h1, fun j hj0 hjt => ?_⟩⟩
    · have h := h2 j hj0 hjt
      rw [hd j (by omega)] at h
      exact h
    · rw [hd j (by omega)]
      exact h2 j hj0 hjt
  have hact : ∀ t, 0 < t → t ≤ k → ∀ z, (trackStopAt T k').action t z = T.action t z := by
    intro t ht0 ht z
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
  rw [hmart t htk, hjump t htk, hact t ht0 htk, hact t ht0 htk]
  exact h t ht0 (htk.trans hkK) w z ((hadm t htk w).1 hw) ((hadm t htk z).1 hz)

/-- The basic data of §6.1.3 up to node `k + 1` give them up to node `k` when the scale is
monotone along the nodes. -/
theorem first_basic_pred (T : Spatial.Track l) {m κm κp mlo mhi bin Bin J0 J60 : ℝ}
    {k : ℕ} (hm : 0 ≤ m) (hs : T.s k ≤ T.s (k + 1))
    (h : T.BasicHyp m κm κp mlo mhi bin Bin J0 J60 (k + 1)) :
    T.BasicHyp m κm κp mlo mhi bin Bin J0 J60 k := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨fun j hj => h1 j (by omega), fun j hj => h2 j (by omega), h3, le_trans ?_ h4, h5, h6⟩
  unfold Spatial.ellAt
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hm

/-- (6.1) up to node `k + 1` gives (6.1) up to node `k`. -/
theorem first_drift_pred (T : Spatial.Track l) {η : ℝ} {k : ℕ}
    (h : T.MassDrift η (k + 1)) : T.MassDrift η k :=
  fun v u hvu hu hr a => h v u hvu (by omega) hr a

/-- The returns (6.2) up to node `k + 1` with nonnegative errors give them up to node `k`. -/
theorem first_returns_pred (T : Spatial.Track l) {m κm κp d₀ Λ : ℝ} {lam : ℕ → ℝ}
    {k : ℕ} (hlam : ∀ j, 0 ≤ lam j) (h : T.Returns m κm κp d₀ Λ lam (k + 1)) :
    T.Returns m κm κp d₀ Λ lam k := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun j hj hj0 hjk => h1 j hj hj0 (by omega), h2, le_trans ?_ h3⟩
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j _ _ => hlam j
  simp only [Finset.mem_filter] at hj ⊢
  exact ⟨hj.1, hj.2.1, by omega⟩

omit [NeZero l] in
/-- A grid comparable at `(1/2, 2)` is comparable at `(κ₋, κ₊)` for `κ₋ ≤ 1/2 ≤ 2 ≤ κ₊`. -/
theorem first_comparable_mono (G : Spatial.CellGrid l) {κm κp ℓ : ℝ} (hℓ : 0 ≤ ℓ)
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
theorem first_cellGrid_countable : Countable (Spatial.CellGrid l) := by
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
theorem first_nodeComp {l : ℕ} [NeZero l]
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
  have hcons' := first_stop_consistent hcons (k + 1)
  have hB' := first_basic_pred (trackStopAt T (k + 1)) hm hsk hB
  have hMD' := first_drift_pred (trackStopAt T (k + 1)) hMD
  have hRet' := first_returns_pred (trackStopAt T (k + 1)) hlam hRet
  have hCH' := first_stop_compare T (Nat.le_succ k) (by omega) hCH
  have hd' : Spatial.SpatialData.ofResp d = (trackStopAt T (k + 1)).dat k := by
    rw [first_stop_dat T (Nat.succ_ne_self k).symm]
    exact hd
  intro G hG
  have hℓ0 : 0 ≤ ellOf d := by unfold ellOf; positivity
  have hGκ := first_comparable_mono G hℓ0 hκ.1 hκ.2 hG
  have hw : ∀ w ∈ W, LegComp d (ellOf d) G κm κp mlo' mhi' b' B' Cε (fun _ => RsF w) {w} :=
    fun w hw => hNC w hw (trackStopAt T (k + 1)) m η Λ e lam k hcons' hs hs1 hB' hη0 (hηW w hw)
      hMD' hΛ0 (hΛW w hw) hRet' he0 (heW w hw) hCH' d hd' hh hℓ G hGκ
  refine ⟨(hw 1 hW).1, fun w hwW => ?_⟩
  have h := (hw w hwW).2 w (Finset.mem_singleton_self w)
  rw [hRst w hwW]
  exact h

end Tools

/-! ### The comparisons with the entrance at a node are adapted

The comparisons `LegComp` of a leg with the original entrance (the cell masses, the form bounds
(9.1) on every comparable grid, and the compactness (9.7)) at a measurable family of states are a
measurable event: the scale `ℓ` and the distances `ρ_ab` are deterministic, the cell grids form a
countable type, and each bound is closed in its test vector. -/

section CompMeas

variable {l : ℕ} [NeZero l] {Ω : Type*} [MeasurableSpace Ω]

/-- The cell form (9.1) of a grid is continuous in the test vector. -/
theorem first_form_cont (G : Spatial.CellGrid l) (c : Site l → ℝ) :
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
theorem first_cellMass_meas (G : Spatial.CellGrid l) {c : Ω → Site l → ℝ}
    (hc : Measurable c) (I : Fin G.k₁ × Fin G.k₂) : Measurable fun ω => G.cellMass (c ω) I := by
  unfold Spatial.CellGrid.cellMass
  refine Finset.measurable_sum _ fun a _ => ?_
  by_cases h : G.cell a = I
  · simp only [h, ite_true]
    exact (measurable_pi_apply a).comp hc
  · simp only [h, ite_false]
    exact measurable_const

/-- The cell form (9.1) of a grid is measurable in measurable masses. -/
theorem first_form_meas (G : Spatial.CellGrid l) {c : Ω → Site l → ℝ}
    (hc : Measurable c) (f : Site l → ℝ) : Measurable fun ω => G.form (c ω) f := by
  have hca : ∀ a, Measurable fun ω => c ω a := fun a => (measurable_pi_apply a).comp hc
  have hmean : ∀ I, Measurable fun ω => G.cellMean (c ω) f I := fun I => by
    unfold Spatial.CellGrid.cellMean
    refine Measurable.div (Finset.measurable_sum _ fun a _ => ?_)
        (first_cellMass_meas G hc I)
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
theorem first_imp_meas {p : Prop} {Q : Ω → Prop} (h : p → MeasurableSet {ω | Q ω}) :
    MeasurableSet {ω | p → Q ω} := by
  by_cases hp : p
  · simpa only [hp, forall_const] using h hp
  · simp only [hp, IsEmpty.forall_iff, Set.ofPred_true, MeasurableSet.univ]

variable (m₀ β₀ : ℝ) {Gf : Ω → Matrix (Site l) (Site l) ℂ} {ν : Ω → Site l → ℂ}

/-- `D_ab` of (5.9) at a measurable family of states is measurable. -/
theorem first_D_meas (hG : Measurable Gf) (hν : Measurable ν) (a b : Site l) :
    Measurable fun ω => (uniform_dat m₀ β₀ Gf ν ω).D a b := by
  have hC : Measurable fun ω => (uniform_dat m₀ β₀ Gf ν ω).C a b :=
    (uniform_C_meas m₀ β₀ hG hν).eval_matrix
  have hc := uniform_mass_meas m₀ β₀ (G := Gf) hν
  have hca : ∀ a, Measurable fun ω => (uniform_dat m₀ β₀ Gf ν ω).mass a := fun a =>
    (measurable_pi_apply a).comp hc
  unfold RespData.D
  exact (hC.norm.pow_const 2).div ((measurable_const.mul (hca a)).mul (hca b))

/-- The Laplacian `𝓛` at a measurable family of states is measurable entrywise. -/
theorem first_Lap_meas (hG : Measurable Gf) (hν : Measurable ν) (a b : Site l) :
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
theorem first_l2c_meas {c : Ω → Site l → ℝ} {M : Ω → Matrix (Site l) (Site l) ℂ}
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
theorem first_legComp_meas (hG : Measurable Gf) (hν : Measurable ν)
    (ℓ κm κp mlo mhi b B Cε : ℝ) (Rst : ℝ → ℝ) (W : Finset ℝ) :
    MeasurableSet {ω | ∀ G : Spatial.CellGrid l, G.Comparable (1 / 2) 2 ℓ →
      LegComp (uniform_dat m₀ β₀ Gf ν ω) ℓ G κm κp mlo mhi b B Cε Rst W} := by
  classical
  have := first_cellGrid_countable (l := l)
  have hc := uniform_mass_meas m₀ β₀ (G := Gf) hν
  have hca : ∀ a, Measurable fun ω => (uniform_dat m₀ β₀ Gf ν ω).mass a := fun a =>
    (measurable_pi_apply a).comp hc
  have hP : ∀ a b, Measurable fun ω => (uniform_dat m₀ β₀ Gf ν ω).P a b := fun a b =>
    (hca b).mul (first_D_meas m₀ β₀ hG hν a b)
  have hlap : ∀ f, Measurable fun ω => lapForm (uniform_dat m₀ β₀ Gf ν ω) f := fun f => by
    unfold lapForm
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum _ fun a _ => measurable_const.mul
      (Finset.measurable_sum _ fun b _ => (first_Lap_meas m₀ β₀ hG hν a b).mul_const _)
  have hlapc : ∀ ω, Continuous fun f => lapForm (uniform_dat m₀ β₀ Gf ν ω) f := fun ω => by
    unfold lapForm
    exact continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  -- the first clause: masses and form bounds on every comparable grid
  have h1 : MeasurableSet {ω | ∀ G' : Spatial.CellGrid l, G'.Comparable κm κp ℓ →
      (∀ I, mlo ≤ G'.cellMass (uniform_dat m₀ β₀ Gf ν ω).mass I ∧
        G'.cellMass (uniform_dat m₀ β₀ Gf ν ω).mass I ≤ mhi) ∧
      FormBounds (uniform_dat m₀ β₀ Gf ν ω) G' b B} := by
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun G' => first_imp_meas fun _ => ?_
    rw [Set.ofPred_and, Set.ofPred_forall]
    refine (MeasurableSet.iInter fun I => ?_).inter ?_
    · rw [Set.ofPred_and]
      exact (measurableSet_le measurable_const (first_cellMass_meas G' hc I)).inter
        (measurableSet_le (first_cellMass_meas G' hc I) measurable_const)
    · unfold FormBounds
      simp only [forall_and, Set.ofPred_and]
      exact (uniform_meas_forall _ _ (fun f => (first_form_meas G' hc f).const_mul b) hlap
        (fun ω => (first_form_cont G' _).const_mul b) hlapc).inter
        (uniform_meas_forall _ _ hlap (fun f => (first_form_meas G' hc f).const_mul B) hlapc
          (fun ω => (first_form_cont G' _).const_mul B))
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
      refine first_l2c_meas hc (fun a b => ?_) w
      simp only [Matrix.of_apply]
      by_cases h : (a, b) ∈ S
      · simp only [h, ite_true]
        exact Complex.measurable_ofReal.comp (hP a b)
      · simp only [h, ite_false]
        exact measurable_const
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun G => first_imp_meas fun _ => ?_
  unfold LegComp
  rw [Set.ofPred_and]
  refine h1.inter ?_
  simp only [Set.ofPred_forall]
  exact Finset.measurableSet_biInter _ fun w _ => h2 G w

end CompMeas

/-! ### The events of a run are adapted

The resolvent of the state of a run at a node is measurable for the past at that node; hence
the comparisons `LegComp` of a leg at its node `j` are an event of the past at `ret p + j`, and
the common event with (9.2) at `ρ₁` and the singleton source bounds at the incoming trace of
return `i` (`RetGood`) is an event of the past at `ret i`. -/

section RunMeas

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

omit [NeZero l] in
/-- The draw of step `k` at a site is measurable for the past at any node `K > k`. -/
theorem first_draw_meas (k K : ℕ) (hk : k < K) (y : Site l) :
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
theorem first_state_adapted (r : Run l n Ωs) (hγ : 0 < r.γ) (hB : r.BaseOK)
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
          first_draw_meas (n := n) (Ωs := Ωs) (r.k₀ + m) (r.k₀ + (m + 1)) (by omega) y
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
theorem first_datG_meas (r : Run l n Ωs) (gp : GuardPar) (aH Ng N0 AF D : ℝ)
    (h : RunHyps r gp aH Ng N0 AF D) (j : ℕ) :
    Measurable[gridPast (r.k₀ + j)] fun ω => (r.dat ω j).G := by
  have hγ : 0 < r.γ := h.2.2.2.2.1.1
  obtain ⟨-, -, hG⟩ := rootField_smooth' (l := l) r.E r.γ hγ
  have hB := h.2.1
  have hθ : Measurable[gridPast (r.k₀ + j)] fun ω =>
      (⟨r.H0 ω, hB.2 ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}) :=
    (hB.1.mono (gridPast_mono (Nat.le_add_right _ _)) le_rfl).subtype_mk
  have hst := first_state_adapted r hγ hB h.2.2.1 j
  have hc := hG.comp (hθ.prodMk (hst.prodMk (measurable_const (a := r.t j))))
  exact hc

/-- The comparisons `LegComp` of leg `p` at its node `j`, on every grid `(1/2, 2)`-comparable
at a deterministic scale `ℓ`, are an event of the past at `ret p + j`. -/
theorem first_trk_meas (R : LegRun l n Ωs) (hR : R.OK) (gp : GuardPar)
    (aH Ng N0 AF D : ℝ) (hH : ∀ i, RunHyps (R.leg i) gp aH Ng N0 AF D) (p j : ℕ)
    (ℓ κm κp mlo mhi b B Cε : ℝ) (Rst : ℝ → ℝ) (W : Finset ℝ) :
    MeasurableSet[gridPast (R.ret p + j)] {ω | ∀ G : Spatial.CellGrid l,
      G.Comparable (1 / 2) 2 ℓ →
      LegComp ((R.leg p).dat ω j) ℓ G κm κp mlo mhi b B Cε Rst W} := by
  have hG := first_datG_meas (R.leg p) gp aH Ng N0 AF D (hH p) j
  have hν := uniform_datν_meas (R.leg p) gp aH Ng N0 AF D (hH p) j
  rw [hR.2.1 p] at hG hν
  exact @first_legComp_meas l _ _ (gridPast (R.ret p + j)) (1 / (R.leg p).γ)
    (remVar (R.leg p).γ ((R.leg p).t j)) (fun ω => ((R.leg p).dat ω j).G)
    (fun ω => ((R.leg p).dat ω j).ν) hG hν ℓ κm κp mlo mhi b B Cε Rst W

/-- The event `RetGood` at the incoming trace of return `i` is an event of the past at
`ret i`. -/
theorem first_retGood_meas (R : LegRun l n Ωs) (hR : R.OK) (gp : GuardPar)
    (aH Ng N0 AF D : ℝ) (hH : ∀ i, RunHyps (R.leg i) gp aH Ng N0 AF D)
    (hcomp : ∀ i c, Measurable[gridPast (R.ret i)] fun ω => R.comp i c ω)
    (cg : ℕ → Spatial.CellGrid l) (T : ℕ → ℝ) (αret q Hn An : ℝ) (m' : ℕ) (S : ℕ → ℝ)
    (m : ℂ) (ρ₀ κm : ℝ) (i : ℕ) :
    MeasurableSet[gridPast (R.ret i)] {ω | RetGood R ω cg T αret q Hn An m' S m ρ₀ κm i} := by
  have hret : StrictMono R.ret := hR.1
  set r := R.leg (i - 1) with hr
  set j := R.ret i - R.ret (i - 1) with hj
  have hkj : r.k₀ + j = R.ret i := by
    rw [hr, hR.2.1 (i - 1), hj]
    exact Nat.add_sub_cancel' (hret.monotone (Nat.sub_le i 1))
  have hG := first_datG_meas r gp aH Ng N0 AF D (hH (i - 1)) j
  have hν := uniform_datν_meas r gp aH Ng N0 AF D (hH (i - 1)) j
  rw [hkj] at hG hν
  have hΔ : ∀ c, Measurable[gridPast (R.ret i)] fun ω => R.comp (i - 1) c ω := fun c =>
    (hcomp (i - 1) c).mono (gridPast_mono (hret.monotone (Nat.sub_le i 1))) le_rfl
  have hU := @uniform_unifGood_meas l _ (GridSpace (Site l) n Ωs) (gridPast (R.ret i))
    (1 / r.γ) (remVar r.γ (r.t j)) (fun ω => (r.dat ω j).G) (fun ω => (r.dat ω j).ν) hG hν
    (fun c ω => R.comp (i - 1) c ω) hΔ (cg i) (R.nc (i - 1)) αret (T i) q Hn An (4 * m')
    (m' + 10) S m ρ₀ (1 / 4)
  have hE := @uniform_empErr_meas l _ (GridSpace (Site l) n Ωs) (gridPast (R.ret i))
    (1 / r.γ) (remVar r.γ (r.t j)) (fun ω => (r.dat ω j).G) (fun ω => (r.dat ω j).ν) hν m
    (min ρ₀ κm) (1 / 4)
  have hS : ∀ x, MeasurableSet[gridPast (R.ret i)] {ω | SourceBoundOn (R.datAt ω (i - 1) (R.ret i))
      (srcSpace (0 : Matrix (Site l) (Site l) ℂ) x) (Real.exp (-(T i / 200))) (m' + 10) S} :=
    fun x => @uniform_srcBound_meas l _ (GridSpace (Site l) n Ωs) (gridPast (R.ret i))
      (1 / r.γ) (remVar r.γ (r.t j)) (fun ω => (r.dat ω j).G) (fun ω => (r.dat ω j).ν) hG hν
      (fun _ => 0) measurable_const x _ (m' + 10) S
  unfold RetGood
  rw [Set.ofPred_and, Set.ofPred_and, Set.ofPred_forall]
  exact hU.inter (hE.inter (MeasurableSet.iInter hS))

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The state of a run with `γ > 0` has `h = β/𝔪 > 0`. -/
theorem first_dat_h (r : Run l n Ωs) (hγ : 0 < r.γ) (ω : GridSpace (Site l) n Ωs)
    (j : ℕ) : 0 < (r.dat ω j).h := by
  change 0 < remVar r.γ (r.t j) / (1 / r.γ)
  unfold remVar
  positivity

/-- The time of node `j` of leg `i` is the grid time of the absolute node `ret i + j`. -/
theorem first_leg_t (R : LegRun l n Ωs) (hR : R.OK) (i j : ℕ) :
    (R.leg i).t j = gridTime (R.leg 0).g (R.ret i + j) := by
  unfold Run.t
  rw [(hR.2.2.1 i).2.2.2.1, hR.2.1 i]

/-- The comparisons `LegComp` at every node `j` of a leg `p < J` that lies before a node `k₁` of the
track, `ret 0 + k₁ ≤ ret (p + 1)`, reached before the joint stop (§9.2.4 [sc-B19-12], §18.2
[re:uniform]), at every accuracy of `W` and on every grid `(1/2, 2)`-comparable at the node scale:
from the node comparisons of §6.1.3 applied to the track of the legs stopped at the incoming trace
of node `ret p − ret 0 + j + 1`, given the basic data, (6.1) with tolerance `η₀` and the returns
(6.2) of the stopped tracks up to `k₁`, and (6.14) with error `e₀` up to `k₁`. -/
theorem first_trk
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
    (hp : p < R.J) (k₁ : ℕ) (hk₁ : R.ret 0 + k₁ ≤ R.ret (p + 1)) (hreach : k₁ ≤ R.uStop ω)
    (hcons : (R.legTrack Gr ω).Consistent)
    (hsn : ∀ j, R.ret 0 + j < n → (R.legTrack Gr ω).s j < (R.legTrack Gr ω).s (j + 1) ∧
      (R.legTrack Gr ω).s (j + 1) - (R.legTrack Gr ω).s j ≤ 1)
    (hB : ∀ k, k ≤ k₁ → (trackStopAt (R.legTrack Gr ω) k).BasicHyp
      (1 / (R.leg 0).γ) κm κp mlo mhi bin Bin J0 J60 k)
    (hMD : ∀ k, k ≤ k₁ →
      (trackStopAt (R.legTrack Gr ω) k).MassDrift η₀ k)
    (hRet : ∀ k, k ≤ k₁ →
      (trackStopAt (R.legTrack Gr ω) k).Returns (1 / (R.leg 0).γ) κm κp 1 Λ lam k)
    (hCH : (R.legTrack Gr ω).CompareHyp e₀ k₁) :
    ∀ j, R.ret p + j < R.ret 0 + k₁ → ∀ G : Spatial.CellGrid l,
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
  have hn : R.ret 0 + k₁ ≤ n := by
    have := min_le_right (R.ret (R.J + 1)) n
    omega
  obtain ⟨k, hkd⟩ : ∃ k, k = R.ret p - R.ret 0 + j := ⟨_, rfl⟩
  have hk : R.ret 0 + k = R.ret p + j := by omega
  have hk1 : k + 1 ≤ k₁ := by omega
  have hs : ∀ j' < k, (R.legTrack Gr ω).s j' < (R.legTrack Gr ω).s (j' + 1) :=
    fun j' hj' => (hsn j' (by omega)).1
  have hs1 : ∀ j' < k, (R.legTrack Gr ω).s (j' + 1) - (R.legTrack Gr ω).s j' ≤ 1 :=
    fun j' hj' => (hsn j' (by omega)).2
  have hsk : (R.legTrack Gr ω).s k ≤ (R.legTrack Gr ω).s (k + 1) := (hsn k (by omega)).1.le
  have hidx : R.legIdx (R.ret 0 + k) = p := first_legIdx_eq R hret hp.le (by omega)
      (by omega)
  have hdat : (R.leg p).dat ω j = R.datAt ω p (R.ret p + j) := by
    unfold LegRun.datAt
    rw [Nat.add_sub_cancel_left]
  have hd : Spatial.SpatialData.ofResp ((R.leg p).dat ω j) = (R.legTrack Gr ω).dat k := by
    change _ = Spatial.SpatialData.ofResp (R.datAt ω (R.legIdx (R.ret 0 + k)) (R.ret 0 + k))
    rw [hidx, hk, hdat]
  have hγp : 0 < (R.leg p).γ := by rw [(hR.2.2.1 p).2.1]; exact hγ
  have hh : 0 < ((R.leg p).dat ω j).h := first_dat_h (R.leg p) hγp ω j
  have hℓt : ellOf ((R.leg p).dat ω j) = Spatial.ellAt (1 / (R.leg 0).γ) ((R.leg p).t j) := by
    rw [hdat, uniform_ellOf_datAt R hR hγ (Nat.le_add_right _ _), first_leg_t R hR]
  have hℓ : ellOf ((R.leg p).dat ω j) =
      Spatial.ellAt (1 / (R.leg 0).γ) ((R.legTrack Gr ω).s k) := by
    rw [hℓt, first_leg_t R hR]
    change _ = Spatial.ellAt (1 / (R.leg 0).γ) (gridTime (R.leg 0).g (R.ret 0 + k))
    rw [hk]
  rw [← hℓt] at hG ⊢
  exact first_nodeComp κm κp mlo mhi bin Bin J0 J60 mlo' mhi' b' B' Cε W hW RsF e0F η0F Λ0F
    Rst ⟨by linarith [hκ.2.1], by linarith [hκ.2.2]⟩ hNC hRst (R.legTrack Gr ω)
    (1 / (R.leg 0).γ) η₀ Λ e₀ lam k k₁ (by positivity) hcons hs hs1 hsk
    (hB (k + 1) (by omega)) hη₀ hηW (hMD (k + 1) (by omega)) hΛ0 hΛW hlam
    (hRet (k + 1) (by omega)) he₀ heW hCH hk1 _ hd hh hℓ G hG

/-- The premises of the node comparisons along leg `p < J` (§6.1.3, §6.2.1 [sc-B3-1], §18.2
[re:uniform]): with the leg in force active and the band (9.2), (6.1) of tolerance `η₀/2` at every
node before `k₁`, `ret 0 + k₁ ≤ ret (p + 1)`, the one-step bound with `3ε ≤ log 2` and `4ε ≤ η₀`,
the warm entrance, and no forbidden return among `1, …, p`, the track of the legs stopped at the
incoming trace of any node `k ≤ k₁` has the basic data, (6.1) with tolerance `η₀` and the returns
(6.2) with gap `1`. -/
theorem first_stopHyps (R : LegRun l n Ωs) (hR : R.OK) (hγ : 0 < (R.leg 0).γ)
    (Gr : ℕ → Spatial.CellGrid l) (ω : GridSpace (Site l) n Ωs) (m : ℂ)
    (ρ₁ η₀ ε tw qin εi Kf Cm ym ρ₀ b B κm κp Λ : ℝ) (G0 : Spatial.CellGrid l)
    (low : Finset ℕ) (K : ℕ → ℝ) (lam : ℕ → ℝ) (Bd : ℕ → Set (GridSpace (Site l) n Ωs))
    (p : ℕ) (hp : p < R.J) (k₁ : ℕ) (hk₁ : R.ret 0 + k₁ ≤ R.ret (p + 1))
    (hκ : 0 < κm ∧ κm ≤ 1 / 4 ∧ 4 ≤ κp) (hρ₁ : 0 < ρ₁ ∧ ρ₁ ≤ κm)
    (hym : 1 ≤ ym) (hγ1 : 1 ≤ ρ₁ * (1 / (R.leg 0).γ)) (hγ2 : 2 ≤ 1 / (R.leg 0).γ)
    (hlog : Real.log (1 / (R.leg 0).γ) ≤ gridTime (R.leg 0).g (R.ret R.J))
    (hTJ : gridTime (R.leg 0).g (R.ret R.J) ≤ pVol l / 100) (hl2 : 2 ≤ (l : ℝ))
    (hε0 : 0 ≤ ε) (hε3 : 3 * ε ≤ Real.log 2) (hε2 : 2 * ε ≤ η₀ / 2)
    (hact : ∀ j < k₁, R.ActAt ω j)
    (hband : ∀ j < k₁, uniform_band R m ρ₁ (η₀ / 2) j ω)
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
    (∀ k, k ≤ k₁ → (trackStopAt (R.legTrack Gr ω) k).BasicHyp
      (1 / (R.leg 0).γ) κm κp (9 / 32 * ρ₁ ^ 2) (2 * (Cm + 1) ^ 2 * (2 * κp + 1) ^ 2) b B
      (K 0) (K 60) k) ∧
    (∀ k, k ≤ k₁ → (trackStopAt (R.legTrack Gr ω) k).MassDrift η₀ k) ∧
    (∀ k, k ≤ k₁ →
      (trackStopAt (R.legTrack Gr ω) k).Returns (1 / (R.leg 0).γ) κm κp 1 Λ lam k) := by
  have hret : StrictMono R.ret := hR.1
  have hpJ : R.ret (p + 1) ≤ R.ret R.J := hret.monotone hp
  have hB : ∀ k, k ≤ k₁ → (trackStopAt (R.legTrack Gr ω) k).BasicHyp
      (1 / (R.leg 0).γ) κm κp (9 / 32 * ρ₁ ^ 2) (2 * (Cm + 1) ^ 2 * (2 * κp + 1) ^ 2) b B
      (K 0) (K 60) k := fun k hk =>
    uniform_stop_basic R hR hγ Gr ω k m ρ₁ (η₀ / 2) ε tw qin εi Kf Cm ym ρ₀ b B κm κp G0 low K
      hκ hρ₁ hym hγ1 hγ2 hlog hTJ hl2 hε3 ((Nat.add_le_add_left hk _).trans (hk₁.trans hpJ))
      (fun j hj => hact j (by omega))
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

/-- The operator bound of line 2 of (6.23) is monotone in its bound `0 ≤ s ≤ t`. -/
theorem first_opNormLe_mono {M : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (h : OpNormLe M s) : OpNormLe M t := by
  intro x
  refine (h x).trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun a _ => by positivity))
  exact pow_le_pow_left₀ hs hst 2

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- A leg `p < J` reached at `ret (p + 1)` before the joint stop is alive through leg `p` up to
`ret (p + 1)`. -/
theorem first_alive_ret (R : LegRun l n Ωs) (hret : StrictMono R.ret)
    (ω : GridSpace (Site l) n Ωs) {p : ℕ} (hp : p < R.J)
    (hreach : R.ret (p + 1) - R.ret 0 ≤ R.uStop ω) : R.AliveTo ω p (R.ret (p + 1)) := by
  have h0p : R.ret 0 ≤ R.ret p := hret.monotone (Nat.zero_le _)
  have hpp : R.ret p < R.ret (p + 1) := hret (Nat.lt_succ_self p)
  have h := first_alive_of_uStop R ω (j := R.ret (p + 1) - R.ret 0 - 1) (by omega)
  rwa [first_legIdx_eq R hret hp.le (by omega) (by omega),
    show R.ret 0 + (R.ret (p + 1) - R.ret 0 - 1) + 1 = R.ret (p + 1) by omega] at h

/-- The global clauses `RetGlob` at the incoming trace of the return `p + 1` reached before the
joint stop (§18.2 [re:uniform], (18.4) [re:masses], line 2 of (6.23)): off the
failure events of (18.4) with rates at most `1/4` and of line 2 of (6.23), with
`q_in, q² ≤ q − gap` and the three error terms at most `gap/3`; (9.2) at `ρ₀ ≥ ρ₁` follows from
(9.2) at `ρ₁`. -/
theorem first_glob (R : LegRun l n Ωs) (hR : R.OK) (ω : GridSpace (Site l) n Ωs)
    (p : ℕ) (hp : p < R.J) (hreach : R.ret (p + 1) - R.ret 0 ≤ R.uStop ω) (m : ℂ)
    (ρ₀ κm q qin gap a c Cj : ℝ) (rk : ℕ → ℕ) (rate : ℕ → ℝ)
    (Gj : ℕ → Set (GridSpace (Site l) n Ωs)) (hγ : 0 < (R.leg 0).γ)
    (hGj : ∀ i' < p, ω ∈ Gj i') (hrate : rate p ≤ 1 / 4)
    (hMR : ¬ ∃ i ≤ R.J, ∃ j, R.ret i ≤ j ∧ j ≤ R.ret (i + 1) ∧ (∀ i' < i, ω ∈ Gj i') ∧
      R.AliveTo ω i j ∧ ¬ EmpErr (R.datAt ω i j) m (min ρ₀ κm) (rate i))
    (hGL : ¬ ∃ i ≤ R.J, ∃ j, R.ret i ≤ j ∧ j ≤ R.ret (i + 1) ∧ (∀ i' < i, ω ∈ Gj i') ∧
      R.AliveTo ω i j ∧
      ¬ OpNormLe (R.legQ ω i j)
        (Real.exp (-(gridTime (R.leg 0).g j - gridTime (R.leg 0).g (R.ret 0))) * qin +
          (1 - Real.exp (-(gridTime (R.leg 0).g j - gridTime (R.leg 0).g (R.ret 0)))) *
            (q ^ 2 + a) + c + Cj * (∑ i' ∈ Finset.range i, (rk i' : ℝ)) * (R.leg 0).γ))
    (hqin0 : 0 ≤ qin) (hqin : qin ≤ q - gap) (hq2 : q ^ 2 ≤ q - gap) (ha0 : 0 ≤ a)
    (ha : a ≤ gap / 3) (hc0 : 0 ≤ c) (hc : c ≤ gap / 3) (hCj : 0 ≤ Cj)
    (hd : Cj * (∑ i' ∈ Finset.range R.J, (rk i' : ℝ)) * (R.leg 0).γ ≤ gap / 3) :
    RetGlob R ω q m ρ₀ κm (p + 1) := by
  have hret : StrictMono R.ret := hR.1
  have hpp : R.ret p < R.ret (p + 1) := hret (Nat.lt_succ_self p)
  have hal := first_alive_ret R hret ω hp hreach
  have hE : EmpErr (R.datAt ω p (R.ret (p + 1))) m (min ρ₀ κm) (1 / 4) := by
    by_contra hE
    exact hMR ⟨p, hp.le, R.ret (p + 1), hpp.le, le_rfl, hGj, hal,
      fun h => hE (i9_empErr_mono h hrate)⟩
  have hQ : OpNormLe (R.legQ ω p (R.ret (p + 1))) q := by
    set e := Real.exp (-(gridTime (R.leg 0).g (R.ret (p + 1)) - gridTime (R.leg 0).g (R.ret 0)))
      with he
    have hΔ : 0 ≤ gridTime (R.leg 0).g (R.ret (p + 1)) - gridTime (R.leg 0).g (R.ret 0) :=
      sub_nonneg.2 (chain_time_mono _ (hret.monotone (Nat.zero_le _)))
    have he0 : 0 < e := Real.exp_pos _
    have he1 : e ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hs : (∑ i' ∈ Finset.range p, (rk i' : ℝ)) ≤ ∑ i' ∈ Finset.range R.J, (rk i' : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hp.le)
        fun _ _ _ => Nat.cast_nonneg _
    have hs0 : 0 ≤ ∑ i' ∈ Finset.range p, (rk i' : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hd' : Cj * (∑ i' ∈ Finset.range p, (rk i' : ℝ)) * (R.leg 0).γ ≤ gap / 3 := by
      refine le_trans ?_ hd
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hCj) hγ.le
    have hd0 : 0 ≤ Cj * (∑ i' ∈ Finset.range p, (rk i' : ℝ)) * (R.leg 0).γ := by positivity
    have h1 : e * qin ≤ e * (q - gap) := mul_le_mul_of_nonneg_left hqin he0.le
    have h2 : (1 - e) * (q ^ 2 + a) ≤ (1 - e) * (q - gap + a) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h3 : (1 - e) * a ≤ a := by nlinarith
    have hX0 : 0 ≤ e * qin + (1 - e) * (q ^ 2 + a) + c +
        Cj * (∑ i' ∈ Finset.range p, (rk i' : ℝ)) * (R.leg 0).γ := by
      have : 0 ≤ (1 - e) * (q ^ 2 + a) := mul_nonneg (by linarith) (by positivity)
      have : 0 ≤ e * qin := mul_nonneg he0.le hqin0
      linarith
    by_contra hcon
    exact hGL ⟨p, hp.le, R.ret (p + 1), hpp.le, le_rfl, hGj, hal, fun h =>
      hcon (first_opNormLe_mono hX0 (by nlinarith) h)⟩
  have hℓ : 0 ≤ ellOf (R.datAt ω p (R.ret (p + 1))) := by unfold ellOf; positivity
  refine ⟨?_, ?_, ?_⟩
  · simp only [Nat.add_sub_cancel]
    exact hQ
  · simpa only [Nat.add_sub_cancel] using
      uniform_empErr_mono (min_le_left ρ₀ κm) le_rfl hℓ hE
  · simpa only [Nat.add_sub_cancel] using hE

end RunMeas

/-! ### Scalar rows of the constants chain -/

section Rows

/-- A power of a weight `0 < δ ≤ 1`, `δ ≤ 10^{−12}/(X + 1)`, times `0 ≤ Y ≤ X`, is at most
`10^{−12}`. -/
theorem first_row_pow {δ X Y : ℝ} {k : ℕ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hδX : δ ≤ 1 / (10 ^ 12 * (X + 1))) (hY0 : 0 ≤ Y) (hYX : Y ≤ X) (hk : 1 ≤ k) :
    δ ^ k * Y ≤ 1 / 10 ^ 12 := by
  have hX0 : 0 ≤ X := hY0.trans hYX
  have h1 := mul_le_mul_of_nonneg_right
    ((pow_le_of_le_one hδ.le hδ1 (show k ≠ 0 by omega)).trans hδX) hY0
  have h2 : 1 / (10 ^ 12 * (X + 1)) * Y ≤ 1 / 10 ^ 12 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

/-- The `D_j` row of the low restarts: `2H₀° < H₀° + H₀⁺e^{−(s−i)/100}` and
`H_j⁺ ≥ max(D, 0)H₀⁺/H₀°` give `D ≤ H_j° + H_j⁺e^{−(s−i)/100}`. -/
theorem first_row_ceil {Dv Hc0 Hp0 Hcj Hpj i s : ℝ} (hHc0 : 0 < Hc0) (hHcj : 0 < Hcj)
    (hHpj : max Dv 0 * Hp0 / Hc0 ≤ Hpj) (hlt : 2 * Hc0 < ceilH Hc0 Hp0 i s) :
    Dv ≤ ceilH Hcj Hpj i s := by
  unfold ceilH at hlt ⊢
  have he0 : 0 < Real.exp (-(s - i) / 100) := Real.exp_pos _
  have hlt' : Hc0 < Hp0 * Real.exp (-(s - i) / 100) := by linarith
  have hD : max Dv 0 * Hp0 ≤ Hpj * Hc0 := by
    rw [div_le_iff₀ hHc0] at hHpj
    linarith
  have hY : max Dv 0 * Hc0 ≤ max Dv 0 * (Hp0 * Real.exp (-(s - i) / 100)) :=
    mul_le_mul_of_nonneg_left hlt'.le (le_max_right _ _)
  have hZ : max Dv 0 ≤ Hpj * Real.exp (-(s - i) / 100) := by
    by_contra hcon
    push Not at hcon
    have h1 := mul_lt_mul_of_pos_right hcon hHc0
    nlinarith [le_max_right Dv 0]
  linarith [le_max_left Dv 0]

/-- The union of §18.2 [re:uniform]: if `A′_p ⊆ A` and each leg `p < J` fails on `A′_p` with
conditional probability `(V² + V + 4)V^{−D}`, four global events fail on `A` with conditional
probability `V^{−(D−1)}` and `V^{−D}`, `J + 1 ≤ L`, `L ≥ 2`, `D ≥ 81`, and every bad point of `A`
lies in one of these events, then the bad event fails on `A` with conditional probability
`V^{−76}`, `V = L²`. -/
theorem first_union {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (l : ℕ)
    (hl : (2 : ℝ) ≤ l) (D : ℝ) (hD : 81 ≤ D) (J : ℕ) (hJ : (J : ℝ) + 1 ≤ l) (A : Set Ω)
    (Ap Lb : ℕ → Set Ω) (G1 G2 G3 G4 Bad : Set Ω) (hAp : ∀ p, Ap p ⊆ A)
    (hLb : ∀ p < J, μ (Ap p ∩ Lb p) ≤
      ENNReal.ofReal ((((l : ℝ) ^ 2) ^ 2 + (l : ℝ) ^ 2 + 4) * ((l : ℝ) ^ 2) ^ (-D)) * μ (Ap p))
    (h1 : CondFail l μ A G1 (D - 1)) (h2 : CondFail l μ A G2 D) (h3 : CondFail l μ A G3 D)
    (h4 : CondFail l μ A G4 D)
    (hsub : ∀ ω ∈ A, ω ∈ Bad → (∃ p < J, ω ∈ Ap p ∧ ω ∈ Lb p) ∨ ω ∈ G1 ∨ ω ∈ G2 ∨ ω ∈ G3 ∨
      ω ∈ G4) :
    CondFail l μ A Bad 76 := by
  classical
  set V : ℝ := (l : ℝ) ^ 2 with hV
  have hV4 : 4 ≤ V := by rw [hV]; nlinarith
  have hV0 : 0 < V := by linarith
  have hV1 : 1 ≤ V := by linarith
  have hpow : ∀ x : ℝ, 0 ≤ V ^ x := fun x => Real.rpow_nonneg hV0.le x
  -- every piece fails with conditional probability `V^{−(D−3)}`
  have hmono : ∀ {B : Set Ω} {x y : ℝ}, x ≤ y → CondFail l μ A B y → CondFail l μ A B x := by
    intro B x y hxy h
    unfold CondFail at h ⊢
    refine h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    exact Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
  have hleg : ∀ p < J, CondFail l μ A (Ap p ∩ Lb p) (D - 3) := by
    intro p hp
    unfold CondFail
    have hc : (V ^ 2 + V + 4) * V ^ (-D) ≤ V ^ (-(D - 3)) := by
      have e : V ^ (-(D - 3)) = V ^ 3 * V ^ (-D) := by
        rw [show -(D - 3) = 3 + -D by ring, Real.rpow_add hV0]
        norm_cast
      rw [e]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (hpow _)
    calc μ (A ∩ (Ap p ∩ Lb p)) ≤ μ (Ap p ∩ Lb p) := measure_mono Set.inter_subset_right
      _ ≤ ENNReal.ofReal ((V ^ 2 + V + 4) * V ^ (-D)) * μ (Ap p) := hLb p hp
      _ ≤ ENNReal.ofReal (V ^ (-(D - 3))) * μ A :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal hc) (measure_mono (hAp p))
  set B : ℕ → Set Ω := fun k => if k < J then Ap k ∩ Lb k else if k = J then G1 else
    if k = J + 1 then G2 else if k = J + 2 then G3 else G4 with hB
  have hU := uniform_condFail_biUnion l μ A B (Finset.range (J + 4)) (D - 3) 76
    (fun k hk => by
      have hk4 : k < J + 4 := Finset.mem_range.1 hk
      simp only [hB]
      split_ifs with c0 c1 c2 c3
      · exact hleg k c0
      · exact hmono (by linarith) h1
      · exact hmono (by linarith) h2
      · exact hmono (by linarith) h3
      · exact hmono (by linarith) h4) (by
      rw [Finset.card_range]
      have hJV : ((J + 4 : ℕ) : ℝ) ≤ V ^ ((D - 3) - 76) := by
        have h2' : V ^ (2 : ℝ) ≤ V ^ ((D - 3) - 76) :=
          Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
        rw [Real.rpow_two] at h2'
        have hJ4 : (J : ℝ) + 4 ≤ V ^ 2 := by
          rw [hV]
          have hl0 : (0 : ℝ) ≤ l := by linarith
          nlinarith [mul_le_mul hl hl (by norm_num) hl0]
        push_cast
        linarith
      have e : V ^ (-(76 : ℝ)) = V ^ ((D - 3) - 76) * V ^ (-(D - 3)) := by
        rw [← Real.rpow_add hV0]
        ring_nf
      rw [e]
      exact mul_le_mul_of_nonneg_right hJV (hpow _))
  refine uniform_condFail_mono l μ hU fun ω hωA hω => ?_
  simp only [Set.mem_ofPred_eq, Finset.mem_range]
  rcases hsub ω hωA hω with ⟨p, hp, h⟩ | h | h | h | h
  · exact ⟨p, by omega, by simp only [hB, hp, ite_true]; exact h⟩
  · exact ⟨J, by omega, by simp only [hB, lt_irrefl, ite_false, ite_true]; exact h⟩
  · exact ⟨J + 1, by omega, by
      simp only [hB, show ¬ J + 1 < J by omega, show J + 1 ≠ J by omega, ite_false, ite_true]
      exact h⟩
  · exact ⟨J + 2, by omega, by
      simp only [hB, show ¬ J + 2 < J by omega, show J + 2 ≠ J by omega,
        show J + 2 ≠ J + 1 by omega, ite_false, ite_true]
      exact h⟩
  · exact ⟨J + 3, by omega, by
      simp only [hB, show ¬ J + 3 < J by omega, show J + 3 ≠ J by omega,
        show J + 3 ≠ J + 1 by omega, show J + 3 ≠ J + 2 by omega, ite_false]
      exact h⟩

/-- The scalar rows of leg `0` (§9.2.4 [sc-B19-12], §18.2 [re:uniform]): the leg starts at
`t_w` with `i_c = (2 + ε_i⁺)t_w + log 2K_f⁺` and `i_e = ε_i⁺t_w + log K_f⁺`; with
`C₁(1 + t_w) ≤ T₁`, `log K_f⁺ ≤ t_w` and `C₁` above the thresholds of the rows. -/
theorem first_rows_zero {tw T1 C1 Cinit ηsrc αret Cκ εp Kfp : ℝ} (htw : 0 ≤ tw)
    (hT1 : C1 * (1 + tw) ≤ T1) (hC1 : 1 ≤ C1) (hη : 0 < ηsrc) (hα : 0 < αret)
    (hC1e : (3 + 100 * Cinit) / ηsrc ≤ C1) (hC1κ : 400 * Cκ ≤ C1)
    (hC1f : 70 * (4 + εp + Real.log (2 * Kfp)) / αret ≤ C1) (hCinit : 2 * εp + 4 ≤ Cinit)
    (hKf : Real.log Kfp ≤ tw) (hεp : 0 ≤ εp) (hKfp : 1 ≤ Kfp) :
    (3 + 100 * Cinit) * tw + 1 ≤ ηsrc * T1 ∧ 400 * Cκ ≤ T1 ∧
      εp * tw + Real.log Kfp ≤ 100 * Cinit * tw ∧
      35 * (1 + ((2 + εp) * tw + Real.log (2 * Kfp))) ≤ αret * T1 / 2 := by
  have hCtw : C1 ≤ C1 * (1 + tw) := le_mul_of_one_le_right (by linarith) (by linarith)
  have hL2 : 0 ≤ Real.log (2 * Kfp) := Real.log_nonneg (by linarith)
  refine ⟨?_, by linarith, ?_, ?_⟩
  · have h1 : 3 + 100 * Cinit ≤ ηsrc * C1 := by rwa [div_le_iff₀' hη] at hC1e
    have h2 : ηsrc * (C1 * (1 + tw)) ≤ ηsrc * T1 := mul_le_mul_of_nonneg_left hT1 hη.le
    nlinarith
  · nlinarith
  · have h1 : 70 * (4 + εp + Real.log (2 * Kfp)) ≤ αret * C1 := by
      rwa [div_le_iff₀' hα] at hC1f
    have h2 : αret * (C1 * (1 + tw)) ≤ αret * T1 := mul_le_mul_of_nonneg_left hT1 hα.le
    nlinarith

/-- The scalar rows of a leg `p ≥ 1` (§18.2 [re:uniform]): the leg starts at `T_p` with
`i_c = (2 + 7τ)T_p + log 2` and `i_e = 7τT_p`; with `R_*T_p ≤ T_{p+1}`, `T_p ≥ 834` and `R_*`
above the thresholds of the rows. -/
theorem first_rows_succ {Tp Tq Rs Cinit ηsrc αret τ : ℝ} (hTp : 834 ≤ Tp)
    (hstep : Rs * Tp ≤ Tq) (hη : 0 < ηsrc) (hα : 0 < αret) (hτ : 0 < τ) (hτ1 : τ ≤ 1 / 40000)
    (hRsη : (4 + 100 * Cinit) / ηsrc ≤ Rs) (hRsα : 141 / αret ≤ Rs) (hCinit : 2 ≤ Cinit) :
    (3 + 100 * Cinit) * Tp + 1 ≤ ηsrc * Tq ∧ 7 * τ * Tp ≤ 100 * Cinit * Tp ∧
      35 * (1 + ((2 + 7 * τ) * Tp + Real.log 2)) ≤ αret * Tq / 2 := by
  have hTp0 : 0 ≤ Tp := by linarith
  refine ⟨?_, by nlinarith, ?_⟩
  · have h1 : 4 + 100 * Cinit ≤ ηsrc * Rs := by rwa [div_le_iff₀' hη] at hRsη
    have h2 : ηsrc * (Rs * Tp) ≤ ηsrc * Tq := mul_le_mul_of_nonneg_left hstep hη.le
    nlinarith
  · have h1 : 141 ≤ αret * Rs := by rwa [div_le_iff₀' hα] at hRsα
    have h2 : αret * (Rs * Tp) ≤ αret * Tq := mul_le_mul_of_nonneg_left hstep hα.le
    have hl2 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9
      linarith
    nlinarith

/-- The return times of §18.2 grow: with `T₁ > 0` and `R_*T_i ≤ T_{i+1}`, `R_* ≥ 2`, for
`1 ≤ i < J`, one has `T₁ ≤ T_b` and `2T_a ≤ T_b` for `1 ≤ a < b ≤ J`. -/
theorem first_grow (T : ℕ → ℝ) (J : ℕ) (Rs : ℝ) (hRs : 2 ≤ Rs) (h1 : 0 < T 1)
    (hstep : ∀ i, 1 ≤ i → i < J → Rs * T i ≤ T (i + 1)) :
    (∀ b, 1 ≤ b → b ≤ J → T 1 ≤ T b) ∧ (∀ a b, 1 ≤ a → a + 1 ≤ b → b ≤ J → 2 * T a ≤ T b) := by
  have hA : ∀ b, 1 ≤ b → b ≤ J → T 1 ≤ T b := by
    intro b hb
    induction b, hb using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ b hb ih =>
      intro hbJ
      have h := hstep b hb (by omega)
      have h' := ih (by omega)
      have h0 : 0 ≤ T b := by linarith
      have := mul_le_mul_of_nonneg_right hRs h0
      linarith
  refine ⟨hA, fun a b ha hab hbJ => ?_⟩
  induction b, hab using Nat.le_induction with
  | base =>
    have h := hstep a ha (by omega)
    have h0 : 0 ≤ T a := by have := hA a ha (by omega); linarith
    have := mul_le_mul_of_nonneg_right hRs h0
    linarith
  | succ b hb ih =>
    have h := hstep b (by omega) (by omega)
    have h' := ih (by omega)
    have h0 : 0 ≤ T b := by have := hA b (by omega) (by omega); linarith
    have := mul_le_mul_of_nonneg_right hRs h0
    linarith

/-- The scalar rows of the step at a return of time `t` (§18.2 [re:uniform]), with `𝔪 = 1/γ`,
`log 𝔪 ≤ t_w`, `C₁(1 + t_w) ≤ t ≤ p/100`, `L ≥ 2` and `C₁ ≥ max(4000·max(c_K, 1), C_log,
4 log κ₊)`: `C_log log(e𝔪) ≤ t`, `κ₊ℓ_t ≤ e^t`, the charge inequality with `K = 𝔪^{max(c_K,1)}`,
and `ℓ_t ≤ L`, where `ℓ_t = 𝔪e^{t/2}`. -/
theorem first_retRows (l : ℕ) [NeZero l] (γ tw t C1 Clog κp cK τ αret : ℝ) (hγ : 0 < γ)
    (hγ1 : γ ≤ 1) (htw : Real.log (1 / γ) ≤ tw)
    (hC1 : max (4000 * max cK 1) (max Clog (4 * Real.log κp)) ≤ C1) (ht : C1 * (1 + tw) ≤ t)
    (htp : t ≤ pVol l / 100) (hl : 2 ≤ (l : ℝ)) (hκp : 4 ≤ κp) (hτ : 0 < τ)
    (hτb : τ ≤ 1 / 40000) (hα : 0 < αret) (hατ : αret ≤ τ / 10 ^ 5) :
    Clog * Real.log (Real.exp 1 * (1 / γ)) ≤ t ∧ κp * Spatial.ellAt (1 / γ) t ≤ Real.exp t ∧
    Real.exp (-(1 / 200 * t)) * ((1 / γ) ^ max cK 1 + ((1 / γ) ^ max cK 1) ^ 2 *
          Real.exp (5 * τ * t)) ^ 2 *
        ((1 / γ) ^ max cK 1 * Real.exp (αret * t) + Real.exp (-(1 / 200 * t))) ≤ 1 ∧
    Spatial.ellAt (1 / γ) t ≤ l := by
  have ha : 1 ≤ 1 / γ := by rw [le_div_iff₀ hγ]; linarith
  have ha0 : 0 < 1 / γ := by positivity
  have hL0 : 0 ≤ Real.log (1 / γ) := Real.log_nonneg ha
  have htw0 : 0 ≤ tw := hL0.trans htw
  have hc1 : (1 : ℝ) ≤ max cK 1 := le_max_right _ _
  have hCa : 4000 * max cK 1 ≤ C1 := (le_max_left _ _).trans hC1
  have hCb : Clog ≤ C1 := ((le_max_left _ _).trans (le_max_right _ _)).trans hC1
  have hCc : 4 * Real.log κp ≤ C1 := ((le_max_right _ _).trans (le_max_right _ _)).trans hC1
  have hC4000 : 4000 ≤ C1 := by linarith
  have hC0 : 0 ≤ C1 := by linarith
  have hexp : C1 * (1 + tw) = C1 + C1 * tw := by ring
  have hCtw : C1 * Real.log (1 / γ) ≤ C1 * tw := mul_le_mul_of_nonneg_left htw hC0
  have hCtw0 : 0 ≤ C1 * tw := mul_nonneg hC0 htw0
  have htC : C1 ≤ t := by linarith
  have ht0 : 0 ≤ t := by linarith
  have hLt : C1 * Real.log (1 / γ) ≤ t := by linarith
  have hcLt : 4000 * max cK 1 * Real.log (1 / γ) ≤ t :=
    le_trans (mul_le_mul_of_nonneg_right hCa hL0) hLt
  have hL4000 : 4000 * Real.log (1 / γ) ≤ t :=
    le_trans (mul_le_mul_of_nonneg_right hC4000 hL0) hLt
  have hexpL : Real.exp (Real.log (1 / γ)) = 1 / γ := Real.exp_log ha0
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Real.log_mul (Real.exp_pos 1).ne' ha0.ne', Real.log_exp]
    have h1 : Clog * (1 + Real.log (1 / γ)) ≤ C1 * (1 + Real.log (1 / γ)) :=
      mul_le_mul_of_nonneg_right hCb (by linarith)
    have h2 : C1 * (1 + Real.log (1 / γ)) ≤ C1 * (1 + tw) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  · unfold Spatial.ellAt
    have hκ0 : (0 : ℝ) < κp := by linarith
    rw [← Real.exp_log hκ0, ← hexpL, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.2
    linarith
  · set K := (1 / γ) ^ max cK 1 with hK
    have hKe : K = Real.exp (max cK 1 * Real.log (1 / γ)) := by
      rw [hK, Real.rpow_def_of_pos ha0, mul_comm]
    have hK1 : 1 ≤ K := Real.one_le_rpow ha (by linarith)
    set e1 := Real.exp (-(1 / 200 * t)) with he1d
    set e5 := Real.exp (5 * τ * t) with he5d
    set eα := Real.exp (αret * t) with heαd
    have he1 : e1 ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have he5 : 1 ≤ e5 := Real.one_le_exp (by positivity)
    have heα : 1 ≤ eα := Real.one_le_exp (by positivity)
    have hK2 : K ≤ K ^ 2 * e5 := by
      have h1 : K * 1 ≤ K * K := mul_le_mul_of_nonneg_left hK1 (by linarith)
      have h2 : K * K * 1 ≤ K * K * e5 := mul_le_mul_of_nonneg_left he5 (by positivity)
      rw [sq]
      linarith
    have hA : K + K ^ 2 * e5 ≤ 2 * (K ^ 2 * e5) := by linarith
    have hKα : 1 ≤ K * eα := one_le_mul_of_one_le_of_one_le hK1 heα
    have hB : K * eα + e1 ≤ 2 * (K * eα) := by linarith
    have hs1 : e1 * (K + K ^ 2 * e5) ^ 2 * (K * eα + e1) ≤
        e1 * (2 * (K ^ 2 * e5)) ^ 2 * (2 * (K * eα)) := by
      have hK0 : 0 ≤ K := by linarith
      have hp1 : 0 ≤ K + K ^ 2 * e5 := by positivity
      have hp2 : 0 ≤ K * eα + e1 := by positivity
      gcongr
    have hpow : ∀ (k : ℕ) (x : ℝ), Real.exp ((k : ℝ) * x) = Real.exp x ^ k :=
      fun k x => Real.exp_natCast_mul k x
    have hid : e1 * (2 * (K ^ 2 * e5)) ^ 2 * (2 * (K * eα)) =
        8 * Real.exp (-(1 / 200 * t) + ((5 : ℕ) : ℝ) * (max cK 1 * Real.log (1 / γ)) +
          ((2 : ℕ) : ℝ) * (5 * τ * t) + αret * t) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_add, hpow, hpow, hKe]
      ring
    have hτt : τ * t ≤ 1 / 40000 * t := mul_le_mul_of_nonneg_right hτb ht0
    have hαt : αret * t ≤ 1 / 40000 * t :=
      mul_le_mul_of_nonneg_right (by linarith) ht0
    have hX : -(1 / 200 * t) + ((5 : ℕ) : ℝ) * (max cK 1 * Real.log (1 / γ)) +
        ((2 : ℕ) : ℝ) * (5 * τ * t) + αret * t ≤ -3 := by
      push_cast
      linarith
    have he3 : (8 : ℝ) ≤ Real.exp 3 := by
      have h := Real.exp_one_gt_d9
      have e : Real.exp 3 = Real.exp 1 ^ 3 := by
        rw [← hpow]
        norm_num
      have h27 : (2.7 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      rw [e]
      norm_num at h27
      linarith
    have hfin : 8 * Real.exp (-(1 / 200 * t) + ((5 : ℕ) : ℝ) * (max cK 1 * Real.log (1 / γ)) +
        ((2 : ℕ) : ℝ) * (5 * τ * t) + αret * t) ≤ 1 := by
      have h2 : Real.exp 3 * Real.exp (-3) = 1 := by rw [← Real.exp_add]; norm_num
      have h3 : 0 < Real.exp (-3) := Real.exp_pos _
      calc 8 * Real.exp (-(1 / 200 * t) + ((5 : ℕ) : ℝ) * (max cK 1 * Real.log (1 / γ)) +
            ((2 : ℕ) : ℝ) * (5 * τ * t) + αret * t) ≤ 8 * Real.exp (-3) := by
            gcongr
        _ ≤ Real.exp 3 * Real.exp (-3) := mul_le_mul_of_nonneg_right he3 h3.le
        _ = 1 := h2
    exact (hs1.trans_eq hid).trans hfin
  · unfold Spatial.ellAt
    have hl0 : (0 : ℝ) < l := by linarith
    rw [← hexpL, ← Real.exp_add, ← Real.exp_log hl0]
    apply Real.exp_le_exp.2
    have hp : pVol l = 1 + 2 * Real.log l := by
      unfold pVol
      rw [Real.log_pow]
      push_cast
      ring
    have hlog2 : Real.log 2 ≤ Real.log l := Real.log_le_log (by norm_num) hl
    have := Real.log_two_gt_d9
    rw [hp] at htp
    linarith

/-- The scalar consequences of `pγ ≤ c_p` with `c_p ≤ u²`, `c_p ≤ 1/K_f⁺` and `u` below the
thresholds of the run (§18.2 [re:uniform]): the scale `𝔪 = 1/γ` is at least `2`, `1/ρ₁`, `m₀`,
`K_f⁺`, `p` and `p/c_vol`, and `√(pγ)` is below the thresholds. -/
theorem first_scal (l : ℕ) [NeZero l] {γ cp u ρ₁ cvol m₀ CsM CMd η₀ gap CsG CG Jg Kf : ℝ}
    (hγ0 : 0 < γ) (hcpγ : pVol l * γ ≤ cp) (hcpu : cp ≤ u ^ 2) (hcpK : cp ≤ 1 / max Kf 1)
    (hud : u = min (min (min (1 / 2) ρ₁) (min cvol (1 / (|m₀| + 1))))
      (min (min (1 / (16 * CsM)) (η₀ / (4 * CMd)))
        (min (gap / (3 * (CsG * Jg + 1))) (gap / (3 * (CG + 1))))))
    (hu0 : 0 < u) (hγl : 1 / γ ≤ l) :
    1 ≤ pVol l ∧ γ ≤ 1 / 2 ∧ 2 ≤ 1 / γ ∧ 1 ≤ ρ₁ * (1 / γ) ∧ m₀ ≤ 1 / γ ∧
      pVol l ≤ cvol / γ ∧ pVol l ≤ 1 / γ ∧ (2 : ℝ) ≤ l ∧ max Kf 1 ≤ 1 / γ ∧
      Real.sqrt γ ≤ Real.sqrt (pVol l * γ) ∧ pVol l * γ ≤ u ∧ Real.sqrt (pVol l * γ) ≤ u ∧
      u ≤ 1 / (16 * CsM) ∧ u ≤ η₀ / (4 * CMd) ∧ u ≤ gap / (3 * (CsG * Jg + 1)) ∧
      u ≤ gap / (3 * (CG + 1)) := by
  have hl1 : (1 : ℝ) ≤ l := by
    have := NeZero.ne l
    exact_mod_cast Nat.one_le_iff_ne_zero.2 this
  have hp1 : 1 ≤ pVol l := by
    unfold pVol
    have := Real.log_nonneg (show (1 : ℝ) ≤ (l : ℝ) ^ 2 by nlinarith)
    linarith
  have hu1 : u ≤ 1 / 2 := by
    rw [hud]; exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have huρ : u ≤ ρ₁ := by
    rw [hud]; exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have huc : u ≤ cvol := by
    rw [hud]; exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hum : u ≤ 1 / (|m₀| + 1) := by
    rw [hud]; exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hu2 : u ^ 2 ≤ u := by nlinarith
  have hpγu : pVol l * γ ≤ u := hcpγ.trans (hcpu.trans hu2)
  have hγp : γ ≤ pVol l * γ := le_mul_of_one_le_left hγ0.le hp1
  have hγu : γ ≤ u := hγp.trans hpγu
  have hinv : ∀ x : ℝ, 0 < x → γ ≤ 1 / x → x ≤ 1 / γ := fun x hx h => by
    rw [le_div_iff₀ hγ0]
    rw [le_div_iff₀ hx] at h
    linarith
  have hsq : Real.sqrt (pVol l * γ) ≤ u := by
    have := Real.sqrt_le_sqrt (hcpγ.trans hcpu)
    rwa [Real.sqrt_sq hu0.le] at this
  have h2 : 2 ≤ 1 / γ := hinv 2 (by norm_num) (by linarith)
  refine ⟨hp1, by linarith, h2, ?_, ?_, ?_, ?_, h2.trans hγl, ?_, Real.sqrt_le_sqrt hγp, hpγu,
    hsq, ?_, ?_, ?_, ?_⟩
  · rw [mul_one_div, le_div_iff₀ hγ0]
    linarith
  · have := hinv _ (by positivity) (hγu.trans hum)
    linarith [le_abs_self m₀]
  · rw [le_div_iff₀ hγ0]
    linarith
  · rw [le_div_iff₀ hγ0]
    linarith
  · exact hinv _ (by positivity) (hγp.trans (hcpγ.trans hcpK))
  · rw [hud]; exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  · rw [hud]; exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  · rw [hud]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  · rw [hud]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))

end Rows

/-! ### The run

The failure events of one run: the step at a return, the global clauses of the leg failures, the
comparisons along the legs at the nodes of a leg, and the union over the legs. -/

section Run

open scoped Classical in
/-- (6.2) at the return `ret (i + 1)` of the track of the legs (§10.3.2 [sc-B22-2], §18.2
[re:uniform]): from the step at a return, applied to the incoming trace when it has the common
event and (9.2) with error `1/4` at `ρ₁`, with error `C(2r_iγ)`. -/
theorem first_retStep (gp : GuardPar)
    (κm κp ρ₁ cK ym Cmp τ αret Hn An Clog Crs srs m₀rs C1 tw a0 : ℝ) (m' : ℕ) (S : ℕ → ℝ)
    (hStep :
      ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ T : ℝ) (Z : Site l → ℝ)
        (cg : Spatial.CellGrid l) (N r : ℕ) (Δ : ℕ → Matrix (Site l) (Site l) ℂ)
        (F : ℕ → Finset (Site l)) (acc : ℕ → Prop) (m : ℂ) (ρ₀ : ℝ),
        RealSym H0 → 0 < γ → γ ≤ 1 → m₀rs ≤ 1 / γ →
        Clog * Real.log (Real.exp 1 * (1 / γ)) ≤ T → T ≤ pVol l / 100 → pVol l ≤ 1 / γ →
        2 * (r : ℝ) * γ ≤ srs → 2 * (Crs * (2 * (r : ℝ) * γ)) ≤ 1 - gp.q →
        κp * Spatial.ellAt (1 / γ) T ≤ Real.exp T →
        Real.exp (-(1 / 200 * T)) * ((1 / γ) ^ max cK 1 + ((1 / γ) ^ max cK 1) ^ 2 *
            Real.exp (5 * τ * T)) ^ 2 *
          ((1 / γ) ^ max cK 1 * Real.exp (αret * T) + Real.exp (-(1 / 200 * T))) ≤ 1 →
        1 ≤ ρ₁ * Spatial.ellAt (1 / γ) T → Spatial.ellAt (1 / γ) T ≤ l →
        HopRange H0 ((1 / γ) ^ cK) →
        (∀ c < N, OrdComp (Δ c) (F c) r ((1 / γ) ^ cK)) →
        (∀ c c', c < N → c' < N → c ≠ c' → Separated (F c) (F c') T) →
        (∀ c < N, (acc c ↔ ∀ x, InverseTests (stateData' H0 E γ (Z, T)) (Δ c) (F c) x
          (Real.exp (5 * τ * T)) (Real.exp (-(2 * τ * T))))) →
        cg.Comparable κm κp (Spatial.ellAt (1 / γ) T) → ym ≤ m.im → ‖m‖ ≤ Cmp →
        UnifGood (stateData' H0 E γ (Z, T)) cg N Δ αret T gp.q Hn An (4 * m') (m' + 10) S m ρ₀
          (1 / 4) →
        EmpErr (stateData' H0 E γ (Z, T)) m ρ₁ (1 / 4) →
        (uniform_cycGrid cg κm κp (Spatial.ellAt (1 / γ) T)).ReturnHyp
            (Spatial.SpatialData.ofResp (stateData' H0 E γ (Z, T)))
            (Spatial.SpatialData.ofResp
              (stateData' (H0 + ∑ c ∈ (Finset.range N).filter acc, Δ c) E γ (Z, T)))
            (Crs * (2 * (r : ℝ) * γ)) ∧
          ∀ (x₀ y₀ : ZMod l) (Rr : ℕ), ρ₁ * ellOf (stateData' H0 E γ (Z, T)) ≤ Rr →
            Real.sqrt (∑ a ∈ sqrW x₀ y₀ Rr,
              ‖(stateData' (H0 + ∑ c ∈ (Finset.range N).filter acc, Δ c) E γ (Z, T)).ν a -
                (stateData' H0 E γ (Z, T)).ν a‖ ^ 2) ≤ Crs * (2 * (r : ℝ) * γ) * Rr)
    {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (R : LegRun l n Ωs) (hR : R.OK) (cg : ℕ → Spatial.CellGrid l) (T : ℕ → ℝ) (rk : ℕ → ℕ)
    (m : ℂ) (ρ₀ : ℝ) (ω : GridSpace (Site l) n Ωs) (i : ℕ) (hi : i < R.J)
    (hRS : RealSym ((R.leg i).H0 ω)) (hγ0 : 0 < (R.leg 0).γ) (hγ1 : (R.leg 0).γ ≤ 1)
    (hm₀ : m₀rs ≤ 1 / (R.leg 0).γ) (hvol1 : pVol l ≤ 1 / (R.leg 0).γ) (hl2 : (2 : ℝ) ≤ l)
    (hργ : 1 ≤ ρ₁ * (1 / (R.leg 0).γ)) (hlog : Real.log (1 / (R.leg 0).γ) ≤ tw)
    (hC1 : max (4000 * max cK 1) (max Clog (4 * Real.log κp)) ≤ C1) (hκp : 4 ≤ κp)
    (hτ : 0 < τ) (hτb : τ ≤ 1 / 40000) (hα : 0 < αret) (hατ : αret ≤ τ / 10 ^ 5)
    (hCrs : 0 < Crs) (hq1 : gp.q < 1) (ha0s : a0 ≤ srs / 2)
    (ha0q : a0 ≤ (1 - gp.q) / (4 * Crs)) (hymm : ym ≤ m.im) (hmC : ‖m‖ ≤ Cmp)
    (hT : ∀ i, T i = gridTime (R.leg 0).g (R.ret i)) (hTi : C1 * (1 + tw) ≤ T (i + 1))
    (hTiJ : T (i + 1) ≤ pVol l / 100) (ha0i : ((rk i : ℝ) + 1) * (R.leg 0).γ ≤ a0)
    (hHop : HopRange ((R.leg i).H0 ω) ((1 / (R.leg 0).γ) ^ cK))
    (hord : ∀ c, c < R.nc i →
      OrdComp (R.comp i c ω) (R.supp i c ω) (rk i) ((1 / (R.leg 0).γ) ^ cK))
    (hsep : ∀ c c', c < R.nc i → c' < R.nc i → c ≠ c' →
      Separated (R.supp i c ω) (R.supp i c' ω) (T (i + 1)))
    (hacc : ∀ c, c < R.nc i → (R.acc i c ω ↔ ∀ x, InverseTests (R.datAt ω i (R.ret (i + 1)))
      (R.comp i c ω) (R.supp i c ω) x (Real.exp (5 * τ * T (i + 1)))
        (Real.exp (-(2 * τ * T (i + 1))))))
    (hcg : (cg (i + 1)).Comparable κm κp (Spatial.ellAt (1 / (R.leg 0).γ) (T (i + 1))))
    (hUG : UnifGood (R.datAt ω i (R.ret (i + 1))) (cg (i + 1)) (R.nc i)
      (fun c => R.comp i c ω) αret (T (i + 1)) gp.q Hn An (4 * m') (m' + 10) S m ρ₀ (1 / 4))
    (hE : EmpErr (R.datAt ω i (R.ret (i + 1))) m ρ₁ (1 / 4)) :
    (uniform_legGrid R cg κm κp (R.ret (i + 1) - R.ret 0)).ReturnHyp
      ((R.legTrack (uniform_legGrid R cg κm κp) ω).pre (R.ret (i + 1) - R.ret 0))
      ((R.legTrack (uniform_legGrid R cg κm κp) ω).dat (R.ret (i + 1) - R.ret 0))
      (Crs * (2 * (rk i : ℝ) * (R.leg 0).γ)) := by
  obtain ⟨e1, -⟩ := uniform_datAt_ret R hR i ω
  rw [← hT (i + 1)] at e1
  rw [e1] at hUG hE
  obtain ⟨hrClog, hrκ, hrch, hrℓ⟩ := first_retRows l (R.leg 0).γ tw (T (i + 1)) C1 Clog κp cK
    τ αret hγ0 hγ1 hlog hC1 hTi hTiJ hl2 hκp hτ hτb hα hατ
  have hTi0 : 0 ≤ T (i + 1) := by
    have h1 : 1000 ≤ C1 := by
      have := le_max_right cK 1
      linarith [le_max_left (4000 * max cK 1) (max Clog (4 * Real.log κp))]
    have h2 := Real.log_nonneg (show (1 : ℝ) ≤ 1 / (R.leg 0).γ by
      rw [le_div_iff₀ hγ0]; linarith)
    nlinarith
  have hρℓ : 1 ≤ ρ₁ * Spatial.ellAt (1 / (R.leg 0).γ) (T (i + 1)) := by
    unfold Spatial.ellAt
    have h1 : 1 ≤ Real.exp (T (i + 1) / 2) := Real.one_le_exp (by linarith)
    have h0 : 0 ≤ ρ₁ * (1 / (R.leg 0).γ) := by linarith
    calc (1 : ℝ) ≤ ρ₁ * (1 / (R.leg 0).γ) * 1 := by linarith
      _ ≤ ρ₁ * (1 / (R.leg 0).γ) * Real.exp (T (i + 1) / 2) := mul_le_mul_of_nonneg_left h1 h0
      _ = _ := by ring
  have hrγ : (rk i : ℝ) * (R.leg 0).γ ≤ a0 := by linarith
  have hrs : 2 * (rk i : ℝ) * (R.leg 0).γ ≤ srs := by linarith
  have hrq : 2 * (Crs * (2 * (rk i : ℝ) * (R.leg 0).γ)) ≤ 1 - gp.q := by
    have h2 : 4 * Crs * ((rk i : ℝ) * (R.leg 0).γ) ≤ 4 * Crs * ((1 - gp.q) / (4 * Crs)) :=
      mul_le_mul_of_nonneg_left (hrγ.trans ha0q) (by positivity)
    have h3 : 4 * Crs * ((1 - gp.q) / (4 * Crs)) = 1 - gp.q := by field_simp
    linarith
  have hst := hStep l ((R.leg i).H0 ω) (R.leg 0).E (R.leg 0).γ (T (i + 1))
    ((R.leg i).st ω (R.ret (i + 1) - R.ret i)).2 (cg (i + 1)) (R.nc i) (rk i)
    (fun c => R.comp i c ω) (fun c => R.supp i c ω) (fun c => R.acc i c ω) m ρ₀ hRS hγ0 hγ1
    hm₀ hrClog hTiJ hvol1 hrs hrq hrκ hrch hρℓ hrℓ hHop hord hsep
    (fun c hc => by rw [← e1]; exact hacc c hc) hcg hymm hmC hUG hE
  refine uniform_legTrack_ret R hR cg κm κp _ hi ω ?_
  rw [← hT (i + 1)]
  exact hst.1

/-- A coefficient `K ≥ 0` times `x ≤ g/(3(K + 1))`, `g ≥ 0`, is at most `g/3`. -/
theorem first_frac {K x g : ℝ} (hK : 0 ≤ K) (hg : 0 ≤ g)
    (hx : x ≤ g / (3 * (K + 1))) : K * x ≤ g / 3 := by
  refine (mul_le_mul_of_nonneg_left hx hK).trans ?_
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

end Run

end Anderson2D.Inner
