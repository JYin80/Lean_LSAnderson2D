module

public import Anderson2D.Assign.RunTools

/-!
# The installation table of one mask

The table of §27.3 as a function of the draws: the blocks of all squares, join by join, with their
measurability and their dependence on the draws and on the mask.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Return
open Anderson2D.Stage Anderson2D.PathWarm Anderson2D.Lists Anderson2D.Regrade Anderson2D.RLists

noncomputable section

namespace Anderson2D.Assign

variable {n : ℕ}

/-- The data of the table: the frame, the cells of the host and of the primary squares, the
primary squares of the auxiliary squares and the threshold. -/
structure Run_Cfg (L k np n : ℕ) (κ I : Type) where
  /-- The frame. -/
  F : Fr n
  /-- The cells of the host. -/
  cH : ℕ → Site L → κ
  /-- The cells of the primary squares. -/
  cP : ℕ → Tl k → Site np → κ
  /-- The primary square of an auxiliary square. -/
  la : I → Tl k
  /-- The threshold `H_act`. -/
  Hact : ℝ

/-- The tile of a square. -/
def Run_Cfg.tl {L k np : ℕ} {κ I : Type} (C : Run_Cfg L k np n κ I) (u : Tl k ⊕ I) : Tl k :=
  Sum.elim id C.la u

/-- The conditions on the data of the table: the sides, increasing joins and matching cells. -/
structure Run_Cfg.OK {L k np : ℕ} [NeZero L] {κ I : Type} (C : Run_Cfg L k np n κ I) : Prop where
  /-- At least four tiles on an axis. -/
  hk : 4 ≤ k
  /-- No empty tile. -/
  hkL : k ≤ L
  /-- The side of a primary square. -/
  hnp : np = 6 * Host.tileLen L k
  /-- The joins increase. -/
  mono : StrictMono C.F.k
  /-- The cells match. -/
  cell : ∀ j, CellMatch L k np (C.cH j) (C.cP j)

/-- Two histories of a square agree before the correction of the join `j`. -/
def Run_ag {l : ℕ} {κ : Type} (F : Fr n) (j : ℕ) (p p' : Run_HS l n κ) : Prop :=
  (∀ i < j, p.1 i = p'.1 i) ∧ ∀ i : Fin n, (i : ℕ) < F.k j → p.2 i = p'.2 i

variable {L k np : ℕ} [NeZero L] [NeZero np] {κ I : Type}

/-- The own metric of the square `u` before the correction of the join `j`. -/
def run_own (C : Run_Cfg L k np n κ I) (j : ℕ) (h : Tl k ⊕ I → Run_HS np n κ) (u : Tl k ⊕ I)
    (q : κ) : Matrix (Site np) (Site np) ℝ :=
  ownV ((run_hist (fun j => C.cP j (C.tl u)) (h u)).pre C.F j) (C.cP j (C.tl u)) q

/-- The metric of a host cell: the sum of the incident primary copies. -/
def run_hV (C : Run_Cfg L k np n κ I) (j : ℕ) (h : Tl k ⊕ I → Run_HS np n κ) (q : κ) :
    Matrix (Site L) (Site L) ℝ :=
  cellBlock (C.cH j) q (of fun x z => ∑ a : Tl k, open Classical in
    if Host.inWindow L k (ix a) x then run_own C j h (Sum.inl a) q
      (Host.primEmb L k np (ix a) x) (Host.primEmb L k np (ix a) z) else 0)

/-- The displacement of the join `j` in physical units. -/
def run_v (C : Run_Cfg L k np n κ I) (j : ℕ) (D : Fin n → Site L → ℝ) : Site L → ℝ :=
  fun x => C.F.sig j * C.F.stEnd j D x

/-- The cell `q` lies in a marked tile above the threshold. -/
def run_big (C : Run_Cfg L k np n κ I) (mk : Finset (Tl k)) (j : ℕ) (D : Fin n → Site L → ℝ)
    (q : κ) : Prop :=
  ∃ x, C.cH j x = q ∧ ∃ a ∈ mk, InTile L k a x ∧ C.Hact < tcost L k (C.F.stEnd j D) a

/-- The block of a host cell. -/
def run_hΦ (C : Run_Cfg L k np n κ I) (mk : Finset (Tl k)) (j : ℕ)
    (h : Tl k ⊕ I → Run_HS np n κ) (D : Fin n → Site L → ℝ) (q : κ) :
    Matrix (Site L) (Site L) ℝ :=
  primPhi (run_hV C j h q) C.F.dl (C.F.clp j) (run_big C mk j D q)
    (cut (C.cH j) q (run_v C j D))

/-- A host matrix on the window of `a` carried to the primary square. -/
def run_pull (L k np : ℕ) (a : Tl k) (M : Matrix (Site L) (Site L) ℝ) :
    Matrix (Site np) (Site np) ℝ := by
  classical exact of fun y y' =>
    if h : (∃ x, Host.inWindow L k (ix a) x ∧ Host.primEmb L k np (ix a) x = y) ∧
      (∃ x, Host.inWindow L k (ix a) x ∧ Host.primEmb L k np (ix a) x = y') then
      (M h.1.choose h.2.choose) else 0

/-- The correction of the join `j` on every square. -/
def run_blk (C : Run_Cfg L k np n κ I) (mk : Finset (Tl k)) (j : ℕ)
    (h : Tl k ⊕ I → Run_HS np n κ) (D : Fin n → Site L → ℝ) : Tl k ⊕ I → Run_Bk np κ
  | Sum.inl a => fun q => open Classical in
    if ∃ x, Host.inWindow L k (ix a) x ∧ C.cH j x = q then
      (run_pull L k np a (run_hV C j h q), run_pull L k np a (run_hΦ C mk j h D q))
    else (run_own C j h (Sum.inl a) q, 0)
  | Sum.inr i => fun q => (run_own C j h (Sum.inr i) q,
      auxPhi (run_own C j h (Sum.inr i) q) C.F.dl (C.F.clp j)
        ((∃ x, Host.inWindow L k (ix (C.la i)) x ∧ C.cH j x = q) ∧ run_big C mk j D q)
        (cut (C.cP j (C.la i)) q (toSq L k np (C.la i) (run_v C j D)))
        (cut (C.cP j (C.la i)) q fun y => C.F.sig j *
          (C.F.stEnd j (h (Sum.inl (C.la i))).2 y - C.F.stEnd j (h (Sum.inr i)).2 y)))

/-- The corrections of the joins before `m`, `0` afterwards. -/
def run_acc (C : Run_Cfg L k np n κ I) (mk : Finset (Tl k))
    (r : Tl k ⊕ I → Fin n → Site np → ℝ) (D : Fin n → Site L → ℝ) :
    ℕ → Tl k ⊕ I → ℕ → Run_Bk np κ
  | 0 => fun _ _ => 0
  | m + 1 => fun u j => if j = m then run_blk C mk m (fun u => (run_acc C mk r D m u, r u)) D u
      else run_acc C mk r D m u j

/-- The history of the square `u` in the table of the draws `r` and the displacement `D`. -/
def run_h (C : Run_Cfg L k np n κ I) (mk : Finset (Tl k))
    (r : Tl k ⊕ I → Fin n → Site np → ℝ) (D : Fin n → Site L → ℝ) (u : Tl k ⊕ I) :
    Run_HS np n κ := (fun j => run_acc C mk r D (j + 1) u j, r u)

/-! ### Dependence -/

/-- The standardized endpoint reads the draws of its stage. -/
theorem run_stEnd_congr {ι : Type} (F : Fr n) (j : ℕ) {G G' : Fin n → ι → ℝ} {x : ι}
    (h : ∀ i : Fin n, F.lo j ≤ i → (i : ℕ) < F.k j → G i x = G' i x) :
    F.stEnd j G x = F.stEnd j G' x := by
  unfold Fr.stEnd
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · rw [h i hi.1 hi.2]
  · rfl

omit [NeZero L] in
/-- The own metric reads the history before the join. -/
theorem run_own_congr {C : Run_Cfg L k np n κ I} (hm : StrictMono C.F.k) {j : ℕ}
    {h h' : Tl k ⊕ I → Run_HS np n κ} {u : Tl k ⊕ I} (H : Run_ag C.F j (h u) (h' u)) :
    run_own C j h u = run_own C j h' u := by
  have e : (run_hist (fun j => C.cP j (C.tl u)) (h u)).pre C.F j =
      (run_hist (fun j => C.cP j (C.tl u)) (h' u)).pre C.F j := by
    refine run_pre_congr (F := C.F) hm (fun _ _ => rfl) (fun i hi => ?_) (fun i hi => ?_) H.2
    · funext q
      simp only [run_hist, H.1 i hi]
    · funext q
      simp only [run_hist, H.1 i hi]
  funext q
  unfold run_own
  rw [e]

omit [NeZero L] in
/-- The own metric is supported on its cell. -/
theorem run_own_block (C : Run_Cfg L k np n κ I) (j : ℕ) (h : Tl k ⊕ I → Run_HS np n κ)
    (u : Tl k ⊕ I) (q : κ) :
    cellBlock (C.cP j (C.tl u)) q (run_own C j h u q) = run_own C j h u q :=
  resid_cellBlock_self fun _ _ h => run_ownV_supp _ _ _ h

omit [NeZero np] in
/-- A cell of the host lies in one tile. -/
theorem run_cell_tile {C : Run_Cfg L k np n κ I} (hC : C.OK) {j : ℕ} {x z : Site L}
    (h : C.cH j x = C.cH j z) : ∃ a : Tl k, InTile L k a x ∧ InTile L k a z := by
  obtain ⟨a, ha⟩ := resid_exists_tile hC.hk x
  exact ⟨a, ha, (hC.cell j).1 x z h a ha⟩

/-- Sites of one tile lie in the same windows. -/
theorem run_tile_win (hk : 4 ≤ k) {a : Tl k} {b : ℕ × ℕ} {x z : Site L} (hx : InTile L k a x)
    (hz : InTile L k a z) (h : Host.inWindow L k b x) : Host.inWindow L k b z :=
  resid_window_tile hk b x z (hz.1.trans hx.1.symm) (hz.2.trans hx.2.symm) h

omit [NeZero np] in
/-- The threshold condition reads the mask and the displacement on the tile of the cell. -/
private theorem run_big_congr {C : Run_Cfg L k np n κ I} (hC : C.OK) {mk mk' : Finset (Tl k)}
    {j : ℕ} {D D' : Fin n → Site L → ℝ} {x : Site L}
    (hD : ∀ z b, InTile L k b x → InTile L k b z → ∀ i : Fin n, (i : ℕ) < C.F.k j →
      D i z = D' i z)
    (hmk : ∀ b, InTile L k b x → (b ∈ mk ↔ b ∈ mk')) (h : run_big C mk j D (C.cH j x)) :
    run_big C mk' j D' (C.cH j x) := by
  classical
  obtain ⟨z, hz, a, ha, haz, hc⟩ := h
  have hax : InTile L k a x := (hC.cell j).1 z x hz a haz
  refine ⟨z, hz, a, (hmk a hax).1 ha, haz, hc.trans_eq ?_⟩
  unfold tcost
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [run_stEnd_congr (G' := D') C.F j fun i _ hi => hD y a hax (Finset.mem_filter.1 hy).2 i hi]

/-- The metric and the block of a host cell read the primary squares whose windows contain the
cell, and the displacement and the mask on its tile. -/
theorem run_host_congr {C : Run_Cfg L k np n κ I} (hC : C.OK) {mk mk' : Finset (Tl k)} {j : ℕ}
    {h h' : Tl k ⊕ I → Run_HS np n κ} {D D' : Fin n → Site L → ℝ} {x : Site L}
    (hh : ∀ b, Host.inWindow L k (ix b) x → Run_ag C.F j (h (Sum.inl b)) (h' (Sum.inl b)))
    (hD : ∀ z b, InTile L k b x → InTile L k b z → ∀ i : Fin n, (i : ℕ) < C.F.k j →
      D i z = D' i z)
    (hmk : ∀ b, InTile L k b x → (b ∈ mk ↔ b ∈ mk')) :
    run_hV C j h (C.cH j x) = run_hV C j h' (C.cH j x) ∧
      run_hΦ C mk j h D (C.cH j x) = run_hΦ C mk' j h' D' (C.cH j x) := by
  classical
  have h1 : run_hV C j h (C.cH j x) = run_hV C j h' (C.cH j x) := by
    ext z z'
    simp only [run_hV, cellBlock, of_apply]
    split_ifs with hc
    · refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs with ha
      · obtain ⟨b, hb1, hb2⟩ := run_cell_tile hC hc.1
        rw [run_own_congr hC.mono (hh a (run_tile_win hC.hk hb1 hb2 ha))]
      · rfl
    · rfl
  refine ⟨h1, ?_⟩
  have h2 : cut (C.cH j) (C.cH j x) (run_v C j D) = cut (C.cH j) (C.cH j x) (run_v C j D') := by
    funext z
    unfold cut run_v
    split_ifs with hc
    · obtain ⟨b, hb1, hb2⟩ := run_cell_tile hC hc
      rw [run_stEnd_congr (G' := D') C.F j fun i _ hi => hD z b hb2 hb1 i hi]
    · rfl
  have h3 : run_big C mk j D (C.cH j x) = run_big C mk' j D' (C.cH j x) :=
    propext ⟨run_big_congr hC hD hmk, run_big_congr hC (fun z b h1 h2 i hi =>
      (hD z b h1 h2 i hi).symm) fun b hb => (hmk b hb).symm⟩
  unfold run_hΦ
  rw [h1, h2, h3]

/-- The correction of a square at the join `j` reads its own history, the primary squares that
share a site with its primary window, and the displacement and the mask on this window. -/
theorem run_blk_congr {C : Run_Cfg L k np n κ I} (hC : C.OK) {mk mk' : Finset (Tl k)} {j : ℕ}
    {h h' : Tl k ⊕ I → Run_HS np n κ} {D D' : Fin n → Site L → ℝ} {u : Tl k ⊕ I}
    (hu : Run_ag C.F j (h u) (h' u))
    (ht : Run_ag C.F j (h (Sum.inl (C.tl u))) (h' (Sum.inl (C.tl u))))
    (hh : ∀ b x, Host.inWindow L k (ix (C.tl u)) x → Host.inWindow L k (ix b) x →
      Run_ag C.F j (h (Sum.inl b)) (h' (Sum.inl b)))
    (hD : ∀ x, Host.inWindow L k (ix (C.tl u)) x → ∀ i : Fin n, (i : ℕ) < C.F.k j →
      D i x = D' i x)
    (hmk : ∀ b x, Host.inWindow L k (ix (C.tl u)) x → InTile L k b x → (b ∈ mk ↔ b ∈ mk')) :
    run_blk C mk j h D u = run_blk C mk' j h' D' u := by
  classical
  have key : ∀ x, Host.inWindow L k (ix (C.tl u)) x →
      run_hV C j h (C.cH j x) = run_hV C j h' (C.cH j x) ∧
      run_hΦ C mk j h D (C.cH j x) = run_hΦ C mk' j h' D' (C.cH j x) ∧
      (run_big C mk j D (C.cH j x) ↔ run_big C mk' j D' (C.cH j x)) := by
    intro x hx
    have a1 : ∀ z b, InTile L k b x → InTile L k b z → ∀ i : Fin n, (i : ℕ) < C.F.k j →
        D i z = D' i z := fun z b h1 h2 i hi => hD z (run_tile_win hC.hk h1 h2 hx) i hi
    have a2 : ∀ b, InTile L k b x → (b ∈ mk ↔ b ∈ mk') := fun b hb => hmk b x hx hb
    obtain ⟨b1, b2⟩ := run_host_congr hC (h := h) (h' := h') (x := x) (fun b hb => hh b x hx hb)
      a1 a2
    exact ⟨b1, b2, run_big_congr hC a1 a2, run_big_congr hC
      (fun z b h1 h2 i hi => (a1 z b h1 h2 i hi).symm) fun b hb => (a2 b hb).symm⟩
  rcases u with a | i
  · funext q
    simp only [run_blk]
    by_cases hq : ∃ x, Host.inWindow L k (ix a) x ∧ C.cH j x = q
    · rw [ite_eq_left hq, ite_eq_left hq]
      obtain ⟨x, hx, rfl⟩ := hq
      rw [(key x hx).1, (key x hx).2.1]
    · rw [ite_eq_right hq, ite_eq_right hq, run_own_congr hC.mono hu]
  · funext q
    simp only [run_blk]
    have e1 : ((∃ x, Host.inWindow L k (ix (C.la i)) x ∧ C.cH j x = q) ∧ run_big C mk j D q) =
        ((∃ x, Host.inWindow L k (ix (C.la i)) x ∧ C.cH j x = q) ∧ run_big C mk' j D' q) := by
      refine propext (and_congr_right ?_)
      rintro ⟨x, hx, rfl⟩
      exact (key x hx).2.2
    have e2 : toSq L k np (C.la i) (run_v C j D) = toSq L k np (C.la i) (run_v C j D') := by
      funext y
      unfold toSq
      split_ifs with hy
      · unfold run_v
        rw [run_stEnd_congr (G' := D') C.F j fun i _ hi => hD _ hy.choose_spec.1 i hi]
      · rfl
    have ht' : Run_ag C.F j (h (Sum.inl (C.la i))) (h' (Sum.inl (C.la i))) := ht
    have e3 : (fun y => C.F.sig j *
          (C.F.stEnd j (h (Sum.inl (C.la i))).2 y - C.F.stEnd j (h (Sum.inr i)).2 y)) =
        fun y => C.F.sig j *
          (C.F.stEnd j (h' (Sum.inl (C.la i))).2 y - C.F.stEnd j (h' (Sum.inr i)).2 y) := by
      funext y
      rw [run_stEnd_congr (G' := (h' (Sum.inl (C.la i))).2) C.F j fun i' _ hi =>
          congrFun (ht'.2 i' hi) y,
        run_stEnd_congr (G' := (h' (Sum.inr i)).2) C.F j fun i' _ hi =>
          congrFun (hu.2 i' hi) y]
    rw [run_own_congr hC.mono hu, e1, e2, e3]

/-- The entries of the recursion are the corrections of the table. -/
theorem run_acc_eq (C : Run_Cfg L k np n κ I) (mk : Finset (Tl k))
    (r : Tl k ⊕ I → Fin n → Site np → ℝ) (D : Fin n → Site L → ℝ) (m : ℕ) (u : Tl k ⊕ I) (j : ℕ) :
    run_acc C mk r D m u j = if j < m then (run_h C mk r D u).1 j else 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hs : run_acc C mk r D (m + 1) u j = if j = m then
        run_blk C mk m (fun u => (run_acc C mk r D m u, r u)) D u else run_acc C mk r D m u j := rfl
    rcases lt_trichotomy j m with h | h | h
    · rw [ite_eq_left (show j < m + 1 by omega), hs, ite_eq_right h.ne, ih, ite_eq_left h]
    · subst h
      rw [ite_eq_left (Nat.lt_succ_self j)]
      rfl
    · rw [ite_eq_right (show ¬ j < m + 1 by omega), hs, ite_eq_right h.ne', ih,
        ite_eq_right (show ¬ j < m by omega)]

/-- The table solves the recursion: the correction of the join `j` is the one of the histories. -/
theorem run_h_eq {C : Run_Cfg L k np n κ I} (hC : C.OK) (mk : Finset (Tl k))
    (r : Tl k ⊕ I → Fin n → Site np → ℝ) (D : Fin n → Site L → ℝ) (u : Tl k ⊕ I) (j : ℕ) :
    (run_h C mk r D u).1 j = run_blk C mk j (run_h C mk r D) D u := by
  have h1 : (run_h C mk r D u).1 j =
      run_blk C mk j (fun u => (run_acc C mk r D j u, r u)) D u := by
    simp only [run_h, run_acc, ite_true]
  rw [h1]
  have h2 : ∀ v, Run_ag C.F j ((run_acc C mk r D j v, r v) : Run_HS np n κ)
      (run_h C mk r D v) := fun v =>
    ⟨fun i hi => (run_acc_eq C mk r D j v i).trans (ite_eq_left hi), fun _ _ => rfl⟩
  exact run_blk_congr hC (h2 u) (h2 _) (fun b _ _ _ => h2 _) (fun _ _ _ _ => rfl)
    fun _ _ _ _ => Iff.rfl

/-- The table before the correction of the join `j` reads the draws before the join. -/
theorem run_h_causal {C : Run_Cfg L k np n κ I} (hC : C.OK) (mk : Finset (Tl k))
    {r r' : Tl k ⊕ I → Fin n → Site np → ℝ} {D D' : Fin n → Site L → ℝ} (j : ℕ)
    (hr : ∀ u, ∀ i : Fin n, (i : ℕ) < C.F.k j → r u i = r' u i)
    (hD : ∀ i : Fin n, (i : ℕ) < C.F.k j → D i = D' i) (u : Tl k ⊕ I) :
    ∀ i ≤ j, (run_h C mk r D u).1 i = (run_h C mk r' D' u).1 i := by
  intro i hi
  induction i using Nat.strong_induction_on generalizing u with
  | _ i ih =>
    have hki : C.F.k i ≤ C.F.k j := hC.mono.monotone hi
    have h2 : ∀ v, Run_ag C.F i (run_h C mk r D v) (run_h C mk r' D' v) := fun v =>
      ⟨fun i' hi' => ih i' hi' v (by omega), fun i' hi' => hr v i' (by omega)⟩
    rw [run_h_eq hC, run_h_eq hC]
    exact run_blk_congr hC (h2 u) (h2 _) (fun b _ _ _ => h2 _)
      (fun x _ i' hi' => congrFun (hD i' (by omega)) x) fun _ _ _ _ => Iff.rfl

/-! ### Measurability -/

/-- The standardized endpoint is measurable in the draws. -/
theorem run_stEnd_meas {ι : Type} (F : Fr n) (j : ℕ) :
    Measurable fun G : Fin n → ι → ℝ => F.stEnd j G := by
  refine Measurable.of_eval fun x => ?_
  unfold Fr.stEnd
  refine (Finset.measurable_sum _ fun i _ => ?_).div_const _
  split_ifs
  · have h : Measurable fun G : Fin n → ι → ℝ => G i x := by fun_prop
    exact h.const_mul _
  · exact measurable_const

section Meas

variable {Ω : Type*} [MeasurableSpace Ω]

omit [NeZero L] in
/-- The own metric is measurable. -/
private theorem run_own_meas (C : Run_Cfg L k np n κ I) (hm : StrictMono C.F.k) (j : ℕ)
    {h : Ω → Tl k ⊕ I → Run_HS np n κ} (hh : ∀ u, Measurable fun ω => h ω u) (u : Tl k ⊕ I)
    (q : κ) : Measurable fun ω => run_own C j (h ω) u q :=
  (run_ownV_meas C.F hm (fun j => C.cP j (C.tl u)) j _ q).comp (hh u)

omit [NeZero L] in
/-- The metric of a host cell is measurable. -/
theorem run_hV_meas (C : Run_Cfg L k np n κ I) (hm : StrictMono C.F.k) (j : ℕ)
    {h : Ω → Tl k ⊕ I → Run_HS np n κ} (hh : ∀ u, Measurable fun ω => h ω u) (q : κ) :
    Measurable fun ω => run_hV C j (h ω) q := by
  refine (run_block_meas (C.cH j) q).comp (Measurable.of_eval_matrix _ fun x z => ?_)
  simp only [of_apply]
  refine Finset.measurable_sum _ fun a _ => ?_
  split_ifs
  · exact (run_own_meas C hm j hh (Sum.inl a) q).eval_matrix
  · exact measurable_const

omit [NeZero L] [NeZero np] in
/-- The displacement of a join is measurable. -/
private theorem run_v_meas (C : Run_Cfg L k np n κ I) (j : ℕ) {D : Ω → Fin n → Site L → ℝ}
    (hD : Measurable D) : Measurable fun ω => run_v C j (D ω) :=
  Measurable.of_eval fun x =>
    ((measurable_pi_apply x).comp ((run_stEnd_meas C.F j).comp hD)).const_mul _

/-- The cost of a tile is measurable. -/
theorem run_tcost_meas (a : Tl k) : Measurable fun u : Site L → ℝ => tcost L k u a := by
  unfold tcost
  exact Finset.measurable_sum _ fun x _ => (measurable_pi_apply x).pow_const 2

omit [NeZero np] in
/-- The threshold condition is measurable. -/
private theorem run_big_meas (C : Run_Cfg L k np n κ I) (mk : Finset (Tl k)) (j : ℕ)
    {D : Ω → Fin n → Site L → ℝ} (hD : Measurable D) (q : κ) :
    MeasurableSet {ω | run_big C mk j (D ω) q} := by
  have h : {ω | run_big C mk j (D ω) q} = ⋃ x : Site L, ⋃ (_ : C.cH j x = q), ⋃ a ∈ mk,
      ⋃ (_ : InTile L k a x), {ω | C.Hact < tcost L k (C.F.stEnd j (D ω)) a} := by
    ext ω
    simp only [run_big, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  rw [h]
  exact MeasurableSet.iUnion fun x => MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun a =>
    MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => measurableSet_lt measurable_const
      ((run_tcost_meas a).comp ((run_stEnd_meas C.F j).comp hD))

omit [MeasurableSpace Ω] in
/-- The restriction to a cell is measurable. -/
private theorem run_cut_meas {l : ℕ} (cell : Site l → κ) (q : κ) : Measurable (cut cell q) := by
  refine Measurable.of_eval fun x => ?_
  unfold cut
  split_ifs
  · exact measurable_pi_apply x
  · exact measurable_const

omit [MeasurableSpace Ω] in
/-- The clip is measurable. -/
private theorem run_clip_meas {ι : Type} (t : ℝ) :
    Measurable fun v : ι → ℝ => clip t v := by
  refine Measurable.of_eval fun x => ?_
  unfold clip
  exact Measurable.ite (measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply x))
    measurable_const) (measurable_pi_apply x) measurable_const

omit [NeZero np] in
/-- The primary block is measurable. -/
private theorem run_prim_meas {l : ℕ} [NeZero l] (δ t : ℝ) {S : Set Ω} (hS : MeasurableSet S)
    {V : Ω → Matrix (Site l) (Site l) ℝ} (hV : Measurable V) {v : Ω → Site l → ℝ}
    (hv : Measurable v) : Measurable fun ω => primPhi (V ω) δ t (ω ∈ S) (v ω) := by
  classical
  have h1 : Measurable fun ω => phi (V ω) (δ / 2) (clip t (v ω)) :=
    run_phi_meas' (δ / 2) hV ((run_clip_meas t).comp hv)
  have h2 : Measurable fun ω => phi (V ω) δ (v ω) := run_phi_meas' δ hV hv
  unfold primPhi
  exact Measurable.ite hS h1 h2

/-- The auxiliary block is measurable. -/
private theorem run_aux_meas {l : ℕ} [NeZero l] (δ t : ℝ) {S : Set Ω} (hS : MeasurableSet S)
    {V : Ω → Matrix (Site l) (Site l) ℝ} (hV : Measurable V) {v w : Ω → Site l → ℝ}
    (hv : Measurable v) (hw : Measurable w) :
    Measurable fun ω => auxPhi (V ω) δ t (ω ∈ S) (v ω) (w ω) := by
  classical
  have h1 : Measurable fun ω => phi (V ω) (δ / 2) (clip t (v ω)) :=
    run_phi_meas' (δ / 2) hV ((run_clip_meas t).comp hv)
  have h2 : Measurable fun ω => phi (V ω) (δ / 2) (w ω) :=
    run_phi_meas' (δ / 2) hV hw
  have h3 : Measurable fun ω => fun x => w ω x + v ω x :=
    Measurable.of_eval fun x => (measurable_pi_iff.1 hw x).add (measurable_pi_iff.1 hv x)
  have h4 : Measurable fun ω => phi (V ω) (δ / 2) fun x => w ω x + v ω x :=
    run_phi_meas' (δ / 2) hV h3
  have h5 : Measurable fun ω => phi (V ω) (δ / 2) (w ω) + phi (V ω) (δ / 2) (clip t (v ω)) :=
    Measurable.of_eval_matrix _ fun a b => h2.eval_matrix.add h1.eval_matrix
  unfold auxPhi
  exact Measurable.ite hS h5 h4

/-- The block of a host cell is measurable. -/
theorem run_hΦ_meas (C : Run_Cfg L k np n κ I) (hm : StrictMono C.F.k) (mk : Finset (Tl k)) (j : ℕ)
    {h : Ω → Tl k ⊕ I → Run_HS np n κ} (hh : ∀ u, Measurable fun ω => h ω u)
    {D : Ω → Fin n → Site L → ℝ} (hD : Measurable D) (q : κ) :
    Measurable fun ω => run_hΦ C mk j (h ω) (D ω) q := by
  have h1 := run_hV_meas C hm j hh q
  have h2 : Measurable fun ω => cut (C.cH j) q (run_v C j (D ω)) :=
    (run_cut_meas _ _).comp (run_v_meas C j hD)
  exact run_prim_meas _ _ (run_big_meas C mk j hD q) h1 h2

/-- The correction of a square is measurable. -/
theorem run_blk_meas (C : Run_Cfg L k np n κ I) (hm : StrictMono C.F.k) (mk : Finset (Tl k))
    (j : ℕ) {h : Ω → Tl k ⊕ I → Run_HS np n κ} (hh : ∀ u, Measurable fun ω => h ω u)
    {D : Ω → Fin n → Site L → ℝ} (hD : Measurable D) (u : Tl k ⊕ I) :
    Measurable fun ω => run_blk C mk j (h ω) (D ω) u := by
  classical
  have hp : ∀ (a : Tl k) {M : Ω → Matrix (Site L) (Site L) ℝ}, Measurable M →
      Measurable fun ω => run_pull L k np a (M ω) := by
    intro a M hM
    refine Measurable.of_eval_matrix _ fun y y' => ?_
    simp only [run_pull, of_apply]
    split_ifs
    · exact hM.eval_matrix
    · exact measurable_const
  refine Measurable.of_eval fun q => ?_
  rcases u with a | i
  · simp only [run_blk]
    split_ifs
    · exact (hp a (run_hV_meas C hm j hh q)).prodMk (hp a (run_hΦ_meas C hm mk j hh hD q))
    · exact (run_own_meas C hm j hh _ q).prodMk measurable_const
  · simp only [run_blk]
    have h1 := run_own_meas C hm j hh (Sum.inr i) q
    have h2 : Measurable fun ω => cut (C.cP j (C.la i)) q
        (toSq L k np (C.la i) (run_v C j (D ω))) := by
      refine (run_cut_meas _ _).comp (Measurable.of_eval fun y => ?_)
      unfold toSq
      split_ifs
      · exact (measurable_pi_apply _).comp (run_v_meas C j hD)
      · exact measurable_const
    have h4 : Measurable fun ω => cut (C.cP j (C.la i)) q fun y => C.F.sig j *
        (C.F.stEnd j (h ω (Sum.inl (C.la i))).2 y - C.F.stEnd j (h ω (Sum.inr i)).2 y) := by
      refine (run_cut_meas _ _).comp (Measurable.of_eval fun y => ?_)
      exact (((measurable_pi_apply y).comp ((run_stEnd_meas C.F j).comp
        (measurable_snd.comp (hh _)))).sub ((measurable_pi_apply y).comp
          ((run_stEnd_meas C.F j).comp (measurable_snd.comp (hh _))))).const_mul _
    exact h1.prodMk (run_aux_meas _ _ ((MeasurableSet.const _).inter (run_big_meas C mk j hD q))
      h1 h2 h4)

/-- The histories of the table are measurable in the draws and the displacement. -/
theorem run_h_meas (C : Run_Cfg L k np n κ I) (hm : StrictMono C.F.k) (mk : Finset (Tl k))
    {r : Ω → Tl k ⊕ I → Fin n → Site np → ℝ} (hr : ∀ u, Measurable fun ω => r ω u)
    {D : Ω → Fin n → Site L → ℝ} (hD : Measurable D) (u : Tl k ⊕ I) :
    Measurable fun ω => run_h C mk (r ω) (D ω) u := by
  have h1 : ∀ m u, Measurable fun ω => run_acc C mk (r ω) (D ω) m u := by
    intro m
    induction m with
    | zero => exact fun u => measurable_const
    | succ m ih =>
      intro u
      refine Measurable.of_eval fun j => ?_
      simp only [run_acc]
      split_ifs
      · exact run_blk_meas C hm mk m (fun u => (ih u).prodMk (hr u)) hD u
      · exact (measurable_pi_apply j).comp (ih u)
  exact (Measurable.of_eval fun j => (measurable_pi_apply j).comp (h1 (j + 1) u)).prodMk (hr u)

end Meas

/-! ### The assignment of the table -/

/-- The assignment with the draws `G` on the host, `r` on the squares, and the native draws
`nat`. -/
def run_asg {Ω : Type} (C : Run_Cfg L k np n κ I) (mk : Finset (Tl k))
    (nat G : Ω → Fin n → Site L → ℝ) (r : Ω → Tl k ⊕ I → Fin n → Site np → ℝ) :
    Asg L k np n Ω κ I where
  G := G
  c := ⟨C.cH, fun j ω q => run_hV C j (run_h C mk (r ω) fun i x => nat ω i x - G ω i x) q,
    fun j ω q => run_hΦ C mk j (run_h C mk (r ω) fun i x => nat ω i x - G ω i x)
      (fun i x => nat ω i x - G ω i x) q⟩
  Gp := fun ω a => r ω (Sum.inl a)
  cp := fun a => ⟨fun j => C.cP j a,
    fun j ω q => ((run_h C mk (r ω) (fun i x => nat ω i x - G ω i x) (Sum.inl a)).1 j q).1,
    fun j ω q => ((run_h C mk (r ω) (fun i x => nat ω i x - G ω i x) (Sum.inl a)).1 j q).2⟩
  Gx := fun ω i => r ω (Sum.inr i)
  cx := fun u => ⟨fun j => C.cP j (C.la u),
    fun j ω q => ((run_h C mk (r ω) (fun i x => nat ω i x - G ω i x) (Sum.inr u)).1 j q).1,
    fun j ω q => ((run_h C mk (r ω) (fun i x => nat ω i x - G ω i x) (Sum.inr u)).1 j q).2⟩

/-- The standardized endpoint is linear in the draws. -/
theorem run_stEnd_sub {ι : Type} (F : Fr n) (j : ℕ) (G G' : Fin n → ι → ℝ) (x : ι) :
    F.stEnd j (fun i x => G i x - G' i x) x = F.stEnd j G x - F.stEnd j G' x := by
  unfold Fr.stEnd
  rw [← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · ring
  · ring

omit [NeZero np] in
/-- A host matrix carried to a primary square, on the image of the window. -/
theorem run_pull_emb {C : Run_Cfg L k np n κ I} (hC : C.OK) (a : Tl k)
    (M : Matrix (Site L) (Site L) ℝ) {x z : Site L} (hx : Host.inWindow L k (ix a) x)
    (hz : Host.inWindow L k (ix a) z) :
    run_pull L k np a M (Host.primEmb L k np (ix a) x) (Host.primEmb L k np (ix a) z) = M x z := by
  have h : (∃ x', Host.inWindow L k (ix a) x' ∧ Host.primEmb L k np (ix a) x' =
      Host.primEmb L k np (ix a) x) ∧ ∃ x', Host.inWindow L k (ix a) x' ∧
        Host.primEmb L k np (ix a) x' = Host.primEmb L k np (ix a) z := ⟨⟨x, hx, rfl⟩, z, hz, rfl⟩
  have hi := Host.primEmb_injOn hC.hk hC.hkL hC.hnp (ix a)
  simp only [run_pull, of_apply]
  rw [dite_eq_left h, hi h.1.choose_spec.1 hx h.1.choose_spec.2,
    hi h.2.choose_spec.1 hz h.2.choose_spec.2]

/-- A host block is supported on its cell. -/
theorem run_hΦ_supp (C : Run_Cfg L k np n κ I) (mk : Finset (Tl k)) (j : ℕ)
    (h : Tl k ⊕ I → Run_HS np n κ) (D : Fin n → Site L → ℝ) (q : κ) {x z : Site L}
    (hx : run_hΦ C mk j h D q x z ≠ 0) : C.cH j x = q ∧ C.cH j z = q := by
  unfold run_hΦ primPhi run_hV at hx
  split_ifs at hx
  · exact run_phi_supp _ _ _ _ _ hx
  · exact run_phi_supp _ _ _ _ _ hx

/-- The assignment of the table is a reference host. -/
theorem run_isAsg {Ω : Type} {C : Run_Cfg L k np n κ I} (hC : C.OK) (mk : Finset (Tl k))
    (nat G : Ω → Fin n → Site L → ℝ) (r : Ω → Tl k ⊕ I → Fin n → Site np → ℝ)
    (hr : ∀ ω a i x, Host.inWindow L k (ix a) x →
      r ω (Sum.inl a) i (Host.primEmb L k np (ix a) x) = G ω i x) :
    IsAsg C.F C.Hact mk C.la nat (run_asg C mk nat G r) := by
  classical
  set A := run_asg C mk nat G r with hA
  have hdv : ∀ ω j, A.dv C.F nat ω j = C.F.stEnd j fun i x => nat ω i x - G ω i x := fun ω j =>
    funext fun x => (run_stEnd_sub C.F j _ _ x).symm
  have hbig : ∀ ω j x, A.big C.F nat C.Hact mk ω j x ↔
      run_big C mk j (fun i x => nat ω i x - G ω i x) (C.cH j x) := by
    intro ω j x
    unfold Asg.big run_big
    rw [hdv]
    constructor
    · rintro ⟨a, ha, hx, hc⟩
      exact ⟨x, rfl, a, ha, hx, hc⟩
    · rintro ⟨z, hz, a, ha, hx, hc⟩
      exact ⟨a, ha, (hC.cell j).1 z x hz a hx, hc⟩
  have hp : ∀ ω a j x, Host.inWindow L k (ix a) x → (A.hp ω a).c.V j () (C.cH j x) =
      run_pull L k np a (run_hV C j (run_h C mk (r ω) fun i x => nat ω i x - G ω i x) (C.cH j x)) ∧
      (A.hp ω a).c.Φ j () (C.cH j x) = run_pull L k np a (run_hΦ C mk j
        (run_h C mk (r ω) fun i x => nat ω i x - G ω i x) (fun i x => nat ω i x - G ω i x)
          (C.cH j x)) := by
    intro ω a j x hx
    have h := congrFun (run_h_eq hC mk (r ω) (fun i x => nat ω i x - G ω i x) (Sum.inl a) j)
      (C.cH j x)
    simp only [run_blk] at h
    rw [ite_eq_left ⟨x, hx, rfl⟩] at h
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  have hq : ∀ ω a j q, (¬ ∃ x, Host.inWindow L k (ix a) x ∧ C.cH j x = q) →
      (A.hp ω a).c.V j () q = run_own C j (run_h C mk (r ω) fun i x => nat ω i x - G ω i x)
        (Sum.inl a) q ∧ (A.hp ω a).c.Φ j () q = 0 := by
    intro ω a j q hq
    have h := congrFun (run_h_eq hC mk (r ω) (fun i x => nat ω i x - G ω i x) (Sum.inl a) j) q
    simp only [run_blk] at h
    rw [ite_eq_right hq] at h
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  have hx : ∀ ω i j q, ((A.hx ω i).c.V j () q, (A.hx ω i).c.Φ j () q) = run_blk C mk j
      (run_h C mk (r ω) fun i x => nat ω i x - G ω i x) (fun i x => nat ω i x - G ω i x)
        (Sum.inr i) q := fun ω i j q =>
    congrFun (run_h_eq hC mk (r ω) (fun i x => nat ω i x - G ω i x) (Sum.inr i) j) q
  have hpriv : ∀ (j : ℕ) (a : Tl k) (y : Site np),
      (∀ x, Host.inWindow L k (ix a) x → Host.primEmb L k np (ix a) x ≠ y) →
      ¬ ∃ x, Host.inWindow L k (ix a) x ∧ C.cH j x = C.cP j a y := by
    rintro j a y hy ⟨x, -, hx⟩
    exact (hC.cell j).2.2 a y hy x hx.symm
  have hsame : ∀ (j : ℕ) (a : Tl k) (x z : Site L), Host.inWindow L k (ix a) x →
      C.cH j x = C.cH j z →
      Host.inWindow L k (ix a) z := by
    intro j a x z hx h
    obtain ⟨b, h1, h2⟩ := run_cell_tile hC h
    exact run_tile_win hC.hk h1 h2 hx
  refine ⟨hr, hC.cell, fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ω j x z h
    change run_hV C j _ (C.cH j x) x z = _
    exact ite_eq_left (show C.cH j x = C.cH j x ∧ C.cH j z = C.cH j x from ⟨rfl, h.symm⟩)
  · intro ω j a x z hw h
    change (A.hp ω a).c.V j () (C.cH j x) _ _ = _
    rw [(hp ω a j x hw).1, run_pull_emb hC a _ hw (hsame j a x z hw h)]
    rfl
  · intro ω j a y hy
    exact (hq ω a j _ (hpriv j a y hy)).1
  · intro ω j i q
    exact congrArg Prod.fst (hx ω i j q)
  · intro ω j x
    have h1 : (fun z => C.F.sig j * A.dv C.F nat ω j z) =
        run_v C j fun i x => nat ω i x - G ω i x := by
      rw [hdv]
      rfl
    rw [h1, propext (hbig ω j x), resid_cellBlock_self (X := A.c.V j ω (A.c.cell j x))]
    · rfl
    · exact fun x' z' h => resid_cellBlock_supp h
  · intro ω j a x z z' hw h h'
    change (A.hp ω a).c.Φ j () (C.cH j x) _ _ = _
    rw [(hp ω a j x hw).2, run_pull_emb hC a _ (hsame j a x z hw h) (hsame j a x z' hw h')]
    rfl
  · intro ω j a q y y' h
    change (A.hp ω a).c.Φ j () q y y' ≠ 0 at h
    by_cases hc : ∃ x, Host.inWindow L k (ix a) x ∧ C.cH j x = q
    · obtain ⟨x, hw, rfl⟩ := hc
      rw [(hp ω a j x hw).2] at h
      by_cases hy : (∃ x, Host.inWindow L k (ix a) x ∧ Host.primEmb L k np (ix a) x = y) ∧
          ∃ x, Host.inWindow L k (ix a) x ∧ Host.primEmb L k np (ix a) x = y'
      · obtain ⟨⟨z, hz1, rfl⟩, z', hz1', rfl⟩ := hy
        rw [run_pull_emb hC a _ hz1 hz1'] at h
        obtain ⟨h1, h2⟩ := run_hΦ_supp C mk j _ _ _ h
        exact ⟨((hC.cell j).2.1 a z hz1).trans h1, ((hC.cell j).2.1 a z' hz1').trans h2⟩
      · exact absurd (dite_eq_right hy) h
    · rw [(hq ω a j q hc).2] at h
      exact absurd rfl h
  · intro ω j a y hy
    exact (hq ω a j _ (hpriv j a y hy)).2
  · intro ω j i y
    have h1 : (fun z => C.F.sig j * A.dv C.F nat ω j z) =
        run_v C j fun i x => nat ω i x - G ω i x := by
      rw [hdv]
      rfl
    have h2 : (∃ x, Host.inWindow L k (ix (C.la i)) x ∧ A.c.cell j x = (A.cx i).cell j y ∧
        A.big C.F nat C.Hact mk ω j x) =
        ((∃ x, Host.inWindow L k (ix (C.la i)) x ∧ C.cH j x = C.cP j (C.la i) y) ∧
          run_big C mk j (fun i x => nat ω i x - G ω i x) (C.cP j (C.la i) y)) := by
      refine propext ⟨?_, ?_⟩
      · rintro ⟨x, hw, hc, hb⟩
        exact ⟨⟨x, hw, hc⟩, by
          rw [← show C.cH j x = C.cP j (C.la i) y from hc]
          exact (hbig ω j x).1 hb⟩
      · rintro ⟨⟨x, hw, hc⟩, hb⟩
        exact ⟨x, hw, hc, (hbig ω j x).2 (hc ▸ hb)⟩
    intro q
    have h3 : (A.cx i).V j ω q = run_own C j (run_h C mk (r ω) fun i x => nat ω i x - G ω i x)
        (Sum.inr i) q := congrArg Prod.fst (hx ω i j q)
    have h4 : cellBlock ((A.cx i).cell j) q (run_own C j
        (run_h C mk (r ω) fun i x => nat ω i x - G ω i x) (Sum.inr i) q) = _ :=
      run_own_block C j _ (Sum.inr i) q
    rw [h1, h2, h3, h4]
    exact congrArg Prod.snd (hx ω i j q)
  · intro ω j i q y y' h
    have h1 : (A.cx i).Φ j ω q = _ := congrArg Prod.snd (hx ω i j q)
    rw [h1] at h
    simp only [run_blk] at h
    have h2 : ∀ δ v, phi (run_own C j (run_h C mk (r ω) fun i x => nat ω i x - G ω i x)
        (Sum.inr i) q) δ v y y' ≠ 0 → C.cP j (C.la i) y = q ∧ C.cP j (C.la i) y' = q := by
      intro δ v h
      refine run_phi_supp (C.cP j (C.la i)) q (run_own C j (run_h C mk (r ω) fun i x =>
        nat ω i x - G ω i x) (Sum.inr i) q) δ v ?_
      rwa [show cellBlock (C.cP j (C.la i)) q (run_own C j
        (run_h C mk (r ω) fun i x => nat ω i x - G ω i x) (Sum.inr i) q) = _ from
        run_own_block C j _ (Sum.inr i) q]
    unfold auxPhi at h
    split_ifs at h with hb
    · by_contra hc
      refine h ?_
      rw [Matrix.add_apply, not_not.1 fun h' => hc (h2 _ _ h'), not_not.1 fun h' => hc (h2 _ _ h'),
        add_zero]
    · exact h2 _ _ h

/-- The corrections of the table are allowed at every join through `N`. -/
theorem run_h_allowed {C : Run_Cfg L k np n κ I} (hC : C.OK) {cY : ℝ} (hF : C.F.OK cY)
    (mk : Finset (Tl k)) (r : Tl k ⊕ I → Fin n → Site np → ℝ) (G D : Fin n → Site L → ℝ)
    (hr : ∀ a i x, Host.inWindow L k (ix a) x →
      r (Sum.inl a) i (Host.primEmb L k np (ix a) x) = G i x) (u : Tl k ⊕ I) (j : ℕ)
    (hj : j ≤ C.F.N) :
    run_allowed C.F (fun j => C.cP j (C.tl u)) j (run_h C mk r D u) ((run_h C mk r D u).1 j) := by
  have h1 := run_isAsg (Ω := Unit) hC mk (fun _ i x => D i x + G i x) (fun _ => G) (fun _ => r)
    fun _ => hr
  have h2 := install_allowed hC.hk hC.hkL hC.hnp C.F hF h1 () j hj
  have hD : (fun i x => D i x + G i x - G i x) = D := by
    funext i x
    ring
  have e : ∀ u, (⟨⟨fun j => C.cP j (C.tl u),
      fun j _ q => ((run_h C mk r (fun i x => D i x + G i x - G i x) u).1 j q).1,
      fun j _ q => ((run_h C mk r (fun i x => D i x + G i x - G i x) u).1 j q).2⟩, r u⟩ :
        Hist np n κ) = run_hist (fun j => C.cP j (C.tl u)) (run_h C mk r D u) := by
    intro u
    rw [hD]
    rfl
  rcases u with a | i
  · have h3 := h2.1 a
    rw [show (run_asg C mk (fun _ : Unit => fun i x => D i x + G i x) (fun _ => G) fun _ => r).hp
      () a = _ from e (Sum.inl a)] at h3
    exact h3
  · have h3 := h2.2 i
    rw [show (run_asg C mk (fun _ : Unit => fun i x => D i x + G i x) (fun _ => G) fun _ => r).hx
      () i = _ from e (Sum.inr i)] at h3
    exact h3

end Anderson2D.Assign
