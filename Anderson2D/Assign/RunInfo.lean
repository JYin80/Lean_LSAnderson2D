module

public import Anderson2D.Assign.RunAcc

/-!
# The assigned state of a mask

All positions are chosen one after the other, each from the pasts and the values near it. The
result is measurable, almost surely accepted, and at a tile it reads the mask near the tile only,
§27.3.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free

noncomputable section

namespace Anderson2D.Assign

variable {n : ℕ} {L k np : ℕ} [NeZero L] [NeZero np] [NeZero k] {κ I : Type} [Fintype I]

/-- The tile of a position. -/
def run_ptl (C : Run_Cfg L k np n κ I) : Run_Pos k I → Tl k
  | Sum.inl (Sum.inl b) => b
  | Sum.inl (Sum.inr a) => a
  | Sum.inr i => C.la i

/-- What the choice at a position reads: the pasts of the squares at distance at most one and the
values of the stage with a smaller key at distance at most two. -/
def run_info (C : Run_Cfg L k np n κ I) (mk : Finset (Tl k)) (s : Fin (C.F.N + 1) × Run_Pos k I)
    (w : Run_St L k np n I C.F.N) : Run_Arg L k np n κ I C.F.N := open Classical in
  (fun u => if tdist (run_ptl C s.2) (C.tl u) ≤ 1 then run_past C.F s.1 (run_H C mk w u) else 0,
    fun s' => if s'.1 = s.1 ∧ run_key s'.2 < run_key s.2 ∧
      tdist (run_ptl C s.2) (run_ptl C s'.2) ≤ 2 then w s' else 0)

/-- A position of an earlier stage has a smaller rank. -/
theorem run_stage_rk {N : ℕ} {s s' : Fin (N + 1) × Run_Pos k I} (h : s'.1 < s.1) :
    run_rk s' < run_rk s := by
  have h1 := (run_rk_mem s').2
  have h2 := (run_rk_mem s).1
  have h3 := Nat.mul_le_mul_right (run_len k I) (show (s'.1 : ℕ) + 1 ≤ s.1 from h)
  omega

/-- What a position reads has a smaller rank. -/
theorem run_info_congr {C : Run_Cfg L k np n κ I} (hC : C.OK) (mk : Finset (Tl k))
    (s : Fin (C.F.N + 1) × Run_Pos k I) {w w' : Run_St L k np n I C.F.N}
    (h : ∀ s', run_rk s' < run_rk s → w s' = w' s') :
    run_info C mk s w = run_info C mk s w' := by
  refine Prod.ext (funext fun u => ?_) (funext fun s' => ?_)
  · simp only [run_info]
    rw [run_H_past hC mk s.1 (fun s' hs' => h s' (run_stage_rk hs')) u]
  · simp only [run_info]
    split_ifs with h1
    · refine h s' ?_
      obtain ⟨j', p'⟩ := s'
      obtain ⟨j, p⟩ := s
      obtain ⟨rfl, h2, -⟩ := h1
      exact run_key_rk h2
    · rfl

/-- What a position reads is measurable in the state. -/
theorem run_info_meas {C : Run_Cfg L k np n κ I} (hC : C.OK) (mk : Finset (Tl k))
    (s : Fin (C.F.N + 1) × Run_Pos k I) : Measurable (run_info C mk s) := by
  refine Measurable.prodMk (Measurable.of_eval fun u => ?_) (Measurable.of_eval fun s' => ?_)
  · split_ifs
    · exact (run_past_meas C.F s.1).comp (run_H_meas hC mk u)
    · exact measurable_const
  · split_ifs
    · exact measurable_pi_apply s'
    · exact measurable_const

/-- The choices of all positions. -/
abbrev Run_Ret (Y : Run_Sys L k np n κ I) : Type :=
  ∀ _ : Fin (Y.C.F.N + 1) × Run_Pos k I, Run_Arg L k np n κ I Y.C.F.N × Run_X L np n → Run_Z L np n

/-- The choice rule of a mask. -/
def run_zeta (Y : Run_Sys L k np n κ I) (ret : Run_Ret Y) (mk : Finset (Tl k))
    (s : Fin (Y.C.F.N + 1) × Run_Pos k I) (w : Run_St L k np n I Y.C.F.N) (ξ : Run_X L np n) :
    Run_Z L np n := ret s (run_info Y.C mk s w, ξ)

/-- The assigned state of a mask. -/
def run_zz (Y : Run_Sys L k np n κ I) (ret : Run_Ret Y) (mk : Finset (Tl k))
    (x : Fin (Y.C.F.N + 1) × Run_Pos k I → Run_X L np n) : Run_St L k np n I Y.C.F.N :=
  run_proc run_rk 0 (run_zeta Y ret mk) x ((Y.C.F.N + 1) * run_len k I)

/-- All ranks are below the final time. -/
theorem run_rk_lt {N : ℕ} (s : Fin (N + 1) × Run_Pos k I) : run_rk s < (N + 1) * run_len k I :=
  (run_rk_mem s).2.trans_le (Nat.mul_le_mul_right _ s.1.isLt)

/-- The assigned value at a position is the choice of the position. -/
theorem run_zz_fix {Y : Run_Sys L k np n κ I} (hY : Y.OK) (ret : Run_Ret Y)
    (mk : Finset (Tl k)) (x : Fin (Y.C.F.N + 1) × Run_Pos k I → Run_X L np n)
    (s : Fin (Y.C.F.N + 1) × Run_Pos k I) :
    run_zz Y ret mk x s = ret s (run_info Y.C mk s (run_zz Y ret mk x), x s) := by
  unfold run_zz
  rw [run_proc_val run_rk 0 _ x (run_rk_lt s)]
  change ret s (run_info Y.C mk s _, x s) = _
  rw [run_info_congr hY.C mk s fun s' hs' =>
    (run_proc_stable run_rk 0 (run_zeta Y ret mk) x hs' (run_rk_lt s).le).symm]

/-- The assigned values up to a rank read the variables up to this rank. -/
theorem run_zz_congr {Y : Run_Sys L k np n κ I} (ret : Run_Ret Y) (mk : Finset (Tl k))
    {x x' : Fin (Y.C.F.N + 1) × Run_Pos k I → Run_X L np n} (t : ℕ)
    (h : ∀ s, run_rk s < t → x s = x' s) (s : Fin (Y.C.F.N + 1) × Run_Pos k I)
    (hs : run_rk s < t) : run_zz Y ret mk x s = run_zz Y ret mk x' s := by
  have h1 := run_proc_congr run_rk 0 (run_zeta Y ret mk) (x := x) (x' := x') (run_rk s + 1)
    fun s' hs' => h s' (by omega)
  unfold run_zz
  rw [run_proc_stable run_rk 0 _ x (Nat.lt_succ_self _) (run_rk_lt s),
    run_proc_stable run_rk 0 _ x' (Nat.lt_succ_self _) (run_rk_lt s), h1]

/-- The choice rule is measurable. -/
theorem run_zeta_meas {Y : Run_Sys L k np n κ I} (hY : Y.OK) {ret : Run_Ret Y}
    (hr : ∀ s, Run_RetOK Y s (ret s)) (mk : Finset (Tl k))
    (s : Fin (Y.C.F.N + 1) × Run_Pos k I) :
    Measurable fun q : Run_St L k np n I Y.C.F.N × Run_X L np n =>
      run_zeta Y ret mk s q.1 q.2 :=
  (hr s).meas.comp (((run_info_meas hY.C mk s).comp measurable_fst).prodMk measurable_snd)

/-- The assigned value at a position is measurable in the variables up to its rank. -/
theorem run_zz_meas {Y : Run_Sys L k np n κ I} (hY : Y.OK) {ret : Run_Ret Y}
    (hr : ∀ s, Run_RetOK Y s (ret s)) (mk : Finset (Tl k)) {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → Fin (Y.C.F.N + 1) × Run_Pos k I → Run_X L np n}
    (s : Fin (Y.C.F.N + 1) × Run_Pos k I)
    (hX : ∀ s', run_rk s' ≤ run_rk s → Measurable fun ω => X ω s') :
    Measurable fun ω => run_zz Y ret mk (X ω) s := by
  have h1 := run_proc_meas run_rk 0 (run_zeta_meas hY hr mk) (X := X) (run_rk s + 1)
    fun s' hs' => hX s' (Nat.lt_succ_iff.1 hs')
  have h2 : (fun ω => run_zz Y ret mk (X ω) s) = fun ω =>
      run_proc run_rk 0 (run_zeta Y ret mk) (X ω) (run_rk s + 1) s := funext fun ω =>
    run_proc_stable run_rk 0 _ (X ω) (Nat.lt_succ_self _) (run_rk_lt s)
  rw [h2]
  exact (measurable_pi_apply s).comp h1

/-- The law of the variables of all positions. -/
abbrev run_law (L k np n : ℕ) (I : Type) [Fintype I] (N : ℕ) [NeZero L] [NeZero np] :
    Measure (Fin (N + 1) × Run_Pos k I → Run_X L np n) :=
  Measure.pi fun _ => run_eta L np n

/-- A property that holds almost surely in the reference space holds almost surely for the
assigned state. -/
theorem run_zz_ref {Y : Run_Sys L k np n κ I} (hY : Y.OK) {ret : Run_Ret Y}
    (hr : ∀ s, Run_RetOK Y s (ret s)) (mk : Finset (Tl k))
    {p : Run_St L k np n I Y.C.F.N → Prop} (hp : ∀ᵐ z ∂run_ref L k np n I Y.C.F.N, p z) :
    ∀ᵐ x ∂run_law L k np n I Y.C.F.N, p (run_zz Y ret mk x) := by
  classical
  have := run_std_prob (Run_Ix L np n)
  refine run_proc_ae (fun _ : Fin (Y.C.F.N + 1) × Run_Pos k I => run_r0 L np n) (run_eta L np n)
    run_rk_inj (run_zeta_meas hY hr mk) (fun s w => (hr s).dom _) _ hp fun w z h => ?_
  have h1 : run_mix run_rk ((Y.C.F.N + 1) * run_len k I) w z = w := funext fun s =>
    ite_eq_left (run_rk_lt s)
  rwa [h1] at h

/-- The assigned values are accepted almost surely. -/
theorem run_zz_acc {Y : Run_Sys L k np n κ I} (hY : Y.OK) {ret : Run_Ret Y}
    (hr : ∀ s, Run_RetOK Y s (ret s)) (mk : Finset (Tl k))
    (s : Fin (Y.C.F.N + 1) × Run_Pos k I) :
    ∀ᵐ x ∂run_law L k np n I Y.C.F.N,
      (run_info Y.C mk s (run_zz Y ret mk x), (run_zz Y ret mk x s).1) ∈ run_Aa Y s := by
  classical
  have := run_std_prob (Run_Ix L np n)
  have hA : MeasurableSet (run_Aa Y s) := by
    obtain ⟨j, p | i⟩ := s
    · exact (run_A1_meas hY _).1
    · exact (run_Ax_meas hY j i).1
  have h1 := run_proc_step (run_eta L np n) (rk := run_rk) (z₀ := 0) (run_zeta_meas hY hr mk) s
    (p := fun w v => (run_info Y.C mk s w, v.1) ∈ run_Aa Y s)
    ((((run_info_meas hY.C mk s).comp measurable_fst).prodMk
      (measurable_fst.comp measurable_snd)) hA) (ae_of_all _ fun x => (hr s).acc _)
  refine h1.mono fun x hx => ?_
  have h2 : run_zz Y ret mk x s =
      run_proc run_rk 0 (run_zeta Y ret mk) x (run_rk s + 1) s :=
    run_proc_stable run_rk 0 _ x (Nat.lt_succ_self _) (run_rk_lt s)
  have h3 : run_info Y.C mk s (run_zz Y ret mk x) =
      run_info Y.C mk s (run_proc run_rk 0 (run_zeta Y ret mk) x (run_rk s)) :=
    run_info_congr hY.C mk s fun s' hs' =>
      run_proc_stable run_rk 0 (run_zeta Y ret mk) x hs' (run_rk_lt s).le
  rw [h2, h3]
  exact hx

/-! ### The dependence on the mask -/

/-- Two masks agree within the distance `R` of the tile `a`. -/
def run_near (mk mk' : Finset (Tl k)) (a : Tl k) (R : ℕ) : Prop :=
  ∀ b, tdist a b ≤ R → (b ∈ mk ↔ b ∈ mk')

omit [Fintype I] in
/-- Masks that agree near a tile agree near its neighbours. -/
private theorem run_near_mono {mk mk' : Finset (Tl k)} {a c : Tl k} {R R' d : ℕ}
    (h : run_near mk mk' a R) (hd : tdist a c ≤ d) (hR : R' + d ≤ R) : run_near mk mk' c R' :=
  fun b hb => h b ((run_tdist_tri a c b).trans (by omega))

omit [Fintype I] in
/-- A square reads positions at distance at most one. -/
private theorem run_src_dist {C : Run_Cfg L k np n κ I} (hC : C.OK) (u : Tl k ⊕ I)
    (q : Fin n × Site np) :
    tdist (C.tl u) (run_ptl C (run_src L k np n u q).1) ≤ 1 := by
  rcases u with a | i
  · rcases run_src_pos (L := L) (np := np) hC.hk (Sum.inl a : Tl k ⊕ I) q with ⟨b, hb, e⟩ | e
    · rw [e]
      exact hb
    · rw [e]
      exact (run_tdist_self a).trans_le (Nat.zero_le 1)
  · rw [run_src_pos (L := L) (np := np) hC.hk (Sum.inr i : Tl k ⊕ I) q]
    exact (run_tdist_self (C.la i)).trans_le (Nat.zero_le 1)

omit [Fintype I] in
/-- The draws of two states agree at the steps of the stages up to `m` when the values agree near
the square. -/
private theorem run_rd_loc {C : Run_Cfg L k np n κ I} (hC : C.OK) {mk mk' : Finset (Tl k)}
    {z z' : Run_St L k np n I C.F.N} {m R : ℕ} (h : ∀ s, (s.1 : ℕ) ≤ m →
      run_near mk mk' (run_ptl C s.2) R → z s = z' s) {u : Tl k ⊕ I}
    (hu : run_near mk mk' (C.tl u) (R + 1)) {i : Fin n} (hi : (run_stg C.F i : ℕ) ≤ m) :
    run_rd C.F z u i = run_rd C.F z' u i :=
  run_rd_congr C.F fun y => congrArg Prod.fst
    (h _ hi (run_near_mono hu (run_src_dist hC u (i, y)) le_rfl))

omit [Fintype I] in
/-- The values of the stage `j` read the mask near their tile when the earlier blocks and values
do. -/
private theorem run_loc_val {C : Run_Cfg L k np n κ I} (hC : C.OK) {mk mk' : Finset (Tl k)}
    {z z' : Run_St L k np n I C.F.N} {j : ℕ}
    (h1 : ∀ u, run_near mk mk' (C.tl u) (60 * j + 3) → ∀ i < j,
      (run_H C mk z u).1 i = (run_H C mk' z' u).1 i)
    (h2 : ∀ s, (s.1 : ℕ) < j → run_near mk mk' (run_ptl C s.2) (60 * s.1 + 56) → z s = z' s)
    (hf : ∀ s, run_info C mk s z = run_info C mk' s z' → z s = z' s) (c : ℕ) :
    ∀ s : Fin (C.F.N + 1) × Run_Pos k I, (s.1 : ℕ) = j → run_key s.2 = c →
      run_near mk mk' (run_ptl C s.2) (60 * j + 4 + 2 * c) → z s = z' s := by
  induction c using Nat.strong_induction_on with
  | _ c ihc =>
    intro s hs hc hn
    refine hf s (Prod.ext (funext fun u => ?_) (funext fun s' => ?_))
    · simp only [run_info]
      split_ifs with hu
      · have hnu : run_near mk mk' (C.tl u) (60 * j + 3) := run_near_mono hn hu (by omega)
        refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
        · simp only [run_past, hs]
          split_ifs with hi
          · exact h1 u hnu i hi
          · rfl
        · simp only [run_past, hs]
          split_ifs with hi
          · have hi' := run_stg_lt hC.mono hi
            cases j with
            | zero => exact absurd hi' (Nat.not_lt_zero _)
            | succ j =>
              refine run_rd_loc (mk := mk) (mk' := mk') hC (m := j) (R := 60 * j + 56)
                (fun s' a1 a2 => h2 s' (Nat.lt_succ_of_le a1) fun b hb => a2 b (hb.trans ?_))
                (fun b hb => hnu b (hb.trans ?_)) (Nat.lt_succ_iff.1 hi') <;> omega
          · rfl
      · rfl
    · simp only [run_info]
      split_ifs with hu
      · obtain ⟨a1, a2, a3⟩ := hu
        exact ihc (run_key s'.2) (hc ▸ a2) s' ((congrArg Fin.val a1).trans hs) rfl
          (run_near_mono hn a3 (by omega))
      · rfl

omit [Fintype I] in
/-- The blocks of the join `j` read the mask near their tile when the earlier blocks and the
values up to the stage `j` do. -/
private theorem run_loc_blk {C : Run_Cfg L k np n κ I} (hC : C.OK) {mk mk' : Finset (Tl k)}
    {z z' : Run_St L k np n I C.F.N} {j : ℕ}
    (h1 : ∀ u, run_near mk mk' (C.tl u) (60 * j + 3) → ∀ i < j,
      (run_H C mk z u).1 i = (run_H C mk' z' u).1 i)
    (h4 : ∀ s : Fin (C.F.N + 1) × Run_Pos k I, (s.1 : ℕ) ≤ j →
      run_near mk mk' (run_ptl C s.2) (60 * j + 56) → z s = z' s) (u : Tl k ⊕ I)
    (hu : run_near mk mk' (C.tl u) (60 * j + 63)) :
    (run_H C mk z u).1 j = (run_H C mk' z' u).1 j := by
  have h5 : ∀ u, run_near mk mk' (C.tl u) (60 * j + 57) →
      Run_ag C.F j (run_H C mk z u) (run_H C mk' z' u) := fun u hu =>
    ⟨h1 u fun b hb => hu b (hb.trans (by omega)), fun i hi =>
      run_rd_loc (mk := mk) (mk' := mk') hC h4 hu (run_stg_le hC.mono hi)⟩
  have hw : ∀ {x : Site L}, Host.inWindow L k (ix (C.tl u)) x →
      tdist (C.tl u) (run_tile k x) ≤ 1 := fun hx =>
    run_win_tdist hC.hk hx (run_tile_mem hC.hk _)
  have a5 : 60 * j + 57 ≤ 60 * j + 63 := by omega
  unfold run_H at h5 ⊢
  rw [run_h_eq hC, run_h_eq hC]
  refine run_blk_congr hC (h5 u fun b hb => hu b (hb.trans a5))
    (h5 (Sum.inl (C.tl u)) fun b hb => hu b (le_trans hb a5))
    (fun b y hy hb => h5 (Sum.inl b) ?_) (fun y hy m hm => ?_) fun b y hy hb => ?_
  · have a1 := run_win_tdist hC.hk hb (run_tile_mem hC.hk y)
    have a2 := run_tdist_tri (C.tl u) (run_tile k y) b
    have a3 := hw hy
    rw [run_tdist_comm] at a1
    exact run_near_mono hu (d := 2) (c := b) (by omega) (by omega)
  · have a1 := h4 (run_stg C.F m, Sum.inl (Sum.inl (run_tile k y))) (run_stg_le hC.mono hm)
      (run_near_mono hu (hw hy) (by omega))
    exact congrFun (congrArg Prod.snd a1) _
  · have a1 : tdist (C.tl u) b ≤ 1 := run_win_tdist hC.hk hy hb
    have a2 : 1 ≤ 60 * j + 63 := by omega
    exact hu b (a1.trans a2)

/-- The assigned values and the blocks of the stages before `j` read the mask near their tile. -/
theorem run_zz_loc {Y : Run_Sys L k np n κ I} (hY : Y.OK) (ret : Run_Ret Y)
    (mk mk' : Finset (Tl k)) (x : Fin (Y.C.F.N + 1) × Run_Pos k I → Run_X L np n) (j : ℕ) :
    (∀ u, run_near mk mk' (Y.C.tl u) (60 * j + 3) → ∀ i < j,
      (run_H Y.C mk (run_zz Y ret mk x) u).1 i = (run_H Y.C mk' (run_zz Y ret mk' x) u).1 i) ∧
    ∀ s, (s.1 : ℕ) < j → run_near mk mk' (run_ptl Y.C s.2) (60 * s.1 + 56) →
      run_zz Y ret mk x s = run_zz Y ret mk' x s := by
  have hf : ∀ s, run_info Y.C mk s (run_zz Y ret mk x) = run_info Y.C mk' s (run_zz Y ret mk' x) →
      run_zz Y ret mk x s = run_zz Y ret mk' x s := fun s hi => by
    rw [run_zz_fix hY ret mk x s, run_zz_fix hY ret mk' x s, hi]
  generalize run_zz Y ret mk x = z at hf ⊢
  generalize run_zz Y ret mk' x = z' at hf ⊢
  induction j with
  | zero => exact ⟨fun _ _ i hi => absurd hi (Nat.not_lt_zero i),
      fun s hs => absurd hs (Nat.not_lt_zero _)⟩
  | succ j ih =>
    obtain ⟨h1, h2⟩ := ih
    have h3 := run_loc_val hY.C h1 h2 hf
    have h4 : ∀ s : Fin (Y.C.F.N + 1) × Run_Pos k I, (s.1 : ℕ) ≤ j →
        run_near mk mk' (run_ptl Y.C s.2) (60 * j + 56) → z s = z' s := by
      intro s hs hn
      rcases Nat.lt_or_ge s.1 j with h | h
      · exact h2 s h fun b hb => hn b (hb.trans (by omega))
      · have h5 := run_key_le s.2
        exact h3 (run_key s.2) s (le_antisymm hs h) rfl fun b hb => hn b (hb.trans (by omega))
    refine ⟨fun u hu i hi => ?_, fun s hs hn => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact h1 u (fun b hb => hu b (hb.trans (by omega))) i hi
      · exact run_loc_blk hY.C h1 h4 u hu
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hs with h | h
      · exact h2 s h hn
      · exact h4 s h.le (h ▸ hn)

end Anderson2D.Assign
