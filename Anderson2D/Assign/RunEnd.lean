module

public import Anderson2D.Assign.RunInfo

/-!
# The completed assignment

In a state whose positions are all accepted no test fails: the last history of every square is
accepted, and the costs of the auxiliary squares satisfy the average bound (27.7) [low:C:7].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free

noncomputable section

namespace Anderson2D.Assign

variable {n : ℕ} {L k np : ℕ} [NeZero L] [NeZero np] [NeZero k] {κ I : Type} [Fintype I]

/-- The pasts of all squares before the stage `j` in the table of a state. -/
def run_th (C : Run_Cfg L k np n κ I) (mk : Finset (Tl k)) (j : ℕ)
    (z : Run_St L k np n I C.F.N) : Run_Pasts k np n κ I :=
  fun u => run_past C.F j (run_H C mk z u)

omit [Fintype I] in
/-- A position that touches a square is at distance at most one from it. -/
private theorem run_touch_dist (C : Run_Cfg L k np n κ I) {a : Tl k} {p : Run_Pos k I}
    (h : run_touch a p) : tdist (run_ptl C p) a ≤ 1 := by
  rcases p with (b | b) | q
  · exact (run_tdist_comm b a).trans_le h
  · have h1 : a = b := h
    rw [h1]
    exact (run_tdist_self b).trans_le (Nat.zero_le 1)
  · exact absurd h id

/-- Of two positions that touch one square the earlier one is read by the later one. -/
private theorem run_touch_prev (C : Run_Cfg L k np n κ I) (hk : 4 ≤ k) {N : ℕ} {j : Fin (N + 1)}
    {a : Tl k} {p p' : Run_Pos k I} (h : run_touch a p) (h' : run_touch a p')
    (hr : run_rk (j, p') < run_rk (j, p)) :
    run_key p' < run_key p ∧ tdist (run_ptl C p) (run_ptl C p') ≤ 2 := by
  have h1 := run_touch_dist C h
  have h2 := run_touch_dist C h'
  have h3 : tdist (run_ptl C p) (run_ptl C p') ≤ 2 := by
    have h4 := run_tdist_tri (run_ptl C p) a (run_ptl C p')
    rw [run_tdist_comm] at h2
    omega
  refine ⟨?_, h3⟩
  rcases p with (b | b) | q
  · rcases p' with (b' | b') | q'
    · refine run_tile_key hk ?_ hr
      rw [run_tdist_comm]
      exact h3
    · have h5 : 25 ≤ run_col b := run_rk_key hr
      exact absurd (run_col_lt b) (not_lt.2 h5)
    · exact absurd h' id
  · rcases p' with (b' | b') | q'
    · exact run_col_lt b'
    · have e1 : a = b := h
      have e2 : a = b' := h'
      rw [← e1, ← e2] at hr
      exact absurd hr (lt_irrefl _)
    · exact absurd h' id
  · exact absurd h id

section Fixed

variable {Y : Run_Sys L k np n κ I} (hY : Y.OK) {mk : Finset (Tl k)}
  {z : Run_St L k np n I Y.C.F.N}

omit [Fintype I] in
/-- The pasts that a position reads. -/
private theorem run_info_th (C : Run_Cfg L k np n κ I) (mk : Finset (Tl k))
    (s : Fin (C.F.N + 1) × Run_Pos k I) (z : Run_St L k np n I C.F.N) {u : Tl k ⊕ I}
    (h : tdist (run_ptl C s.2) (C.tl u) ≤ 1) :
    (run_info C mk s z).1 u = run_th C mk s.1 z u := ite_eq_left h

include hY in
/-- The tests of a touched square before and after the position, read from the state. -/
private theorem run_info_cond (s : Fin (Y.C.F.N + 1) × Run_Pos k I) {a : Tl k}
    (ha : run_touch a s.2) :
    run_cond (fun _ => run_r0 L np n) run_rk (run_rk s)
        (run_bad Y s.1 a (run_info Y.C mk s z).1) (run_info Y.C mk s z).2 =
      run_cond (fun _ => run_r0 L np n) run_rk (run_rk s)
        (run_bad Y s.1 a (run_th Y.C mk s.1 z)) z ∧
    (open Classical in run_cond (fun _ => run_r0 L np n) run_rk (run_rk s + 1)
        (run_bad Y s.1 a (run_info Y.C mk s z).1)
          (Function.update (run_info Y.C mk s z).2 s ((z s).1, 0))) =
      run_cond (fun _ => run_r0 L np n) run_rk (run_rk s + 1)
        (run_bad Y s.1 a (run_th Y.C mk s.1 z)) z := by
  classical
  have hd := run_touch_dist Y.C ha
  have h0 : (run_info Y.C mk s z).1 (Sum.inl a) = run_th Y.C mk s.1 z (Sum.inl a) :=
    run_info_th Y.C mk s z hd
  have h1 : ∀ q, Y.C.la q = a →
      (run_info Y.C mk s z).1 (Sum.inr q) = run_th Y.C mk s.1 z (Sum.inr q) := fun q hq =>
    run_info_th Y.C mk s z (u := Sum.inr q) (by
      change tdist _ (Y.C.la q) ≤ 1
      rw [hq]
      exact hd)
  have h2 : ∀ p, run_touch a p → run_rk (s.1, p) < run_rk s →
      (run_info Y.C mk s z).2 (s.1, p) = z (s.1, p) := fun p hp hr => by
    obtain ⟨a1, a2⟩ := run_touch_prev Y.C hY.C.hk ha hp (j := s.1) hr
    exact ite_eq_left ⟨rfl, a1, a2⟩
  constructor
  · refine run_cond_congr _ run_rk _ fun z' => run_bad_congr hY s.1 h0 h1 fun p hp => ?_
    simp only [run_mix]
    split_ifs with h3
    · rw [h2 p hp h3]
    · rfl
  · refine run_cond_congr _ run_rk _ fun z' => run_bad_congr hY s.1 h0 h1 fun p hp => ?_
    simp only [run_mix]
    split_ifs with h3
    · by_cases h4 : (s.1, p) = s
      · rw [h4, Function.update_self]
      · rw [Function.update_of_ne h4, h2 p hp (lt_of_le_of_ne (Nat.lt_succ_iff.1 h3)
          fun h => h4 (run_rk_inj h))]
    · rfl

include hY in
/-- The conditional probabilities of the tests of the stage `j` stay below their thresholds. -/
private theorem run_inv (j : Fin (Y.C.F.N + 1))
    (hacc : ∀ p, (run_info Y.C mk (j, Sum.inl p) z, (z (j, Sum.inl p)).1) ∈
      run_A1 Y (j, Sum.inl p))
    (hr : ∀ a, run_pg Y (Sum.inl a) j (run_th Y.C mk j z) → run_gm np n {g | run_nxt Y.C.F j
      (run_th Y.C mk j z (Sum.inl a)) g ∉ Y.Good (Sum.inl a) j} ≤
        ENNReal.ofReal (Real.exp (-Y.Hrej) / 2)) (t : ℕ) :
    ∀ a, run_cond (fun _ => run_r0 L np n) run_rk t (run_bad Y j a (run_th Y.C mk j z)) z ≤
      ENNReal.ofReal (Real.exp (-(Y.Hrej / 2 ^ run_cnt (I := I) j a t))) := by
  have hH := hY.pos
  have hj : (j : ℕ) ≤ Y.C.F.N := Nat.lt_succ_iff.1 j.isLt
  induction t with
  | zero =>
    intro a
    have h1 : run_cond (fun _ => run_r0 L np n) run_rk 0
        (run_bad Y j a (run_th Y.C mk j z)) z =
        run_ref L k np n I Y.C.F.N (run_bad Y j a (run_th Y.C mk j z)) := by
      unfold run_cond
      have h2 : ∀ z', run_mix run_rk 0 z z' = z' := fun z' =>
        funext fun s => ite_eq_right (Nat.not_lt_zero _)
      simp only [h2]
      rfl
    rw [h1]
    refine (run_bad_le hY hj a _ (hr a)).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
      (neg_le_neg (div_le_self hH.le (one_le_pow₀ (by norm_num))))))
  | succ t ih =>
    intro a
    by_cases h : ∃ p : Run_Pos k I, run_rk (j, p) = t ∧ run_touch a p
    · obtain ⟨p, rfl, hp⟩ := h
      rcases p with p | q
      · have h1 := run_A0_mass hY (j, Sum.inl p) (run_info Y.C mk (j, Sum.inl p) z) fun a' ha' =>
          (run_info_cond hY (j, Sum.inl p) ha').1.trans_le (ih a')
        have h2 := hacc p h1 a hp
        exact (run_info_cond hY (j, Sum.inl p) hp).2.symm.trans_le h2
      · exact absurd hp id
    · have h1 : run_cond (fun _ => run_r0 L np n) run_rk (t + 1)
          (run_bad Y j a (run_th Y.C mk j z)) z = run_cond (fun _ => run_r0 L np n) run_rk t
            (run_bad Y j a (run_th Y.C mk j z)) z := by
        unfold run_cond
        congr 1
        ext z'
        refine run_bad_congr hY j rfl (fun _ _ => rfl) fun p hp => ?_
        have h2 : run_rk (j, p) ≠ t := fun h' => h ⟨p, h', hp⟩
        simp only [run_mix]
        by_cases h3 : run_rk (j, p) < t
        · rw [ite_eq_left h3, ite_eq_left (h3.trans (Nat.lt_succ_self t))]
        · rw [ite_eq_right h3, ite_eq_right (by omega)]
      rw [h1]
      refine (ih a).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg ?_)))
      exact div_le_div_of_nonneg_left hH.le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (run_cnt_mono j a (Nat.le_succ t)))

include hY in
/-- No test of the stage `j` fails. -/
private theorem run_nobad (j : Fin (Y.C.F.N + 1))
    (hacc : ∀ p, (run_info Y.C mk (j, Sum.inl p) z, (z (j, Sum.inl p)).1) ∈
      run_A1 Y (j, Sum.inl p))
    (hr : ∀ a, run_pg Y (Sum.inl a) j (run_th Y.C mk j z) → run_gm np n {g | run_nxt Y.C.F j
      (run_th Y.C mk j z (Sum.inl a)) g ∉ Y.Good (Sum.inl a) j} ≤
        ENNReal.ofReal (Real.exp (-Y.Hrej) / 2)) (a : Tl k) :
    z ∉ run_bad Y j a (run_th Y.C mk j z) := by
  refine run_cond_end (fun _ => run_r0 L np n) run_rk ((Y.C.F.N + 1) * run_len k I)
    (fun z' => ?_) ((run_inv hY j hacc hr _ a).trans_lt ?_)
  · have h1 : run_mix run_rk ((Y.C.F.N + 1) * run_len k I) z z' = z := funext fun s =>
      ite_eq_left (run_rk_lt s)
    rw [h1]
  · have := hY.pos
    rw [← ENNReal.ofReal_one]
    refine (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (Real.exp_lt_one_iff.2 ?_)
    exact neg_lt_zero.2 (by positivity)

omit [Fintype I] in
/-- The next history with the draws of the state is the history before the correction. -/
private theorem run_th_nxt {C : Run_Cfg L k np n κ I} (hC : C.OK) (mk : Finset (Tl k)) (j : ℕ)
    (z : Run_St L k np n I C.F.N) (u : Tl k ⊕ I) :
    run_nxt C.F j (run_th C mk j z u) (run_rd C.F z u) = run_cb C.F j (run_H C mk z u) :=
  run_nxt_past C.F hC.mono j _

omit [Fintype I] in
/-- The last history of a past is the history before the last correction. -/
private theorem run_pg_th (Y : Run_Sys L k np n κ I) (mk : Finset (Tl k)) (j : ℕ)
    (z : Run_St L k np n I Y.C.F.N) (u : Tl k ⊕ I) :
    run_pg Y u j (run_th Y.C mk j z) ↔
      ∀ i, i + 1 = j → run_cb Y.C.F i (run_H Y.C mk z u) ∈ Y.Good u i := by
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  subst hi
  rw [run_th, run_cb_past]

omit [NeZero np] [NeZero L] [NeZero k] in
/-- `Ψ` is increasing in the costs. -/
private theorem run_psi_mono {J : Type} [Fintype J] (lev : J → ℕ) {F F' : J → ℝ}
    (h : ∀ i, F i ≤ F' i) : psi lev F ≤ psi lev F' := by
  unfold psi
  refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
    Real.exp_le_exp.2 (div_le_div_of_nonneg_right (h i) (by norm_num))) (by positivity)

/-- The cost of an auxiliary square at the stage `j`. -/
def run_dc (C : Run_Cfg L k np n κ I) (z : Run_St L k np n I C.F.N) (j : ℕ) (i : I) : ℝ :=
  ∑ y, (C.F.stEnd j (run_rd C.F z (Sum.inl (C.la i))) y -
    C.F.stEnd j (run_rd C.F z (Sum.inr i)) y) ^ 2

include hY in
/-- An accepted auxiliary square: success, and a cost below the cost of the average test. -/
private theorem run_aux_acc (j : Fin (Y.C.F.N + 1)) (i : I)
    (hacc : (run_info Y.C mk (j, Sum.inr i) z, (z (j, Sum.inr i)).1) ∈ run_Ax Y j i) :
    (ENNReal.ofReal (1 / 2) ≤ run_gm np n (run_scs Y j i (run_th Y.C mk j z)) →
      run_cb Y.C.F j (run_H Y.C mk z (Sum.inr i)) ∈ Y.Good (Sum.inr i) j) ∧
    run_dc Y.C z j i ≤ Host.cost (run_sg Y j i (run_th Y.C mk j z))
      (Y.C.F.stEnd j (run_rd Y.C.F z (Sum.inl (Y.C.la i)))) := by
  have hm := hY.C.mono
  have h0 : (run_info Y.C mk (j, Sum.inr i) z).1 (Sum.inr i) = run_th Y.C mk j z (Sum.inr i) :=
    run_info_th Y.C mk (j, Sum.inr i) z (u := Sum.inr i)
      ((run_tdist_self (Y.C.la i)).trans_le (Nat.zero_le 1))
  have hg : ∀ m : Fin n, Y.C.F.lo j ≤ m → (m : ℕ) < Y.C.F.k j →
      run_gx (z (j, Sum.inr i)).1 m = run_rd Y.C.F z (Sum.inr i) m := by
    intro m h1 h2
    funext y
    simp only [run_rd, run_src, run_gx, run_stg_eq hm j h1 h2]
  have e1 : run_nxt Y.C.F j (run_th Y.C mk j z (Sum.inr i)) (run_gx (z (j, Sum.inr i)).1) =
      run_cb Y.C.F j (run_H Y.C mk z (Sum.inr i)) := by
    rw [← run_th_nxt hY.C]
    refine Prod.ext rfl (funext fun m => ?_)
    simp only [run_nxt]
    split_ifs with h1 h2
    · rfl
    · exact hg m (not_lt.1 h1) h2
    · rfl
  have e2 : run_scs Y j i (run_info Y.C mk (j, Sum.inr i) z).1 =
      run_scs Y j i (run_th Y.C mk j z) := by
    simp only [run_scs, h0]
  have e3 : run_sg Y j i (run_info Y.C mk (j, Sum.inr i) z).1 =
      run_sg Y j i (run_th Y.C mk j z) := by
    simp only [run_sg, run_sx, e2]
  have e4 : Y.C.F.stEnd j (run_rd Y.C.F (run_info Y.C mk (j, Sum.inr i) z).2
      (Sum.inl (Y.C.la i))) = Y.C.F.stEnd j (run_rd Y.C.F z (Sum.inl (Y.C.la i))) := by
    refine funext fun y => run_stEnd_congr Y.C.F j fun m h1 h2 => congrFun ?_ y
    refine run_rd_stage hY.C.hk hm j (fun p hp => congrArg Prod.fst (ite_eq_left ⟨rfl, ?_, ?_⟩))
      h1 h2
    · rcases p with (b | b) | q
      · exact (run_col_lt b).trans (by norm_num : 25 < 26)
      · exact (by norm_num : 25 < 26)
      · exact absurd hp id
    · have h3 := run_touch_dist Y.C hp
      rw [run_tdist_comm] at h3
      exact h3.trans (by norm_num)
  have e5 : Y.C.F.stEnd j (run_gx (z (j, Sum.inr i)).1) =
      Y.C.F.stEnd j (run_rd Y.C.F z (Sum.inr i)) :=
    funext fun y => run_stEnd_congr Y.C.F j fun m h1 h2 => congrFun (hg m h1 h2) y
  obtain ⟨a1, a2⟩ := hacc
  constructor
  · intro h
    have h1 := a1 (by rw [e2]; exact h)
    rw [e2] at h1
    rw [← e1]
    exact h1
  · dsimp only at a2
    rw [e3, e4, e5] at a2
    have h1 : run_dc Y.C z j i = Host.eDist (Y.C.F.stEnd j (run_rd Y.C.F z (Sum.inl (Y.C.la i))))
        (Y.C.F.stEnd j (run_rd Y.C.F z (Sum.inr i))) ^ 2 := by
      unfold Host.eDist
      rw [Real.sq_sqrt (Finset.sum_nonneg fun y _ => sq_nonneg _)]
      rfl
    rw [h1]
    unfold Host.cost
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) a2.le 2

include hY in
/-- **The completed assignment.** When every position is accepted and the next histories are
rejected with probability at most the rates, the last history of every square is accepted and the
costs of the auxiliary squares satisfy (27.7) [low:C:7]. -/
theorem run_end (hacc : ∀ s, (run_info Y.C mk s z, (z s).1) ∈ run_Aa Y s)
    (hr1 : ∀ a, ∀ j ≤ Y.C.F.N, run_pg Y (Sum.inl a) j (run_th Y.C mk j z) →
      run_gm np n {g | run_nxt Y.C.F j (run_th Y.C mk j z (Sum.inl a)) g ∉ Y.Good (Sum.inl a) j} ≤
        ENNReal.ofReal (Real.exp (-Y.Hrej) / 2))
    (hr2 : ∀ i, ∀ j ≤ Y.C.F.N, run_pg Y (Sum.inr i) j (run_th Y.C mk j z) →
      run_gm np n {g | run_nxt Y.C.F j (run_th Y.C mk j z (Sum.inr i)) g ∉ Y.Good (Sum.inr i) j} ≤
        ENNReal.ofReal (1 / 2)) :
    (∀ u, ∀ j ≤ Y.C.F.N, run_cb Y.C.F j (run_H Y.C mk z u) ∈ Y.Good u j) ∧
    ∀ i, (∑ j ∈ Finset.range (Y.C.F.N + 1), run_dc Y.C z j i) / 8 ≤
      Real.log (Nat.card {i' // Y.C.la i' = Y.C.la i ∧ Y.lev i' = Y.lev i}) +
      Real.log (Nat.card (Set.range fun i' : {i' // Y.C.la i' = Y.C.la i} => Y.lev i')) +
      (Y.C.F.N + 1) * Real.log (2 * Host.costConst (1 / 2) * Real.exp Y.Hrej) := by
  classical
  have := run_std_prob (Site np)
  have hnb : ∀ j ≤ Y.C.F.N, ∀ a, z ∉ run_bad Y j a (run_th Y.C mk j z) := fun j hj a =>
    run_nobad hY ⟨j, Nat.lt_succ_of_le hj⟩ (fun p => hacc (_, Sum.inl p))
      (fun a => hr1 a j hj) a
  have hax : ∀ j ≤ Y.C.F.N, ∀ i, (ENNReal.ofReal (1 / 2) ≤ run_gm np n (run_scs Y j i
      (run_th Y.C mk j z)) → run_cb Y.C.F j (run_H Y.C mk z (Sum.inr i)) ∈ Y.Good (Sum.inr i) j) ∧
      run_dc Y.C z j i ≤ Host.cost (run_sg Y j i (run_th Y.C mk j z))
        (Y.C.F.stEnd j (run_rd Y.C.F z (Sum.inl (Y.C.la i)))) := fun j hj i =>
    run_aux_acc hY (mk := mk) (z := z) ⟨j, Nat.lt_succ_of_le hj⟩ i (hacc (_, Sum.inr i))
  constructor
  · have hstep : ∀ u, ∀ j ≤ Y.C.F.N, run_pg Y u j (run_th Y.C mk j z) →
        run_cb Y.C.F j (run_H Y.C mk z u) ∈ Y.Good u j := by
      intro u j hj hpg
      rcases u with a | i
      · by_contra h
        refine hnb j hj a (Or.inl ⟨hpg, ?_⟩)
        rw [run_th_nxt hY.C]
        exact h
      · refine (hax j hj i).1 ?_
        have h1 := measure_univ_le_add_compl (μ := run_gm np n)
          (run_scs Y j i (run_th Y.C mk j z))
        rw [measure_univ, ← ENNReal.ofReal_one, show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num,
          ENNReal.ofReal_add (by norm_num) (by norm_num)] at h1
        have h2 := h1.trans (add_le_add le_rfl (hr2 i j hj hpg))
        exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top h2
    intro u j
    induction j with
    | zero => exact fun hj => hstep u 0 hj ((run_pg_th Y mk 0 z u).2 fun i hi => by omega)
    | succ j ih =>
      refine fun hj => hstep u (j + 1) hj ((run_pg_th Y mk _ z u).2 fun i hi => ?_)
      obtain rfl : i = j := by omega
      exact ih (by omega)
  · intro i
    let J := {q // Y.C.la q = Y.C.la i}
    let Fv : ℕ → J → ℝ := fun j q => ∑ j' ∈ Finset.range j, run_dc Y.C z j' q
    have hFv : ∀ j, ∀ q : J, run_Fv Y j (run_th Y.C mk j z) q = Fv j q := by
      intro j q
      refine Finset.sum_congr rfl fun j' hj' => Finset.sum_congr rfl fun y _ => ?_
      have h1 : ∀ u, Y.C.F.stEnd j' (run_th Y.C mk j z u).2 y =
          Y.C.F.stEnd j' (run_rd Y.C.F z u) y := by
        intro u
        refine run_stEnd_congr Y.C.F j' fun m _ h2 => congrFun (ite_eq_left ?_) y
        have h3 := Finset.mem_range.1 hj'
        cases j with
        | zero => exact absurd h3 (Nat.not_lt_zero _)
        | succ j => exact h2.trans_le (hY.C.mono.monotone (Nat.lt_succ_iff.1 h3))
      rw [h1, h1]
    have hC0 : (2 : ℝ) ≤ Host.costConst (1 / 2) := by
      unfold Host.costConst
      have := Real.one_le_exp (x := (1 + Real.sqrt (2 * Real.log (1 / (1 / 2)))) ^ 2 / 4)
        (by positivity)
      linarith
    have hC2 : 1 ≤ run_C2 Y.Hrej := by
      have h1 := Real.one_le_exp hY.pos.le
      unfold run_C2
      nlinarith
    have hne : Nonempty J := ⟨⟨i, rfl⟩⟩
    have h1 := average_cost (fun q : J => Y.lev q) Fv (fun q => rfl) (run_C2 Y.Hrej) hC2
      (Y.C.F.N + 1) (fun j hj => by
        have hj' : j ≤ Y.C.F.N := Nat.lt_succ_iff.1 hj
        have h2 := hnb j hj' (Y.C.la i)
        have h3 : ¬ run_abad Y j (Y.C.la i) (run_th Y.C mk j z)
          (run_rd Y.C.F z (Sum.inl (Y.C.la i))) := fun h => h2 (Or.inr h)
        have h4 := not_lt.1 h3
        have h5 : (fun q : J => run_Fv Y j (run_th Y.C mk j z) q) = Fv j := funext (hFv j)
        rw [h5] at h4
        refine le_trans (run_psi_mono _ fun q => ?_) h4
        rw [hFv]
        have h6 := (hax j hj' q).2
        rw [show Y.C.la q = Y.C.la i from q.property] at h6
        change ∑ j' ∈ Finset.range (j + 1), run_dc Y.C z j' q ≤ _
        rw [Finset.sum_range_succ]
        exact add_le_add le_rfl h6) ⟨i, rfl⟩
    have h2 : Nat.card {q : J // Y.lev q = Y.lev i} =
        Nat.card {i' // Y.C.la i' = Y.C.la i ∧ Y.lev i' = Y.lev i} :=
      Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (fun q => Y.C.la q = Y.C.la i)
        fun q => Y.lev q = Y.lev i)
    rw [← h2]
    have h3 : ((Y.C.F.N + 1 : ℕ) : ℝ) = (Y.C.F.N : ℝ) + 1 := by push_cast; ring
    rw [h3] at h1
    exact h1

end Fixed

end Anderson2D.Assign
