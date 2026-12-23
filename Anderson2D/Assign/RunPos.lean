module

public import Anderson2D.Assign.RunTable

/-!
# The order of the tiles

Distances of tiles, the division into 25 colours, and the order of the positions of the
simultaneous assignment, §27.3.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free

noncomputable section

namespace Anderson2D.Assign

/-! ### Distances of tiles -/

section Dist

variable {k : ℕ} [NeZero k]

/-- The triangle inequality for tiles. -/
theorem run_tdist_tri (a b c : Tl k) : tdist a c ≤ tdist a b + tdist b c :=
  Return.transferSquares_torusDist_triangle _ _ _

/-- The distance of tiles is symmetric. -/
theorem run_tdist_comm (a b : Tl k) : tdist a b = tdist b a := by
  simp only [tdist, torusDist, cyclicDist, min_comm]

/-- A tile is at distance `0` from itself. -/
theorem run_tdist_self (a : Tl k) : tdist a a = 0 := torusDist_self _

/-- Periodic distance of two residues from a representation of their difference. -/
private theorem run_cyc_le {x y : ZMod k} {d : ℕ} {e : ℤ} (he : |e| ≤ d)
    (h : x - y = (e : ZMod k)) :
    cyclicDist x y ≤ d := by
  have key : ∀ {x y : ZMod k} {m : ℕ}, x - y = (m : ZMod k) → cyclicDist x y ≤ m := by
    intro x y m h
    refine (min_le_left _ _).trans ?_
    rw [h, ZMod.val_natCast]
    exact Nat.mod_le _ _
  obtain ⟨m, rfl | rfl⟩ := e.eq_nat_or_neg
  · rw [Nat.abs_cast] at he
    exact (key (by simpa using h)).trans (by exact_mod_cast he)
  · rw [abs_neg, Nat.abs_cast] at he
    have h1 : y - x = (m : ZMod k) := by
      rw [← neg_sub, h]
      push_cast
      rw [neg_neg]
    have h2 : cyclicDist x y = cyclicDist y x := min_comm _ _
    rw [h2]
    exact (key h1).trans (by exact_mod_cast he)

/-- A small periodic distance gives a small representative of the difference. -/
private theorem run_cyc_ex {x y : ZMod k} {d : ℕ} (h : cyclicDist x y ≤ d) :
    ∃ e : ℤ, |e| ≤ d ∧ x - y = (e : ZMod k) := by
  rcases min_le_iff.1 h with h | h
  · exact ⟨(x - y).val, by rw [Nat.abs_cast]; exact_mod_cast h, by simp⟩
  · refine ⟨-((y - x).val : ℤ), by rw [abs_neg, Nat.abs_cast]; exact_mod_cast h, ?_⟩
    push_cast
    rw [ZMod.natCast_zmod_val, neg_sub]

/-- A window meets only tiles at distance at most one from its center. -/
theorem run_win_tdist {L : ℕ} [NeZero L] (hk : 4 ≤ k) {a b : Tl k} {x : Site L}
    (hx : Host.inWindow L k (ix a) x) (hb : InTile L k b x) : tdist a b ≤ 1 := by
  have key : ∀ (i j : Fin k) (t : ZMod L), Host.tileOf L k t = j.val →
      (t - (Host.tileStart L k (((i.val : ℕ) : ℤ) - 1) : ZMod L)).val < Host.winLen L k i.val →
      cyclicDist (((i.val : ℕ) : ZMod k)) ((j.val : ℕ) : ZMod k) ≤ 1 := by
    intro i j t hj h
    obtain ⟨m, h1, h2⟩ := resid_axis hk i.val t h
    rw [hj] at h1 h2
    refine run_cyc_le (e := (i.val : ℤ) - (j.val + m * k)) (abs_le.2 ⟨?_, ?_⟩) ?_
    · push_cast; linarith
    · push_cast; linarith
    · push_cast
      simp
  exact max_le (key a.1 b.1 x.1 hb.1 hx.1) (key a.2 b.2 x.2 hb.2 hx.2)

/-- A ball of radius one contains at most nine tiles. -/
theorem run_ball_card (a : Tl k) : (Finset.univ.filter fun b : Tl k => tdist a b ≤ 1).card ≤ 9 := by
  classical
  have h1 : ∀ i : Fin k, (Finset.univ.filter fun j : Fin k =>
      cyclicDist ((i.val : ℕ) : ZMod k) ((j.val : ℕ) : ZMod k) ≤ 1).card ≤ 3 := by
    intro i
    have hinj : ∀ j j' : Fin k, ((j.val : ℕ) : ZMod k) = ((j'.val : ℕ) : ZMod k) → j = j' := by
      intro j j' h
      refine Fin.ext ?_
      rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt j.isLt, Nat.mod_eq_of_lt j'.isLt] at h
    refine le_trans (Finset.card_le_card_of_injOn (fun j : Fin k => ((j.val : ℕ) : ZMod k))
      (t := (Finset.Icc (-1 : ℤ) 1).image fun e : ℤ => ((i.val : ℕ) : ZMod k) - (e : ZMod k))
      (fun j hj => ?_) (fun j _ j' _ h => hinj j j' h))
        (Finset.card_image_le.trans (by simp))
    obtain ⟨e, he, h⟩ := run_cyc_ex (Finset.mem_filter.1 hj).2
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨e, Finset.mem_Icc.2 (abs_le.1 (by simpa using he)),
      by rw [← h]; ring⟩)
  refine le_trans (Finset.card_le_card (t := (Finset.univ.filter fun j : Fin k =>
      cyclicDist ((a.1.val : ℕ) : ZMod k) ((j.val : ℕ) : ZMod k) ≤ 1) ×ˢ
      (Finset.univ.filter fun j : Fin k =>
        cyclicDist ((a.2.val : ℕ) : ZMod k) ((j.val : ℕ) : ZMod k) ≤ 1)) fun b hb => ?_) ?_
  · have h := max_le_iff.1 (Finset.mem_filter.1 hb).2
    exact Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h.1⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, h.2⟩⟩
  · rw [Finset.card_product]
    exact (Nat.mul_le_mul (h1 a.1) (h1 a.2)).trans (by norm_num)

/-- The colour of an index of an axis. -/
def run_col1 (k i : ℕ) : ℕ := if i < k - k % 3 then i % 3 else 3 + (i - (k - k % 3))

/-- The colour of a tile, one of 25. -/
def run_col {k : ℕ} (a : Tl k) : ℕ := 5 * run_col1 k a.1.val + run_col1 k a.2.val

omit [NeZero k] in
/-- There are at most five colours on an axis. -/
private theorem run_col1_lt {i : ℕ} (hi : i < k) : run_col1 k i < 5 := by
  unfold run_col1
  have := Nat.mod_lt k (show 0 < 3 by norm_num)
  split_ifs
  · exact (Nat.mod_lt i (by norm_num)).trans (by norm_num)
  · omega

omit [NeZero k] in
/-- There are at most 25 colours. -/
theorem run_col_lt (a : Tl k) : run_col a < 25 := by
  have h1 := run_col1_lt a.1.isLt
  have h2 := run_col1_lt a.2.isLt
  unfold run_col
  omega

/-- Two different indices of one colour are at distance more than two. -/
private theorem run_col1_sep (hk : 4 ≤ k) {i j : ℕ} (hi : i < k) (hj : j < k)
    (h : cyclicDist ((i : ℕ) : ZMod k) ((j : ℕ) : ZMod k) ≤ 2) (hc : run_col1 k i = run_col1 k j) :
    i = j := by
  obtain ⟨e, he, h1⟩ := run_cyc_ex h
  have h2 : ((i : ℤ) - j - e : ℤ) = ((i : ℤ) - j - e : ℤ) := rfl
  have h3 : (((i : ℤ) - j - e : ℤ) : ZMod k) = 0 := by
    push_cast
    rw [h1, sub_self]
  obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ k).1 h3
  have he' := abs_le.1 he
  push_cast at he'
  have hm1 : m = 0 ∨ m = 1 ∨ m = -1 := by
    have a1 : m < 2 := by
      by_contra h
      have : (2 : ℤ) * k ≤ m * k := mul_le_mul_of_nonneg_right (not_lt.1 h) (by positivity)
      have : (k : ℤ) * m = m * k := mul_comm _ _
      omega
    have a2 : -2 < m := by
      by_contra h
      have : m * k ≤ (-2 : ℤ) * k := mul_le_mul_of_nonneg_right (not_lt.1 h) (by positivity)
      have : (k : ℤ) * m = m * k := mul_comm _ _
      omega
    omega
  unfold run_col1 at hc
  have h3 := Nat.mod_lt k (show 0 < 3 by norm_num)
  rcases hm1 with rfl | rfl | rfl <;> split_ifs at hc <;> omega

/-- Two different tiles of one colour are at distance more than two. -/
theorem run_col_sep (hk : 4 ≤ k) {a b : Tl k} (h : tdist a b ≤ 2) (hc : run_col a = run_col b) :
    a = b := by
  have h1 := max_le_iff.1 h
  have a1 := run_col1_lt a.1.isLt
  have a2 := run_col1_lt a.2.isLt
  have b1 := run_col1_lt b.1.isLt
  have b2 := run_col1_lt b.2.isLt
  unfold run_col at hc
  exact Prod.ext (Fin.ext (run_col1_sep hk a.1.isLt b.1.isLt h1.1 (by omega)))
    (Fin.ext (run_col1_sep hk a.2.isLt b.2.isLt h1.2 (by omega)))

end Dist

/-! ### Positions -/

/-- The positions of one stage: the tiles, the private sites of the primary squares, the auxiliary
squares. -/
abbrev Run_Pos (k : ℕ) (I : Type) : Type := (Tl k ⊕ Tl k) ⊕ I

/-- The place of a position in the order of a stage: the colour of a tile, then the private sites,
then the auxiliary squares. -/
def run_key {k : ℕ} {I : Type} : Run_Pos k I → ℕ
  | Sum.inl (Sum.inl b) => run_col b
  | Sum.inl (Sum.inr _) => 25
  | Sum.inr _ => 26

/-- The number of ranks of one stage. -/
def run_len (k : ℕ) (I : Type) [Fintype I] : ℕ := 27 * Fintype.card (Run_Pos k I)

/-- The rank of a position. -/
def run_rk {k : ℕ} {I : Type} [Fintype I] {N : ℕ} (s : Fin (N + 1) × Run_Pos k I) : ℕ :=
  s.1 * run_len k I + (run_key s.2 * Fintype.card (Run_Pos k I) +
    (Fintype.equivFin (Run_Pos k I) s.2).val)

section Rank

variable {k : ℕ} {I : Type} [Fintype I] {N : ℕ}

omit [Fintype I] in
/-- The keys are at most 26. -/
theorem run_key_le (s : Run_Pos k I) : run_key s ≤ 26 := by
  rcases s with (b | b) | q
  · exact (run_col_lt b).le.trans (by norm_num)
  · exact (by norm_num : 25 ≤ 26)
  · exact le_rfl

/-- The place in a stage is below the length of the stage. -/
private theorem run_rk_aux (s : Run_Pos k I) : run_key s * Fintype.card (Run_Pos k I) +
    (Fintype.equivFin (Run_Pos k I) s).val < run_len k I := by
  have h1 := (Fintype.equivFin (Run_Pos k I) s).isLt
  have h2 := Nat.mul_le_mul_right (Fintype.card (Run_Pos k I)) (run_key_le s)
  unfold run_len
  omega

/-- The ranks of a stage. -/
theorem run_rk_mem (s : Fin (N + 1) × Run_Pos k I) :
    s.1 * run_len k I ≤ run_rk s ∧ run_rk s < (s.1 + 1) * run_len k I := by
  have h := run_rk_aux s.2
  unfold run_rk
  rw [Nat.add_mul, one_mul]
  exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left h _⟩

/-- A smaller rank belongs to a stage that is not later. -/
theorem run_rk_stage {s s' : Fin (N + 1) × Run_Pos k I} (h : run_rk s < run_rk s') :
    s.1 ≤ s'.1 := by
  by_contra hc
  have h1 := (run_rk_mem s).1
  have h2 := (run_rk_mem s').2
  have h3 : (s'.1 : ℕ) + 1 ≤ s.1 := not_le.1 hc
  have h4 := Nat.mul_le_mul_right (run_len k I) h3
  omega

/-- Different positions have different ranks. -/
theorem run_rk_inj : Function.Injective (run_rk (k := k) (I := I) (N := N)) := by
  intro s s' h
  have hj : s.1 = s'.1 := by
    have a1 := run_rk_mem s
    have a2 := run_rk_mem s'
    refine le_antisymm ?_ ?_ <;> by_contra hc
    · have h4 := Nat.mul_le_mul_right (run_len k I) (show (s'.1 : ℕ) + 1 ≤ s.1 from not_le.1 hc)
      omega
    · have h4 := Nat.mul_le_mul_right (run_len k I) (show (s.1 : ℕ) + 1 ≤ s'.1 from not_le.1 hc)
      omega
  refine Prod.ext hj ((Fintype.equivFin (Run_Pos k I)).injective (Fin.ext ?_))
  unfold run_rk at h
  rw [hj] at h
  have h1 := (Fintype.equivFin (Run_Pos k I) s.2).isLt
  have h2 := (Fintype.equivFin (Run_Pos k I) s'.2).isLt
  have h3 := Nat.add_left_cancel h
  have h4 := congrArg (· % Fintype.card (Run_Pos k I)) h3
  simp only [Nat.add_comm (_ * _), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h1,
    Nat.mod_eq_of_lt h2] at h4
  exact h4

/-- In one stage a smaller rank has a key that is not larger. -/
theorem run_rk_key {j : Fin (N + 1)} {s s' : Run_Pos k I} (h : run_rk (j, s) < run_rk (j, s')) :
    run_key s ≤ run_key s' := by
  by_contra hc
  have h1 := (Fintype.equivFin (Run_Pos k I) s').isLt
  have h2 := Nat.mul_le_mul_right (Fintype.card (Run_Pos k I))
    (show run_key s' + 1 ≤ run_key s from not_le.1 hc)
  unfold run_rk at h
  rw [Nat.add_mul, one_mul] at h2
  dsimp only at h
  omega

/-- A smaller key has a smaller rank. -/
theorem run_key_rk {j : Fin (N + 1)} {s s' : Run_Pos k I} (h : run_key s < run_key s') :
    run_rk (j, s) < run_rk (j, s') := by
  have h1 := (Fintype.equivFin (Run_Pos k I) s).isLt
  have h2 := Nat.mul_le_mul_right (Fintype.card (Run_Pos k I)) (Nat.succ_le_of_lt h)
  rw [Nat.succ_eq_add_one] at h2
  unfold run_rk
  rw [Nat.add_mul, one_mul] at h2
  dsimp only
  omega

/-- Two tiles at distance at most two with ordered ranks have ordered keys. -/
theorem run_tile_key [NeZero k] (hk : 4 ≤ k) {j : Fin (N + 1)} {a b : Tl k} (hd : tdist a b ≤ 2)
    (h : run_rk (I := I) (j, Sum.inl (Sum.inl a)) < run_rk (I := I) (j, Sum.inl (Sum.inl b))) :
    run_key (I := I) (Sum.inl (Sum.inl a)) < run_key (I := I) (Sum.inl (Sum.inl b)) := by
  refine lt_of_le_of_ne (run_rk_key h) fun hc => ?_
  have := run_col_sep hk hd hc
  subst this
  exact lt_irrefl _ h

end Rank

end Anderson2D.Assign
