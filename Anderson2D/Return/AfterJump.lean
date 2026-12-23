module

public import Anderson2D.Return.TransferForm

/-!
# The conclusions of the transfer at the restored root, §10.2

The after-jump bounds (10.11), (10.12) at the restored root, the full conclusions of §10.2.1 with
uniqueness of the positive root of the restored matrix, the return hypotheses of §6 that they
give, and the identification of the restored data with the state data of the base matrix.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Spatial

noncomputable section

namespace Anderson2D.Return

variable {l : ℕ} [NeZero l]

section Geometry

open Anderson2D.Host

/-- On a coordinate whose arcs are labelled in cyclic order, the arc after the arc `i` starts
where the arc `i` ends (§10.2.1, the grid of consecutive arcs). -/
theorem afterJump_arc_next {k : ℕ} (cz : ZMod l → Fin k)
    (hord : ∀ t : ZMod l, (cz (t + 1)).val = (cz t).val ∨ (cz (t + 1)).val = ((cz t).val + 1) % k)
    (a : Fin k → ZMod l) (len : Fin k → ℕ) (hlen0 : ∀ i, 0 < len i) (hlenl : ∀ i, len i ≤ l)
    (hmem : ∀ i t, cz t = i ↔ (t - a i).val < len i) (i j : Fin k)
    (hj : j.val = (i.val + 1) % k) : a j = a i + (len i : ZMod l) := by
  rcases (hlenl i).lt_or_eq with hlt | heq
  · have hl1 := hlen0 i
    set t : ZMod l := a i + ((len i - 1 : ℕ) : ZMod l) with ht
    have hti : cz t = i := by
      rw [hmem, ht, add_sub_cancel_left, ZMod.val_cast_of_lt (by omega)]
      omega
    have ht1 : t + 1 - a i = ((len i : ℕ) : ZMod l) := by
      rw [ht, show len i = (len i - 1) + 1 by omega]
      push_cast
      ring
    have hti1 : cz (t + 1) ≠ i := by
      rw [Ne, hmem, ht1, ZMod.val_cast_of_lt hlt]
      exact lt_irrefl _
    have htj : cz (t + 1) = j := by
      rcases hord t with h | h
      · exact absurd (Fin.ext (h.trans (by rw [hti]))) hti1
      · exact Fin.ext (h.trans (by rw [hti, hj]))
    have hji : j ≠ i := fun h => hti1 (htj.trans h)
    have hm : (t + 1 - a j).val = 0 := by
      by_contra hne
      set m := (t + 1 - a j).val with hmdef
      have hmlt : m < len j := (hmem j (t + 1)).1 htj
      have hml : m < l := ZMod.val_lt _
      have e1 : t - a j = ((m - 1 : ℕ) : ZMod l) := by
        rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hne), hmdef, ZMod.natCast_zmod_val]
        ring
      have : cz t = j := by
        rw [hmem, e1, ZMod.val_cast_of_lt (by omega)]
        omega
      exact hji (this.symm.trans hti)
    have h0 : t + 1 - a j = 0 := (ZMod.val_eq_zero _).1 hm
    have : a j = t + 1 := (sub_eq_zero.1 h0).symm
    rw [this, ht, show len i = (len i - 1) + 1 by omega]
    push_cast
    ring
  · have hall : ∀ t, cz t = i := fun t => (hmem i t).2 (by rw [heq]; exact ZMod.val_lt _)
    have hjj : cz (a j) = j := (hmem j (a j)).2 (by rw [sub_self, ZMod.val_zero]; exact hlen0 j)
    have hij : j = i := hjj.symm.trans (hall _)
    subst hij
    rw [heq, ZMod.natCast_self, add_zero]

/-- On a coordinate whose arcs are labelled in cyclic order, the arc `g` labels after the arc
`i` starts at most `g` arc lengths after the start of `i`. -/
theorem afterJump_arc_chain {k : ℕ} (cz : ZMod l → Fin k)
    (hord : ∀ t : ZMod l, (cz (t + 1)).val = (cz t).val ∨ (cz (t + 1)).val = ((cz t).val + 1) % k)
    (a : Fin k → ZMod l) (len : Fin k → ℕ) (hlen0 : ∀ i, 0 < len i) (hlenl : ∀ i, len i ≤ l)
    (hmem : ∀ i t, cz t = i ↔ (t - a i).val < len i) {B : ℝ} (hup : ∀ i, (len i : ℝ) ≤ B)
    (i : Fin k) (g : ℕ) :
    ∀ j : Fin k, j.val = (i.val + g) % k → ∃ N : ℕ, a j = a i + (N : ZMod l) ∧ (N : ℝ) ≤ g * B := by
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  induction g with
  | zero =>
    intro j hj
    have : j = i := Fin.ext (by rw [hj, add_zero, Nat.mod_eq_of_lt i.isLt])
    exact ⟨0, by rw [this, Nat.cast_zero, add_zero], by simp⟩
  | succ g ih =>
    intro j hj
    set j' : Fin k := ⟨(i.val + g) % k, Nat.mod_lt _ hk⟩ with hj'
    obtain ⟨N, hN, hNB⟩ := ih j' rfl
    have hjj : j.val = (j'.val + 1) % k := by
      rw [hj, hj']
      simp only
      rw [Nat.mod_add_mod, add_assoc]
    have h1 := afterJump_arc_next cz hord a len hlen0 hlenl hmem j' j hjj
    refine ⟨N + len j', by rw [h1, hN]; push_cast; ring, ?_⟩
    push_cast
    have := hup j'
    linarith

/-- The upper direction of the grid distance on one coordinate: on a coordinate whose arcs are
labelled in cyclic order and have length at most `κ₊ℓ`, points with labels at cyclic distance
`g` are at cyclic distance at most `(g + 1)κ₊ℓ`. -/
theorem afterJump_axis_near {k : ℕ} (cz : ZMod l → Fin k)
    (hord : ∀ t : ZMod l, (cz (t + 1)).val = (cz t).val ∨ (cz (t + 1)).val = ((cz t).val + 1) % k)
    {κm κp ℓ : ℝ} (hA : ArcComparable cz κm κp ℓ) (s t : ZMod l) :
    (cyclicDist s t : ℝ) ≤ (finDist (cz s) (cz t) + 1) * (κp * ℓ) := by
  choose a len hlen0 hlenl hmem _hlow hup using hA
  have hB : 0 ≤ κp * ℓ := le_trans (by exact_mod_cast (hlen0 (cz s)).le) (hup (cz s))
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) (cz s).isLt
  have : NeZero k := ⟨hk.ne'⟩
  -- one direction
  have one : ∀ s t : ZMod l, (cyclicDist s t : ℝ) ≤ ((cz t - cz s).val + 1) * (κp * ℓ) := by
    intro s t
    set i := cz s
    set j := cz t
    have hji : j.val = (i.val + (j - i).val) % k := by
      have : i + (j - i) = j := add_sub_cancel i j
      rw [← Fin.val_add, this]
    obtain ⟨N, hN, hNB⟩ := afterJump_arc_chain cz hord a len hlen0 hlenl hmem hup i (j - i).val j
      hji
    set os := (s - a i).val with hos
    set ot := (t - a j).val with hot
    have hos' : os < len i := (hmem i s).1 rfl
    have hot' : ot < len j := (hmem j t).1 rfl
    have hs : s = a i + (os : ZMod l) := by rw [hos, ZMod.natCast_zmod_val]; ring
    have ht : t = a j + (ot : ZMod l) := by rw [hot, ZMod.natCast_zmod_val]; ring
    have hotB : (ot : ℝ) ≤ κp * ℓ := le_trans (by exact_mod_cast hot'.le) (hup j)
    have hosB : (os : ℝ) ≤ κp * ℓ := le_trans (by exact_mod_cast hos'.le) (hup i)
    have hg0 : (0 : ℝ) ≤ (j - i).val := Nat.cast_nonneg _
    rcases le_total os (N + ot) with hle | hle
    · have e : t - s = ((N + ot - os : ℕ) : ZMod l) := by
        rw [Nat.cast_sub hle, ht, hs, hN]
        push_cast
        ring
      have h1 : cyclicDist s t ≤ N + ot - os := by
        refine (min_le_right _ _).trans ?_
        rw [e, ZMod.val_natCast]
        exact Nat.mod_le _ _
      have h2 : ((N + ot - os : ℕ) : ℝ) ≤ N + ot := by
        rw [Nat.cast_sub hle]
        push_cast
        linarith [(Nat.cast_nonneg os : (0 : ℝ) ≤ os)]
      calc (cyclicDist s t : ℝ) ≤ ((N + ot - os : ℕ) : ℝ) := by exact_mod_cast h1
        _ ≤ N + ot := h2
        _ ≤ (j - i).val * (κp * ℓ) + κp * ℓ := add_le_add hNB hotB
        _ = _ := by ring
    · have e : s - t = ((os - (N + ot) : ℕ) : ZMod l) := by
        rw [Nat.cast_sub hle, ht, hs, hN]
        push_cast
        ring
      have h1 : cyclicDist s t ≤ os - (N + ot) := by
        refine (min_le_left _ _).trans ?_
        rw [e, ZMod.val_natCast]
        exact Nat.mod_le _ _
      have h2 : ((os - (N + ot) : ℕ) : ℝ) ≤ os := by exact_mod_cast Nat.sub_le _ _
      calc (cyclicDist s t : ℝ) ≤ ((os - (N + ot) : ℕ) : ℝ) := by exact_mod_cast h1
        _ ≤ os := h2
        _ ≤ κp * ℓ := hosB
        _ ≤ ((j - i).val + 1) * (κp * ℓ) := by nlinarith
  have h1 := one s t
  have h2 := one t s
  rw [transferSquares_cyclicDist_comm t s] at h2
  rw [finDist]
  rcases le_total (cz s - cz t).val (cz t - cz s).val with h | h
  · rw [min_eq_left h]
    exact h2
  · rw [min_eq_right h]
    exact h1

/-- On a grid whose arcs are labelled in cyclic order and comparable to `ℓ`, two sites are at
distance at most `(1 + dist_grid)κ₊ℓ` (§10.2.1, `dist_grid` of the cells). -/
theorem afterJump_cell_near (G : CellGrid l)
    (hox : ∀ t : ZMod l, (G.cx (t + 1)).val = (G.cx t).val ∨
      (G.cx (t + 1)).val = ((G.cx t).val + 1) % G.k₁)
    (hoy : ∀ t : ZMod l, (G.cy (t + 1)).val = (G.cy t).val ∨
      (G.cy (t + 1)).val = ((G.cy t).val + 1) % G.k₂)
    {κm κp ℓ : ℝ} (hG : G.Comparable κm κp ℓ) (a b : Site l) :
    (torusDist a b : ℝ) ≤ (1 + (cellDist G (G.cell a) (G.cell b) : ℝ)) * (κp * ℓ) := by
  have h1 := afterJump_axis_near G.cx hox hG.1 a.1 b.1
  have h2 := afterJump_axis_near G.cy hoy hG.2 a.2 b.2
  have e1 : ((finDist (G.cx a.1) (G.cx b.1) : ℕ) : ℝ) ≤ cellDist G (G.cell a) (G.cell b) := by
    exact_mod_cast le_max_left _ _
  have e2 : ((finDist (G.cy a.2) (G.cy b.2) : ℕ) : ℝ) ≤ cellDist G (G.cell a) (G.cell b) := by
    exact_mod_cast le_max_right _ _
  have hB : 0 ≤ κp * ℓ := by
    have := (Nat.cast_nonneg (cyclicDist a.1 b.1) : (0 : ℝ) ≤ _)
    nlinarith [(Nat.cast_nonneg (finDist (G.cx a.1) (G.cx b.1)) : (0 : ℝ) ≤ _)]
  simp only [torusDist]
  rcases le_total (cyclicDist a.1 b.1) (cyclicDist a.2 b.2) with h | h
  · rw [max_eq_right h]
    nlinarith
  · rw [max_eq_left h]
    nlinarith

end Geometry

section Cells

open Anderson2D.Host

/-- The `ℓ⁴` Schur test for a nonnegative kernel with row and column sums at most `R`:
`∑_i (∑_j a_ij n_j)⁴ ≤ R⁴ ∑_j n_j⁴`. -/
theorem afterJump_schur4 {ι : Type*} [Fintype ι] (a : ι → ι → ℝ) (n : ι → ℝ) (R : ℝ)
    (ha : ∀ i j, 0 ≤ a i j) (hrow : ∀ i, ∑ j, a i j ≤ R)
    (hcol : ∀ j, ∑ i, a i j ≤ R) :
    ∑ i, (∑ j, a i j * n j) ^ 4 ≤ R ^ 4 * ∑ j, n j ^ 4 := by
  have hstep : ∀ i, (∑ j, a i j * n j) ^ 4 ≤ R ^ 3 * ∑ j, a i j * n j ^ 4 := fun i => by
    have hA0 : 0 ≤ ∑ j, a i j := Finset.sum_nonneg fun j _ => ha i j
    have h1 : (∑ j, a i j * n j) ^ 2 ≤ (∑ j, a i j) * ∑ j, a i j * n j ^ 2 :=
      Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun j _ => ha i j)
        (fun j _ => mul_nonneg (ha i j) (sq_nonneg _)) (fun j _ => le_of_eq (by ring))
    have h2 : (∑ j, a i j * n j ^ 2) ^ 2 ≤ (∑ j, a i j) * ∑ j, a i j * n j ^ 4 :=
      Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun j _ => ha i j)
        (fun j _ => mul_nonneg (ha i j) (by positivity)) (fun j _ => le_of_eq (by ring))
    have h3 : 0 ≤ ∑ j, a i j * n j ^ 2 :=
      Finset.sum_nonneg fun j _ => mul_nonneg (ha i j) (sq_nonneg _)
    have h4 : 0 ≤ ∑ j, a i j * n j ^ 4 :=
      Finset.sum_nonneg fun j _ => mul_nonneg (ha i j) (by positivity)
    calc (∑ j, a i j * n j) ^ 4 = ((∑ j, a i j * n j) ^ 2) ^ 2 := by ring
      _ ≤ ((∑ j, a i j) * ∑ j, a i j * n j ^ 2) ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg _) h1 2
      _ = (∑ j, a i j) ^ 2 * (∑ j, a i j * n j ^ 2) ^ 2 := by ring
      _ ≤ (∑ j, a i j) ^ 2 * ((∑ j, a i j) * ∑ j, a i j * n j ^ 4) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = (∑ j, a i j) ^ 3 * ∑ j, a i j * n j ^ 4 := by ring
      _ ≤ R ^ 3 * ∑ j, a i j * n j ^ 4 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hA0 (hrow i) 3) h4
  by_cases hι : Nonempty ι
  · obtain ⟨i₀⟩ := hι
    have hR : 0 ≤ R := le_trans (Finset.sum_nonneg fun j _ => ha i₀ j) (hrow i₀)
    calc ∑ i, (∑ j, a i j * n j) ^ 4 ≤ ∑ i, R ^ 3 * ∑ j, a i j * n j ^ 4 :=
          Finset.sum_le_sum fun i _ => hstep i
      _ = R ^ 3 * ∑ j, (∑ i, a i j) * n j ^ 4 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          simp only [Finset.sum_mul]
      _ ≤ R ^ 3 * ∑ j, R * n j ^ 4 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_right (hcol j) (by positivity)) (by positivity)
      _ = R ^ 4 * ∑ j, n j ^ 4 := by rw [← Finset.mul_sum]; ring
  · have : IsEmpty ι := not_nonempty_iff.1 hι
    simp

/-- `‖v‖⁴_{4,c} = ∑_K ‖1_K v‖⁴_{4,c}` over the cells. -/
theorem afterJump_w4_cells (cg : CellGrid l) (c : Site l → ℝ) (hc : ∀ a, 0 < c a)
    (v : Site l → ℂ) :
    wNorm 4 c v ^ 4 = ∑ K, wNorm 4 c (projOn (Probe.cellSet cg K) *ᵥ v) ^ 4 := by
  simp only [transferSquares_w4_pow c hc, rootFixed_proj_cell]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have e : ∀ K : Fin cg.k₁ × Fin cg.k₂, ‖(if cg.cell a = K then v a else 0)‖ ^ 4 / c a =
      if cg.cell a = K then ‖v a‖ ^ 4 / c a else 0 := fun K => by split_ifs <;> simp
  simp only [e]
  rw [Finset.sum_ite_eq]
  simp

/-- `‖v‖⁴_{4/3,c} = (∑ c^{1/3}|v|^{4/3})³`. -/
theorem afterJump_w43_pow (c : Site l → ℝ) (hc : ∀ a, 0 < c a) (v : Site l → ℂ) :
    wNorm (4 / 3) c v ^ 4 = (∑ a, c a ^ (1 - (4 / 3 : ℝ) / 2) * ‖v a‖ ^ (4 / 3 : ℝ)) ^ 3 := by
  set S := ∑ a, c a ^ (1 - (4 / 3 : ℝ) / 2) * ‖v a‖ ^ (4 / 3 : ℝ) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun a _ =>
    mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)
  unfold wNorm
  rw [← hS, ← Real.rpow_natCast, ← Real.rpow_mul hS0, ← Real.rpow_natCast S 3]
  norm_num

/-- `∑_K ‖1_K v‖⁴_{4/3,c} ≤ ‖v‖⁴_{4/3,c}` over the cells (`ℓ^{4/3} ⊂ ℓ⁴` on the cell norms). -/
theorem afterJump_w43_cells (cg : CellGrid l) (c : Site l → ℝ) (hc : ∀ a, 0 < c a)
    (v : Site l → ℂ) :
    ∑ K, wNorm (4 / 3) c (projOn (Probe.cellSet cg K) *ᵥ v) ^ 4 ≤ wNorm (4 / 3) c v ^ 4 := by
  set f : Site l → ℝ := fun a => c a ^ (1 - (4 / 3 : ℝ) / 2) * ‖v a‖ ^ (4 / 3 : ℝ) with hf
  have hf0 : ∀ a, 0 ≤ f a := fun a =>
    mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)
  set s : Fin cg.k₁ × Fin cg.k₂ → ℝ := fun K => ∑ a ∈ Probe.cellSet cg K, f a with hs
  have hs0 : ∀ K, 0 ≤ s K := fun K => Finset.sum_nonneg fun a _ => hf0 a
  have hK : ∀ K, wNorm (4 / 3) c (projOn (Probe.cellSet cg K) *ᵥ v) ^ 4 = s K ^ 3 := fun K => by
    rw [afterJump_w43_pow c hc]
    congr 1
    simp only [rootFixed_proj_cell, hs]
    rw [Probe.cellSet, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs
    · rfl
    · rw [norm_zero, Real.zero_rpow (by norm_num), mul_zero]
  have hS : ∑ a, f a = ∑ K, s K := by
    rw [hs]
    simp only
    rw [← Finset.sum_fiberwise Finset.univ cg.cell f]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [Probe.cellSet]
  have hsle : ∀ K, s K ≤ ∑ a, f a := fun K =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun a _ _ => hf0 a
  rw [afterJump_w43_pow c hc]
  simp only [hK]
  have hT0 : 0 ≤ ∑ a, f a := Finset.sum_nonneg fun a _ => hf0 a
  calc ∑ K, s K ^ 3 ≤ ∑ K, s K * (∑ a, f a) ^ 2 := Finset.sum_le_sum fun K _ => by
        have := hsle K
        have := hs0 K
        calc s K ^ 3 = s K * s K ^ 2 := by ring
          _ ≤ s K * (∑ a, f a) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hs0 K) (hsle K) 2) (hs0 K)
    _ = (∑ a, f a) ^ 3 := by rw [← Finset.sum_mul, ← hS]; ring

/-- The block summation of §10.2.3: if every cell of `f` satisfies `‖1_I f‖_{4,c} ≤
∑_K B p_s(I,K) n_K` with `s ≥ 4`, then `‖f‖⁴_{4,c} ≤ (16B)⁴ ∑_K n_K⁴`. -/
theorem afterJump_block_sum (cg : CellGrid l) (c : Site l → ℝ) (hc : ∀ a, 0 < c a)
    (f : Site l → ℂ) (s : ℕ) (hs : 4 ≤ s) (B : ℝ) (hB : 0 ≤ B)
    (n : Fin cg.k₁ × Fin cg.k₂ → ℝ)
    (hf : ∀ I, wNorm 4 c (projOn (Probe.cellSet cg I) *ᵥ f) ≤
      ∑ K, B * rootFixed_P cg s I K * n K) :
    wNorm 4 c f ^ 4 ≤ (16 * B) ^ 4 * ∑ K, n K ^ 4 := by
  rw [afterJump_w4_cells cg c hc]
  have h := afterJump_schur4 (fun I K => B * rootFixed_P cg s I K) n (16 * B)
    (fun I K => mul_nonneg hB (rootFixed_P_pos cg s I K).le)
    (fun I => by rw [← Finset.mul_sum]; nlinarith [rootFixed_P_sum cg hs I])
    (fun K => by
      rw [← Finset.mul_sum]
      have : ∑ I, rootFixed_P cg s I K ≤ 16 := by
        simp_rw [rootFixed_P_comm cg s _ K]
        exact rootFixed_P_sum cg hs K
      nlinarith)
  refine le_trans (Finset.sum_le_sum fun I _ => ?_) h
  exact pow_le_pow_left₀ (transferSquares_w4_nonneg c hc _) (hf I) 4

/-- The weighted cell block: if `‖1_I M 1_K‖_{4/3,c→4,c} ≤ L p_e(I,K)` and the positive weight
satisfies `W_a ≤ Λ(1 + dist_grid)^j W_b` with `j ≤ e`, then
`‖1_I W M 1_K g‖_{4,c} ≤ ΛL p_{e−j}(I,K)‖1_K W g‖_{4/3,c}`. -/
theorem afterJump_wconj (cg : CellGrid l) (c : Site l → ℝ) (hc : ∀ a, 0 < c a)
    (M : Matrix (Site l) (Site l) ℂ) (e j : ℕ) (hj : j ≤ e) (L Λ : ℝ) (hL : 0 ≤ L)
    (hΛ : 0 ≤ Λ)
    (hM : ∀ I K (w : Site l → ℂ), (∀ a ∉ Probe.cellSet cg K, w a = 0) →
      wNorm 4 c (projOn (Probe.cellSet cg I) *ᵥ (M *ᵥ w)) ≤
        L * rootFixed_P cg e I K * wNorm (4 / 3) c w)
    (W : Site l → ℝ) (hW0 : ∀ a, 0 < W a)
    (hW : ∀ a b, W a ≤ Λ * (1 + (cellDist cg (cg.cell a) (cg.cell b) : ℝ)) ^ j * W b)
    (I K : Fin cg.k₁ × Fin cg.k₂) (g : Site l → ℂ) :
    wNorm 4 c (projOn (Probe.cellSet cg I) *ᵥ
        fun a => (W a : ℂ) * (M *ᵥ (projOn (Probe.cellSet cg K) *ᵥ g)) a) ≤
      Λ * L * rootFixed_P cg (e - j) I K *
        wNorm (4 / 3) c (projOn (Probe.cellSet cg K) *ᵥ fun a => (W a : ℂ) * g a) := by
  have hPp := (rootFixed_P_pos cg (e - j) I K).le
  have hR0 := transferSquares_wp_nonneg (4 / 3) c hc
    (projOn (Probe.cellSet cg K) *ᵥ fun a => (W a : ℂ) * g a)
  rcases (Probe.cellSet cg K).eq_empty_or_nonempty with hK | hK
  · have h0 : projOn (Probe.cellSet cg K) *ᵥ g = 0 := by
      funext a
      rw [transferSquares_proj_apply, hK]
      simp
    have h1 : (projOn (Probe.cellSet cg I) *ᵥ
        fun a => (W a : ℂ) * (M *ᵥ (projOn (Probe.cellSet cg K) *ᵥ g)) a) = 0 := by
      rw [h0]
      funext a
      simp [transferSquares_proj_apply]
    rw [h1, transferSquares_w4_zero]
    positivity
  obtain ⟨b₀, hb₀, hmin⟩ := Finset.exists_min_image (Probe.cellSet cg K) W hK
  have hb₀K : cg.cell b₀ = K := (Finset.mem_filter.1 hb₀).2
  set g' : ℝ := (cellDist cg I K : ℝ) with hg'
  have hg0 : 0 ≤ g' := Nat.cast_nonneg _
  set θ : ℝ := Λ * (1 + g') ^ j * W b₀ with hθ
  have hθ0 : 0 ≤ θ := by have := hW0 b₀; positivity
  have h1 : wNorm 4 c (projOn (Probe.cellSet cg I) *ᵥ
      fun a => (W a : ℂ) * (M *ᵥ (projOn (Probe.cellSet cg K) *ᵥ g)) a) ≤
      θ * wNorm 4 c (projOn (Probe.cellSet cg I) *ᵥ (M *ᵥ (projOn (Probe.cellSet cg K) *ᵥ g)))
      := by
    rw [← Real.norm_of_nonneg hθ0, ← Complex.norm_real, ← transferSquares_w4_smul c hc]
    refine transferSquares_w4_mono c hc _ _ fun a => ?_
    simp only [rootFixed_proj_cell, Pi.smul_apply, smul_eq_mul]
    split_ifs with ha
    · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (hW0 a).le, Real.norm_of_nonneg hθ0]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have := hW a b₀
      rw [ha, hb₀K] at this
      exact this
    · simp
  have h2 := hM I K (projOn (Probe.cellSet cg K) *ᵥ g) (fun a ha => by
    simp [transferSquares_proj_apply, ha])
  have h3 : W b₀ * wNorm (4 / 3) c (projOn (Probe.cellSet cg K) *ᵥ g) ≤
      wNorm (4 / 3) c (projOn (Probe.cellSet cg K) *ᵥ fun a => (W a : ℂ) * g a) := by
    rw [← Real.norm_of_nonneg (hW0 b₀).le, ← Complex.norm_real,
      ← transferSquares_wp_smul (4 / 3) (by norm_num) c hc]
    refine transferSquares_wp_mono (4 / 3) (by norm_num) c hc _ _ fun a => ?_
    simp only [transferSquares_proj_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs with ha
    · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (hW0 a).le, Real.norm_of_nonneg (hW0 b₀).le]
      exact mul_le_mul_of_nonneg_right (hmin a ha) (norm_nonneg _)
    · simp
  have hPe : (1 + g') ^ j * rootFixed_P cg e I K = rootFixed_P cg (e - j) I K := by
    unfold rootFixed_P
    rw [← hg']
    have hpos : 0 < 1 + g' := by linarith
    rw [show e = (e - j) + j by omega, pow_add]
    field_simp
    rw [show e - j + j - j = e - j by omega]
  have hW4 := transferSquares_wp_nonneg (4 / 3) c hc (projOn (Probe.cellSet cg K) *ᵥ g)
  calc _ ≤ θ * wNorm 4 c (projOn (Probe.cellSet cg I) *ᵥ
        (M *ᵥ (projOn (Probe.cellSet cg K) *ᵥ g))) := h1
    _ ≤ θ * (L * rootFixed_P cg e I K * wNorm (4 / 3) c (projOn (Probe.cellSet cg K) *ᵥ g)) :=
        mul_le_mul_of_nonneg_left h2 hθ0
    _ = Λ * L * ((1 + g') ^ j * rootFixed_P cg e I K) *
          (W b₀ * wNorm (4 / 3) c (projOn (Probe.cellSet cg K) *ᵥ g)) := by rw [hθ]; ring
    _ ≤ Λ * L * ((1 + g') ^ j * rootFixed_P cg e I K) *
          wNorm (4 / 3) c (projOn (Probe.cellSet cg K) *ᵥ fun a => (W a : ℂ) * g a) :=
        mul_le_mul_of_nonneg_left h3 (by rw [hPe]; positivity)
    _ = _ := by rw [hPe]

/-- The weighted block Schur bound: under the hypotheses of `afterJump_wconj` with
`e − j ≥ 4`, `‖W M g‖⁴_{4,c} ≤ (16ΛL)⁴ ∑_K ‖1_K W g‖⁴_{4/3,c}`. -/
theorem afterJump_wblock (cg : CellGrid l) (c : Site l → ℝ) (hc : ∀ a, 0 < c a)
    (M : Matrix (Site l) (Site l) ℂ) (e j : ℕ) (hj : j ≤ e) (hs : 4 ≤ e - j) (L Λ : ℝ)
    (hL : 0 ≤ L) (hΛ : 0 ≤ Λ)
    (hM : ∀ I K (w : Site l → ℂ), (∀ a ∉ Probe.cellSet cg K, w a = 0) →
      wNorm 4 c (projOn (Probe.cellSet cg I) *ᵥ (M *ᵥ w)) ≤
        L * rootFixed_P cg e I K * wNorm (4 / 3) c w)
    (W : Site l → ℝ) (hW0 : ∀ a, 0 < W a)
    (hW : ∀ a b, W a ≤ Λ * (1 + (cellDist cg (cg.cell a) (cg.cell b) : ℝ)) ^ j * W b)
    (g : Site l → ℂ) :
    wNorm 4 c (fun a => (W a : ℂ) * (M *ᵥ g) a) ^ 4 ≤ (16 * (Λ * L)) ^ 4 *
      ∑ K, wNorm (4 / 3) c (projOn (Probe.cellSet cg K) *ᵥ fun a => (W a : ℂ) * g a) ^ 4 := by
  refine afterJump_block_sum cg c hc _ (e - j) hs (Λ * L) (mul_nonneg hΛ hL) _ fun I => ?_
  have e1 : (projOn (Probe.cellSet cg I) *ᵥ fun a => (W a : ℂ) * (M *ᵥ g) a) =
      ∑ K, projOn (Probe.cellSet cg I) *ᵥ
        fun a => (W a : ℂ) * (M *ᵥ (projOn (Probe.cellSet cg K) *ᵥ g)) a := by
    rw [← mulVec_sum]
    congr 1
    funext a
    rw [Finset.sum_apply, ← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_apply, ← mulVec_sum, rootFixed_cells_sum]
  rw [e1]
  refine (transferSquares_w4_sum c hc _ _).trans (Finset.sum_le_sum fun K _ => ?_)
  exact afterJump_wconj cg c hc M e j hj L Λ hL hΛ hM W hW0 hW I K g

end Cells

section Distances

open Anderson2D.Host

/-- `ρ_ab ≥ 0`. -/
theorem afterJump_rho_nonneg (d : RespData l) (a b : Site l) : 0 ≤ d.rho a b :=
  mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)

/-- `ρ_ab = ρ_ba`. -/
theorem afterJump_rho_comm (d : RespData l) (a b : Site l) : d.rho a b = d.rho b a := by
  unfold RespData.rho
  rw [transferSquares_torusDist_comm]

/-- `ρ_aa = 0`. -/
theorem afterJump_rho_self (d : RespData l) (a : Site l) : d.rho a a = 0 := by
  simp [RespData.rho, torusDist, cyclicDist]

/-- The triangle inequality `ρ_ac ≤ ρ_ab + ρ_bc`. -/
theorem afterJump_rho_tri (d : RespData l) (a b c : Site l) :
    d.rho a c ≤ d.rho a b + d.rho b c := by
  unfold RespData.rho
  have h := transferSquares_torusDist_triangle a b c
  have h' : (torusDist a c : ℝ) ≤ torusDist a b + torusDist b c := by exact_mod_cast h
  have := Real.sqrt_nonneg d.h
  nlinarith

/-- `1 + ρ_ac ≤ (1 + ρ_ab)(1 + ρ_bc)`. -/
theorem afterJump_rho_mul (d : RespData l) (a b c : Site l) :
    1 + d.rho a c ≤ (1 + d.rho a b) * (1 + d.rho b c) := by
  have := afterJump_rho_tri d a b c
  have := afterJump_rho_nonneg d a b
  have := afterJump_rho_nonneg d b c
  nlinarith

/-- On a grid of arcs in cyclic order comparable to `ℓ = h^{−1/2}`:
`1 + ρ_ab ≤ (1 + κ₊)(1 + dist_grid(I_a, I_b))`. -/
theorem afterJump_rho_grid (d : RespData l) (cg : CellGrid l) (hh : 0 < d.h)
    (hox : ∀ t : ZMod l, (cg.cx (t + 1)).val = (cg.cx t).val ∨
      (cg.cx (t + 1)).val = ((cg.cx t).val + 1) % cg.k₁)
    (hoy : ∀ t : ZMod l, (cg.cy (t + 1)).val = (cg.cy t).val ∨
      (cg.cy (t + 1)).val = ((cg.cy t).val + 1) % cg.k₂)
    {κm κp : ℝ} (hG : cg.Comparable κm κp (ellOf d)) (a b : Site l) :
    1 + d.rho a b ≤ (1 + κp) * (1 + (cellDist cg (cg.cell a) (cg.cell b) : ℝ)) := by
  have h1 := afterJump_cell_near cg hox hoy hG a b
  have hs : 0 < Real.sqrt d.h := Real.sqrt_pos.2 hh
  have he : ellOf d * Real.sqrt d.h = 1 := by
    rw [ellOf]
    field_simp
  have h2 : d.rho a b ≤ (1 + (cellDist cg (cg.cell a) (cg.cell b) : ℝ)) * κp := by
    unfold RespData.rho
    calc (torusDist a b : ℝ) * Real.sqrt d.h
        ≤ (1 + (cellDist cg (cg.cell a) (cg.cell b) : ℝ)) * (κp * ellOf d) * Real.sqrt d.h :=
          mul_le_mul_of_nonneg_right h1 hs.le
      _ = (1 + (cellDist cg (cg.cell a) (cg.cell b) : ℝ)) * κp * (ellOf d * Real.sqrt d.h) := by
          ring
      _ = _ := by rw [he, mul_one]
  have : (0 : ℝ) ≤ cellDist cg (cg.cell a) (cg.cell b) := Nat.cast_nonneg _
  nlinarith

/-- `ρ_U ≥ 0`. -/
theorem afterJump_rhoSet_nonneg (d : RespData l) (U : Finset (Site l)) (a : Site l) :
    0 ≤ Probe.rhoSet d U a := by
  unfold Probe.rhoSet
  split_ifs with hU
  · exact (Finset.le_inf'_iff hU _).2 fun b _ => afterJump_rho_nonneg d a b
  · exact le_rfl

/-- `ρ_U(a) ≤ ρ_ab` for `b ∈ U`. -/
theorem afterJump_rhoSet_le (d : RespData l) (U : Finset (Site l)) (a b : Site l)
    (hb : b ∈ U) : Probe.rhoSet d U a ≤ d.rho a b := by
  unfold Probe.rhoSet
  have hU : U.Nonempty := ⟨b, hb⟩
  simp only [hU, ↓reduceDIte]
  exact Finset.inf'_le _ hb

/-- `ρ_U(b) = 0` for `b ∈ U`. -/
theorem afterJump_rhoSet_mem (d : RespData l) (U : Finset (Site l)) (b : Site l)
    (hb : b ∈ U) : Probe.rhoSet d U b = 0 :=
  le_antisymm ((afterJump_rhoSet_le d U b b hb).trans (afterJump_rho_self d b).le)
    (afterJump_rhoSet_nonneg d U b)

/-- `1 + ρ_U(a) ≤ (1 + ρ_ab)(1 + ρ_U(b))`. -/
theorem afterJump_rhoSet_mul (d : RespData l) (U : Finset (Site l)) (a b : Site l) :
    1 + Probe.rhoSet d U a ≤ (1 + d.rho a b) * (1 + Probe.rhoSet d U b) := by
  have h0 := afterJump_rho_nonneg d a b
  have h1 := afterJump_rhoSet_nonneg d U b
  rcases U.eq_empty_or_nonempty with hU | hU
  · have : Probe.rhoSet d U a = 0 := by
      unfold Probe.rhoSet
      simp [hU]
    rw [this]
    nlinarith
  obtain ⟨u, hu, hmin⟩ := Finset.exists_min_image U (d.rho b) hU
  have e : Probe.rhoSet d U b = d.rho b u := by
    refine le_antisymm (afterJump_rhoSet_le d U b u hu) ?_
    unfold Probe.rhoSet
    simp only [hU, ↓reduceDIte]
    exact (Finset.le_inf'_iff hU _).2 hmin
  have h2 := afterJump_rhoSet_le d U a u hu
  have h3 := afterJump_rho_tri d a b u
  rw [e] at h1 ⊢
  nlinarith

end Distances

section Measure

/-- `c_b D_ab² = 𝔪β|G_ab|⁴/y_a²` (5.9). -/
theorem afterJump_mD (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (a b : Site l) : d.mass b * d.D a b ^ 2 = d.m * d.β * ‖d.G a b‖ ^ 4 / d.y a ^ 2 := by
  have hya := hy a
  have hyb := hy b
  have hC : ‖d.C a b‖ ^ 2 = d.β ^ 2 * d.y a * d.y b * ‖d.G a b‖ ^ 2 := by
    simp only [RespData.C, of_apply, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg hβ.le]
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hya.le, Real.sq_sqrt hyb.le]
    ring
  unfold RespData.D RespData.mass RespData.h
  rw [hC]
  field_simp

/-- `‖w · RGe_a‖⁴_{4,c} = 𝔪β ∑_b w_b⁴|G_ba|⁴`. -/
theorem afterJump_col4 (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (G : Matrix (Site l) (Site l) ℂ) (w : Site l → ℝ) (a : Site l) :
    wNorm 4 d.mass (fun b => (w b : ℂ) * ((Rmat d * G) *ᵥ Pi.single a 1) b) ^ 4 =
      d.m * d.β * ∑ b, w b ^ 4 * ‖G b a‖ ^ 4 := by
  have hc : ∀ a, 0 < d.mass a := fun a => by
    have := hy a
    have : 0 < d.h := div_pos hβ hm
    unfold RespData.mass
    positivity
  rw [transferSquares_w4_pow d.mass hc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← mulVec_mulVec, mulVec_single_one]
  simp only [Rmat, mulVec_diagonal, Matrix.col_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hyb := hy b
  have hs : Real.sqrt (d.β * d.y b) ^ 4 = (d.β * d.y b) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by positivity)]
  rw [mul_pow, mul_pow, hs, Real.norm_eq_abs, pow_abs, abs_of_nonneg (by positivity)]
  unfold RespData.mass RespData.h
  field_simp

/-- The measure change of (10.11): for data `d#` with the same `𝔪, β` as `d`, a weighted
`4/3, c → 4, c` bound of `A = RG^#R` (old `R`, old `c`) is the same bound for
`C^# = β[√y^#]G^#[√y^#]` in `4/3, c^# → 4, c^#`. -/
theorem afterJump_transfer (d ds : RespData l) (hmm : ds.m = d.m) (hββ : ds.β = d.β)
    (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a) (hys : ∀ a, 0 < ds.y a)
    (U : Finset (Site l)) (wt : Site l → ℝ) (K : ℝ)
    (h : ∀ v : Site l → ℂ, (∀ a ∉ U, v a = 0) →
      wNorm 4 d.mass (fun a => (wt a : ℂ) * ((Rmat d * ds.G * Rmat d) *ᵥ v) a) ≤
        K * wNorm (4 / 3) d.mass v) :
    WeightedOpLe ds U wt ds.C K := by
  intro v hv
  have hh : 0 < d.h := div_pos hβ hm
  have hhs : ds.h = d.h := by simp only [RespData.h, hmm, hββ]
  have hc : ∀ a, 0 < d.mass a := fun a => by
    have := hy a
    unfold RespData.mass
    positivity
  have hcs : ∀ a, 0 < ds.mass a := fun a => by
    have := hys a
    unfold RespData.mass
    rw [hhs]
    positivity
  set lam : Site l → ℝ := fun a => Real.sqrt (ds.y a / d.y a) with hlam
  have hlam0 : ∀ a, 0 < lam a := fun a => Real.sqrt_pos.2 (div_pos (hys a) (hy a))
  set v' : Site l → ℂ := fun a => (lam a : ℂ) * v a with hv'
  have hv'U : ∀ a ∉ U, v' a = 0 := fun a ha => by simp [hv', hv a ha]
  have hsq : ∀ a, lam a * Real.sqrt (d.β * d.y a) = Real.sqrt (d.β * ds.y a) := fun a => by
    rw [hlam, ← Real.sqrt_mul (div_pos (hys a) (hy a)).le]
    congr 1
    have := hy a
    field_simp
  have hCe : ∀ a b, ds.C a b = ((Real.sqrt (d.β * ds.y a) : ℝ) : ℂ) * ds.G a b *
      ((Real.sqrt (d.β * ds.y b) : ℝ) : ℂ) := fun a b => by
    simp only [RespData.C, of_apply, hββ]
    rw [Real.sqrt_mul hβ.le, Real.sqrt_mul hβ.le]
    have : ((Real.sqrt d.β : ℝ) : ℂ) * ((Real.sqrt d.β : ℝ) : ℂ) = (d.β : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
    push_cast
    linear_combination (-(((Real.sqrt (ds.y a) : ℝ) : ℂ) * ds.G a b *
      ((Real.sqrt (ds.y b) : ℝ) : ℂ))) * this
  have hpt : ∀ a, (ds.C *ᵥ v) a = (lam a : ℂ) * ((Rmat d * ds.G * Rmat d) *ᵥ v') a := fun a => by
    simp only [mulVec, dotProduct, rootCorrect_RXR, hCe, hv', Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← hsq a, ← hsq b]
    push_cast
    ring
  have hL : wNorm 4 ds.mass (fun a => (wt a : ℂ) * (ds.C *ᵥ v) a) =
      wNorm 4 d.mass (fun a => (wt a : ℂ) * ((Rmat d * ds.G * Rmat d) *ᵥ v') a) := by
    have h4 : wNorm 4 ds.mass (fun a => (wt a : ℂ) * (ds.C *ᵥ v) a) ^ 4 =
        wNorm 4 d.mass (fun a => (wt a : ℂ) * ((Rmat d * ds.G * Rmat d) *ᵥ v') a) ^ 4 := by
      rw [transferSquares_w4_pow ds.mass hcs, transferSquares_w4_pow d.mass hc]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hpt a]
      have hya := hy a
      have hysa := hys a
      have hl4 : lam a ^ 4 = (ds.y a / d.y a) ^ 2 := by
        rw [hlam, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by positivity)]
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hlam0 a).le]
      rw [mul_pow, mul_pow, hl4]
      unfold RespData.mass
      rw [hhs]
      field_simp
    exact (pow_left_inj₀ (transferSquares_w4_nonneg ds.mass hcs _)
      (transferSquares_w4_nonneg d.mass hc _) (by norm_num)).1 h4
  have hR : wNorm (4 / 3) d.mass v' = wNorm (4 / 3) ds.mass v := by
    unfold wNorm
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    have hya := hy a
    have hysa := hys a
    simp only [hv', norm_mul, Complex.norm_real, Real.norm_of_nonneg (hlam0 a).le]
    rw [Real.mul_rpow (hlam0 a).le (norm_nonneg _), ← mul_assoc]
    congr 1
    have e1 : lam a ^ (4 / 3 : ℝ) = ((ds.y a / d.y a) ^ 2) ^ (1 - (4 / 3 : ℝ) / 2) := by
      simp only [hlam]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity)]
      norm_num
    rw [e1, ← Real.mul_rpow (hc a).le (by positivity)]
    congr 1
    unfold RespData.mass
    rw [hhs]
    field_simp
  rw [hL, ← hR]
  exact h v' hv'U

/-- A weighted bound for a symmetric `C` is the same bound for `C*`. -/
theorem afterJump_adj (ds : RespData l) (hS : ds.Cᵀ = ds.C) (U : Finset (Site l))
    (wt : Site l → ℝ) (K : ℝ) (h : WeightedOpLe ds U wt ds.C K) :
    WeightedOpLe ds U wt ds.Cᴴ K := by
  intro v hv
  set v' : Site l → ℂ := fun a => star (v a) with hv'
  have h1 := h v' fun a ha => by simp [hv', hv a ha]
  have e1 : wNorm 4 ds.mass (fun a => (wt a : ℂ) * (ds.Cᴴ *ᵥ v) a) =
      wNorm 4 ds.mass (fun a => (wt a : ℂ) * (ds.C *ᵥ v') a) := by
    refine transferSquares_w4_congr _ _ _ fun a => ?_
    have e : (ds.Cᴴ *ᵥ v) a = star ((ds.C *ᵥ v') a) := by
      simp only [mulVec, dotProduct, conjTranspose_apply, star_sum, star_mul', hv', star_star]
      refine Finset.sum_congr rfl fun b _ => ?_
      have : ds.C b a = ds.C a b := by
        conv_lhs => rw [← hS]
        rfl
      rw [this, mul_comm]
    rw [e, norm_mul, norm_mul, norm_star]
  have e2 : wNorm (4 / 3) ds.mass v' = wNorm (4 / 3) ds.mass v :=
    transferSquares_wp_congr _ _ _ _ fun a => by simp [hv']
  rw [e1, ← e2]
  exact h1

/-- (10.11), first line, from (eq-B20-20-774): for symmetric `G^#`, if the weighted column
satisfies `‖(1 + ρ_{·a})^n RG^#e_a‖_{4,c} ≤ B√(2y^#_a)`, then the row `a` of `J^#_{2n}` is at most
`4B⁴`. -/
theorem afterJump_Jrow (d ds : RespData l) (hmm : ds.m = d.m) (hββ : ds.β = d.β)
    (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a) (hys : ∀ a, 0 < ds.y a)
    (hGs : ds.Gᵀ = ds.G) (n : ℕ) (a : Site l) (B : ℝ)
    (hcol : wNorm 4 d.mass (fun b => (((1 + d.rho b a) ^ n : ℝ) : ℂ) *
      ((Rmat d * ds.G) *ᵥ Pi.single a 1) b) ≤ B * Real.sqrt (2 * ds.y a)) :
    ∑ b, ds.mass b * ds.rho a b ^ (2 * (2 * n)) * ds.D a b ^ 2 ≤ 4 * B ^ 4 := by
  have hh : 0 < d.h := div_pos hβ hm
  have hc : ∀ a, 0 < d.mass a := fun a => by
    have := hy a
    unfold RespData.mass
    positivity
  have hrho : ∀ b, ds.rho a b = d.rho b a := fun b => by
    rw [afterJump_rho_comm]
    simp only [RespData.rho, RespData.h, hmm, hββ]
  have hya := hys a
  have e1 : ∑ b, ds.mass b * ds.rho a b ^ (2 * (2 * n)) * ds.D a b ^ 2 =
      (d.m * d.β * ∑ b, (d.rho b a ^ n) ^ 4 * ‖ds.G b a‖ ^ 4) / ds.y a ^ 2 := by
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h1 := afterJump_mD ds (by rw [hmm]; exact hm) (by rw [hββ]; exact hβ) hys a b
    have h2 : ds.G b a = ds.G a b := by
      conv_lhs => rw [← hGs]
      rfl
    rw [hrho, h2, hmm, hββ] at *
    rw [show ds.mass b * d.rho b a ^ (2 * (2 * n)) * ds.D a b ^ 2 =
      d.rho b a ^ (2 * (2 * n)) * (ds.mass b * ds.D a b ^ 2) by ring, h1, ← pow_mul]
    ring_nf
  have e2 := afterJump_col4 d hm hβ hy ds.G (fun b => d.rho b a ^ n) a
  have hmono : wNorm 4 d.mass (fun b => ((d.rho b a ^ n : ℝ) : ℂ) *
      ((Rmat d * ds.G) *ᵥ Pi.single a 1) b) ≤ B * Real.sqrt (2 * ds.y a) := by
    refine le_trans (transferSquares_w4_mono d.mass hc _ _ fun b => ?_) hcol
    simp only [norm_mul, Complex.norm_real]
    have h0 := afterJump_rho_nonneg d b a
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 (by linarith) n) (norm_nonneg _)
  have h4 := pow_le_pow_left₀ (transferSquares_w4_nonneg d.mass hc _) hmono 4
  rw [e2] at h4
  have hs4 : Real.sqrt (2 * ds.y a) ^ 4 = 4 * ds.y a ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by positivity)]
    ring
  rw [mul_pow, hs4] at h4
  rw [e1, div_le_iff₀ (by positivity)]
  linarith

end Measure

section Resolvent

open Anderson2D.Host

/-- (10.21): the weighted column of the restored resolvent. If `z_x = z^b_x + C^bF_dz_x`,
`‖1_I C^b 1_K‖_{4/3,c→4,c} ≤ L p_e(I,K)`, `‖d‖_loc ≤ r`, the weight satisfies
`W_a ≤ Λ(1 + dist_grid)^j W_b` and `16ΛLr ≤ 1/2`, then `‖Wz_x‖_{4,c} ≤ 2‖Wz^b_x‖_{4,c}`. -/
theorem afterJump_col (d : RespData l) (cg : CellGrid l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hy : ∀ a, 0 < d.y a) (Gb : Matrix (Site l) (Site l) ℂ) (hGb : IsUnit Gb.det) (e j : ℕ)
    (hj : j ≤ e) (hs : 4 ≤ e - j) (L Λ r : ℝ) (hL : 0 ≤ L) (hΛ : 0 ≤ Λ) (hr : 0 ≤ r)
    (hCb : ∀ I K (w : Site l → ℂ), (∀ a ∉ Probe.cellSet cg K, w a = 0) →
      wNorm 4 d.mass (projOn (Probe.cellSet cg I) *ᵥ ((Rmat d * Gb * Rmat d) *ᵥ w)) ≤
        L * rootFixed_P cg e I K * wNorm (4 / 3) d.mass w)
    (dd : Site l → ℂ) (hdd : LocLe cg dd r) (hP : IsUnit (rootFixed_Pd d Gb dd).det)
    (W : Site l → ℝ) (hW0 : ∀ a, 0 < W a)
    (hW : ∀ a b, W a ≤ Λ * (1 + (cellDist cg (cg.cell a) (cg.cell b) : ℝ)) ^ j * W b)
    (hsmall : 16 * (Λ * L) * r ≤ 1 / 2) (x : Site l) :
    wNorm 4 d.mass (fun a => (W a : ℂ) * ((Rmat d * gField d Gb dd) *ᵥ Pi.single x 1) a) ≤
      2 * wNorm 4 d.mass (fun a => (W a : ℂ) * ((Rmat d * Gb) *ᵥ Pi.single x 1) a) := by
  have hh : 0 < d.h := div_pos hβ hm
  have hc : ∀ a, 0 < d.mass a := fun a => by
    have := hy a
    unfold RespData.mass
    positivity
  set z := (Rmat d * gField d Gb dd) *ᵥ Pi.single x 1 with hz
  set zb := (Rmat d * Gb) *ᵥ Pi.single x 1 with hzb
  set g : Site l → ℂ := fun a => dd a * z a / ((Real.sqrt (d.mass a) : ℝ) : ℂ) with hg
  have hcol := rootFixed_col_eq d hm hβ hy Gb hGb dd hP (Pi.single x 1)
  rw [← hz, ← hzb] at hcol
  set u : Site l → ℂ := fun a => (W a : ℂ) * z a with hu
  have hsplit : u = (fun a => (W a : ℂ) * zb a) +
      fun a => (W a : ℂ) * ((Rmat d * Gb * Rmat d) *ᵥ g) a := by
    funext a
    simp only [hu, Pi.add_apply]
    rw [hcol]
    simp only [Pi.add_apply, hg]
    ring
  have hblk := afterJump_wblock cg d.mass hc (Rmat d * Gb * Rmat d) e j hj hs L Λ hL hΛ hCb W hW0
    hW g
  have hWg : (fun a => (W a : ℂ) * g a) = fun a => dd a * u a / ((Real.sqrt (d.mass a) : ℝ) : ℂ)
      := by
    funext a
    simp only [hg, hu]
    ring
  rw [hWg] at hblk
  have hcell : ∀ K, wNorm (4 / 3) d.mass (projOn (Probe.cellSet cg K) *ᵥ
      fun a => dd a * u a / ((Real.sqrt (d.mass a) : ℝ) : ℂ)) ^ 4 ≤
      r ^ 4 * wNorm 4 d.mass (projOn (Probe.cellSet cg K) *ᵥ u) ^ 4 := fun K => by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (transferSquares_wp_nonneg _ _ hc _)
      (rootFixed_mul_cell cg d.mass hc dd u r hr hdd K) 4
  have hsum : ∑ K, wNorm (4 / 3) d.mass (projOn (Probe.cellSet cg K) *ᵥ
      fun a => dd a * u a / ((Real.sqrt (d.mass a) : ℝ) : ℂ)) ^ 4 ≤
      r ^ 4 * wNorm 4 d.mass u ^ 4 := by
    rw [afterJump_w4_cells cg d.mass hc u, Finset.mul_sum]
    exact Finset.sum_le_sum fun K _ => hcell K
  have hN : wNorm 4 d.mass (fun a => (W a : ℂ) * ((Rmat d * Gb * Rmat d) *ᵥ g) a) ≤
      16 * (Λ * L) * r * wNorm 4 d.mass u := by
    have h4 := hblk.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
    rw [show (16 * (Λ * L)) ^ 4 * (r ^ 4 * wNorm 4 d.mass u ^ 4) =
      (16 * (Λ * L) * r * wNorm 4 d.mass u) ^ 4 by ring] at h4
    exact (pow_le_pow_iff_left₀ (transferSquares_w4_nonneg _ hc _)
      (by have := transferSquares_w4_nonneg _ hc u; positivity) (by norm_num)).1 h4
  have hu0 := transferSquares_w4_nonneg d.mass hc u
  have h1 : wNorm 4 d.mass u ≤ wNorm 4 d.mass (fun a => (W a : ℂ) * zb a) +
      16 * (Λ * L) * r * wNorm 4 d.mass u := by
    conv_lhs => rw [hsplit]
    exact (transferSquares_w4_add _ hc _ _).trans (add_le_add le_rfl hN)
  have h2 : 16 * (Λ * L) * r * wNorm 4 d.mass u ≤ 1 / 2 * wNorm 4 d.mass u :=
    mul_le_mul_of_nonneg_right hsmall hu0
  change wNorm 4 d.mass u ≤ _
  linarith

/-- (10.11), second line, in the measure `c` of `d`: under (10.18) with `L r 2^e·32 ≤ 1/2`, a weight
with `W_a ≤ Λ(1 + dist_grid)^k W_b`, `W = 1` on `U` and `e − k ≥ 4`, the restored
`A = RG^#R` satisfies `‖W A v‖_{4,c} ≤ 32ΛL‖v‖_{4/3,c}` for `v` supported in `U`. -/
theorem afterJump_wA (d : RespData l) (cg : CellGrid l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hy : ∀ a, 0 < d.y a) (Gb : Matrix (Site l) (Site l) ℂ) (hGb : IsUnit Gb.det) (e k : ℕ)
    (hk : k ≤ e) (hs : 4 ≤ e - k) (he : 4 ≤ e) (L Λ r : ℝ) (hL : 0 ≤ L) (hΛ : 0 ≤ Λ)
    (hr : 0 ≤ r)
    (hCb : ∀ I K (w : Site l → ℂ), (∀ a ∉ Probe.cellSet cg K, w a = 0) →
      wNorm 4 d.mass (projOn (Probe.cellSet cg I) *ᵥ ((Rmat d * Gb * Rmat d) *ᵥ w)) ≤
        L * rootFixed_P cg e I K * wNorm (4 / 3) d.mass w)
    (dd : Site l → ℂ) (hdd : LocLe cg dd r) (hsmall : L * r * (2 ^ e * 32) ≤ 1 / 2)
    (hP : IsUnit (rootFixed_Pd d Gb dd).det) (U : Finset (Site l)) (W : Site l → ℝ)
    (hW0 : ∀ a, 0 < W a)
    (hW : ∀ a b, W a ≤ Λ * (1 + (cellDist cg (cg.cell a) (cg.cell b) : ℝ)) ^ k * W b)
    (hW1 : ∀ a ∈ U, W a = 1) (v : Site l → ℂ) (hv : ∀ a ∉ U, v a = 0) :
    wNorm 4 d.mass (fun a => (W a : ℂ) * ((Rmat d * gField d Gb dd * Rmat d) *ᵥ v) a) ≤
      16 * (Λ * (2 * L)) * wNorm (4 / 3) d.mass v := by
  have hh : 0 < d.h := div_pos hβ hm
  have hc : ∀ a, 0 < d.mass a := fun a => by
    have := hy a
    unfold RespData.mass
    positivity
  have hblk := afterJump_wblock cg d.mass hc (Rmat d * gField d Gb dd * Rmat d) e k hk hs (2 * L)
    Λ (by positivity) hΛ (fun I K w hw =>
      rootFixed_A_mixed d cg hm hβ hy Gb hGb e he L r hL hr hCb dd hdd hsmall hP I K w hw)
    W hW0 hW v
  have hWv : (fun a => (W a : ℂ) * v a) = v := by
    funext a
    by_cases ha : a ∈ U
    · rw [hW1 a ha]
      simp
    · rw [hv a ha, mul_zero]
  rw [hWv] at hblk
  have h4 := hblk.trans (mul_le_mul_of_nonneg_left (afterJump_w43_cells cg d.mass hc v)
    (by positivity))
  rw [← mul_pow] at h4
  exact (pow_le_pow_iff_left₀ (transferSquares_w4_nonneg _ hc _)
    (by have := transferSquares_wp_nonneg (4 / 3) _ hc v; positivity) (by norm_num)).1 h4

/-- The near/far split of (10.12): a weight `≤ θ` where `ρ_U ≤ R₀` and `≤ Φ` everywhere, an
unweighted bound `‖Av‖_{4,c} ≤ A_k‖v‖_{4/3,c}` and entries `|A_ab| ≤ η` for `ρ_ab > R₀` give
`‖wt Av‖_{4,c} ≤ (θA_k + |Λ|²Φη/c_min²)‖v‖_{4/3,c}` for `v` supported in `U`. -/
theorem afterJump_split (d : RespData l) (c : Site l → ℝ) (hc : ∀ a, 0 < c a) (cm : ℝ)
    (hcm : 0 < cm) (hcm1 : cm ≤ 1) (hcl : ∀ a, cm ≤ c a) (A : Matrix (Site l) (Site l) ℂ)
    (U : Finset (Site l)) (wt : Site l → ℝ) (R₀ θ Φ η Ak : ℝ) (hθ : 0 ≤ θ) (hη : 0 ≤ η)
    (hwt0 : ∀ a, 0 ≤ wt a) (hnear : ∀ a, Probe.rhoSet d U a ≤ R₀ → wt a ≤ θ)
    (hwtΦ : ∀ a, wt a ≤ Φ) (hfar : ∀ a b, R₀ < d.rho a b → ‖A a b‖ ≤ η)
    (hA : ∀ v : Site l → ℂ, (∀ a ∉ U, v a = 0) → wNorm 4 c (A *ᵥ v) ≤ Ak * wNorm (4 / 3) c v)
    (v : Site l → ℂ) (hv : ∀ a ∉ U, v a = 0) :
    wNorm 4 c (fun a => (wt a : ℂ) * (A *ᵥ v) a) ≤
      (θ * Ak + (Fintype.card (Site l) : ℝ) ^ 2 * (Φ * η) / cm ^ 2) * wNorm (4 / 3) c v := by
  classical
  have hΦ : ∀ a, 0 ≤ Φ := fun a => (hwt0 a).trans (hwtΦ a)
  set near : Site l → Prop := fun a => Probe.rhoSet d U a ≤ R₀ with hnr
  set M : Matrix (Site l) (Site l) ℂ := of fun a b =>
    if near a then 0 else (wt a : ℂ) * A a b * (if b ∈ U then 1 else 0) with hM
  have hsplit : (fun a => (wt a : ℂ) * (A *ᵥ v) a) =
      (fun a => if near a then (wt a : ℂ) * (A *ᵥ v) a else 0) + M *ᵥ v := by
    funext a
    simp only [Pi.add_apply, hM, mulVec, dotProduct, of_apply]
    split_ifs with ha
    · simp
    · rw [zero_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : b ∈ U
      · simp only [hb, ite_true, mul_one]
        ring
      · simp [hb, hv b hb]
  rw [hsplit]
  refine (transferSquares_w4_add c hc _ _).trans ?_
  have h1 : wNorm 4 c (fun a => if near a then (wt a : ℂ) * (A *ᵥ v) a else 0) ≤
      θ * (Ak * wNorm (4 / 3) c v) := by
    calc _ ≤ wNorm 4 c ((θ : ℂ) • (A *ᵥ v)) := transferSquares_w4_mono c hc _ _ fun a => by
          simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hθ]
          split_ifs with ha
          · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hwt0 a)]
            exact mul_le_mul_of_nonneg_right (hnear a ha) (norm_nonneg _)
          · rw [norm_zero]
            positivity
      _ = θ * wNorm 4 c (A *ᵥ v) := by
          rw [transferSquares_w4_smul c hc, Complex.norm_real, Real.norm_of_nonneg hθ]
      _ ≤ θ * (Ak * wNorm (4 / 3) c v) := mul_le_mul_of_nonneg_left (hA v hv) hθ
  have hMe : ∀ a b, ‖M a b‖ ≤ Φ * η := fun a b => by
    simp only [hM, of_apply]
    split_ifs with ha hb
    · simp only [norm_zero]
      exact mul_nonneg (hΦ a) hη
    · simp only [mul_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hwt0 a)]
      have h3 : R₀ < d.rho a b := lt_of_lt_of_le (not_le.1 ha) (afterJump_rhoSet_le d U a b hb)
      exact mul_le_mul (hwtΦ a) (hfar a b h3) (norm_nonneg _) (hΦ a)
    · simp only [mul_zero, norm_zero]
      exact mul_nonneg (hΦ a) hη
  have h2 := rootFixed_crude_mixed c hc cm hcm hcm1 hcl M (Φ * η)
    (mul_nonneg (hΦ (Classical.arbitrary _)) hη) hMe v
  calc _ ≤ θ * (Ak * wNorm (4 / 3) c v) +
        (Fintype.card (Site l) : ℝ) ^ 2 * (Φ * η) / cm ^ 2 * wNorm (4 / 3) c v := add_le_add h1 h2
    _ = _ := by ring

/-- The row sums of `J_n` split at `ρ ≤ R₀`: if the order-0 rows are `≤ J₀` and the far terms
are `≤ η`, then `J_n ≤ R₀^{2n} J₀ + |Λ|η`. -/
theorem afterJump_Jsplit (ds : RespData l) (n : ℕ) (R₀ J0 η : ℝ) (hR₀ : 0 ≤ R₀)
    (hmass : ∀ a, 0 ≤ ds.mass a)
    (hJ0 : ∀ a, ∑ b, ds.mass b * ds.D a b ^ 2 ≤ J0)
    (hfar : ∀ a b, R₀ < ds.rho a b → ds.mass b * ds.rho a b ^ (2 * n) * ds.D a b ^ 2 ≤ η)
    (hη : 0 ≤ η) :
    ds.J n ≤ R₀ ^ (2 * n) * J0 + (Fintype.card (Site l) : ℝ) * η := by
  unfold RespData.J
  refine ciSup_le fun a => ?_
  have hterm : ∀ b, ds.mass b * ds.rho a b ^ (2 * n) * ds.D a b ^ 2 ≤
      R₀ ^ (2 * n) * (ds.mass b * ds.D a b ^ 2) + η := fun b => by
    have hρ0 := afterJump_rho_nonneg ds a b
    have hmD : 0 ≤ ds.mass b * ds.D a b ^ 2 := mul_nonneg (hmass b) (sq_nonneg _)
    by_cases hb : R₀ < ds.rho a b
    · have h1 := hfar a b hb
      have : 0 ≤ R₀ ^ (2 * n) * (ds.mass b * ds.D a b ^ 2) := by positivity
      linarith
    · have h1 : ds.rho a b ^ (2 * n) ≤ R₀ ^ (2 * n) :=
        pow_le_pow_left₀ hρ0 (not_lt.1 hb) _
      calc ds.mass b * ds.rho a b ^ (2 * n) * ds.D a b ^ 2
          = ds.rho a b ^ (2 * n) * (ds.mass b * ds.D a b ^ 2) := by ring
        _ ≤ R₀ ^ (2 * n) * (ds.mass b * ds.D a b ^ 2) := mul_le_mul_of_nonneg_right h1 hmD
        _ ≤ _ := le_add_of_nonneg_right hη
  calc ∑ b, ds.mass b * ds.rho a b ^ (2 * n) * ds.D a b ^ 2
      ≤ ∑ b, (R₀ ^ (2 * n) * (ds.mass b * ds.D a b ^ 2) + η) := Finset.sum_le_sum fun b _ => hterm b
    _ = R₀ ^ (2 * n) * (∑ b, ds.mass b * ds.D a b ^ 2) + (Fintype.card (Site l) : ℝ) * η := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp
    _ ≤ _ := by
        have := hJ0 a
        have : 0 ≤ R₀ ^ (2 * n) := by positivity
        nlinarith

/-- The Combes–Thomas bound (10.12) behind (eq-B20-20-776): for real symmetric `H`, `Δ` of range
and row sums `≤ K`, `β > 0` and `Im ν ≥ y₀ > 0` with `βy₀ ≤ 8K`, the resolvent satisfies
`|G_us| e^{σ dist(u,s)} ≤ 2/(βy₀)` with `σ = βy₀/(8K²)`. -/
theorem afterJump_decay {H Δ : Matrix (Site l) (Site l) ℂ} {E β y₀ K : ℝ} {ν : Site l → ℂ}
    (hH : RealSym H) (hΔ : RealSym Δ) (hβ : 0 < β) (hy₀ : 0 < y₀) (hν : ∀ x, y₀ ≤ (ν x).im)
    (hK : 0 < K) (hβy : β * y₀ ≤ 8 * K) (hHr : HopRange H K) (hΔh : HopRange Δ K)
    (u s : Site l) :
    ‖(fieldPencil (H + Δ) E β ν)⁻¹ u s‖ *
        Real.exp (β * y₀ / (8 * K ^ 2) * (torusDist u s : ℝ)) ≤ 2 / (β * y₀) := by
  have hHΔ := transferSquares_rs_add hH hΔ
  obtain ⟨hdet, hinv⟩ := pencil_inv_le (E := E) hHΔ hβ hy₀ hν
  set σ : ℝ := β * y₀ / (8 * K ^ 2) with hσ
  have hσ0 : 0 ≤ σ := by positivity
  have hσK : σ * K ≤ 1 := by
    rw [hσ, div_mul_eq_mul_div, div_le_one (by positivity)]
    nlinarith
  have hct := transferSquares_ct_pencil E β ν hH hΔ hσ0 hσK hHr hΔh u
  have hq : 4 * σ * K ^ 2 = β * y₀ / 2 := by
    rw [hσ]
    field_simp
    ring
  rw [hq] at hct
  have h := transferSquares_ct (fieldPencil (H + Δ) E β ν) hdet (by positivity)
    hinv (fun a => Real.exp (σ * torusDist u a))
    (fun a => Real.exp_pos _) hct u s
  have e : Real.exp (σ * (torusDist u s : ℝ)) / Real.exp (σ * (torusDist u u : ℝ)) =
      Real.exp (σ * (torusDist u s : ℝ)) := by
    simp [torusDist, cyclicDist]
  rw [e] at h
  exact h

end Resolvent

section Assembly

open Anderson2D.Host

/-- The column of the entire restored sum at order `j ≤ k`: from the patch column
`‖(1 + ρ_{·x})^j RG^{(x)}e_x‖_{4,c} ≤ D_j√Im G^{(x)}_xx` and `|G^b − G^{(x)}| ≤ ε` on the rows of
the cell of `x`, `‖(1 + ρ_{·x})^j RG^be_x‖_{4,c} ≤ (√2 D_j + 1/4)√Im G^b_xx` once
`2^k ε Ω^{k+25} ≤ 1/8` at the scales of §10.2.1. -/
theorem afterJump_colb (d : RespData l) (cg : CellGrid l) (hc : ∀ a, 0 < d.mass a)
    (Gb : Matrix (Site l) (Site l) ℂ) (Gp : Site l → Matrix (Site l) (Site l) ℂ)
    (hGs : Gbᵀ = Gb) (hGps : ∀ x, (Gp x)ᵀ = Gp x) (k : ℕ) (D : ℕ → ℝ) (hD0 : ∀ j, 0 ≤ D j)
    (Ω ε yl : ℝ) (hΩ1 : 1 ≤ Ω) (hε0 : 0 ≤ ε)
    (hcard : (Fintype.card (Site l) : ℝ) ≤ Ω ^ 2) (hcl : ∀ a, 1 / Ω ^ 5 ≤ d.mass a)
    (hRy : ∀ a, d.β * d.y a ≤ Ω) (hρΩ : ∀ a b, d.rho a b ≤ Ω)
    (hrest : ∀ x u, cg.cell u = cg.cell x → ∀ v, ‖Gb u v - Gp x u v‖ ≤ ε)
    (hvi : ∀ x, yl ≤ (Gb x x).im) (hylL : 1 / (2 * Ω) ≤ yl) (hyl1 : yl ≤ 1) (hεyl : ε ≤ yl)
    (hε2k : ε * Ω ^ (k + 25) * 2 ^ k ≤ 1 / 8)
    (hpcol : ∀ x, ∀ j ≤ k, wNorm 4 d.mass (fun a => (((1 + d.rho a x) ^ j : ℝ) : ℂ) *
      ((Rmat d * Gp x) *ᵥ Pi.single x 1) a) ≤ D j * Real.sqrt (Gp x x x).im)
    (x : Site l) (j : ℕ) (hj : j ≤ k) :
    wNorm 4 d.mass (fun a => (((1 + d.rho a x) ^ j : ℝ) : ℂ) *
      ((Rmat d * Gb) *ᵥ Pi.single x 1) a) ≤ (Real.sqrt 2 * D j + 1 / 4) *
        Real.sqrt (Gb x x).im := by
  have hΩ0 : 0 < Ω := by linarith
  have hcm0 : 0 < 1 / Ω ^ 5 := by positivity
  have hcm1 : 1 / Ω ^ 5 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ hΩ1
  have hyl0 : 0 < yl := lt_of_lt_of_le (by positivity) hylL
  set zp := (Rmat d * Gp x) *ᵥ Pi.single x 1 with hzp
  set rr := (Rmat d * (Gb - Gp x)) *ᵥ Pi.single x 1 with hrr
  have e0 : (Rmat d * Gb) *ᵥ Pi.single x 1 = zp + rr := by
    rw [hzp, hrr, ← add_mulVec, Matrix.mul_sub, add_sub_cancel]
  have hsplit : (fun a => (((1 + d.rho a x) ^ j : ℝ) : ℂ) * ((Rmat d * Gb) *ᵥ Pi.single x 1) a) =
      (fun a => (((1 + d.rho a x) ^ j : ℝ) : ℂ) * zp a) +
        fun a => (((1 + d.rho a x) ^ j : ℝ) : ℂ) * rr a := by
    funext a
    rw [e0]
    simp only [Pi.add_apply]
    ring
  rw [hsplit]
  refine (transferSquares_w4_add d.mass hc _ _).trans ?_
  have hGpx : (Gp x x x).im ≤ 2 * (Gb x x).im := by
    have h1 := hrest x x rfl x
    have h2 : (Gp x x x).im - (Gb x x).im ≤ ε := by
      have := Complex.abs_im_le_norm (Gb x x - Gp x x x)
      rw [Complex.sub_im] at this
      have h3 := neg_abs_le ((Gb x x).im - (Gp x x x).im)
      linarith
    linarith [hvi x]
  have hmain : wNorm 4 d.mass (fun a => (((1 + d.rho a x) ^ j : ℝ) : ℂ) * zp a) ≤
      Real.sqrt 2 * D j * Real.sqrt (Gb x x).im := by
    refine (hpcol x j hj).trans ?_
    have h1 : Real.sqrt (Gp x x x).im ≤ Real.sqrt 2 * Real.sqrt (Gb x x).im := by
      rw [← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt hGpx
    calc D j * Real.sqrt (Gp x x x).im ≤ D j * (Real.sqrt 2 * Real.sqrt (Gb x x).im) :=
          mul_le_mul_of_nonneg_left h1 (hD0 j)
      _ = _ := by ring
  have hrem : wNorm 4 d.mass (fun a => (((1 + d.rho a x) ^ j : ℝ) : ℂ) * rr a) ≤
      1 / 4 * Real.sqrt (Gb x x).im := by
    have hent : ∀ a, ‖(((1 + d.rho a x) ^ j : ℝ) : ℂ) * rr a‖ ≤ 2 ^ k * Ω ^ (k + 1) * ε :=
      fun a => by
      have hρ0 := afterJump_rho_nonneg d a x
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hw : (1 + d.rho a x) ^ j ≤ 2 ^ k * Ω ^ k := by
        have h1 : 1 + d.rho a x ≤ 2 * Ω := by linarith [hρΩ a x]
        calc (1 + d.rho a x) ^ j ≤ (2 * Ω) ^ j := pow_le_pow_left₀ (by positivity) h1 j
          _ ≤ (2 * Ω) ^ k := pow_le_pow_right₀ (by linarith) hj
          _ = 2 ^ k * Ω ^ k := mul_pow _ _ _
      have hra : ‖rr a‖ ≤ Ω * ε := by
        rw [hrr, ← mulVec_mulVec, mulVec_single_one]
        simp only [Rmat, mulVec_diagonal, Matrix.col_apply, Matrix.sub_apply, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        have h1 : ‖Gb a x - Gp x a x‖ ≤ ε := by
          have e1 : Gb a x = Gb x a := by
            conv_lhs => rw [← hGs]
            rfl
          have e2 : Gp x a x = Gp x x a := by
            conv_lhs => rw [← hGps x]
            rfl
          rw [e1, e2]
          exact hrest x x rfl a
        have h2 : Real.sqrt (d.β * d.y a) ≤ Ω := by
          calc Real.sqrt (d.β * d.y a) ≤ Real.sqrt Ω := Real.sqrt_le_sqrt (hRy a)
            _ ≤ Ω := by
              rw [Real.sqrt_le_left hΩ0.le]
              nlinarith
        exact mul_le_mul h2 h1 (norm_nonneg _) hΩ0.le
      calc (1 + d.rho a x) ^ j * ‖rr a‖ ≤ (2 ^ k * Ω ^ k) * (Ω * ε) :=
            mul_le_mul hw hra (norm_nonneg _) (by positivity)
        _ = 2 ^ k * Ω ^ (k + 1) * ε := by ring
    refine (rootCorrect_w4_crude d.mass hc hcm0 hcm1 hcl (by positivity) _ hent).trans ?_
    have hsq : 1 / (2 * Ω) ≤ Real.sqrt (Gb x x).im := by
      have h1 : yl ≤ Real.sqrt yl := by
        rw [Real.le_sqrt hyl0.le hyl0.le]
        nlinarith
      exact hylL.trans (h1.trans (Real.sqrt_le_sqrt (hvi x)))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hsq (by norm_num))
    have e1 : (Fintype.card (Site l) : ℝ) * (2 ^ k * Ω ^ (k + 1) * ε) / (1 / Ω ^ 5) =
        (Fintype.card (Site l) : ℝ) * (2 ^ k * Ω ^ (k + 1) * ε) * Ω ^ 5 := by
      field_simp
    rw [e1]
    have h3 : ε * Ω ^ (k + 9) * 2 ^ k ≤ 1 / 8 := by
      refine le_trans ?_ hε2k
      have h5 := pow_le_pow_right₀ hΩ1 (by omega : k + 9 ≤ k + 25)
      have h6 : 0 ≤ ε * 2 ^ k := by positivity
      calc ε * Ω ^ (k + 9) * 2 ^ k = ε * 2 ^ k * Ω ^ (k + 9) := by ring
        _ ≤ ε * 2 ^ k * Ω ^ (k + 25) := mul_le_mul_of_nonneg_left h5 h6
        _ = _ := by ring
    have h4 : (Fintype.card (Site l) : ℝ) * (2 ^ k * Ω ^ (k + 1) * ε) * Ω ^ 5 ≤
        Ω ^ 2 * (2 ^ k * Ω ^ (k + 1) * ε) * Ω ^ 5 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard (by positivity))
        (by positivity)
    refine h4.trans ?_
    rw [show 1 / 4 * (1 / (2 * Ω)) = 1 / (8 * Ω) by field_simp; ring, le_div_iff₀ (by positivity)]
    calc Ω ^ 2 * (2 ^ k * Ω ^ (k + 1) * ε) * Ω ^ 5 * (8 * Ω) =
        8 * (ε * Ω ^ (k + 9) * 2 ^ k) := by ring
      _ ≤ 8 * (1 / 8) := by linarith
      _ = 1 := by norm_num
  calc _ ≤ Real.sqrt 2 * D j * Real.sqrt (Gb x x).im + 1 / 4 * Real.sqrt (Gb x x).im :=
        add_le_add hmain hrem
    _ = _ := by ring

/-- The weight `W_b = (1 + ρ_bx)^j` satisfies `W_b ≤ (1 + κ₊)^j(1 + dist_grid)^j W_c` on a grid of
arcs in cyclic order comparable to `ℓ = h^{−1/2}`. -/
theorem afterJump_wcol (d : RespData l) (cg : CellGrid l) (hh : 0 < d.h)
    (hox : ∀ t : ZMod l, (cg.cx (t + 1)).val = (cg.cx t).val ∨
      (cg.cx (t + 1)).val = ((cg.cx t).val + 1) % cg.k₁)
    (hoy : ∀ t : ZMod l, (cg.cy (t + 1)).val = (cg.cy t).val ∨
      (cg.cy (t + 1)).val = ((cg.cy t).val + 1) % cg.k₂)
    {κm κp : ℝ} (hG : cg.Comparable κm κp (ellOf d)) (x : Site l) (j : ℕ)
    (b c : Site l) :
    (1 + d.rho b x) ^ j ≤ (1 + κp) ^ j *
      (1 + (cellDist cg (cg.cell b) (cg.cell c) : ℝ)) ^ j * (1 + d.rho c x) ^ j := by
  have h1 := afterJump_rho_mul d b c x
  have h2 := afterJump_rho_grid d cg hh hox hoy hG b c
  have h3 := afterJump_rho_nonneg d b x
  have h4 := afterJump_rho_nonneg d c x
  have h5 : 1 + d.rho b x ≤ (1 + κp) * (1 + (cellDist cg (cg.cell b) (cg.cell c) : ℝ)) *
      (1 + d.rho c x) := h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  rw [← mul_pow, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) h5 j

/-- The weight `W_b = (1 + ρ_U(b))^k` satisfies `W_b ≤ (1 + κ₊)^k(1 + dist_grid)^k W_c`. -/
theorem afterJump_wset (d : RespData l) (cg : CellGrid l) (hh : 0 < d.h)
    (hox : ∀ t : ZMod l, (cg.cx (t + 1)).val = (cg.cx t).val ∨
      (cg.cx (t + 1)).val = ((cg.cx t).val + 1) % cg.k₁)
    (hoy : ∀ t : ZMod l, (cg.cy (t + 1)).val = (cg.cy t).val ∨
      (cg.cy (t + 1)).val = ((cg.cy t).val + 1) % cg.k₂)
    {κm κp : ℝ} (hG : cg.Comparable κm κp (ellOf d)) (U : Finset (Site l))
    (k : ℕ) (b c : Site l) :
    (1 + Probe.rhoSet d U b) ^ k ≤ (1 + κp) ^ k *
      (1 + (cellDist cg (cg.cell b) (cg.cell c) : ℝ)) ^ k * (1 + Probe.rhoSet d U c) ^ k := by
  have h1 := afterJump_rhoSet_mul d U b c
  have h2 := afterJump_rho_grid d cg hh hox hoy hG b c
  have h3 := afterJump_rhoSet_nonneg d U b
  have h4 := afterJump_rhoSet_nonneg d U c
  have h5 : 1 + Probe.rhoSet d U b ≤ (1 + κp) * (1 + (cellDist cg (cg.cell b) (cg.cell c) : ℝ)) *
      (1 + Probe.rhoSet d U c) := h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  rw [← mul_pow, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) h5 k

/-- (10.11), first line: the rows of `J^#_{2j}` for `j ≤ k`, from the columns of `G^b` with
constant `B_j`, the bound (10.18) on `C^b` and the smallness `16(1 + κ₊)^j L r ≤ 1/2`. -/
theorem afterJump_part1 (d ds : RespData l) (cg : CellGrid l) (hdsm : ds.m = d.m)
    (hdsβ : ds.β = d.β) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (hys : ∀ a, 0 < ds.y a) (hdsGs : ds.Gᵀ = ds.G)
    (hox : ∀ t : ZMod l, (cg.cx (t + 1)).val = (cg.cx t).val ∨
      (cg.cx (t + 1)).val = ((cg.cx t).val + 1) % cg.k₁)
    (hoy : ∀ t : ZMod l, (cg.cy (t + 1)).val = (cg.cy t).val ∨
      (cg.cy (t + 1)).val = ((cg.cy t).val + 1) % cg.k₂)
    {κm κp : ℝ} (hκp : 0 ≤ κp) (hcomp : cg.Comparable κm κp (ellOf d))
    (Gb : Matrix (Site l) (Site l) ℂ) (hGb : IsUnit Gb.det) (k : ℕ) (L r : ℝ) (hL : 0 ≤ L)
    (hr : 0 ≤ r)
    (hCb : ∀ I K (w : Site l → ℂ), (∀ a ∉ Probe.cellSet cg K, w a = 0) →
      wNorm 4 d.mass (projOn (Probe.cellSet cg I) *ᵥ ((Rmat d * Gb * Rmat d) *ᵥ w)) ≤
        L * rootFixed_P cg (k + 10) I K * wNorm (4 / 3) d.mass w)
    (dd : Site l → ℂ) (hdd : LocLe cg dd r) (hP : IsUnit (rootFixed_Pd d Gb dd).det)
    (hdsG : ds.G = gField d Gb dd) (hsmB : ∀ j ≤ k, 16 * ((1 + κp) ^ j * L) * r ≤ 1 / 2)
    (hyc : ∀ x, (Gb x x).im ≤ 2 * ds.y x) (B : ℕ → ℝ) (hB0 : ∀ j, 0 ≤ B j)
    (hcolb : ∀ x, ∀ j ≤ k, wNorm 4 d.mass (fun a => (((1 + d.rho a x) ^ j : ℝ) : ℂ) *
      ((Rmat d * Gb) *ᵥ Pi.single x 1) a) ≤ B j * Real.sqrt (Gb x x).im)
    (j : ℕ) (hj : j ≤ k) (x : Site l) :
    ∑ b, ds.mass b * ds.rho x b ^ (2 * (2 * j)) * ds.D x b ^ 2 ≤ 4 * (2 * B j) ^ 4 := by
  have hh : 0 < d.h := div_pos hβ hm
  have hcol := afterJump_col d cg hm hβ hy Gb hGb (k + 10) j (by omega) (by omega) L
    ((1 + κp) ^ j) r hL (by positivity) hr hCb dd hdd hP (fun a => (1 + d.rho a x) ^ j)
    (fun a => by have := afterJump_rho_nonneg d a x; positivity)
    (afterJump_wcol d cg hh hox hoy hcomp x j) (hsmB j hj) x
  refine afterJump_Jrow d ds hdsm hdsβ hm hβ hy hys hdsGs j x (2 * B j) ?_
  rw [hdsG]
  refine hcol.trans ?_
  have h1 : Real.sqrt (Gb x x).im ≤ Real.sqrt (2 * ds.y x) := Real.sqrt_le_sqrt (hyc x)
  calc 2 * wNorm 4 d.mass (fun a => (((1 + d.rho a x) ^ j : ℝ) : ℂ) *
        ((Rmat d * Gb) *ᵥ Pi.single x 1) a) ≤ 2 * (B j * Real.sqrt (Gb x x).im) :=
        mul_le_mul_of_nonneg_left (hcolb x j hj) (by norm_num)
    _ ≤ 2 * (B j * Real.sqrt (2 * ds.y x)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (hB0 j)) (by norm_num)
    _ = _ := by ring

/-- (10.11), second line, in the measure `c` of `d`:
`‖(1 + ρ_U)^k A v‖_{4,c} ≤ 32(1 + κ₊)^k L‖v‖_{4/3,c}` for `v` supported in `U`, `A = RG^#R`. -/
theorem afterJump_part2 (d : RespData l) (cg : CellGrid l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hy : ∀ a, 0 < d.y a)
    (hox : ∀ t : ZMod l, (cg.cx (t + 1)).val = (cg.cx t).val ∨
      (cg.cx (t + 1)).val = ((cg.cx t).val + 1) % cg.k₁)
    (hoy : ∀ t : ZMod l, (cg.cy (t + 1)).val = (cg.cy t).val ∨
      (cg.cy (t + 1)).val = ((cg.cy t).val + 1) % cg.k₂)
    {κm κp : ℝ} (hκp : 0 ≤ κp) (hcomp : cg.Comparable κm κp (ellOf d))
    (Gb : Matrix (Site l) (Site l) ℂ) (hGb : IsUnit Gb.det) (k : ℕ) (L r : ℝ) (hL : 0 ≤ L)
    (hr : 0 ≤ r)
    (hCb : ∀ I K (w : Site l → ℂ), (∀ a ∉ Probe.cellSet cg K, w a = 0) →
      wNorm 4 d.mass (projOn (Probe.cellSet cg I) *ᵥ ((Rmat d * Gb * Rmat d) *ᵥ w)) ≤
        L * rootFixed_P cg (k + 10) I K * wNorm (4 / 3) d.mass w)
    (dd : Site l → ℂ) (hdd : LocLe cg dd r) (hP : IsUnit (rootFixed_Pd d Gb dd).det)
    (hsmA : L * r * (2 ^ (k + 10) * 32) ≤ 1 / 2) (U : Finset (Site l)) (v : Site l → ℂ)
    (hv : ∀ a ∉ U, v a = 0) :
    wNorm 4 d.mass (fun a => (((1 + Probe.rhoSet d U a) ^ k : ℝ) : ℂ) *
      ((Rmat d * gField d Gb dd * Rmat d) *ᵥ v) a) ≤
      16 * ((1 + κp) ^ k * (2 * L)) * wNorm (4 / 3) d.mass v := by
  have hh : 0 < d.h := div_pos hβ hm
  exact afterJump_wA d cg hm hβ hy Gb hGb (k + 10) k (by omega) (by omega) (by omega) L
    ((1 + κp) ^ k) r hL (by positivity) hr hCb dd hdd hsmA hP U
    (fun a => (1 + Probe.rhoSet d U a) ^ k)
    (fun a => by have := afterJump_rhoSet_nonneg d U a; positivity)
    (afterJump_wset d cg hh hox hoy hcomp U k)
    (fun a ha => by simp [afterJump_rhoSet_mem d U a ha]) v hv

/-- §10.2.4, the near zone: `(1 + e^{−T/4})^{4k} ≤ 2` once `T ≥ 32k`, `k ≥ 1`. -/
theorem afterJump_near2 (T : ℝ) (k : ℕ) (hk : 1 ≤ k) (hT : 32 * (k : ℝ) ≤ T) :
    (1 + Real.exp (-(T / 4))) ^ (4 * k) ≤ 2 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set x := Real.exp (-(T / 4)) with hx
  have hx0 : 0 ≤ x := (Real.exp_pos _).le
  have h1 : 8 * (k : ℝ) * x ≤ 1 := by
    have h2 : 8 * (k : ℝ) ≤ Real.exp (T / 4) := by
      have := Real.add_one_le_exp (T / 4)
      linarith
    have h3 : Real.exp (T / 4) * x = 1 := by
      rw [hx, ← Real.exp_add]
      simp
    nlinarith
  have h4 : (1 + x) ^ (4 * k) ≤ Real.exp x ^ (4 * k) :=
    pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp x]) _
  have h5 : Real.exp x ^ (4 * k) = Real.exp (((4 * k : ℕ) : ℝ) * x) :=
    (Real.exp_natCast_mul (4 * k) x).symm
  have h6 : ((4 * k : ℕ) : ℝ) * x ≤ 1 / 2 := by
    push_cast
    linarith
  have h7 : Real.exp (1 / 2) ≤ 2 := by
    have e : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_natCast_mul]
      norm_num
    have h8 := Real.exp_one_lt_d9
    nlinarith [Real.exp_pos (1 / 2)]
  calc (1 + x) ^ (4 * k) ≤ Real.exp (((4 * k : ℕ) : ℝ) * x) := h4.trans_eq h5
    _ ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 h6
    _ ≤ 2 := h7

/-- `β/√h = e^{−T/2}` when `β = e^{−T}/𝔪` (§10.2.1). -/
theorem afterJump_bsh (d : RespData l) (T : ℝ) (hm : 0 < d.m)
    (hβT : d.β = Real.exp (-T) / d.m) : d.β / Real.sqrt d.h = Real.exp (-T / 2) := by
  have hβ : 0 < d.β := by rw [hβT]; positivity
  have hh : d.h = (Real.exp (-T / 2) / d.m) ^ 2 := by
    rw [RespData.h, hβT, div_pow, ← Real.exp_natCast_mul]
    push_cast
    field_simp
  rw [hh, Real.sqrt_sq (by positivity), hβT]
  have e : Real.exp (-T) = Real.exp (-T / 2) * Real.exp (-T / 2) := by
    rw [← Real.exp_add]
    ring_nf
  rw [e]
  field_simp

/-- §10.2.4, the Combes–Thomas exponent: `8N K² e^T ≤ e^{−T/2}e^{−7τT}e^{7T/4}`,
`K = 𝔪^{C_pol}`, once `T ≥ (5 log(8N) + 10C_pol) log(e𝔪)` and `τ ≤ 1/1000`. -/
theorem afterJump_ctexp (T τ m Cpol N : ℝ) (hm1 : 1 ≤ m) (hτ1 : τ ≤ 1 / 1000)
    (hCpol : 0 < Cpol) (hN : 1 ≤ 8 * N)
    (hT : (5 * Real.log (8 * N) + 10 * Cpol) * Real.log (Real.exp 1 * m) ≤ T) :
    8 * N * (m ^ Cpol) ^ 2 * Real.exp T ≤
      Real.exp (-T / 2) * Real.exp (-(7 * τ * T)) * Real.exp (7 * T / 4) := by
  have hm : 0 < m := by linarith
  have hlm : 0 ≤ Real.log m := Real.log_nonneg hm1
  have hlN : 0 ≤ Real.log (8 * N) := Real.log_nonneg hN
  have hle : Real.log (Real.exp 1 * m) = 1 + Real.log m := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hm.ne', Real.log_exp]
  rw [hle] at hT
  have hT' : Real.log (8 * N) + 2 * Cpol * Real.log m ≤ T / 5 := by nlinarith
  have hT0 : 0 ≤ T := by nlinarith
  have e1 : 8 * N * (m ^ Cpol) ^ 2 * Real.exp T =
      Real.exp (Real.log (8 * N) + 2 * Cpol * Real.log m + T) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_log (by linarith), Real.rpow_def_of_pos hm,
      ← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring_nf
  have e2 : Real.exp (-T / 2) * Real.exp (-(7 * τ * T)) * Real.exp (7 * T / 4) =
      Real.exp ((5 / 4 - 7 * τ) * T) := by
    rw [← Real.exp_add, ← Real.exp_add]
    ring_nf
  rw [e1, e2]
  refine Real.exp_le_exp.2 ?_
  nlinarith

/-- The far entries of (10.12): if `|G_us|e^{σ dist(u,s)} ≤ M` and `NX ≤ σR₀/√h`, then
`|G_us| ≤ M e^{−NX}` whenever `ρ_us > R₀`. -/
theorem afterJump_farG (d : RespData l) (G : Matrix (Site l) (Site l) ℂ) (σ M R₀ NX : ℝ)
    (hσ : 0 ≤ σ) (hh : 0 < d.h)
    (hdec : ∀ u s, ‖G u s‖ * Real.exp (σ * (torusDist u s : ℝ)) ≤ M)
    (hkey : NX ≤ σ * (R₀ / Real.sqrt d.h)) (u s : Site l) (hus : R₀ < d.rho u s) :
    ‖G u s‖ ≤ M / Real.exp NX := by
  have hs : 0 < Real.sqrt d.h := Real.sqrt_pos.2 hh
  have h1 : R₀ / Real.sqrt d.h < torusDist u s := by
    rw [div_lt_iff₀ hs]
    exact hus
  have h2 : NX ≤ σ * (torusDist u s : ℝ) :=
    hkey.trans (mul_le_mul_of_nonneg_left h1.le hσ)
  rw [le_div_iff₀ (Real.exp_pos _)]
  calc ‖G u s‖ * Real.exp NX ≤ ‖G u s‖ * Real.exp (σ * (torusDist u s : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h2) (norm_nonneg _)
    _ ≤ M := hdec u s

/-- (10.12), second line, in the measure `c` of `d`: with `δ_T = e^{−2T}`, the split at
`ρ_U ≤ e^{7T/4}` gives the weights `(δ_Tρ_U)^{4k}` and `(1 + δ_Tρ_U)^{4k}` the constants
`(A_k + 2^{4k+1})/e^T` and `2A_k + 2^{4k+1}/e^T`, once the far entries are
`≤ 2Ω⁴/Ω^{4k+20}` (Combes–Thomas). -/
theorem afterJump_part3op (d : RespData l) (hc : ∀ a, 0 < d.mass a) (Ω X T : ℝ) (k : ℕ)
    (hk : 1 ≤ k) (hΩ1 : 1 ≤ Ω) (hXΩ : X ≤ Ω) (hX : Real.exp T = X)
    (hT32 : 32 * (k : ℝ) ≤ T) (hcard : (Fintype.card (Site l) : ℝ) ≤ Ω ^ 2)
    (hcl : ∀ a, 1 / Ω ^ 5 ≤ d.mass a) (hρΩ : ∀ a b, d.rho a b ≤ Ω)
    (A : Matrix (Site l) (Site l) ℂ) (Ak : ℝ)
    (hfar : ∀ a b, Real.exp (7 * T / 4) < d.rho a b → ‖A a b‖ ≤ 2 * Ω ^ 4 / Ω ^ (4 * k + 20))
    (U : Finset (Site l)) (hU : U.Nonempty)
    (hA : ∀ v : Site l → ℂ, (∀ a ∉ U, v a = 0) →
      wNorm 4 d.mass (A *ᵥ v) ≤ Ak * wNorm (4 / 3) d.mass v)
    (v : Site l → ℂ) (hv : ∀ a ∉ U, v a = 0) :
    wNorm 4 d.mass (fun a => (((Real.exp (-(2 * T)) * Probe.rhoSet d U a) ^ (4 * k) : ℝ) : ℂ) *
        (A *ᵥ v) a) ≤ (Ak + 2 ^ (4 * k + 1)) / X * wNorm (4 / 3) d.mass v ∧
      wNorm 4 d.mass (fun a => (((1 + Real.exp (-(2 * T)) * Probe.rhoSet d U a) ^ (4 * k) : ℝ) :
        ℂ) * (A *ᵥ v) a) ≤ (2 * Ak + 2 ^ (4 * k + 1) / X) * wNorm (4 / 3) d.mass v := by
  have hΩ0 : 0 < Ω := by linarith
  have hX0 : 0 < X := by rw [← hX]; exact Real.exp_pos T
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hT0 : 0 ≤ T := by linarith
  have hcm0 : 0 < 1 / Ω ^ 5 := by positivity
  have hcm1 : 1 / Ω ^ 5 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ hΩ1
  set δ : ℝ := Real.exp (-(2 * T)) with hδ
  have hδ0 : 0 ≤ δ := (Real.exp_pos _).le
  have hδ1 : δ ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hδR : δ * Real.exp (7 * T / 4) = Real.exp (-(T / 4)) := by
    rw [hδ, ← Real.exp_add]
    ring_nf
  set η : ℝ := 2 * Ω ^ 4 / Ω ^ (4 * k + 20) with hη
  have hη0 : 0 ≤ η := by positivity
  have hW0 : ∀ a, 0 ≤ Probe.rhoSet d U a := afterJump_rhoSet_nonneg d U
  have hWΩ : ∀ a, Probe.rhoSet d U a ≤ Ω := fun a => by
    obtain ⟨u, hu⟩ := hU
    exact (afterJump_rhoSet_le d U a u hu).trans (hρΩ a u)
  have hcr : (Fintype.card (Site l) : ℝ) ^ 2 * ((2 * Ω) ^ (4 * k) * η) / (1 / Ω ^ 5) ^ 2 ≤
      2 ^ (4 * k + 1) / X := by
    have hc2 : (Fintype.card (Site l) : ℝ) ^ 2 ≤ Ω ^ 4 := by
      calc _ ≤ (Ω ^ 2) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2
        _ = Ω ^ 4 := by ring
    have e1 : (Fintype.card (Site l) : ℝ) ^ 2 * ((2 * Ω) ^ (4 * k) * η) / (1 / Ω ^ 5) ^ 2 =
        (Fintype.card (Site l) : ℝ) ^ 2 * (2 ^ (4 * k + 1) * Ω ^ (4 * k + 14)) /
          Ω ^ (4 * k + 20) := by
      rw [hη]
      field_simp
      ring
    rw [e1, div_le_div_iff₀ (by positivity) hX0]
    calc (Fintype.card (Site l) : ℝ) ^ 2 * (2 ^ (4 * k + 1) * Ω ^ (4 * k + 14)) * X
        ≤ Ω ^ 4 * (2 ^ (4 * k + 1) * Ω ^ (4 * k + 14)) * Ω :=
          mul_le_mul (mul_le_mul_of_nonneg_right hc2 (by positivity)) hXΩ hX0.le
            (by positivity)
      _ = 2 ^ (4 * k + 1) * Ω ^ (4 * k + 19) := by ring
      _ ≤ 2 ^ (4 * k + 1) * Ω ^ (4 * k + 20) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΩ1 (by omega)) (by positivity)
  have hfar' : ∀ a b, Real.exp (7 * T / 4) < d.rho a b → ‖A a b‖ ≤ η := hfar
  have hθ1 : Real.exp (-(T / 4)) ^ (4 * k) ≤ 1 / X := by
    rw [← hX, ← Real.exp_natCast_mul, one_div, ← Real.exp_neg]
    refine Real.exp_le_exp.2 ?_
    push_cast
    nlinarith
  constructor
  · have h := afterJump_split d d.mass hc (1 / Ω ^ 5) hcm0 hcm1 hcl A U
      (fun a => (δ * Probe.rhoSet d U a) ^ (4 * k)) (Real.exp (7 * T / 4)) (1 / X)
      ((2 * Ω) ^ (4 * k)) η Ak (by positivity) hη0
      (fun a => by have := hW0 a; positivity)
      (fun a ha => by
        refine le_trans (pow_le_pow_left₀ (by have := hW0 a; positivity) ?_ _) hθ1
        rw [← hδR]
        exact mul_le_mul_of_nonneg_left ha hδ0)
      (fun a => pow_le_pow_left₀ (by have := hW0 a; positivity)
        (by nlinarith [hW0 a, hWΩ a]) _) hfar' hA v hv
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (transferSquares_wp_nonneg _ _ hc _))
    calc 1 / X * Ak + (Fintype.card (Site l) : ℝ) ^ 2 * ((2 * Ω) ^ (4 * k) * η) /
          (1 / Ω ^ 5) ^ 2 ≤ 1 / X * Ak + 2 ^ (4 * k + 1) / X := add_le_add le_rfl hcr
      _ = (Ak + 2 ^ (4 * k + 1)) / X := by ring
  · have h := afterJump_split d d.mass hc (1 / Ω ^ 5) hcm0 hcm1 hcl A U
      (fun a => (1 + δ * Probe.rhoSet d U a) ^ (4 * k)) (Real.exp (7 * T / 4)) 2
      ((2 * Ω) ^ (4 * k)) η Ak (by norm_num) hη0
      (fun a => by have := hW0 a; positivity)
      (fun a ha => by
        refine le_trans (pow_le_pow_left₀ (by have := hW0 a; positivity) ?_ _)
          (afterJump_near2 T k hk hT32)
        rw [← hδR]
        have := mul_le_mul_of_nonneg_left ha hδ0
        linarith)
      (fun a => pow_le_pow_left₀ (by have := hW0 a; positivity)
        (by nlinarith [hW0 a, hWΩ a]) _) hfar' hA v hv
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (transferSquares_wp_nonneg _ _ hc _))
    linarith

/-- (10.12), first line: `δ_T^{16k} J^#_{8k} ≤ J₀/e^T + 16/e^T` from the order-0 rows `≤ J₀`
and far terms `≤ 16Ω^{16k+15}/Ω^{16k+80}`. -/
theorem afterJump_part3J (ds : RespData l) (hmass : ∀ a, 0 ≤ ds.mass a) (Ω X T J0 : ℝ) (k : ℕ)
    (hk : 1 ≤ k) (hΩ1 : 1 ≤ Ω) (hXΩ : X ≤ Ω) (hX : Real.exp T = X) (hT0 : 0 ≤ T)
    (hcard : (Fintype.card (Site l) : ℝ) ≤ Ω ^ 2) (hJ00 : 0 ≤ J0)
    (hJ0 : ∀ a, ∑ b, ds.mass b * ds.D a b ^ 2 ≤ J0)
    (hfar : ∀ a b, Real.exp (7 * T / 4) < ds.rho a b →
      ds.mass b * ds.rho a b ^ (2 * (8 * k)) * ds.D a b ^ 2 ≤
        16 * Ω ^ (16 * k + 15) / Ω ^ (16 * k + 80)) :
    Real.exp (-(2 * T)) ^ (16 * k) * ds.J (8 * k) ≤ (J0 + 16) / X := by
  have hΩ0 : 0 < Ω := by linarith
  have hX0 : 0 < X := by rw [← hX]; exact Real.exp_pos T
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h := afterJump_Jsplit ds (8 * k) (Real.exp (7 * T / 4)) J0
    (16 * Ω ^ (16 * k + 15) / Ω ^ (16 * k + 80)) (Real.exp_pos _).le hmass hJ0 hfar
    (by positivity)
  have hδ0 : 0 ≤ Real.exp (-(2 * T)) ^ (16 * k) := by positivity
  have hδ1 : Real.exp (-(2 * T)) ^ (16 * k) ≤ 1 :=
    pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by linarith))
  have e1 : Real.exp (-(2 * T)) ^ (16 * k) * Real.exp (7 * T / 4) ^ (2 * (8 * k)) =
      Real.exp (-(T / 4)) ^ (16 * k) := by
    rw [show 2 * (8 * k) = 16 * k by ring, ← mul_pow, ← Real.exp_add]
    ring_nf
  have e2 : Real.exp (-(T / 4)) ^ (16 * k) ≤ 1 / X := by
    rw [← hX, ← Real.exp_natCast_mul, one_div, ← Real.exp_neg]
    refine Real.exp_le_exp.2 ?_
    push_cast
    nlinarith
  have e3 : (Fintype.card (Site l) : ℝ) * (16 * Ω ^ (16 * k + 15) / Ω ^ (16 * k + 80)) ≤ 16 / X
      := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hX0]
    calc (Fintype.card (Site l) : ℝ) * (16 * Ω ^ (16 * k + 15)) * X
        ≤ Ω ^ 2 * (16 * Ω ^ (16 * k + 15)) * Ω :=
          mul_le_mul (mul_le_mul_of_nonneg_right hcard (by positivity)) hXΩ hX0.le
            (by positivity)
      _ = 16 * Ω ^ (16 * k + 18) := by ring
      _ ≤ 16 * Ω ^ (16 * k + 80) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΩ1 (by omega)) (by norm_num)
  calc Real.exp (-(2 * T)) ^ (16 * k) * ds.J (8 * k)
      ≤ Real.exp (-(2 * T)) ^ (16 * k) * (Real.exp (7 * T / 4) ^ (2 * (8 * k)) * J0 +
          (Fintype.card (Site l) : ℝ) * (16 * Ω ^ (16 * k + 15) / Ω ^ (16 * k + 80))) :=
        mul_le_mul_of_nonneg_left h hδ0
    _ = Real.exp (-(T / 4)) ^ (16 * k) * J0 + Real.exp (-(2 * T)) ^ (16 * k) *
          ((Fintype.card (Site l) : ℝ) * (16 * Ω ^ (16 * k + 15) / Ω ^ (16 * k + 80))) := by
        rw [← e1]
        ring
    _ ≤ 1 / X * J0 + 1 * (16 / X) := by
        refine add_le_add (mul_le_mul_of_nonneg_right e2 hJ00) (mul_le_mul hδ1 e3 ?_ zero_le_one)
        positivity
    _ = (J0 + 16) / X := by ring

/-- A far term of `J^#_{8k}`: with `𝔪 ≤ Ω`, `β ≤ 1`, `1/y^# ≤ Ω`, `ρ ≤ Ω` and
`|G^#_ab| ≤ 2Ω³/Ω^{4k+20}`, `c^#_b ρ_ab^{16k} (D^#_ab)² ≤ 16Ω^{16k+15}/Ω^{16k+80}`. -/
theorem afterJump_farJ (ds : RespData l) (hm : 0 < ds.m) (hβ : 0 < ds.β)
    (hys : ∀ a, 0 < ds.y a) (Ω : ℝ) (k : ℕ) (hΩ1 : 1 ≤ Ω) (hmΩ : ds.m ≤ Ω) (hβ1 : ds.β ≤ 1)
    (hyΩ : ∀ a, 1 / ds.y a ≤ Ω) (a b : Site l) (hρ : ds.rho a b ≤ Ω)
    (hG : ‖ds.G a b‖ ≤ 2 * Ω ^ 3 / Ω ^ (4 * k + 20)) :
    ds.mass b * ds.rho a b ^ (2 * (8 * k)) * ds.D a b ^ 2 ≤
      16 * Ω ^ (16 * k + 15) / Ω ^ (16 * k + 80) := by
  have hΩ0 : 0 < Ω := by linarith
  have hya := hys a
  have hρ0 := afterJump_rho_nonneg ds a b
  have e1 : ds.mass b * ds.rho a b ^ (2 * (8 * k)) * ds.D a b ^ 2 =
      ds.rho a b ^ (16 * k) * (ds.m * ds.β * ‖ds.G a b‖ ^ 4 * (1 / ds.y a) ^ 2) := by
    rw [show ds.mass b * ds.rho a b ^ (2 * (8 * k)) * ds.D a b ^ 2 =
      ds.rho a b ^ (16 * k) * (ds.mass b * ds.D a b ^ 2) by ring_nf, afterJump_mD ds hm hβ hys]
    field_simp
  rw [e1]
  have hG4 : ‖ds.G a b‖ ^ 4 ≤ 16 * Ω ^ 12 / Ω ^ (16 * k + 80) := by
    calc ‖ds.G a b‖ ^ 4 ≤ (2 * Ω ^ 3 / Ω ^ (4 * k + 20)) ^ 4 :=
          pow_le_pow_left₀ (norm_nonneg _) hG 4
      _ = 16 * Ω ^ 12 / Ω ^ (16 * k + 80) := by
          rw [div_pow, mul_pow, ← pow_mul, ← pow_mul]
          ring_nf
  have hy2 : (1 / ds.y a) ^ 2 ≤ Ω ^ 2 := pow_le_pow_left₀ (by positivity) (hyΩ a) 2
  have h1 : ds.m * ds.β ≤ Ω := by nlinarith
  calc ds.rho a b ^ (16 * k) * (ds.m * ds.β * ‖ds.G a b‖ ^ 4 * (1 / ds.y a) ^ 2)
      ≤ Ω ^ (16 * k) * (Ω * (16 * Ω ^ 12 / Ω ^ (16 * k + 80)) * Ω ^ 2) := by
        refine mul_le_mul (pow_le_pow_left₀ hρ0 hρ _) ?_ (by positivity) (by positivity)
        refine mul_le_mul (mul_le_mul h1 hG4 (by positivity) hΩ0.le) hy2 (by positivity)
          (by positivity)
    _ = 16 * Ω ^ (16 * k + 15) / Ω ^ (16 * k + 80) := by ring

/-- A far entry of `A = RG^#R`: `|A_ab| ≤ Ω|G^#_ab|` when `βy ≤ Ω`, `Ω ≥ 1`. -/
theorem afterJump_farA (d : RespData l) (G : Matrix (Site l) (Site l) ℂ) (Ω : ℝ) (hΩ1 : 1 ≤ Ω)
    (hRy : ∀ a, d.β * d.y a ≤ Ω) (a b : Site l) :
    ‖(Rmat d * G * Rmat d) a b‖ ≤ Ω * ‖G a b‖ := by
  have hΩ0 : 0 < Ω := by linarith
  have hs : ∀ a, Real.sqrt (d.β * d.y a) ≤ Real.sqrt Ω := fun a => Real.sqrt_le_sqrt (hRy a)
  rw [rootCorrect_RXR, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have h1 : Real.sqrt (d.β * d.y a) * Real.sqrt (d.β * d.y b) ≤ Ω := by
    calc _ ≤ Real.sqrt Ω * Real.sqrt Ω :=
          mul_le_mul (hs a) (hs b) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = Ω := Real.mul_self_sqrt hΩ0.le
  calc Real.sqrt (d.β * d.y a) * ‖G a b‖ * Real.sqrt (d.β * d.y b)
      = Real.sqrt (d.β * d.y a) * Real.sqrt (d.β * d.y b) * ‖G a b‖ := by ring
    _ ≤ Ω * ‖G a b‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

/-- `GridNormLe` persists under a larger constant. -/
theorem afterJump_grid_mono (cg : CellGrid l) (s : ℝ) (A : Matrix (Site l) (Site l) ℂ) {t t' : ℝ}
    (ht : 0 ≤ t) (h : t ≤ t') (hA : GridNormLe cg s A t) : GridNormLe cg s A t' := fun I J => by
  have hp : 0 < (1 + (cellDist cg I J : ℝ)) ^ s :=
    Real.rpow_pos_of_pos (by have : (0 : ℝ) ≤ cellDist cg I J := Nat.cast_nonneg _; linarith) s
  exact rootFixed_op_mono (div_nonneg ht hp.le) (div_le_div_of_nonneg_right h hp.le) (hA I J)

/-- The cell form `𝒟_c(f)` is nonnegative for nonnegative `c`. -/
theorem afterJump_form_nonneg (cg : CellGrid l) (c f : Site l → ℝ) (hc : ∀ a, 0 ≤ c a) :
    0 ≤ cg.form c f := by
  unfold CellGrid.form
  refine add_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (hc a) (sq_nonneg _))
    (Finset.sum_nonneg fun I _ => Finset.sum_nonneg fun I' _ => ?_)
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

end Assembly

section Pins

open Anderson2D.Host

set_option maxHeartbeats 1000000 in
-- the proof assembles the constants and the passages of §10.2.4 in one declaration
/-- (10.11) and (10.12) at the restored root: `D_j` and `A′_k`
fixed before `H_n`; the high-order tolerance `ε₁` at `δ_T = e^{−2T}`.
On a grid whose arcs are labelled in cyclic order. -/
theorem after_jump (κm κp clo chi : ℝ) (hκ : 0 < κm ∧ κm ≤ κp) (hc : 0 < clo ∧ clo ≤ chi) :
    ∃ Cj : ℕ → ℝ, (∀ j, 0 < Cj j) ∧
    ∀ (k : ℕ) (S : ℕ → ℝ), 120 ≤ k → Monotone S → (∀ j, 1 ≤ S j) →
    ∀ An : ℝ, 0 < An → ∃ Ak : ℝ, 0 < Ak ∧
    ∀ q Hn b τ α Cpol cvol ε₁ : ℝ, 0 ≤ q → q < 1 → 0 < Hn → 0 < b → b ≤ 1 / 200 → 0 < τ →
      τ ≤ min (b / 200) (1 / (1000 * ((k : ℝ) + 15))) → 0 < α → α ≤ τ / 100 → 0 < Cpol →
      0 < cvol → cvol ≤ 1 → 0 < ε₁ →
    ∃ s Clog m₀ : ℝ, 0 < s ∧
    ∀ (l : ℕ) [NeZero l] (H Δall : Matrix (Site l) (Site l) ℂ) (E : ℝ) (d : RespData l)
      (cg : CellGrid l) (Δc : Fin cg.k₁ × Fin cg.k₂ → Matrix (Site l) (Site l) ℂ)
      (Sc : Fin cg.k₁ × Fin cg.k₂ → Finset (Site l)) (T κ : ℝ),
      m₀ ≤ d.m → Clog * Real.log (Real.exp 1 * d.m) ≤ T →
      T ≤ pVol l / 100 → pVol l ≤ cvol * d.m →
      TransferHyp H E d cg Δall Δc Sc κm κp clo chi k S q Hn An b τ α T (d.m ^ Cpol) κ →
      (∀ t : ZMod l, (cg.cx (t + 1)).val = (cg.cx t).val ∨
        (cg.cx (t + 1)).val = ((cg.cx t).val + 1) % cg.k₁) →
      (∀ t : ZMod l, (cg.cy (t + 1)).val = (cg.cy t).val ∨
        (cg.cy (t + 1)).val = ((cg.cy t).val + 1) % cg.k₂) →
      (1 ≤ κ ∨ (κ = 0 ∧ Δall = 0)) → κ / d.m ≤ s →
      ∀ ν' : Site l → ℂ, IsPositiveRoot (H + Δall) E d.β ν' →
        let ds := restored H Δall E d ν'
        (∀ j ≤ k, ds.J (2 * j) ≤ 4 * (Cj j * (1 + S j) ^ (2 * j + 6) + 1) ^ 4) ∧
        (∀ U : Finset (Site l), U.Nonempty →
          WeightedOpLe ds U (fun a => (1 + Probe.rhoSet ds U a) ^ k) ds.C Ak ∧
          WeightedOpLe ds U (fun a => (1 + Probe.rhoSet ds U a) ^ k) ds.Cᴴ Ak) ∧
        Real.exp (-(2 * T)) ^ (16 * k) * ds.J (8 * k) ≤ ε₁ ∧
        ∀ U : Finset (Site l), U.Nonempty →
          ∀ S ∈ ({ds.C, ds.Cᴴ} : Set (Matrix (Site l) (Site l) ℂ)),
          WeightedOpLe ds U (fun a => (Real.exp (-(2 * T)) * Probe.rhoSet ds U a) ^ (4 * k)) S
            ε₁ ∧
          WeightedOpLe ds U (fun a => (1 + Real.exp (-(2 * T)) * Probe.rhoSet ds U a) ^ (4 * k))
            S (2 * Ak + 1) := by
  obtain ⟨Cj₀, Cgeo, hCjg, hTP⟩ := transfer_patch κm κp clo chi hκ hc
  have hRC := root_correct κm κp clo chi hκ hc
  have hκm : 0 < κm := hκ.1
  have hκp : 0 ≤ κp := by linarith [hκ.2]
  refine ⟨fun j => 3 * Cj₀ j, fun j => by have := (hCjg j).1; positivity, ?_⟩
  intro k S hk hSm hS1 An hAn
  set L₀ : ℝ := Cgeo (k + 10) * (1 + An + Cj₀ (k + 10) * (1 + S (k + 10)) ^ (2 * (k + 10) + 6))
    with hL₀
  have hL₀0 : 0 ≤ L₀ := by
    have := (hCjg (k + 10)).1
    have := (hCjg (k + 10)).2
    have := hS1 (k + 10)
    positivity
  set L : ℝ := L₀ + 1 with hL
  have hL0 : 0 < L := by positivity
  set Λ : ℝ := (1 + κp) ^ k with hΛ
  have hΛ1 : 1 ≤ Λ := one_le_pow₀ (by linarith)
  set Ak : ℝ := 16 * (Λ * (2 * L)) with hAk
  have hAk0 : 0 < Ak := by positivity
  refine ⟨Ak, hAk0, ?_⟩
  intro q Hn b τ α Cpol cvol ε₁ hq hq1 hHn hb hb1 hτ hτb hα hατ hCpol hcvol hcvol1 hε₁
  obtain ⟨C₀, s₀, Clog₀, m₀', hC₀, hs₀, hR⟩ := hRC k S hk hSm hS1 1 q Hn An b τ α Cpol cvol
    one_pos hq hq1 hHn hAn hb hb1 hτ hτb hα hατ hCpol hcvol hcvol1
  obtain ⟨C₁, s₁, Clog₁, m₁, hC₁, hs₁, hP⟩ := hTP k S hk hSm hS1 q Hn An b τ α Cpol cvol hq hq1
    hHn hAn hb hb1 hτ hτb hα hατ hCpol hcvol hcvol1
  have hτ1 : τ ≤ 1 / 1000 := by
    have h1 := (le_min_iff.1 hτb).2
    have h2 : 1 / (1000 * ((k : ℝ) + 15)) ≤ 1 / 1000 :=
      one_div_le_one_div_of_le (by norm_num) (by
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        nlinarith)
    linarith
  set K₀ : ℝ := 1 + (1 + κp) / κm with hK₀
  have hK₀1 : 1 ≤ K₀ := by
    have : 0 ≤ (1 + κp) / κm := by positivity
    linarith
  set D : ℕ → ℝ := fun j => Cj₀ j * (1 + S j) ^ (2 * j + 6) with hD
  have hD0 : ∀ j, 0 ≤ D j := fun j => by
    have := (hCjg j).1
    have := hS1 j
    simp only [hD]
    positivity
  set J0 : ℝ := 4 * (3 * D 0 + 1) ^ 4 with hJ0
  have hJ00 : 0 ≤ J0 := by positivity
  set N' : ℕ := 4 * k + 20 with hN'
  set a₀ : ℝ := 1 / (8 * 2 ^ k * K₀ ^ (k + 10)) with ha₀
  have ha₀0 : 0 < a₀ := by positivity
  set Ebig : ℝ := J0 + 16 + Ak + 2 ^ (4 * k + 1) with hEbig
  have hEbig0 : 0 ≤ Ebig := by positivity
  have hlogN : 0 ≤ Real.log (8 * (N' : ℝ)) :=
    Real.log_nonneg (by
      have : (1 : ℝ) ≤ N' := by
        rw [hN']
        push_cast
        linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      linarith)
  set Clog : ℝ := max Clog₀ 0 + max Clog₁ 0 + 1 + Cpol / α + 71 / (100 * τ) +
    (((k + 25 : ℕ) : ℝ) + |Real.log a₀|) + 32 * k + (5 * Real.log (8 * (N' : ℝ)) + 10 * Cpol) +
    2 ^ (4 * k + 1) + Ebig / ε₁ with hClog
  have hCl0 : 0 ≤ max Clog₀ 0 := le_max_right _ _
  have hCl1 : 0 ≤ max Clog₁ 0 := le_max_right _ _
  have hCl2 : 0 ≤ Cpol / α := by positivity
  have hCl3 : 0 ≤ 71 / (100 * τ) := by positivity
  have hCl4 : 0 ≤ ((k + 25 : ℕ) : ℝ) + |Real.log a₀| := by positivity
  have hCl5 : (0 : ℝ) ≤ 32 * k := by positivity
  have hCl6 : 0 ≤ 5 * Real.log (8 * (N' : ℝ)) + 10 * Cpol := by positivity
  have hCl7 : (0 : ℝ) ≤ 2 ^ (4 * k + 1) := by positivity
  have hCl8 : 0 ≤ Ebig / ε₁ := by positivity
  have hClog1 : 1 ≤ Clog := by linarith
  set s : ℝ := min s₀ (min s₁ (min (1 / (2 * L * C₀ * (2 ^ (k + 10) * 32)))
    (1 / (32 * Λ * L * C₀)))) with hs
  have hs0 : 0 < s := lt_min hs₀ (lt_min hs₁ (lt_min (by positivity) (by positivity)))
  refine ⟨s, Clog, max (max m₀' m₁) 1, hs0, ?_⟩
  have hsC₀ : s ≤ s₀ := min_le_left _ _
  have hsC₁ : s ≤ s₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hsA : s ≤ 1 / (2 * L * C₀ * (2 ^ (k + 10) * 32)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsB : s ≤ 1 / (32 * Λ * L * C₀) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hClC₀ : Clog₀ ≤ Clog := by linarith [le_max_left Clog₀ 0]
  have hClC₁ : Clog₁ ≤ Clog := by linarith [le_max_left Clog₁ 0]
  have hClP : Cpol / α ≤ Clog := by linarith
  have hCl71 : 71 / (100 * τ) ≤ Clog := by linarith
  have hClt : ((k + 25 : ℕ) : ℝ) + |Real.log a₀| ≤ Clog := by linarith
  have hClk : 32 * (k : ℝ) ≤ Clog := by linarith
  have hClN : 5 * Real.log (8 * (N' : ℝ)) + 10 * Cpol ≤ Clog := by linarith
  have hCl2 : (2 : ℝ) ^ (4 * k + 1) ≤ Clog := by linarith
  have hClE : Ebig / ε₁ ≤ Clog := by linarith
  clear_value L₀ L Λ Ak K₀ D J0 N' a₀ Ebig Clog s
  intro l _ H Δall E d cg Δc Sc T κ hm₀ hT hTvol hvol hTH hox hoy hκ01 hκs ν' hν'
  obtain ⟨hH, hroot, hG, hm, hβT, hcomp, hmass, hpre, hΔr, hHr, hΔh, hpatch, -, -⟩ := id hTH
  obtain ⟨hQ, hcap, hJ, -⟩ := hpre
  have hm1 : 1 ≤ d.m := le_trans (le_max_right _ _) hm₀
  have hlog : 1 ≤ Real.log (Real.exp 1 * d.m) := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hm.ne', Real.log_exp]
    have := Real.log_nonneg hm1
    linarith
  have hlogm : Real.log (Real.exp 1 * d.m) = 1 + Real.log d.m := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hm.ne', Real.log_exp]
  have hlogm0 : 0 ≤ Real.log d.m := Real.log_nonneg hm1
  have hCT : ∀ C', C' ≤ Clog → C' * Real.log (Real.exp 1 * d.m) ≤ T := fun C' h =>
    le_trans (mul_le_mul_of_nonneg_right h (by linarith)) hT
  have hTC : Clog ≤ T := le_trans (le_mul_of_one_le_right (by linarith) hlog) hT
  have hT0 : 0 ≤ T := by linarith
  have hβ : 0 < d.β := by rw [hβT]; positivity
  have hy : ∀ a, 0 < d.y a := hroot.2.2
  have hh : 0 < d.h := div_pos hβ hm
  have hcap' : ∀ x, ‖d.ν x‖ + 1 / d.y x ≤ Real.exp (α * T) := fun x => by
    have := hcap x x x
    have := norm_nonneg (d.G x x)
    linarith
  have hκ0 : 0 ≤ κ := by
    rcases hκ01 with h | h
    · linarith
    · rw [h.1]
  set ρ : ℝ := κ / d.m with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρs : ρ ≤ s := hκs
  -- the root correction and the patches
  have hRx := (hR l H Δall E d cg Δc Sc T κ
    (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm₀)
    (hCT _ hClC₀) hTvol hvol hTH hox hoy hκ01 (hρs.trans hsC₀)).2 ν' hν'
  dsimp only at hRx
  obtain ⟨hfix, -, hyc, hloc, -, -, -, -, hcrude, -⟩ := hRx
  have hPx := hP l H Δall E d cg Δc Sc T κ
    (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm₀)
    (hCT _ hClC₁) hTvol hvol hTH hox hoy hκ01 (hρs.trans hsC₁)
  -- the resolvents
  have hHΔ : RealSym (H + Δall) := transferSquares_rs_add hH hΔr
  have hpdet : IsUnit (fieldPencil H E d.β d.ν).det := hroot.1
  have hGbP : gB d Δall = (fieldPencil (H + Δall) E d.β d.ν)⁻¹ :=
    rootCorrect_gB_eq hpdet hG Δall
  have hpdet' : IsUnit (fieldPencil (H + Δall) E d.β d.ν).det :=
    isUnit_iff_ne_zero.2 (root_det_ne_zero hHΔ.1 hβ hy)
  have hGb : IsUnit (gB d Δall).det := by rw [hGbP]; exact isUnit_nonsing_inv_det _ hpdet'
  have hGs : (gB d Δall)ᵀ = gB d Δall := by rw [hGbP]; exact transferSquares_G_symm hHΔ
  have hGps : ∀ x, (gB d (Δc (cg.cell x)))ᵀ = gB d (Δc (cg.cell x)) := fun x => by
    rw [rootCorrect_gB_eq hpdet hG]
    exact transferSquares_G_symm (transferSquares_rs_add hH (hpatch _).1.2.1)
  have hrest : ∀ x u, cg.cell u = cg.cell x → ∀ v,
      ‖gB d Δall u v - gB d (Δc (cg.cell x)) u v‖ ≤ Real.exp (-Real.exp (2 * T)) :=
    fun x u hu v => transferCells_restored hτ hτ1 hα hατ hCpol hcvol1 hClP hCl71 hm1 hT hvol hTH
      (cg.cell x) u (Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩) v
  -- the scales `X = e^T`, `Ω = e^X`, `ε = e^{−X²}`
  obtain ⟨-, hTX, hX1, hXΩ, hmX, hlΩ, hcard, -, hβ1, hyL, hRy, hh1, hcl, hℓ1, hylL, hyl1, hεX,
    -⟩ := rootCorrect_scales d hm1 hClog1 hT hvol hcvol1 hβT hy hcap' (by linarith) hτ.le
      (by linarith)
  set X : ℝ := Real.exp T with hX
  set Ω : ℝ := Real.exp X with hΩ
  set ε : ℝ := Real.exp (-Real.exp (2 * T)) with hε
  set yl : ℝ := Real.exp (-(2 * τ * T)) / 2 with hyl
  have hΩ1 : 1 ≤ Ω := hX1.trans hXΩ
  have hΩ0 : 0 < Ω := by linarith
  have hε0 : 0 ≤ ε := (Real.exp_pos _).le
  have hcard0 : (0 : ℝ) ≤ Fintype.card (Site l) := Nat.cast_nonneg _
  have hRy0 : ∀ a, 0 ≤ d.β * d.y a := fun a => (mul_pos hβ (hy a)).le
  have hcm0 : 0 < 1 / Ω ^ 5 := by positivity
  have hcm1 : 1 / Ω ^ 5 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ hΩ1
  have hc : ∀ a, 0 < d.mass a := fun a => lt_of_lt_of_le hcm0 (hcl a)
  have hXT : T ≤ X := by linarith
  -- the restoration error is negligible
  have hτX : (((k + 25 : ℕ) : ℝ)) + |Real.log a₀| + 1 ≤ X := by linarith [hClt]
  have htiny : ε * Ω ^ (k + 25) ≤ a₀ := by
    rw [hεX]
    exact rootCorrect_tiny X a₀ (k + 25) ha₀0 hτX
  have htiny' : ε * Ω ^ (k + 25) * (8 * 2 ^ k * K₀ ^ (k + 10)) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right htiny (by positivity : (0 : ℝ) ≤ 8 * 2 ^ k * K₀ ^ (k + 10))
    rwa [ha₀, one_div_mul_cancel (by positivity)] at this
  clear_value X Ω ε yl
  have hc2 : (Fintype.card (Site l) : ℝ) ^ 2 ≤ Ω ^ 4 := by
    calc _ ≤ (Ω ^ 2) ^ 2 := pow_le_pow_left₀ hcard0 hcard 2
      _ = Ω ^ 4 := by ring
  have hgC : (Fintype.card (Site l) : ℝ) ^ 2 * (Ω * ε) / (1 / Ω ^ 5) ^ 2 ≤
      1 / (K₀ * Ω) ^ (k + 10) := by
    have e1 : (Fintype.card (Site l) : ℝ) ^ 2 * (Ω * ε) / (1 / Ω ^ 5) ^ 2 =
        (Fintype.card (Site l) : ℝ) ^ 2 * ε * Ω ^ 11 := by
      field_simp
    rw [e1, le_div_iff₀ (by positivity)]
    have hK8 : K₀ ^ (k + 10) ≤ 8 * 2 ^ k * K₀ ^ (k + 10) := by
      have : (1 : ℝ) ≤ 8 * 2 ^ k := by
        have := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k)
        linarith
      exact le_mul_of_one_le_left (by positivity) this
    have hKΩ : 0 ≤ (K₀ * Ω) ^ (k + 10) := by positivity
    have hεΩ : 0 ≤ ε * Ω ^ (k + 25) := by positivity
    calc (Fintype.card (Site l) : ℝ) ^ 2 * ε * Ω ^ 11 * (K₀ * Ω) ^ (k + 10)
        ≤ Ω ^ 4 * ε * Ω ^ 11 * (K₀ * Ω) ^ (k + 10) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hc2 hε0) (by positivity)) hKΩ
      _ = ε * Ω ^ (k + 25) * K₀ ^ (k + 10) := by ring
      _ ≤ ε * Ω ^ (k + 25) * (8 * 2 ^ k * K₀ ^ (k + 10)) := mul_le_mul_of_nonneg_left hK8 hεΩ
      _ ≤ 1 := htiny'
  have hP0 : ∀ (n : ℕ) (u v : Site l),
      1 / (K₀ * Ω) ^ n ≤ rootFixed_P cg n (cg.cell u) (cg.cell v) := fun n u v => by
    have h1 := rootCorrect_cellDist_le cg hox hoy hκm hκp hℓ1 hcomp u v
    rw [← hK₀] at h1
    have h2 : (cellDist cg (cg.cell u) (cg.cell v) : ℝ) ≤ K₀ * Ω - 1 := by
      have : K₀ * (l : ℝ) ≤ K₀ * Ω := mul_le_mul_of_nonneg_left hlΩ (by linarith)
      linarith
    have h3 := rootFixed_P_ge cg n _ _ _ h2
    rwa [show 1 + (K₀ * Ω - 1) = K₀ * Ω by ring] at h3
  set Gp : Site l → Matrix (Site l) (Site l) ℂ := fun x => gB d (Δc (cg.cell x)) with hGp
  have hpC : ∀ x K (w : Site l → ℂ), (∀ a ∉ Probe.cellSet cg K, w a = 0) →
      wNorm 4 d.mass (projOn (Probe.cellSet cg (cg.cell x)) *ᵥ
        ((Rmat d * Gp x * Rmat d) *ᵥ w)) ≤
        L₀ * rootFixed_P cg (k + 10) (cg.cell x) K * wNorm (4 / 3) d.mass w := fun x K w hw => by
    have h := (hPx x).2.1 (cg.cell x) K w hw
    rw [rootCorrect_C_eq d hβ] at h
    refine h.trans (le_of_eq ?_)
    rw [hL₀]
    unfold rootFixed_P
    ring
  have hCb := rootCorrect_glob_C d cg hc (gB d Δall) Gp (k + 10) L₀ Ω ε (1 / Ω ^ 5)
    (1 / (K₀ * Ω) ^ (k + 10)) hL₀0 hΩ0.le hε0 hcm0 hcm1 hcl hRy hRy0 hpC hrest (hP0 (k + 10)) hgC
  -- the restored resolvent `G^# = G(d_*)`
  set Gb := gB d Δall with hGbdef
  set dst : Site l → ℂ := fun x => ((Real.sqrt d.h : ℝ) : ℂ) * (ν' x - d.ν x) with hdst
  have hsh : 0 < Real.sqrt d.h := Real.sqrt_pos.2 hh
  have hshC : ((Real.sqrt d.h : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsh.ne'
  have hpen : fieldPencil (H + Δall) E d.β ν' = rootFixed_Pd d Gb dst := by
    have hν'e : ν' = fun x => d.ν x + dst x / ((Real.sqrt d.h : ℝ) : ℂ) := by
      funext x
      simp only [hdst]
      field_simp
      ring
    rw [hν'e, rootCorrect_pencil_shift, rootFixed_Pd, hGbP, nonsing_inv_nonsing_inv _ hpdet']
    congr 1
    ext a b
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul]
      have hk := rootCorrect_sqrt_hs d hm hβ
      have hk' : ((Real.sqrt d.h : ℝ) : ℂ) * ((Real.sqrt (d.m * d.β) : ℝ) : ℂ) = (d.β : ℂ) := by
        rw [← Complex.ofReal_mul, hk]
      rw [← hk']
      field_simp
    · simp [diagonal_apply_ne _ hab]
  have hPd : IsUnit (rootFixed_Pd d Gb dst).det := by rw [← hpen]; exact hν'.1
  dsimp only
  set ds := restored H Δall E d ν' with hds
  have hdsG : ds.G = gField d Gb dst := by
    change (fieldPencil (H + Δall) E d.β ν')⁻¹ = _
    rw [hpen]
    rfl
  have hys : ∀ a, 0 < ds.y a := hν'.2.2
  have hdsm : ds.m = d.m := rfl
  have hdsβ : ds.β = d.β := rfl
  have hdsGs : ds.Gᵀ = ds.G := transferSquares_G_symm hHΔ
  -- smallness of the correction
  set r : ℝ := C₀ * ρ with hr
  have hr0 : 0 ≤ r := by positivity
  have hrs : r ≤ C₀ * s := mul_le_mul_of_nonneg_left hρs hC₀.le
  have hsmB : ∀ j ≤ k, 16 * ((1 + κp) ^ j * L) * r ≤ 1 / 2 := fun j hj => by
    have h1 : (1 + κp) ^ j ≤ Λ := hΛ ▸ pow_le_pow_right₀ (by linarith) hj
    have h2 : 16 * (Λ * L) * C₀ * s ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left hsB (by positivity : (0 : ℝ) ≤ 16 * (Λ * L) * C₀)
      refine this.trans (le_of_eq ?_)
      field_simp
      norm_num
    calc 16 * ((1 + κp) ^ j * L) * r ≤ 16 * (Λ * L) * (C₀ * s) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hL0.le)
            (by norm_num)) hrs hr0 (by positivity)
      _ = 16 * (Λ * L) * C₀ * s := by ring
      _ ≤ 1 / 2 := h2
  have hsmA : L * r * (2 ^ (k + 10) * 32) ≤ 1 / 2 := by
    have h2 : L * C₀ * (2 ^ (k + 10) * 32) * s ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left hsA
        (by positivity : (0 : ℝ) ≤ L * C₀ * (2 ^ (k + 10) * 32))
      refine this.trans (le_of_eq ?_)
      field_simp
    calc L * r * (2 ^ (k + 10) * 32) ≤ L * (C₀ * s) * (2 ^ (k + 10) * 32) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrs hL0.le) (by positivity)
      _ = L * C₀ * (2 ^ (k + 10) * 32) * s := by ring
      _ ≤ 1 / 2 := h2
  -- the columns of `G^b`
  have hεΩ : 0 ≤ ε * Ω ^ (k + 25) := by positivity
  have hK8' : 2 ^ k * 8 ≤ 8 * 2 ^ k * K₀ ^ (k + 10) := by
    have h2 : (1 : ℝ) ≤ K₀ ^ (k + 10) := one_le_pow₀ hK₀1
    calc (2 : ℝ) ^ k * 8 = 8 * 2 ^ k * 1 := by ring
      _ ≤ 8 * 2 ^ k * K₀ ^ (k + 10) := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hε2k : ε * Ω ^ (k + 25) * 2 ^ k ≤ 1 / 8 := by
    have h := (mul_le_mul_of_nonneg_left hK8' hεΩ).trans htiny'
    have e : ε * Ω ^ (k + 25) * (2 ^ k * 8) = 8 * (ε * Ω ^ (k + 25) * 2 ^ k) := by ring
    rw [e] at h
    linarith only [h]
  have hvi : ∀ x, yl ≤ (Gb x x).im := fun x => (hPx x).2.2.2.2.2.1
  have hεyl : ε ≤ yl := by
    have h1 : ε * Ω ≤ 1 / 8 := by
      have h5 := pow_le_pow_right₀ hΩ1 (by omega : 1 ≤ k + 25)
      have h6 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      calc ε * Ω = ε * Ω ^ 1 * 1 := by ring
        _ ≤ ε * Ω ^ (k + 25) * 2 ^ k :=
          mul_le_mul (mul_le_mul_of_nonneg_left h5 hε0) h6 zero_le_one hεΩ
        _ ≤ 1 / 8 := hε2k
    refine le_trans ?_ hylL
    rw [le_div_iff₀ (by positivity)]
    linarith only [h1]
  have hρΩ : ∀ a b, d.rho a b ≤ Ω := fun a b => by
    unfold RespData.rho
    have h1 := rootCorrect_torus_le a b
    have h2 : Real.sqrt d.h ≤ 1 := Real.sqrt_le_one.mpr hh1
    calc (torusDist a b : ℝ) * Real.sqrt d.h ≤ l * 1 :=
          mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
      _ ≤ Ω := by rw [mul_one]; exact hlΩ
  have hcolb : ∀ x, ∀ j ≤ k, wNorm 4 d.mass (fun a => (((1 + d.rho a x) ^ j : ℝ) : ℂ) *
      ((Rmat d * Gb) *ᵥ Pi.single x 1) a) ≤ (Real.sqrt 2 * D j + 1 / 4) *
        Real.sqrt (Gb x x).im := fun x j hj =>
    afterJump_colb d cg hc Gb Gp hGs hGps k D hD0 Ω ε yl hΩ1 hε0 hcard hcl hRy hρΩ hrest hvi
      hylL hyl1 hεyl hε2k (fun x j hj => by
        have h := (hPx x).1 j (by omega)
        rw [hD]
        exact h) x j hj
  -- (10.11), first line
  have hCb' : ∀ I K (w : Site l → ℂ), (∀ a ∉ Probe.cellSet cg K, w a = 0) →
      wNorm 4 d.mass (projOn (Probe.cellSet cg I) *ᵥ ((Rmat d * Gb * Rmat d) *ᵥ w)) ≤
        L * rootFixed_P cg (k + 10) I K * wNorm (4 / 3) d.mass w := by
    rw [hL]
    exact hCb
  have hB0 : ∀ j, 0 ≤ Real.sqrt 2 * D j + 1 / 4 := fun j => by have := hD0 j; positivity
  have hs2 : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hrow : ∀ j ≤ k, ∀ x, ∑ b, ds.mass b * ds.rho x b ^ (2 * (2 * j)) * ds.D x b ^ 2 ≤
      4 * (3 * D j + 1) ^ 4 := fun j hj x => by
    refine (afterJump_part1 d ds cg hdsm hdsβ hm hβ hy hys hdsGs hox hoy hκp hcomp Gb hGb k L r
      hL0.le hr0 hCb' dst hloc hPd hdsG hsmB (fun x => by linarith only [(hyc x).1]) _ hB0 hcolb
      j hj x).trans ?_
    have h1 : 2 * (Real.sqrt 2 * D j + 1 / 4) ≤ 3 * D j + 1 := by
      have := mul_le_mul_of_nonneg_right hs2 (hD0 j)
      linarith only [this, hD0 j]
    have h2 : 0 ≤ 2 * (Real.sqrt 2 * D j + 1 / 4) := by have := hB0 j; positivity
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h2 h1 4) (by norm_num)
  have hJ2 : ∀ j ≤ k, ds.J (2 * j) ≤ 4 * (3 * Cj₀ j * (1 + S j) ^ (2 * j + 6) + 1) ^ 4 :=
    fun j hj => by
    have e : 3 * Cj₀ j * (1 + S j) ^ (2 * j + 6) = 3 * D j := by rw [hD]; ring
    rw [e]
    exact ciSup_le fun x => hrow j hj x
  -- (10.11), second line
  have hrs : ∀ (U : Finset (Site l)) a, Probe.rhoSet ds U a = Probe.rhoSet d U a :=
    fun _ _ => rfl
  have hCs : ds.Cᵀ = ds.C := by
    ext a b
    have e : ds.G b a = ds.G a b := by
      conv_lhs => rw [← hdsGs]
      rfl
    simp only [transpose_apply, RespData.C, of_apply, e]
    ring
  have hcs : ∀ a, 0 < ds.mass a := fun a => by
    have := hys a
    unfold RespData.mass
    change 0 < d.h * ds.y a ^ 2
    positivity
  have hW2 : ∀ (U : Finset (Site l)) (v : Site l → ℂ), (∀ a ∉ U, v a = 0) →
      wNorm 4 d.mass (fun a => (((1 + Probe.rhoSet d U a) ^ k : ℝ) : ℂ) *
        ((Rmat d * ds.G * Rmat d) *ᵥ v) a) ≤ Ak * wNorm (4 / 3) d.mass v := fun U v hv => by
    rw [hdsG, hAk, hΛ]
    exact afterJump_part2 d cg hm hβ hy hox hoy hκp hcomp Gb hGb k L r hL0.le hr0 hCb' dst hloc hPd
      hsmA U v hv
  have hA0 : ∀ (U : Finset (Site l)) (v : Site l → ℂ), (∀ a ∉ U, v a = 0) →
      wNorm 4 d.mass ((Rmat d * ds.G * Rmat d) *ᵥ v) ≤ Ak * wNorm (4 / 3) d.mass v :=
    fun U v hv => by
    refine le_trans (transferSquares_w4_mono d.mass hc _ _ fun a => ?_) (hW2 U v hv)
    rw [norm_mul, Complex.norm_real]
    have h0 := afterJump_rhoSet_nonneg d U a
    have h1 : 1 ≤ (1 + Probe.rhoSet d U a) ^ k := one_le_pow₀ (by linarith only [h0])
    rw [Real.norm_of_nonneg (by linarith only [h1])]
    exact le_mul_of_one_le_left (norm_nonneg _) h1
  have hconc2 : ∀ U : Finset (Site l), U.Nonempty →
      WeightedOpLe ds U (fun a => (1 + Probe.rhoSet ds U a) ^ k) ds.C Ak ∧
      WeightedOpLe ds U (fun a => (1 + Probe.rhoSet ds U a) ^ k) ds.Cᴴ Ak := fun U _ => by
    have h := afterJump_transfer d ds hdsm hdsβ hm hβ hy hys U
      (fun a => (1 + Probe.rhoSet ds U a) ^ k) Ak (fun v hv => hW2 U v hv)
    exact ⟨h, afterJump_adj ds hCs U _ Ak h⟩
  -- (10.12): Combes–Thomas at the restored root
  have hy₀ν : ∀ x, Real.exp (-(7 * τ * T)) ≤ (ν' x).im := fun x => by
    have h1 := hcrude x
    have h3 := hys x
    have h2 : (ds.y x)⁻¹ ≤ Real.exp (7 * τ * T) := by
      rw [← one_div]
      linarith only [h1, norm_nonneg (ds.ν x)]
    rw [Real.exp_neg]
    exact (inv_le_comm₀ (Real.exp_pos _) h3).2 h2
  set y₀ : ℝ := Real.exp (-(7 * τ * T)) with hy₀
  have hy₀0 : 0 < y₀ := Real.exp_pos _
  have hy₀1 : y₀ ≤ 1 := Real.exp_le_one_iff.2 (by
    have : 0 ≤ τ * T := mul_nonneg hτ.le hT0
    linarith only [this])
  set Kp : ℝ := d.m ^ Cpol with hKp
  have hKp1 : 1 ≤ Kp := Real.one_le_rpow hm1 hCpol.le
  have hβy : d.β * y₀ ≤ 8 * Kp := by
    have := mul_le_mul hβ1 hy₀1 hy₀0.le zero_le_one
    linarith only [this, hKp1]
  have hdec := afterJump_decay (E := E) hH hΔr hβ hy₀0 hy₀ν (by linarith only [hKp1]) hβy hHr hΔh
  set σ : ℝ := d.β * y₀ / (8 * Kp ^ 2) with hσ
  have hσ0 : 0 ≤ σ := by positivity
  have hN8 : (1 : ℝ) ≤ 8 * (N' : ℝ) := by
    have : (1 : ℝ) ≤ N' := by
      rw [hN']
      push_cast
      linarith only [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    linarith only [this]
  have hct := afterJump_ctexp T τ d.m Cpol N' hm1 hτ1 hCpol hN8 (hCT _ hClN)
  have hbsh := afterJump_bsh d T hm hβT
  have hkey : (N' : ℝ) * X ≤ σ * (Real.exp (7 * T / 4) / Real.sqrt d.h) := by
    have e : σ * (Real.exp (7 * T / 4) / Real.sqrt d.h) =
        d.β / Real.sqrt d.h * y₀ * Real.exp (7 * T / 4) / (8 * Kp ^ 2) := by
      rw [hσ]
      field_simp
    rw [e, hbsh, le_div_iff₀ (by positivity), hX]
    calc (N' : ℝ) * Real.exp T * (8 * Kp ^ 2) = 8 * N' * Kp ^ 2 * Real.exp T := by ring
      _ ≤ _ := hct
  have hM : 2 / (d.β * y₀) ≤ 2 * Ω ^ 3 := by
    have hX0 : 0 < X := by rw [hX]; exact Real.exp_pos T
    have h1 : Real.exp (-T) ≤ y₀ := Real.exp_le_exp.2 (by
      have : τ * T ≤ T / 1000 := by
        have := mul_le_mul_of_nonneg_right hτ1 hT0
        linarith only [this]
      linarith only [this, hT0])
    have h2 : Real.exp (-T) * X = 1 := by rw [hX, ← Real.exp_add]; simp
    have h3 : 1 ≤ d.β * y₀ * X ^ 3 := by
      rw [hβT]
      have h4 : Real.exp (-T) / d.m * y₀ * X ^ 3 ≥ Real.exp (-T) / d.m * Real.exp (-T) * X ^ 3 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
      have h5 : Real.exp (-T) / d.m * Real.exp (-T) * X ^ 3 = X / d.m := by
        rw [show Real.exp (-T) / d.m * Real.exp (-T) * X ^ 3 =
          (Real.exp (-T) * X) ^ 2 * X / d.m by ring, h2]
        ring
      have h6 : 1 ≤ X / d.m := by rw [le_div_iff₀ hm]; linarith only [hmX]
      linarith only [h4, h5, h6]
    rw [div_le_iff₀ (by positivity)]
    have h7 : X ^ 3 ≤ Ω ^ 3 := pow_le_pow_left₀ hX0.le hXΩ 3
    have h8 : 0 ≤ d.β * y₀ := by positivity
    nlinarith only [h3, h7, h8]
  have hGfar : ∀ a b, Real.exp (7 * T / 4) < d.rho a b →
      ‖ds.G a b‖ ≤ 2 * Ω ^ 3 / Ω ^ (4 * k + 20) := fun a b hab => by
    have h := afterJump_farG d ds.G σ (2 / (d.β * y₀)) (Real.exp (7 * T / 4)) ((N' : ℝ) * X)
      hσ0 hh hdec hkey a b hab
    have e : Real.exp ((N' : ℝ) * X) = Ω ^ (4 * k + 20) := by
      rw [Real.exp_natCast_mul, hΩ, hN']
    rw [e] at h
    exact h.trans (div_le_div_of_nonneg_right hM (by positivity))
  have hAfar : ∀ a b, Real.exp (7 * T / 4) < d.rho a b →
      ‖(Rmat d * ds.G * Rmat d) a b‖ ≤ 2 * Ω ^ 4 / Ω ^ (4 * k + 20) := fun a b hab => by
    refine (afterJump_farA d ds.G Ω hΩ1 hRy a b).trans ?_
    calc Ω * ‖ds.G a b‖ ≤ Ω * (2 * Ω ^ 3 / Ω ^ (4 * k + 20)) :=
          mul_le_mul_of_nonneg_left (hGfar a b hab) hΩ0.le
      _ = 2 * Ω ^ 4 / Ω ^ (4 * k + 20) := by ring
  have hk1 : 1 ≤ k := by omega
  have hX' : Real.exp T = X := hX.symm
  have hT32 : 32 * (k : ℝ) ≤ T := hClk.trans hTC
  have hXε : Ebig ≤ ε₁ * X := by
    have h1 : Ebig / ε₁ ≤ X := (hClE.trans hTC).trans hXT
    rw [div_le_iff₀ hε₁] at h1
    linarith only [h1]
  have hX0 : 0 < X := by rw [hX]; exact Real.exp_pos T
  have hco1 : (Ak + 2 ^ (4 * k + 1)) / X ≤ ε₁ := by
    rw [div_le_iff₀ hX0]
    have : Ak + 2 ^ (4 * k + 1) ≤ Ebig := by rw [hEbig]; linarith only [hJ00]
    linarith only [this, hXε]
  have hco2 : 2 * Ak + 2 ^ (4 * k + 1) / X ≤ 2 * Ak + 1 := by
    have : (2 : ℝ) ^ (4 * k + 1) / X ≤ 1 := by
      rw [div_le_one hX0]
      exact (hCl2.trans hTC).trans hXT
    linarith only [this]
  have hconc4 : ∀ U : Finset (Site l), U.Nonempty →
      ∀ S ∈ ({ds.C, ds.Cᴴ} : Set (Matrix (Site l) (Site l) ℂ)),
      WeightedOpLe ds U (fun a => (Real.exp (-(2 * T)) * Probe.rhoSet ds U a) ^ (4 * k)) S ε₁ ∧
      WeightedOpLe ds U (fun a => (1 + Real.exp (-(2 * T)) * Probe.rhoSet ds U a) ^ (4 * k)) S
        (2 * Ak + 1) := fun U hU S hS => by
    have h3 := fun v hv => afterJump_part3op d hc Ω X T k hk1 hΩ1 hXΩ hX' hT32 hcard hcl hρΩ
      (Rmat d * ds.G * Rmat d) Ak hAfar U hU (hA0 U) v hv
    have hw1 := afterJump_transfer d ds hdsm hdsβ hm hβ hy hys U
      (fun a => (Real.exp (-(2 * T)) * Probe.rhoSet ds U a) ^ (4 * k)) ε₁ (fun v hv =>
        (h3 v hv).1.trans (mul_le_mul_of_nonneg_right hco1 (transferSquares_wp_nonneg _ _ hc _)))
    have hw2 := afterJump_transfer d ds hdsm hdsβ hm hβ hy hys U
      (fun a => (1 + Real.exp (-(2 * T)) * Probe.rhoSet ds U a) ^ (4 * k)) (2 * Ak + 1)
      (fun v hv => (h3 v hv).2.trans
        (mul_le_mul_of_nonneg_right hco2 (transferSquares_wp_nonneg _ _ hc _)))
    rcases hS with rfl | hS
    · exact ⟨hw1, hw2⟩
    · rw [Set.mem_singleton_iff] at hS
      subst hS
      exact ⟨afterJump_adj ds hCs U _ ε₁ hw1, afterJump_adj ds hCs U _ _ hw2⟩
  -- (10.12), first line
  have hJ0row : ∀ a, ∑ b, ds.mass b * ds.D a b ^ 2 ≤ J0 := fun a => by
    have h := hrow 0 (Nat.zero_le _) a
    simp only [mul_zero, pow_zero, mul_one] at h
    rw [hJ0]
    exact h
  have hyΩ : ∀ a, 1 / ds.y a ≤ Ω := fun a => by
    have h1 := hcrude a
    have h2 : Real.exp (7 * τ * T) ≤ X := by
      rw [hX]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_right hτ1 hT0
      linarith only [this, hT0]
    linarith only [h1, h2, hXΩ, norm_nonneg (ds.ν a)]
  have hconc3 : Real.exp (-(2 * T)) ^ (16 * k) * ds.J (8 * k) ≤ ε₁ := by
    refine (afterJump_part3J ds (fun a => (hcs a).le) Ω X T J0 k hk1 hΩ1 hXΩ hX' hT0 hcard hJ00
      hJ0row (fun a b hab => afterJump_farJ ds hm hβ hys Ω k hΩ1 (hmX.trans hXΩ) hβ1 hyΩ a b
        (hρΩ a b) (hGfar a b hab))).trans ?_
    rw [div_le_iff₀ hX0]
    have h2 : (0 : ℝ) ≤ 2 ^ (4 * k + 1) := by positivity
    have : J0 + 16 ≤ Ebig := by rw [hEbig]; linarith only [hAk0, h2]
    linarith only [this, hXε]
  exact ⟨hJ2, hconc2, hconc3, hconc4⟩

/-- §10.2.1 Conclusions, (10.9)–(10.12), with the trace-norm
charge `κ` in place of the rank: `C_j` (so `D_j = C_j(1+S_j)^{2j+6}`) before `k, S`; `A′_k`
before `ρ₀, q, H_n`; the restored matrix has a unique positive root, and the conclusions hold
there.
On a grid whose arcs are labelled in cyclic order. -/
theorem transfer_root (κm κp clo chi : ℝ) (hκ : 0 < κm ∧ κm ≤ κp) (hc : 0 < clo ∧ clo ≤ chi) :
    ∃ Cj : ℕ → ℝ, (∀ j, 0 < Cj j) ∧
    ∀ (k : ℕ) (S : ℕ → ℝ), 120 ≤ k → Monotone S → (∀ j, 1 ≤ S j) →
    ∀ An : ℝ, 0 < An → ∃ Ak : ℝ, 0 < Ak ∧
    ∀ ρ₀ q Hn b τ α Cpol cvol ε₁ : ℝ, 0 < ρ₀ → 0 ≤ q → q < 1 → 0 < Hn → 0 < b → b ≤ 1 / 200 →
      0 < τ → τ ≤ min (b / 200) (1 / (1000 * ((k : ℝ) + 15))) → 0 < α → α ≤ τ / 100 →
      0 < Cpol → 0 < cvol → cvol ≤ 1 → 0 < ε₁ →
    ∃ C s Clog m₀ : ℝ, 0 < C ∧ 0 < s ∧
    ∀ (l : ℕ) [NeZero l] (H Δall : Matrix (Site l) (Site l) ℂ) (E : ℝ) (d : RespData l)
      (cg : CellGrid l) (Δc : Fin cg.k₁ × Fin cg.k₂ → Matrix (Site l) (Site l) ℂ)
      (Sc : Fin cg.k₁ × Fin cg.k₂ → Finset (Site l)) (T κ : ℝ),
      m₀ ≤ d.m → Clog * Real.log (Real.exp 1 * d.m) ≤ T →
      T ≤ pVol l / 100 → pVol l ≤ cvol * d.m →
      TransferHyp H E d cg Δall Δc Sc κm κp clo chi k S q Hn An b τ α T (d.m ^ Cpol) κ →
      (∀ t : ZMod l, (cg.cx (t + 1)).val = (cg.cx t).val ∨
        (cg.cx (t + 1)).val = ((cg.cx t).val + 1) % cg.k₁) →
      (∀ t : ZMod l, (cg.cy (t + 1)).val = (cg.cy t).val ∨
        (cg.cy (t + 1)).val = ((cg.cy t).val + 1) % cg.k₂) →
      (1 ≤ κ ∨ (κ = 0 ∧ Δall = 0)) → κ / d.m ≤ s →
      (∃! ν' : Site l → ℂ, IsPositiveRoot (H + Δall) E d.β ν') ∧
      ∀ ν' : Site l → ℂ, IsPositiveRoot (H + Δall) E d.β ν' →
        TransferConcl cg d (restored H Δall E d ν') k C (κ / d.m) ρ₀ τ T
          (fun j => Cj j * (1 + S j) ^ (2 * j + 6)) Ak ε₁ := by
  obtain ⟨Cj, hCj, hAJ⟩ := after_jump κm κp clo chi hκ hc
  refine ⟨Cj, hCj, ?_⟩
  intro k S hk hSm hS1 An hAn
  obtain ⟨Ak, hAk, hAJ'⟩ := hAJ k S hk hSm hS1 An hAn
  refine ⟨Ak, hAk, ?_⟩
  intro ρ₀ q Hn b τ α Cpol cvol ε₁ hρ₀ hq hq1 hHn hb hb1 hτ hτb hα hατ hCpol hcvol hcvol1 hε₁
  obtain ⟨C₁, s₁, Clog₁, m₁, hC₁, hs₁, hR⟩ := root_correct κm κp clo chi hκ hc k S hk hSm hS1 ρ₀
    q Hn An b τ α Cpol cvol hρ₀ hq hq1 hHn hAn hb hb1 hτ hτb hα hατ hCpol hcvol hcvol1
  obtain ⟨C₂, s₂, Clog₂, m₂, hC₂, hs₂, hF⟩ := transfer_form κm κp clo chi hκ hc k S hk hSm hS1 q
    Hn An b τ α Cpol cvol hq hq1 hHn hAn hb hb1 hτ hτb hα hατ hCpol hcvol hcvol1
  obtain ⟨s₃, Clog₃, m₃, hs₃, hJ⟩ := hAJ' q Hn b τ α Cpol cvol ε₁ hq hq1 hHn hb hb1 hτ hτb hα
    hατ hCpol hcvol hcvol1 hε₁
  refine ⟨max C₁ C₂, min s₁ (min s₂ s₃), max Clog₁ (max Clog₂ (max Clog₃ 0)),
    max m₁ (max m₂ (max m₃ 1)), lt_max_of_lt_left hC₁, lt_min hs₁ (lt_min hs₂ hs₃), ?_⟩
  intro l _ H Δall E d cg Δc Sc T κ hm₀ hT hTvol hvol hTH hox hoy hκ01 hκs
  have hm1 : 1 ≤ d.m := le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) hm₀))
  have hm : 0 < d.m := by linarith
  have hlog : 0 ≤ Real.log (Real.exp 1 * d.m) := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hm.ne', Real.log_exp]
    have := Real.log_nonneg hm1
    linarith
  have hCT : ∀ C', C' ≤ max Clog₁ (max Clog₂ (max Clog₃ 0)) →
      C' * Real.log (Real.exp 1 * d.m) ≤ T := fun C' h =>
    le_trans (mul_le_mul_of_nonneg_right h hlog) hT
  have hκ0 : 0 ≤ κ := by
    rcases hκ01 with h | h
    · linarith
    · rw [h.1]
  have hρ0 : 0 ≤ κ / d.m := by positivity
  have hR' := hR l H Δall E d cg Δc Sc T κ (le_trans (le_max_left _ _) hm₀)
    (hCT _ (le_max_left _ _)) hTvol hvol hTH hox hoy hκ01 (hκs.trans (min_le_left _ _))
  refine ⟨hR'.1, fun ν' hν' => ?_⟩
  have h1 := hR'.2 ν' hν'
  have h2 := hF l H Δall E d cg Δc Sc T κ
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hm₀))
    (hCT _ (le_trans (le_max_left _ _) (le_max_right _ _))) hTvol hvol hTH hox hoy hκ01
    (hκs.trans ((min_le_right _ _).trans (min_le_left _ _))) ν' hν'
  have h3 := hJ l H Δall E d cg Δc Sc T κ
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm₀)))
    (hCT _ (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
    hTvol hvol hTH hox hoy hκ01 (hκs.trans ((min_le_right _ _).trans (min_le_right _ _))) ν' hν'
  dsimp only at h1 h2 h3
  obtain ⟨-, -, -, hloc, hQ, hK, hop, hsq, hcr, hsqW⟩ := h1
  obtain ⟨hJ1, hW, hJ8, hW8⟩ := h3
  have hC1 : C₁ * (κ / d.m) ≤ max C₁ C₂ * (κ / d.m) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hρ0
  have hC2 : C₂ * (κ / d.m) ≤ max C₁ C₂ * (κ / d.m) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hρ0
  have hC10 : 0 ≤ C₁ * (κ / d.m) := by positivity
  have hβ : 0 < d.β := by
    obtain ⟨-, -, -, -, hβT, -⟩ := hTH
    rw [hβT]
    positivity
  have hms : ∀ a, 0 ≤ (restored H Δall E d ν').mass a := fun a => by
    unfold RespData.mass RespData.h
    change 0 ≤ d.β / d.m * _
    positivity
  refine ⟨rootCorrect_loc_mono hC10 hC1 hloc, afterJump_grid_mono cg _ _ hC10 hC1 hQ,
    afterJump_grid_mono cg _ _ hC10 hC1 hK, rootFixed_op_mono hC10 hC1 hop,
    fun I => (hsq I).trans (pow_le_pow_left₀ hC10 hC1 2), hcr,
    fun x₀ y₀ R hR => (hsqW x₀ y₀ R hR).trans
      (mul_le_mul_of_nonneg_right hC1 (Nat.cast_nonneg _)),
    fun f => (h2 f).trans (mul_le_mul_of_nonneg_right hC2
      (afterJump_form_nonneg cg _ f hms)), hJ1, hW, hJ8, hW8⟩

end Pins

section Bridge

/-- `c_a D_ab c_b = |C_ab|²/𝔪` at positive data: the Laplacian of the spatial data of a response
datum is its Laplacian (5.9). -/
theorem afterJump_lap (r : RespData l) (hm : 0 < r.m) (hβ : 0 < r.β) (hy : ∀ a, 0 < r.y a) :
    (SpatialData.ofResp r).Lap = r.Lap := by
  have hh : 0 < r.h := div_pos hβ hm
  have hc : ∀ a, r.mass a ≠ 0 := fun a => by
    have := hy a
    unfold RespData.mass
    positivity
  ext a b
  simp only [SpatialData.Lap, SpatialData.ofResp, RespData.Lap, Matrix.sub_apply, of_apply,
    RespData.T0, RespData.D]
  congr 1
  field_simp [hc a, hc b, hm.ne']

/-- §10.3.2, the transfer side: (10.9) and (10.10) give (6.2)
with `λ = C_*ρ` and (6.22) with `2C_*ρ`. -/
theorem transfer_returnHyp (cg : CellGrid l) (d ds : RespData l) (k : ℕ)
    (C ρ ρ₀ τ T Ak ε₁ : ℝ) (Dc : ℕ → ℝ) (h : TransferConcl cg d ds k C ρ ρ₀ τ T Dc Ak ε₁)
    (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a) (hys : ∀ a, 0 < ds.y a)
    (hmm : ds.m = d.m) (hββ : ds.β = d.β) (hC : 0 ≤ C * ρ) :
    cg.ReturnHyp (SpatialData.ofResp d) (SpatialData.ofResp ds) (C * ρ) ∧
      cg.ReturnFieldHyp d ds (2 * (C * ρ)) := by
  obtain ⟨h1, -, -, h4, h5, -, -, h8, -⟩ := h
  have hhs : ds.h = d.h := by simp only [RespData.h, hmm, hββ]
  have hh : 0 ≤ d.h := (div_pos hβ hm).le
  have hcell : ∀ (I : Fin cg.k₁ × Fin cg.k₂) (f : Site l → ℝ),
      (∑ a, if cg.cell a = I then f a else 0) = ∑ a ∈ Probe.cellSet cg I, f a := fun I f => by
    rw [Probe.cellSet, Finset.sum_filter]
  refine ⟨⟨fun I => ?_, fun f => ?_⟩, ⟨C * ρ, C * ρ, by linarith, fun I => ?_, h4⟩⟩
  · change Real.sqrt (∑ a, if cg.cell a = I then
      (Real.sqrt (ds.mass a) - Real.sqrt (d.mass a)) ^ 2 else 0) ≤ C * ρ
    rw [hcell, ← Real.sqrt_sq hC]
    exact Real.sqrt_le_sqrt (h5 I)
  · have e1 := afterJump_lap d hm hβ hy
    have e2 := afterJump_lap ds (by rw [hmm]; exact hm) (by rw [hββ]; exact hβ) hys
    simp only [SpatialData.energy, e1, e2]
    exact h8 f
  · rw [hhs, hcell, ← Real.sqrt_mul hh, ← Real.sqrt_sq hC]
    refine Real.sqrt_le_sqrt (le_trans (le_of_eq ?_) (h1 I))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt hh]

end Bridge

end Anderson2D.Return

namespace Anderson2D.Return

open Anderson2D.Host

set_option maxHeartbeats 1000000 in
-- the proof assembles the constants and the passages of §10.2.4 in one declaration
/-- (10.11) and (10.12) at the restored root with `C_log` fixed before the operator bound `A_n`
(§10.2.4 [sc-B20-4]); `A′_k`, `s` and the threshold `m₀` after `A_n`; the high-order tolerance
`ε₁` at `δ_T = e^{−2T}`. On a grid whose arcs are labelled in cyclic order. -/
theorem after_jump' (κm κp clo chi : ℝ) (hκ : 0 < κm ∧ κm ≤ κp) (hc : 0 < clo ∧ clo ≤ chi) :
    ∃ Cj : ℕ → ℝ, (∀ j, 0 < Cj j) ∧
    ∀ (k : ℕ) (S : ℕ → ℝ), 120 ≤ k → Monotone S → (∀ j, 1 ≤ S j) →
    ∀ q Hn b τ α Cpol cvol ε₁ : ℝ, 0 ≤ q → q < 1 → 0 < Hn → 0 < b → b ≤ 1 / 200 → 0 < τ →
      τ ≤ min (b / 200) (1 / (1000 * ((k : ℝ) + 15))) → 0 < α → α ≤ τ / 100 → 0 < Cpol →
      0 < cvol → cvol ≤ 1 → 0 < ε₁ →
    ∃ Clog : ℝ, 1 ≤ Clog ∧ ∀ An : ℝ, 0 < An → ∃ Ak s m₀ : ℝ, 0 < Ak ∧ 0 < s ∧
    ∀ (l : ℕ) [NeZero l] (H Δall : Matrix (Site l) (Site l) ℂ) (E : ℝ) (d : RespData l)
      (cg : Spatial.CellGrid l) (Δc : Fin cg.k₁ × Fin cg.k₂ → Matrix (Site l) (Site l) ℂ)
      (Sc : Fin cg.k₁ × Fin cg.k₂ → Finset (Site l)) (T κ : ℝ),
      m₀ ≤ d.m → Clog * Real.log (Real.exp 1 * d.m) ≤ T →
      T ≤ pVol l / 100 → pVol l ≤ cvol * d.m →
      TransferHyp H E d cg Δall Δc Sc κm κp clo chi k S q Hn An b τ α T (d.m ^ Cpol) κ →
      (∀ t : ZMod l, (cg.cx (t + 1)).val = (cg.cx t).val ∨
        (cg.cx (t + 1)).val = ((cg.cx t).val + 1) % cg.k₁) →
      (∀ t : ZMod l, (cg.cy (t + 1)).val = (cg.cy t).val ∨
        (cg.cy (t + 1)).val = ((cg.cy t).val + 1) % cg.k₂) →
      (1 ≤ κ ∨ (κ = 0 ∧ Δall = 0)) → κ / d.m ≤ s →
      ∀ ν' : Site l → ℂ, IsPositiveRoot (H + Δall) E d.β ν' →
        let ds := restored H Δall E d ν'
        (∀ j ≤ k, ds.J (2 * j) ≤ 4 * (Cj j * (1 + S j) ^ (2 * j + 6) + 1) ^ 4) ∧
        (∀ U : Finset (Site l), U.Nonempty →
          WeightedOpLe ds U (fun a => (1 + Probe.rhoSet ds U a) ^ k) ds.C Ak ∧
          WeightedOpLe ds U (fun a => (1 + Probe.rhoSet ds U a) ^ k) ds.Cᴴ Ak) ∧
        Real.exp (-(2 * T)) ^ (16 * k) * ds.J (8 * k) ≤ ε₁ ∧
        ∀ U : Finset (Site l), U.Nonempty →
          ∀ S ∈ ({ds.C, ds.Cᴴ} : Set (Matrix (Site l) (Site l) ℂ)),
          WeightedOpLe ds U (fun a => (Real.exp (-(2 * T)) * Probe.rhoSet ds U a) ^ (4 * k)) S
            ε₁ ∧
          WeightedOpLe ds U (fun a => (1 + Real.exp (-(2 * T)) * Probe.rhoSet ds U a) ^ (4 * k))
            S (2 * Ak + 1) := by
  obtain ⟨Cj₀, Cgeo, hCjg, hTP⟩ := transfer_patch' κm κp clo chi hκ hc
  have hRC := root_correct' κm κp clo chi hκ hc
  have hκm : 0 < κm := hκ.1
  have hκp : 0 ≤ κp := by linarith [hκ.2]
  refine ⟨fun j => 3 * Cj₀ j, fun j => by have := (hCjg j).1; positivity, ?_⟩
  intro k S hk hSm hS1 q Hn b τ α Cpol cvol ε₁ hq hq1 hHn hb hb1 hτ hτb hα hατ hCpol hcvol hcvol1
    hε₁
  obtain ⟨Clog₀, hRA⟩ := hRC k S hk hSm hS1 1 q Hn b τ α Cpol cvol one_pos hq hq1 hHn hb hb1 hτ
    hτb hα hατ hCpol hcvol hcvol1
  obtain ⟨Clog₁, hPA⟩ := hTP k S hk hSm hS1 q Hn b τ α Cpol cvol hq hq1 hHn hb hb1 hτ hτb hα hατ
    hCpol hcvol hcvol1
  have hτ1 : τ ≤ 1 / 1000 := by
    have h1 := (le_min_iff.1 hτb).2
    have h2 : 1 / (1000 * ((k : ℝ) + 15)) ≤ 1 / 1000 :=
      one_div_le_one_div_of_le (by norm_num) (by
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        nlinarith)
    linarith
  set K₀ : ℝ := 1 + (1 + κp) / κm with hK₀
  have hK₀1 : 1 ≤ K₀ := by
    have : 0 ≤ (1 + κp) / κm := by positivity
    linarith
  set D : ℕ → ℝ := fun j => Cj₀ j * (1 + S j) ^ (2 * j + 6) with hD
  have hD0 : ∀ j, 0 ≤ D j := fun j => by
    have := (hCjg j).1
    have := hS1 j
    simp only [hD]
    positivity
  set J0 : ℝ := 4 * (3 * D 0 + 1) ^ 4 with hJ0
  have hJ00 : 0 ≤ J0 := by positivity
  set N' : ℕ := 4 * k + 20 with hN'
  set a₀ : ℝ := 1 / (8 * 2 ^ k * K₀ ^ (k + 10)) with ha₀
  have ha₀0 : 0 < a₀ := by positivity
  have hlogN : 0 ≤ Real.log (8 * (N' : ℝ)) :=
    Real.log_nonneg (by
      have : (1 : ℝ) ≤ N' := by
        rw [hN']
        push_cast
        linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      linarith)
  set Clog : ℝ := max Clog₀ 0 + max Clog₁ 0 + 1 + Cpol / α + 71 / (100 * τ) +
    (((k + 25 : ℕ) : ℝ) + |Real.log a₀|) + 32 * k + (5 * Real.log (8 * (N' : ℝ)) + 10 * Cpol) +
    2 ^ (4 * k + 1) with hClog
  have hCl0 : 0 ≤ max Clog₀ 0 := le_max_right _ _
  have hCl1 : 0 ≤ max Clog₁ 0 := le_max_right _ _
  have hCl2 : 0 ≤ Cpol / α := by positivity
  have hCl3 : 0 ≤ 71 / (100 * τ) := by positivity
  have hCl4 : 0 ≤ ((k + 25 : ℕ) : ℝ) + |Real.log a₀| := by positivity
  have hCl5 : (0 : ℝ) ≤ 32 * k := by positivity
  have hCl6 : 0 ≤ 5 * Real.log (8 * (N' : ℝ)) + 10 * Cpol := by positivity
  have hCl7 : (0 : ℝ) ≤ 2 ^ (4 * k + 1) := by positivity
  have hClog1 : 1 ≤ Clog := by linarith
  refine ⟨Clog, hClog1, ?_⟩
  intro An hAn
  set L₀ : ℝ := Cgeo (k + 10) * (1 + An + Cj₀ (k + 10) * (1 + S (k + 10)) ^ (2 * (k + 10) + 6))
    with hL₀
  have hL₀0 : 0 ≤ L₀ := by
    have := (hCjg (k + 10)).1
    have := (hCjg (k + 10)).2
    have := hS1 (k + 10)
    positivity
  set L : ℝ := L₀ + 1 with hL
  have hL0 : 0 < L := by positivity
  set Λ : ℝ := (1 + κp) ^ k with hΛ
  have hΛ1 : 1 ≤ Λ := one_le_pow₀ (by linarith)
  set Ak : ℝ := 16 * (Λ * (2 * L)) with hAk
  have hAk0 : 0 < Ak := by positivity
  set Ebig : ℝ := J0 + 16 + Ak + 2 ^ (4 * k + 1) with hEbig
  have hEbig0 : 0 ≤ Ebig := by positivity
  obtain ⟨C₀, s₀, m₀', hC₀, hs₀, hR⟩ := hRA An hAn
  obtain ⟨C₁, s₁, m₁, hC₁, hs₁, hP⟩ := hPA An hAn
  set s : ℝ := min s₀ (min s₁ (min (1 / (2 * L * C₀ * (2 ^ (k + 10) * 32)))
    (1 / (32 * Λ * L * C₀)))) with hs
  have hs0 : 0 < s := lt_min hs₀ (lt_min hs₁ (lt_min (by positivity) (by positivity)))
  refine ⟨Ak, s, max (max m₀' m₁) (max 1 (Real.exp (Ebig / ε₁))), hAk0, hs0, ?_⟩
  have hsC₀ : s ≤ s₀ := min_le_left _ _
  have hsC₁ : s ≤ s₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hsA : s ≤ 1 / (2 * L * C₀ * (2 ^ (k + 10) * 32)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsB : s ≤ 1 / (32 * Λ * L * C₀) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hClC₀ : Clog₀ ≤ Clog := by linarith [le_max_left Clog₀ 0]
  have hClC₁ : Clog₁ ≤ Clog := by linarith [le_max_left Clog₁ 0]
  have hClP : Cpol / α ≤ Clog := by linarith
  have hCl71 : 71 / (100 * τ) ≤ Clog := by linarith
  have hClt : ((k + 25 : ℕ) : ℝ) + |Real.log a₀| ≤ Clog := by linarith
  have hClk : 32 * (k : ℝ) ≤ Clog := by linarith
  have hClN : 5 * Real.log (8 * (N' : ℝ)) + 10 * Cpol ≤ Clog := by linarith
  have hCl2 : (2 : ℝ) ^ (4 * k + 1) ≤ Clog := by linarith
  clear_value L₀ L Λ Ak K₀ D J0 N' a₀ Ebig Clog s
  intro l _ H Δall E d cg Δc Sc T κ hm₀ hT hTvol hvol hTH hox hoy hκ01 hκs ν' hν'
  obtain ⟨hH, hroot, hG, hm, hβT, hcomp, hmass, hpre, hΔr, hHr, hΔh, hpatch, -, -⟩ := id hTH
  obtain ⟨hQ, hcap, hJ, -⟩ := hpre
  have hm1 : 1 ≤ d.m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm₀
  have hlog : 1 ≤ Real.log (Real.exp 1 * d.m) := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hm.ne', Real.log_exp]
    have := Real.log_nonneg hm1
    linarith
  have hlogm : Real.log (Real.exp 1 * d.m) = 1 + Real.log d.m := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hm.ne', Real.log_exp]
  have hlogm0 : 0 ≤ Real.log d.m := Real.log_nonneg hm1
  have hCT : ∀ C', C' ≤ Clog → C' * Real.log (Real.exp 1 * d.m) ≤ T := fun C' h =>
    le_trans (mul_le_mul_of_nonneg_right h (by linarith)) hT
  have hTC : Clog ≤ T := le_trans (le_mul_of_one_le_right (by linarith) hlog) hT
  have hT0 : 0 ≤ T := by linarith
  have hβ : 0 < d.β := by rw [hβT]; positivity
  have hy : ∀ a, 0 < d.y a := hroot.2.2
  have hh : 0 < d.h := div_pos hβ hm
  have hcap' : ∀ x, ‖d.ν x‖ + 1 / d.y x ≤ Real.exp (α * T) := fun x => by
    have := hcap x x x
    have := norm_nonneg (d.G x x)
    linarith
  have hκ0 : 0 ≤ κ := by
    rcases hκ01 with h | h
    · linarith
    · rw [h.1]
  set ρ : ℝ := κ / d.m with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρs : ρ ≤ s := hκs
  -- the root correction and the patches
  have hRx := (hR l H Δall E d cg Δc Sc T κ
    (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm₀)
    (hCT _ hClC₀) hTvol hvol hTH hox hoy hκ01 (hρs.trans hsC₀)).2 ν' hν'
  dsimp only at hRx
  obtain ⟨hfix, -, hyc, hloc, -, -, -, -, hcrude, -⟩ := hRx
  have hPx := hP l H Δall E d cg Δc Sc T κ
    (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm₀)
    (hCT _ hClC₁) hTvol hvol hTH hox hoy hκ01 (hρs.trans hsC₁)
  -- the resolvents
  have hHΔ : RealSym (H + Δall) := transferSquares_rs_add hH hΔr
  have hpdet : IsUnit (fieldPencil H E d.β d.ν).det := hroot.1
  have hGbP : gB d Δall = (fieldPencil (H + Δall) E d.β d.ν)⁻¹ :=
    rootCorrect_gB_eq hpdet hG Δall
  have hpdet' : IsUnit (fieldPencil (H + Δall) E d.β d.ν).det :=
    isUnit_iff_ne_zero.2 (root_det_ne_zero hHΔ.1 hβ hy)
  have hGb : IsUnit (gB d Δall).det := by rw [hGbP]; exact isUnit_nonsing_inv_det _ hpdet'
  have hGs : (gB d Δall)ᵀ = gB d Δall := by rw [hGbP]; exact transferSquares_G_symm hHΔ
  have hGps : ∀ x, (gB d (Δc (cg.cell x)))ᵀ = gB d (Δc (cg.cell x)) := fun x => by
    rw [rootCorrect_gB_eq hpdet hG]
    exact transferSquares_G_symm (transferSquares_rs_add hH (hpatch _).1.2.1)
  have hrest : ∀ x u, cg.cell u = cg.cell x → ∀ v,
      ‖gB d Δall u v - gB d (Δc (cg.cell x)) u v‖ ≤ Real.exp (-Real.exp (2 * T)) :=
    fun x u hu v => transferCells_restored hτ hτ1 hα hατ hCpol hcvol1 hClP hCl71 hm1 hT hvol hTH
      (cg.cell x) u (Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩) v
  -- the scales `X = e^T`, `Ω = e^X`, `ε = e^{−X²}`
  obtain ⟨-, hTX, hX1, hXΩ, hmX, hlΩ, hcard, -, hβ1, hyL, hRy, hh1, hcl, hℓ1, hylL, hyl1, hεX,
    -⟩ := rootCorrect_scales d hm1 hClog1 hT hvol hcvol1 hβT hy hcap' (by linarith) hτ.le
      (by linarith)
  set X : ℝ := Real.exp T with hX
  set Ω : ℝ := Real.exp X with hΩ
  set ε : ℝ := Real.exp (-Real.exp (2 * T)) with hε
  set yl : ℝ := Real.exp (-(2 * τ * T)) / 2 with hyl
  have hΩ1 : 1 ≤ Ω := hX1.trans hXΩ
  have hΩ0 : 0 < Ω := by linarith
  have hε0 : 0 ≤ ε := (Real.exp_pos _).le
  have hcard0 : (0 : ℝ) ≤ Fintype.card (Site l) := Nat.cast_nonneg _
  have hRy0 : ∀ a, 0 ≤ d.β * d.y a := fun a => (mul_pos hβ (hy a)).le
  have hcm0 : 0 < 1 / Ω ^ 5 := by positivity
  have hcm1 : 1 / Ω ^ 5 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ hΩ1
  have hc : ∀ a, 0 < d.mass a := fun a => lt_of_lt_of_le hcm0 (hcl a)
  have hXT : T ≤ X := by linarith
  -- the restoration error is negligible
  have hτX : (((k + 25 : ℕ) : ℝ)) + |Real.log a₀| + 1 ≤ X := by linarith [hClt]
  have htiny : ε * Ω ^ (k + 25) ≤ a₀ := by
    rw [hεX]
    exact rootCorrect_tiny X a₀ (k + 25) ha₀0 hτX
  have htiny' : ε * Ω ^ (k + 25) * (8 * 2 ^ k * K₀ ^ (k + 10)) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right htiny (by positivity : (0 : ℝ) ≤ 8 * 2 ^ k * K₀ ^ (k + 10))
    rwa [ha₀, one_div_mul_cancel (by positivity)] at this
  clear_value X Ω ε yl
  have hc2 : (Fintype.card (Site l) : ℝ) ^ 2 ≤ Ω ^ 4 := by
    calc _ ≤ (Ω ^ 2) ^ 2 := pow_le_pow_left₀ hcard0 hcard 2
      _ = Ω ^ 4 := by ring
  have hgC : (Fintype.card (Site l) : ℝ) ^ 2 * (Ω * ε) / (1 / Ω ^ 5) ^ 2 ≤
      1 / (K₀ * Ω) ^ (k + 10) := by
    have e1 : (Fintype.card (Site l) : ℝ) ^ 2 * (Ω * ε) / (1 / Ω ^ 5) ^ 2 =
        (Fintype.card (Site l) : ℝ) ^ 2 * ε * Ω ^ 11 := by
      field_simp
    rw [e1, le_div_iff₀ (by positivity)]
    have hK8 : K₀ ^ (k + 10) ≤ 8 * 2 ^ k * K₀ ^ (k + 10) := by
      have : (1 : ℝ) ≤ 8 * 2 ^ k := by
        have := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k)
        linarith
      exact le_mul_of_one_le_left (by positivity) this
    have hKΩ : 0 ≤ (K₀ * Ω) ^ (k + 10) := by positivity
    have hεΩ : 0 ≤ ε * Ω ^ (k + 25) := by positivity
    calc (Fintype.card (Site l) : ℝ) ^ 2 * ε * Ω ^ 11 * (K₀ * Ω) ^ (k + 10)
        ≤ Ω ^ 4 * ε * Ω ^ 11 * (K₀ * Ω) ^ (k + 10) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hc2 hε0) (by positivity)) hKΩ
      _ = ε * Ω ^ (k + 25) * K₀ ^ (k + 10) := by ring
      _ ≤ ε * Ω ^ (k + 25) * (8 * 2 ^ k * K₀ ^ (k + 10)) := mul_le_mul_of_nonneg_left hK8 hεΩ
      _ ≤ 1 := htiny'
  have hP0 : ∀ (n : ℕ) (u v : Site l),
      1 / (K₀ * Ω) ^ n ≤ rootFixed_P cg n (cg.cell u) (cg.cell v) := fun n u v => by
    have h1 := rootCorrect_cellDist_le cg hox hoy hκm hκp hℓ1 hcomp u v
    rw [← hK₀] at h1
    have h2 : (cellDist cg (cg.cell u) (cg.cell v) : ℝ) ≤ K₀ * Ω - 1 := by
      have : K₀ * (l : ℝ) ≤ K₀ * Ω := mul_le_mul_of_nonneg_left hlΩ (by linarith)
      linarith
    have h3 := rootFixed_P_ge cg n _ _ _ h2
    rwa [show 1 + (K₀ * Ω - 1) = K₀ * Ω by ring] at h3
  set Gp : Site l → Matrix (Site l) (Site l) ℂ := fun x => gB d (Δc (cg.cell x)) with hGp
  have hpC : ∀ x K (w : Site l → ℂ), (∀ a ∉ Probe.cellSet cg K, w a = 0) →
      wNorm 4 d.mass (projOn (Probe.cellSet cg (cg.cell x)) *ᵥ
        ((Rmat d * Gp x * Rmat d) *ᵥ w)) ≤
        L₀ * rootFixed_P cg (k + 10) (cg.cell x) K * wNorm (4 / 3) d.mass w := fun x K w hw => by
    have h := (hPx x).2.1 (cg.cell x) K w hw
    rw [rootCorrect_C_eq d hβ] at h
    refine h.trans (le_of_eq ?_)
    rw [hL₀]
    unfold rootFixed_P
    ring
  have hCb := rootCorrect_glob_C d cg hc (gB d Δall) Gp (k + 10) L₀ Ω ε (1 / Ω ^ 5)
    (1 / (K₀ * Ω) ^ (k + 10)) hL₀0 hΩ0.le hε0 hcm0 hcm1 hcl hRy hRy0 hpC hrest (hP0 (k + 10)) hgC
  -- the restored resolvent `G^# = G(d_*)`
  set Gb := gB d Δall with hGbdef
  set dst : Site l → ℂ := fun x => ((Real.sqrt d.h : ℝ) : ℂ) * (ν' x - d.ν x) with hdst
  have hsh : 0 < Real.sqrt d.h := Real.sqrt_pos.2 hh
  have hshC : ((Real.sqrt d.h : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsh.ne'
  have hpen : fieldPencil (H + Δall) E d.β ν' = rootFixed_Pd d Gb dst := by
    have hν'e : ν' = fun x => d.ν x + dst x / ((Real.sqrt d.h : ℝ) : ℂ) := by
      funext x
      simp only [hdst]
      field_simp
      ring
    rw [hν'e, rootCorrect_pencil_shift, rootFixed_Pd, hGbP, nonsing_inv_nonsing_inv _ hpdet']
    congr 1
    ext a b
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul]
      have hk := rootCorrect_sqrt_hs d hm hβ
      have hk' : ((Real.sqrt d.h : ℝ) : ℂ) * ((Real.sqrt (d.m * d.β) : ℝ) : ℂ) = (d.β : ℂ) := by
        rw [← Complex.ofReal_mul, hk]
      rw [← hk']
      field_simp
    · simp [diagonal_apply_ne _ hab]
  have hPd : IsUnit (rootFixed_Pd d Gb dst).det := by rw [← hpen]; exact hν'.1
  dsimp only
  set ds := restored H Δall E d ν' with hds
  have hdsG : ds.G = gField d Gb dst := by
    change (fieldPencil (H + Δall) E d.β ν')⁻¹ = _
    rw [hpen]
    rfl
  have hys : ∀ a, 0 < ds.y a := hν'.2.2
  have hdsm : ds.m = d.m := rfl
  have hdsβ : ds.β = d.β := rfl
  have hdsGs : ds.Gᵀ = ds.G := transferSquares_G_symm hHΔ
  -- smallness of the correction
  set r : ℝ := C₀ * ρ with hr
  have hr0 : 0 ≤ r := by positivity
  have hrs : r ≤ C₀ * s := mul_le_mul_of_nonneg_left hρs hC₀.le
  have hsmB : ∀ j ≤ k, 16 * ((1 + κp) ^ j * L) * r ≤ 1 / 2 := fun j hj => by
    have h1 : (1 + κp) ^ j ≤ Λ := hΛ ▸ pow_le_pow_right₀ (by linarith) hj
    have h2 : 16 * (Λ * L) * C₀ * s ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left hsB (by positivity : (0 : ℝ) ≤ 16 * (Λ * L) * C₀)
      refine this.trans (le_of_eq ?_)
      field_simp
      norm_num
    calc 16 * ((1 + κp) ^ j * L) * r ≤ 16 * (Λ * L) * (C₀ * s) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hL0.le)
            (by norm_num)) hrs hr0 (by positivity)
      _ = 16 * (Λ * L) * C₀ * s := by ring
      _ ≤ 1 / 2 := h2
  have hsmA : L * r * (2 ^ (k + 10) * 32) ≤ 1 / 2 := by
    have h2 : L * C₀ * (2 ^ (k + 10) * 32) * s ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left hsA
        (by positivity : (0 : ℝ) ≤ L * C₀ * (2 ^ (k + 10) * 32))
      refine this.trans (le_of_eq ?_)
      field_simp
    calc L * r * (2 ^ (k + 10) * 32) ≤ L * (C₀ * s) * (2 ^ (k + 10) * 32) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrs hL0.le) (by positivity)
      _ = L * C₀ * (2 ^ (k + 10) * 32) * s := by ring
      _ ≤ 1 / 2 := h2
  -- the columns of `G^b`
  have hεΩ : 0 ≤ ε * Ω ^ (k + 25) := by positivity
  have hK8' : 2 ^ k * 8 ≤ 8 * 2 ^ k * K₀ ^ (k + 10) := by
    have h2 : (1 : ℝ) ≤ K₀ ^ (k + 10) := one_le_pow₀ hK₀1
    calc (2 : ℝ) ^ k * 8 = 8 * 2 ^ k * 1 := by ring
      _ ≤ 8 * 2 ^ k * K₀ ^ (k + 10) := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hε2k : ε * Ω ^ (k + 25) * 2 ^ k ≤ 1 / 8 := by
    have h := (mul_le_mul_of_nonneg_left hK8' hεΩ).trans htiny'
    have e : ε * Ω ^ (k + 25) * (2 ^ k * 8) = 8 * (ε * Ω ^ (k + 25) * 2 ^ k) := by ring
    rw [e] at h
    linarith only [h]
  have hvi : ∀ x, yl ≤ (Gb x x).im := fun x => (hPx x).2.2.2.2.2.1
  have hεyl : ε ≤ yl := by
    have h1 : ε * Ω ≤ 1 / 8 := by
      have h5 := pow_le_pow_right₀ hΩ1 (by omega : 1 ≤ k + 25)
      have h6 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      calc ε * Ω = ε * Ω ^ 1 * 1 := by ring
        _ ≤ ε * Ω ^ (k + 25) * 2 ^ k :=
          mul_le_mul (mul_le_mul_of_nonneg_left h5 hε0) h6 zero_le_one hεΩ
        _ ≤ 1 / 8 := hε2k
    refine le_trans ?_ hylL
    rw [le_div_iff₀ (by positivity)]
    linarith only [h1]
  have hρΩ : ∀ a b, d.rho a b ≤ Ω := fun a b => by
    unfold RespData.rho
    have h1 := rootCorrect_torus_le a b
    have h2 : Real.sqrt d.h ≤ 1 := Real.sqrt_le_one.mpr hh1
    calc (torusDist a b : ℝ) * Real.sqrt d.h ≤ l * 1 :=
          mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
      _ ≤ Ω := by rw [mul_one]; exact hlΩ
  have hcolb : ∀ x, ∀ j ≤ k, wNorm 4 d.mass (fun a => (((1 + d.rho a x) ^ j : ℝ) : ℂ) *
      ((Rmat d * Gb) *ᵥ Pi.single x 1) a) ≤ (Real.sqrt 2 * D j + 1 / 4) *
        Real.sqrt (Gb x x).im := fun x j hj =>
    afterJump_colb d cg hc Gb Gp hGs hGps k D hD0 Ω ε yl hΩ1 hε0 hcard hcl hRy hρΩ hrest hvi
      hylL hyl1 hεyl hε2k (fun x j hj => by
        have h := (hPx x).1 j (by omega)
        rw [hD]
        exact h) x j hj
  -- (10.11), first line
  have hCb' : ∀ I K (w : Site l → ℂ), (∀ a ∉ Probe.cellSet cg K, w a = 0) →
      wNorm 4 d.mass (projOn (Probe.cellSet cg I) *ᵥ ((Rmat d * Gb * Rmat d) *ᵥ w)) ≤
        L * rootFixed_P cg (k + 10) I K * wNorm (4 / 3) d.mass w := by
    rw [hL]
    exact hCb
  have hB0 : ∀ j, 0 ≤ Real.sqrt 2 * D j + 1 / 4 := fun j => by have := hD0 j; positivity
  have hs2 : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hrow : ∀ j ≤ k, ∀ x, ∑ b, ds.mass b * ds.rho x b ^ (2 * (2 * j)) * ds.D x b ^ 2 ≤
      4 * (3 * D j + 1) ^ 4 := fun j hj x => by
    refine (afterJump_part1 d ds cg hdsm hdsβ hm hβ hy hys hdsGs hox hoy hκp hcomp Gb hGb k L r
      hL0.le hr0 hCb' dst hloc hPd hdsG hsmB (fun x => by linarith only [(hyc x).1]) _ hB0 hcolb
      j hj x).trans ?_
    have h1 : 2 * (Real.sqrt 2 * D j + 1 / 4) ≤ 3 * D j + 1 := by
      have := mul_le_mul_of_nonneg_right hs2 (hD0 j)
      linarith only [this, hD0 j]
    have h2 : 0 ≤ 2 * (Real.sqrt 2 * D j + 1 / 4) := by have := hB0 j; positivity
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h2 h1 4) (by norm_num)
  have hJ2 : ∀ j ≤ k, ds.J (2 * j) ≤ 4 * (3 * Cj₀ j * (1 + S j) ^ (2 * j + 6) + 1) ^ 4 :=
    fun j hj => by
    have e : 3 * Cj₀ j * (1 + S j) ^ (2 * j + 6) = 3 * D j := by rw [hD]; ring
    rw [e]
    exact ciSup_le fun x => hrow j hj x
  -- (10.11), second line
  have hrs : ∀ (U : Finset (Site l)) a, Probe.rhoSet ds U a = Probe.rhoSet d U a :=
    fun _ _ => rfl
  have hCs : ds.Cᵀ = ds.C := by
    ext a b
    have e : ds.G b a = ds.G a b := by
      conv_lhs => rw [← hdsGs]
      rfl
    simp only [transpose_apply, RespData.C, of_apply, e]
    ring
  have hcs : ∀ a, 0 < ds.mass a := fun a => by
    have := hys a
    unfold RespData.mass
    change 0 < d.h * ds.y a ^ 2
    positivity
  have hW2 : ∀ (U : Finset (Site l)) (v : Site l → ℂ), (∀ a ∉ U, v a = 0) →
      wNorm 4 d.mass (fun a => (((1 + Probe.rhoSet d U a) ^ k : ℝ) : ℂ) *
        ((Rmat d * ds.G * Rmat d) *ᵥ v) a) ≤ Ak * wNorm (4 / 3) d.mass v := fun U v hv => by
    rw [hdsG, hAk, hΛ]
    exact afterJump_part2 d cg hm hβ hy hox hoy hκp hcomp Gb hGb k L r hL0.le hr0 hCb' dst hloc hPd
      hsmA U v hv
  have hA0 : ∀ (U : Finset (Site l)) (v : Site l → ℂ), (∀ a ∉ U, v a = 0) →
      wNorm 4 d.mass ((Rmat d * ds.G * Rmat d) *ᵥ v) ≤ Ak * wNorm (4 / 3) d.mass v :=
    fun U v hv => by
    refine le_trans (transferSquares_w4_mono d.mass hc _ _ fun a => ?_) (hW2 U v hv)
    rw [norm_mul, Complex.norm_real]
    have h0 := afterJump_rhoSet_nonneg d U a
    have h1 : 1 ≤ (1 + Probe.rhoSet d U a) ^ k := one_le_pow₀ (by linarith only [h0])
    rw [Real.norm_of_nonneg (by linarith only [h1])]
    exact le_mul_of_one_le_left (norm_nonneg _) h1
  have hconc2 : ∀ U : Finset (Site l), U.Nonempty →
      WeightedOpLe ds U (fun a => (1 + Probe.rhoSet ds U a) ^ k) ds.C Ak ∧
      WeightedOpLe ds U (fun a => (1 + Probe.rhoSet ds U a) ^ k) ds.Cᴴ Ak := fun U _ => by
    have h := afterJump_transfer d ds hdsm hdsβ hm hβ hy hys U
      (fun a => (1 + Probe.rhoSet ds U a) ^ k) Ak (fun v hv => hW2 U v hv)
    exact ⟨h, afterJump_adj ds hCs U _ Ak h⟩
  -- (10.12): Combes–Thomas at the restored root
  have hy₀ν : ∀ x, Real.exp (-(7 * τ * T)) ≤ (ν' x).im := fun x => by
    have h1 := hcrude x
    have h3 := hys x
    have h2 : (ds.y x)⁻¹ ≤ Real.exp (7 * τ * T) := by
      rw [← one_div]
      linarith only [h1, norm_nonneg (ds.ν x)]
    rw [Real.exp_neg]
    exact (inv_le_comm₀ (Real.exp_pos _) h3).2 h2
  set y₀ : ℝ := Real.exp (-(7 * τ * T)) with hy₀
  have hy₀0 : 0 < y₀ := Real.exp_pos _
  have hy₀1 : y₀ ≤ 1 := Real.exp_le_one_iff.2 (by
    have : 0 ≤ τ * T := mul_nonneg hτ.le hT0
    linarith only [this])
  set Kp : ℝ := d.m ^ Cpol with hKp
  have hKp1 : 1 ≤ Kp := Real.one_le_rpow hm1 hCpol.le
  have hβy : d.β * y₀ ≤ 8 * Kp := by
    have := mul_le_mul hβ1 hy₀1 hy₀0.le zero_le_one
    linarith only [this, hKp1]
  have hdec := afterJump_decay (E := E) hH hΔr hβ hy₀0 hy₀ν (by linarith only [hKp1]) hβy hHr hΔh
  set σ : ℝ := d.β * y₀ / (8 * Kp ^ 2) with hσ
  have hσ0 : 0 ≤ σ := by positivity
  have hN8 : (1 : ℝ) ≤ 8 * (N' : ℝ) := by
    have : (1 : ℝ) ≤ N' := by
      rw [hN']
      push_cast
      linarith only [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    linarith only [this]
  have hct := afterJump_ctexp T τ d.m Cpol N' hm1 hτ1 hCpol hN8 (hCT _ hClN)
  have hbsh := afterJump_bsh d T hm hβT
  have hkey : (N' : ℝ) * X ≤ σ * (Real.exp (7 * T / 4) / Real.sqrt d.h) := by
    have e : σ * (Real.exp (7 * T / 4) / Real.sqrt d.h) =
        d.β / Real.sqrt d.h * y₀ * Real.exp (7 * T / 4) / (8 * Kp ^ 2) := by
      rw [hσ]
      field_simp
    rw [e, hbsh, le_div_iff₀ (by positivity), hX]
    calc (N' : ℝ) * Real.exp T * (8 * Kp ^ 2) = 8 * N' * Kp ^ 2 * Real.exp T := by ring
      _ ≤ _ := hct
  have hM : 2 / (d.β * y₀) ≤ 2 * Ω ^ 3 := by
    have hX0 : 0 < X := by rw [hX]; exact Real.exp_pos T
    have h1 : Real.exp (-T) ≤ y₀ := Real.exp_le_exp.2 (by
      have : τ * T ≤ T / 1000 := by
        have := mul_le_mul_of_nonneg_right hτ1 hT0
        linarith only [this]
      linarith only [this, hT0])
    have h2 : Real.exp (-T) * X = 1 := by rw [hX, ← Real.exp_add]; simp
    have h3 : 1 ≤ d.β * y₀ * X ^ 3 := by
      rw [hβT]
      have h4 : Real.exp (-T) / d.m * y₀ * X ^ 3 ≥ Real.exp (-T) / d.m * Real.exp (-T) * X ^ 3 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
      have h5 : Real.exp (-T) / d.m * Real.exp (-T) * X ^ 3 = X / d.m := by
        rw [show Real.exp (-T) / d.m * Real.exp (-T) * X ^ 3 =
          (Real.exp (-T) * X) ^ 2 * X / d.m by ring, h2]
        ring
      have h6 : 1 ≤ X / d.m := by rw [le_div_iff₀ hm]; linarith only [hmX]
      linarith only [h4, h5, h6]
    rw [div_le_iff₀ (by positivity)]
    have h7 : X ^ 3 ≤ Ω ^ 3 := pow_le_pow_left₀ hX0.le hXΩ 3
    have h8 : 0 ≤ d.β * y₀ := by positivity
    nlinarith only [h3, h7, h8]
  have hGfar : ∀ a b, Real.exp (7 * T / 4) < d.rho a b →
      ‖ds.G a b‖ ≤ 2 * Ω ^ 3 / Ω ^ (4 * k + 20) := fun a b hab => by
    have h := afterJump_farG d ds.G σ (2 / (d.β * y₀)) (Real.exp (7 * T / 4)) ((N' : ℝ) * X)
      hσ0 hh hdec hkey a b hab
    have e : Real.exp ((N' : ℝ) * X) = Ω ^ (4 * k + 20) := by
      rw [Real.exp_natCast_mul, hΩ, hN']
    rw [e] at h
    exact h.trans (div_le_div_of_nonneg_right hM (by positivity))
  have hAfar : ∀ a b, Real.exp (7 * T / 4) < d.rho a b →
      ‖(Rmat d * ds.G * Rmat d) a b‖ ≤ 2 * Ω ^ 4 / Ω ^ (4 * k + 20) := fun a b hab => by
    refine (afterJump_farA d ds.G Ω hΩ1 hRy a b).trans ?_
    calc Ω * ‖ds.G a b‖ ≤ Ω * (2 * Ω ^ 3 / Ω ^ (4 * k + 20)) :=
          mul_le_mul_of_nonneg_left (hGfar a b hab) hΩ0.le
      _ = 2 * Ω ^ 4 / Ω ^ (4 * k + 20) := by ring
  have hk1 : 1 ≤ k := by omega
  have hX' : Real.exp T = X := hX.symm
  have hT32 : 32 * (k : ℝ) ≤ T := hClk.trans hTC
  have hXε : Ebig ≤ ε₁ * X := by
    have hEm : Real.exp (Ebig / ε₁) ≤ d.m :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm₀
    have hEl : Ebig / ε₁ ≤ Real.log d.m := by
      rw [← Real.log_exp (Ebig / ε₁)]
      exact Real.log_le_log (Real.exp_pos _) hEm
    have hlT : Real.log (Real.exp 1 * d.m) ≤ T :=
      le_trans (le_mul_of_one_le_left (by linarith) hClog1) hT
    have h1 : Ebig / ε₁ ≤ X := by linarith only [hEl, hlogm, hlT, hXT]
    rw [div_le_iff₀ hε₁] at h1
    linarith only [h1]
  have hX0 : 0 < X := by rw [hX]; exact Real.exp_pos T
  have hco1 : (Ak + 2 ^ (4 * k + 1)) / X ≤ ε₁ := by
    rw [div_le_iff₀ hX0]
    have : Ak + 2 ^ (4 * k + 1) ≤ Ebig := by rw [hEbig]; linarith only [hJ00]
    linarith only [this, hXε]
  have hco2 : 2 * Ak + 2 ^ (4 * k + 1) / X ≤ 2 * Ak + 1 := by
    have : (2 : ℝ) ^ (4 * k + 1) / X ≤ 1 := by
      rw [div_le_one hX0]
      exact (hCl2.trans hTC).trans hXT
    linarith only [this]
  have hconc4 : ∀ U : Finset (Site l), U.Nonempty →
      ∀ S ∈ ({ds.C, ds.Cᴴ} : Set (Matrix (Site l) (Site l) ℂ)),
      WeightedOpLe ds U (fun a => (Real.exp (-(2 * T)) * Probe.rhoSet ds U a) ^ (4 * k)) S ε₁ ∧
      WeightedOpLe ds U (fun a => (1 + Real.exp (-(2 * T)) * Probe.rhoSet ds U a) ^ (4 * k)) S
        (2 * Ak + 1) := fun U hU S hS => by
    have h3 := fun v hv => afterJump_part3op d hc Ω X T k hk1 hΩ1 hXΩ hX' hT32 hcard hcl hρΩ
      (Rmat d * ds.G * Rmat d) Ak hAfar U hU (hA0 U) v hv
    have hw1 := afterJump_transfer d ds hdsm hdsβ hm hβ hy hys U
      (fun a => (Real.exp (-(2 * T)) * Probe.rhoSet ds U a) ^ (4 * k)) ε₁ (fun v hv =>
        (h3 v hv).1.trans (mul_le_mul_of_nonneg_right hco1 (transferSquares_wp_nonneg _ _ hc _)))
    have hw2 := afterJump_transfer d ds hdsm hdsβ hm hβ hy hys U
      (fun a => (1 + Real.exp (-(2 * T)) * Probe.rhoSet ds U a) ^ (4 * k)) (2 * Ak + 1)
      (fun v hv => (h3 v hv).2.trans
        (mul_le_mul_of_nonneg_right hco2 (transferSquares_wp_nonneg _ _ hc _)))
    rcases hS with rfl | hS
    · exact ⟨hw1, hw2⟩
    · rw [Set.mem_singleton_iff] at hS
      subst hS
      exact ⟨afterJump_adj ds hCs U _ ε₁ hw1, afterJump_adj ds hCs U _ _ hw2⟩
  -- (10.12), first line
  have hJ0row : ∀ a, ∑ b, ds.mass b * ds.D a b ^ 2 ≤ J0 := fun a => by
    have h := hrow 0 (Nat.zero_le _) a
    simp only [mul_zero, pow_zero, mul_one] at h
    rw [hJ0]
    exact h
  have hyΩ : ∀ a, 1 / ds.y a ≤ Ω := fun a => by
    have h1 := hcrude a
    have h2 : Real.exp (7 * τ * T) ≤ X := by
      rw [hX]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_right hτ1 hT0
      linarith only [this, hT0]
    linarith only [h1, h2, hXΩ, norm_nonneg (ds.ν a)]
  have hconc3 : Real.exp (-(2 * T)) ^ (16 * k) * ds.J (8 * k) ≤ ε₁ := by
    refine (afterJump_part3J ds (fun a => (hcs a).le) Ω X T J0 k hk1 hΩ1 hXΩ hX' hT0 hcard hJ00
      hJ0row (fun a b hab => afterJump_farJ ds hm hβ hys Ω k hΩ1 (hmX.trans hXΩ) hβ1 hyΩ a b
        (hρΩ a b) (hGfar a b hab))).trans ?_
    rw [div_le_iff₀ hX0]
    have h2 : (0 : ℝ) ≤ 2 ^ (4 * k + 1) := by positivity
    have : J0 + 16 ≤ Ebig := by rw [hEbig]; linarith only [hAk0, h2]
    linarith only [this, hXε]
  exact ⟨hJ2, hconc2, hconc3, hconc4⟩

/-- §10.2.1 Conclusions, (10.9)–(10.12), with `C_log` fixed
before the operator bound `A_n` (§10.2.4 [sc-B20-4]: the ceilings are fixed before a possibly
large `A_n`); `A′_k`, `C`, `s` and the threshold `m₀` after `A_n`. On a grid whose arcs
are labelled in cyclic order. -/
theorem transfer_root' (κm κp clo chi : ℝ) (hκ : 0 < κm ∧ κm ≤ κp)
    (hc : 0 < clo ∧ clo ≤ chi) :
    ∃ Cj : ℕ → ℝ, (∀ j, 0 < Cj j) ∧
    ∀ (k : ℕ) (S : ℕ → ℝ), 120 ≤ k → Monotone S → (∀ j, 1 ≤ S j) →
    ∀ ρ₀ q Hn b τ α Cpol cvol ε₁ : ℝ, 0 < ρ₀ → 0 ≤ q → q < 1 → 0 < Hn → 0 < b → b ≤ 1 / 200 →
      0 < τ → τ ≤ min (b / 200) (1 / (1000 * ((k : ℝ) + 15))) → 0 < α → α ≤ τ / 100 →
      0 < Cpol → 0 < cvol → cvol ≤ 1 → 0 < ε₁ →
    ∃ Clog : ℝ, 1 ≤ Clog ∧ ∀ An : ℝ, 0 < An → ∃ Ak C s m₀ : ℝ, 0 < Ak ∧ 0 < C ∧ 0 < s ∧
    ∀ (l : ℕ) [NeZero l] (H Δall : Matrix (Site l) (Site l) ℂ) (E : ℝ) (d : RespData l)
      (cg : Spatial.CellGrid l) (Δc : Fin cg.k₁ × Fin cg.k₂ → Matrix (Site l) (Site l) ℂ)
      (Sc : Fin cg.k₁ × Fin cg.k₂ → Finset (Site l)) (T κ : ℝ),
      m₀ ≤ d.m → Clog * Real.log (Real.exp 1 * d.m) ≤ T →
      T ≤ pVol l / 100 → pVol l ≤ cvol * d.m →
      TransferHyp H E d cg Δall Δc Sc κm κp clo chi k S q Hn An b τ α T (d.m ^ Cpol) κ →
      (∀ t : ZMod l, (cg.cx (t + 1)).val = (cg.cx t).val ∨
        (cg.cx (t + 1)).val = ((cg.cx t).val + 1) % cg.k₁) →
      (∀ t : ZMod l, (cg.cy (t + 1)).val = (cg.cy t).val ∨
        (cg.cy (t + 1)).val = ((cg.cy t).val + 1) % cg.k₂) →
      (1 ≤ κ ∨ (κ = 0 ∧ Δall = 0)) → κ / d.m ≤ s →
      (∃! ν' : Site l → ℂ, IsPositiveRoot (H + Δall) E d.β ν') ∧
      ∀ ν' : Site l → ℂ, IsPositiveRoot (H + Δall) E d.β ν' →
        TransferConcl cg d (restored H Δall E d ν') k C (κ / d.m) ρ₀ τ T
          (fun j => Cj j * (1 + S j) ^ (2 * j + 6)) Ak ε₁ := by
  obtain ⟨Cj, hCj, hAJ⟩ := after_jump' κm κp clo chi hκ hc
  refine ⟨Cj, hCj, ?_⟩
  intro k S hk hSm hS1 ρ₀ q Hn b τ α Cpol cvol ε₁ hρ₀ hq hq1 hHn hb hb1 hτ hτb hα hατ hCpol hcvol
    hcvol1 hε₁
  obtain ⟨Clog₁, hRA⟩ := root_correct' κm κp clo chi hκ hc k S hk hSm hS1 ρ₀ q Hn b τ α Cpol cvol
    hρ₀ hq hq1 hHn hb hb1 hτ hτb hα hατ hCpol hcvol hcvol1
  obtain ⟨Clog₂, hFA⟩ := transfer_form' κm κp clo chi hκ hc k S hk hSm hS1 q Hn b τ α Cpol cvol
    hq hq1 hHn hb hb1 hτ hτb hα hατ hCpol hcvol hcvol1
  obtain ⟨Clog₃, hCl₃, hJA⟩ := hAJ k S hk hSm hS1 q Hn b τ α Cpol cvol ε₁ hq hq1 hHn hb hb1 hτ hτb
    hα hατ hCpol hcvol hcvol1 hε₁
  refine ⟨max Clog₁ (max Clog₂ (max Clog₃ 0)),
    hCl₃.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
    fun An hAn => ?_⟩
  obtain ⟨C₁, s₁, m₁, hC₁, hs₁, hR⟩ := hRA An hAn
  obtain ⟨C₂, s₂, m₂, hC₂, hs₂, hF⟩ := hFA An hAn
  obtain ⟨Ak, s₃, m₃, hAk, hs₃, hJ⟩ := hJA An hAn
  refine ⟨Ak, max C₁ C₂, min s₁ (min s₂ s₃), max m₁ (max m₂ (max m₃ 1)), hAk,
    lt_max_of_lt_left hC₁, lt_min hs₁ (lt_min hs₂ hs₃), ?_⟩
  intro l _ H Δall E d cg Δc Sc T κ hm₀ hT hTvol hvol hTH hox hoy hκ01 hκs
  have hm1 : 1 ≤ d.m := le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) hm₀))
  have hm : 0 < d.m := by linarith
  have hlog : 0 ≤ Real.log (Real.exp 1 * d.m) := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hm.ne', Real.log_exp]
    have := Real.log_nonneg hm1
    linarith
  have hCT : ∀ C', C' ≤ max Clog₁ (max Clog₂ (max Clog₃ 0)) →
      C' * Real.log (Real.exp 1 * d.m) ≤ T := fun C' h =>
    le_trans (mul_le_mul_of_nonneg_right h hlog) hT
  have hκ0 : 0 ≤ κ := by
    rcases hκ01 with h | h
    · linarith
    · rw [h.1]
  have hρ0 : 0 ≤ κ / d.m := by positivity
  have hR' := hR l H Δall E d cg Δc Sc T κ (le_trans (le_max_left _ _) hm₀)
    (hCT _ (le_max_left _ _)) hTvol hvol hTH hox hoy hκ01 (hκs.trans (min_le_left _ _))
  refine ⟨hR'.1, fun ν' hν' => ?_⟩
  have h1 := hR'.2 ν' hν'
  have h2 := hF l H Δall E d cg Δc Sc T κ
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hm₀))
    (hCT _ (le_trans (le_max_left _ _) (le_max_right _ _))) hTvol hvol hTH hox hoy hκ01
    (hκs.trans ((min_le_right _ _).trans (min_le_left _ _))) ν' hν'
  have h3 := hJ l H Δall E d cg Δc Sc T κ
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm₀)))
    (hCT _ (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
    hTvol hvol hTH hox hoy hκ01 (hκs.trans ((min_le_right _ _).trans (min_le_right _ _))) ν' hν'
  dsimp only at h1 h2 h3
  obtain ⟨-, -, -, hloc, hQ, hK, hop, hsq, hcr, hsqW⟩ := h1
  obtain ⟨hJ1, hW, hJ8, hW8⟩ := h3
  have hC1 : C₁ * (κ / d.m) ≤ max C₁ C₂ * (κ / d.m) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hρ0
  have hC2 : C₂ * (κ / d.m) ≤ max C₁ C₂ * (κ / d.m) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hρ0
  have hC10 : 0 ≤ C₁ * (κ / d.m) := by positivity
  have hβ : 0 < d.β := by
    obtain ⟨-, -, -, -, hβT, -⟩ := hTH
    rw [hβT]
    positivity
  have hms : ∀ a, 0 ≤ (restored H Δall E d ν').mass a := fun a => by
    unfold RespData.mass RespData.h
    change 0 ≤ d.β / d.m * _
    positivity
  refine ⟨rootCorrect_loc_mono hC10 hC1 hloc, afterJump_grid_mono cg _ _ hC10 hC1 hQ,
    afterJump_grid_mono cg _ _ hC10 hC1 hK, rootFixed_op_mono hC10 hC1 hop,
    fun I => (hsq I).trans (pow_le_pow_left₀ hC10 hC1 2), hcr,
    fun x₀ y₀ R hR => (hsqW x₀ y₀ R hR).trans
      (mul_le_mul_of_nonneg_right hC1 (Nat.cast_nonneg _)),
    fun f => (h2 f).trans (mul_le_mul_of_nonneg_right hC2
      (afterJump_form_nonneg cg _ f hms)), hJ1, hW, hJ8, hW8⟩

end Anderson2D.Return
