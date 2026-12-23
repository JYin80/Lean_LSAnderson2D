module

public import Anderson2D.Host.Form

/-!
# The form comparison on one torus

The clip property (17.7) as a predicate on a grid, the upper inequality of (17.3) and the lower
inequality of (17.3) by weighted medians, on cyclically ordered grids comparable to `ℓ`.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Spatial

noncomputable section

namespace Anderson2D.Host

section LowerFile

variable {l : ℕ} [NeZero l]

/-- The clip (17.7) at the tail level `α`, the radius `3r` and the constant `C` on the
grid `G`: `(u_{I'} − l_I)_+² ≤ C 𝓔_{B_{3r}(I)}(f)` for `I' = I` or `I' ∼ I`, whenever `f ≤ l_I`
on mass at least `α c(I)` of `I` and `f ≥ u_{I'}` on mass at least `α c(I')` of `I'`. -/
def ClipBound (sd : SpatialData l) (G : CellGrid l) (α : ℝ) (r : ℕ) (C : ℝ) : Prop :=
  ∀ (f : Site l → ℝ) (I I' : Fin G.k₁ × Fin G.k₂) (lo hi : ℝ), (I' = I ∨ G.Adj I I') →
    α * G.cellMass sd.c I ≤ tailLe G sd.c f I lo →
    α * G.cellMass sd.c I' ≤ tailGe G sd.c f I' hi →
    max (hi - lo) 0 ^ 2 ≤ C * pairEnergy sd (cellBall G (3 * r) I) f

end LowerFile

section LowerAux

variable {l : ℕ} [NeZero l]

/-! ### Cyclic distances on `Fin k` and on the cell grid -/

/-- The value of a difference in `Fin k`. -/
private theorem lower_sub_val {k : ℕ} (i j : Fin k) :
    (i - j).val = if j.val ≤ i.val then i.val - j.val else k - j.val + i.val := by
  have hi := i.isLt
  have hj := j.isLt
  rw [Fin.val_sub]
  split_ifs with h
  · rw [show k - j.val + i.val = i.val - j.val + k by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

/-- `finDist` in terms of the values. -/
private theorem lower_finDist_eq {k : ℕ} (i j : Fin k) :
    finDist i j = min (if j.val ≤ i.val then i.val - j.val else k - j.val + i.val)
      (if i.val ≤ j.val then j.val - i.val else k - i.val + j.val) := by
  rw [finDist, lower_sub_val, lower_sub_val]

/-- `finDist` is symmetric. -/
private theorem lower_finDist_comm {k : ℕ} (i j : Fin k) : finDist i j = finDist j i :=
  min_comm _ _

/-- `finDist i i = 0`. -/
private theorem lower_finDist_self {k : ℕ} (i : Fin k) : finDist i i = 0 := by
  rw [lower_finDist_eq]
  simp

/-- The triangle inequality for `finDist`. -/
private theorem lower_finDist_triangle {k : ℕ} (i j m : Fin k) :
    finDist i m ≤ finDist i j + finDist j m := by
  have := i.isLt
  have := j.isLt
  have := m.isLt
  rw [lower_finDist_eq, lower_finDist_eq i j, lower_finDist_eq j m]
  split_ifs <;> omega

/-- `finDist i j < k`. -/
private theorem lower_finDist_lt {k : ℕ} (i j : Fin k) : finDist i j < k :=
  (min_le_left _ _).trans_lt (i - j).isLt

/-- `finDist` is invariant under translation. -/
private theorem lower_finDist_add {k : ℕ} [NeZero k] (i w : Fin k) :
    finDist i (i + w) = finDist w 0 := by
  rw [finDist, finDist, show i - (i + w) = -w by abel, show i + w - i = w by abel, sub_zero,
    zero_sub, min_comm]

omit [NeZero l] in
/-- `cellDist` is symmetric. -/
private theorem lower_cellDist_comm (G : CellGrid l) (J J' : Fin G.k₁ × Fin G.k₂) :
    cellDist G J J' = cellDist G J' J := by
  rw [cellDist, cellDist, lower_finDist_comm J.1, lower_finDist_comm J.2]

omit [NeZero l] in
/-- `cellDist G J J = 0`. -/
private theorem lower_cellDist_self (G : CellGrid l) (J : Fin G.k₁ × Fin G.k₂) :
    cellDist G J J = 0 := by
  rw [cellDist, lower_finDist_self, lower_finDist_self, max_self]

omit [NeZero l] in
/-- The triangle inequality for `cellDist`. -/
private theorem lower_cellDist_triangle (G : CellGrid l) (J J' J'' : Fin G.k₁ × Fin G.k₂) :
    cellDist G J J'' ≤ cellDist G J J' + cellDist G J' J'' := by
  have h1 := lower_finDist_triangle J.1 J'.1 J''.1
  have h2 := lower_finDist_triangle J.2 J'.2 J''.2
  simp only [cellDist]
  omega

omit [NeZero l] in
/-- `cellDist` is invariant under translation. -/
private theorem lower_cellDist_add (G : CellGrid l) [NeZero G.k₁] [NeZero G.k₂]
    (I v : Fin G.k₁ × Fin G.k₂) : cellDist G I (I + v) = cellDist G v 0 := by
  simp only [cellDist, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero,
    lower_finDist_add]

/-- At most two labels lie at a given cyclic distance from `i₀`. -/
private theorem lower_card_finDist_eq {k : ℕ} (i₀ : Fin k) (m : ℕ) :
    (Finset.univ.filter fun i => finDist i i₀ = m).card ≤ 2 := by
  have hsub : (Finset.univ.filter fun i => finDist i i₀ = m) ⊆
      (Finset.univ.filter fun i => (i - i₀).val = m) ∪
        (Finset.univ.filter fun i => (i₀ - i).val = m) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
    rw [finDist] at hi
    omega
  have h1 : (Finset.univ.filter fun i => (i - i₀).val = m).card ≤ 1 := by
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have := a.isLt
    have := b.isLt
    have := i₀.isLt
    rw [lower_sub_val] at ha hb
    apply Fin.ext
    split_ifs at ha hb <;> omega
  have h2 : (Finset.univ.filter fun i => (i₀ - i).val = m).card ≤ 1 := by
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have := a.isLt
    have := b.isLt
    have := i₀.isLt
    rw [lower_sub_val] at ha hb
    apply Fin.ext
    split_ifs at ha hb <;> omega
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))

/-- At most `2m + 2` labels lie within cyclic distance `m` of `i₀`. -/
private theorem lower_card_finDist_le {k : ℕ} (i₀ : Fin k) (m : ℕ) :
    (Finset.univ.filter fun i => finDist i i₀ ≤ m).card ≤ 2 * m + 2 := by
  have hsub : (Finset.univ.filter fun i => finDist i i₀ ≤ m) ⊆
      (Finset.range (m + 1)).biUnion fun s => Finset.univ.filter fun i => finDist i i₀ = s := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range] at hi ⊢
    exact ⟨_, by omega, rfl⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  calc ∑ s ∈ Finset.range (m + 1), (Finset.univ.filter fun i => finDist i i₀ = s).card
      ≤ ∑ _s ∈ Finset.range (m + 1), 2 :=
        Finset.sum_le_sum fun s _ => lower_card_finDist_eq i₀ s
    _ = 2 * m + 2 := by simp; ring

omit [NeZero l] in
/-- At most `16m` cells lie at grid distance `m ≥ 1` from `I`. -/
private theorem lower_card_layer (G : CellGrid l) (I : Fin G.k₁ × Fin G.k₂) (m : ℕ)
    (hm : 1 ≤ m) : (Finset.univ.filter fun J => cellDist G J I = m).card ≤ 16 * m := by
  have hsub : (Finset.univ.filter fun J => cellDist G J I = m) ⊆
      ((Finset.univ.filter fun i => finDist i I.1 = m) ×ˢ
          (Finset.univ.filter fun i => finDist i I.2 ≤ m)) ∪
        ((Finset.univ.filter fun i => finDist i I.1 ≤ m) ×ˢ
          (Finset.univ.filter fun i => finDist i I.2 = m)) := by
    intro J hJ
    have hJ' := (Finset.mem_filter.1 hJ).2
    simp only [cellDist] at hJ'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_product]
    omega
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  rw [Finset.card_product, Finset.card_product]
  calc _ ≤ 2 * (2 * m + 2) + (2 * m + 2) * 2 :=
        add_le_add (Nat.mul_le_mul (lower_card_finDist_eq I.1 m) (lower_card_finDist_le I.2 m))
          (Nat.mul_le_mul (lower_card_finDist_le I.1 m) (lower_card_finDist_eq I.2 m))
    _ ≤ 16 * m := by omega

omit [NeZero l] in
/-- At most `(2R + 2)²` cells lie within grid distance `R` of `J`. -/
private theorem lower_card_ball (G : CellGrid l) (J : Fin G.k₁ × Fin G.k₂) (R : ℕ) :
    (Finset.univ.filter fun J' => cellDist G J J' ≤ R).card ≤ (2 * R + 2) ^ 2 := by
  have hsub : (Finset.univ.filter fun J' => cellDist G J J' ≤ R) ⊆
      (Finset.univ.filter fun i => finDist i J.1 ≤ R) ×ˢ
        (Finset.univ.filter fun i => finDist i J.2 ≤ R) := by
    intro J' hJ
    have hJ' := (Finset.mem_filter.1 hJ).2
    simp only [cellDist] at hJ'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
    rw [lower_finDist_comm J'.1, lower_finDist_comm J'.2]
    omega
  refine (Finset.card_le_card hsub).trans ?_
  rw [Finset.card_product, sq]
  exact Nat.mul_le_mul (lower_card_finDist_le J.1 R) (lower_card_finDist_le J.2 R)

/-! ### Cyclically ordered grids -/

/-- A label equal to `i` or to its cyclic successor is within cyclic distance `1` of `i`. -/
private theorem lower_ord_step {k : ℕ} (i j : Fin k)
    (h : j.val = i.val ∨ j.val = (i.val + 1) % k) : finDist i j ≤ 1 := by
  have := i.isLt
  have := j.isLt
  rw [lower_finDist_eq]
  rcases h with h | h
  · split_ifs <;> omega
  · rcases Nat.lt_or_ge (i.val + 1) k with hk | hk
    · rw [Nat.mod_eq_of_lt hk] at h
      split_ifs <;> omega
    · rw [show i.val + 1 = k by omega, Nat.mod_self] at h
      split_ifs <;> omega

/-- On a cyclically ordered coordinate, sites at cyclic distance at most `1` have labels at
cyclic distance at most `1`. -/
private theorem lower_ord_finDist {k : ℕ} (cz : ZMod l → Fin k)
    (hord : ∀ t : ZMod l, (cz (t + 1)).val = (cz t).val ∨
      (cz (t + 1)).val = ((cz t).val + 1) % k)
    {x y : ZMod l} (h : cyclicDist x y ≤ 1) : finDist (cz x) (cz y) ≤ 1 := by
  have hunit : ∀ w : ZMod l, w.val ≤ 1 → w = 0 ∨ w = 1 := fun w hw => by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hw with h0 | h1
    · exact Or.inl ((ZMod.val_eq_zero w).1 h0)
    · exact Or.inr (by rw [← ZMod.natCast_zmod_val w, h1, Nat.cast_one])
  rw [cyclicDist] at h
  rcases min_le_iff.1 h with h1 | h1
  · rcases hunit _ h1 with h0 | h0
    · rw [sub_eq_zero.1 h0, lower_finDist_self]
      exact zero_le_one
    · have e : x = y + 1 := by rw [← h0]; ring
      rw [e, lower_finDist_comm]
      exact lower_ord_step _ _ (hord y)
  · rcases hunit _ h1 with h0 | h0
    · rw [sub_eq_zero.1 h0, lower_finDist_self]
      exact zero_le_one
    · have e : y = x + 1 := by rw [← h0]; ring
      rw [e]
      exact lower_ord_step _ _ (hord x)

/-- On a cyclically ordered grid, adjacent cells are at grid distance at most `1`. -/
private theorem lower_adj_cellDist (G : CellGrid l)
    (hox : ∀ t : ZMod l, (G.cx (t + 1)).val = (G.cx t).val ∨
      (G.cx (t + 1)).val = ((G.cx t).val + 1) % G.k₁)
    (hoy : ∀ t : ZMod l, (G.cy (t + 1)).val = (G.cy t).val ∨
      (G.cy (t + 1)).val = ((G.cy t).val + 1) % G.k₂)
    {J J' : Fin G.k₁ × Fin G.k₂} (h : G.Adj J J') : cellDist G J J' ≤ 1 := by
  obtain ⟨-, a, b, rfl, rfl, hab⟩ := h
  rw [torusDist] at hab
  have h1 : cyclicDist a.1 b.1 ≤ 1 := by omega
  have h2 : cyclicDist a.2 b.2 ≤ 1 := by omega
  exact max_le (lower_ord_finDist G.cx hox h1) (lower_ord_finDist G.cy hoy h2)

omit [NeZero l] in
/-- `torusDist` is symmetric. -/
private theorem lower_torusDist_comm (a b : Site l) : torusDist a b = torusDist b a := by
  simp only [torusDist, cyclicDist, min_comm (a.1 - b.1).val, min_comm (a.2 - b.2).val]

omit [NeZero l] in
/-- Adjacency of cells is symmetric. -/
private theorem lower_adj_symm (G : CellGrid l) {J J' : Fin G.k₁ × Fin G.k₂}
    (h : G.Adj J J') : G.Adj J' J := by
  obtain ⟨hne, a, b, ha, hb, hab⟩ := h
  exact ⟨Ne.symm hne, b, a, hb, ha, by rw [lower_torusDist_comm]; exact hab⟩

omit [NeZero l] in
/-- Every label of a comparable coordinate is attained. -/
private theorem lower_arc_surj {k : ℕ} {cz : ZMod l → Fin k} {κm κp ℓ : ℝ}
    (hA : ArcComparable cz κm κp ℓ) (i : Fin k) : ∃ t, cz t = i := by
  obtain ⟨a, len, h0, -, hm, -⟩ := hA i
  exact ⟨a, (hm a).2 (by rw [sub_self, ZMod.val_zero]; exact h0)⟩

/-- On a cyclically ordered coordinate whose arcs are comparable to `ℓ`, the label of `t + 1`
is the cyclic successor of the label of `t` for some `t` in each arc, unless the successor of
the label is the label itself. -/
private theorem lower_axis_step {k : ℕ} [NeZero k] (cz : ZMod l → Fin k)
    (hord : ∀ t : ZMod l, (cz (t + 1)).val = (cz t).val ∨
      (cz (t + 1)).val = ((cz t).val + 1) % k)
    {ℓ : ℝ} (hA : ArcComparable cz (1 / 3) 1 ℓ) (i : Fin k) :
    i + 1 = i ∨ ∃ t : ZMod l, cz t = i ∧ cz (t + 1) = i + 1 := by
  obtain ⟨a, len, h0, hlen, hm, -, -⟩ := hA i
  rcases eq_or_lt_of_le hlen with hw | hw
  · left
    have hall : ∀ t, cz t = i := fun t => (hm t).2 (by rw [hw]; exact ZMod.val_lt _)
    obtain ⟨t, ht⟩ := lower_arc_surj hA (i + 1)
    rw [← ht, hall t]
  · right
    refine ⟨a + ((len - 1 : ℕ) : ZMod l), (hm _).2 ?_, ?_⟩
    · rw [add_sub_cancel_left, ZMod.val_cast_of_lt (by omega)]
      omega
    · have hne : cz (a + ((len - 1 : ℕ) : ZMod l) + 1) ≠ i := by
        intro h
        have h' := (hm _).1 h
        rw [show a + ((len - 1 : ℕ) : ZMod l) + 1 - a = ((len : ℕ) : ZMod l) by
          rw [Nat.cast_sub (by omega)]; push_cast; ring, ZMod.val_cast_of_lt hw] at h'
        exact lt_irrefl _ h'
      have hi : cz (a + ((len - 1 : ℕ) : ZMod l)) = i :=
        (hm _).2 (by rw [add_sub_cancel_left, ZMod.val_cast_of_lt (by omega)]; omega)
      rcases hord (a + ((len - 1 : ℕ) : ZMod l)) with h | h
      · exact absurd (Fin.ext (h.trans (by rw [hi]))) hne
      · apply Fin.ext
        rw [h, hi, Fin.val_add, Fin.val_one', Nat.add_mod_mod]

/-- On a cyclically ordered comparable grid, shifting a cell by one label in either direction
gives the same cell or an adjacent one. -/
private theorem lower_step_adj (G : CellGrid l) [NeZero G.k₁] [NeZero G.k₂]
    (hox : ∀ t : ZMod l, (G.cx (t + 1)).val = (G.cx t).val ∨
      (G.cx (t + 1)).val = ((G.cx t).val + 1) % G.k₁)
    (hoy : ∀ t : ZMod l, (G.cy (t + 1)).val = (G.cy t).val ∨
      (G.cy (t + 1)).val = ((G.cy t).val + 1) % G.k₂)
    {ℓ : ℝ} (hG : G.Comparable (1 / 3) 1 ℓ) (J : Fin G.k₁ × Fin G.k₂) :
    (J + (1, 0) = J ∨ G.Adj J (J + (1, 0))) ∧ (J + (0, 1) = J ∨ G.Adj J (J + (0, 1))) := by
  have hunit : ∀ t : ZMod l, t + 1 ≠ t → cyclicDist t (t + 1) = 1 := fun t ht => by
    have h1 : (1 : ZMod l) ≠ 0 := fun h => ht (by rw [h, add_zero])
    have hl : 1 < l := by
      rcases Nat.lt_or_ge 1 l with h | h
      · exact h
      · exfalso
        have : l = 1 := by have := NeZero.pos l; omega
        subst this
        exact h1 (Subsingleton.elim _ _)
    have hv1 : (1 : ZMod l).val = 1 := by rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hl]
    have hv2 : 1 ≤ (-1 : ZMod l).val := by
      rcases Nat.eq_zero_or_pos (-1 : ZMod l).val with h | h
      · exact absurd (neg_eq_zero.1 ((ZMod.val_eq_zero _).1 h)) h1
      · exact h
    rw [cyclicDist, show t - (t + 1) = -1 by ring, show t + 1 - t = 1 by ring, hv1]
    omega
  constructor
  · rcases lower_axis_step G.cx hox hG.1 J.1 with h | ⟨t, ht, ht1⟩
    · left
      exact Prod.ext (by simpa using h) (by simp)
    · by_cases hJ : J + (1, 0) = J
      · exact Or.inl hJ
      · right
        refine ⟨Ne.symm hJ, ?_⟩
        obtain ⟨y, hy⟩ := lower_arc_surj hG.2 J.2
        have htt : t + 1 ≠ t := fun h => hJ (Prod.ext (by
          change J.1 + 1 = J.1; rw [← ht1, h, ht]) (by simp))
        refine ⟨(t, y), (t + 1, y), Prod.ext ht hy, Prod.ext
          (by change G.cx (t + 1) = J.1 + 1; exact ht1)
          (by change G.cy y = J.2 + 0; rw [add_zero]; exact hy), ?_⟩
        rw [torusDist, hunit t htt]
        simp [cyclicDist]
  · rcases lower_axis_step G.cy hoy hG.2 J.2 with h | ⟨t, ht, ht1⟩
    · left
      exact Prod.ext (by simp) (by simpa using h)
    · by_cases hJ : J + (0, 1) = J
      · exact Or.inl hJ
      · right
        refine ⟨Ne.symm hJ, ?_⟩
        obtain ⟨x, hx⟩ := lower_arc_surj hG.1 J.1
        have htt : t + 1 ≠ t := fun h => hJ (Prod.ext (by simp) (by
          change J.2 + 1 = J.2; rw [← ht1, h, ht]))
        refine ⟨(x, t), (x, t + 1), Prod.ext hx ht, Prod.ext
          (by change G.cx x = J.1 + 0; rw [add_zero]; exact hx)
          (by change G.cy (t + 1) = J.2 + 1; exact ht1), ?_⟩
        rw [torusDist, hunit t htt]
        simp [cyclicDist]

/-- On a cyclically ordered coordinate whose arcs are comparable to `ℓ` with `κ₋ = 1/3` and
`κ₊ = 1`, labels at cyclic distance `g` belong to points at cyclic distance at least
`(g − 3)ℓ/3`. -/
private theorem lower_axis_far {k : ℕ} (cz : ZMod l → Fin k)
    (hord : ∀ t : ZMod l, (cz (t + 1)).val = (cz t).val ∨
      (cz (t + 1)).val = ((cz t).val + 1) % k)
    {ℓ : ℝ} (hA : ArcComparable cz (1 / 3) 1 ℓ) (x y : ZMod l) :
    (finDist (cz x) (cz y) : ℝ) * (ℓ / 3) ≤ cyclicDist x y + ℓ := by
  choose a len hlen0 hlenl hmem hlow hup using hA
  have hℓ : 0 < ℓ := by
    have h1 := hup (cz x)
    have h2 : (0 : ℝ) < len (cz x) := by exact_mod_cast hlen0 (cz x)
    linarith
  by_cases hwhole : ∃ i, len i = l
  · obtain ⟨i, hi⟩ := hwhole
    have hall : ∀ t, cz t = i := fun t => (hmem i t).2 (by rw [hi]; exact ZMod.val_lt _)
    rw [hall x, hall y, lower_finDist_self, Nat.cast_zero, zero_mul]
    positivity
  push Not at hwhole
  have hlt : ∀ i, len i < l := fun i => lt_of_le_of_ne (hlenl i) (hwhole i)
  have hp : ∀ i, ℓ / 3 ≤ len i := fun i => by
    rcases hlow i with h | h
    · linarith
    · exact absurd h (hwhole i)
  have hlenℓ : ∀ i, (len i : ℝ) ≤ ℓ := fun i => by simpa using hup i
  obtain ⟨o, ho⟩ : ∃ o : ZMod l → ℕ, o = fun t => (t - a (cz t)).val := ⟨_, rfl⟩
  have hol : ∀ t, o t < len (cz t) := fun t => by rw [ho]; exact (hmem (cz t) t).1 rfl
  have hcast : ∀ t, t - a (cz t) = ((o t : ℕ) : ZMod l) := fun t => by
    rw [ho, ZMod.natCast_zmod_val]
  -- one step without a change of label
  have hsame : ∀ t, cz (t + 1) = cz t → o (t + 1) = o t + 1 := fun t hc => by
    have h1 : t + 1 - a (cz (t + 1)) = ((o t + 1 : ℕ) : ZMod l) := by
      rw [hc]; push_cast; rw [← hcast]; ring
    have h2 : o (t + 1) = (t + 1 - a (cz (t + 1))).val := by rw [ho]
    rw [h2, h1, ZMod.val_cast_of_lt (by have := hol t; have := hlt (cz t); omega)]
  -- one step with a change of label
  have hchg0 : ∀ t, cz (t + 1) ≠ cz t → o (t + 1) = 0 := fun t hc => by
    by_contra hne
    have hpos : 1 ≤ o (t + 1) := Nat.one_le_iff_ne_zero.2 hne
    have h1 : t - a (cz (t + 1)) = ((o (t + 1) - 1 : ℕ) : ZMod l) := by
      rw [Nat.cast_sub hpos, ← hcast]; push_cast; ring
    have h2 : (t - a (cz (t + 1))).val < len (cz (t + 1)) := by
      rw [h1, ZMod.val_cast_of_lt (by have := hol (t + 1); have := hlt (cz (t + 1)); omega)]
      have := hol (t + 1)
      omega
    exact hc ((hmem (cz (t + 1)) t).2 h2).symm
  have hchg1 : ∀ t, cz (t + 1) ≠ cz t → len (cz t) ≤ o t + 1 := fun t hc => by
    by_contra hne
    push Not at hne
    have h1 : t + 1 - a (cz t) = ((o t + 1 : ℕ) : ZMod l) := by
      push_cast; rw [← hcast]; ring
    have h2 : (t + 1 - a (cz t)).val < len (cz t) := by
      rw [h1, ZMod.val_cast_of_lt (by have := hlt (cz t); omega)]
      exact hne
    exact hc ((hmem (cz t) (t + 1)).2 h2)
  -- the walk
  have key : ∀ (n : ℕ) (t : ZMod l), ∃ h : ℕ, finDist (cz t) (cz (t + (n : ZMod l))) ≤ h ∧
      (h : ℝ) * (ℓ / 3) ≤ n + o t := by
    intro n
    induction n with
    | zero =>
      intro t
      refine ⟨0, by rw [Nat.cast_zero, add_zero, lower_finDist_self], ?_⟩
      simp
    | succ n ih =>
      intro t
      obtain ⟨h, h1, h2⟩ := ih (t + 1)
      have e : t + 1 + (n : ZMod l) = t + ((n + 1 : ℕ) : ZMod l) := by push_cast; ring
      rw [e] at h1
      by_cases hc : cz (t + 1) = cz t
      · refine ⟨h, by rw [hc] at h1; exact h1, ?_⟩
        rw [hsame t hc] at h2
        push_cast at h2 ⊢
        linarith
      · refine ⟨h + 1, (lower_finDist_triangle _ (cz (t + 1)) _).trans ?_, ?_⟩
        · have := lower_ord_step (cz t) (cz (t + 1)) (hord t)
          omega
        · rw [hchg0 t hc] at h2
          have h3 : (len (cz t) : ℝ) ≤ o t + 1 := by exact_mod_cast hchg1 t hc
          have h4 := hp (cz t)
          push_cast at h2 ⊢
          linarith
  have hfin : ∀ t s, ((finDist (cz t) (cz (t + ((s - t).val : ZMod l))) : ℕ) : ℝ) * (ℓ / 3) ≤
      (s - t).val + ℓ := fun t s => by
    obtain ⟨h, h1, h2⟩ := key (s - t).val t
    have h3 : (o t : ℝ) ≤ ℓ := by
      have : (o t : ℝ) < len (cz t) := by exact_mod_cast hol t
      linarith [hlenℓ (cz t)]
    have h4 : ((finDist (cz t) (cz (t + ((s - t).val : ZMod l))) : ℕ) : ℝ) ≤ h := by
      exact_mod_cast h1
    nlinarith
  rcases le_total (y - x).val (x - y).val with h | h
  · have hc : cyclicDist x y = (y - x).val := by rw [cyclicDist, min_eq_right h]
    have := hfin x y
    rw [ZMod.natCast_zmod_val, add_sub_cancel] at this
    rw [hc]
    exact this
  · have hc : cyclicDist x y = (x - y).val := by rw [cyclicDist, min_eq_left h]
    have := hfin y x
    rw [ZMod.natCast_zmod_val, add_sub_cancel, lower_finDist_comm] at this
    rw [hc]
    exact this

/-- On a cyclically ordered grid comparable to `ℓ`, cells at grid distance `g` hold only sites
at distance at least `(g − 3)ℓ/3`. -/
private theorem lower_cell_far (G : CellGrid l)
    (hox : ∀ t : ZMod l, (G.cx (t + 1)).val = (G.cx t).val ∨
      (G.cx (t + 1)).val = ((G.cx t).val + 1) % G.k₁)
    (hoy : ∀ t : ZMod l, (G.cy (t + 1)).val = (G.cy t).val ∨
      (G.cy (t + 1)).val = ((G.cy t).val + 1) % G.k₂)
    {ℓ : ℝ} (hG : G.Comparable (1 / 3) 1 ℓ) (a b : Site l) :
    (cellDist G (G.cell a) (G.cell b) : ℝ) * (ℓ / 3) ≤ torusDist a b + ℓ := by
  have h1 := lower_axis_far G.cx hox hG.1 a.1 b.1
  have h2 := lower_axis_far G.cy hoy hG.2 a.2 b.2
  have e1 : ((cyclicDist a.1 b.1 : ℕ) : ℝ) ≤ torusDist a b := by
    exact_mod_cast le_max_left _ _
  have e2 : ((cyclicDist a.2 b.2 : ℕ) : ℝ) ≤ torusDist a b := by
    exact_mod_cast le_max_right _ _
  simp only [cellDist, CellGrid.cell]
  rcases le_total (finDist (G.cx a.1) (G.cx b.1)) (finDist (G.cy a.2) (G.cy b.2)) with h | h
  · rw [max_eq_right h]
    linarith
  · rw [max_eq_left h]
    linarith

/-! ### The tail of the kernel -/

/-- The tail bound from `J_60` and the ball mass: for Markov data, `ℓ ≥ 1` and an integer
`R ≥ 1`, `𝒫_x(ρ ≥ R) ≤ (J₆₀ + 18 C_V)/(2R⁵)`. -/
private theorem lower_tail (sd : SpatialData l) (hM : sd.IsMarkov) {ℓ J₆₀ CV : ℝ}
    (hℓ : 1 ≤ ℓ) (hJ : sd.Jmom ℓ 60 ≤ J₆₀) (hV : BallMassLe sd ℓ CV) (x : Site l) (R : ℕ)
    (hR : 1 ≤ R) :
    ∑ b, (if (R : ℝ) ≤ SpatialData.rho ℓ x b then sd.P x b else 0) ≤
      (J₆₀ + 18 * CV) / (2 * R ^ 5) := by
  obtain ⟨hc, -, hD, -⟩ := hM
  have hℓ0 : 0 < ℓ := by linarith
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hR0 : (0 : ℝ) < R := by linarith
  have hCV : 0 ≤ CV := by
    have h := hV x 0 le_rfl
    have h1 : sd.c x ≤ ∑ b, (if (torusDist x b : ℝ) ≤ 0 * ℓ then sd.c b else 0) := by
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun b =>
        if (torusDist x b : ℝ) ≤ 0 * ℓ then sd.c b else 0) (fun b _ => by
          split_ifs
          · exact (hc b).le
          · exact le_rfl) (Finset.mem_univ x))
      have : torusDist x x = 0 := by simp [torusDist, cyclicDist]
      simp [this]
    have := hc x
    nlinarith
  have hJx : ∑ b, sd.c b * SpatialData.rho ℓ x b ^ (2 * 60) * sd.D x b ^ 2 ≤ J₆₀ :=
    (le_ciSup (Finite.bddAbove_range _) x).trans hJ
  have hρ0 : ∀ b, 0 ≤ SpatialData.rho ℓ x b := fun b => by
    unfold SpatialData.rho
    positivity
  -- the shell sum
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ∑ b, (if (R : ℝ) ≤ SpatialData.rho ℓ x b then
      sd.c b / SpatialData.rho ℓ x b ^ (2 * 60) else 0) := ⟨_, rfl⟩
  have hTle : T ≤ 18 * CV / R ^ 10 := by
    have hfl : ∀ b, ⌊SpatialData.rho ℓ x b⌋₊ ∈ Finset.range (l + 1) := fun b => by
      rw [Finset.mem_range, Nat.lt_succ_iff]
      refine Nat.floor_le_of_le ?_
      have hd : torusDist x b ≤ l := by
        have := ZMod.val_lt (x.1 - b.1)
        have := ZMod.val_lt (x.2 - b.2)
        simp only [torusDist, cyclicDist]
        omega
      have : SpatialData.rho ℓ x b ≤ torusDist x b := by
        unfold SpatialData.rho
        rw [div_le_iff₀ hℓ0]
        nlinarith [(Nat.cast_nonneg (torusDist x b) : (0 : ℝ) ≤ _)]
      exact this.trans (by exact_mod_cast hd)
    -- pointwise: each term is bounded by its shell
    have hpt : ∀ b, (if (R : ℝ) ≤ SpatialData.rho ℓ x b then
        sd.c b / SpatialData.rho ℓ x b ^ (2 * 60) else 0) ≤
        ∑ j ∈ Finset.range (l + 1), (if R ≤ j then
          (if (torusDist x b : ℝ) ≤ ((j : ℝ) + 1) * ℓ then sd.c b else 0) / (j : ℝ) ^ 120
            else 0) := fun b => by
      split_ifs with hb
      · refine le_trans ?_ (Finset.single_le_sum (f := fun j => if R ≤ j then
          (if (torusDist x b : ℝ) ≤ ((j : ℝ) + 1) * ℓ then sd.c b else 0) / (j : ℝ) ^ 120
            else 0) (fun j _ => by
              split_ifs
              · exact div_nonneg (hc b).le (by positivity)
              · exact div_nonneg le_rfl (by positivity)
              · exact le_rfl) (hfl b))
        have hj : R ≤ ⌊SpatialData.rho ℓ x b⌋₊ := Nat.le_floor hb
        have hj1 : (1 : ℝ) ≤ ⌊SpatialData.rho ℓ x b⌋₊ := by exact_mod_cast hR.trans hj
        have hball : (torusDist x b : ℝ) ≤ ((⌊SpatialData.rho ℓ x b⌋₊ : ℝ) + 1) * ℓ := by
          have := Nat.lt_floor_add_one (SpatialData.rho ℓ x b)
          unfold SpatialData.rho at this
          rw [div_lt_iff₀ hℓ0] at this
          exact this.le
        rw [ite_eq_left hj, ite_eq_left hball]
        refine div_le_div_of_nonneg_left (hc b).le (by positivity) ?_
        rw [show 2 * 60 = 120 by norm_num]
        exact pow_le_pow_left₀ (by positivity) (Nat.floor_le (hρ0 b)) _
      · refine Finset.sum_nonneg fun j _ => ?_
        split_ifs
        · exact div_nonneg (hc b).le (by positivity)
        · exact div_nonneg le_rfl (by positivity)
        · exact le_rfl
    have hshell : ∀ j ∈ Finset.range (l + 1), ∑ b, (if R ≤ j then
        (if (torusDist x b : ℝ) ≤ ((j : ℝ) + 1) * ℓ then sd.c b else 0) / (j : ℝ) ^ 120
          else 0) ≤ (if R ≤ j then 9 * CV / R ^ 10 * ((j : ℝ) ^ 2)⁻¹ else 0) := fun j _ => by
      split_ifs with hj
      · have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hR.trans hj
        have hRj : (R : ℝ) ≤ j := by exact_mod_cast hj
        rw [← Finset.sum_div]
        have hball := hV x ((j : ℝ) + 1) (by positivity)
        refine (div_le_div_of_nonneg_right hball (by positivity)).trans ?_
        rw [div_le_iff₀ (by positivity)]
        have e1 : (1 + ((j : ℝ) + 1)) ^ 2 ≤ 9 * (j : ℝ) ^ 2 := by nlinarith
        have e2 : (R : ℝ) ^ 10 ≤ (j : ℝ) ^ 10 := pow_le_pow_left₀ (by positivity) hRj _
        have e3 : (j : ℝ) ^ 14 ≤ (j : ℝ) ^ 120 := pow_le_pow_right₀ hj1 (by norm_num)
        have e4 : (1 + ((j : ℝ) + 1)) ^ 2 * (R : ℝ) ^ 10 * (j : ℝ) ^ 2 ≤ 9 * (j : ℝ) ^ 120 := by
          calc (1 + ((j : ℝ) + 1)) ^ 2 * (R : ℝ) ^ 10 * (j : ℝ) ^ 2
              ≤ (9 * (j : ℝ) ^ 2) * (j : ℝ) ^ 10 * (j : ℝ) ^ 2 := by gcongr
            _ = 9 * (j : ℝ) ^ 14 := by ring
            _ ≤ 9 * (j : ℝ) ^ 120 := by gcongr
        have hj0 : (0 : ℝ) < j := by linarith
        rw [show 9 * CV / R ^ 10 * ((j : ℝ) ^ 2)⁻¹ * (j : ℝ) ^ 120 =
          CV * (9 * (j : ℝ) ^ 120) / ((R : ℝ) ^ 10 * (j : ℝ) ^ 2) by field_simp]
        rw [le_div_iff₀ (by positivity)]
        calc CV * (1 + ((j : ℝ) + 1)) ^ 2 * ((R : ℝ) ^ 10 * (j : ℝ) ^ 2)
            = CV * ((1 + ((j : ℝ) + 1)) ^ 2 * (R : ℝ) ^ 10 * (j : ℝ) ^ 2) := by ring
          _ ≤ CV * (9 * (j : ℝ) ^ 120) := mul_le_mul_of_nonneg_left e4 hCV
      · simp
    have hinv : ∑ j ∈ Finset.range (l + 1), (if R ≤ j then ((j : ℝ) ^ 2)⁻¹ else 0) ≤ 2 := by
      rw [← Finset.sum_filter]
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.Ioo 0 (l + 1))
        (fun j hj => ?_) (fun j _ _ => by positivity)) ?_
      · simp only [Finset.mem_filter, Finset.mem_range] at hj
        simp only [Finset.mem_Ioo]
        omega
      · have := sum_Ioo_inv_sq_le (α := ℝ) 0 (l + 1)
        simpa using this
    calc T ≤ ∑ b, ∑ j ∈ Finset.range (l + 1), (if R ≤ j then
          (if (torusDist x b : ℝ) ≤ ((j : ℝ) + 1) * ℓ then sd.c b else 0) / (j : ℝ) ^ 120
            else 0) := by rw [hT]; exact Finset.sum_le_sum fun b _ => hpt b
      _ = ∑ j ∈ Finset.range (l + 1), ∑ b, (if R ≤ j then
          (if (torusDist x b : ℝ) ≤ ((j : ℝ) + 1) * ℓ then sd.c b else 0) / (j : ℝ) ^ 120
            else 0) := Finset.sum_comm
      _ ≤ ∑ j ∈ Finset.range (l + 1), (if R ≤ j then 9 * CV / R ^ 10 * ((j : ℝ) ^ 2)⁻¹
            else 0) := Finset.sum_le_sum hshell
      _ = 9 * CV / R ^ 10 * ∑ j ∈ Finset.range (l + 1),
            (if R ≤ j then ((j : ℝ) ^ 2)⁻¹ else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> simp
      _ ≤ 9 * CV / R ^ 10 * 2 := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = 18 * CV / R ^ 10 := by ring
  -- the pointwise arithmetic–geometric bound
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1 / (R : ℝ) ^ 5 := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hpt : ∀ b, (if (R : ℝ) ≤ SpatialData.rho ℓ x b then sd.P x b else 0) ≤
      ε / 2 * (sd.c b * SpatialData.rho ℓ x b ^ (2 * 60) * sd.D x b ^ 2) +
        1 / (2 * ε) * (if (R : ℝ) ≤ SpatialData.rho ℓ x b then
          sd.c b / SpatialData.rho ℓ x b ^ (2 * 60) else 0) := fun b => by
    have h0 : 0 ≤ ε / 2 * (sd.c b * SpatialData.rho ℓ x b ^ (2 * 60) * sd.D x b ^ 2) := by
      have := hc b
      have := hρ0 b
      positivity
    split_ifs with hb
    · have hX : 0 < SpatialData.rho ℓ x b ^ (2 * 60) := pow_pos (hR0.trans_le hb) _
      obtain ⟨X, hX'⟩ : ∃ X, X = SpatialData.rho ℓ x b ^ (2 * 60) := ⟨_, rfl⟩
      rw [← hX'] at hX ⊢
      unfold SpatialData.P
      have key : sd.D x b * sd.c b = ε / 2 * (sd.c b * X * sd.D x b ^ 2) +
          1 / (2 * ε) * (sd.c b / X) - sd.c b * (ε * X * sd.D x b - 1) ^ 2 / (2 * ε * X) := by
        field_simp
        ring
      rw [key]
      have := hc b
      have : 0 ≤ sd.c b * (ε * X * sd.D x b - 1) ^ 2 / (2 * ε * X) := by positivity
      linarith
    · simpa using h0
  calc ∑ b, (if (R : ℝ) ≤ SpatialData.rho ℓ x b then sd.P x b else 0)
      ≤ ∑ b, (ε / 2 * (sd.c b * SpatialData.rho ℓ x b ^ (2 * 60) * sd.D x b ^ 2) +
        1 / (2 * ε) * (if (R : ℝ) ≤ SpatialData.rho ℓ x b then
          sd.c b / SpatialData.rho ℓ x b ^ (2 * 60) else 0)) := Finset.sum_le_sum fun b _ => hpt b
    _ = ε / 2 * (∑ b, sd.c b * SpatialData.rho ℓ x b ^ (2 * 60) * sd.D x b ^ 2) +
        1 / (2 * ε) * T := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hT]
    _ ≤ ε / 2 * J₆₀ + 1 / (2 * ε) * (18 * CV / R ^ 10) := by gcongr
    _ = (J₆₀ + 18 * CV) / (2 * R ^ 5) := by rw [hε]; field_simp

/-! ### Energies, cell sums and translations -/

/-- `𝓔_S(f) ≥ 0` for nonnegative data. -/
private theorem lower_pairEnergy_nonneg (sd : SpatialData l) (hc : ∀ a, 0 < sd.c a)
    (hD : ∀ a b, 0 ≤ sd.D a b) (S : Finset (Site l)) (f : Site l → ℝ) :
    0 ≤ pairEnergy sd S f := by
  unfold pairEnergy SpatialData.P
  refine div_nonneg (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_) zero_le_two
  have := hc a
  have := hc b
  have := hD a b
  positivity

/-- `𝓔_S(f) ≤ 𝓔_T(f)` for `S ⊆ T`. -/
private theorem lower_pairEnergy_mono (sd : SpatialData l) (hc : ∀ a, 0 < sd.c a)
    (hD : ∀ a b, 0 ≤ sd.D a b) {S T : Finset (Site l)} (hST : S ⊆ T) (f : Site l → ℝ) :
    pairEnergy sd S f ≤ pairEnergy sd T f := by
  have hw : ∀ a b, 0 ≤ sd.c a * sd.P a b * (f a - f b) ^ 2 := fun a b => by
    unfold SpatialData.P
    have := hc a
    have := hc b
    have := hD a b
    positivity
  unfold pairEnergy
  refine div_le_div_of_nonneg_right ?_ zero_le_two
  calc ∑ a ∈ S, ∑ b ∈ S, sd.c a * sd.P a b * (f a - f b) ^ 2
      ≤ ∑ a ∈ S, ∑ b ∈ T, sd.c a * sd.P a b * (f a - f b) ^ 2 :=
        Finset.sum_le_sum fun a _ =>
          Finset.sum_le_sum_of_subset_of_nonneg hST fun b _ _ => hw a b
    _ ≤ ∑ a ∈ T, ∑ b ∈ T, sd.c a * sd.P a b * (f a - f b) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hST fun a _ _ =>
          Finset.sum_nonneg fun b _ => hw a b

/-- `B_r(K) ⊆ B_R(I)` when `r + dist_grid(K, I) ≤ R`. -/
private theorem lower_cellBall_sub (G : CellGrid l) {r R : ℕ} {K I : Fin G.k₁ × Fin G.k₂}
    (h : r + cellDist G K I ≤ R) : cellBall G r K ⊆ cellBall G R I := by
  intro a ha
  simp only [cellBall, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
  have := lower_cellDist_triangle G (G.cell a) K I
  omega

/-- A sum over sites split over the cells. -/
private theorem lower_sum_fiber (G : CellGrid l) (F : Site l → ℝ) :
    ∑ a, F a = ∑ J, ∑ a, (if G.cell a = J then F a else 0) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_ite_eq]
  simp

/-- `∑_a c(a) F(I(a)) = ∑_I c(I) F(I)`. -/
private theorem lower_sum_cell (G : CellGrid l) (c : Site l → ℝ) (F : Fin G.k₁ × Fin G.k₂ → ℝ) :
    ∑ a, c a * F (G.cell a) = ∑ J, G.cellMass c J * F J := by
  rw [lower_sum_fiber G]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [CellGrid.cellMass, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with h
  · rw [h]
  · rw [zero_mul]

/-- The weighted variance identity on a cell:
`∑_{a ∈ J} c(a)(f_a − t)² = ∑_{a ∈ J} c(a)(f_a − f_J)² + c(J)(f_J − t)²`. -/
private theorem lower_mean_split (G : CellGrid l) (c f : Site l → ℝ) (J : Fin G.k₁ × Fin G.k₂)
    (hJ : G.cellMass c J ≠ 0) (t : ℝ) :
    ∑ a, (if G.cell a = J then c a * (f a - t) ^ 2 else 0) =
      (∑ a, (if G.cell a = J then c a * (f a - G.cellMean c f J) ^ 2 else 0)) +
        G.cellMass c J * (G.cellMean c f J - t) ^ 2 := by
  obtain ⟨m, hm⟩ : ∃ m, m = G.cellMean c f J := ⟨_, rfl⟩
  rw [← hm]
  have hs : ∑ a, (if G.cell a = J then c a * f a else 0) = m * G.cellMass c J := by
    rw [hm, CellGrid.cellMean, div_mul_cancel₀ _ hJ]
  have e : ∀ a, (if G.cell a = J then c a * (f a - t) ^ 2 else 0) =
      (if G.cell a = J then c a * (f a - m) ^ 2 else 0) +
        2 * (m - t) * (if G.cell a = J then c a * f a else 0) -
          2 * (m - t) * m * (if G.cell a = J then c a else 0) +
            (m - t) ^ 2 * (if G.cell a = J then c a else 0) := fun a => by
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun a _ => e a, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hs]
  unfold CellGrid.cellMass
  ring

/-- Bounded overlap: `∑_I 𝓔_{B_R(I)}(f) ≤ (2R + 2)² 𝓔(f)`. -/
private theorem lower_overlap (sd : SpatialData l) (hc : ∀ a, 0 < sd.c a)
    (hD : ∀ a b, 0 ≤ sd.D a b) (G : CellGrid l) (R : ℕ) (f : Site l → ℝ) :
    ∑ I, pairEnergy sd (cellBall G R I) f ≤
      ((2 * R + 2) ^ 2 : ℕ) * pairEnergy sd Finset.univ f := by
  obtain ⟨W, hW⟩ : ∃ W : Site l → ℝ,
      W = fun a => ∑ b, sd.c a * sd.P a b * (f a - f b) ^ 2 := ⟨_, rfl⟩
  have hw : ∀ a b, 0 ≤ sd.c a * sd.P a b * (f a - f b) ^ 2 := fun a b => by
    unfold SpatialData.P
    have := hc a
    have := hc b
    have := hD a b
    positivity
  have hW0 : ∀ a, 0 ≤ W a := fun a => by rw [hW]; exact Finset.sum_nonneg fun b _ => hw a b
  have hI : ∀ I, pairEnergy sd (cellBall G R I) f ≤
      (∑ a, (if cellDist G (G.cell a) I ≤ R then W a else 0)) / 2 := fun I => by
    unfold pairEnergy
    refine div_le_div_of_nonneg_right ?_ zero_le_two
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [hW]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun b _ _ => hw a b
  calc ∑ I, pairEnergy sd (cellBall G R I) f
      ≤ ∑ I, (∑ a, (if cellDist G (G.cell a) I ≤ R then W a else 0)) / 2 :=
        Finset.sum_le_sum fun I _ => hI I
    _ = (∑ a, ∑ I, (if cellDist G (G.cell a) I ≤ R then W a else 0)) / 2 := by
        rw [← Finset.sum_div, Finset.sum_comm]
    _ = (∑ a, ((Finset.univ.filter fun I => cellDist G (G.cell a) I ≤ R).card : ℝ) * W a) / 2 := by
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (∑ a, (((2 * R + 2) ^ 2 : ℕ) : ℝ) * W a) / 2 := by
        refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => ?_) zero_le_two
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast lower_card_ball G _ R) (hW0 a)
    _ = ((2 * R + 2) ^ 2 : ℕ) * pairEnergy sd Finset.univ f := by
        rw [← Finset.mul_sum, hW]
        unfold pairEnergy
        ring

/-- Translation by `n` steps: `∑_I (m_I − m_{I + n e})² ≤ n² ∑_I (m_I − m_{I + e})²`. -/
private theorem lower_nsmul_sum {ι : Type*} [Fintype ι] [AddCommGroup ι] (m : ι → ℝ) (e : ι)
    (n : ℕ) : ∑ I, (m I - m (I + n • e)) ^ 2 ≤ (n : ℝ) ^ 2 * ∑ I, (m I - m (I + e)) ^ 2 := by
  have h1 : ∀ I, m I - m (I + n • e) =
      ∑ s ∈ Finset.range n, (m (I + s • e) - m (I + (s + 1) • e)) := fun I => by
    rw [Finset.sum_range_sub' (fun s => m (I + s • e))]
    simp
  have h2 : ∀ s : ℕ, ∑ I, (m (I + s • e) - m (I + (s + 1) • e)) ^ 2 =
      ∑ I, (m I - m (I + e)) ^ 2 := fun s => by
    refine Fintype.sum_equiv (Equiv.addRight (s • e)) _ _ fun I => ?_
    simp only [Equiv.coe_addRight, succ_nsmul, add_assoc]
  calc ∑ I, (m I - m (I + n • e)) ^ 2
      ≤ ∑ I, (n : ℝ) * ∑ s ∈ Finset.range n, (m (I + s • e) - m (I + (s + 1) • e)) ^ 2 := by
        refine Finset.sum_le_sum fun I _ => ?_
        rw [h1]
        have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun _ => (1 : ℝ))
          (fun s => m (I + s • e) - m (I + (s + 1) • e))
        simpa using this
    _ = (n : ℝ) * ∑ s ∈ Finset.range n, ∑ I, (m (I + s • e) - m (I + (s + 1) • e)) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ = (n : ℝ) ^ 2 * ∑ I, (m I - m (I + e)) ^ 2 := by
        simp only [h2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

/-- Translation backwards: `∑_I (m_I − m_{I − e})² = ∑_I (m_I − m_{I + e})²`. -/
private theorem lower_neg_sum {ι : Type*} [Fintype ι] [AddCommGroup ι] (m : ι → ℝ) (e : ι) :
    ∑ I, (m I - m (I + -e)) ^ 2 = ∑ I, (m I - m (I + e)) ^ 2 := by
  refine Fintype.sum_equiv (Equiv.addRight (-e)) _ _ fun I => ?_
  simp only [Equiv.coe_addRight, neg_add_cancel_right]
  ring

/-- The value of `n` unit steps in `Fin k`. -/
private theorem lower_nsmul_one_val {k : ℕ} [NeZero k] (n : ℕ) : (n • (1 : Fin k)).val = n % k := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, Fin.val_add, ih, Fin.val_one', Nat.add_mod_mod, Nat.mod_add_mod]

/-- Every label is `n` steps of `±1` from `0`, with `n` its cyclic distance to `0`. -/
private theorem lower_fin_rep {k : ℕ} [NeZero k] (w : Fin k) :
    ∃ ε : Fin k, (ε = 1 ∨ ε = -1) ∧ w = finDist w 0 • ε := by
  rcases le_total w.val (-w).val with h | h
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [finDist, sub_zero, zero_sub, min_eq_left h]
    exact Fin.ext (by rw [lower_nsmul_one_val, Nat.mod_eq_of_lt w.isLt])
  · refine ⟨-1, Or.inr rfl, ?_⟩
    rw [finDist, sub_zero, zero_sub, min_eq_right h, smul_neg]
    have : (-w).val • (1 : Fin k) = -w :=
      Fin.ext (by rw [lower_nsmul_one_val, Nat.mod_eq_of_lt (-w).isLt])
    rw [this, neg_neg]

/-- `s` steps of `±1` stay within cyclic distance `s` of `0`. -/
private theorem lower_fin_small {k : ℕ} [NeZero k] {ε : Fin k} (hε : ε = 1 ∨ ε = -1) (s : ℕ) :
    finDist (s • ε) 0 ≤ s := by
  rw [finDist, sub_zero, zero_sub]
  rcases hε with rfl | rfl
  · refine (min_le_left _ _).trans ?_
    rw [lower_nsmul_one_val]
    exact Nat.mod_le _ _
  · refine (min_le_right _ _).trans ?_
    rw [smul_neg, neg_neg, lower_nsmul_one_val]
    exact Nat.mod_le _ _

omit [NeZero l] in
/-- The translation bound on the cell grid:
`∑_I (m_I − m_{I+v})² ≤ 4 dist_grid(v, 0)² A` when the unit translations in both directions have
`∑_I (m_I − m_{I+e})² ≤ A`. -/
private theorem lower_trans (G : CellGrid l) [NeZero G.k₁] [NeZero G.k₂]
    (m : Fin G.k₁ × Fin G.k₂ → ℝ) (A : ℝ) (h1 : ∑ I, (m I - m (I + (1, 0))) ^ 2 ≤ A)
    (h2 : ∑ I, (m I - m (I + (0, 1))) ^ 2 ≤ A) (v : Fin G.k₁ × Fin G.k₂) :
    ∑ I, (m I - m (I + v)) ^ 2 ≤ 4 * (cellDist G v 0 : ℝ) ^ 2 * A := by
  have hA : 0 ≤ A := le_trans (Finset.sum_nonneg fun I _ => sq_nonneg _) h1
  obtain ⟨ε₁, hε₁, hv₁⟩ := lower_fin_rep v.1
  obtain ⟨ε₂, hε₂, hv₂⟩ := lower_fin_rep v.2
  obtain ⟨n₁, hn₁⟩ : ∃ n, n = finDist v.1 0 := ⟨_, rfl⟩
  obtain ⟨n₂, hn₂⟩ : ∃ n, n = finDist v.2 0 := ⟨_, rfl⟩
  rw [← hn₁] at hv₁
  rw [← hn₂] at hv₂
  have hu₁ : ∑ I, (m I - m (I + ((ε₁, 0) : Fin G.k₁ × Fin G.k₂))) ^ 2 ≤ A := by
    rcases hε₁ with rfl | rfl
    · exact h1
    · rw [show ((-1, 0) : Fin G.k₁ × Fin G.k₂) = -(1, 0) by simp, lower_neg_sum]
      exact h1
  have hu₂ : ∑ I, (m I - m (I + ((0, ε₂) : Fin G.k₁ × Fin G.k₂))) ^ 2 ≤ A := by
    rcases hε₂ with rfl | rfl
    · exact h2
    · rw [show ((0, -1) : Fin G.k₁ × Fin G.k₂) = -(0, 1) by simp, lower_neg_sum]
      exact h2
  obtain ⟨u₁, hu₁d⟩ : ∃ u : Fin G.k₁ × Fin G.k₂, u = n₁ • (ε₁, 0) := ⟨_, rfl⟩
  obtain ⟨u₂, hu₂d⟩ : ∃ u : Fin G.k₁ × Fin G.k₂, u = n₂ • (0, ε₂) := ⟨_, rfl⟩
  have hv : v = u₁ + u₂ := by
    rw [hu₁d, hu₂d]
    exact Prod.ext (by simp [← hv₁]) (by simp [← hv₂])
  have k1 : ∑ I, (m I - m (I + u₁)) ^ 2 ≤ (n₁ : ℝ) ^ 2 * A := by
    rw [hu₁d]
    exact (lower_nsmul_sum m _ n₁).trans (mul_le_mul_of_nonneg_left hu₁ (by positivity))
  have k2 : ∑ I, (m (I + u₁) - m (I + u₁ + u₂)) ^ 2 ≤ (n₂ : ℝ) ^ 2 * A := by
    have e : ∑ I, (m (I + u₁) - m (I + u₁ + u₂)) ^ 2 = ∑ I, (m I - m (I + u₂)) ^ 2 :=
      Fintype.sum_equiv (Equiv.addRight u₁) _ _ fun I => rfl
    rw [e, hu₂d]
    exact (lower_nsmul_sum m _ n₂).trans (mul_le_mul_of_nonneg_left hu₂ (by positivity))
  have hg1 : (n₁ : ℝ) ≤ cellDist G v 0 := by
    rw [hn₁]
    exact_mod_cast le_max_left _ _
  have hg2 : (n₂ : ℝ) ≤ cellDist G v 0 := by
    rw [hn₂]
    exact_mod_cast le_max_right _ _
  calc ∑ I, (m I - m (I + v)) ^ 2
      ≤ ∑ I, (2 * (m I - m (I + u₁)) ^ 2 + 2 * (m (I + u₁) - m (I + u₁ + u₂)) ^ 2) :=
        Finset.sum_le_sum fun I _ => by
          rw [hv, ← add_assoc]
          nlinarith [sq_nonneg (m I - m (I + u₁) - (m (I + u₁) - m (I + u₁ + u₂)))]
    _ = 2 * (∑ I, (m I - m (I + u₁)) ^ 2) + 2 * ∑ I, (m (I + u₁) - m (I + u₁ + u₂)) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 2 * ((n₁ : ℝ) ^ 2 * A) + 2 * ((n₂ : ℝ) ^ 2 * A) := by gcongr
    _ ≤ 4 * (cellDist G v 0 : ℝ) ^ 2 * A := by
        have : (n₁ : ℝ) ^ 2 ≤ (cellDist G v 0 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hg1 2
        have : (n₂ : ℝ) ^ 2 ≤ (cellDist G v 0 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hg2 2
        nlinarith

open scoped Classical in
omit [NeZero l] in
/-- A unit translation that gives the same cell or an adjacent one is controlled by the
neighbour sum of `𝒟_c`. -/
private theorem lower_adj_bound (G : CellGrid l) [NeZero G.k₁] [NeZero G.k₂]
    (m : Fin G.k₁ × Fin G.k₂ → ℝ) (e : Fin G.k₁ × Fin G.k₂)
    (he : ∀ J, J + e = J ∨ G.Adj J (J + e)) :
    ∑ J, (m J - m (J + e)) ^ 2 ≤
      ∑ I, ∑ I', if G.Adj I I' then (m I - m I') ^ 2 else 0 := by
  refine Finset.sum_le_sum fun J _ => ?_
  have h0 : ∀ I', 0 ≤ (if G.Adj J I' then (m J - m I') ^ 2 else 0) := fun I' => by
    split_ifs <;> positivity
  rcases he J with h | h
  · rw [h, sub_self, sq, mul_zero]
    exact Finset.sum_nonneg fun I' _ => h0 I'
  · refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun I' _ => h0 I') (Finset.mem_univ
      (J + e)))
    rw [ite_eq_left h]

/-! ### The upper inequality -/

/-- The cell masses are nonnegative for `c ≥ 0`. -/
private theorem lower_cellMass_nonneg (G : CellGrid l) (c : Site l → ℝ) (hc : ∀ a, 0 ≤ c a)
    (J : Fin G.k₁ × Fin G.k₂) : 0 ≤ G.cellMass c J :=
  Finset.sum_nonneg fun a _ => by split_ifs <;> simp [hc a]

/-- `𝓔(f) ≤ 3 ∑_a c(a)(f_a − f_{I(a)})² + (3/2) ∑_{a,b} c(a) 𝒫_ab (f_{I(a)} − f_{I(b)})²` for
Markov data, by inserting the two cell means. -/
private theorem lower_energy_split (sd : SpatialData l) (hM : sd.IsMarkov) (G : CellGrid l)
    (f : Site l → ℝ) :
    pairEnergy sd Finset.univ f ≤
      3 * (∑ a, sd.c a * (f a - G.cellMean sd.c f (G.cell a)) ^ 2) +
        3 / 2 * ∑ a, ∑ b, sd.c a * sd.P a b *
          (G.cellMean sd.c f (G.cell a) - G.cellMean sd.c f (G.cell b)) ^ 2 := by
  obtain ⟨hc, hT, hD, hrow⟩ := hM
  obtain ⟨μ, hμ⟩ : ∃ μ : Site l → ℝ, μ = fun a => G.cellMean sd.c f (G.cell a) := ⟨_, rfl⟩
  have hμ' : ∀ a, G.cellMean sd.c f (G.cell a) = μ a := fun a => by rw [hμ]
  simp only [hμ']
  have hw : ∀ a b, 0 ≤ sd.c a * sd.P a b := fun a b => by
    unfold SpatialData.P
    have := hc a
    have := hc b
    have := hD a b
    positivity
  have hsym : ∀ a b, sd.D a b = sd.D b a := fun a b => by
    have := congrFun (congrFun hT b) a
    rwa [transpose_apply] at this
  have h1 : ∑ a, ∑ b, sd.c a * sd.P a b * (f a - μ a) ^ 2 = ∑ a, sd.c a * (f a - μ a) ^ 2 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    unfold SpatialData.P
    rw [hrow a, mul_one]
  have h3 : ∑ a, ∑ b, sd.c a * sd.P a b * (μ b - f b) ^ 2 = ∑ a, sd.c a * (f a - μ a) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    have : ∀ a, sd.c a * sd.P a b * (μ b - f b) ^ 2 =
        (sd.c b * (f b - μ b) ^ 2) * (sd.D b a * sd.c a) := fun a => by
      unfold SpatialData.P
      rw [hsym a b]
      ring
    rw [Finset.sum_congr rfl fun a _ => this a, ← Finset.mul_sum, hrow b, mul_one]
  unfold pairEnergy
  calc (∑ a, ∑ b, sd.c a * sd.P a b * (f a - f b) ^ 2) / 2
      ≤ (∑ a, ∑ b, (3 * (sd.c a * sd.P a b * (f a - μ a) ^ 2) +
          3 * (sd.c a * sd.P a b * (μ a - μ b) ^ 2) +
            3 * (sd.c a * sd.P a b * (μ b - f b) ^ 2))) / 2 := by
        refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ =>
          Finset.sum_le_sum fun b _ => ?_) zero_le_two
        have e : (f a - f b) ^ 2 ≤ 3 * (f a - μ a) ^ 2 + 3 * (μ a - μ b) ^ 2 +
            3 * (μ b - f b) ^ 2 := by
          nlinarith [sq_nonneg (f a - μ a - (μ a - μ b)), sq_nonneg (μ a - μ b - (μ b - f b)),
            sq_nonneg (f a - μ a - (μ b - f b))]
        have := mul_le_mul_of_nonneg_left e (hw a b)
        linarith
    _ = 3 * (∑ a, sd.c a * (f a - μ a) ^ 2) +
        3 / 2 * ∑ a, ∑ b, sd.c a * sd.P a b * (μ a - μ b) ^ 2 := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h1, h3]
        ring

open scoped Classical in
/-- The upper inequality of (17.3) with an explicit constant on a cyclically ordered grid
comparable to `ℓ`. -/
private theorem lower_upper_core (sd : SpatialData l) (G : CellGrid l) (ℓ J₆₀ CV mhi : ℝ)
    (hM : sd.IsMarkov) (hℓ : 1 ≤ ℓ) (hG : G.Comparable (1 / 3) 1 ℓ)
    (hox : ∀ t : ZMod l, (G.cx (t + 1)).val = (G.cx t).val ∨
      (G.cx (t + 1)).val = ((G.cx t).val + 1) % G.k₁)
    (hoy : ∀ t : ZMod l, (G.cy (t + 1)).val = (G.cy t).val ∨
      (G.cy (t + 1)).val = ((G.cy t).val + 1) % G.k₂)
    (hmass : ∀ I, G.cellMass sd.c I ≤ mhi) (hJ : sd.Jmom ℓ 60 ≤ J₆₀)
    (hV : BallMassLe sd ℓ CV) (f : Site l → ℝ) :
    pairEnergy sd Finset.univ f ≤ (3 + 3 / 2 * max mhi 0 *
      (32 * (4 * (3125 + 8 ^ 5 * (max J₆₀ 0 + 18 * max CV 0) / 2)))) * G.form sd.c f := by
  have : NeZero G.k₁ := NeZero.of_pos (Fin.pos (G.cx 0))
  have : NeZero G.k₂ := NeZero.of_pos (Fin.pos (G.cy 0))
  have hM' := hM
  obtain ⟨hc, -, hD, hrow⟩ := hM'
  obtain ⟨m, hm⟩ : ∃ m : Fin G.k₁ × Fin G.k₂ → ℝ, m = G.cellMean sd.c f := ⟨_, rfl⟩
  obtain ⟨K₁, hK₁⟩ : ∃ K : ℝ, K = 8 ^ 5 * (max J₆₀ 0 + 18 * max CV 0) / 2 := ⟨_, rfl⟩
  obtain ⟨K₂, hK₂⟩ : ∃ K : ℝ, K = 4 * (3125 + K₁) := ⟨_, rfl⟩
  have hK₁0 : 0 ≤ K₁ := by rw [hK₁]; positivity
  have hK₂0 : 0 ≤ K₂ := by rw [hK₂]; positivity
  rw [← hK₁, ← hK₂]
  obtain ⟨Adj, hAdj⟩ : ∃ A : ℝ,
      A = ∑ I, ∑ I', if G.Adj I I' then (m I - m I') ^ 2 else 0 := ⟨_, rfl⟩
  obtain ⟨Var, hVar⟩ : ∃ V : ℝ, V = ∑ a, sd.c a * (f a - m (G.cell a)) ^ 2 := ⟨_, rfl⟩
  have hform : G.form sd.c f = Var + Adj := by rw [hVar, hAdj, hm]; rfl
  have hAdj0 : 0 ≤ Adj := by
    rw [hAdj]
    exact Finset.sum_nonneg fun I _ => Finset.sum_nonneg fun I' _ => by split_ifs <;> positivity
  have hVar0 : 0 ≤ Var := by
    rw [hVar]
    exact Finset.sum_nonneg fun a _ => mul_nonneg (hc a).le (sq_nonneg _)
  have hmhi : 0 ≤ mhi :=
    (lower_cellMass_nonneg G sd.c (fun a => (hc a).le) (G.cell 0)).trans (hmass _)
  have hP0 : ∀ a b, 0 ≤ sd.P a b := fun a b => by
    unfold SpatialData.P
    have := hc b
    have := hD a b
    positivity
  -- translations
  have hA1 : ∑ J, (m J - m (J + (1, 0))) ^ 2 ≤ Adj := by
    rw [hAdj]
    exact lower_adj_bound G m (1, 0) fun J => (lower_step_adj G hox hoy hG J).1
  have hA2 : ∑ J, (m J - m (J + (0, 1))) ^ 2 ≤ Adj := by
    rw [hAdj]
    exact lower_adj_bound G m (0, 1) fun J => (lower_step_adj G hox hoy hG J).2
  have htr := lower_trans G m Adj hA1 hA2
  -- the weights of the offsets
  obtain ⟨τ, hτ⟩ : ∃ τ : Fin G.k₁ × Fin G.k₂ → ℝ, τ = fun v =>
      if cellDist G v 0 ≤ 5 then 1 else K₁ / (cellDist G v 0 : ℝ) ^ 5 := ⟨_, rfl⟩
  have hPc : ∀ a v, ∑ b, (if G.cell b = G.cell a + v then sd.P a b else 0) ≤ τ v := by
    intro a v
    have hle1 : ∑ b, (if G.cell b = G.cell a + v then sd.P a b else 0) ≤ 1 := by
      rw [← hrow a]
      refine Finset.sum_le_sum fun b _ => ?_
      split_ifs
      · exact le_rfl
      · exact hP0 a b
    rw [hτ]
    dsimp only
    split_ifs with hg
    · exact hle1
    · push Not at hg
      obtain ⟨g, hgd⟩ : ∃ g, g = cellDist G v 0 := ⟨_, rfl⟩
      rw [← hgd] at hg ⊢
      obtain ⟨R, hR⟩ : ∃ R : ℕ, R = g / 3 - 1 := ⟨_, rfl⟩
      have hR1 : 1 ≤ R := by omega
      have hRg : 3 * (R + 1) ≤ g := by omega
      have hgR : g ≤ 8 * R := by omega
      have hfar : ∀ b, G.cell b = G.cell a + v → (R : ℝ) ≤ SpatialData.rho ℓ a b := by
        intro b hb
        have h1 := lower_cell_far G hox hoy hG a b
        rw [hb, lower_cellDist_add, ← hgd] at h1
        have h2 : ((R : ℝ) + 1) * 3 ≤ g := by exact_mod_cast (by omega : (R + 1) * 3 ≤ g)
        unfold SpatialData.rho
        rw [le_div_iff₀ (by linarith)]
        nlinarith
      have ht := lower_tail sd hM hℓ hJ hV a R hR1
      calc ∑ b, (if G.cell b = G.cell a + v then sd.P a b else 0)
          ≤ ∑ b, (if (R : ℝ) ≤ SpatialData.rho ℓ a b then sd.P a b else 0) :=
            Finset.sum_le_sum fun b _ => by
              by_cases hb : G.cell b = G.cell a + v
              · rw [ite_eq_left hb, ite_eq_left (hfar b hb)]
              · rw [ite_eq_right hb]
                split_ifs
                · exact hP0 a b
                · exact le_rfl
        _ ≤ (J₆₀ + 18 * CV) / (2 * R ^ 5) := ht
        _ ≤ (max J₆₀ 0 + 18 * max CV 0) / (2 * R ^ 5) := by
            gcongr
            · exact le_max_left _ _
            · exact le_max_left _ _
        _ ≤ K₁ / (g : ℝ) ^ 5 := by
            rw [hK₁, div_le_div_iff₀ (by positivity) (by positivity)]
            have : (g : ℝ) ^ 5 ≤ 8 ^ 5 * (R : ℝ) ^ 5 := by
              rw [← mul_pow]
              exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hgR) 5
            have h0 : 0 ≤ max J₆₀ 0 + 18 * max CV 0 := by positivity
            nlinarith
  have hτω : ∀ v, τ v * (4 * (cellDist G v 0 : ℝ) ^ 2) ≤
      (if cellDist G v 0 = 0 then 0 else K₂ / (cellDist G v 0 : ℝ) ^ 3) := by
    intro v
    obtain ⟨g, hgd⟩ : ∃ g, g = cellDist G v 0 := ⟨_, rfl⟩
    rw [hτ]
    dsimp only
    rw [← hgd]
    split_ifs with h1 h2 h2
    · rw [h2]; simp
    · have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h2
      have hg5 : (g : ℝ) ≤ 5 := by exact_mod_cast h1
      rw [one_mul, le_div_iff₀ (by positivity), hK₂]
      have : (g : ℝ) ^ 5 ≤ 5 ^ 5 := pow_le_pow_left₀ (by positivity) hg5 5
      nlinarith
    · omega
    · have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h2
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity), hK₂]
      have e : K₁ * (4 * (g : ℝ) ^ 2) * (g : ℝ) ^ 3 = 4 * K₁ * (g : ℝ) ^ 5 := by ring
      rw [e]
      nlinarith [pow_pos (by linarith : (0 : ℝ) < g) 5]
  have hlayer : ∑ v : Fin G.k₁ × Fin G.k₂,
      (if cellDist G v 0 = 0 then 0 else K₂ / (cellDist G v 0 : ℝ) ^ 3) ≤ 32 * K₂ := by
    obtain ⟨ω, hω⟩ : ∃ ω : ℕ → ℝ, ω = fun n : ℕ => if n = 0 then 0 else K₂ / (n : ℝ) ^ 3 :=
      ⟨_, rfl⟩
    have e1 : ∀ v : Fin G.k₁ × Fin G.k₂, cellDist G v 0 ∈ Finset.range (G.k₁ + G.k₂) := by
      intro v
      rw [Finset.mem_range]
      have := lower_finDist_lt v.1 0
      have := lower_finDist_lt v.2 0
      simp only [cellDist, Prod.fst_zero, Prod.snd_zero]
      omega
    calc ∑ v : Fin G.k₁ × Fin G.k₂,
          (if cellDist G v 0 = 0 then 0 else K₂ / (cellDist G v 0 : ℝ) ^ 3)
        = ∑ v : Fin G.k₁ × Fin G.k₂, ∑ n ∈ Finset.range (G.k₁ + G.k₂),
            (if cellDist G v 0 = n then ω n else 0) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_ite_eq, ite_eq_left (e1 v), hω]
      _ = ∑ n ∈ Finset.range (G.k₁ + G.k₂),
            ((Finset.univ.filter fun v => cellDist G v 0 = n).card : ℝ) * ω n := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ Finset.range (G.k₁ + G.k₂), (if n = 0 then 0 else 16 * K₂ * ((n : ℝ) ^ 2)⁻¹) := by
          refine Finset.sum_le_sum fun n _ => ?_
          rw [hω]
          dsimp only
          split_ifs with hn
          · simp
          · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
            have hc := lower_card_layer G 0 n (Nat.one_le_iff_ne_zero.2 hn)
            have hc' : ((Finset.univ.filter fun v => cellDist G v 0 = n).card : ℝ) ≤ 16 * n := by
              exact_mod_cast hc
            calc ((Finset.univ.filter fun v => cellDist G v 0 = n).card : ℝ) *
                  (K₂ / (n : ℝ) ^ 3)
                ≤ 16 * n * (K₂ / (n : ℝ) ^ 3) :=
                  mul_le_mul_of_nonneg_right hc' (by positivity)
              _ = 16 * K₂ * ((n : ℝ) ^ 2)⁻¹ := by field_simp
      _ = 16 * K₂ * ∑ n ∈ Finset.range (G.k₁ + G.k₂), (if n = 0 then 0 else ((n : ℝ) ^ 2)⁻¹) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          split_ifs <;> simp
      _ ≤ 16 * K₂ * 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have e : ∀ n ∈ Finset.range (G.k₁ + G.k₂), (if n = 0 then 0 else ((n : ℝ) ^ 2)⁻¹) =
              if 1 ≤ n then ((n : ℝ) ^ 2)⁻¹ else 0 := fun n _ => by
            split_ifs <;> first | rfl | (exfalso; omega)
          rw [Finset.sum_congr rfl e, ← Finset.sum_filter]
          refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
            (t := Finset.Ioo 0 (G.k₁ + G.k₂)) (fun n hn => ?_) (fun n _ _ => by positivity)) ?_
          · simp only [Finset.mem_filter, Finset.mem_range] at hn
            simp only [Finset.mem_Ioo]
            omega
          · simpa using sum_Ioo_inv_sq_le (α := ℝ) 0 (G.k₁ + G.k₂)
      _ = 32 * K₂ := by ring
  -- the cell part of the energy
  have hS : ∑ a, ∑ b, sd.c a * sd.P a b * (m (G.cell a) - m (G.cell b)) ^ 2 ≤
      mhi * Adj * (32 * K₂) := by
    have hdec : ∀ a, ∑ b, sd.c a * sd.P a b * (m (G.cell a) - m (G.cell b)) ^ 2 =
        ∑ v, sd.c a * (∑ b, (if G.cell b = G.cell a + v then sd.P a b else 0)) *
          (m (G.cell a) - m (G.cell a + v)) ^ 2 := by
      intro a
      have : ∀ v, sd.c a * (∑ b, (if G.cell b = G.cell a + v then sd.P a b else 0)) *
          (m (G.cell a) - m (G.cell a + v)) ^ 2 = ∑ b, (if G.cell b = G.cell a + v then
            sd.c a * sd.P a b * (m (G.cell a) - m (G.cell b)) ^ 2 else 0) := fun v => by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        split_ifs with h
        · rw [h]
        · ring
      rw [Finset.sum_congr rfl fun v _ => this v, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single (G.cell b - G.cell a)]
      · rw [ite_eq_left (by abel)]
      · intro v _ hv
        rw [ite_eq_right]
        intro h
        exact hv (by rw [h]; abel)
      · intro h
        exact absurd (Finset.mem_univ _) h
    calc ∑ a, ∑ b, sd.c a * sd.P a b * (m (G.cell a) - m (G.cell b)) ^ 2
        = ∑ v, ∑ a, sd.c a * (∑ b, (if G.cell b = G.cell a + v then sd.P a b else 0)) *
          (m (G.cell a) - m (G.cell a + v)) ^ 2 := by
          rw [Finset.sum_congr rfl fun a _ => hdec a, Finset.sum_comm]
      _ ≤ ∑ v, ∑ a, sd.c a * τ v * (m (G.cell a) - m (G.cell a + v)) ^ 2 :=
          Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun a _ => by
            gcongr
            · exact (hc a).le
            · exact hPc a v
      _ = ∑ v, τ v * ∑ I, G.cellMass sd.c I * (m I - m (I + v)) ^ 2 := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [← lower_sum_cell G sd.c (fun I => (m I - m (I + v)) ^ 2), Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          ring
      _ ≤ ∑ v, τ v * (mhi * (4 * (cellDist G v 0 : ℝ) ^ 2 * Adj)) := by
          refine Finset.sum_le_sum fun v _ => ?_
          have hτ0 : 0 ≤ τ v := by rw [hτ]; dsimp only; split_ifs <;> positivity
          refine mul_le_mul_of_nonneg_left ?_ hτ0
          calc ∑ I, G.cellMass sd.c I * (m I - m (I + v)) ^ 2
              ≤ ∑ I, mhi * (m I - m (I + v)) ^ 2 :=
                Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_right (hmass I) (sq_nonneg _)
            _ = mhi * ∑ I, (m I - m (I + v)) ^ 2 := by rw [Finset.mul_sum]
            _ ≤ mhi * (4 * (cellDist G v 0 : ℝ) ^ 2 * Adj) :=
                mul_le_mul_of_nonneg_left (htr v) hmhi
      _ = mhi * Adj * ∑ v, τ v * (4 * (cellDist G v 0 : ℝ) ^ 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          ring
      _ ≤ mhi * Adj * (32 * K₂) := by
          refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun v _ => hτω v).trans hlayer) ?_
          positivity
  have hsplit := lower_energy_split sd hM G f
  rw [← hm] at hsplit
  rw [← hVar] at hsplit
  rw [hform]
  have hmax : mhi ≤ max mhi 0 := le_max_left _ _
  have h1 : 3 / 2 * (mhi * Adj * (32 * K₂)) ≤ 3 / 2 * max mhi 0 * (32 * K₂) * Adj := by
    have : mhi * Adj * (32 * K₂) ≤ max mhi 0 * (32 * K₂) * Adj := by
      have := mul_le_mul_of_nonneg_right hmax (by positivity : 0 ≤ Adj * (32 * K₂))
      linarith
    linarith
  have h2 : 0 ≤ 3 / 2 * max mhi 0 * (32 * K₂) := by positivity
  nlinarith

/-! ### Weighted quantiles and medians -/

/-- The lower weighted quantile at level `α ∈ (0, 1]` on a cell of positive mass: a value `q`
of `f` on the cell with `c(f ≤ q) ≥ α c(I)` and `c(f < q) < α c(I)` on the cell. -/
private theorem lower_quantile (G : CellGrid l) (c f : Site l → ℝ)
    (I : Fin G.k₁ × Fin G.k₂) (hI : 0 < G.cellMass c I) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ q : ℝ, α * G.cellMass c I ≤ tailLe G c f I q ∧
      (∑ a, if G.cell a = I ∧ f a < q then c a else 0) < α * G.cellMass c I := by
  have hne : (Finset.univ.filter fun a => G.cell a = I).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have : G.cellMass c I = 0 := by
      rw [CellGrid.cellMass, ← Finset.sum_filter, h, Finset.sum_empty]
    linarith
  obtain ⟨amax, hamax, hmax⟩ := (Finset.univ.filter fun a => G.cell a = I).exists_max_image f hne
  have hamaxI : G.cell amax = I := (Finset.mem_filter.1 hamax).2
  have htmax : tailLe G c f I (f amax) = G.cellMass c I := by
    unfold tailLe CellGrid.cellMass
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : G.cell a = I
    · rw [ite_eq_left ⟨ha, hmax a (Finset.mem_filter.2 ⟨Finset.mem_univ a, ha⟩)⟩, ite_eq_left ha]
    · rw [ite_eq_right fun h => ha h.1, ite_eq_right ha]
  obtain ⟨amin, hamin, hmin⟩ := (Finset.univ.filter fun a => G.cell a = I ∧
      α * G.cellMass c I ≤ tailLe G c f I (f a)).exists_min_image f
    ⟨amax, Finset.mem_filter.2 ⟨Finset.mem_univ _, hamaxI, by
      rw [htmax]; nlinarith⟩⟩
  have haminS := (Finset.mem_filter.1 hamin).2
  refine ⟨f amin, haminS.2, ?_⟩
  by_cases hT : (Finset.univ.filter fun a => G.cell a = I ∧ f a < f amin).Nonempty
  · obtain ⟨a', ha', hmax'⟩ :=
      (Finset.univ.filter fun a => G.cell a = I ∧ f a < f amin).exists_max_image f hT
    have ha'T := (Finset.mem_filter.1 ha').2
    have heq : (∑ a, if G.cell a = I ∧ f a < f amin then c a else 0) =
        tailLe G c f I (f a') := by
      unfold tailLe
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : G.cell a = I ∧ f a < f amin
      · rw [ite_eq_left ha, ite_eq_left ⟨ha.1, hmax' a (Finset.mem_filter.2
          ⟨Finset.mem_univ _, ha⟩)⟩]
      · rw [ite_eq_right ha, ite_eq_right]
        intro h
        exact ha ⟨h.1, lt_of_le_of_lt h.2 ha'T.2⟩
    rw [heq]
    by_contra hge
    push Not at hge
    have := hmin a' (Finset.mem_filter.2 ⟨Finset.mem_univ _, ha'T.1, hge⟩)
    linarith [ha'T.2]
  · rw [Finset.not_nonempty_iff_eq_empty] at hT
    have : (∑ a, if G.cell a = I ∧ f a < f amin then c a else 0) = 0 := by
      rw [← Finset.sum_filter, hT, Finset.sum_empty]
    rw [this]
    positivity

/-- Weighted quantiles `l_I ≤ u_I` at level `α ∈ (0, 1/4]` on every cell of positive mass:
closed tails of mass at least `α c(I)` and strict tails of mass at most `α c(I)`. -/
private theorem lower_quantiles (G : CellGrid l) (c f : Site l → ℝ) (hc : ∀ a, 0 < c a)
    (hI : ∀ I, 0 < G.cellMass c I) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1 / 4) :
    ∃ lo hi : Fin G.k₁ × Fin G.k₂ → ℝ, (∀ I, α * G.cellMass c I ≤ tailLe G c f I (lo I)) ∧
      (∀ I, α * G.cellMass c I ≤ tailGe G c f I (hi I)) ∧
      (∀ I, (∑ a, if G.cell a = I ∧ f a < lo I then c a else 0) ≤ α * G.cellMass c I) ∧
      (∀ I, (∑ a, if G.cell a = I ∧ hi I < f a then c a else 0) ≤ α * G.cellMass c I) ∧
      ∀ I, lo I ≤ hi I := by
  have key : ∀ I, ∃ p : ℝ × ℝ, α * G.cellMass c I ≤ tailLe G c f I p.1 ∧
      α * G.cellMass c I ≤ tailGe G c f I p.2 ∧
      (∑ a, if G.cell a = I ∧ f a < p.1 then c a else 0) ≤ α * G.cellMass c I ∧
      (∑ a, if G.cell a = I ∧ p.2 < f a then c a else 0) ≤ α * G.cellMass c I ∧
      p.1 ≤ p.2 := by
    intro I
    obtain ⟨q₁, h₁, h₁'⟩ := lower_quantile G c f I (hI I) hα (by linarith)
    obtain ⟨q₂, h₂, h₂'⟩ := lower_quantile G c (fun a => -f a) I (hI I) hα (by linarith)
    have hge : tailGe G c f I (-q₂) = tailLe G c (fun a => -f a) I q₂ := by
      unfold tailGe tailLe
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 1
      exact propext (and_congr_right fun _ => neg_le)
    have hgt : (∑ a, if G.cell a = I ∧ -q₂ < f a then c a else 0) =
        ∑ a, if G.cell a = I ∧ -f a < q₂ then c a else 0 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 1
      exact propext (and_congr_right fun _ => neg_lt)
    refine ⟨(q₁, -q₂), h₁, by rw [hge]; exact h₂, h₁'.le, by rw [hgt]; exact h₂'.le, ?_⟩
    by_contra hlt
    push Not at hlt
    have hsum : G.cellMass c I ≤ (∑ a, if G.cell a = I ∧ f a < q₁ then c a else 0) +
        ∑ a, if G.cell a = I ∧ -q₂ < f a then c a else 0 := by
      rw [CellGrid.cellMass, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a _ => ?_
      by_cases ha : G.cell a = I
      · rw [ite_eq_left ha]
        by_cases h1 : f a < q₁
        · rw [ite_eq_left ⟨ha, h1⟩]
          split_ifs <;> linarith [hc a]
        · rw [ite_eq_right fun h => h1 h.2, ite_eq_left ⟨ha, by simp only at hlt; linarith⟩,
            zero_add]
      · rw [ite_eq_right ha, ite_eq_right fun h => ha h.1, ite_eq_right fun h => ha h.1]
        simp
    rw [hgt] at hsum
    have := hI I
    have : α * G.cellMass c I ≤ 1 / 4 * G.cellMass c I := mul_le_mul_of_nonneg_right hα1 this.le
    linarith
  choose p hp using key
  exact ⟨fun I => (p I).1, fun I => (p I).2, fun I => (hp I).1, fun I => (hp I).2.1,
    fun I => (hp I).2.2.1, fun I => (hp I).2.2.2.1, fun I => (hp I).2.2.2.2⟩

/-- The clip in both orders controls the difference of the lower quantiles of adjacent cells:
`(l_I − l_{I'})² ≤ C 𝓔_{B_{3r}(I)}(f) + C 𝓔_{B_{3r}(I')}(f)`. -/
private theorem lower_clip_pair (sd : SpatialData l) (G : CellGrid l) {α : ℝ} {r : ℕ} {C : ℝ}
    (hCB : ClipBound sd G α r C) (f : Site l → ℝ) (lo hi : Fin G.k₁ × Fin G.k₂ → ℝ)
    (htl : ∀ I, α * G.cellMass sd.c I ≤ tailLe G sd.c f I (lo I))
    (htg : ∀ I, α * G.cellMass sd.c I ≤ tailGe G sd.c f I (hi I))
    (hlh : ∀ I, lo I ≤ hi I) {I I' : Fin G.k₁ × Fin G.k₂} (h : G.Adj I I') :
    (lo I - lo I') ^ 2 ≤ C * pairEnergy sd (cellBall G (3 * r) I) f +
      C * pairEnergy sd (cellBall G (3 * r) I') f := by
  have hA := hCB f I I' (lo I) (hi I') (Or.inr h) (htl I) (htg I')
  have hB := hCB f I' I (lo I') (hi I) (Or.inr (lower_adj_symm G h)) (htl I') (htg I)
  have h1 := hlh I
  have h2 := hlh I'
  have hA0 : 0 ≤ max (hi I' - lo I) 0 := le_max_right _ _
  have hB0 : 0 ≤ max (hi I - lo I') 0 := le_max_right _ _
  have hA1 : hi I' - lo I ≤ max (hi I' - lo I) 0 := le_max_left _ _
  have hB1 : hi I - lo I' ≤ max (hi I - lo I') 0 := le_max_left _ _
  rcases le_total (lo I) (lo I') with h3 | h3
  · have : (lo I - lo I') ^ 2 ≤ max (hi I' - lo I) 0 ^ 2 := by nlinarith
    nlinarith [sq_nonneg (max (hi I - lo I') 0)]
  · have : (lo I - lo I') ^ 2 ≤ max (hi I - lo I') 0 ^ 2 := by nlinarith
    nlinarith [sq_nonneg (max (hi I' - lo I) 0)]

omit [NeZero l] in
/-- A walk of `n` translations by `e` inside `B_N(I₀)` changes `m` by at most `n q` when each
step inside `B_N(I₀)` changes it by at most `q`. -/
private theorem lower_walk (G : CellGrid l) [NeZero G.k₁] [NeZero G.k₂]
    (m : Fin G.k₁ × Fin G.k₂ → ℝ) (I₀ : Fin G.k₁ × Fin G.k₂) (N : ℕ) (q : ℝ)
    (e : Fin G.k₁ × Fin G.k₂)
    (hstep : ∀ K, cellDist G K I₀ ≤ N → cellDist G (K + e) I₀ ≤ N → |m K - m (K + e)| ≤ q) :
    ∀ (n : ℕ) (K : Fin G.k₁ × Fin G.k₂), (∀ s ≤ n, cellDist G (K + s • e) I₀ ≤ N) →
      |m K - m (K + n • e)| ≤ n * q := by
  intro n
  induction n with
  | zero => intro K _; simp
  | succ n ih =>
    intro K hK
    have h1 := ih K fun s hs => hK s (by omega)
    have h2 := hstep (K + n • e) (hK n (by omega))
      (by rw [add_assoc, ← succ_nsmul]; exact hK (n + 1) le_rfl)
    rw [add_assoc, ← succ_nsmul] at h2
    calc |m K - m (K + (n + 1) • e)|
        ≤ |m K - m (K + n • e)| + |m (K + n • e) - m (K + (n + 1) • e)| := abs_sub_le _ _ _
      _ ≤ n * q + q := add_le_add h1 h2
      _ = ((n + 1 : ℕ) : ℝ) * q := by push_cast; ring

omit [NeZero l] in
/-- Chains of cells: if unit translations inside `B_N(I₀)` change `m` by at most `q`, then
`|m_{I₀} − m_{I₀ + v}| ≤ 2 N q` for `dist_grid(v, 0) ≤ N`. -/
private theorem lower_chain (G : CellGrid l) [NeZero G.k₁] [NeZero G.k₂]
    (m : Fin G.k₁ × Fin G.k₂ → ℝ) (I₀ : Fin G.k₁ × Fin G.k₂) (N : ℕ) (q : ℝ) (hq : 0 ≤ q)
    (hstep : ∀ K e, (e = ((1 : Fin G.k₁), (0 : Fin G.k₂)) ∨ e = (0, 1)) →
      cellDist G K I₀ ≤ N → cellDist G (K + e) I₀ ≤ N → |m K - m (K + e)| ≤ q)
    (v : Fin G.k₁ × Fin G.k₂) (hv : cellDist G v 0 ≤ N) : |m I₀ - m (I₀ + v)| ≤ 2 * N * q := by
  have hdir : ∀ e₀ : Fin G.k₁ × Fin G.k₂, (e₀ = (1, 0) ∨ e₀ = (0, 1)) →
      ∀ e, (e = e₀ ∨ e = -e₀) → ∀ K, cellDist G K I₀ ≤ N → cellDist G (K + e) I₀ ≤ N →
        |m K - m (K + e)| ≤ q := by
    intro e₀ he₀ e he K hK hKe
    rcases he with rfl | rfl
    · exact hstep K e he₀ hK hKe
    · have := hstep (K + -e₀) e₀ he₀ hKe (by rw [neg_add_cancel_right]; exact hK)
      rw [neg_add_cancel_right, abs_sub_comm] at this
      exact this
  have hd0 : ∀ w : Fin G.k₁ × Fin G.k₂, cellDist G (I₀ + w) I₀ = cellDist G w 0 := fun w => by
    rw [lower_cellDist_comm, lower_cellDist_add]
  obtain ⟨ε₁, hε₁, hv₁⟩ := lower_fin_rep v.1
  obtain ⟨ε₂, hε₂, hv₂⟩ := lower_fin_rep v.2
  obtain ⟨n₁, hn₁⟩ : ∃ n, n = finDist v.1 0 := ⟨_, rfl⟩
  obtain ⟨n₂, hn₂⟩ : ∃ n, n = finDist v.2 0 := ⟨_, rfl⟩
  rw [← hn₁] at hv₁
  rw [← hn₂] at hv₂
  have hn₁N : n₁ ≤ N := by
    have : n₁ ≤ cellDist G v 0 := by rw [hn₁]; exact le_max_left _ _
    omega
  have hn₂N : n₂ ≤ N := by
    have : n₂ ≤ cellDist G v 0 := by rw [hn₂]; exact le_max_right _ _
    omega
  have he₁ : ((ε₁, 0) : Fin G.k₁ × Fin G.k₂) = (1, 0) ∨
      ((ε₁, 0) : Fin G.k₁ × Fin G.k₂) = -(1, 0) := by
    rcases hε₁ with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (by simp)
  have he₂ : ((0, ε₂) : Fin G.k₁ × Fin G.k₂) = (0, 1) ∨
      ((0, ε₂) : Fin G.k₁ × Fin G.k₂) = -(0, 1) := by
    rcases hε₂ with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (by simp)
  have w1 := lower_walk G m I₀ N q _ (hdir _ (Or.inl rfl) _ he₁) n₁ I₀ (fun s hs => by
    rw [hd0]
    simp only [cellDist, Prod.smul_mk, smul_zero, Prod.fst_zero, Prod.snd_zero,
      lower_finDist_self]
    have := lower_fin_small hε₁ s
    omega)
  have w2 := lower_walk G m I₀ N q _ (hdir _ (Or.inr rfl) _ he₂) n₂ (I₀ + n₁ • (ε₁, 0))
    (fun s hs => by
      rw [add_assoc, hd0]
      simp only [cellDist, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, zero_add,
        Prod.fst_zero, Prod.snd_zero]
      rw [← hv₁, ← hn₁]
      have := lower_fin_small hε₂ s
      omega)
  have hv' : I₀ + v = I₀ + n₁ • (ε₁, 0) + n₂ • (0, ε₂) := by
    rw [add_assoc]
    congr 1
    exact Prod.ext (by simp [← hv₁]) (by simp [← hv₂])
  rw [hv']
  calc |m I₀ - m (I₀ + n₁ • (ε₁, 0) + n₂ • (0, ε₂))|
      ≤ |m I₀ - m (I₀ + n₁ • (ε₁, 0))| +
        |m (I₀ + n₁ • (ε₁, 0)) - m (I₀ + n₁ • (ε₁, 0) + n₂ • (0, ε₂))| := abs_sub_le _ _ _
    _ ≤ n₁ * q + n₂ * q := add_le_add w1 w2
    _ ≤ N * q + N * q :=
        add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hn₁N) hq)
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hn₂N) hq)
    _ = 2 * N * q := by ring

/-! ### Kernel mass of far and of small sets -/

/-- The kernel mass of a set from `J_0`: `𝒫_x(S) ≤ (ε/2) J₀ + c(S)/(2ε)` for `ε > 0`. -/
private theorem lower_set_kernel (sd : SpatialData l) (hM : sd.IsMarkov) {ℓ J₀ : ℝ}
    (hJ : sd.Jmom ℓ 0 ≤ J₀) (x : Site l) (S : Finset (Site l)) {ε : ℝ} (hε : 0 < ε) :
    ∑ z ∈ S, sd.P x z ≤ ε / 2 * J₀ + 1 / (2 * ε) * ∑ z ∈ S, sd.c z := by
  obtain ⟨hc, -, hD, -⟩ := hM
  have hJx : ∑ z, sd.c z * sd.D x z ^ 2 ≤ J₀ := by
    have := (le_ciSup (Finite.bddAbove_range _) x).trans hJ
    simpa using this
  have hpt : ∀ z, sd.P x z ≤ ε / 2 * (sd.c z * sd.D x z ^ 2) + 1 / (2 * ε) * sd.c z := fun z => by
    unfold SpatialData.P
    have key : sd.D x z * sd.c z = ε / 2 * (sd.c z * sd.D x z ^ 2) + 1 / (2 * ε) * sd.c z -
        sd.c z * (ε * sd.D x z - 1) ^ 2 / (2 * ε) := by
      field_simp
      ring
    rw [key]
    have := hc z
    have : 0 ≤ sd.c z * (ε * sd.D x z - 1) ^ 2 / (2 * ε) := by positivity
    linarith
  calc ∑ z ∈ S, sd.P x z
      ≤ ∑ z ∈ S, (ε / 2 * (sd.c z * sd.D x z ^ 2) + 1 / (2 * ε) * sd.c z) :=
        Finset.sum_le_sum fun z _ => hpt z
    _ = ε / 2 * (∑ z ∈ S, sd.c z * sd.D x z ^ 2) + 1 / (2 * ε) * ∑ z ∈ S, sd.c z := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ ε / 2 * J₀ + 1 / (2 * ε) * ∑ z ∈ S, sd.c z := by
        gcongr
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          fun z _ _ => ?_) hJx
        have := hc z
        positivity

/-- The kernel mass outside `B_{r₀}(I(x))` on a cyclically ordered comparable grid:
at most `(J₆₀ + 18 C_V)/(2R₀⁵)` when `r₀ ≥ 3R₀ + 3`. -/
private theorem lower_far_kernel (sd : SpatialData l) (hM : sd.IsMarkov) (G : CellGrid l)
    {ℓ J₆₀ CV : ℝ} (hℓ : 1 ≤ ℓ) (hG : G.Comparable (1 / 3) 1 ℓ)
    (hox : ∀ t : ZMod l, (G.cx (t + 1)).val = (G.cx t).val ∨
      (G.cx (t + 1)).val = ((G.cx t).val + 1) % G.k₁)
    (hoy : ∀ t : ZMod l, (G.cy (t + 1)).val = (G.cy t).val ∨
      (G.cy (t + 1)).val = ((G.cy t).val + 1) % G.k₂)
    (hJ : sd.Jmom ℓ 60 ≤ J₆₀) (hV : BallMassLe sd ℓ CV) (x : Site l) {r₀ R₀ : ℕ}
    (hR₀ : 1 ≤ R₀) (hr : 3 * R₀ + 3 ≤ r₀) :
    ∑ z ∈ Finset.univ.filter (fun z => ¬cellDist G (G.cell z) (G.cell x) ≤ r₀), sd.P x z ≤
      (J₆₀ + 18 * CV) / (2 * R₀ ^ 5) := by
  have hP0 : ∀ z, 0 ≤ sd.P x z := fun z => by
    unfold SpatialData.P
    have := hM.1 z
    have := hM.2.2.1 x z
    positivity
  refine le_trans ?_ (lower_tail sd hM hℓ hJ hV x R₀ hR₀)
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun z _ => ?_
  by_cases h1 : cellDist G (G.cell z) (G.cell x) ≤ r₀
  · rw [ite_eq_right fun h => h h1]
    split_ifs
    · exact hP0 z
    · exact le_rfl
  · rw [ite_eq_left h1]
    have h2 : (R₀ : ℝ) ≤ SpatialData.rho ℓ x z := by
      have h3 := lower_cell_far G hox hoy hG x z
      rw [lower_cellDist_comm] at h3
      have h4 : ((R₀ : ℝ) + 1) * 3 ≤ cellDist G (G.cell z) (G.cell x) := by
        exact_mod_cast (by omega : (R₀ + 1) * 3 ≤ cellDist G (G.cell z) (G.cell x))
      unfold SpatialData.rho
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    rw [ite_eq_left h2]

/-- The mass of the strict tails over the cells of `B_{r₀}(I)` is at most
`(2r₀ + 2)² · 2α m₊` when each strict tail of `J` has mass at most `α c(J) ≤ α m₊`. -/
private theorem lower_cbad (G : CellGrid l) (c f : Site l → ℝ) (lo hi : Fin G.k₁ × Fin G.k₂ → ℝ)
    {α mhi : ℝ} (hα : 0 ≤ α) (hmhi : 0 ≤ mhi)
    (hsl : ∀ J, (∑ a, if G.cell a = J ∧ f a < lo J then c a else 0) ≤ α * G.cellMass c J)
    (hsh : ∀ J, (∑ a, if G.cell a = J ∧ hi J < f a then c a else 0) ≤ α * G.cellMass c J)
    (hmass : ∀ J, G.cellMass c J ≤ mhi) (hc : ∀ a, 0 ≤ c a) (I : Fin G.k₁ × Fin G.k₂)
    (r₀ : ℕ) :
    ∑ z ∈ Finset.univ.filter (fun z => cellDist G (G.cell z) I ≤ r₀ ∧
      (f z < lo (G.cell z) ∨ hi (G.cell z) < f z)), c z ≤
        ((2 * r₀ + 2) ^ 2 : ℕ) * (2 * α * mhi) := by
  rw [Finset.sum_filter, lower_sum_fiber G]
  have hJ : ∀ J, ∑ a, (if G.cell a = J then (if cellDist G (G.cell a) I ≤ r₀ ∧
      (f a < lo (G.cell a) ∨ hi (G.cell a) < f a) then c a else 0) else 0) ≤
        (if cellDist G J I ≤ r₀ then 2 * α * mhi else 0) := fun J => by
    split_ifs with hd
    · calc ∑ a, (if G.cell a = J then (if cellDist G (G.cell a) I ≤ r₀ ∧
            (f a < lo (G.cell a) ∨ hi (G.cell a) < f a) then c a else 0) else 0)
          ≤ ∑ a, ((if G.cell a = J ∧ f a < lo J then c a else 0) +
              (if G.cell a = J ∧ hi J < f a then c a else 0)) :=
            Finset.sum_le_sum fun a _ => by
              by_cases ha : G.cell a = J
              · rw [ite_eq_left ha]
                have h0 := hc a
                by_cases h1 : cellDist G (G.cell a) I ≤ r₀ ∧
                    (f a < lo (G.cell a) ∨ hi (G.cell a) < f a)
                · rw [ite_eq_left h1]
                  rcases h1.2 with h | h
                  · rw [ha] at h
                    rw [ite_eq_left ⟨ha, h⟩]
                    split_ifs <;> linarith
                  · rw [ha] at h
                    rw [ite_eq_left (c := G.cell a = J ∧ hi J < f a) ⟨ha, h⟩]
                    split_ifs <;> linarith
                · rw [ite_eq_right h1]
                  split_ifs <;> linarith
              · rw [ite_eq_right ha, ite_eq_right fun h => ha h.1, ite_eq_right fun h => ha h.1,
                  add_zero]
        _ ≤ α * G.cellMass c J + α * G.cellMass c J := by
            rw [Finset.sum_add_distrib]
            exact add_le_add (hsl J) (hsh J)
        _ ≤ 2 * α * mhi := by nlinarith [hmass J]
    · refine le_of_eq (Finset.sum_eq_zero fun a _ => ?_)
      split_ifs with h1 h2
      · subst h1
        exact absurd h2.1 hd
      · rfl
      · rfl
  calc ∑ J, ∑ a, (if G.cell a = J then (if cellDist G (G.cell a) I ≤ r₀ ∧
        (f a < lo (G.cell a) ∨ hi (G.cell a) < f a) then c a else 0) else 0)
      ≤ ∑ J, (if cellDist G J I ≤ r₀ then 2 * α * mhi else 0) := Finset.sum_le_sum fun J _ => hJ J
    _ = ((Finset.univ.filter fun J => cellDist G J I ≤ r₀).card : ℝ) * (2 * α * mhi) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 * r₀ + 2) ^ 2 : ℕ) * (2 * α * mhi) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have : (Finset.univ.filter fun J => cellDist G J I ≤ r₀) =
            Finset.univ.filter fun J => cellDist G I J ≤ r₀ :=
          Finset.filter_congr fun J _ => by rw [lower_cellDist_comm]
        rw [this]
        exact_mod_cast lower_card_ball G I r₀

/-! ### The lower inequality -/

/-- Good endpoints control the deviation on a cell: if from each `x ∈ I` the kernel puts mass at
least `1/2` on a set `Good ⊆ B` on which `(f_z − t)² ≤ Q`, then
`∑_{a ∈ I} c(a)(f_a − t)² ≤ 8 𝓔_B(f) + 4 m₊ Q`. -/
private theorem lower_var_cell (sd : SpatialData l) (hM : sd.IsMarkov) (G : CellGrid l)
    (f : Site l → ℝ) (I : Fin G.k₁ × Fin G.k₂) (t : ℝ) (Good B : Finset (Site l))
    (hGB : Good ⊆ B) (hIB : ∀ x, G.cell x = I → x ∈ B) {Q mhi : ℝ} (hQ0 : 0 ≤ Q)
    (hgood : ∀ x, G.cell x = I → 1 / 2 ≤ ∑ z ∈ Good, sd.P x z)
    (hQ : ∀ z ∈ Good, (f z - t) ^ 2 ≤ Q) (hmass : G.cellMass sd.c I ≤ mhi) :
    ∑ a, (if G.cell a = I then sd.c a * (f a - t) ^ 2 else 0) ≤
      8 * pairEnergy sd B f + 4 * mhi * Q := by
  obtain ⟨hc, -, hD, hrow⟩ := hM
  have hP0 : ∀ x z, 0 ≤ sd.P x z := fun x z => by
    unfold SpatialData.P
    have := hc z
    have := hD x z
    positivity
  have hx : ∀ x, G.cell x = I →
      (f x - t) ^ 2 ≤ 4 * (∑ z ∈ B, sd.P x z * (f x - f z) ^ 2) + 4 * Q := by
    intro x hxI
    have g := hgood x hxI
    have h1 : 1 / 2 * (f x - t) ^ 2 ≤ ∑ z ∈ Good, sd.P x z * (f x - t) ^ 2 := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right g (sq_nonneg _)
    have h2 : ∑ z ∈ Good, sd.P x z * (f x - t) ^ 2 ≤
        ∑ z ∈ Good, (2 * (sd.P x z * (f x - f z) ^ 2) + 2 * Q * sd.P x z) :=
      Finset.sum_le_sum fun z hz => by
        have e : (f x - t) ^ 2 ≤ 2 * (f x - f z) ^ 2 + 2 * Q := by
          nlinarith [sq_nonneg (f x - f z - (f z - t)), hQ z hz]
        have := mul_le_mul_of_nonneg_left e (hP0 x z)
        linarith
    have h3 : ∑ z ∈ Good, sd.P x z * (f x - f z) ^ 2 ≤ ∑ z ∈ B, sd.P x z * (f x - f z) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hGB fun z _ _ =>
        mul_nonneg (hP0 x z) (sq_nonneg _)
    have h4 : ∑ z ∈ Good, sd.P x z ≤ 1 := by
      rw [← hrow x]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun z _ _ => hP0 x z
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h2
    nlinarith
  have hw : ∀ a z, 0 ≤ sd.c a * sd.P a z * (f a - f z) ^ 2 := fun a z =>
    mul_nonneg (mul_nonneg (hc a).le (hP0 a z)) (sq_nonneg _)
  calc ∑ a, (if G.cell a = I then sd.c a * (f a - t) ^ 2 else 0)
      ≤ ∑ a, ((if G.cell a = I then 4 * ∑ z ∈ B, sd.c a * sd.P a z * (f a - f z) ^ 2 else 0) +
          4 * Q * (if G.cell a = I then sd.c a else 0)) := Finset.sum_le_sum fun a _ => by
        split_ifs with ha
        · have := mul_le_mul_of_nonneg_left (hx a ha) (hc a).le
          have e0 : ∑ z ∈ B, sd.c a * sd.P a z * (f a - f z) ^ 2 =
              sd.c a * ∑ z ∈ B, sd.P a z * (f a - f z) ^ 2 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun z _ => by ring
          rw [e0]
          linarith
        · simp
    _ = 4 * (∑ a ∈ Finset.univ.filter (fun a => G.cell a = I), ∑ z ∈ B,
          sd.c a * sd.P a z * (f a - f z) ^ 2) + 4 * Q * G.cellMass sd.c I := by
        have e1 : ∑ a, (if G.cell a = I then 4 * ∑ z ∈ B, sd.c a * sd.P a z * (f a - f z) ^ 2
            else 0) = 4 * ∑ a ∈ Finset.univ.filter (fun a => G.cell a = I), ∑ z ∈ B,
              sd.c a * sd.P a z * (f a - f z) ^ 2 := by
          rw [Finset.sum_filter, Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
        have e2 : ∑ a, 4 * Q * (if G.cell a = I then sd.c a else 0) =
            4 * Q * G.cellMass sd.c I := by
          rw [← Finset.mul_sum]
          rfl
        rw [Finset.sum_add_distrib, e1, e2]
    _ ≤ 4 * (∑ a ∈ B, ∑ z ∈ B, sd.c a * sd.P a z * (f a - f z) ^ 2) + 4 * Q * mhi :=
        add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (fun a ha => hIB a (Finset.mem_filter.1 ha).2)
          fun a _ _ => Finset.sum_nonneg fun z _ => hw a z) (by norm_num))
          (mul_le_mul_of_nonneg_left hmass (by positivity))
    _ = 8 * pairEnergy sd B f + 4 * mhi * Q := by
        unfold pairEnergy
        ring

open scoped Classical in
/-- The lower inequality of (17.3) on a cyclically ordered comparable grid from the clip at
`(α, r, C)`, given that the kernel puts mass at most `1/8` outside `B_{r₀}(I(x))` and at most
`1/4` on every set of mass at most `(2r₀ + 2)² · 2α m₊`. -/
private theorem lower_lower_core (sd : SpatialData l) (G : CellGrid l) (ℓ : ℝ)
    (hM : sd.IsMarkov) (hG : G.Comparable (1 / 3) 1 ℓ)
    (hox : ∀ t : ZMod l, (G.cx (t + 1)).val = (G.cx t).val ∨
      (G.cx (t + 1)).val = ((G.cx t).val + 1) % G.k₁)
    (hoy : ∀ t : ZMod l, (G.cy (t + 1)).val = (G.cy t).val ∨
      (G.cy (t + 1)).val = ((G.cy t).val + 1) % G.k₂)
    {mlo mhi : ℝ} (hmlo : 0 < mlo) (hmass : ∀ I, mlo ≤ G.cellMass sd.c I ∧ G.cellMass sd.c I ≤ mhi)
    {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1 / 4) (r₀ r : ℕ) {C : ℝ} (hC : 0 < C)
    (hCB : ClipBound sd G α r C)
    (hfar : ∀ x, ∑ z ∈ Finset.univ.filter (fun z => ¬cellDist G (G.cell z) (G.cell x) ≤ r₀),
      sd.P x z ≤ 1 / 8)
    (hbad : ∀ x (S : Finset (Site l)), ∑ z ∈ S, sd.c z ≤ ((2 * r₀ + 2) ^ 2 : ℕ) * (2 * α * mhi) →
      ∑ z ∈ S, sd.P x z ≤ 1 / 4)
    (K₁ K₂ : ℝ) (hK₁ : K₁ = 8 + 4 * mhi * (2 * C + 16 * r₀ ^ 2 * C))
    (hK₂ : K₂ = 3 * (2 * K₁ / mlo + 2 * C)) (f : Site l → ℝ) :
    G.form sd.c f ≤
      (K₁ + 16 * K₂) * ((2 * (3 * r + r₀ + 1) + 2) ^ 2 : ℕ) * pairEnergy sd Finset.univ f := by
  have : NeZero G.k₁ := NeZero.of_pos (Fin.pos (G.cx 0))
  have : NeZero G.k₂ := NeZero.of_pos (Fin.pos (G.cy 0))
  have hM' := hM
  obtain ⟨hc, -, hD, hrow⟩ := hM'
  have hpos : ∀ I, 0 < G.cellMass sd.c I := fun I => hmlo.trans_le (hmass I).1
  have hmhi : 0 ≤ mhi := (hpos (G.cell 0)).le.trans (hmass _).2
  have hK₁0 : 0 ≤ K₁ := by rw [hK₁]; positivity
  have hK₂0 : 0 ≤ K₂ := by rw [hK₂]; positivity
  have hP0 : ∀ x z, 0 ≤ sd.P x z := fun x z => by
    unfold SpatialData.P
    have := hc z
    have := hD x z
    positivity
  have hEnn := lower_pairEnergy_nonneg sd hc hD
  have hmono := fun {S T : Finset (Site l)} (h : S ⊆ T) => lower_pairEnergy_mono sd hc hD h f
  obtain ⟨lo, hi, htl, htg, hsl, hsh, hlh⟩ := lower_quantiles G sd.c f hc hpos hα hα1
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = 3 * r + r₀ := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : Fin G.k₁ × Fin G.k₂ → ℝ,
      E = fun I => pairEnergy sd (cellBall G R I) f := ⟨_, rfl⟩
  obtain ⟨E', hE'⟩ : ∃ E : Fin G.k₁ × Fin G.k₂ → ℝ,
      E = fun I => pairEnergy sd (cellBall G (R + 1) I) f := ⟨_, rfl⟩
  have hE0 : ∀ I, 0 ≤ E I := fun I => by rw [hE]; exact hEnn _ f
  have hEE' : ∀ I, E I ≤ E' I := fun I => by
    rw [hE, hE']
    exact hmono (lower_cellBall_sub G (by rw [lower_cellDist_self]; omega))
  have h3E : ∀ K I, cellDist G K I ≤ r₀ → pairEnergy sd (cellBall G (3 * r) K) f ≤ E I :=
    fun K I h => by rw [hE]; exact hmono (lower_cellBall_sub G (by omega))
  -- steps between neighbouring cells inside `B_{r₀}(I)`
  have hstepq : ∀ I K e, (e = ((1 : Fin G.k₁), (0 : Fin G.k₂)) ∨ e = (0, 1)) →
      cellDist G K I ≤ r₀ → cellDist G (K + e) I ≤ r₀ →
        |lo K - lo (K + e)| ≤ Real.sqrt (2 * C * E I) := by
    intro I K e he hK hKe
    have hstep : K + e = K ∨ G.Adj K (K + e) := by
      rcases he with rfl | rfl
      · exact (lower_step_adj G hox hoy hG K).1
      · exact (lower_step_adj G hox hoy hG K).2
    rcases hstep with h | h
    · rw [h, sub_self, abs_zero]
      exact Real.sqrt_nonneg _
    · refine Real.abs_le_sqrt ?_
      have := lower_clip_pair sd G hCB f lo hi htl htg hlh h
      have h1 := h3E K I hK
      have h2 := h3E (K + e) I hKe
      nlinarith
  have hchain : ∀ I J, cellDist G J I ≤ r₀ → (lo J - lo I) ^ 2 ≤ 8 * r₀ ^ 2 * C * E I := by
    intro I J hJ
    have hv : cellDist G (J - I) 0 ≤ r₀ := by
      rw [← lower_cellDist_add G I, add_sub_cancel, lower_cellDist_comm]
      exact hJ
    have h := lower_chain G lo I r₀ _ (Real.sqrt_nonneg _) (hstepq I) (J - I) hv
    rw [add_sub_cancel] at h
    have h0 : 0 ≤ 2 * C * E I := by have := hE0 I; positivity
    calc (lo J - lo I) ^ 2 = |lo I - lo J| ^ 2 := by rw [sq_abs]; ring
      _ ≤ (2 * r₀ * Real.sqrt (2 * C * E I)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h 2
      _ = 4 * r₀ ^ 2 * (2 * C * E I) := by rw [mul_pow, Real.sq_sqrt h0]; ring
      _ = 8 * r₀ ^ 2 * C * E I := by ring
  -- good endpoints
  have hQ : ∀ I z, cellDist G (G.cell z) I ≤ r₀ → lo (G.cell z) ≤ f z → f z ≤ hi (G.cell z) →
      (f z - lo I) ^ 2 ≤ (2 * C + 16 * r₀ ^ 2 * C) * E I := by
    intro I z hz h1 h2
    have hA := hCB f (G.cell z) (G.cell z) (lo (G.cell z)) (hi (G.cell z)) (Or.inl rfl)
      (htl _) (htg _)
    have hA' := h3E (G.cell z) I hz
    have hm : f z - lo (G.cell z) ≤ max (hi (G.cell z) - lo (G.cell z)) 0 :=
      le_max_of_le_left (by linarith)
    have hsq : (f z - lo (G.cell z)) ^ 2 ≤ C * E I := by
      have : (f z - lo (G.cell z)) ^ 2 ≤ max (hi (G.cell z) - lo (G.cell z)) 0 ^ 2 :=
        pow_le_pow_left₀ (by linarith) hm 2
      nlinarith
    have hch := hchain I (G.cell z) hz
    nlinarith [sq_nonneg (f z - lo (G.cell z) - (lo (G.cell z) - lo I))]
  have hgood : ∀ I x, G.cell x = I → 1 / 2 ≤ ∑ z ∈ (cellBall G r₀ I).filter
      (fun z => lo (G.cell z) ≤ f z ∧ f z ≤ hi (G.cell z)), sd.P x z := by
    intro I x hx
    have hF := hfar x
    rw [hx] at hF
    have hB := hbad x _ (lower_cbad G sd.c f lo hi hα.le hmhi hsl hsh (fun J => (hmass J).2)
      (fun a => (hc a).le) I r₀)
    have htot : ∑ z, sd.P x z ≤ (∑ z ∈ (cellBall G r₀ I).filter
        (fun z => lo (G.cell z) ≤ f z ∧ f z ≤ hi (G.cell z)), sd.P x z) +
          (∑ z ∈ Finset.univ.filter (fun z => ¬cellDist G (G.cell z) I ≤ r₀), sd.P x z) +
            ∑ z ∈ Finset.univ.filter (fun z => cellDist G (G.cell z) I ≤ r₀ ∧
              (f z < lo (G.cell z) ∨ hi (G.cell z) < f z)), sd.P x z := by
      rw [cellBall, Finset.filter_filter, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun z _ => ?_
      have := hP0 x z
      by_cases h1 : cellDist G (G.cell z) I ≤ r₀
      · by_cases h2 : lo (G.cell z) ≤ f z ∧ f z ≤ hi (G.cell z)
        · rw [ite_eq_left ⟨h1, h2⟩]
          split_ifs <;> linarith
        · rw [ite_eq_right fun h => h2 h.2, ite_eq_right fun h => h h1,
            ite_eq_left ⟨h1, by
              by_contra h3
              push Not at h3
              exact h2 ⟨h3.1, h3.2⟩⟩]
          linarith
      · rw [ite_eq_right fun h => h1 h.1, ite_eq_left h1]
        split_ifs <;> linarith
    have h1 : ∑ z, sd.P x z = 1 := hrow x
    rw [h1] at htot
    linarith
  have hvar : ∀ I, ∑ a, (if G.cell a = I then sd.c a * (f a - lo I) ^ 2 else 0) ≤ K₁ * E I := by
    intro I
    have h := lower_var_cell sd hM G f I (lo I) _ (cellBall G r₀ I)
      (Q := (2 * C + 16 * r₀ ^ 2 * C) * E I) (mhi := mhi) (Finset.filter_subset _ _)
      (fun x hx => by
        simp only [cellBall, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hx, lower_cellDist_self]
        exact Nat.zero_le _)
      (by have := hE0 I; positivity) (hgood I)
      (fun z hz => by
        simp only [cellBall, Finset.mem_filter, Finset.mem_univ, true_and] at hz
        exact hQ I z hz.1 hz.2.1 hz.2.2) (hmass I).2
    have hB : pairEnergy sd (cellBall G r₀ I) f ≤ E I := by
      rw [hE]
      exact hmono (lower_cellBall_sub G (by rw [lower_cellDist_self]; omega))
    rw [hK₁]
    nlinarith
  -- the cell means
  obtain ⟨m, hm⟩ : ∃ m : Fin G.k₁ × Fin G.k₂ → ℝ, m = G.cellMean sd.c f := ⟨_, rfl⟩
  have hsplit : ∀ J, ∑ a, (if G.cell a = J then sd.c a * (f a - lo J) ^ 2 else 0) =
      (∑ a, (if G.cell a = J then sd.c a * (f a - m J) ^ 2 else 0)) +
        G.cellMass sd.c J * (m J - lo J) ^ 2 := fun J => by
    rw [hm]
    exact lower_mean_split G sd.c f J (hpos J).ne' (lo J)
  have hdev0 : ∀ J, 0 ≤ ∑ a, (if G.cell a = J then sd.c a * (f a - m J) ^ 2 else 0) :=
    fun J => Finset.sum_nonneg fun a _ => by
      split_ifs
      · exact mul_nonneg (hc a).le (sq_nonneg _)
      · exact le_rfl
  have hmlo' : ∀ J, (m J - lo J) ^ 2 ≤ K₁ * E J / mlo := fun J => by
    rw [le_div_iff₀ hmlo]
    have h1 := hvar J
    rw [hsplit J] at h1
    have h2 := hdev0 J
    have h3 : mlo * (m J - lo J) ^ 2 ≤ G.cellMass sd.c J * (m J - lo J) ^ 2 :=
      mul_le_mul_of_nonneg_right (hmass J).1 (sq_nonneg _)
    nlinarith
  have hpair : ∀ I I', G.Adj I I' → (m I - m I') ^ 2 ≤ K₂ * E' I := by
    intro I I' h
    have hd : cellDist G I' I ≤ 1 := by
      rw [lower_cellDist_comm]
      exact lower_adj_cellDist G hox hoy h
    have h1 : (m I - lo I) ^ 2 ≤ K₁ * E' I / mlo :=
      (hmlo' I).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hEE' I) hK₁0)
        hmlo.le)
    have h2 : (m I' - lo I') ^ 2 ≤ K₁ * E' I / mlo := by
      refine (hmlo' I').trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hK₁0)
        hmlo.le)
      rw [hE, hE']
      exact hmono (lower_cellBall_sub G (by omega))
    have h3 := lower_clip_pair sd G hCB f lo hi htl htg hlh h
    have h4 : pairEnergy sd (cellBall G (3 * r) I) f ≤ E' I := by
      rw [hE']
      exact hmono (lower_cellBall_sub G (by rw [lower_cellDist_self]; omega))
    have h5 : pairEnergy sd (cellBall G (3 * r) I') f ≤ E' I := by
      rw [hE']
      exact hmono (lower_cellBall_sub G (by omega))
    have h6 : (m I - m I') ^ 2 ≤
        3 * (m I - lo I) ^ 2 + 3 * (lo I - lo I') ^ 2 + 3 * (m I' - lo I') ^ 2 := by
      nlinarith [sq_nonneg (m I - lo I - (lo I - lo I')),
        sq_nonneg (lo I - lo I' + (m I' - lo I')), sq_nonneg (m I - lo I + (m I' - lo I'))]
    rw [hK₂]
    have e : 3 * (2 * K₁ / mlo + 2 * C) * E' I =
        3 * (K₁ * E' I / mlo) + 3 * (C * E' I + C * E' I) + 3 * (K₁ * E' I / mlo) := by ring
    rw [e]
    nlinarith
  -- assembly
  have hVar : ∑ a, sd.c a * (f a - m (G.cell a)) ^ 2 ≤ ∑ I, K₁ * E' I := by
    rw [lower_sum_fiber G]
    refine Finset.sum_le_sum fun J _ => ?_
    have e : ∑ a, (if G.cell a = J then sd.c a * (f a - m (G.cell a)) ^ 2 else 0) =
        ∑ a, (if G.cell a = J then sd.c a * (f a - m J) ^ 2 else 0) :=
      Finset.sum_congr rfl fun a _ => by
        split_ifs with h
        · rw [h]
        · rfl
    rw [e]
    have h1 := hvar J
    rw [hsplit J] at h1
    have h2 : 0 ≤ G.cellMass sd.c J * (m J - lo J) ^ 2 :=
      mul_nonneg (hpos J).le (sq_nonneg _)
    have h3 : K₁ * E J ≤ K₁ * E' J := mul_le_mul_of_nonneg_left (hEE' J) hK₁0
    linarith
  have hAdj : ∑ I, ∑ I', (if G.Adj I I' then (m I - m I') ^ 2 else 0) ≤ ∑ I, 16 * K₂ * E' I := by
    refine Finset.sum_le_sum fun I _ => ?_
    have hE'0 : 0 ≤ E' I := by rw [hE']; exact hEnn _ f
    calc ∑ I', (if G.Adj I I' then (m I - m I') ^ 2 else 0)
        ≤ ∑ I', (if cellDist G I I' ≤ 1 then K₂ * E' I else 0) :=
          Finset.sum_le_sum fun I' _ => by
            by_cases h : G.Adj I I'
            · rw [ite_eq_left h, ite_eq_left (lower_adj_cellDist G hox hoy h)]
              exact hpair I I' h
            · rw [ite_eq_right h]
              split_ifs <;> positivity
      _ = ((Finset.univ.filter fun I' => cellDist G I I' ≤ 1).card : ℝ) * (K₂ * E' I) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ 16 * (K₂ * E' I) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast lower_card_ball G I 1
      _ = 16 * K₂ * E' I := by ring
  have hov := lower_overlap sd hc hD G (R + 1) f
  have hform : G.form sd.c f = (∑ a, sd.c a * (f a - m (G.cell a)) ^ 2) +
      ∑ I, ∑ I', (if G.Adj I I' then (m I - m I') ^ 2 else 0) := by rw [hm]; rfl
  have hsumE : ∑ I, E' I ≤ ((2 * (R + 1) + 2) ^ 2 : ℕ) * pairEnergy sd Finset.univ f := by
    rw [hE']
    exact hov
  rw [hform, ← hR]
  calc (∑ a, sd.c a * (f a - m (G.cell a)) ^ 2) +
        ∑ I, ∑ I', (if G.Adj I I' then (m I - m I') ^ 2 else 0)
      ≤ (∑ I, K₁ * E' I) + ∑ I, 16 * K₂ * E' I := add_le_add hVar hAdj
    _ = (K₁ + 16 * K₂) * ∑ I, E' I := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun I _ => ?_
        ring
    _ ≤ (K₁ + 16 * K₂) * (((2 * (R + 1) + 2) ^ 2 : ℕ) * pairEnergy sd Finset.univ f) :=
        mul_le_mul_of_nonneg_left hsumE (by positivity)
    _ = (K₁ + 16 * K₂) * ((2 * (R + 1) + 2) ^ 2 : ℕ) * pairEnergy sd Finset.univ f := by ring

end LowerAux

/-- The upper inequality of (17.3) on a cyclically ordered grid comparable to `ℓ`: for
Markov data with `J_60 ≤ J₆₀`, ball mass constant `C_V` and cell masses at most `m₊` there is `a₊`
with `𝓔(f) ≤ a₊ 𝒟_c(f)` for every real `f` (Section 17.3). -/
theorem form_upper (J₆₀ CV mhi : ℝ) :
    ∃ ap : ℝ, 0 < ap ∧
      ∀ (l : ℕ) [NeZero l] (sd : SpatialData l) (G : CellGrid l) (ℓ : ℝ),
        sd.IsMarkov → 1 ≤ ℓ → G.Comparable (1 / 3) 1 ℓ →
        (∀ t : ZMod l, (G.cx (t + 1)).val = (G.cx t).val ∨
          (G.cx (t + 1)).val = ((G.cx t).val + 1) % G.k₁) →
        (∀ t : ZMod l, (G.cy (t + 1)).val = (G.cy t).val ∨
          (G.cy (t + 1)).val = ((G.cy t).val + 1) % G.k₂) →
        (∀ I, G.cellMass sd.c I ≤ mhi) → sd.Jmom ℓ 60 ≤ J₆₀ → BallMassLe sd ℓ CV →
        ∀ f : Site l → ℝ, pairEnergy sd Finset.univ f ≤ ap * G.form sd.c f :=
  ⟨3 + 3 / 2 * max mhi 0 * (32 * (4 * (3125 + 8 ^ 5 * (max J₆₀ 0 + 18 * max CV 0) / 2))),
    by positivity, fun _ _ sd G ℓ hM hℓ hG hox hoy hmass hJ hV f =>
      lower_upper_core sd G ℓ J₆₀ CV mhi hM hℓ hG hox hoy hmass hJ hV f⟩

/-- The lower inequality of (17.3) from the clip by weighted medians: for Markov data
with `J_0 ≤ J₀`, `J_60 ≤ J₆₀`, ball mass constant `C_V` and cell masses in `[m₋, m₊]` there is a
tail level `α > 0` such that for every `r` and `C > 0` the clip at `(α, r, C)` on a cyclically
ordered grid comparable to `ℓ` gives `a₋ 𝒟_c(f) ≤ 𝓔(f)` for every real `f` (Section 17.3). -/
theorem form_lower (J₀ J₆₀ CV mlo mhi : ℝ) (hm : 0 < mlo ∧ mlo ≤ mhi) :
    ∃ α : ℝ, 0 < α ∧ ∀ (r : ℕ) (C : ℝ), 0 < C → ∃ am : ℝ, 0 < am ∧
      ∀ (l : ℕ) [NeZero l] (sd : SpatialData l) (G : CellGrid l) (ℓ : ℝ),
        sd.IsMarkov → 1 ≤ ℓ → G.Comparable (1 / 3) 1 ℓ →
        (∀ t : ZMod l, (G.cx (t + 1)).val = (G.cx t).val ∨
          (G.cx (t + 1)).val = ((G.cx t).val + 1) % G.k₁) →
        (∀ t : ZMod l, (G.cy (t + 1)).val = (G.cy t).val ∨
          (G.cy (t + 1)).val = ((G.cy t).val + 1) % G.k₂) →
        (∀ I, mlo ≤ G.cellMass sd.c I ∧ G.cellMass sd.c I ≤ mhi) →
        sd.Jmom ℓ 0 ≤ J₀ → sd.Jmom ℓ 60 ≤ J₆₀ → BallMassLe sd ℓ CV → ClipBound sd G α r C →
        ∀ f : Site l → ℝ, am * G.form sd.c f ≤ pairEnergy sd Finset.univ f := by
  have hmhi : 0 < mhi := hm.1.trans_le hm.2
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = max J₆₀ 0 + 18 * max CV 0 := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : ℕ, R₀ = ⌈4 * K⌉₊ + 1 := ⟨_, rfl⟩
  have hR₀1 : 1 ≤ R₀ := by omega
  have hR₀K : K / (2 * (R₀ : ℝ) ^ 5) ≤ 1 / 8 := by
    have h1 : 4 * K ≤ R₀ := by
      rw [hR₀]
      push_cast
      linarith [Nat.le_ceil (4 * K)]
    have h2 : (R₀ : ℝ) ≤ (R₀ : ℝ) ^ 5 := le_self_pow₀ (by exact_mod_cast hR₀1) (by norm_num)
    have h3 : (0 : ℝ) < R₀ := by exact_mod_cast hR₀1
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℕ, r₀ = 3 * R₀ + 3 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = (((2 * r₀ + 2) ^ 2 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hN1 : 1 ≤ N := by
    rw [hN]
    exact_mod_cast Nat.one_le_pow _ _ (by omega)
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = 1 / (32 * (max J₀ 0 + 1) * N * (max mhi 0 + 1)) := ⟨_, rfl⟩
  have hα0 : 0 < α := by rw [hα]; positivity
  have hα1 : α ≤ 1 / 4 := by
    rw [hα, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : 1 ≤ (max J₀ 0 + 1) * N * (max mhi 0 + 1) := by
      have h1 : 1 ≤ max J₀ 0 + 1 := by linarith [le_max_right J₀ 0]
      have h2 : 1 ≤ max mhi 0 + 1 := by linarith [le_max_right mhi 0]
      calc (1 : ℝ) = 1 * 1 * 1 := by ring
        _ ≤ (max J₀ 0 + 1) * N * (max mhi 0 + 1) := by gcongr
    nlinarith
  refine ⟨α, hα0, fun r C hC => ?_⟩
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℝ, K₁ = 8 + 4 * mhi * (2 * C + 16 * r₀ ^ 2 * C) := ⟨_, rfl⟩
  obtain ⟨K₂, hK₂⟩ : ∃ K₂ : ℝ, K₂ = 3 * (2 * K₁ / mlo + 2 * C) := ⟨_, rfl⟩
  have hK₁0 : 0 < K₁ := by rw [hK₁]; positivity
  have hK₂0 : 0 < K₂ := by
    have := hm.1
    rw [hK₂]
    positivity
  refine ⟨1 / ((K₁ + 16 * K₂) * ((2 * (3 * r + r₀ + 1) + 2) ^ 2 : ℕ)), by positivity, ?_⟩
  intro l _ sd G ℓ hM hℓ hG hox hoy hmass hJ₀ hJ₆₀ hV hCB f
  have hfar : ∀ x, ∑ z ∈ Finset.univ.filter (fun z => ¬cellDist G (G.cell z) (G.cell x) ≤ r₀),
      sd.P x z ≤ 1 / 8 := fun x => by
    refine (lower_far_kernel sd hM G hℓ hG hox hoy hJ₆₀ hV x hR₀1 (by omega)).trans
      (le_trans ?_ hR₀K)
    rw [hK]
    gcongr
    · exact le_max_left _ _
    · exact le_max_left _ _
  have hbad : ∀ x (S : Finset (Site l)), ∑ z ∈ S, sd.c z ≤
      ((2 * r₀ + 2) ^ 2 : ℕ) * (2 * α * mhi) → ∑ z ∈ S, sd.P x z ≤ 1 / 4 := by
    intro x S hS
    rw [← hN] at hS
    obtain ⟨A, hA⟩ : ∃ A : ℝ, A = max J₀ 0 + 1 := ⟨_, rfl⟩
    have hA1 : 1 ≤ A := by rw [hA]; linarith [le_max_right J₀ 0]
    have hJA : J₀ ≤ A := by rw [hA]; linarith [le_max_left J₀ 0]
    have hε : (0 : ℝ) < 1 / (4 * A) := by positivity
    have h := lower_set_kernel sd hM hJ₀ x S hε
    have e1 : 1 / (4 * A) / 2 * J₀ ≤ 1 / 8 := by
      rw [div_div, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hS0 : 0 ≤ ∑ z ∈ S, sd.c z := Finset.sum_nonneg fun z _ => (hM.1 z).le
    have e2 : 1 / (2 * (1 / (4 * A))) * ∑ z ∈ S, sd.c z ≤ 1 / 8 := by
      have e3 : 1 / (2 * (1 / (4 * A))) = 2 * A := by field_simp; ring
      rw [e3]
      have e4 : 2 * A * (N * (2 * α * mhi)) = mhi / (8 * (max mhi 0 + 1)) := by
        rw [hα, ← hA]
        field_simp
        ring
      have e5 : mhi / (8 * (max mhi 0 + 1)) ≤ 1 / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [le_max_left mhi 0]
      calc 2 * A * ∑ z ∈ S, sd.c z ≤ 2 * A * (N * (2 * α * mhi)) :=
            mul_le_mul_of_nonneg_left hS (by positivity)
        _ ≤ 1 / 8 := by rw [e4]; exact e5
    linarith
  have hcore := lower_lower_core sd G ℓ hM hG hox hoy hm.1 hmass hα0 hα1 r₀ r hC hCB hfar hbad
    K₁ K₂ hK₁ hK₂ f
  have hpos : 0 < (K₁ + 16 * K₂) * (((2 * (3 * r + r₀ + 1) + 2) ^ 2 : ℕ) : ℝ) := by positivity
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hpos]
  linarith

end Anderson2D.Host
