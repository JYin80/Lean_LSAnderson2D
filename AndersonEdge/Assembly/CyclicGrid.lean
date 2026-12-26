module

public import AndersonEdge.Assembly.Path

/-!
# Partitions with cyclic order

A partition of the torus at a scale `ℓ` into rectangles of the cut torus whose arcs are labelled in
cyclic order on both axes, as the partitions of the stages are used in a leg, §15.1
[sub:continuation-1], and in a return, §42 [sec:restoration].
-/

@[expose] public section

open Anderson2D Anderson2D.Flow Anderson2D.Spatial Anderson2D.Probe

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- The label of the arc of a point: arcs of `m` points from zero on, the rest in the last one. -/
def arcLab (l m : ℕ) (hk : 0 < l / m) (t : ZMod l) : Fin (l / m) :=
  ⟨min (t.val / m) (l / m - 1), by omega⟩

/-- The length of an arc. -/
def arcLen (l m i : ℕ) : ℕ := if i + 1 = l / m then l - i * m else m

omit [NeZero l] in
/-- The start and the length of an arc of the cut circle. -/
theorem arcLen_facts {m i : ℕ} (hm : 0 < m) (hi : i < l / m) :
    m ≤ arcLen l m i ∧ arcLen l m i + 1 ≤ 2 * m ∧ i * m + arcLen l m i ≤ l := by
  have h1 : l / m * m ≤ l := Nat.div_mul_le_self l m
  have h2 : l < l / m * m + m := by
    have := Nat.lt_mul_div_succ l hm
    rw [Nat.mul_comm, Nat.succ_mul] at this
    exact this
  have h3 : (i + 1) * m ≤ l / m * m := Nat.mul_le_mul_right m hi
  rw [Nat.succ_mul] at h3
  unfold arcLen
  split_ifs with h
  · rw [← h, Nat.succ_mul] at h2
    omega
  · omega

/-- The points of an arc. -/
theorem arcLab_iff {m : ℕ} (hm : 0 < m) (hk : 0 < l / m) (i : Fin (l / m)) (t : ZMod l) :
    arcLab l m hk t = i ↔ i.val * m ≤ t.val ∧ t.val < i.val * m + arcLen l m i := by
  have ht := ZMod.val_lt t
  have h0 := i.isLt
  have h1 : l / m * m ≤ l := Nat.div_mul_le_self l m
  rw [Fin.ext_iff]
  change min (t.val / m) (l / m - 1) = i.val ↔ _
  unfold arcLen
  split_ifs with h
  · have e : i.val * m + (l - i.val * m) = l := by
      have := Nat.mul_le_mul_right m h0.le
      omega
    rw [e]
    constructor
    · intro h2
      have h3 : i.val ≤ t.val / m := by omega
      exact ⟨(Nat.le_div_iff_mul_le hm).1 h3, ht⟩
    · rintro ⟨h2, -⟩
      have := (Nat.le_div_iff_mul_le hm).2 h2
      omega
  · constructor
    · intro h2
      have h3 : t.val / m = i.val := by omega
      have h4 := Nat.div_mul_le_self t.val m
      have h5 := Nat.lt_mul_div_succ t.val hm
      rw [Nat.mul_comm, Nat.succ_mul] at h5
      rw [h3] at h4 h5
      exact ⟨h4, h5⟩
    · rintro ⟨h2, h3⟩
      have h4 := (Nat.le_div_iff_mul_le hm).2 h2
      have h5 : t.val / m < i.val + 1 := by
        rw [Nat.div_lt_iff_lt_mul hm, Nat.succ_mul]
        exact h3
      omega

/-- An interval of the cut circle as an arc. -/
theorem arc_val {A len : ℕ} (hA : A < l) (hl : A + len ≤ l) (t : ZMod l) :
    (t - (A : ZMod l)).val < len ↔ A ≤ t.val ∧ t.val < A + len := by
  have ht := ZMod.val_lt t
  have hAv : (A : ZMod l).val = A := ZMod.val_natCast_of_lt hA
  rcases Nat.lt_or_ge t.val A with h | h
  · have h1 : ((A : ZMod l) - t).val = A - t.val := by rw [ZMod.val_sub (by omega), hAv]
    have h2 : t - (A : ZMod l) = -((A : ZMod l) - t) := by ring
    have h3 : NeZero ((A : ZMod l) - t) := ⟨fun h0 => by
      rw [h0, ZMod.val_zero] at h1; omega⟩
    rw [h2, ZMod.val_neg_of_ne_zero, h1]
    omega
  · rw [ZMod.val_sub (by omega), hAv]
    omega

/-- **A partition with cyclic order at every scale**: sides in `[ℓ/2, 2ℓ]`, cells that are
rectangles of the cut torus, arcs in cyclic order. -/
theorem cyclic_cells {ℓ : ℝ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ l) : ∃ G : CellGrid l,
    (G.Comparable (1 / 2) 2 ℓ ∧ CyclicArcs G) ∧
      ∀ I, cellSet G I ∈ cutRects (l := l) (Finset.range (l + 1)) := by
  obtain ⟨m, hmd⟩ : ∃ m, m = ⌈ℓ / 2⌉₊ := ⟨_, rfl⟩
  have hm : 0 < m := by rw [hmd]; exact Nat.ceil_pos.2 (by linarith)
  have hm1 : ℓ / 2 ≤ m := by rw [hmd]; exact Nat.le_ceil _
  have hm2 : (m : ℝ) < ℓ / 2 + 1 := by rw [hmd]; exact Nat.ceil_lt_add_one (by linarith)
  have hml : m ≤ l := by rw [hmd]; exact Nat.ceil_le.2 (by linarith)
  have hk : 0 < l / m := Nat.div_pos hml hm
  have hstart : ∀ i : Fin (l / m), i.val * m < l := fun i => by
    have := (arcLen_facts (l := l) hm i.isLt)
    omega
  have hA : ArcComparable (arcLab l m hk) (1 / 2) 2 ℓ := by
    intro i
    obtain ⟨g1, g2, g3⟩ := arcLen_facts (l := l) hm i.isLt
    refine ⟨((i.val * m : ℕ) : ZMod l), arcLen l m i, by omega, by omega, fun t => ?_, Or.inl ?_,
      ?_⟩
    · rw [arcLab_iff hm hk, arc_val (hstart i) g3]
    · have : (m : ℝ) ≤ arcLen l m i := by exact_mod_cast g1
      linarith
    · have : (arcLen l m i : ℝ) + 1 ≤ 2 * m := by exact_mod_cast g2
      linarith
  have hC : ∀ s : ZMod l, (arcLab l m hk (s + 1)).val = (arcLab l m hk s).val ∨
      (arcLab l m hk (s + 1)).val = ((arcLab l m hk s).val + 1) % (l / m) := by
    intro s
    have hs := ZMod.val_lt s
    change min ((s + 1).val / m) (l / m - 1) = min (s.val / m) (l / m - 1) ∨
      min ((s + 1).val / m) (l / m - 1) = (min (s.val / m) (l / m - 1) + 1) % (l / m)
    rcases Nat.lt_or_ge (s.val + 1) l with h | h
    · have h3 : (s + 1).val = s.val + 1 := by
        have h4 : (s + 1 : ZMod l) = ((s.val + 1 : ℕ) : ZMod l) := by
          rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
        rw [h4, ZMod.val_natCast_of_lt h]
      rw [h3]
      have h5 : (s.val + 1) / m = s.val / m ∨ (s.val + 1) / m = s.val / m + 1 := by
        have := Nat.succ_div (a := s.val) (b := m)
        split_ifs at this <;> [exact Or.inr this; exact Or.inl this]
      rcases h5 with h5 | h5
      · rw [h5]; exact Or.inl rfl
      · rw [h5]
        rcases Nat.lt_or_ge (s.val / m + 1) (l / m) with h6 | h6
        · right
          rw [min_eq_left (by omega), min_eq_left (by omega), Nat.mod_eq_of_lt h6]
        · left
          rw [min_eq_right (by omega), min_eq_right (by omega)]
    · right
      have h3 : (s + 1).val = 0 := by
        have h4 : (s + 1 : ZMod l) = ((s.val + 1 : ℕ) : ZMod l) := by
          rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
        rw [h4, show s.val + 1 = l by omega, ZMod.natCast_self, ZMod.val_zero]
      have h4 : l / m - 1 ≤ s.val / m := by
        rw [Nat.le_div_iff_mul_le hm, Nat.sub_mul]
        have := Nat.div_mul_le_self l m
        omega
      rw [h3, Nat.zero_div, Nat.zero_min, min_eq_right h4, show l / m - 1 + 1 = l / m by omega,
        Nat.mod_self]
  refine ⟨⟨l / m, l / m, arcLab l m hk, arcLab l m hk⟩, ⟨⟨hA, hA⟩, hC, hC⟩, fun I => ?_⟩
  obtain ⟨-, -, f3⟩ := arcLen_facts (l := l) hm I.1.isLt
  obtain ⟨-, -, g3⟩ := arcLen_facts (l := l) hm I.2.isLt
  refine Finset.mem_image.2 ⟨((I.1.val * m, I.1.val * m + arcLen l m I.1),
    (I.2.val * m, I.2.val * m + arcLen l m I.2)), ?_, ?_⟩
  · simp only [Finset.mem_product, Finset.mem_range]
    omega
  · have hmem : ∀ a : Anderson2D.Site l,
        (CellGrid.mk (l / m) (l / m) (arcLab l m hk) (arcLab l m hk)).cell a = I ↔
          arcLab l m hk a.1 = I.1 ∧ arcLab l m hk a.2 = I.2 := fun a => Prod.ext_iff
    ext a
    unfold rectSet cellSet
    rw [Finset.mem_filter, Finset.mem_filter, hmem, arcLab_iff hm hk, arcLab_iff hm hk]
    simp only [Finset.mem_univ, true_and, Nat.add_sub_cancel_left]
    tauto

end AndersonEdge
