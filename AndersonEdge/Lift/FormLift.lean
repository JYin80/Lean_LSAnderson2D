module

public import AndersonEdge.Lift.FormAlg
public import AndersonEdge.Lift.Weighted
public import AndersonEdge.Restart.TransferForm

/-!
# The form comparison on the physical grid

§23.3 [sub:warm-lift-3], current tests: (23.16) [eq:G55], the pair form of a kernel that is small
between cells, and the two-sided form comparison on all physical modes.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Spatial

noncomputable section

namespace AndersonEdge

/-! ### The torus distance -/

section Distance

variable {l : ℕ} [NeZero l]

/-- The cyclic distance is the absolute value of the least residue of the difference. -/
private lemma formLift_cyc_eq (a b : ZMod l) : cyclicDist a b = (a - b).valMinAbs.natAbs := by
  rw [ZMod.valMinAbs_natAbs_eq_min]
  unfold cyclicDist
  rw [← neg_sub a b, ZMod.neg_val]
  split_ifs with h
  · rw [h, ZMod.val_zero]
    simp
  · rfl

/-- The torus distance satisfies the triangle inequality. -/
private lemma formLift_triangle (x y z : Site l) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  have h : ∀ a b c : ZMod l, cyclicDist a c ≤ cyclicDist a b + cyclicDist b c := fun a b c => by
    rw [formLift_cyc_eq, formLift_cyc_eq, formLift_cyc_eq]
    have h1 := ZMod.natAbs_valMinAbs_add_le (a - b) (b - c)
    rw [sub_add_sub_cancel] at h1
    exact h1.trans (Int.natAbs_add_le _ _)
  have h1 := h x.1 y.1 z.1
  have h2 := h x.2 y.2 z.2
  unfold torusDist
  omega

omit [NeZero l] in
/-- The torus distance is invariant under translations. -/
private lemma formLift_dist_shift (x v : Site l) : torusDist x (x + v) = torusDist 0 (0 + v) := by
  simp only [torusDist, cyclicDist, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero,
    sub_add_cancel_left, add_sub_cancel_left]

/-! ### Sums over the torus -/

/-- `∑_{n < N} (1 + n/ℓ)^{−2} ≤ 1 + ℓ`, and no term is the inverse of zero. -/
private lemma formLift_line {ℓ : ℝ} (hℓ : 1 ≤ ℓ) (N : ℕ) :
    (∀ n : ℕ, (1 + (n : ℝ) / ℓ) ^ 2 ≠ 0) ∧
      ∑ n ∈ Finset.range N, ((1 + (n : ℝ) / ℓ) ^ 2)⁻¹ ≤ 1 + ℓ := by
  have hℓ0 : 0 < ℓ := by linarith
  refine ⟨fun n => by positivity, ?_⟩
  have key : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), ((1 + (n : ℝ) / ℓ) ^ 2)⁻¹ ≤
      1 + ℓ - ℓ ^ 2 / (ℓ + N) := by
    intro N
    induction N with
    | zero =>
      rw [Finset.sum_range_one]
      have : ℓ ^ 2 / (ℓ + ((0 : ℕ) : ℝ)) = ℓ := by
        rw [Nat.cast_zero, add_zero]
        field_simp
      rw [this]
      simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have a0 : 0 < ℓ + n := by positivity
      have e : ((1 + ((n + 1 : ℕ) : ℝ) / ℓ) ^ 2)⁻¹ = ℓ ^ 2 / (ℓ + n + 1) ^ 2 := by
        push_cast
        field_simp
        ring
      have s : ℓ ^ 2 / (ℓ + n + 1) ^ 2 + ℓ ^ 2 / (ℓ + n + 1) ≤ ℓ ^ 2 / (ℓ + n) := by
        have e2 : ℓ ^ 2 / (ℓ + n + 1) ^ 2 + ℓ ^ 2 / (ℓ + n + 1) =
            ℓ ^ 2 * (ℓ + n + 2) / (ℓ + n + 1) ^ 2 := by
          field_simp
          ring
        rw [e2, div_le_div_iff₀ (by positivity) a0]
        nlinarith [sq_nonneg ℓ]
      have e3 : ℓ + ((n + 1 : ℕ) : ℝ) = ℓ + n + 1 := by
        push_cast
        ring
      rw [e, e3]
      linarith
  cases N with
  | zero =>
    rw [Finset.sum_range_zero]
    linarith
  | succ n =>
    refine (key n).trans (sub_le_self _ ?_)
    positivity

/-- The sum of `(1 + dist/ℓ)^{−2}` over a circle is at most `4ℓ`, and no term is the inverse of
zero. -/
private lemma formLift_cycle {ℓ : ℝ} (hℓ : 1 ≤ ℓ) (x : ZMod l) :
    (∀ t : ZMod l, (1 + (cyclicDist x t : ℝ) / ℓ) ^ 2 ≠ 0) ∧
      ∑ t : ZMod l, ((1 + (cyclicDist x t : ℝ) / ℓ) ^ 2)⁻¹ ≤ 4 * ℓ := by
  have hℓ0 : 0 < ℓ := by linarith
  refine ⟨fun t => by positivity, ?_⟩
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, f = fun n : ℕ => ((1 + (n : ℝ) / ℓ) ^ 2)⁻¹ := ⟨_, rfl⟩
  have f0 : ∀ n, 0 ≤ f n := fun n => by
    rw [hf]
    exact inv_nonneg.2 (sq_nonneg _)
  have line : ∑ t : ZMod l, f t.val ≤ 1 + ℓ := by
    have h1 : ∑ t : ZMod l, f t.val = ∑ n ∈ Finset.univ.image (ZMod.val : ZMod l → ℕ), f n := by
      rw [Finset.sum_image fun a _ b _ h => ZMod.val_injective l h]
    have h2 : Finset.univ.image (ZMod.val : ZMod l → ℕ) ⊆ Finset.range l := fun n hn => by
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hn
      exact Finset.mem_range.2 (ZMod.val_lt t)
    rw [h1]
    refine (Finset.sum_le_sum_of_subset_of_nonneg h2 fun n _ _ => f0 n).trans ?_
    rw [hf]
    exact (formLift_line hℓ l).2
  have split : ∀ t : ZMod l, f (cyclicDist x t) ≤ f (x - t).val + f (t - x).val := fun t => by
    unfold cyclicDist
    rcases min_choice (x - t).val (t - x).val with h | h <;> rw [h]
    · exact le_add_of_nonneg_right (f0 _)
    · exact le_add_of_nonneg_left (f0 _)
  have h2 := (Equiv.subLeft x).sum_comp fun t : ZMod l => f t.val
  have h3 := (Equiv.subRight x).sum_comp fun t : ZMod l => f t.val
  simp only [Equiv.subLeft_apply, Equiv.subRight_apply] at h2 h3
  have h4 := Finset.sum_le_sum (s := Finset.univ) fun t _ => split t
  rw [Finset.sum_add_distrib, h2, h3] at h4
  have e : ∑ t : ZMod l, ((1 + (cyclicDist x t : ℝ) / ℓ) ^ 2)⁻¹ = ∑ t, f (cyclicDist x t) := by
    rw [hf]
  rw [e]
  linarith

/-- The sum of `(1 + dist/ℓ)^{−4}` over the torus is at most `16ℓ²`, and no term is the inverse of
zero. -/
private lemma formLift_torus {ℓ : ℝ} (hℓ : 1 ≤ ℓ) (x : Site l) :
    (∀ z : Site l, (1 + (torusDist x z : ℝ) / ℓ) ^ 4 ≠ 0) ∧
      ∑ z : Site l, ((1 + (torusDist x z : ℝ) / ℓ) ^ 4)⁻¹ ≤ 16 * ℓ ^ 2 := by
  have hℓ0 : 0 < ℓ := by linarith
  refine ⟨fun z => by positivity, ?_⟩
  have h1 : ∀ z : Site l, ((1 + (torusDist x z : ℝ) / ℓ) ^ 4)⁻¹ ≤
      ((1 + (cyclicDist x.1 z.1 : ℝ) / ℓ) ^ 2)⁻¹ *
        ((1 + (cyclicDist x.2 z.2 : ℝ) / ℓ) ^ 2)⁻¹ := fun z => by
    have a1 : (cyclicDist x.1 z.1 : ℝ) ≤ torusDist x z := Nat.cast_le.2 (le_max_left _ _)
    have a2 : (cyclicDist x.2 z.2 : ℝ) ≤ torusDist x z := Nat.cast_le.2 (le_max_right _ _)
    have e : (1 + (torusDist x z : ℝ) / ℓ) ^ 4 =
        (1 + (torusDist x z : ℝ) / ℓ) ^ 2 * (1 + (torusDist x z : ℝ) / ℓ) ^ 2 := by ring
    rw [← mul_inv, e]
    refine inv_anti₀ (by positivity) (mul_le_mul
      (pow_le_pow_left₀ (by positivity) ?_ 2) (pow_le_pow_left₀ (by positivity) ?_ 2)
      (by positivity) (by positivity))
    · exact add_le_add le_rfl (div_le_div_of_nonneg_right a1 hℓ0.le)
    · exact add_le_add le_rfl (div_le_div_of_nonneg_right a2 hℓ0.le)
  refine (Finset.sum_le_sum fun z _ => h1 z).trans ?_
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  refine (mul_le_mul (formLift_cycle hℓ x.1).2 (formLift_cycle hℓ x.2).2
    (Finset.sum_nonneg fun _ _ => inv_nonneg.2 (sq_nonneg _)) (by linarith)).trans_eq (by ring)

/-! ### Translations of a function of the cells -/

/-- The cyclic distance of `t` and `t + v` is the least number of unit steps. -/
private lemma formLift_cyc (t v : ZMod l) :
    (v = (cyclicDist t (t + v) : ZMod l) ∨ v = -(cyclicDist t (t + v) : ZMod l)) := by
  have e1 : t - (t + v) = -v := by ring
  have e2 : t + v - t = v := by ring
  unfold cyclicDist
  rw [e1, e2]
  rcases le_total (-v).val v.val with h | h
  · right
    rw [min_eq_left h, ZMod.natCast_zmod_val, neg_neg]
  · left
    rw [min_eq_right h, ZMod.natCast_zmod_val]

/-- Consecutive points of the circle have distance one. -/
private lemma formLift_cyc_succ (hl : 2 ≤ l) (t : ZMod l) : cyclicDist t (t + 1) = 1 := by
  have : Fact (1 < l) := ⟨by omega⟩
  have h1 : (t + 1 - t).val = 1 := by rw [add_sub_cancel_left]; exact ZMod.val_one l
  have h2 : (t - (t + 1)).val = l - 1 := by
    have e : t - (t + 1) = -1 := by ring
    rw [e, ZMod.neg_val, ite_eq_right one_ne_zero, ZMod.val_one]
  unfold cyclicDist
  rw [h1, h2]
  omega

/-- A step of at most the least side of the arcs stays in an arc or enters the next one. -/
private lemma formLift_arc_step {k : ℕ} {cz : ZMod l → Fin k} {κm κp ℓ : ℝ}
    (h : ArcComparable cz κm κp ℓ) (t : ZMod l) {w : ℕ} (hw : w ≤ ⌈κm * ℓ⌉₊) :
    cz (t + w) = cz t ∨ ∃ s, cz s = cz t ∧ cz (s + 1) = cz (t + w) := by
  obtain ⟨a, len, h0, hl, hm, -, -⟩ := h (cz t)
  have hp : (t - a).val < len := (hm t).1 rfl
  have et : t = a + ((t - a).val : ZMod l) := by rw [ZMod.natCast_zmod_val]; ring
  rcases lt_or_ge ((t - a).val + w) len with hpw | hpw
  · left
    refine (hm _).2 ?_
    have e : t + w - a = (((t - a).val + w : ℕ) : ZMod l) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val]; ring
    rwa [e, ZMod.val_natCast_of_lt (hpw.trans_le hl)]
  right
  have hs : cz (a + ((len - 1 : ℕ) : ZMod l)) = cz t := by
    refine (hm _).2 ?_
    rw [add_sub_cancel_left, ZMod.val_natCast_of_lt (by omega)]
    omega
  have es : a + ((len - 1 : ℕ) : ZMod l) + 1 = a + (len : ZMod l) := by
    rw [add_assoc, ← Nat.cast_add_one, Nat.sub_add_cancel h0]
  refine ⟨_, hs, ?_⟩
  rw [es]
  obtain ⟨b, lb, -, hlb, hmb, hlo, -⟩ := h (cz (a + (len : ZMod l)))
  have hq : (a + (len : ZMod l) - b).val < lb := (hmb _).1 rfl
  rcases Nat.eq_zero_or_pos (a + (len : ZMod l) - b).val with hz | hz
  · have eb : a + (len : ZMod l) = b := sub_eq_zero.1 ((ZMod.val_eq_zero _).1 hz)
    refine ((hmb _).2 ?_).symm
    rcases hlo with hlo | hlo
    · have hwb : w ≤ lb := hw.trans (Nat.ceil_le.2 hlo)
      have e : t + w - b = (((t - a).val + w - len : ℕ) : ZMod l) := by
        rw [Nat.cast_sub hpw, Nat.cast_add, ZMod.natCast_zmod_val, ← eb]; ring
      rw [e, ZMod.val_natCast_of_lt (by omega)]
      omega
    · rw [hlo]
      exact ZMod.val_lt _
  · have h1 : cz (a + ((len - 1 : ℕ) : ZMod l)) = cz (a + (len : ZMod l)) := by
      refine (hmb _).2 ?_
      have e : a + ((len - 1 : ℕ) : ZMod l) - b =
          (((a + (len : ZMod l) - b).val - 1 : ℕ) : ZMod l) := by
        rw [Nat.cast_sub hz, ZMod.natCast_zmod_val, Nat.cast_one, ← es]; ring
      rw [e, ZMod.val_natCast_of_lt (by omega)]
      omega
    have h2 := (hm _).1 (h1.symm.trans hs)
    rw [add_sub_cancel_left] at h2
    have h3 : len = l := by
      by_contra hne
      rw [ZMod.val_natCast_of_lt (by omega)] at h2
      omega
    rw [← h1, hs]
    refine ((hm _).2 ?_).symm
    rw [h3]
    exact ZMod.val_lt _

/-- A step along an axis of at most the least side of the cells stays in a cell or enters a
neighbour. -/
private lemma formLift_cell_step (G : CellGrid l) {κm κp ℓ : ℝ} (hG : G.Comparable κm κp ℓ)
    (hl : 2 ≤ l) (i : Bool) (a : Site l) {w : ℕ} (hw : w ≤ ⌈κm * ℓ⌉₊) :
    G.cell (a + w • transferForm_unit i) = G.cell a ∨
      G.Adj (G.cell a) (G.cell (a + w • transferForm_unit i)) := by
  by_cases hne : G.cell (a + w • transferForm_unit i) = G.cell a
  · exact Or.inl hne
  refine Or.inr ⟨Ne.symm hne, ?_⟩
  cases i with
  | true =>
    have e : a + w • (transferForm_unit true : Site l) = (a.1 + w, a.2) := by
      simp [transferForm_unit, Prod.ext_iff]
    rw [e] at hne ⊢
    rcases formLift_arc_step hG.1 a.1 hw with h | ⟨s, h1, h2⟩
    · have h' : G.cell ((a.1 + w, a.2) : Site l) = G.cell a := Prod.ext h rfl
      exact absurd h' hne
    · refine ⟨(s, a.2), (s + 1, a.2), Prod.ext h1 rfl, Prod.ext h2 rfl, ?_⟩
      have h3 := formLift_cyc_succ hl s
      have h4 : cyclicDist a.2 a.2 = 0 := by simp [cyclicDist]
      have h5 : torusDist ((s, a.2) : Site l) (s + 1, a.2) = 1 := by simp [torusDist, h3, h4]
      exact h5
  | false =>
    have e : a + w • (transferForm_unit false : Site l) = (a.1, a.2 + w) := by
      simp [transferForm_unit, Prod.ext_iff]
    rw [e] at hne ⊢
    rcases formLift_arc_step hG.2 a.2 hw with h | ⟨s, h1, h2⟩
    · have h' : G.cell ((a.1, a.2 + w) : Site l) = G.cell a := Prod.ext rfl h
      exact absurd h' hne
    · refine ⟨(a.1, s), (a.1, s + 1), Prod.ext rfl h1, Prod.ext rfl h2, ?_⟩
      have h3 := formLift_cyc_succ hl s
      have h4 : cyclicDist a.1 a.1 = 0 := by simp [cyclicDist]
      have h5 : torusDist ((a.1, s) : Site l) (a.1, s + 1) = 1 := by simp [torusDist, h3, h4]
      exact h5

/-- A cell has at most `(κ₊ℓ)²` sites. -/
private lemma formLift_card_le (G : CellGrid l) {κm κp ℓ : ℝ} (hG : G.Comparable κm κp ℓ)
    (I : Fin G.k₁ × Fin G.k₂) :
    ((Finset.univ.filter fun a : Site l => G.cell a = I).card : ℝ) ≤ (κp * ℓ) ^ 2 := by
  obtain ⟨a₁, n₁, -, hn₁, h₁, -, hu₁⟩ := hG.1 I.1
  obtain ⟨a₂, n₂, -, hn₂, h₂, -, hu₂⟩ := hG.2 I.2
  have e : (Finset.univ.filter fun a : Site l => G.cell a = I) =
      (Finset.univ.filter fun t : ZMod l => (t - a₁).val < n₁) ×ˢ
        (Finset.univ.filter fun t : ZMod l => (t - a₂).val < n₂) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, CellGrid.cell,
      Prod.ext_iff, h₁, h₂]
  rw [e, Finset.card_product, compact_card_arc a₁ hn₁, compact_card_arc a₂ hn₂, Nat.cast_mul, sq]
  exact mul_le_mul hu₁ hu₂ (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hu₁)

/-- A cell has at least `(min(κ₋, 1)ℓ)²` sites when `ℓ` is at most the side of the torus. -/
private lemma formLift_card_ge (G : CellGrid l) {κm κp ℓ : ℝ} (hG : G.Comparable κm κp ℓ)
    (hκ : 0 < κm) (hℓ : 0 ≤ ℓ) (hl : ℓ ≤ l) (I : Fin G.k₁ × Fin G.k₂) :
    (min κm 1 * ℓ) ^ 2 ≤ ((Finset.univ.filter fun a : Site l => G.cell a = I).card : ℝ) := by
  obtain ⟨a₁, n₁, -, hn₁, h₁, hlo₁, -⟩ := hG.1 I.1
  obtain ⟨a₂, n₂, -, hn₂, h₂, hlo₂, -⟩ := hG.2 I.2
  have e : (Finset.univ.filter fun a : Site l => G.cell a = I) =
      (Finset.univ.filter fun t : ZMod l => (t - a₁).val < n₁) ×ˢ
        (Finset.univ.filter fun t : ZMod l => (t - a₂).val < n₂) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, CellGrid.cell,
      Prod.ext_iff, h₁, h₂]
  have low : ∀ n : ℕ, κm * ℓ ≤ n ∨ n = l → min κm 1 * ℓ ≤ (n : ℝ) := fun n hn => by
    rcases hn with hn | hn
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hℓ).trans hn
    · rw [hn]
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hℓ).trans (by rwa [one_mul])
  have m0 : 0 ≤ min κm 1 * ℓ := mul_nonneg (le_min hκ.le zero_le_one) hℓ
  rw [e, Finset.card_product, compact_card_arc a₁ hn₁, compact_card_arc a₂ hn₂, Nat.cast_mul, sq]
  exact mul_le_mul (low n₁ hlo₁) (low n₂ hlo₂) m0 (Nat.cast_nonneg _)

/-- Two sites of one arc are at distance at most its length. -/
private lemma formLift_arc_dist {k : ℕ} {cz : ZMod l → Fin k} {κm κp ℓ : ℝ}
    (h : ArcComparable cz κm κp ℓ) {s t : ZMod l} (e : cz s = cz t) :
    (cyclicDist s t : ℝ) ≤ κp * ℓ := by
  obtain ⟨a, len, -, -, hm, -, hu⟩ := h (cz t)
  have hs : (s - a).val < len := (hm s).1 e
  have ht : (t - a).val < len := (hm t).1 rfl
  refine le_trans (Nat.cast_le.2 ?_) hu
  unfold cyclicDist
  rcases le_total (t - a).val (s - a).val with h1 | h1
  · refine (min_le_left _ _).trans ?_
    have e1 : s - t = (s - a) - (t - a) := by ring
    rw [e1, ZMod.val_sub h1]
    omega
  · refine (min_le_right _ _).trans ?_
    have e1 : t - s = (t - a) - (s - a) := by ring
    rw [e1, ZMod.val_sub h1]
    omega

/-- Two sites of one cell are at distance at most `κ₊ℓ`. -/
private lemma formLift_cell_dist (G : CellGrid l) {κm κp ℓ : ℝ} (hG : G.Comparable κm κp ℓ)
    {a b : Site l} (e : G.cell a = G.cell b) : (torusDist a b : ℝ) ≤ κp * ℓ := by
  have e1 : G.cx a.1 = G.cx b.1 := congrArg Prod.fst e
  have e2 : G.cy a.2 = G.cy b.2 := congrArg Prod.snd e
  unfold torusDist
  rw [Nat.cast_max]
  exact max_le (formLift_arc_dist hG.1 e1) (formLift_arc_dist hG.2 e2)

/-- A sum over the sites of a function of the cells. -/
private lemma formLift_sum_cell (G : CellGrid l) (φ : Fin G.k₁ × Fin G.k₂ → ℝ) :
    ∑ a : Site l, φ (G.cell a) =
      ∑ I, ((Finset.univ.filter fun a : Site l => G.cell a = I).card : ℝ) * φ I := by
  rw [compact_sum_cells G]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.1 ha).2], Finset.sum_const,
    nsmul_eq_mul]

omit [NeZero l] in
/-- The neighbour part of the cell form is nonnegative. -/
private lemma formLift_nbr_nonneg (G : CellGrid l) (g : Fin G.k₁ × Fin G.k₂ → ℝ) :
    0 ≤ transferForm_nbr G g := by
  classical
  unfold transferForm_nbr
  exact Finset.sum_nonneg fun I _ => Finset.sum_nonneg fun I' _ => by split_ifs <;> positivity

/-- One step along an axis: the squared differences sum to at most `(κ₊ℓ)²` times the neighbour
part. -/
private lemma formLift_shift_one (G : CellGrid l) {κm κp ℓ : ℝ} (hG : G.Comparable κm κp ℓ)
    (hl : 2 ≤ l) (g : Fin G.k₁ × Fin G.k₂ → ℝ) (i : Bool) {w : ℕ} (hw : w ≤ ⌈κm * ℓ⌉₊) :
    ∑ a, (g (G.cell (a + w • transferForm_unit i)) - g (G.cell a)) ^ 2 ≤
      (κp * ℓ) ^ 2 * transferForm_nbr G g := by
  classical
  obtain ⟨φ, hφ⟩ : ∃ φ : Fin G.k₁ × Fin G.k₂ → ℝ,
      φ = fun I => ∑ I', if G.Adj I I' then (g I - g I') ^ 2 else 0 := ⟨_, rfl⟩
  have h0 : ∀ I I', 0 ≤ if G.Adj I I' then (g I - g I') ^ 2 else 0 := fun I I' => by
    split_ifs <;> positivity
  have hφ0 : ∀ I, 0 ≤ φ I := fun I => by
    rw [hφ]
    exact Finset.sum_nonneg fun I' _ => h0 I I'
  calc ∑ a, (g (G.cell (a + w • transferForm_unit i)) - g (G.cell a)) ^ 2 ≤ ∑ a, φ (G.cell a) := by
        refine Finset.sum_le_sum fun a _ => ?_
        rcases formLift_cell_step G hG hl i a hw with h | h
        · rw [h, sub_self, sq, mul_zero]
          exact hφ0 _
        · rw [hφ]
          refine le_trans ?_ (Finset.single_le_sum (fun I' _ => h0 (G.cell a) I')
            (Finset.mem_univ (G.cell (a + w • transferForm_unit i))))
          rw [ite_eq_left h, sub_sq_comm]
    _ = ∑ I, ((Finset.univ.filter fun a : Site l => G.cell a = I).card : ℝ) * φ I :=
        formLift_sum_cell G φ
    _ ≤ ∑ I, (κp * ℓ) ^ 2 * φ I := Finset.sum_le_sum fun I _ =>
        mul_le_mul_of_nonneg_right (formLift_card_le G hG I) (hφ0 I)
    _ = (κp * ℓ) ^ 2 * transferForm_nbr G g := by rw [← Finset.mul_sum, hφ, transferForm_nbr]

/-- Telescoping over `K` steps: the squared differences grow at most by `K²`. -/
private lemma formLift_tele {F : Site l → ℝ} {e : Site l} {σ : ℕ} {M : ℝ}
    (h : ∀ w ≤ σ, ∑ a, (F (a + w • e) - F a) ^ 2 ≤ M) (K : ℕ) :
    ∀ n ≤ (K + 1) * σ, ∑ a, (F (a + n • e) - F a) ^ 2 ≤ ((K : ℝ) + 1) ^ 2 * M := by
  have hM : 0 ≤ M := (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans (h 0 (Nat.zero_le _))
  induction K with
  | zero =>
    intro n hn
    rw [Nat.cast_zero, zero_add, one_pow, one_mul]
    exact h n (by omega)
  | succ K ih =>
    intro n hn
    rcases le_total n ((K + 1) * σ) with hle | hle
    · refine (ih n hle).trans (mul_le_mul_of_nonneg_right ?_ hM)
      push_cast
      gcongr
      linarith
    obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le hle
    have hwσ : w ≤ σ := by
      have e : (K + 1 + 1) * σ = (K + 1) * σ + σ := by ring
      omega
    have h1 := ih ((K + 1) * σ) le_rfl
    have h2 : ∑ a, (F (a + n • e) - F (a + ((K + 1) * σ) • e)) ^ 2 ≤ M := by
      refine le_trans (le_of_eq ?_) (h w hwσ)
      refine Fintype.sum_equiv (Equiv.addRight (((K + 1) * σ) • e)) _ _ fun a => ?_
      rw [Equiv.coe_addRight, hw, add_nsmul, add_assoc]
    obtain ⟨k, hk⟩ : ∃ k : ℝ, k = (K : ℝ) + 1 := ⟨_, rfl⟩
    have hk0 : 0 < k := by rw [hk]; positivity
    rw [← hk] at h1
    have h3 : ∀ x y : ℝ, (x + y) ^ 2 ≤ (1 + k) * x ^ 2 + (1 + 1 / k) * y ^ 2 := fun x y => by
      have e : (1 + k) * x ^ 2 + (1 + 1 / k) * y ^ 2 - (x + y) ^ 2 = (k * x - y) ^ 2 / k := by
        field_simp
        ring
      have : 0 ≤ (k * x - y) ^ 2 / k := by positivity
      linarith
    calc ∑ a, (F (a + n • e) - F a) ^ 2
        ≤ ∑ a, ((1 + k) * (F (a + n • e) - F (a + ((K + 1) * σ) • e)) ^ 2 +
          (1 + 1 / k) * (F (a + ((K + 1) * σ) • e) - F a) ^ 2) :=
          Finset.sum_le_sum fun a _ => by
            have := h3 (F (a + n • e) - F (a + ((K + 1) * σ) • e)) (F (a + ((K + 1) * σ) • e) - F a)
            rwa [sub_add_sub_cancel] at this
      _ ≤ (1 + k) * M + (1 + 1 / k) * (k ^ 2 * M) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          gcongr
      _ = (((K + 1 : ℕ) : ℝ) + 1) ^ 2 * M := by
          push_cast
          rw [← hk]
          field_simp
          ring

/-- A displacement along an axis in either direction. -/
private lemma formLift_signed {F : Site l → ℝ} {v e : Site l} {n : ℕ} {B : ℝ}
    (hv : v = n • e ∨ v = -(n • e)) (h : ∑ a, (F (a + n • e) - F a) ^ 2 ≤ B) :
    ∑ a, (F (a + v) - F a) ^ 2 ≤ B := by
  rcases hv with rfl | rfl
  · exact h
  · refine le_trans (le_of_eq ?_) h
    refine Fintype.sum_equiv (Equiv.addRight (-(n • e))) _ _ fun a => ?_
    rw [Equiv.coe_addRight, neg_add_cancel_right, sub_sq_comm]

/-- The squared differences of a function of the cells over the translation by `v` sum to at most
`4(1 + |v|/(κ₋ℓ))²(κ₊ℓ)²` times the neighbour part. -/
private lemma formLift_shift (G : CellGrid l) {κm κp ℓ : ℝ} (hG : G.Comparable κm κp ℓ)
    (hκ : 0 < κm) (hℓ : 0 < ℓ) (hl : 2 ≤ l) (g : Fin G.k₁ × Fin G.k₂ → ℝ) (v : Site l) :
    ∑ a, (g (G.cell (a + v)) - g (G.cell a)) ^ 2 ≤
      4 * (1 + torusDist 0 (0 + v) / (κm * ℓ)) ^ 2 * ((κp * ℓ) ^ 2 * transferForm_nbr G g) := by
  obtain ⟨F, hF⟩ : ∃ F : Site l → ℝ, F = fun a => g (G.cell a) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = (κp * ℓ) ^ 2 * transferForm_nbr G g := ⟨_, rfl⟩
  have hκℓ : 0 < κm * ℓ := mul_pos hκ hℓ
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = ⌈κm * ℓ⌉₊ := ⟨_, rfl⟩
  have hσ0 : 0 < σ := hσ ▸ Nat.ceil_pos.2 hκℓ
  have hσℓ : κm * ℓ ≤ σ := hσ ▸ Nat.le_ceil _
  have hM0 : 0 ≤ M := by rw [hM]; exact mul_nonneg (sq_nonneg _) (formLift_nbr_nonneg G g)
  obtain ⟨D, hD⟩ : ∃ D, D = torusDist 0 (0 + v) := ⟨_, rfl⟩
  have hone : ∀ i : Bool, ∀ w ≤ σ, ∑ a, (F (a + w • transferForm_unit i) - F a) ^ 2 ≤ M := by
    intro i w hw
    rw [hF, hM]
    exact formLift_shift_one G hG hl g i (hσ ▸ hw)
  have hK : ((D / σ : ℕ) : ℝ) + 1 ≤ 1 + D / (κm * ℓ) := by
    have h1 : ((D / σ : ℕ) : ℝ) ≤ (D : ℝ) / σ := Nat.cast_div_le
    have h2 : (D : ℝ) / σ ≤ D / (κm * ℓ) := by gcongr
    linarith
  have hax : ∀ i : Bool, ∀ n ≤ D, ∑ a, (F (a + n • transferForm_unit i) - F a) ^ 2 ≤
      (1 + D / (κm * ℓ)) ^ 2 * M := by
    intro i n hn
    refine (formLift_tele (hone i) (D / σ) n (hn.trans ?_)).trans (by gcongr)
    have := Nat.lt_div_mul_add (a := D) hσ0
    rw [add_mul, one_mul]
    omega
  have h1 : ∑ a, (F (a + (v.1, 0)) - F a) ^ 2 ≤ (1 + D / (κm * ℓ)) ^ 2 * M := by
    refine formLift_signed (e := transferForm_unit true) (n := cyclicDist 0 (0 + v.1)) ?_
      (hax true _ ?_)
    · simpa [transferForm_unit, Prod.ext_iff] using formLift_cyc 0 v.1
    · rw [hD]
      exact le_max_left _ _
  have h2 : ∑ a, (F (a + (0, v.2)) - F a) ^ 2 ≤ (1 + D / (κm * ℓ)) ^ 2 * M := by
    refine formLift_signed (e := transferForm_unit false) (n := cyclicDist 0 (0 + v.2)) ?_
      (hax false _ ?_)
    · simpa [transferForm_unit, Prod.ext_iff] using formLift_cyc 0 v.2
    · rw [hD]
      exact le_max_right _ _
  have h3 : ∑ a, (F (a + v) - F (a + (v.1, 0))) ^ 2 ≤ (1 + D / (κm * ℓ)) ^ 2 * M := by
    refine le_trans (le_of_eq ?_) h2
    refine Fintype.sum_equiv (Equiv.addRight ((v.1, 0) : Site l)) _ _ fun a => ?_
    have ev : ((v.1, 0) : Site l) + (0, v.2) = v := Prod.ext (add_zero _) (zero_add _)
    rw [Equiv.coe_addRight, add_assoc, ev]
  have e : ∀ a, g (G.cell a) = F a := fun a => by rw [hF]
  simp only [e]
  rw [← hM, ← hD]
  calc ∑ a, (F (a + v) - F a) ^ 2
      ≤ ∑ a, (2 * (F (a + v) - F (a + (v.1, 0))) ^ 2 + 2 * (F (a + (v.1, 0)) - F a) ^ 2) :=
        Finset.sum_le_sum fun a _ => by
          linarith [sq_nonneg (F (a + v) - F (a + (v.1, 0)) - (F (a + (v.1, 0)) - F a))]
    _ ≤ 2 * ((1 + D / (κm * ℓ)) ^ 2 * M) + 2 * ((1 + D / (κm * ℓ)) ^ 2 * M) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        gcongr
    _ = _ := by ring

/-- The pairs of a function of the cells with the weight `(1 + |a − b|/ℓ)^{−8}` are at most
`64κ₊²ℓ⁴/min(κ₋, 1)²` times the neighbour part. -/
private lemma formLift_pairs (G : CellGrid l) {κm κp ℓ : ℝ} (hG : G.Comparable κm κp ℓ)
    (hκ : 0 < κm) (hℓ : 1 ≤ ℓ) (hl : 2 ≤ l) (g : Fin G.k₁ × Fin G.k₂ → ℝ) :
    ∑ a : Site l, ∑ b : Site l,
        ((1 + (torusDist a b : ℝ) / ℓ) ^ 8)⁻¹ * (g (G.cell a) - g (G.cell b)) ^ 2 ≤
      64 * κp ^ 2 * ℓ ^ 4 / min κm 1 ^ 2 * transferForm_nbr G g := by
  have hℓ0 : 0 < ℓ := by linarith
  have m0 : 0 < min κm 1 := lt_min hκ one_pos
  have N0 := formLift_nbr_nonneg G g
  obtain ⟨w, hw⟩ : ∃ w : Site l → ℝ,
      w = fun v => ((1 + (torusDist 0 (0 + v) : ℝ) / ℓ) ^ 8)⁻¹ := ⟨_, rfl⟩
  have shift : ∀ a : Site l, ∑ b : Site l,
      ((1 + (torusDist a b : ℝ) / ℓ) ^ 8)⁻¹ * (g (G.cell a) - g (G.cell b)) ^ 2 =
        ∑ v : Site l, w v * (g (G.cell (a + v)) - g (G.cell a)) ^ 2 := fun a => by
    refine (Fintype.sum_equiv (Equiv.addLeft a) _ _ fun v => ?_).symm
    rw [Equiv.coe_addLeft, hw]
    dsimp only
    rw [formLift_dist_shift a v, sub_sq_comm]
  rw [Finset.sum_congr rfl fun a _ => shift a, Finset.sum_comm]
  simp only [← Finset.mul_sum]
  have term : ∀ v : Site l, w v * ∑ a, (g (G.cell (a + v)) - g (G.cell a)) ^ 2 ≤
      4 * κp ^ 2 * ℓ ^ 2 / min κm 1 ^ 2 * transferForm_nbr G g *
        ((1 + (torusDist 0 v : ℝ) / ℓ) ^ 4)⁻¹ := fun v => by
    have ev : (0 : Site l) + v = v := zero_add v
    have h1 := formLift_shift G hG hκ hℓ0 hl g v
    rw [ev] at h1
    have w0 : 0 ≤ w v := by rw [hw]; dsimp only; positivity
    refine (mul_le_mul_of_nonneg_left h1 w0).trans ?_
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (torusDist 0 v : ℝ) := ⟨_, rfl⟩
    have t0 : 0 ≤ t := ht ▸ Nat.cast_nonneg _
    have ew : w v = ((1 + t / ℓ) ^ 8)⁻¹ := by rw [hw, ht]; dsimp only; rw [ev]
    have le1 : 1 + t / (κm * ℓ) ≤ (1 + t / ℓ) / min κm 1 := by
      rw [le_div_iff₀ m0]
      have e1 : t / (κm * ℓ) * min κm 1 ≤ t / ℓ := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (mul_pos hκ hℓ0) hℓ0]
        have := mul_le_mul_of_nonneg_left (min_le_left κm 1) (mul_nonneg t0 hℓ0.le)
        linear_combination this
      have e2 := min_le_right κm 1
      nlinarith
    have le2 : (1 + t / (κm * ℓ)) ^ 2 ≤ ((1 + t / ℓ) / min κm 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) le1 2
    have le3 : ((1 + t / ℓ) ^ 8)⁻¹ * (1 + t / ℓ) ^ 2 ≤ ((1 + t / ℓ) ^ 4)⁻¹ := by
      have p : 0 < 1 + t / ℓ := by positivity
      have one : 1 ≤ 1 + t / ℓ := le_add_of_nonneg_right (by positivity)
      have e1 : ((1 + t / ℓ) ^ 8)⁻¹ * (1 + t / ℓ) ^ 2 = ((1 + t / ℓ) ^ 6)⁻¹ := by
        field_simp
      rw [e1]
      exact inv_anti₀ (pow_pos p 4) (pow_le_pow_right₀ one (by norm_num))
    rw [ew, ← ht]
    calc ((1 + t / ℓ) ^ 8)⁻¹ *
          (4 * (1 + t / (κm * ℓ)) ^ 2 * ((κp * ℓ) ^ 2 * transferForm_nbr G g))
        ≤ ((1 + t / ℓ) ^ 8)⁻¹ *
          (4 * ((1 + t / ℓ) / min κm 1) ^ 2 * ((κp * ℓ) ^ 2 * transferForm_nbr G g)) := by
          gcongr
      _ = 4 * κp ^ 2 * ℓ ^ 2 / min κm 1 ^ 2 * transferForm_nbr G g *
            (((1 + t / ℓ) ^ 8)⁻¹ * (1 + t / ℓ) ^ 2) := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left le3 (by positivity)
  refine (Finset.sum_le_sum fun v _ => term v).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (formLift_torus hℓ (0 : Site l)).2 (by positivity)).trans_eq ?_
  ring

end Distance

/-! ### The states and the weights -/

/-- A state of size `u` with the width `β_w` of §23 [sec:warm-lift] has `β = h²/u^{61}`,
`ℓ = u^{31}/h` and `ρ = |x − y|/ℓ`. -/
private lemma formLift_state {l : ℕ} [NeZero l] {u h : ℝ} (hu : 1 ≤ u) (hh : 0 < h)
    {d : RespData l} (hm : d.m = u) (hβ : d.β = warmBeta u h) :
    d.h = (h / u ^ 31) ^ 2 ∧ d.β = h ^ 2 / u ^ 61 ∧ ellOf d = u ^ 31 / h ∧
      ∀ x y, d.rho x y = (torusDist x y : ℝ) / ellOf d := by
  have hu0 : 0 < u := by linarith
  have hexp : Real.exp (-(60 * Real.log u)) = (u ^ 60)⁻¹ := by
    rw [Real.exp_neg, show (60 : ℝ) = ((60 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul,
      Real.exp_log hu0]
  have h1 : d.h = (h / u ^ 31) ^ 2 := by
    unfold RespData.h
    rw [hβ, hm]
    unfold warmBeta
    rw [hexp]
    field_simp
  have h2 : ellOf d = u ^ 31 / h := by
    have h3 := (point_scale (l := l) hu hh).2.2 d hm hβ
    rw [eq_div_iff hh.ne', mul_comm]
    exact h3
  refine ⟨h1, ?_, h2, fun x y => ?_⟩
  · rw [hβ]
    unfold warmBeta
    rw [hexp]
    field_simp
  · have e : Anderson2D.torusDist x y = torusDist x y := rfl
    unfold RespData.rho
    rw [e, h1, Real.sqrt_sq (by positivity), h2]
    field_simp

/-- The kernel `T₀ = |C|²/u` in the Green function and the imaginary parts. -/
private lemma formLift_T0 {l : ℕ} [NeZero l] (d : RespData l) (hβ : 0 ≤ d.β) {a b : Site l}
    (ha : 0 ≤ d.y a) (hb : 0 ≤ d.y b) :
    d.T0 a b = d.β ^ 2 * (d.y a * d.y b) * ‖d.G a b‖ ^ 2 / d.m := by
  unfold RespData.T0 RespData.C
  rw [Matrix.of_apply, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg hβ, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow, mul_pow, Real.sq_sqrt ha,
    Real.sq_sqrt hb]
  ring

/-- The imaginary parts of the primed field lie in `[y₋/2, 3Y_p/2]`. -/
private lemma formLift_primed {l l' : ℕ} [NeZero l] [NeZero l'] {P : LiftData l l'} {c : LiftPar}
    (hc : c.Ok) (hH : P.Host c) (hν : P.dat'.ν = P.ν) (a : Site l') :
    c.ym / 2 ≤ P.dat'.y a ∧ P.dat'.y a ≤ 3 * c.Yp / 2 := by
  have e : P.dat'.y a = (P.ν a).im := by
    unfold RespData.y
    rw [hν]
  have h := (Complex.abs_im_le_norm _).trans (hH.near.2.2 a)
  rw [Complex.sub_im] at h
  have h1 := abs_le.1 h
  have := hc.center.2
  rw [e]
  exact ⟨by linarith [hH.near.2.1, hH.center.1, h1.1],
    by linarith [hH.near.2.1, hH.center.2.1, h1.2]⟩

/-- A fiber has a positive number of sites. -/
private lemma formLift_fibre_pos {l l' : ℕ} [NeZero l] (a₀ : ZMod l → ZMod l') (x : Site l) :
    (0 : ℝ) < fibreCard a₀ (fibreSite a₀ x) := by
  have : 0 < fibreCard a₀ (fibreSite a₀ x) := by
    unfold fibreCard
    exact Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
  exact_mod_cast this

/-- From `y² = θy'²(1 + O(e))` and `θ = 1 + O(e)` follows `y = θy'(1 + O(e))`. -/
private lemma formLift_ratio {y y' θ e : ℝ} (hy : 0 ≤ y) (hy' : 0 < y') (he0 : 0 ≤ e)
    (he : e ≤ 1 / 16) (hθ : |θ - 1| ≤ e) (h : |y ^ 2 - θ * y' ^ 2| ≤ e * (θ * y' ^ 2)) :
    |y - θ * y'| ≤ 4 * e * (θ * y') := by
  have h1 := abs_le.1 hθ
  have θ0 : 0 < θ := by linarith
  have p0 : 0 < θ * y' := mul_pos θ0 hy'
  have h2 : |y ^ 2 - (θ * y') ^ 2| ≤ 4 * e * (θ * y') ^ 2 := by
    have e1 : y ^ 2 - (θ * y') ^ 2 = (y ^ 2 - θ * y' ^ 2) + θ * y' ^ 2 * (1 - θ) := by ring
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ θ * y' ^ 2), abs_sub_comm (1 : ℝ)]
    have h3 := mul_le_mul_of_nonneg_left hθ (by positivity : 0 ≤ θ * y' ^ 2)
    have h4 : 0 ≤ e * (θ * y' ^ 2) * (4 * θ - 2) :=
      mul_nonneg (mul_nonneg he0 (by positivity)) (by linarith [h1.1])
    linear_combination h + h3 + h4
  have h5 : |y - θ * y'| * (θ * y') ≤ |y ^ 2 - (θ * y') ^ 2| := by
    have e2 : y ^ 2 - (θ * y') ^ 2 = (y - θ * y') * (y + θ * y') := by ring
    rw [e2, abs_mul, abs_of_nonneg (by linarith : 0 ≤ y + θ * y')]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  refine le_of_mul_le_mul_right ?_ p0
  calc |y - θ * y'| * (θ * y') ≤ 4 * e * (θ * y') ^ 2 := h5.trans h2
    _ = 4 * e * (θ * y') * (θ * y') := by ring

/-- The change of a product of two factors with a relative error `δ ≤ 1`. -/
private lemma formLift_prod {y z p q δ : ℝ} (hz : 0 ≤ z) (hp : 0 ≤ p) (hq : 0 ≤ q) (hδ : δ ≤ 1)
    (h1 : |y - p| ≤ δ * p) (h2 : |z - q| ≤ δ * q) : |y * z - p * q| ≤ 3 * δ * (p * q) := by
  have δ0 : 0 ≤ δ * p := (abs_nonneg _).trans h1
  have hz1 : z ≤ (1 + δ) * q := by linarith [(abs_le.1 h2).2]
  have e : y * z - p * q = (y - p) * z + p * (z - q) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hz, abs_of_nonneg hp]
  have h3 := mul_le_mul h1 hz1 hz δ0
  have h4 := mul_le_mul_of_nonneg_left h2 hp
  have h5 : δ * p * ((1 + δ) * q) ≤ δ * p * (2 * q) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hq) δ0
  linear_combination h3 + h4 + h5

/-- The squares of two complex numbers differ by `|a − b|² + 2|a − b||b|` at most. -/
private lemma formLift_sq (a b : ℂ) :
    |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ ‖a - b‖ ^ 2 + 2 * (‖a - b‖ * ‖b‖) := by
  have h1 : |‖a‖ - ‖b‖| ≤ ‖a - b‖ := abs_norm_sub_norm_le a b
  have h2 : ‖a‖ ≤ ‖a - b‖ + ‖b‖ := norm_le_norm_sub_add a b
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖a‖ + ‖b‖)]
  have h3 := mul_le_mul (by linarith : ‖a‖ + ‖b‖ ≤ ‖a - b‖ + 2 * ‖b‖) h1 (abs_nonneg _)
    (by positivity)
  linear_combination h3

/-- A statement at every order holds at a fixed order. -/
private lemma formLift_at {c : LiftPar}
    {S : ℕ → ∀ (l l' : ℕ) [NeZero l] [NeZero l'], LiftData l l' → Prop} (h : LiftFor c S)
    (n : ℕ) : LiftFor c fun _ => S n := by
  obtain ⟨D, b₀, h⟩ := h
  refine ⟨D, b₀, fun b hb => ?_⟩
  obtain ⟨B₀, h⟩ := h b hb
  exact ⟨B₀, fun B hB _ => h B hB n⟩

/-- (23.16) [eq:G55]: from a site to a cell the weights `w = |C|²/u` and their lifts differ by at
most `u^{−D₈}ĉ_x(1 + ρ)^{−8}`, with `ρ` measured from `x` to any site `z` of the cell. -/
theorem form_weights (c : LiftPar) (hc : c.Ok) (κm κp D₈ : ℝ) (hκ : 0 < κm) (hκp : κm ≤ κp)
    (hD : 0 < D₈) : LiftFor c fun _ l l' _ _ P => ∀ part' : CellGrid l',
      part'.Comparable κm κp (ellOf P.dat') → P.MomIn' c 40 → ∀ x z : Site l,
        ∑ y with (liftCells P.a₀ part').cell y = (liftCells P.a₀ part').cell z,
          |P.dat.T0 x y - P.dat'.T0 (fibreSite P.a₀ x) (fibreSite P.a₀ y) /
            (fibreCard P.a₀ (fibreSite P.a₀ x) * fibreCard P.a₀ (fibreSite P.a₀ y))| ≤
          P.u ^ (-D₈) * P.chat x * (1 + P.dat.rho x z) ^ (-(8 : ℤ)) := by
  obtain ⟨C₂, hC₂, HW⟩ := weight_lift c hc
  obtain ⟨D₇, hD₇⟩ : ∃ D, D = D₈ + 2 * C₂ + 3 := ⟨_, rfl⟩
  have D70 : 0 < D₇ := by linarith
  obtain ⟨D, b₀, H⟩ := liftFor_and (formLift_at HW 35)
    (liftFor_and (formLift_at (lift_weighted c hc D₇ D70) 19) (lift_mass c hc D₇ D70))
  refine ⟨D, b₀, fun b hb => ?_⟩
  obtain ⟨B₀, H⟩ := H b hb
  refine ⟨max B₀ (D₇ + 1), fun B hB j => ?_⟩
  obtain ⟨u₀, H⟩ := H B ((le_max_left _ _).trans hB) j
  have hB' : D₇ + 1 ≤ B := (le_max_right _ _).trans hB
  have ym0 := hc.center.1
  have Yp0 : 0 < c.Yp := ym0.trans_le hc.center.2
  have κp0 : 0 < κp := hκ.trans_le hκp
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (1 + 2 * κp) ^ 8 := ⟨_, rfl⟩
  have K0 : 0 < K := by rw [hK]; positivity
  obtain ⟨K', hK'⟩ : ∃ K' : ℝ, K' = K * ((12 + 432 * κp ^ 2) * c.Yp ^ 2) := ⟨_, rfl⟩
  have K'0 : 0 < K' := by rw [hK']; positivity
  obtain ⟨U₀, hU₀⟩ : ∃ U₀ : ℝ, U₀ = 8 * K' / c.ym ^ 2 := ⟨_, rfl⟩
  refine ⟨max u₀ (max 16 U₀), fun l l' _ _ P hu hP part' hpart hmom x z => ?_⟩
  have hu16 : 16 ≤ P.u := (le_max_left _ _).trans ((le_max_right _ _).trans hu)
  have huU : U₀ ≤ P.u := (le_max_right _ _).trans ((le_max_right _ _).trans hu)
  have hu1 : 1 ≤ P.u := by linarith
  have hu0 : 0 < P.u := by linarith
  obtain ⟨hW, hE, hM⟩ := H l l' P ((le_max_left _ _).trans hu) hP
  have hW := hW hmom
  have hE := hE hmom
  have hh := hP.grid.scale.mesh.1
  have hh' := hP.grid.scale'.mesh.1
  obtain ⟨-, -, hν, -, hm', hβ'⟩ := point_host hc hu1 hP.grid hP.host
  have hm : P.dat.m = P.u := by
    unfold LiftData.dat stateData'
    exact one_div_one_div _
  have hβ : P.dat.β = warmBeta P.u P.h := by
    unfold LiftData.dat stateData'
    exact (point_scale (l := l) hu1 hh).2.1.symm
  obtain ⟨hdh, hdβ, hell, hρ⟩ := formLift_state hu1 hh hm hβ
  obtain ⟨hdh', hdβ', hell', -⟩ := formLift_state hu1 hh' hm' hβ'
  have hcomp : (liftCells P.a₀ part').Comparable (κm / 2) (2 * κp) (ellOf P.dat) := by
    refine liftCells_comparable hP.grid.map hκ (by rw [hell']; positivity) ?_ hpart
    rw [hell, hell']
    field_simp
  have hy' := formLift_primed hc hP.host hν
  -- the size of the accuracy
  obtain ⟨e, he⟩ : ∃ e, e = P.u ^ (-D₇) := ⟨_, rfl⟩
  have e0 : 0 < e := he ▸ Real.rpow_pos_of_pos hu0 _
  have e16 : e ≤ 1 / 16 := by
    have h1 : e ≤ P.u ^ (-1 : ℝ) :=
      he ▸ Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
    rw [Real.rpow_neg_one] at h1
    have h2 := inv_anti₀ (by norm_num : (0 : ℝ) < 16) hu16
    linarith
  have hθ : ∀ w : Site l,
      |P.h' ^ 2 / (P.h ^ 2 * fibreCard P.a₀ (fibreSite P.a₀ w)) - 1| ≤ e := fun w => by
    have hN := formLift_fibre_pos P.a₀ w
    have h1 : P.u ^ (-B) ≤ e / 16 := by
      have h2 : P.u ^ (-B) ≤ P.u ^ (-D₇ + -1) :=
        Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
      rw [Real.rpow_add hu0, Real.rpow_neg_one, ← he] at h2
      have h3 := mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num : (0 : ℝ) < 16) hu16) e0.le
      linarith
    have h4 := (hP.grid.map.count (fibreSite P.a₀ w)).trans
      (mul_le_mul_of_nonneg_right (hP.grid.tol.trans (by linarith : 8 * P.u ^ (-B) ≤ e / 2))
        (sq_nonneg P.h'))
    obtain ⟨X, hX⟩ : ∃ X : ℝ, X = P.h ^ 2 * fibreCard P.a₀ (fibreSite P.a₀ w) := ⟨_, rfl⟩
    have X0 : 0 < X := hX ▸ mul_pos (pow_pos hh 2) hN
    rw [← hX] at h4 ⊢
    have h5 := abs_le.1 h4
    have h6 : P.h' ^ 2 ≤ 2 * X := by
      have := mul_le_mul_of_nonneg_right (by linarith : e / 2 ≤ 1 / 2) (sq_nonneg P.h')
      linarith [h5.1]
    have h7 : |P.h' ^ 2 - X| ≤ e * X := by
      rw [abs_sub_comm]
      refine h4.trans ?_
      have := mul_le_mul_of_nonneg_left h6 (by linarith : 0 ≤ e / 2)
      linarith
    rw [show P.h' ^ 2 / X - 1 = (P.h' ^ 2 - X) / X by field_simp, abs_div, abs_of_pos X0,
      div_le_iff₀ X0]
    exact h7
  obtain ⟨θ, hθd⟩ : ∃ θ : Site l → ℝ,
      ∀ w, θ w = P.h' ^ 2 / (P.h ^ 2 * fibreCard P.a₀ (fibreSite P.a₀ w)) := ⟨_, fun _ => rfl⟩
  have θb : ∀ w, |θ w - 1| ≤ e := fun w => by rw [hθd]; exact hθ w
  have θr : ∀ w, 15 / 16 ≤ θ w ∧ θ w ≤ 17 / 16 := fun w => by
    have := abs_le.1 (θb w)
    constructor <;> linarith
  -- the two states at a site
  have hmass : ∀ w : Site l,
      0 < P.dat.y w ∧ P.dat.y w ≤ 2 * c.Yp ∧
        P.chat w = (P.h / P.u ^ 31) ^ 2 * (θ w * P.dat'.y (fibreSite P.a₀ w) ^ 2) ∧
        |P.dat.y w - θ w * P.dat'.y (fibreSite P.a₀ w)| ≤
          4 * e * (θ w * P.dat'.y (fibreSite P.a₀ w)) := fun w => by
    obtain ⟨-, h2, h3, h4⟩ := hM w
    have hN := formLift_fibre_pos P.a₀ w
    have y0 : 0 < P.dat.y w := by linarith
    have y'0 : 0 < P.dat'.y (fibreSite P.a₀ w) := by linarith [(hy' (fibreSite P.a₀ w)).1]
    have echat : P.chat w =
        (P.h / P.u ^ 31) ^ 2 * (θ w * P.dat'.y (fibreSite P.a₀ w) ^ 2) := by
      unfold LiftData.chat RespData.mass
      rw [hdh', hθd]
      field_simp
    have emass : P.dat.mass w = (P.h / P.u ^ 31) ^ 2 * P.dat.y w ^ 2 := by
      unfold RespData.mass
      rw [hdh]
    have s0 : 0 < (P.h / P.u ^ 31) ^ 2 := by positivity
    have h5 : |P.dat.y w ^ 2 - θ w * P.dat'.y (fibreSite P.a₀ w) ^ 2| ≤
        e * (θ w * P.dat'.y (fibreSite P.a₀ w) ^ 2) := by
      rw [emass, echat, ← mul_sub, abs_mul, abs_of_pos s0, ← he, mul_left_comm] at h2
      exact le_of_mul_le_mul_left h2 s0
    exact ⟨y0, h4, echat, formLift_ratio y0.le y'0 e0.le e16 (θb w) h5⟩
  -- the difference of the weights
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : Site l → ℝ, ∀ y, Δ y =
      P.dat.y x * P.dat.y y * ‖P.dat.G x y‖ ^ 2 -
        (θ x * P.dat'.y (fibreSite P.a₀ x)) * (θ y * P.dat'.y (fibreSite P.a₀ y)) *
          ‖P.dat'.G (fibreSite P.a₀ x) (fibreSite P.a₀ y)‖ ^ 2 := ⟨_, fun _ => rfl⟩
  have hdiff : ∀ y : Site l,
      |P.dat.T0 x y - P.dat'.T0 (fibreSite P.a₀ x) (fibreSite P.a₀ y) /
        (fibreCard P.a₀ (fibreSite P.a₀ x) * fibreCard P.a₀ (fibreSite P.a₀ y))| =
      P.h ^ 4 / P.u ^ 123 * |Δ y| := fun y => by
    have hNx := formLift_fibre_pos P.a₀ x
    have hNy := formLift_fibre_pos P.a₀ y
    have y'x : 0 ≤ P.dat'.y (fibreSite P.a₀ x) := by linarith [(hy' (fibreSite P.a₀ x)).1]
    have y'y : 0 ≤ P.dat'.y (fibreSite P.a₀ y) := by linarith [(hy' (fibreSite P.a₀ y)).1]
    have t1 := formLift_T0 P.dat (by rw [hdβ]; positivity) (hmass x).1.le (hmass y).1.le
    have t2 := formLift_T0 P.dat' (by rw [hdβ']; positivity) y'x y'y
    have e1 : P.dat.T0 x y - P.dat'.T0 (fibreSite P.a₀ x) (fibreSite P.a₀ y) /
        (fibreCard P.a₀ (fibreSite P.a₀ x) * fibreCard P.a₀ (fibreSite P.a₀ y)) =
        P.h ^ 4 / P.u ^ 123 * Δ y := by
      rw [t1, t2, hΔ, hθd, hθd, hdβ, hdβ', hm, hm']
      field_simp
    rw [e1, abs_mul, abs_of_nonneg (by positivity)]
  -- the bound of one difference
  obtain ⟨U, hUd⟩ : ∃ U, U = P.u ^ C₂ := ⟨_, rfl⟩
  have U1 : 1 ≤ U := hUd ▸ Real.one_le_rpow hu1 hC₂.le
  have one : ∀ y : Site l, 1 ≤ 1 + P.dat.rho x y := fun y => by
    have : 0 ≤ P.dat.rho x y := by
      rw [hρ, hell]
      positivity
    linarith
  obtain ⟨T, hT⟩ : ∃ T : ℕ → Site l → ℝ,
      ∀ j y, T j y = (1 + P.dat.rho x y) ^ 19 * ‖P.err x y‖ ^ j := ⟨_, fun _ _ => rfl⟩
  have hterm : ∀ y : Site l, (1 + P.dat.rho x y) ^ 8 * |Δ y| ≤
      4 * c.Yp ^ 2 * (T 2 y + 2 * U * T 1 y) + 108 * c.Yp ^ 2 * e * U ^ 2 := fun y => by
    obtain ⟨g, hg⟩ : ∃ g, g = ‖P.dat.G x y‖ := ⟨_, rfl⟩
    obtain ⟨g', hg'⟩ : ∃ g', g' = ‖P.dat'.G (fibreSite P.a₀ x) (fibreSite P.a₀ y)‖ := ⟨_, rfl⟩
    obtain ⟨E, hE'⟩ : ∃ E, E = ‖P.err x y‖ := ⟨_, rfl⟩
    have g'0 : 0 ≤ g' := hg' ▸ norm_nonneg _
    have E0 : 0 ≤ E := hE' ▸ norm_nonneg _
    have w1 := one y
    have w0 : 0 ≤ 1 + P.dat.rho x y := by linarith
    have hsq : |g ^ 2 - g' ^ 2| ≤ E ^ 2 + 2 * (E * g') := by
      rw [hg, hg', hE']
      exact formLift_sq _ _
    have entry : (liftP P.a₀ * P.dat'.G * (liftP P.a₀)ᵀ) x y =
        P.dat'.G (fibreSite P.a₀ x) (fibreSite P.a₀ y) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, liftP, Matrix.of_apply, ite_mul,
        one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ite_true]
    have h35 : (1 + P.dat.rho x y) ^ 35 * g' ≤ U := by
      have := hW x y
      rwa [entry, ← hg', ← hUd] at this
    have g'U : g' ≤ U :=
      (le_mul_of_one_le_left g'0 (one_le_pow₀ w1)).trans h35
    have Y1 := (hmass x).2.1
    have Y2 := (hmass y).2.1
    have yx := (hmass x).1.le
    have yy := (hmass y).1.le
    have p0 : ∀ w, 0 ≤ θ w * P.dat'.y (fibreSite P.a₀ w) := fun w =>
      mul_nonneg (by linarith [(θr w).1]) (by linarith [(hy' (fibreSite P.a₀ w)).1])
    have p9 : ∀ w, θ w * P.dat'.y (fibreSite P.a₀ w) ≤ 3 * c.Yp := fun w => by
      have h1 := mul_le_mul (θr w).2 (hy' (fibreSite P.a₀ w)).2
        (by linarith [(hy' (fibreSite P.a₀ w)).1]) (by norm_num : (0 : ℝ) ≤ 17 / 16)
      linarith
    have hpr := formLift_prod yy (p0 x) (p0 y) (by linarith : 4 * e ≤ 1) (hmass x).2.2.2
      (hmass y).2.2.2
    have hyy : P.dat.y x * P.dat.y y ≤ 4 * c.Yp ^ 2 := by
      have := mul_le_mul Y1 Y2 yy (by linarith : (0 : ℝ) ≤ 2 * c.Yp)
      linear_combination this
    have hpq : (θ x * P.dat'.y (fibreSite P.a₀ x)) * (θ y * P.dat'.y (fibreSite P.a₀ y)) ≤
        9 * c.Yp ^ 2 := by
      have := mul_le_mul (p9 x) (p9 y) (p0 y) (by linarith : (0 : ℝ) ≤ 3 * c.Yp)
      linear_combination this
    have hΔb : |Δ y| ≤ 4 * c.Yp ^ 2 * (E ^ 2 + 2 * (E * g')) + 108 * c.Yp ^ 2 * e * g' ^ 2 := by
      have split : Δ y = P.dat.y x * P.dat.y y * (g ^ 2 - g' ^ 2) +
          (P.dat.y x * P.dat.y y - (θ x * P.dat'.y (fibreSite P.a₀ x)) *
            (θ y * P.dat'.y (fibreSite P.a₀ y))) * g' ^ 2 := by
        rw [hΔ, ← hg, ← hg']
        ring
      rw [split]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (mul_nonneg yx yy)]
        exact mul_le_mul hyy hsq (abs_nonneg _) (by positivity)
      · rw [abs_mul, abs_of_nonneg (sq_nonneg g')]
        refine mul_le_mul_of_nonneg_right (hpr.trans ?_) (sq_nonneg _)
        have := mul_le_mul_of_nonneg_left hpq (by linarith : 0 ≤ 3 * (4 * e))
        linear_combination this
    obtain ⟨w, hw⟩ : ∃ w, w = 1 + P.dat.rho x y := ⟨_, rfl⟩
    rw [← hw] at w1 w0 h35 ⊢
    rw [hT, hT, ← hE', ← hw, pow_one]
    have w819 : w ^ 8 ≤ w ^ 19 := pow_le_pow_right₀ w1 (by norm_num)
    have a1 : w ^ 8 * E ^ 2 ≤ w ^ 19 * E ^ 2 := mul_le_mul_of_nonneg_right w819 (sq_nonneg _)
    have a2 : w ^ 8 * (E * g') ≤ U * (w ^ 19 * E) := by
      have := mul_le_mul (mul_le_mul_of_nonneg_right w819 E0) g'U g'0
        (mul_nonneg (pow_nonneg w0 _) E0)
      linear_combination this
    have a3 : w ^ 8 * g' ^ 2 ≤ U ^ 2 := by
      have h1 : w ^ 8 * g' ^ 2 ≤ (w ^ 35 * g') ^ 2 := by
        rw [mul_pow, ← pow_mul]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ w1 (by norm_num)) (sq_nonneg _)
      exact h1.trans (pow_le_pow_left₀ (mul_nonneg (pow_nonneg w0 _) g'0) h35 2)
    have b1 := mul_le_mul_of_nonneg_left a1 (by positivity : 0 ≤ 4 * c.Yp ^ 2)
    have b2 := mul_le_mul_of_nonneg_left a2 (by positivity : 0 ≤ 8 * c.Yp ^ 2)
    have b3 := mul_le_mul_of_nonneg_left a3 (by positivity : 0 ≤ 108 * c.Yp ^ 2 * e)
    have b4 := mul_le_mul_of_nonneg_left hΔb (pow_nonneg w0 8)
    linear_combination b4 + b1 + b2 + b3
  -- the sum over the cell
  obtain ⟨S, hS⟩ : ∃ S : Finset (Site l), S = Finset.univ.filter fun y =>
      (liftCells P.a₀ part').cell y = (liftCells P.a₀ part').cell z := ⟨_, rfl⟩
  have hcard : (S.card : ℝ) ≤ (2 * κp * ellOf P.dat) ^ 2 := by
    rw [hS]
    exact formLift_card_le _ hcomp _
  have hsumT : ∀ j ∈ ({1, 2, 4} : Finset ℕ), P.h ^ 2 * ∑ y ∈ S, T j y ≤ e := fun j hj => by
    have h1 := hE j hj x
    rw [← he] at h1
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) h1
    rw [Finset.sum_congr rfl fun y _ => hT j y]
    refine Finset.sum_le_univ_sum_of_nonneg fun y => mul_nonneg ?_ (pow_nonneg (norm_nonneg _) _)
    exact pow_nonneg (le_trans zero_le_one (one y)) _
  have hsum : P.h ^ 2 * ∑ y ∈ S, (1 + P.dat.rho x z) ^ 8 * |Δ y| ≤ K' * (e * U ^ 2 * P.u ^ 62) := by
    have hK1 : ∀ y ∈ S, (1 + P.dat.rho x z) ^ 8 * |Δ y| ≤
        K * (4 * c.Yp ^ 2 * (T 2 y + 2 * U * T 1 y) + 108 * c.Yp ^ 2 * e * U ^ 2) := fun y hy => by
      rw [hS, Finset.mem_filter] at hy
      have h1 := formLift_cell_dist _ hcomp hy.2
      have ell0 : 0 < ellOf P.dat := by rw [hell]; positivity
      have h2 : 1 + P.dat.rho x z ≤ (1 + 2 * κp) * (1 + P.dat.rho x y) := by
        have h3 : P.dat.rho x z ≤ P.dat.rho x y + 2 * κp := by
          have h4 : (torusDist x z : ℝ) ≤ torusDist x y + 2 * κp * ellOf P.dat := by
            have h5 : (torusDist x z : ℝ) ≤ torusDist x y + torusDist y z := by
              exact_mod_cast formLift_triangle x y z
            linarith
          rw [hρ, hρ]
          refine (div_le_div_of_nonneg_right h4 ell0.le).trans_eq ?_
          rw [add_div, mul_div_cancel_right₀ _ ell0.ne']
        have h6 := one y
        have h7 : 0 ≤ 2 * κp * P.dat.rho x y := by
          have : 0 ≤ P.dat.rho x y := by linarith
          positivity
        linear_combination h3 + h7
      have z0 : 0 ≤ 1 + P.dat.rho x z := le_trans zero_le_one (one z)
      have h8 := pow_le_pow_left₀ z0 h2 8
      rw [mul_pow, ← hK] at h8
      refine (mul_le_mul_of_nonneg_right h8 (abs_nonneg _)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hterm y) K0.le
    have h9 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hK1) (sq_nonneg P.h)
    refine h9.trans ?_
    have expand : P.h ^ 2 * ∑ y ∈ S, K * (4 * c.Yp ^ 2 * (T 2 y + 2 * U * T 1 y) +
          108 * c.Yp ^ 2 * e * U ^ 2) =
        K * (4 * c.Yp ^ 2 * (P.h ^ 2 * (∑ y ∈ S, T 2 y) +
            2 * U * (P.h ^ 2 * ∑ y ∈ S, T 1 y)) +
          108 * c.Yp ^ 2 * e * U ^ 2 * (P.h ^ 2 * S.card)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      ring
    have area : P.h ^ 2 * S.card ≤ 4 * κp ^ 2 * P.u ^ 62 := by
      refine (mul_le_mul_of_nonneg_left hcard (sq_nonneg _)).trans_eq ?_
      rw [hell]
      field_simp
      ring
    have t2 := hsumT 2 (by simp)
    have t1 := hsumT 1 (by simp)
    have u62 : 1 ≤ P.u ^ 62 := one_le_pow₀ hu1
    rw [expand, hK', mul_assoc K]
    refine mul_le_mul_of_nonneg_left ?_ K0.le
    have c1 : P.h ^ 2 * (∑ y ∈ S, T 2 y) + 2 * U * (P.h ^ 2 * ∑ y ∈ S, T 1 y) ≤
        3 * (e * U ^ 2 * P.u ^ 62) := by
      have h1 : 2 * U * (P.h ^ 2 * ∑ y ∈ S, T 1 y) ≤ 2 * U * e :=
        mul_le_mul_of_nonneg_left t1 (by linarith)
      have h2 : e * 1 ≤ e * U ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ U1) e0.le
      have h3 : e * U ≤ e * U ^ 2 :=
        mul_le_mul_of_nonneg_left (le_self_pow₀ U1 two_ne_zero) e0.le
      have h4 : e * U ^ 2 * 1 ≤ e * U ^ 2 * P.u ^ 62 :=
        mul_le_mul_of_nonneg_left u62 (by positivity)
      linarith
    have c2 := mul_le_mul_of_nonneg_left c1 (by positivity : 0 ≤ 4 * c.Yp ^ 2)
    have c3 := mul_le_mul_of_nonneg_left area
      (by positivity : 0 ≤ 108 * c.Yp ^ 2 * e * U ^ 2)
    linear_combination c2 + c3
  have power : e * U ^ 2 * P.u ^ 62 = P.u ^ (-D₈) * P.u ^ 59 := by
    have h1 : e * U ^ 2 = P.u ^ (-D₈) * (P.u ^ 3)⁻¹ := by
      rw [he, hUd, ← Real.rpow_mul_natCast hu0.le, ← Real.rpow_add hu0, ← Real.rpow_natCast P.u 3,
        ← Real.rpow_neg hu0.le, ← Real.rpow_add hu0]
      refine congrArg (fun s : ℝ => P.u ^ s) ?_
      rw [hD₇]
      push_cast
      ring
    rw [h1]
    field_simp
  -- the conclusion
  rw [← hS, Finset.sum_congr rfl fun y _ => hdiff y, ← Finset.mul_sum, _root_.zpow_neg,
    ← div_eq_mul_inv]
  have z1 := one z
  have z0 : 0 < 1 + P.dat.rho x z := by linarith
  rw [show (1 + P.dat.rho x z) ^ (8 : ℤ) = (1 + P.dat.rho x z) ^ 8 from zpow_natCast _ 8,
    le_div_iff₀ (pow_pos z0 8)]
  have low : c.ym ^ 2 / 8 ≤ θ x * P.dat'.y (fibreSite P.a₀ x) ^ 2 := by
    have h1 := (hy' (fibreSite P.a₀ x)).1
    have h2 := pow_le_pow_left₀ (by linarith : 0 ≤ c.ym / 2) h1 2
    have h3 := mul_le_mul_of_nonneg_right (θr x).1 (sq_nonneg (P.dat'.y (fibreSite P.a₀ x)))
    nlinarith [sq_nonneg c.ym]
  have big : K' ≤ P.u ^ 2 * (c.ym ^ 2 / 8) := by
    have h1 : 8 * K' / c.ym ^ 2 ≤ P.u ^ 2 := by
      rw [← hU₀]
      exact huU.trans (le_self_pow₀ hu1 two_ne_zero)
    rw [div_le_iff₀ (pow_pos ym0 2)] at h1
    linarith
  have lhs : P.h ^ 4 / P.u ^ 123 * (∑ y ∈ S, |Δ y|) * (1 + P.dat.rho x z) ^ 8 =
      P.h ^ 2 / P.u ^ 123 * (P.h ^ 2 * ∑ y ∈ S, (1 + P.dat.rho x z) ^ 8 * |Δ y|) := by
    rw [← Finset.mul_sum]
    ring
  rw [lhs, (hmass x).2.2.1]
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_
  rw [power]
  have d0 : 0 < P.u ^ (-D₈) := Real.rpow_pos_of_pos hu0 _
  have rhs : P.u ^ (-D₈) * ((P.h / P.u ^ 31) ^ 2 * (θ x * P.dat'.y (fibreSite P.a₀ x) ^ 2)) =
      P.h ^ 2 / P.u ^ 123 * (P.u ^ (-D₈) * P.u ^ 59 *
        (P.u ^ 2 * (θ x * P.dat'.y (fibreSite P.a₀ x) ^ 2))) := by
    field_simp
  rw [rhs]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_comm K']
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg d0.le (pow_nonneg hu0.le _))
  exact big.trans (mul_le_mul_of_nonneg_left low (sq_nonneg _))

/-- The form error after (23.16) [eq:G55]: a symmetric kernel whose sums over cells have the bound
`εc_x(1 + |x − z|/ℓ)^{−8}` has a pair form of at most `Cε` times the cell form; the means at the
offset `n` cost `|n|₁²` neighboring energies. No factor of the side of the host occurs. -/
theorem form_error (κm κp m₀ m₁ : ℝ) (hκ : 0 < κm) (hκp : κm ≤ κp) (hm : 0 < m₀) (hm₁ : m₀ ≤ m₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (cg : CellGrid l) (ℓ ε : ℝ) (c : Site l → ℝ)
    (e : Site l → Site l → ℝ), 1 ≤ ℓ → ℓ ≤ l → cg.Comparable κm κp ℓ → 0 ≤ ε → (∀ x, 0 < c x) →
    (∀ I, m₀ ≤ cg.cellMass c I ∧ cg.cellMass c I ≤ m₁) → (∀ x y, e x y = e y x) →
    (∀ x z, ∑ y with cg.cell y = cg.cell z, |e x y| ≤
      ε * c x * (1 + torusDist x z / ℓ) ^ (-(8 : ℤ))) → ∀ f : Site l → ℝ,
        ∑ x, ∑ y, |e x y| * (f x - f y) ^ 2 ≤ C * ε * cg.form c f := by
  have m10 : 0 < m₁ := hm.trans_le hm₁
  have κp0 : 0 < κp := hκ.trans_le hκp
  obtain ⟨m, hmd⟩ : ∃ m, m = min κm 1 := ⟨_, rfl⟩
  have m0 : 0 < m := hmd ▸ lt_min hκ one_pos
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (1 + κp) ^ 8 := ⟨_, rfl⟩
  have K0 : 0 < K := by rw [hK]; positivity
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 96 / m ^ 2 := ⟨_, rfl⟩
  obtain ⟨A', hA'⟩ : ∃ A' : ℝ, A' = 192 * K * m₁ * κp ^ 2 / m ^ 6 := ⟨_, rfl⟩
  have A0 : 0 < A := by rw [hA]; positivity
  have A'0 : 0 < A' := by rw [hA']; positivity
  refine ⟨A + A', by linarith, ?_⟩
  intro l _ cg ℓ ε c e hℓ hℓl hG hε hc hM he hrow f
  have hℓ0 : 0 < ℓ := by linarith
  classical
  obtain ⟨g, hg⟩ : ∃ g, g = cg.cellMean c f := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = ∑ a, c a * (f a - g (cg.cell a)) ^ 2 := ⟨_, rfl⟩
  have V0 : 0 ≤ V := hV ▸ Finset.sum_nonneg fun a _ => mul_nonneg (hc a).le (sq_nonneg _)
  have N0 := formLift_nbr_nonneg cg g
  have eform : cg.form c f = V + transferForm_nbr cg g := by
    rw [hV, hg]
    unfold CellGrid.form transferForm_nbr
    rfl
  have goal0 : 0 ≤ (A + A') * ε * cg.form c f := by
    rw [eform]
    exact mul_nonneg (mul_nonneg (by linarith) hε) (by linarith)
  rcases Nat.lt_or_ge l 2 with hl1 | hl2
  · have l1 : l = 1 := by
      have := NeZero.pos l
      omega
    subst l1
    have : ∀ x y : Site 1, x = y := fun x y => Subsingleton.elim _ _
    refine le_trans (le_of_eq ?_) goal0
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    rw [this x y, sub_self, sq, mul_zero, mul_zero]
  obtain ⟨S, hS⟩ : ∃ S : Site l → Fin cg.k₁ × Fin cg.k₂ → ℝ,
      ∀ x I, S x I = ∑ y ∈ Finset.univ.filter (fun y => cg.cell y = I), |e x y| :=
    ⟨_, fun _ _ => rfl⟩
  have S0 : ∀ x I, 0 ≤ S x I := fun x I => by
    rw [hS]
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨w, hw⟩ : ∃ w : Site l → Site l → ℝ,
      ∀ a b, w a b = ((1 + (torusDist a b : ℝ) / ℓ) ^ 8)⁻¹ := ⟨_, fun _ _ => rfl⟩
  have w0 : ∀ a b, 0 ≤ w a b := fun a b => by rw [hw]; positivity
  have cardge : ∀ I, (m * ℓ) ^ 2 ≤
      ((Finset.univ.filter fun a : Site l => cg.cell a = I).card : ℝ) := fun I => by
    rw [hmd]
    exact formLift_card_ge cg hG hκ hℓ0.le hℓl I
  have ml0 : 0 < (m * ℓ) ^ 2 := by positivity
  have nonempty : ∀ I : Fin cg.k₁ × Fin cg.k₂, ∃ z : Site l, cg.cell z = I := fun I => by
    have h1 : (0 : ℝ) < ((Finset.univ.filter fun a : Site l => cg.cell a = I).card : ℝ) :=
      ml0.trans_le (cardge I)
    obtain ⟨z, hz⟩ := Finset.card_pos.1 (Nat.cast_pos.1 h1)
    exact ⟨z, (Finset.mem_filter.1 hz).2⟩
  have row : ∀ x z, S x (cg.cell z) ≤ ε * c x * w x z := fun x z => by
    have h1 := hrow x z
    rw [_root_.zpow_neg] at h1
    rw [show (1 + (torusDist x z : ℝ) / ℓ) ^ (8 : ℤ) = (1 + (torusDist x z : ℝ) / ℓ) ^ 8 from
      zpow_natCast _ 8, ← hw] at h1
    rw [hS]
    exact h1
  have fib : ∀ F : Site l → ℝ,
      ∑ I, ∑ y ∈ Finset.univ.filter (fun y => cg.cell y = I), F y = ∑ y, F y := fun F =>
    Finset.sum_fiberwise Finset.univ cg.cell F
  -- the row sums
  have R : ∀ x, ∑ y, |e x y| ≤ 16 / m ^ 2 * ε * c x := fun x => by
    have h1 : ∀ I, (m * ℓ) ^ 2 * S x I ≤
        ε * c x * ∑ z ∈ Finset.univ.filter (fun z => cg.cell z = I), w x z := fun I => by
      have h2 : ∑ _z ∈ Finset.univ.filter (fun z => cg.cell z = I), S x I ≤
          ∑ z ∈ Finset.univ.filter (fun z => cg.cell z = I), ε * c x * w x z :=
        Finset.sum_le_sum fun z hz => by
          have := row x z
          rwa [(Finset.mem_filter.1 hz).2] at this
      rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at h2
      exact (mul_le_mul_of_nonneg_right (cardge I) (S0 x I)).trans h2
    have h3 := Finset.sum_le_sum (s := Finset.univ) fun I _ => h1 I
    rw [← Finset.mul_sum, ← Finset.mul_sum, fib] at h3
    have h4 : ∑ I, S x I = ∑ y, |e x y| := by
      simp only [hS]
      exact fib fun y => |e x y|
    have h5 : ∑ z, w x z ≤ 16 * ℓ ^ 2 := by
      refine le_trans (Finset.sum_le_sum fun z _ => ?_) (formLift_torus hℓ x).2
      rw [hw]
      have one : 1 ≤ 1 + (torusDist x z : ℝ) / ℓ := le_add_of_nonneg_right (by positivity)
      exact inv_anti₀ (pow_pos (by linarith) 4) (pow_le_pow_right₀ one (by norm_num))
    have h6 := h3.trans (mul_le_mul_of_nonneg_left h5 (mul_nonneg hε (hc x).le))
    rw [h4] at h6
    refine le_of_mul_le_mul_left ?_ ml0
    refine h6.trans_eq ?_
    field_simp
  -- the means
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Fin cg.k₁ × Fin cg.k₂ → Fin cg.k₁ × Fin cg.k₂ → ℝ,
      ∀ J I, Φ J I = ∑ a ∈ Finset.univ.filter (fun a => cg.cell a = J),
        ∑ z ∈ Finset.univ.filter (fun z => cg.cell z = I), w a z := ⟨_, fun _ _ => rfl⟩
  have Φ0 : ∀ J I, 0 ≤ Φ J I := fun J I => by
    rw [hΦ]
    exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun z _ => w0 _ _
  have far : ∀ x I, (m * ℓ) ^ 4 * S x I ≤ ε * K * (c x * Φ (cg.cell x) I) := fun x I => by
    have h1 : ∀ a ∈ Finset.univ.filter (fun a => cg.cell a = cg.cell x),
        ∀ z ∈ Finset.univ.filter (fun z => cg.cell z = I),
        S x I ≤ ε * c x * K * w a z := fun a ha z hz => by
      have h2 := row x z
      rw [(Finset.mem_filter.1 hz).2] at h2
      refine h2.trans ?_
      rw [mul_assoc (ε * c x)]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hε (hc x).le)
      have d1 := formLift_cell_dist cg hG (Finset.mem_filter.1 ha).2
      have d2 : (torusDist a z : ℝ) ≤ torusDist a x + torusDist x z := by
        exact_mod_cast formLift_triangle a x z
      have q0 : 0 ≤ (torusDist x z : ℝ) / ℓ := by positivity
      have d3 : (torusDist a z : ℝ) / ℓ ≤ κp + (torusDist x z : ℝ) / ℓ := by
        refine (div_le_div_of_nonneg_right
          (show (torusDist a z : ℝ) ≤ κp * ℓ + torusDist x z by linarith) hℓ0.le).trans_eq ?_
        rw [add_div, mul_div_cancel_right₀ _ hℓ0.ne']
      have d4 : 1 + (torusDist a z : ℝ) / ℓ ≤ (1 + κp) * (1 + (torusDist x z : ℝ) / ℓ) := by
        have := mul_nonneg κp0.le q0
        linear_combination d3 + this
      have d5 := pow_le_pow_left₀ (by positivity) d4 8
      rw [mul_pow, ← hK] at d5
      rw [hw, hw, ← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_eq_div,
        div_le_iff₀ (by positivity)]
      exact d5
    have h3 := Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun z hz => h1 a ha z hz
    simp only [← Finset.mul_sum] at h3
    rw [← hΦ, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at h3
    have h4 : (m * ℓ) ^ 4 ≤
        ((Finset.univ.filter fun a : Site l => cg.cell a = cg.cell x).card : ℝ) *
          ((Finset.univ.filter fun a : Site l => cg.cell a = I).card : ℝ) := by
      rw [show (m * ℓ) ^ 4 = (m * ℓ) ^ 2 * (m * ℓ) ^ 2 by ring]
      exact mul_le_mul (cardge _) (cardge _) ml0.le (Nat.cast_nonneg _)
    refine (mul_le_mul_of_nonneg_right h4 (S0 x I)).trans ?_
    rw [mul_assoc]
    refine h3.trans_eq ?_
    ring
  have mean : ∑ x, ∑ y, |e x y| * (g (cg.cell x) - g (cg.cell y)) ^ 2 =
      ∑ x, ∑ I, S x I * (g (cg.cell x) - g I) ^ 2 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← fib fun y => |e x y| * (g (cg.cell x) - g (cg.cell y)) ^ 2]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [hS, Finset.sum_mul]
    exact Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.1 hy).2]
  have pairs : ∑ J, ∑ I, Φ J I * (g J - g I) ^ 2 =
      ∑ a, ∑ b, w a b * (g (cg.cell a) - g (cg.cell b)) ^ 2 := by
    rw [← fib fun a => ∑ b, w a b * (g (cg.cell a) - g (cg.cell b)) ^ 2]
    refine Finset.sum_congr rfl fun J _ => ?_
    have h1 : ∀ a ∈ Finset.univ.filter (fun a => cg.cell a = J),
        ∑ b, w a b * (g (cg.cell a) - g (cg.cell b)) ^ 2 =
          ∑ I, ∑ z ∈ Finset.univ.filter (fun z => cg.cell z = I), w a z * (g J - g I) ^ 2 :=
      fun a ha => by
        rw [← fib fun b => w a b * (g (cg.cell a) - g (cg.cell b)) ^ 2]
        refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun z hz => ?_
        rw [(Finset.mem_filter.1 ha).2, (Finset.mem_filter.1 hz).2]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [hΦ, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_mul _ _ _
  have means : ∑ x, ∑ y, |e x y| * (g (cg.cell x) - g (cg.cell y)) ^ 2 ≤
      64 * K * m₁ * κp ^ 2 / m ^ 6 * ε * transferForm_nbr cg g := by
    obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : Fin cg.k₁ × Fin cg.k₂ → ℝ,
        ∀ J, Ψ J = ∑ I, Φ J I * (g J - g I) ^ 2 := ⟨_, fun _ => rfl⟩
    have Ψ0 : ∀ J, 0 ≤ Ψ J := fun J => by
      rw [hΨ]
      exact Finset.sum_nonneg fun I _ => mul_nonneg (Φ0 _ _) (sq_nonneg _)
    have h1 : (m * ℓ) ^ 4 * ∑ x, ∑ y, |e x y| * (g (cg.cell x) - g (cg.cell y)) ^ 2 ≤
        ε * K * ∑ x, c x * Ψ (cg.cell x) := by
      rw [mean, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [hΨ, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun I _ => ?_
      have := mul_le_mul_of_nonneg_right (far x I) (sq_nonneg (g (cg.cell x) - g I))
      linear_combination this
    have h2 : ∑ x, c x * Ψ (cg.cell x) ≤ m₁ * ∑ J, Ψ J := by
      rw [← fib fun x => c x * Ψ (cg.cell x), Finset.mul_sum]
      refine Finset.sum_le_sum fun J _ => ?_
      have e1 : ∑ x ∈ Finset.univ.filter (fun x => cg.cell x = J), c x * Ψ (cg.cell x) =
          cg.cellMass c J * Ψ J := by
        unfold CellGrid.cellMass
        rw [← Finset.sum_filter, Finset.sum_mul]
        exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2]
      rw [e1]
      exact mul_le_mul_of_nonneg_right (hM J).2 (Ψ0 J)
    have h3 : ∑ J, Ψ J ≤ 64 * κp ^ 2 * ℓ ^ 4 / m ^ 2 * transferForm_nbr cg g := by
      simp only [hΨ]
      rw [pairs]
      simp only [hw]
      rw [hmd]
      exact formLift_pairs cg hG hκ hℓ hl2 g
    have h4 := h1.trans (mul_le_mul_of_nonneg_left
      (h2.trans (mul_le_mul_of_nonneg_left h3 m10.le)) (mul_nonneg hε K0.le))
    have ml4 : 0 < (m * ℓ) ^ 4 := by positivity
    refine le_of_mul_le_mul_left (h4.trans_eq ?_) ml4
    field_simp
  -- the sum
  have three : ∀ x y, |e x y| * (f x - f y) ^ 2 ≤
      3 * (|e x y| * (f x - g (cg.cell x)) ^ 2) +
      3 * (|e x y| * (g (cg.cell x) - g (cg.cell y)) ^ 2) +
      3 * (|e x y| * (f y - g (cg.cell y)) ^ 2) := fun x y => by
    have h1 : (f x - f y) ^ 2 ≤ 3 * (f x - g (cg.cell x)) ^ 2 +
        3 * (g (cg.cell x) - g (cg.cell y)) ^ 2 + 3 * (f y - g (cg.cell y)) ^ 2 := by
      nlinarith [sq_nonneg ((f x - g (cg.cell x)) - (g (cg.cell x) - g (cg.cell y))),
        sq_nonneg ((f x - g (cg.cell x)) + (f y - g (cg.cell y))),
        sq_nonneg ((g (cg.cell x) - g (cg.cell y)) + (f y - g (cg.cell y)))]
    have := mul_le_mul_of_nonneg_left h1 (abs_nonneg (e x y))
    linear_combination this
  have first : ∑ x, ∑ y, |e x y| * (f x - g (cg.cell x)) ^ 2 ≤ 16 / m ^ 2 * ε * V := by
    rw [hV, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.sum_mul]
    have := mul_le_mul_of_nonneg_right (R x) (sq_nonneg (f x - g (cg.cell x)))
    linear_combination this
  have third : ∑ x, ∑ y, |e x y| * (f y - g (cg.cell y)) ^ 2 =
      ∑ x, ∑ y, |e x y| * (f x - g (cg.cell x)) ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [he]
  have total := Finset.sum_le_sum (s := Finset.univ) fun x _ =>
    Finset.sum_le_sum (s := Finset.univ) fun y _ => three x y
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at total
  rw [third] at total
  refine total.trans ?_
  have B1 : 16 / m ^ 2 * ε * V * 6 = A * ε * V := by
    rw [hA]
    ring
  have B2 : 3 * (64 * K * m₁ * κp ^ 2 / m ^ 6 * ε * transferForm_nbr cg g) =
      A' * ε * transferForm_nbr cg g := by
    rw [hA']
    ring
  have p1 : 0 ≤ A' * ε * V := mul_nonneg (mul_nonneg A'0.le hε) V0
  have p2 : 0 ≤ A * ε * transferForm_nbr cg g := mul_nonneg (mul_nonneg A0.le hε) N0
  have q1 := mul_le_mul_of_nonneg_left first (by norm_num : (0 : ℝ) ≤ 3)
  have q2 := mul_le_mul_of_nonneg_left means (by norm_num : (0 : ℝ) ≤ 3)
  rw [eform]
  have := add_le_add (add_le_add q1 q2) q1
  linear_combination this + B1 + B2 + p1 + p2

/-! ### The two-sided comparison -/

/-- The form of `𝓛` as a sum over pairs of sites. -/
private lemma formLift_lap {l : ℕ} [NeZero l] {d : RespData l} (hd : PairForm d)
    (f : Site l → ℝ) : lapForm d f = 1 / 2 * ∑ a, ∑ b, d.T0 a b * (f a - f b) ^ 2 := by
  have e1 : lapForm d f = (∑ a, d.mass a * f a ^ 2) - ∑ a, ∑ b, d.T0 a b * (f a * f b) := by
    unfold lapForm RespData.Lap
    rw [sub_mulVec, dotProduct_sub]
    refine congrArg₂ _ ?_ ?_
    · simp only [dotProduct, mulVec_diagonal]
      exact Finset.sum_congr rfl fun a _ => by ring
    · simp only [dotProduct, mulVec, of_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have e2 : ∑ a, ∑ b, d.T0 a b * f a ^ 2 = ∑ a, d.mass a * f a ^ 2 :=
    Finset.sum_congr rfl fun a _ => by rw [← Finset.sum_mul, hd.2]
  have e3 : ∑ a, ∑ b, d.T0 a b * f b ^ 2 = ∑ a, d.mass a * f a ^ 2 := by
    rw [Finset.sum_comm, ← e2]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hd.1]
  have e4 : ∀ a b, d.T0 a b * (f a - f b) ^ 2 = d.T0 a b * f a ^ 2 + d.T0 a b * f b ^ 2 -
      2 * (d.T0 a b * (f a * f b)) := fun a b => by ring
  simp only [e4, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [e1, e2, e3]
  ring

/-- The physical base matrix `A − T_*`, with the residual of (23.3) [eq:G42], is real
symmetric. -/
private lemma formLift_base_sym {l l' : ℕ} [NeZero l] [NeZero l'] {P : LiftData l l'}
    {c : LiftPar} {b B : ℝ} (hg : P.Grid c b B) (hH : P.Host c) (hu : 16 ≤ P.u) (hB : 1 ≤ B) :
    RealSym P.base := by
  have hη : P.η ≤ 1 / 2 := by
    have h1 : P.u ^ (-B) ≤ P.u ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [Real.rpow_neg_one] at h1
    have h2 : P.u⁻¹ ≤ 16⁻¹ := inv_anti₀ (by norm_num) hu
    linarith [hg.tol]
  have hD := (lift_layers hg.map hη hH.layers).real
  have hhop : ∀ x y, (Anderson2D.hopping l x y).im = 0 := fun x y => by
    simp only [Anderson2D.hopping, Matrix.of_apply]
    split_ifs <;> simp
  have hdiag : (diagonal fun x => ((liftDiag P.a₀ P.q x : ℝ) : ℂ)).IsHermitian :=
    isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal _)
  have hsum : (∑ j, liftMat P.a₀ (P.Bl j)).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_sum]
    exact Finset.sum_congr rfl fun j _ => (hD j).1
  refine ⟨hopping_isHermitian.sub (hsum.add hdiag), fun x y => ?_⟩
  have h1 : ((diagonal fun x => ((liftDiag P.a₀ P.q x : ℝ) : ℂ)) x y).im = 0 := by
    by_cases h : x = y
    · subst h
      simp
    · simp [diagonal_apply_ne _ h]
  have h2 : ((∑ j, liftMat P.a₀ (P.Bl j)) x y).im = 0 := by
    rw [Matrix.sum_apply, Complex.im_sum]
    exact Finset.sum_eq_zero fun j _ => (hD j).2 x y
  unfold LiftData.base LiftData.resid residSum
  rw [Matrix.sub_apply, Matrix.add_apply, Complex.sub_im, Complex.add_im, hhop, h1, h2, add_zero,
    sub_zero]

/-- The cell masses of the lifted masses `ĉ` are the primed cell masses. -/
private lemma formLift_mass_lift {l l' : ℕ} [NeZero l] [NeZero l'] {a₀ : ZMod l → ZMod l'}
    (ha : Function.Surjective a₀) (cg' : CellGrid l') (c' : Site l' → ℝ)
    (I : Fin cg'.k₁ × Fin cg'.k₂) :
    (liftCells a₀ cg').cellMass
        (fun x => c' (fibreSite a₀ x) / fibreCard a₀ (fibreSite a₀ x)) I =
      cg'.cellMass c' I := by
  have card : ∀ b : Site l', (Finset.univ.filter fun x : Site l => fibreSite a₀ x = b).card =
      fibreCard a₀ b := fun b => by
    unfold fibreCard
    rfl
  have pos : ∀ b : Site l', (fibreCard a₀ b : ℝ) ≠ 0 := fun b => by
    obtain ⟨s, hs⟩ := ha b.1
    obtain ⟨t, ht⟩ := ha b.2
    have e : fibreSite a₀ (s, t) = b := Prod.ext hs ht
    have h1 := formLift_fibre_pos a₀ (s, t)
    rw [e] at h1
    exact h1.ne'
  have cell : ∀ x : Site l, (liftCells a₀ cg').cell x = cg'.cell (fibreSite a₀ x) := fun x => by
    simp only [CellGrid.cell, liftCells, fibreSite]
  unfold CellGrid.cellMass
  simp only [cell]
  refine (Finset.sum_fiberwise' Finset.univ (fibreSite a₀) fun b =>
    if cg'.cell b = I then c' b / fibreCard a₀ b else 0).symm.trans
      (Finset.sum_congr rfl fun b _ => ?_)
  rw [Finset.sum_const, nsmul_eq_mul, card]
  split_ifs
  · rw [mul_div_cancel₀ _ (pos b)]
  · rw [mul_zero]

/-- The two-sided comparison after (23.17) [eq:G56], on all physical modes and with no factor of the
side of the host: from `b'𝒟 ≤ 𝓛' ≤ B'𝒟` the constants on the union lift are `min(1, b')` and
`max(1, B')` up to `1/u`. -/
theorem lift_form (c : LiftPar) (hc : c.Ok) (κm κp : ℝ) (hκ : 0 < κm) (hκp : κm ≤ κp) :
    LiftFor c fun _ l l' _ _ P => ∀ (part' : CellGrid l') (bf Bf : ℝ),
      part'.Comparable κm κp (ellOf P.dat') → P.MomIn' c 40 → 0 ≤ bf →
      FormBounds P.dat' part' bf Bf →
        (liftCells P.a₀ part').Comparable (κm / 2) (2 * κp) (ellOf P.dat) ∧
        FormBounds P.dat (liftCells P.a₀ part') ((1 - 1 / P.u) * min 1 bf - 1 / P.u)
          ((1 + 1 / P.u) * max 1 Bf + 1 / P.u) := by
  have ym0 := hc.center.1
  have Yp0 : 0 < c.Yp := ym0.trans_le hc.center.2
  have κp0 : 0 < κp := hκ.trans_le hκp
  have m0 : 0 < min κm 1 := lt_min hκ one_pos
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℝ, m₀ = (min κm 1) ^ 2 * (c.ym / 2) ^ 2 := ⟨_, rfl⟩
  obtain ⟨m₁, hm₁⟩ : ∃ m₁ : ℝ, m₁ = κp ^ 2 * (3 * c.Yp / 2) ^ 2 := ⟨_, rfl⟩
  have m00 : 0 < m₀ := by rw [hm₀]; positivity
  have m01 : m₀ ≤ m₁ := by
    rw [hm₀, hm₁]
    have h1 : min κm 1 ≤ κp := (min_le_left _ _).trans hκp
    have h2 : c.ym / 2 ≤ 3 * c.Yp / 2 := by linarith [hc.center.2]
    exact mul_le_mul (pow_le_pow_left₀ m0.le h1 2)
      (pow_le_pow_left₀ (by linarith) h2 2) (sq_nonneg _) (sq_nonneg _)
  have k0 : 0 < κm / 2 := by linarith
  have k1 : κm / 2 ≤ 2 * κp := by linarith
  obtain ⟨Ce, hCe, HE⟩ := form_error (κm / 2) (2 * κp) m₀ m₁ k0 k1 m00 m01
  obtain ⟨Cm, hCm, HM⟩ := cellForm_mass (κm / 2) (2 * κp) m₀ k0 k1 m00
  obtain ⟨C₀, -, HX⟩ := lift_exact c hc
  obtain ⟨D, b₀, H⟩ := liftFor_and (form_weights c hc κm κp 2 hκ hκp two_pos)
    (liftFor_and (lift_mass c hc 2 two_pos) (HX 1 one_pos))
  refine ⟨D, b₀, fun b hb => ?_⟩
  obtain ⟨B₀, H⟩ := H b hb
  refine ⟨max B₀ 1, fun B hB j => ?_⟩
  obtain ⟨u₀, H⟩ := H B ((le_max_left _ _).trans hB) j
  have B1 : 1 ≤ B := (le_max_right _ _).trans hB
  refine ⟨max u₀ (max 16 (max Ce Cm)),
    fun l l' _ _ P hu hP part' bf Bf hpart hmom hbf hF => ?_⟩
  have hu16 : 16 ≤ P.u := (le_max_left _ _).trans ((le_max_right _ _).trans hu)
  have hue : Ce ≤ P.u :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hu))
  have hum : Cm ≤ P.u :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hu))
  have hu1 : 1 ≤ P.u := by linarith
  have hu0 : 0 < P.u := by linarith
  obtain ⟨hW, hM, hX⟩ := H l l' P ((le_max_left _ _).trans hu) hP
  have hW := hW part' hpart hmom
  have hh := hP.grid.scale.mesh.1
  have hh' := hP.grid.scale'.mesh.1
  obtain ⟨hreal', hmem', hν, -, hm', hβ'⟩ := point_host hc hu1 hP.grid hP.host
  have hm : P.dat.m = P.u := by
    unfold LiftData.dat stateData'
    exact one_div_one_div _
  have hβ : P.dat.β = warmBeta P.u P.h := by
    unfold LiftData.dat stateData'
    exact (point_scale (l := l) hu1 hh).2.1.symm
  obtain ⟨-, -, hell, hρ⟩ := formLift_state hu1 hh hm hβ
  obtain ⟨hdh', -, hell', -⟩ := formLift_state hu1 hh' hm' hβ'
  have hcomp : (liftCells P.a₀ part').Comparable (κm / 2) (2 * κp) (ellOf P.dat) := by
    refine liftCells_comparable hP.grid.map hκ (by rw [hell']; positivity) ?_ hpart
    rw [hell, hell']
    field_simp
  refine ⟨hcomp, fun f => ?_⟩
  -- the two pair forms
  have hpair : PairForm P.dat := by
    have h := pairForm_state (formLift_base_sym hP.grid hP.host hu16 B1) (one_div_pos.2 hu0) hX.mem
    unfold LiftData.dat
    exact h
  have hpair' : PairForm P.dat' := by
    have h := pairForm_state hreal' (one_div_pos.2 hu0) hmem'
    unfold LiftData.dat'
    exact h
  have hy' := formLift_primed hc hP.host hν
  have mass' : ∀ a, 0 < P.dat'.mass a := fun a => by
    have y0 : 0 < P.dat'.y a := by linarith [(hy' a).1]
    unfold RespData.mass
    rw [hdh']
    positivity
  have chat0 : ∀ x, 0 < P.chat x := fun x => (hM x).1
  -- the lengths
  have side : P.u ^ 40 ≤ P.h * l := hP.grid.side
  have side' : P.u ^ 40 ≤ P.h' * l' := hP.grid.map.side ▸ side
  have u31 : P.u ^ 31 ≤ P.u ^ 40 := pow_le_pow_right₀ hu1 (by norm_num)
  have ell1 : 1 ≤ ellOf P.dat := by
    rw [hell, le_div_iff₀ hh, one_mul]
    exact hP.grid.scale.mesh.2.trans (one_le_pow₀ hu1)
  have elll : ellOf P.dat ≤ l := by
    rw [hell, div_le_iff₀ hh, mul_comm]
    exact u31.trans side
  have ell0' : 0 < ellOf P.dat' := by rw [hell']; positivity
  have elll' : ellOf P.dat' ≤ l' := by
    rw [hell', div_le_iff₀ hh', mul_comm]
    exact u31.trans side'
  -- the cell masses
  have cells : ∀ I : Fin part'.k₁ × Fin part'.k₂,
      m₀ ≤ (liftCells P.a₀ part').cellMass P.chat I ∧
        (liftCells P.a₀ part').cellMass P.chat I ≤ m₁ := fun I => by
    have e1 : (liftCells P.a₀ part').cellMass P.chat I = part'.cellMass P.dat'.mass I :=
      formLift_mass_lift hP.grid.map.onto part' P.dat'.mass I
    have e2 : part'.cellMass P.dat'.mass I =
        ∑ a ∈ Finset.univ.filter (fun a => part'.cell a = I), P.dat'.mass a := by
      rw [Finset.sum_filter]
      rfl
    have low : ∀ a : Site l', (c.ym / 2) ^ 2 / ellOf P.dat' ^ 2 ≤ P.dat'.mass a := fun a => by
      have e3 : P.dat'.mass a = P.dat'.y a ^ 2 / ellOf P.dat' ^ 2 := by
        unfold RespData.mass
        rw [hdh', hell']
        field_simp
      rw [e3]
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by linarith) (hy' a).1 2) (sq_nonneg _)
    have high : ∀ a : Site l', P.dat'.mass a ≤ (3 * c.Yp / 2) ^ 2 / ellOf P.dat' ^ 2 := fun a => by
      have e3 : P.dat'.mass a = P.dat'.y a ^ 2 / ellOf P.dat' ^ 2 := by
        unfold RespData.mass
        rw [hdh', hell']
        field_simp
      rw [e3]
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by linarith [(hy' a).1]) (hy' a).2 2) (sq_nonneg _)
    have c1 := formLift_card_ge part' hpart hκ ell0'.le elll' I
    have c2 := formLift_card_le part' hpart I
    have s1 := Finset.sum_le_sum (s := Finset.univ.filter (fun a => part'.cell a = I))
      fun a _ => low a
    have s2 := Finset.sum_le_sum (s := Finset.univ.filter (fun a => part'.cell a = I))
      fun a _ => high a
    rw [Finset.sum_const, nsmul_eq_mul] at s1 s2
    rw [e1, e2]
    constructor
    · refine le_trans ?_ s1
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right c1
        (div_nonneg (sq_nonneg _) (sq_nonneg _)))
      rw [hm₀]
      field_simp
    · refine s2.trans ?_
      refine (mul_le_mul_of_nonneg_right c2
        (div_nonneg (sq_nonneg _) (sq_nonneg _))).trans_eq ?_
      rw [hm₁]
      field_simp
  -- the smallness
  have eps : P.u ^ (-2 : ℝ) = 1 / P.u ^ 2 := by
    rw [Real.rpow_neg hu0.le, Real.rpow_two, one_div]
  have eps0 : 0 ≤ P.u ^ (-2 : ℝ) := Real.rpow_nonneg hu0.le _
  have small : ∀ K : ℝ, K ≤ P.u → K * P.u ^ (-2 : ℝ) ≤ 1 / P.u := fun K hK => by
    rw [eps, mul_one_div, div_le_div_iff₀ (by positivity) hu0, one_mul, sq]
    exact mul_le_mul_of_nonneg_right hK hu0.le
  have eps2 : P.u ^ (-2 : ℝ) ≤ 1 / 2 := by
    have h1 := small 1 hu1
    rw [one_mul] at h1
    exact h1.trans (one_div_le_one_div_of_le two_pos (by linarith))
  -- the pair form of the difference
  obtain ⟨err, herr⟩ : ∃ err : Site l → Site l → ℝ, ∀ x y, err x y =
      P.dat.T0 x y - P.dat'.T0 (fibreSite P.a₀ x) (fibreSite P.a₀ y) /
        (fibreCard P.a₀ (fibreSite P.a₀ x) * fibreCard P.a₀ (fibreSite P.a₀ y)) :=
    ⟨_, fun _ _ => rfl⟩
  have errsym : ∀ x y, err x y = err y x := fun x y => by
    rw [herr, herr, hpair.1 x y, hpair'.1 (fibreSite P.a₀ x), mul_comm (fibreCard _ _ : ℝ)]
  have errrow : ∀ x z, ∑ y with (liftCells P.a₀ part').cell y = (liftCells P.a₀ part').cell z,
      |err x y| ≤ P.u ^ (-2 : ℝ) * P.chat x *
        (1 + torusDist x z / ellOf P.dat) ^ (-(8 : ℤ)) := fun x z => by
    have h := hW x z
    rw [hρ] at h
    simpa only [herr] using h
  have hE := HE l (liftCells P.a₀ part') (ellOf P.dat) (P.u ^ (-2 : ℝ)) P.chat err ell1 elll hcomp
    eps0 chat0 cells errsym errrow f
  have hMm := HM l (liftCells P.a₀ part') (ellOf P.dat) (P.u ^ (-2 : ℝ)) P.dat.mass P.chat ell1
    hcomp eps0 eps2 chat0 (fun x => (hM x).2.1) (fun I => (cells I).1) f
  -- the decompositions
  obtain ⟨gm, hgm⟩ : ∃ gm, gm = fibreMean P.a₀ f := ⟨_, rfl⟩
  have dec1 := form_decomp hP.grid.map.onto (w := P.dat'.T0) (c' := P.dat'.mass)
    hpair'.1 hpair'.2 f
  have dec2 : (liftCells P.a₀ part').form P.chat f =
      (∑ x, P.dat'.mass (fibreSite P.a₀ x) / fibreCard P.a₀ (fibreSite P.a₀ x) *
        (f x - fibreMean P.a₀ f (fibreSite P.a₀ x)) ^ 2) +
        part'.form P.dat'.mass (fibreMean P.a₀ f) :=
    cellForm_decomp hP.grid.map part' mass' f
  have lapP := formLift_lap hpair' gm
  have lap := formLift_lap hpair f
  have primed := hF gm
  rw [← hgm, ← lapP] at dec1
  rw [← hgm] at dec2
  obtain ⟨Vf, hVf⟩ : ∃ Vf, Vf = ∑ x, P.dat'.mass (fibreSite P.a₀ x) /
      fibreCard P.a₀ (fibreSite P.a₀ x) * (f x - gm (fibreSite P.a₀ x)) ^ 2 := ⟨_, rfl⟩
  have Vf0 : 0 ≤ Vf := hVf ▸ Finset.sum_nonneg fun x _ =>
    mul_nonneg (div_nonneg (mass' _).le (Nat.cast_nonneg _)) (sq_nonneg _)
  rw [← hVf] at dec1 dec2
  have D0 : ∀ (cg : CellGrid l') (c₀ : Site l' → ℝ), (∀ a, 0 ≤ c₀ a) → 0 ≤ cg.form c₀ gm :=
    fun cg c₀ h => by
      classical
      unfold CellGrid.form
      refine add_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (h a) (sq_nonneg _))
        (Finset.sum_nonneg fun I _ => Finset.sum_nonneg fun I' _ => ?_)
      split_ifs <;> positivity
  have Dp0 := D0 part' P.dat'.mass fun a => (mass' a).le
  obtain ⟨Dp, hDp⟩ : ∃ Dp, Dp = part'.form P.dat'.mass gm := ⟨_, rfl⟩
  rw [← hDp] at dec2 Dp0 primed
  obtain ⟨W, hWd⟩ : ∃ W, W = 1 / 2 * ∑ x, ∑ y,
      P.dat'.T0 (fibreSite P.a₀ x) (fibreSite P.a₀ y) /
        (fibreCard P.a₀ (fibreSite P.a₀ x) * fibreCard P.a₀ (fibreSite P.a₀ y)) *
          (f x - f y) ^ 2 := ⟨_, rfl⟩
  rw [← hWd] at dec1
  have diff : |lapForm P.dat f - W| ≤
      1 / 2 * ∑ x, ∑ y, |err x y| * (f x - f y) ^ 2 := by
    have e1 : lapForm P.dat f - W = 1 / 2 * ∑ x, ∑ y, err x y * (f x - f y) ^ 2 := by
      rw [lap, hWd, ← mul_sub, ← Finset.sum_sub_distrib]
      refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ => by rw [herr, sub_mul]
    rw [e1, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun x _ => (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun y _ => ?_))) (by norm_num)
    rw [abs_mul, abs_of_nonneg (sq_nonneg (f x - f y))]
  have T00 : ∀ a b : Site l, 0 ≤ P.dat.T0 a b := fun a b => by
    unfold RespData.T0
    rw [hm]
    exact div_nonneg (sq_nonneg _) hu0.le
  have E0 : 0 ≤ lapForm P.dat f := by
    rw [lap]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      mul_nonneg (T00 a b) (sq_nonneg _))
  -- the constants
  obtain ⟨Dh, hDh⟩ : ∃ Dh, Dh = (liftCells P.a₀ part').form P.chat f := ⟨_, rfl⟩
  obtain ⟨Dc, hDc⟩ : ∃ Dc, Dc = (liftCells P.a₀ part').form P.dat.mass f := ⟨_, rfl⟩
  rw [← hDh] at hE hMm dec2
  rw [← hDc] at hMm ⊢
  have Dh0 : 0 ≤ Dh := by rw [dec2]; linarith
  have M1 : 1 ≤ max 1 Bf := le_max_left _ _
  have mn0 : 0 ≤ min 1 bf := le_min zero_le_one hbf
  have eW : W = Vf + lapForm P.dat' gm := dec1
  have lowW : min 1 bf * Dh ≤ W := by
    rw [eW, dec2, mul_add]
    refine add_le_add ((mul_le_mul_of_nonneg_right (min_le_left _ _) Vf0).trans_eq (one_mul _)) ?_
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) Dp0).trans primed.1
  have upW : W ≤ max 1 Bf * Dh := by
    rw [eW, dec2, mul_add]
    refine add_le_add ((one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right M1 Vf0)) ?_
    exact primed.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) Dp0)
  obtain ⟨η, hη⟩ : ∃ η, η = Ce * P.u ^ (-2 : ℝ) / 2 := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = Cm * P.u ^ (-2 : ℝ) := ⟨_, rfl⟩
  have η0 : 0 ≤ η := by rw [hη]; exact div_nonneg (mul_nonneg hCe.le eps0) two_pos.le
  have δ0 : 0 ≤ δ := hδ ▸ mul_nonneg hCm.le eps0
  have δ1 : δ ≤ 1 / P.u := hδ ▸ small Cm hum
  have η1 : η ≤ 1 / P.u / 2 := hη ▸ div_le_div_of_nonneg_right (small Ce hue) two_pos.le
  have close : |lapForm P.dat f - W| ≤ η * Dh := by
    refine diff.trans ((mul_le_mul_of_nonneg_left hE (by norm_num)).trans_eq ?_)
    rw [hη]
    ring
  have hc1 := abs_le.1 close
  obtain ⟨w, hw⟩ : ∃ w, w = 1 / P.u := ⟨_, rfl⟩
  have w0 : 0 < w := hw ▸ one_div_pos.2 hu0
  have w16 : w ≤ 1 / 16 := hw ▸ one_div_le_one_div_of_le (by norm_num) hu16
  rw [← hw] at δ1 η1 ⊢
  have h1 : Dc ≤ (1 + δ) * Dh := hδ ▸ hMm.1
  have h2 : Dh ≤ (1 + δ) * Dc := hδ ▸ hMm.2
  have Dc0 : 0 ≤ Dc := by
    have h3 : 0 ≤ (1 + δ) * Dc := Dh0.trans h2
    exact nonneg_of_mul_nonneg_right h3 (by linarith)
  have lo : (min 1 bf - η) * Dh ≤ lapForm P.dat f := by
    rw [sub_mul]
    linarith [hc1.1]
  have up : lapForm P.dat f ≤ (max 1 Bf + η) * Dh := by
    rw [add_mul]
    linarith [hc1.2]
  constructor
  · rcases le_or_gt ((1 - w) * min 1 bf - w) 0 with ha | ha
    · exact (mul_nonpos_of_nonpos_of_nonneg ha Dc0).trans E0
    · have h3 : ((1 - w) * min 1 bf - w) * (1 + δ) ≤ min 1 bf - η := by
        have h4 := mul_le_mul_of_nonneg_left (by linarith : 1 + δ ≤ 1 + w) ha.le
        have h5 : 0 ≤ w * w * min 1 bf := mul_nonneg (mul_nonneg w0.le w0.le) mn0
        have h6 : 0 ≤ w * w := mul_nonneg w0.le w0.le
        linear_combination h4 + h5 + h6 + η1 + (1 / 2 : ℝ) * w0.le
      refine (mul_le_mul_of_nonneg_left h1 ha.le).trans ?_
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right h3 Dh0).trans lo
  · have h3 : (max 1 Bf + η) * (1 + δ) ≤ (1 + w) * max 1 Bf + w := by
      have h4 := mul_le_mul_of_nonneg_left δ1 (le_trans zero_le_one M1)
      have h5 := mul_le_mul η1 (by linarith : 1 + δ ≤ 2) (by linarith) (by linarith)
      linear_combination h4 + h5
    refine up.trans ((mul_le_mul_of_nonneg_left h2 (by linarith)).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h3 Dc0

end AndersonEdge
