module

public import AndersonEdge.Jump.Cells

/-!
# The boxes

§36.1 [inw:30.1]: the boxes of scaled side comparable to `δ = e^{−L}` that respect the tiles, or
single sites if `log(1/h) ≤ H₀`; their number, the signed sums on them, and the labels for lists
with one element.
-/

@[expose] public section

open Finset
open Anderson2D.Assign AndersonEdge.Packet AndersonEdge.Lower

noncomputable section

namespace AndersonEdge

variable {l : ℕ} {κ ι : Type}

/-- A family of rectangles of the torus. -/
structure BoxFam (l : ℕ) (ι : Type) where
  /-- The corners. -/
  corner : ι → Site l
  /-- The first sides, in sites. -/
  s₁ : ι → ℕ
  /-- The second sides, in sites. -/
  s₂ : ι → ℕ

/-- The sites of a rectangle. -/
def BoxFam.box (B : BoxFam l ι) (j : ι) : Finset (Site l) := latBox (B.corner j) (B.s₁ j) (B.s₂ j)

/-- The signed sum of a diagonal on a box, §36.1 [inw:30.1]. -/
def BoxFam.sum (B : BoxFam l ι) (d : Site l → ℝ) (j : ι) : ℝ := ∑ x ∈ B.box j, d x

open Classical in
/-- The boxes inside the tiles of a set `F`. -/
def BoxFam.over [Fintype ι] (B : BoxFam l ι) (A : BoxFam l κ) (F : Finset κ) : Finset ι :=
  univ.filter fun j => ∃ a ∈ F, B.box j ⊆ A.box a

/-- The fine tiles on the physical lattice: disjoint rectangles that cover the torus, of scaled
sides between `1/2` and `2w`, at most `e^{12T}` of them. -/
structure TileGeom (h w T : ℝ) [Fintype κ] (A : BoxFam l κ) : Prop where
  /-- The mesh. -/
  mesh : 0 < h ∧ h ≤ 1
  /-- The tiles are disjoint. -/
  disjoint : ∀ a a', a ≠ a' → Disjoint (A.box a) (A.box a')
  /-- The tiles cover the torus. -/
  cover : ∀ x, ∃ a, x ∈ A.box a
  /-- The sides. -/
  side : ∀ a, (A.s₁ a ≤ l ∧ 1 / 2 ≤ h * A.s₁ a ∧ h * A.s₁ a ≤ 2 * w) ∧
    A.s₂ a ≤ l ∧ 1 / 2 ≤ h * A.s₂ a ∧ h * A.s₂ a ≤ 2 * w
  /-- The number of tiles. -/
  count : (Fintype.card κ : ℝ) ≤ Real.exp (12 * T)

/-- The boxes of §36.1 [inw:30.1]: disjoint rectangles that cover the torus and respect the tiles,
of scaled sides between `e^{−L}/4` and `2e^{−L}` if `log(1/h) > H₀`, and single sites if
`log(1/h) ≤ H₀`. -/
structure CenterBoxes (h Lc H₀ : ℝ) (A : BoxFam l κ) [Fintype ι] (B : BoxFam l ι) : Prop where
  /-- The boxes are disjoint. -/
  disjoint : ∀ j j', j ≠ j' → Disjoint (B.box j) (B.box j')
  /-- The boxes cover the torus. -/
  cover : ∀ x, ∃ j, x ∈ B.box j
  /-- Each box lies in one tile. -/
  tile : ∀ j, ∃ a, B.box j ⊆ A.box a
  /-- The sides are positive. -/
  pos : ∀ j, 1 ≤ B.s₁ j ∧ 1 ≤ B.s₂ j
  /-- The fine case. -/
  fine : h < Real.exp (-H₀) →
    (∃ n : ℕ, (∀ j, B.s₁ j ≤ n ∧ B.s₂ j ≤ n) ∧ n ≤ l ∧ h * n ≤ 2 * Real.exp (-Lc)) ∧
      ∀ j, Real.exp (-Lc) / 4 ≤ h * B.s₁ j ∧ Real.exp (-Lc) / 4 ≤ h * B.s₂ j
  /-- The literal case. -/
  literal : Real.exp (-H₀) ≤ h → ∀ j, B.s₁ j = 1 ∧ B.s₂ j = 1

variable [NeZero l]

/-! ### Rectangles and distances -/

omit [NeZero l] in
/-- The sites of a rectangle as a corner and two offsets. -/
private lemma boxes_mem (a x : Site l) (m₁ m₂ : ℕ) :
    x ∈ latBox a m₁ m₂ ↔
      ∃ i k : ℕ, i < m₁ ∧ k < m₂ ∧ x.1 = a.1 + (i : ZMod l) ∧ x.2 = a.2 + (k : ZMod l) := by
  unfold latBox
  rw [mem_image]
  constructor
  · rintro ⟨⟨i, k⟩, h, rfl⟩
    rw [mem_product, mem_range, mem_range] at h
    exact ⟨i, k, h.1, h.2, rfl, rfl⟩
  · rintro ⟨i, k, hi, hk, h1, h2⟩
    exact ⟨(i, k), by simp [hi, hk], (Prod.ext h1 h2).symm⟩

omit [NeZero l] in
/-- A rectangle of one site. -/
private lemma boxes_one (a : Site l) : latBox a 1 1 = {a} := by
  simp [latBox]

omit [NeZero l] in
/-- The corner of a rectangle with positive sides. -/
private lemma boxes_corner (a : Site l) {m₁ m₂ : ℕ} (h₁ : 1 ≤ m₁) (h₂ : 1 ≤ m₂) :
    a ∈ latBox a m₁ m₂ :=
  (boxes_mem _ _ _ _).2 ⟨0, 0, h₁, h₂, by simp, by simp⟩

omit [NeZero l] in
/-- A rectangle has at most `m₁ m₂` sites. -/
private lemma boxes_card_le (a : Site l) (m₁ m₂ : ℕ) : (latBox a m₁ m₂).card ≤ m₁ * m₂ := by
  unfold latBox
  refine card_image_le.trans_eq ?_
  rw [card_product, card_range, card_range]

omit [NeZero l] in
/-- Two numbers below `l` with the same residue are equal. -/
private lemma boxes_cast {u v : ℕ} (hu : u < l) (hv : v < l) (h : (u : ZMod l) = v) : u = v := by
  have h1 := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt hu, ZMod.val_natCast_of_lt hv] at h1

omit [NeZero l] in
/-- A rectangle with sides at most `l` has `m₁ m₂` sites. -/
private lemma boxes_card_eq (a : Site l) {m₁ m₂ : ℕ} (h₁ : m₁ ≤ l) (h₂ : m₂ ≤ l) :
    (latBox a m₁ m₂).card = m₁ * m₂ := by
  unfold latBox
  rw [card_image_of_injOn, card_product, card_range, card_range]
  rintro ⟨i, k⟩ hik ⟨i', k'⟩ hik' h
  simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio] at hik hik'
  obtain ⟨e1, e2⟩ := Prod.mk.inj h
  rw [boxes_cast (hik.1.trans_le h₁) (hik'.1.trans_le h₁) (add_left_cancel e1),
    boxes_cast (hik.2.trans_le h₂) (hik'.2.trans_le h₂) (add_left_cancel e2)]

/-- The cyclic distance is at most `M` if the residues differ by an integer of size at most `M`. -/
private lemma boxes_cyc (w z : ZMod l) (M : ℕ) :
    cyclicDist w z ≤ M ↔ ∃ e : ℤ, e.natAbs ≤ M ∧ w = z + (e : ZMod l) := by
  constructor
  · intro h
    rcases min_le_iff.1 h with h | h
    · refine ⟨((w - z).val : ℤ), by rw [Int.natAbs_natCast]; exact h, ?_⟩
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]; ring
    · refine ⟨-((z - w).val : ℤ), by rw [Int.natAbs_neg, Int.natAbs_natCast]; exact h, ?_⟩
      rw [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]; ring
  · rintro ⟨e, he, rfl⟩
    rcases Int.natAbs_eq e with h | h
    · refine (min_le_left _ _).trans (le_trans ?_ he)
      have e1 : z + (e : ZMod l) - z = (e.natAbs : ZMod l) := by
        rw [add_sub_cancel_left]
        conv_lhs => rw [h]
        rw [Int.cast_natCast]
      rw [e1, ZMod.val_natCast]
      exact Nat.mod_le _ _
    · refine (min_le_right _ _).trans (le_trans ?_ he)
      have e1 : z - (z + (e : ZMod l)) = (e.natAbs : ZMod l) := by
        rw [sub_add_cancel_left]
        conv_lhs => rw [h]
        rw [Int.cast_neg, neg_neg, Int.cast_natCast]
      rw [e1, ZMod.val_natCast]
      exact Nat.mod_le _ _

/-- Two points of an arc with offsets at most `n` are at cyclic distance at most `n`. -/
private lemma boxes_arc (c : ZMod l) {i k n : ℕ} (hi : i ≤ n) (hk : k ≤ n) :
    cyclicDist (c + (i : ZMod l)) (c + (k : ZMod l)) ≤ n := by
  refine (boxes_cyc _ _ _).2 ⟨(i : ℤ) - k, by omega, ?_⟩
  push_cast
  ring

/-- At most `2M + 1` residues are within cyclic distance `M` of a residue. -/
private lemma boxes_disc (z : ZMod l) (M : ℕ) :
    (univ.filter fun w => cyclicDist w z ≤ M).card ≤ 2 * M + 1 := by
  have h : (univ.filter fun w : ZMod l => cyclicDist w z ≤ M) ⊆
      (range (2 * M + 1)).image fun o : ℕ => z - (M : ZMod l) + (o : ZMod l) := by
    intro w hw
    obtain ⟨e, he, rfl⟩ := (boxes_cyc _ _ _).1 (mem_filter.1 hw).2
    refine mem_image.2 ⟨(e + M).toNat, mem_range.2 (by omega), ?_⟩
    have h1 : (((e + M).toNat : ℕ) : ℤ) = e + M := Int.toNat_of_nonneg (by omega)
    have h2 := congrArg (Int.cast : ℤ → ZMod l) h1
    push_cast at h2
    rw [h2]; ring
  exact (card_le_card h).trans (card_image_le.trans_eq (card_range _))

omit [NeZero l] in
/-- The distance of a site from itself. -/
private lemma boxes_self (x : Site l) : torusDist x x = 0 := by
  simp [torusDist, cyclicDist]

omit [NeZero l] in
/-- In the literal case a box is its corner. -/
private lemma boxes_single {h Lc H₀ : ℝ} {A : BoxFam l κ} [Fintype ι] {B : BoxFam l ι}
    (hB : CenterBoxes h Lc H₀ A B) (hl : Real.exp (-H₀) ≤ h) (j : ι) : B.box j = {B.corner j} := by
  unfold BoxFam.box
  rw [(hB.literal hl j).1, (hB.literal hl j).2, boxes_one]

/-- In the literal case the single sites of the torus are boxes of §36.1. -/
private lemma boxes_sites {h w T Lc H₀ : ℝ} [Fintype κ] {A : BoxFam l κ} (hA : TileGeom h w T A)
    (hlit : Real.exp (-H₀) ≤ h) :
    ∃ (N : ℕ) (B : BoxFam l (Fin N)), CenterBoxes h Lc H₀ A B ∧
      (∀ j, B.s₁ j = 1 ∧ B.s₂ j = 1) ∧ ∀ x, ∃ j, B.corner j = x := by
  let e := (Fintype.equivFin (Site l)).symm
  refine ⟨Fintype.card (Site l), ⟨fun i => e i, fun _ => 1, fun _ => 1⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ => ⟨rfl, rfl⟩, fun x => ⟨e.symm x, e.apply_symm_apply x⟩⟩
  · intro j j' hjj
    simp only [BoxFam.box, boxes_one, disjoint_singleton]
    exact fun h => hjj (e.injective h)
  · intro x
    exact ⟨e.symm x, by simp [BoxFam.box, boxes_one]⟩
  · intro j
    obtain ⟨a, ha⟩ := hA.cover (e j)
    exact ⟨a, by simpa [BoxFam.box, boxes_one] using ha⟩
  · exact fun _ => ⟨le_rfl, le_rfl⟩
  · exact fun h' => absurd h' (not_lt.2 hlit)
  · exact fun _ _ => ⟨rfl, rfl⟩

/-! ### Cuts of an axis -/

/-- The arcs of an axis of `t` sites cut at the multiples `j n`, `j < t / n`. -/
private lemma boxes_len {n t j : ℕ} (hn : 0 < n) (hj : j < t / n) :
    n ≤ cells_len n t j ∧ cells_len n t j ≤ 2 * n - 1 ∧ j * n + cells_len n t j ≤ t ∧
      (j + 1 < t / n → cells_len n t j = n) ∧ (j + 1 = t / n → j * n + cells_len n t j = t) := by
  have h1 := Nat.div_add_mod' t n
  have h2 := Nat.mod_lt t hn
  have h3 : (j + 1) * n ≤ t / n * n := Nat.mul_le_mul_right _ hj
  rw [add_one_mul] at h3
  unfold cells_len
  split_ifs with h
  · have h4 : t / n * n = j * n + n := by rw [← h, add_one_mul]
    omega
  · omega

/-- Any `2n − 1` consecutive sites of an axis contain a cut. -/
private lemma boxes_dense {n : ℕ} (hn : 0 < n) (hnl : n ≤ l) (z : ZMod l) :
    ∃ e < 2 * n - 1, ∃ j < l / n, z + (e : ZMod l) = ((j * n : ℕ) : ZMod l) := by
  have hz : ((z.val : ℕ) : ZMod l) = z := ZMod.natCast_zmod_val z
  have hv : z.val < l := ZMod.val_lt z
  have h1 := Nat.div_add_mod' z.val n
  have h2 := Nat.mod_lt z.val hn
  have h3 := Nat.div_add_mod' l n
  have h4 := Nat.mod_lt l hn
  have hq : 0 < l / n := Nat.div_pos hnl hn
  by_cases hc : z.val % n = 0 ∧ z.val / n < l / n
  · refine ⟨0, by omega, z.val / n, hc.2, ?_⟩
    rw [show z.val / n * n = z.val by omega, hz, Nat.cast_zero, add_zero]
  by_cases hnext : z.val / n + 1 < l / n
  · have h5 : (z.val / n + 1) * n = z.val / n * n + n := add_one_mul _ _
    have h6 : z.val % n ≠ 0 := fun h => hc ⟨h, by omega⟩
    refine ⟨(z.val / n + 1) * n - z.val, by omega, z.val / n + 1, hnext, ?_⟩
    conv_lhs => arg 1; rw [← hz]
    rw [← Nat.cast_add]
    exact congrArg _ (by omega)
  · have h5 : (l / n - 1) * n + n = l / n * n := by
      rw [← add_one_mul, Nat.sub_add_cancel (show 1 ≤ l / n by omega)]
    have h6 : (l / n - 1) * n ≤ z.val / n * n := Nat.mul_le_mul_right _ (by omega)
    have h7 : l - z.val < 2 * n - 1 := by
      by_cases h8 : z.val / n < l / n
      · have h9 : z.val % n ≠ 0 := fun h => hc ⟨h, h8⟩
        omega
      · have h9 : l / n * n ≤ z.val / n * n := Nat.mul_le_mul_right _ (by omega)
        omega
    refine ⟨l - z.val, h7, 0, hq, ?_⟩
    conv_lhs => arg 1; rw [← hz]
    rw [← Nat.cast_add, Nat.add_sub_cancel' hv.le, ZMod.natCast_self, zero_mul, Nat.cast_zero]

omit [NeZero l] in
/-- The arc from a cut ends at a cut and has no other cut inside. -/
private lemma boxes_next {n j : ℕ} (hn : 0 < n) (hj : j < l / n) :
    (∃ j' < l / n,
        ((j * n : ℕ) : ZMod l) + (cells_len n l j : ZMod l) = ((j' * n : ℕ) : ZMod l)) ∧
      ∀ d, 0 < d → d < cells_len n l j →
        ∀ j' < l / n, ((j * n : ℕ) : ZMod l) + (d : ZMod l) ≠ ((j' * n : ℕ) : ZMod l) := by
  obtain ⟨h1, -, h3, h4, h5⟩ := boxes_len hn hj
  refine ⟨?_, fun d hd0 hd j' hj' he => ?_⟩
  · by_cases h : j + 1 < l / n
    · refine ⟨j + 1, h, ?_⟩
      rw [h4 h, ← Nat.cast_add, ← add_one_mul]
    · refine ⟨0, by omega, ?_⟩
      rw [← Nat.cast_add, h5 (by omega), ZMod.natCast_self, zero_mul, Nat.cast_zero]
  · have h6 : (j' + 1) * n ≤ l :=
      (Nat.mul_le_mul_right _ hj').trans (Nat.div_mul_le_self _ _)
    rw [add_one_mul] at h6
    rw [← Nat.cast_add] at he
    have h7 := boxes_cast (l := l) (by omega) (by omega) he
    rcases le_or_gt j' j with h | h
    · have := Nat.mul_le_mul_right n h
      omega
    · have h8 : (j + 1) * n ≤ j' * n := Nat.mul_le_mul_right _ h
      rw [add_one_mul] at h8
      have h9 := h4 (by omega)
      omega

/-- A finite set of cuts that contains both ends cuts an axis of `s` sites into pieces. -/
private lemma boxes_pieces (K : Finset ℕ) (s : ℕ) (h0 : 0 ∈ K) (hs : s ∈ K) :
    ∃ len : ℕ → ℕ,
      (∀ p < s, 0 < len p ∧ p + len p ∈ K ∧ ∀ c ∈ K, p < c → p + len p ≤ c) ∧
      (∀ o < s, ∃ p ∈ K, p < s ∧ p ≤ o ∧ o < p + len p) ∧
      ∀ p ∈ K, ∀ p' ∈ K, p < s → p' < s → ∀ o,
        p ≤ o → o < p + len p → p' ≤ o → o < p' + len p' → p = p' := by
  have hex : ∀ p, ∃ n : ℕ, p < s → 0 < n ∧ p + n ∈ K ∧ ∀ c ∈ K, p < c → p + n ≤ c := by
    intro p
    by_cases hp : p < s
    · have hne : (K.filter fun c => p < c).Nonempty := ⟨s, mem_filter.2 ⟨hs, hp⟩⟩
      obtain ⟨hm1, hm2⟩ := mem_filter.1 (min'_mem _ hne)
      refine ⟨(K.filter fun c => p < c).min' hne - p, fun _ => ⟨by omega, ?_, fun c hc hpc => ?_⟩⟩
      · rwa [Nat.add_sub_cancel' hm2.le]
      · rw [Nat.add_sub_cancel' hm2.le]
        exact min'_le _ _ (mem_filter.2 ⟨hc, hpc⟩)
    · exact ⟨0, fun h => absurd h hp⟩
  choose len hlen using hex
  refine ⟨len, hlen, fun o ho => ?_, fun p hp p' hp' hps hps' o h1 h2 h3 h4 => ?_⟩
  · have hne : (K.filter fun c => c ≤ o).Nonempty := ⟨0, mem_filter.2 ⟨h0, Nat.zero_le _⟩⟩
    obtain ⟨hm1, hm2⟩ := mem_filter.1 (max'_mem _ hne)
    set p := (K.filter fun c => c ≤ o).max' hne with hp
    have hps : p < s := by omega
    obtain ⟨h1, h2, -⟩ := hlen p hps
    refine ⟨p, hm1, hps, hm2, ?_⟩
    by_contra hc
    have : p + len p ≤ p := le_max' _ _ (mem_filter.2 ⟨h2, by omega⟩)
    omega
  · rcases lt_trichotomy p p' with h | h | h
    · have := (hlen p hps).2.2 p' hp' h
      omega
    · exact h
    · have := (hlen p' hps').2.2 p hp h
      omega

/-! ### Sizes -/

/-- The premises `u ≥ 2` and `L ≥ 10 log u + 4` as bounds of `u^{−10}` and `e^{−L}`. -/
private lemma boxes_num {u Lc : ℝ} (hu : 2 ≤ u) (hL : 10 * Real.log u + 4 ≤ Lc) :
    0 < (u ^ 10)⁻¹ ∧ (u ^ 10)⁻¹ ≤ 1 / 1024 ∧ 16 * Real.exp (-Lc) ≤ (u ^ 10)⁻¹ ∧ 2 ≤ Lc := by
  have hu0 : (0 : ℝ) < u := by linarith
  have h10 : (1024 : ℝ) ≤ u ^ 10 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hu 10
    norm_num at this
    exact this
  have hlog : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
  refine ⟨by positivity, ?_, ?_, by linarith⟩
  · rw [one_div]
    exact inv_anti₀ (by norm_num) h10
  · have h1 : Real.exp (10 * Real.log u) = u ^ 10 := by
      rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul, Real.exp_log hu0]
    have h2 : (16 : ℝ) ≤ Real.exp 4 := by
      have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by
        rw [← Real.exp_natCast_mul]; norm_num
      rw [h4]
      refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) h3 4)
      norm_num
    have h5 : u ^ 10 * 16 ≤ Real.exp Lc := by
      refine le_trans ?_ (Real.exp_le_exp.2 hL)
      rw [Real.exp_add, h1]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    have h6 := inv_anti₀ (by positivity) h5
    rw [mul_inv, ← Real.exp_neg] at h6
    linarith

/-- In the fine case `h ≤ e^{−L}/4`. -/
private lemma boxes_fine {h Lc H₀ : ℝ} (hf : h < Real.exp (-H₀)) (hH : Lc + 2 ≤ H₀) :
    4 * h ≤ Real.exp (-Lc) := by
  have h1 : (4 : ℝ) ≤ Real.exp 2 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h3 : Real.exp 2 = Real.exp 1 ^ 2 := by
      rw [← Real.exp_natCast_mul]; norm_num
    rw [h3]
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) h2 2)
    norm_num
  have h4 : h ≤ Real.exp (-Lc) * Real.exp (-2) := by
    refine hf.le.trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have h5 : Real.exp (-2) * Real.exp 2 = 1 := by
    rw [← Real.exp_add]; simp
  have h6 : Real.exp (-2) * 4 ≤ 1 :=
    h5 ▸ mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
  have h7 := mul_le_mul_of_nonneg_left h6 (Real.exp_pos (-Lc)).le
  linarith

/-! ### The labels on one axis -/

/-- One axis of the labels of §36.1 [inw:30.1], `h < u^{−10}`: in each arc of a fixed cut of the
axis into arcs of `q` to `2q − 1` sites a designated arc `(g i, f i)`, such that every tile arc has
a partition into pieces that contains the designated arcs of the arcs inside it. -/
private lemma boxes_axis {u h Lc H₀ : ℝ} (hu : 2 ≤ u) (hh : 0 < h)
    (hL : 10 * Real.log u + 4 ≤ Lc) (hH : Lc + 2 ≤ H₀) (hl : 1 / 2 ≤ h * l) {q : ℕ}
    (hq : (u ^ 10)⁻¹ / (2 * h) ≤ q) :
    ∃ (g : ℕ → ZMod l) (d f : ℕ → ℕ) (M : ℕ),
      (h < Real.exp (-H₀) → M ≤ l ∧ h * M ≤ 2 * Real.exp (-Lc)) ∧
      (∀ i < l / q, 1 ≤ f i ∧ d i + f i ≤ cells_len q l i ∧
        g i = ((i * q : ℕ) : ZMod l) + (d i : ZMod l)) ∧
      ∀ (a : ZMod l) (s : ℕ), s ≤ l → 1 / 2 ≤ h * s → ∃ (P : Finset ℕ) (len : ℕ → ℕ),
        (∀ p ∈ P, 1 ≤ len p ∧ p + len p ≤ s ∧
          (h < Real.exp (-H₀) → len p ≤ M ∧ Real.exp (-Lc) / 4 ≤ h * len p) ∧
          (Real.exp (-H₀) ≤ h → len p = 1)) ∧
        (∀ o < s, ∃ p ∈ P, p ≤ o ∧ o < p + len p) ∧
        (∀ p ∈ P, ∀ p' ∈ P, ∀ o,
          p ≤ o → o < p + len p → p' ≤ o → o < p' + len p' → p = p') ∧
        ∀ i < l / q, (((i * q : ℕ) : ZMod l) - a).val + cells_len q l i ≤ s →
          ∃ p ∈ P, a + (p : ZMod l) = g i ∧ len p = f i := by
  obtain ⟨hr0, hr1, hrδ, -⟩ := boxes_num hu hL
  have hq0 : 0 < q := by
    have : (0 : ℝ) < q := lt_of_lt_of_le (div_pos hr0 (by positivity)) hq
    exact_mod_cast this
  by_cases hf : h < Real.exp (-H₀)
  swap
  · have hlit : Real.exp (-H₀) ≤ h := not_lt.1 hf
    refine ⟨fun i => ((i * q : ℕ) : ZMod l), fun _ => 0, fun _ => 1, 1,
      fun h' => absurd h' hf, fun i hi => ?_, fun a s _ _ => ?_⟩
    · have h1 := (boxes_len hq0 hi).1
      refine ⟨le_rfl, ?_, by rw [Nat.cast_zero, add_zero]⟩
      dsimp only
      omega
    refine ⟨range s, fun _ => 1, fun p hp => ?_, fun o ho => ?_, ?_, fun i hi hin => ?_⟩
    · exact ⟨le_rfl, mem_range.1 hp, fun h' => absurd h' hf, fun _ => rfl⟩
    · exact ⟨o, mem_range.2 ho, le_rfl, Nat.lt_succ_self o⟩
    · intro p _ p' _ o h1 h2 h3 h4
      dsimp only at h2 h4
      omega
    · have h1 := (boxes_len hq0 hi).1
      refine ⟨(((i * q : ℕ) : ZMod l) - a).val, mem_range.2 (by omega), ?_, rfl⟩
      rw [ZMod.natCast_zmod_val]
      ring
  have h4h := boxes_fine hf hH
  set δ := Real.exp (-Lc) with hδ
  have hδ0 : 0 < δ := Real.exp_pos _
  set n := ⌈δ / (2 * h)⌉₊ with hn
  have hn0 : 0 < n := Nat.ceil_pos.2 (div_pos hδ0 (by positivity))
  have hn1 : δ ≤ 2 * h * n := by
    have h1 : δ / (2 * h) ≤ n := Nat.le_ceil _
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  have hn2 : 2 * h * n < δ + 2 * h := by
    have h1 : (n : ℝ) < δ / (2 * h) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 := mul_lt_mul_of_pos_left h1 (show (0 : ℝ) < 2 * h by positivity)
    rwa [mul_add, mul_div_cancel₀ _ (by positivity : (2 : ℝ) * h ≠ 0), mul_one] at h2
  set m := (n + 1) / 2 with hm
  set M := m + 2 * n - 2 with hM
  have hm0 : 1 ≤ m := by omega
  have hmn : (n : ℝ) ≤ 2 * m := by exact_mod_cast (show n ≤ 2 * m by omega)
  have hMn : (2 : ℝ) * M + 3 ≤ 5 * n := by
    exact_mod_cast (show 2 * M + 3 ≤ 5 * n by omega)
  have hhM : h * M ≤ 2 * δ := by
    have h1 := mul_le_mul_of_nonneg_left hMn hh.le
    linarith
  have hmM : (m : ℝ) ≤ M := by exact_mod_cast (show m ≤ M by omega)
  have hsize : ∀ s : ℕ, 1 / 2 ≤ h * s → M + m ≤ s := by
    intro s hs
    have h1 : h * ((M : ℝ) + m) ≤ h * s := by
      have h2 := mul_le_mul_of_nonneg_left hmM hh.le
      linarith
    exact_mod_cast le_of_mul_le_mul_left h1 hh
  have hnl : n ≤ l := by
    have h1 := hsize l hl
    omega
  have hMl : M ≤ l := by
    have h1 := hsize l hl
    omega
  have hnq : 5 * n ≤ q + 2 := by
    have h1 : 5 * (n : ℝ) ≤ q + 2 := by
      have h2 : (u ^ 10)⁻¹ ≤ q * (2 * h) := (div_le_iff₀ (by positivity)).1 hq
      have h3 : h * (5 * n) ≤ h * (q + 2) := by linarith
      exact le_of_mul_le_mul_left h3 hh
    exact_mod_cast h1
  choose e he j hj hz using fun i : ℕ =>
    boxes_dense hn0 hnl (((i * q : ℕ) : ZMod l) + (m : ZMod l))
  have hg : ∀ i, ((i * q : ℕ) : ZMod l) + ((m + e i : ℕ) : ZMod l) = ((j i * n : ℕ) : ZMod l) := by
    intro i
    rw [Nat.cast_add, ← add_assoc]
    exact hz i
  have hfit : ∀ i < l / q, m + e i + cells_len n l (j i) + m ≤ cells_len q l i := by
    intro i hi
    have h1 := (boxes_len hq0 hi).1
    have h2 := (boxes_len hn0 (hj i)).2.1
    have h3 := he i
    omega
  refine ⟨fun i => ((j i * n : ℕ) : ZMod l), fun i => m + e i, fun i => cells_len n l (j i), M,
    fun _ => ⟨hMl, hhM⟩, fun i hi => ?_, fun a s hsl hs => ?_⟩
  · have h1 := (boxes_len hn0 (hj i)).1
    have h2 := hfit i hi
    refine ⟨?_, ?_, (hg i).symm⟩
    · dsimp only
      omega
    · dsimp only
      omega
  have hsM := hsize s hs
  classical
  set Cut : ZMod l → Prop := fun z => ∃ k < l / n, z = ((k * n : ℕ) : ZMod l) with hCut
  set K := (range (s + 1)).filter fun c =>
    c = 0 ∨ c = s ∨ (m ≤ c ∧ c + m ≤ s ∧ Cut (a + (c : ZMod l))) with hK
  have hKmem : ∀ c, c ∈ K ↔
      c < s + 1 ∧ (c = 0 ∨ c = s ∨ (m ≤ c ∧ c + m ≤ s ∧ Cut (a + (c : ZMod l)))) := by
    intro c
    rw [hK, mem_filter, mem_range]
  obtain ⟨len, hlen, hcov, huni⟩ := boxes_pieces K s ((hKmem 0).2 ⟨by omega, Or.inl rfl⟩)
    ((hKmem s).2 ⟨by omega, Or.inr (Or.inl rfl)⟩)
  have hnocut : ∀ p q' : ℕ, p < q' → q' - p < n → Cut (a + (p : ZMod l)) →
      ¬ Cut (a + (q' : ZMod l)) := by
    rintro p q' hpq hd ⟨k, hk, h1⟩ ⟨k', hk', h2⟩
    have h3 := (boxes_len hn0 hk).1
    refine (boxes_next hn0 hk).2 (q' - p) (by omega) (by omega) k' hk' ?_
    rw [← h1, ← h2, Nat.cast_sub hpq.le]
    ring
  have hlow : ∀ p ∈ K, p < s → m ≤ len p ∧ len p ≤ M := by
    intro p hp hps
    obtain ⟨h0, hc, hmin⟩ := hlen p hps
    obtain ⟨hc1, hc2⟩ := (hKmem _).1 hc
    have hp2 := ((hKmem _).1 hp).2
    constructor
    · by_contra hlt
      rcases hp2 with hp0 | hp0 | ⟨hp1, hp2, hp3⟩
      · omega
      · omega
      rcases hc2 with h | h | ⟨-, -, h3⟩
      · omega
      · omega
      exact hnocut p (p + len p) (by omega) (by omega) hp3 h3
    · by_contra hlt
      have key : ∃ c ∈ K, p < c ∧ c < p + len p := by
        rcases hp2 with hp0 | hp0 | ⟨hp1, hp2, -⟩
        · obtain ⟨e', he', k, hk, h1⟩ := boxes_dense hn0 hnl (a + (m : ZMod l))
          refine ⟨m + e', (hKmem _).2 ⟨by omega, Or.inr (Or.inr ⟨by omega, by omega, k, hk, ?_⟩)⟩,
            by omega, by omega⟩
          rw [Nat.cast_add, ← add_assoc, h1]
        · omega
        · obtain ⟨e', he', k, hk, h1⟩ := boxes_dense hn0 hnl (a + ((p + 1 : ℕ) : ZMod l))
          refine ⟨p + 1 + e',
            (hKmem _).2 ⟨by omega, Or.inr (Or.inr ⟨by omega, by omega, k, hk, ?_⟩)⟩,
            by omega, by omega⟩
          rw [Nat.cast_add, ← add_assoc, h1]
      obtain ⟨c, hcK, h1, h2⟩ := key
      have := hmin c hcK h1
      omega
  refine ⟨K.filter fun p => p < s, len, fun p hp => ?_, fun o ho => ?_, ?_, fun i hi hin => ?_⟩
  · obtain ⟨hpK, hps⟩ := mem_filter.1 hp
    obtain ⟨h0, hc, -⟩ := hlen p hps
    obtain ⟨hc1, -⟩ := (hKmem _).1 hc
    obtain ⟨h1, h2⟩ := hlow p hpK hps
    refine ⟨h0, by omega, fun _ => ⟨h2, ?_⟩, fun h' => absurd hf (not_lt.2 h')⟩
    have h3 : (m : ℝ) ≤ len p := by exact_mod_cast h1
    have h4 := mul_le_mul_of_nonneg_left h3 hh.le
    have h5 := mul_le_mul_of_nonneg_left hmn hh.le
    linarith
  · obtain ⟨p, hp, hps, h1, h2⟩ := hcov o ho
    exact ⟨p, mem_filter.2 ⟨hp, hps⟩, h1, h2⟩
  · intro p hp p' hp' o h1 h2 h3 h4
    obtain ⟨hpK, hps⟩ := mem_filter.1 hp
    obtain ⟨hpK', hps'⟩ := mem_filter.1 hp'
    exact huni p hpK p' hpK' hps hps' o h1 h2 h3 h4
  · set o := (((i * q : ℕ) : ZMod l) - a).val with ho
    have hao : a + (o : ZMod l) = ((i * q : ℕ) : ZMod l) := by
      rw [ho, ZMod.natCast_zmod_val]
      ring
    have hfi := hfit i hi
    have hf0 := (boxes_len hn0 (hj i)).1
    have hap : a + ((o + (m + e i) : ℕ) : ZMod l) = ((j i * n : ℕ) : ZMod l) := by
      rw [Nat.cast_add, ← add_assoc, hao]
      exact hg i
    have hac : a + ((o + (m + e i) + cells_len n l (j i) : ℕ) : ZMod l) =
        ((j i * n : ℕ) : ZMod l) + (cells_len n l (j i) : ZMod l) := by
      rw [Nat.cast_add, ← add_assoc, hap]
    have hpK : o + (m + e i) ∈ K :=
      (hKmem _).2 ⟨by omega, Or.inr (Or.inr ⟨by omega, by omega, j i, hj i, hap⟩)⟩
    have hcK : o + (m + e i) + cells_len n l (j i) ∈ K := by
      refine (hKmem _).2 ⟨by omega, Or.inr (Or.inr ⟨by omega, by omega, ?_⟩)⟩
      obtain ⟨k, hk, h1⟩ := (boxes_next hn0 (hj i)).1
      exact ⟨k, hk, hac.trans h1⟩
    have hps : o + (m + e i) < s := by omega
    refine ⟨o + (m + e i), mem_filter.2 ⟨hpK, hps⟩, hap, ?_⟩
    obtain ⟨h0, hc, hmin⟩ := hlen _ hps
    have h1 := hmin _ hcK (by omega)
    by_contra hne
    dsimp only at hne
    obtain ⟨-, hc2⟩ := (hKmem _).1 hc
    rcases hc2 with h | h | ⟨-, -, k, hk, h2⟩
    · omega
    · omega
    refine (boxes_next hn0 (hj i)).2 (len (o + (m + e i))) h0 (by omega) k hk ?_
    rw [← h2, ← hap, Nat.cast_add _ (len _), add_assoc]

omit [NeZero l] in
/-- The products of the pieces of the two axes of every tile are boxes of §36.1. -/
private lemma boxes_product {h w T Lc H₀ : ℝ} [Fintype κ] {A : BoxFam l κ} (hA : TileGeom h w T A)
    (M : ℕ) (hM : h < Real.exp (-H₀) → M ≤ l ∧ h * M ≤ 2 * Real.exp (-Lc))
    (P₁ P₂ : κ → Finset ℕ) (len₁ len₂ : κ → ℕ → ℕ)
    (h1 : ∀ t, ∀ p ∈ P₁ t, 1 ≤ len₁ t p ∧ p + len₁ t p ≤ A.s₁ t ∧
      (h < Real.exp (-H₀) → len₁ t p ≤ M ∧ Real.exp (-Lc) / 4 ≤ h * len₁ t p) ∧
      (Real.exp (-H₀) ≤ h → len₁ t p = 1))
    (h2 : ∀ t, ∀ p ∈ P₂ t, 1 ≤ len₂ t p ∧ p + len₂ t p ≤ A.s₂ t ∧
      (h < Real.exp (-H₀) → len₂ t p ≤ M ∧ Real.exp (-Lc) / 4 ≤ h * len₂ t p) ∧
      (Real.exp (-H₀) ≤ h → len₂ t p = 1))
    (c1 : ∀ t, ∀ o < A.s₁ t, ∃ p ∈ P₁ t, p ≤ o ∧ o < p + len₁ t p)
    (c2 : ∀ t, ∀ o < A.s₂ t, ∃ p ∈ P₂ t, p ≤ o ∧ o < p + len₂ t p)
    (d1 : ∀ t, ∀ p ∈ P₁ t, ∀ p' ∈ P₁ t, ∀ o,
      p ≤ o → o < p + len₁ t p → p' ≤ o → o < p' + len₁ t p' → p = p')
    (d2 : ∀ t, ∀ p ∈ P₂ t, ∀ p' ∈ P₂ t, ∀ o,
      p ≤ o → o < p + len₂ t p → p' ≤ o → o < p' + len₂ t p' → p = p') :
    ∃ (N : ℕ) (B : BoxFam l (Fin N)), CenterBoxes h Lc H₀ A B ∧
      ∀ t, ∀ p₁ ∈ P₁ t, ∀ p₂ ∈ P₂ t, ∃ j,
        B.corner j = ((A.corner t).1 + (p₁ : ZMod l), (A.corner t).2 + (p₂ : ZMod l)) ∧
          B.s₁ j = len₁ t p₁ ∧ B.s₂ j = len₂ t p₂ := by
  classical
  set J : Finset (Σ _ : κ, ℕ × ℕ) := univ.sigma fun t => P₁ t ×ˢ P₂ t with hJ
  let ev := J.equivFin.symm
  set B : BoxFam l (Fin J.card) :=
    ⟨fun i => ((A.corner (ev i).val.1).1 + ((ev i).val.2.1 : ZMod l),
        (A.corner (ev i).val.1).2 + ((ev i).val.2.2 : ZMod l)),
      fun i => len₁ (ev i).val.1 (ev i).val.2.1, fun i => len₂ (ev i).val.1 (ev i).val.2.2⟩ with hB
  have hmem : ∀ i, (ev i).val.2.1 ∈ P₁ (ev i).val.1 ∧ (ev i).val.2.2 ∈ P₂ (ev i).val.1 := by
    intro i
    have h3 := (ev i).prop
    simp only [hJ, mem_sigma, mem_univ, true_and, mem_product] at h3
    exact h3
  have hoff : ∀ i, ∀ x ∈ B.box i, ∃ m k : ℕ,
      x.1 = (A.corner (ev i).val.1).1 + (((ev i).val.2.1 + m : ℕ) : ZMod l) ∧
      x.2 = (A.corner (ev i).val.1).2 + (((ev i).val.2.2 + k : ℕ) : ZMod l) ∧
      m < len₁ (ev i).val.1 (ev i).val.2.1 ∧ k < len₂ (ev i).val.1 (ev i).val.2.2 ∧
      (ev i).val.2.1 + m < A.s₁ (ev i).val.1 ∧ (ev i).val.2.2 + k < A.s₂ (ev i).val.1 := by
    intro i x hx
    obtain ⟨m, k, hm, hk, e1, e2⟩ := (boxes_mem _ _ _ _).1 hx
    have g1 := (h1 _ _ (hmem i).1).2.1
    have g2 := (h2 _ _ (hmem i).2).2.1
    change m < len₁ (ev i).val.1 (ev i).val.2.1 at hm
    change k < len₂ (ev i).val.1 (ev i).val.2.2 at hk
    refine ⟨m, k, ?_, ?_, hm, hk, by omega, by omega⟩
    · rw [e1, Nat.cast_add, ← add_assoc]
    · rw [e2, Nat.cast_add, ← add_assoc]
  have hsub : ∀ i, B.box i ⊆ A.box (ev i).val.1 := by
    intro i x hx
    obtain ⟨m, k, e1, e2, -, -, g1, g2⟩ := hoff i x hx
    exact (boxes_mem _ _ _ _).2 ⟨_, _, g1, g2, e1, e2⟩
  refine ⟨J.card, B, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun t p₁ hp₁ p₂ hp₂ => ?_⟩
  · intro i i' hii
    refine disjoint_left.2 fun x hx hx' => hii (ev.injective (Subtype.ext ?_))
    have htt : (ev i).val.1 = (ev i').val.1 := by
      by_contra hc
      exact disjoint_left.1 (hA.disjoint _ _ hc) (hsub i hx) (hsub i' hx')
    obtain ⟨m, k, e1, e2, hm, hk, g1, g2⟩ := hoff i x hx
    obtain ⟨m', k', e1', e2', hm', hk', g1', g2'⟩ := hoff i' x hx'
    have hmi := hmem i
    rw [htt] at hmi hm hk g1 g2 e1 e2
    have hs := hA.side (ev i').val.1
    have a1 : (ev i).val.2.1 + m = (ev i').val.2.1 + m' :=
      boxes_cast (g1.trans_le hs.1.1) (g1'.trans_le hs.1.1) (add_left_cancel (e1.symm.trans e1'))
    have a2 : (ev i).val.2.2 + k = (ev i').val.2.2 + k' :=
      boxes_cast (g2.trans_le hs.2.1) (g2'.trans_le hs.2.1) (add_left_cancel (e2.symm.trans e2'))
    have b1 := d1 _ _ hmi.1 _ (hmem i').1 ((ev i).val.2.1 + m) (by omega) (by omega) (by omega)
      (by omega)
    have b2 := d2 _ _ hmi.2 _ (hmem i').2 ((ev i).val.2.2 + k) (by omega) (by omega) (by omega)
      (by omega)
    have hext : ∀ u u' : Σ _ : κ, ℕ × ℕ, u.1 = u'.1 → u.2.1 = u'.2.1 → u.2.2 = u'.2.2 →
        u = u' := by
      rintro ⟨t, p, r⟩ ⟨t', p', r'⟩ h1 h2 h3
      dsimp only at h1 h2 h3
      subst h1 h2 h3
      rfl
    exact hext _ _ htt b1 b2
  · intro x
    obtain ⟨t, ht⟩ := hA.cover x
    obtain ⟨o₁, o₂, ho₁, ho₂, e1, e2⟩ := (boxes_mem _ _ _ _).1 ht
    obtain ⟨p₁, hp₁, a1, a2⟩ := c1 t o₁ ho₁
    obtain ⟨p₂, hp₂, b1, b2⟩ := c2 t o₂ ho₂
    have hin : (⟨t, p₁, p₂⟩ : Σ _ : κ, ℕ × ℕ) ∈ J := by
      simp only [hJ, mem_sigma, mem_univ, true_and, mem_product]
      exact ⟨hp₁, hp₂⟩
    refine ⟨ev.symm ⟨_, hin⟩, (boxes_mem _ _ _ _).2 ⟨o₁ - p₁, o₂ - p₂, ?_, ?_, ?_, ?_⟩⟩
    · simp only [hB, Equiv.apply_symm_apply]; omega
    · simp only [hB, Equiv.apply_symm_apply]; omega
    · simp only [hB, Equiv.apply_symm_apply]
      rw [add_assoc, ← Nat.cast_add, Nat.add_sub_cancel' a1]
      exact e1
    · simp only [hB, Equiv.apply_symm_apply]
      rw [add_assoc, ← Nat.cast_add, Nat.add_sub_cancel' b1]
      exact e2
  · exact fun i => ⟨_, hsub i⟩
  · exact fun i => ⟨(h1 _ _ (hmem i).1).1, (h2 _ _ (hmem i).2).1⟩
  · intro hf
    obtain ⟨hMl, hhM⟩ := hM hf
    exact ⟨⟨M, fun i => ⟨((h1 _ _ (hmem i).1).2.2.1 hf).1, ((h2 _ _ (hmem i).2).2.2.1 hf).1⟩,
        hMl, hhM⟩,
      fun i => ⟨((h1 _ _ (hmem i).1).2.2.1 hf).2, ((h2 _ _ (hmem i).2).2.2.1 hf).2⟩⟩
  · exact fun hl i => ⟨(h1 _ _ (hmem i).1).2.2.2 hl, (h2 _ _ (hmem i).2).2.2.2 hl⟩
  · have hin : (⟨t, p₁, p₂⟩ : Σ _ : κ, ℕ × ℕ) ∈ J := by
      simp only [hJ, mem_sigma, mem_univ, true_and, mem_product]
      exact ⟨hp₁, hp₂⟩
    refine ⟨ev.symm ⟨_, hin⟩, ?_, ?_, ?_⟩ <;> simp only [hB, Equiv.apply_symm_apply]

/-- The arcs of a cut of an axis that have a site within cyclic distance `R` of a residue. -/
private lemma boxes_arcs_near {q R : ℕ} (hq : 0 < q) (z : ZMod l) :
    ((range (l / q)).filter fun i => ∃ m < cells_len q l i,
      cyclicDist (((i * q : ℕ) : ZMod l) + (m : ZMod l)) z ≤ R).card * q ≤ 2 * (R + 2 * q) + 1 := by
  set I := (range (l / q)).filter fun i => ∃ m < cells_len q l i,
    cyclicDist (((i * q : ℕ) : ZMod l) + (m : ZMod l)) z ≤ R with hI
  have hlt : ∀ i ∈ I, ∀ m < q, i * q + m < l := by
    intro i hi m hm
    have h1 := (mem_range.1 (mem_filter.1 hi).1)
    have h2 : (i + 1) * q ≤ l := (Nat.mul_le_mul_right _ h1).trans (Nat.div_mul_le_self _ _)
    rw [add_one_mul] at h2
    omega
  have h1 : (I ×ˢ range q).card ≤ (univ.filter fun w => cyclicDist w z ≤ R + 2 * q).card := by
    refine card_le_card_of_injOn (fun x => ((x.1 * q + x.2 : ℕ) : ZMod l)) (fun x hx => ?_) ?_
    · obtain ⟨hi, hm⟩ := mem_product.1 hx
      rw [mem_range] at hm
      obtain ⟨hir, m', hm', hd⟩ := mem_filter.1 hi
      have h2 := (boxes_len hq (mem_range.1 hir)).2.1
      obtain ⟨e, he, h3⟩ := (boxes_cyc _ _ _).1 hd
      refine mem_filter.2 ⟨mem_univ _, (boxes_cyc _ _ _).2 ⟨e + ((x.2 : ℤ) - m'), ?_, ?_⟩⟩
      · exact (Int.natAbs_add_le _ _).trans (by omega)
      · dsimp only
        have h4 : ((x.1 * q + x.2 : ℕ) : ZMod l) =
            (((x.1 * q : ℕ) : ZMod l) + (m' : ZMod l)) + ((x.2 : ZMod l) - (m' : ZMod l)) := by
          rw [Nat.cast_add]; ring
        rw [h4, h3, Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, add_assoc]
    · rintro ⟨i, m⟩ hx ⟨i', m'⟩ hx' he
      obtain ⟨hi, hm⟩ := mem_product.1 hx
      obtain ⟨hi', hm'⟩ := mem_product.1 hx'
      rw [mem_range] at hm hm'
      have h2 : i * q + m = i' * q + m' := boxes_cast (hlt i hi m hm) (hlt i' hi' m' hm') he
      have h3 : ∀ a b : ℕ, b < q → (a * q + b) / q = a ∧ (a * q + b) % q = b := by
        intro a b hb
        constructor
        · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt hb, Nat.zero_add]
        · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
      have a1 := h3 i m hm
      have a2 := h3 i' m' hm'
      rw [h2] at a1
      exact Prod.ext (a1.1.symm.trans a2.1) (a1.2.symm.trans a2.2)
  rw [card_product, card_range] at h1
  exact h1.trans (boxes_disc _ _)

/-! ### The statements -/

/-- The number of boxes in a set of tiles, §36.1 [inw:30.1]: at most `64w²e^{2L}` for each tile in
the fine case, and at most `4w²h^{−2}` in the literal case. -/
theorem boxes_card {h w T Lc H₀ : ℝ} [Fintype κ] {A : BoxFam l κ} (hA : TileGeom h w T A)
    [Fintype ι] {B : BoxFam l ι} (hB : CenterBoxes h Lc H₀ A B) (F : Finset κ) :
    (h < Real.exp (-H₀) →
      ((B.over A F).card : ℝ) ≤ F.card * (64 * w ^ 2 * Real.exp (2 * Lc))) ∧
    (Real.exp (-H₀) ≤ h → ((B.over A F).card : ℝ) ≤ F.card * (4 * w ^ 2 / h ^ 2)) := by
  classical
  have hh := hA.mesh.1
  have hsum : ∑ j ∈ B.over A F, (B.box j).card ≤ ∑ a ∈ F, (A.box a).card := by
    rw [← card_biUnion (fun j _ j' _ hne => hB.disjoint j j' hne)]
    refine (card_le_card fun x hx => ?_).trans card_biUnion_le
    obtain ⟨j, hj, hxj⟩ := mem_biUnion.1 hx
    obtain ⟨a, ha, hsub⟩ := (mem_filter.1 hj).2
    exact mem_biUnion.2 ⟨a, ha, hsub hxj⟩
  have htile : ∀ a, ((A.box a).card : ℝ) ≤ (2 * w / h) ^ 2 := by
    intro a
    have h1 : (A.s₁ a : ℝ) ≤ 2 * w / h := by
      rw [le_div_iff₀ hh, mul_comm]; exact (hA.side a).1.2.2
    have h2 : (A.s₂ a : ℝ) ≤ 2 * w / h := by
      rw [le_div_iff₀ hh, mul_comm]; exact (hA.side a).2.2.2
    have h3 : ((A.box a).card : ℝ) ≤ (A.s₁ a : ℝ) * A.s₂ a := by
      exact_mod_cast boxes_card_le (A.corner a) (A.s₁ a) (A.s₂ a)
    rw [sq]
    exact h3.trans (mul_le_mul h1 h2 (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans h1))
  have key : ∀ m : ℝ, (∀ j, m ≤ (B.box j).card) →
      ((B.over A F).card : ℝ) * m ≤ F.card * (2 * w / h) ^ 2 := by
    intro m hm
    have h1 : ((B.over A F).card : ℝ) * m ≤ ∑ j ∈ B.over A F, ((B.box j).card : ℝ) := by
      rw [← nsmul_eq_mul]; exact card_nsmul_le_sum _ _ _ fun j _ => hm j
    have h2 : (∑ j ∈ B.over A F, ((B.box j).card : ℝ)) ≤ ∑ a ∈ F, ((A.box a).card : ℝ) := by
      exact_mod_cast hsum
    exact h1.trans (h2.trans ((sum_le_card_nsmul _ _ _ fun a _ => htile a).trans_eq
      (nsmul_eq_mul _ _)))
  refine ⟨fun hf => ?_, fun hl => ?_⟩
  · obtain ⟨⟨n, hn, hnl, -⟩, hlow⟩ := hB.fine hf
    have hm := key ((Real.exp (-Lc) / (4 * h)) ^ 2) fun j => by
      have e : (B.box j).card = B.s₁ j * B.s₂ j :=
        boxes_card_eq _ ((hn j).1.trans hnl) ((hn j).2.trans hnl)
      have e1 : Real.exp (-Lc) / (4 * h) ≤ B.s₁ j := by
        rw [div_le_iff₀ (by positivity)]; linarith [(hlow j).1]
      have e2 : Real.exp (-Lc) / (4 * h) ≤ B.s₂ j := by
        rw [div_le_iff₀ (by positivity)]; linarith [(hlow j).2]
      rw [e, sq, Nat.cast_mul]
      exact mul_le_mul e1 e2 (by positivity) (Nat.cast_nonneg _)
    have e : (F.card : ℝ) * (2 * w / h) ^ 2 =
        F.card * (64 * w ^ 2 * Real.exp (2 * Lc)) * (Real.exp (-Lc) / (4 * h)) ^ 2 := by
      have e1 : Real.exp (2 * Lc) * Real.exp (-Lc) ^ 2 = 1 := by
        rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_zero]
        exact congrArg Real.exp (by ring)
      have e2 : F.card * (64 * w ^ 2 * Real.exp (2 * Lc)) * (Real.exp (-Lc) / (4 * h)) ^ 2 =
          F.card * (2 * w / h) ^ 2 * (Real.exp (2 * Lc) * Real.exp (-Lc) ^ 2) := by
        field_simp
        ring
      rw [e2, e1, mul_one]
    rw [e] at hm
    have h0 : 0 < (Real.exp (-Lc) / (4 * h)) ^ 2 := by
      have := Real.exp_pos (-Lc)
      positivity
    exact le_of_mul_le_mul_right hm h0
  · have hm := key 1 fun j => by
      rw [boxes_single hB hl j, card_singleton, Nat.cast_one]
    rw [mul_one] at hm
    exact hm.trans_eq (by ring)

/-- The signed sums on the boxes, §36.1 [inw:30.1]: the total absolute mass does not increase, and
in the fine case every atom is at most `2√C_q e^{−L}`, `C_q` the constant of (35.3) [eq:I3]. -/
theorem boxes_sum {h Lc H₀ : ℝ} {A : BoxFam l κ} [Fintype ι] {B : BoxFam l ι}
    (hB : CenterBoxes h Lc H₀ A B) (d : Site l → ℝ) :
    ∑ j, |B.sum d j| ≤ ∑ x, |d x| ∧
      ∀ Cq : ℝ, 0 < h → 2 ≤ Lc → 0 ≤ Cq → LocalDiag h Cq d → h < Real.exp (-H₀) →
        ∀ j, |B.sum d j| ≤ 2 * √Cq * Real.exp (-Lc) := by
  classical
  constructor
  · calc ∑ j, |B.sum d j| ≤ ∑ j, ∑ x ∈ B.box j, |d x| :=
          sum_le_sum fun j _ => abs_sum_le_sum_abs _ _
      _ = ∑ x ∈ univ.biUnion B.box, |d x| :=
          (sum_biUnion fun j _ j' _ hne => hB.disjoint j j' hne).symm
      _ ≤ ∑ x, |d x| := sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _
  · intro Cq hh hL hC hloc hf j
    obtain ⟨⟨n, hn, hnl, hhn⟩, -⟩ := hB.fine hf
    set δ := Real.exp (-Lc) with hδ
    have hδ0 : 0 < δ := Real.exp_pos _
    have hn1 : 1 ≤ n := (hB.pos j).1.trans (hn j).1
    have hδ2 : 2 * δ ≤ 1 := by
      have h1 : δ ≤ Real.exp (-2) := Real.exp_le_exp.2 (by linarith)
      have h2 : Real.exp (-2) * 2 ≤ 1 := by
        have h3 : Real.exp (-2) * Real.exp 2 = 1 := by
          rw [← Real.exp_add]; simp
        have h4 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
        exact h3 ▸ mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
      linarith
    have hsq : ∑ x ∈ B.box j, d x ^ 2 ≤ Cq * h ^ 2 := by
      refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _)
        (hloc (B.corner j) n hn1 hnl (hhn.trans hδ2))
      intro x hx
      obtain ⟨a, b, ha, hb, e1, e2⟩ := (boxes_mem _ _ _ _).1 hx
      exact (boxes_mem _ _ _ _).2 ⟨a, b, ha.trans_le (hn j).1, hb.trans_le (hn j).2, e1, e2⟩
    have hcard : ((B.box j).card : ℝ) ≤ (B.s₁ j : ℝ) * B.s₂ j := by
      exact_mod_cast boxes_card_le (B.corner j) (B.s₁ j) (B.s₂ j)
    have h1 : h * B.s₁ j ≤ 2 * δ :=
      (mul_le_mul_of_nonneg_left (by exact_mod_cast (hn j).1) hh.le).trans hhn
    have h2 : h * B.s₂ j ≤ 2 * δ :=
      (mul_le_mul_of_nonneg_left (by exact_mod_cast (hn j).2) hh.le).trans hhn
    have h3 : (B.sum d j) ^ 2 ≤ (2 * √Cq * δ) ^ 2 := by
      have h4 : (B.sum d j) ^ 2 ≤ (B.box j).card * ∑ x ∈ B.box j, d x ^ 2 :=
        sq_sum_le_card_mul_sum_sq
      have h5 : ((B.box j).card : ℝ) * ∑ x ∈ B.box j, d x ^ 2 ≤
          (B.s₁ j : ℝ) * B.s₂ j * (Cq * h ^ 2) :=
        mul_le_mul hcard hsq (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      have h6 : h * B.s₁ j * (h * B.s₂ j) ≤ 2 * δ * (2 * δ) :=
        mul_le_mul h1 h2 (mul_nonneg hh.le (Nat.cast_nonneg _)) (by positivity)
      have h7 := mul_le_mul_of_nonneg_left h6 hC
      have h8 : (2 * √Cq * δ) ^ 2 = Cq * (2 * δ * (2 * δ)) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hC]; ring
      rw [h8]
      refine h4.trans (h5.trans (le_trans (le_of_eq ?_) h7))
      ring
    exact abs_le_of_sq_le_sq h3 (by positivity)

/-- Point sums at any sites of the boxes follow the rule of §35 [sec:compress], in both cases; in
the literal case the diagonal does not change. -/
theorem boxes_rule {h Lc H₀ : ℝ} {A : BoxFam l κ} [Fintype ι] {B : BoxFam l ι}
    (hB : CenterBoxes h Lc H₀ A B) {p : ι → Site l} (hp : ∀ j, p j ∈ B.box j) (d : Site l → ℝ) :
    JumpRule h Lc H₀ d (pointDiag univ p (B.sum d)) := by
  by_cases hf : h < Real.exp (-H₀)
  · obtain ⟨⟨n, hn, hnl, hhn⟩, hlow⟩ := hB.fine hf
    have hh : 0 < h := by
      obtain ⟨j, -⟩ := hB.cover 0
      have h1 : 0 < h * B.s₁ j :=
        lt_of_lt_of_le (div_pos (Real.exp_pos _) (by norm_num)) (hlow j).1
      exact pos_of_mul_pos_left h1 (Nat.cast_nonneg _)
    have hratio : ∀ a b : ℕ, a ≤ n → Real.exp (-Lc) / 4 ≤ h * b → a ≤ 8 * b := by
      intro a b ha hb
      have h1 : h * (a : ℝ) ≤ h * (8 * b) := by
        have h2 : h * (a : ℝ) ≤ h * n := mul_le_mul_of_nonneg_left (by exact_mod_cast ha) hh.le
        linarith
      exact_mod_cast le_of_mul_le_mul_left h1 hh
    refine Or.inl ⟨hf.le, ι, univ, B.corner, B.s₁, B.s₂, p,
      ⟨⟨n, ⟨fun j _ => ⟨(hB.pos j).1, (hn j).1⟩, fun j _ => ⟨(hB.pos j).2, (hn j).2⟩, hnl,
        fun j _ => ⟨hratio _ _ (hn j).1 (hlow j).2, hratio _ _ (hn j).2 (hlow j).1⟩,
        fun j _ j' _ hne => hB.disjoint j j' hne⟩, hhn⟩, fun x _ => ?_, fun j _ => hp j⟩, ?_⟩
    · obtain ⟨j, hj⟩ := hB.cover x
      exact ⟨j, mem_univ _, hj⟩
    · have e : B.sum d = fun j => ∑ x ∈ latBox (B.corner j) (B.s₁ j) (B.s₂ j), d x := by
        funext j
        simp only [BoxFam.sum, BoxFam.box]
      rw [e]
  · have hlit : Real.exp (-H₀) ≤ h := not_lt.1 hf
    refine Or.inr ⟨hlit, funext fun x => ?_⟩
    have h1 : ∀ i, B.box i = {p i} := by
      intro i
      have h2 := hp i
      rw [boxes_single hB hlit i, mem_singleton] at h2
      rw [boxes_single hB hlit i, h2]
    obtain ⟨j, hj⟩ := hB.cover x
    rw [h1, mem_singleton] at hj
    have hinj : Function.Injective p := fun i i' h => by
      by_contra hne
      exact disjoint_left.1 (hB.disjoint i i' hne) (hp i) (h ▸ hp i')
    have h3 : pointDiag univ p (B.sum d) (p j) = B.sum d j := by
      unfold pointDiag
      rw [sum_eq_single j]
      · simp
      · intro i _ hi
        rw [ite_eq_right (fun h => hi (hinj h))]
      · simp
    rw [hj, h3, BoxFam.sum, h1, sum_singleton]

/-- Sites in different boxes are different, and the point sum at the site of a box is the signed sum
on this box. -/
theorem boxes_point {h Lc H₀ : ℝ} {A : BoxFam l κ} [Fintype ι] {B : BoxFam l ι}
    (hB : CenterBoxes h Lc H₀ A B) {p : ι → Site l} (hp : ∀ j, p j ∈ B.box j) :
    Function.Injective p ∧ ∀ (z : ι → ℝ) (j : ι), pointDiag univ p z (p j) = z j := by
  have hinj : Function.Injective p := fun i i' h => by
    by_contra hne
    exact disjoint_left.1 (hB.disjoint i i' hne) (hp i) (h ▸ hp i')
  refine ⟨hinj, fun z j => ?_⟩
  unfold pointDiag
  rw [sum_eq_single j]
  · simp
  · intro i _ hi
    rw [ite_eq_right (fun h => hi (hinj h))]
  · simp

open Classical in
/-- The designated boxes do not depend on the tiles, §36.1 [inw:30.1]. For given `u`, mesh and torus
one set `G` of rectangles (corner and two sides) serves all families of tiles: a rectangle in each
cell of scaled side comparable to `u^{−10}` of a fixed partition of the torus, or all sites if
`h ≥ u^{−10}`. At most `81u^{20+2ρ}` of them have a site within the scaled distance `u^ρ` of a site.
For every family of tiles there are boxes of §36.1 with labels whose boxes belong to `G`. For
every site there is a label whose box lies within the scaled distance `4u^{−10} + 2e^{−Lc}` of it,
and for a set `F` of tiles at most `16w²u^{20}|F|` labels have their box inside a tile of `F`. -/
theorem label_boxes {u h Lc H₀ : ℝ} (hu : 2 ≤ u) (hh : 0 < h) (hL : 10 * Real.log u + 4 ≤ Lc)
    (hH : Lc + 2 ≤ H₀) :
    ∃ G : Finset (Site l × ℕ × ℕ),
      (∀ ρ : ℝ, 0 ≤ ρ → ∀ x₀ : Site l,
        ((G.filter fun g => ∃ y ∈ latBox g.1 g.2.1 g.2.2,
          h * (torusDist y x₀ : ℝ) ≤ u ^ ρ).card : ℝ) ≤ 81 * u ^ (20 + 2 * ρ)) ∧
      ∀ (κ : Type) [Fintype κ] (A : BoxFam l κ) (w T : ℝ), TileGeom h w T A →
        ∃ (N : ℕ) (B : BoxFam l (Fin N)) (S : Finset (Fin N)), CenterBoxes h Lc H₀ A B ∧
          (∀ j ∈ S, (B.corner j, B.s₁ j, B.s₂ j) ∈ G) ∧
          (∀ x, ∃ j ∈ S, ∀ y ∈ B.box j,
            h * (torusDist x y : ℝ) ≤ 4 * (u ^ 10)⁻¹ + 2 * Real.exp (-Lc)) ∧
          ∀ F : Finset κ, ((S ∩ B.over A F).card : ℝ) ≤ F.card * (16 * w ^ 2 * u ^ 20) := by
  obtain ⟨hr0, hr1, hrδ, hLc⟩ := boxes_num hu hL
  have hHr : Real.exp (-H₀) < (u ^ 10)⁻¹ := by
    have h1 : Real.exp (-H₀) ≤ Real.exp (-Lc) := Real.exp_le_exp.2 (by linarith)
    linarith [Real.exp_pos (-Lc)]
  have hu0 : 0 < u := by linarith
  have hpow : ∀ ρ : ℝ, u ^ (20 + 2 * ρ) = (u ^ 10 * u ^ ρ) ^ 2 := by
    intro ρ
    rw [mul_pow, ← pow_mul, Real.rpow_add hu0, two_mul, Real.rpow_add hu0, sq (u ^ ρ),
      ← Real.rpow_natCast]
    norm_num
  have hbig : ∀ ρ : ℝ, 0 ≤ ρ → 1024 ≤ u ^ 10 * u ^ ρ := by
    intro ρ hρ
    have h1 : (1024 : ℝ) ≤ u ^ 10 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hu 10
      norm_num at this
      exact this
    have h2 : 1 ≤ u ^ ρ := Real.one_le_rpow (by linarith) hρ
    have h3 := mul_le_mul h1 h2 zero_le_one (by positivity)
    linarith
  have hur : u ^ 20 = ((u ^ 10)⁻¹)⁻¹ ^ 2 := by rw [inv_inv, ← pow_mul]
  have hu10 : u ^ 10 = ((u ^ 10)⁻¹)⁻¹ := (inv_inv _).symm
  set r := (u ^ 10)⁻¹ with hr
  set δ := Real.exp (-Lc) with hδ
  have hδ0 : 0 < δ := Real.exp_pos _
  -- `R` is the radius in sites
  have hR : ∀ ρ : ℝ, ∀ n : ℕ, h * (n : ℝ) ≤ u ^ ρ → n ≤ ⌊u ^ ρ / h⌋₊ := by
    intro ρ n hn
    refine Nat.le_floor ?_
    rw [le_div_iff₀ hh, mul_comm]
    exact hn
  have hR' : ∀ ρ : ℝ, (⌊u ^ ρ / h⌋₊ : ℝ) * h ≤ u ^ ρ := by
    intro ρ
    have h1 : (⌊u ^ ρ / h⌋₊ : ℝ) ≤ u ^ ρ / h :=
      Nat.floor_le (div_nonneg (Real.rpow_nonneg hu0.le _) hh.le)
    rwa [le_div_iff₀ hh] at h1
  by_cases hrh : r ≤ h
  · have hlit : Real.exp (-H₀) ≤ h := hHr.le.trans hrh
    have hinv : h⁻¹ ≤ u ^ 10 := hu10 ▸ inv_anti₀ hr0 hrh
    refine ⟨univ.image fun x : Site l => (x, 1, 1), fun ρ hρ x₀ => ?_, fun κ _ A w T hA => ?_⟩
    · set R := ⌊u ^ ρ / h⌋₊ with hRdef
      have hsub : ((univ.image fun x : Site l => (x, 1, 1)).filter fun g =>
          ∃ y ∈ latBox g.1 g.2.1 g.2.2, h * (torusDist y x₀ : ℝ) ≤ u ^ ρ) ⊆
          ((univ.filter fun a => cyclicDist a x₀.1 ≤ R) ×ˢ
            univ.filter fun a => cyclicDist a x₀.2 ≤ R).image fun x : Site l => (x, 1, 1) := by
        intro g hg
        obtain ⟨hg1, y, hy, hyd⟩ := mem_filter.1 hg
        obtain ⟨x, -, rfl⟩ := mem_image.1 hg1
        rw [boxes_one, mem_singleton] at hy
        subst hy
        have h1 := hR ρ _ hyd
        exact mem_image.2 ⟨y, mem_product.2
          ⟨mem_filter.2 ⟨mem_univ _, (le_max_left _ _).trans h1⟩,
            mem_filter.2 ⟨mem_univ _, (le_max_right _ _).trans h1⟩⟩, rfl⟩
      have h1 := (card_le_card hsub).trans card_image_le
      rw [card_product] at h1
      have h2 := h1.trans (Nat.mul_le_mul (boxes_disc x₀.1 R) (boxes_disc x₀.2 R))
      have h3 : (2 * (R : ℝ) + 1) ≤ 3 * (u ^ 10 * u ^ ρ) := by
        have h4 : (R : ℝ) ≤ u ^ ρ * h⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ hh]; exact hR' ρ
        have h5 := h4.trans (mul_le_mul_of_nonneg_left hinv (Real.rpow_nonneg hu0.le ρ))
        have h6 := hbig ρ hρ
        linarith
      have h4 : (0 : ℝ) ≤ 2 * (R : ℝ) + 1 := by positivity
      refine le_trans (b := (2 * (R : ℝ) + 1) * (2 * (R : ℝ) + 1)) (by exact_mod_cast h2) ?_
      refine (mul_le_mul h3 h3 h4 (h4.trans h3)).trans ?_
      rw [hpow]
      have := sq_nonneg (u ^ 10 * u ^ ρ)
      linarith
    · obtain ⟨N, B, hB, hside, hcorner⟩ := boxes_sites (Lc := Lc) hA hlit
      refine ⟨N, B, univ, hB, fun j _ => ?_, fun x => ?_, fun F => ?_⟩
      · rw [(hside j).1, (hside j).2]
        exact mem_image.2 ⟨B.corner j, mem_univ _, rfl⟩
      · obtain ⟨j, hj⟩ := hcorner x
        refine ⟨j, mem_univ _, fun y hy => ?_⟩
        rw [boxes_single hB hlit j, mem_singleton, hj] at hy
        rw [hy, boxes_self, Nat.cast_zero, mul_zero]
        linarith
      · rw [univ_inter]
        refine ((boxes_card hA hB F).2 hlit).trans
          (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
        have h1 : h⁻¹ ≤ r⁻¹ := inv_anti₀ hr0 hrh
        have h2 : h⁻¹ ^ 2 ≤ r⁻¹ ^ 2 := pow_le_pow_left₀ (inv_nonneg.2 hh.le) h1 2
        calc 4 * w ^ 2 / h ^ 2 = 4 * w ^ 2 * h⁻¹ ^ 2 := by rw [div_eq_mul_inv, inv_pow]
          _ ≤ 4 * w ^ 2 * r⁻¹ ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ ≤ 16 * w ^ 2 * u ^ 20 := by
            rw [hur]
            have := mul_nonneg (sq_nonneg w) (sq_nonneg r⁻¹)
            linarith
  push Not at hrh
  by_cases hl : h * l < 1 / 2
  · refine ⟨∅, fun ρ _ x₀ => ?_, fun κ _ A w T hA => ?_⟩
    · rw [filter_empty, card_empty, Nat.cast_zero]
      have := Real.rpow_nonneg hu0.le (20 + 2 * ρ)
      positivity
    · obtain ⟨a, -⟩ := hA.cover 0
      have h1 := (hA.side a).1
      have h2 : h * (A.s₁ a : ℝ) ≤ h * l :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast h1.1) hh.le
      linarith [h1.2.1]
  rw [not_lt] at hl
  set q := ⌈r / (2 * h)⌉₊ with hq
  have hq1 : r / (2 * h) ≤ q := Nat.le_ceil _
  have hq1' : r ≤ 2 * h * q := by
    have h1 := hq1
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  have hq2 : 2 * h * q < r + 2 * h := by
    have h1 : (q : ℝ) < r / (2 * h) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 := mul_lt_mul_of_pos_left h1 (show (0 : ℝ) < 2 * h by positivity)
    rwa [mul_add, mul_div_cancel₀ _ (by positivity : (2 : ℝ) * h ≠ 0), mul_one] at h2
  have hq0 : 0 < q := Nat.ceil_pos.2 (div_pos hr0 (by positivity))
  obtain ⟨g, d, f, M, hM, hdes, haxis⟩ := boxes_axis (H₀ := H₀) hu hh hL hH hl hq1
  refine ⟨(range (l / q) ×ˢ range (l / q)).image fun ik => ((g ik.1, g ik.2), f ik.1, f ik.2),
    fun ρ hρ x₀ => ?_, fun κ _ A w T hA => ?_⟩
  · set R := ⌊u ^ ρ / h⌋₊ with hRdef
    set I : ZMod l → Finset ℕ := fun z => (range (l / q)).filter fun i => ∃ m < cells_len q l i,
      cyclicDist (((i * q : ℕ) : ZMod l) + (m : ZMod l)) z ≤ R with hI
    have hsub : (((range (l / q) ×ˢ range (l / q)).image fun ik =>
        ((g ik.1, g ik.2), f ik.1, f ik.2)).filter fun G =>
          ∃ y ∈ latBox G.1 G.2.1 G.2.2, h * (torusDist y x₀ : ℝ) ≤ u ^ ρ) ⊆
        (I x₀.1 ×ˢ I x₀.2).image fun ik => ((g ik.1, g ik.2), f ik.1, f ik.2) := by
      intro G hG
      obtain ⟨hG1, y, hy, hyd⟩ := mem_filter.1 hG
      obtain ⟨⟨i, k⟩, hik, rfl⟩ := mem_image.1 hG1
      obtain ⟨hi, hk⟩ := mem_product.1 hik
      rw [mem_range] at hi hk
      have h1 := hR ρ _ hyd
      obtain ⟨m, m', hm, hm', e1, e2⟩ := (boxes_mem _ _ _ _).1 hy
      have mk : ∀ (z w : ZMod l) (i m : ℕ), i < l / q → m < f i → w = g i + (m : ZMod l) →
          cyclicDist w z ≤ R → i ∈ I z := by
        intro z w i m hi hm hw hd
        obtain ⟨-, hfit, hg⟩ := hdes i hi
        refine mem_filter.2 ⟨mem_range.2 hi, d i + m, by omega, ?_⟩
        rwa [Nat.cast_add, ← add_assoc, ← hg, ← hw]
      exact mem_image.2 ⟨(i, k), mem_product.2
        ⟨mk _ _ i m hi hm e1 ((le_max_left _ _).trans h1),
          mk _ _ k m' hk hm' e2 ((le_max_right _ _).trans h1)⟩, rfl⟩
    have hI9 : ∀ z, ((I z).card : ℝ) ≤ 9 * (u ^ 10 * u ^ ρ) := by
      intro z
      have h1 : (I z).card * q ≤ 2 * (R + 2 * q) + 1 := boxes_arcs_near hq0 z
      have h2 : ((I z).card : ℝ) * q ≤ 2 * (R + 2 * q) + 1 := by exact_mod_cast h1
      have h3 : ((I z).card : ℝ) * r ≤ 2 * h * (2 * R + 1) + 8 * h * q := by
        have h4 := mul_le_mul_of_nonneg_left hq1' (Nat.cast_nonneg (α := ℝ) (I z).card)
        have h5 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 2 * h by positivity)
        linarith
      have h6 : ((I z).card : ℝ) * r ≤ 4 * u ^ ρ + 6 * r + 20 * h := by
        linarith [hR' ρ]
      have h7 : ((I z).card : ℝ) * r ≤ 4 * u ^ ρ + 26 * r := by linarith
      have h8 : r⁻¹ = u ^ 10 := hu10.symm
      have h9 := mul_le_mul_of_nonneg_right h7 (show (0 : ℝ) ≤ r⁻¹ by positivity)
      rw [mul_inv_cancel_right₀ hr0.ne', add_mul, mul_assoc 26, mul_inv_cancel₀ hr0.ne', h8] at h9
      have h10 := hbig ρ hρ
      linarith
    have h1 := (card_le_card hsub).trans card_image_le
    rw [card_product] at h1
    have h2 : (0 : ℝ) ≤ 9 * (u ^ 10 * u ^ ρ) := (Nat.cast_nonneg _).trans (hI9 x₀.1)
    refine le_trans (b := ((I x₀.1).card : ℝ) * (I x₀.2).card) (by exact_mod_cast h1) ?_
    refine (mul_le_mul (hI9 _) (hI9 _) (Nat.cast_nonneg _) h2).trans_eq ?_
    rw [hpow]
    ring
  · choose P₁ len₁ a1 a2 a3 a4 using fun t =>
      haxis (A.corner t).1 (A.s₁ t) (hA.side t).1.1 (hA.side t).1.2.1
    choose P₂ len₂ b1 b2 b3 b4 using fun t =>
      haxis (A.corner t).2 (A.s₂ t) (hA.side t).2.1 (hA.side t).2.2.1
    obtain ⟨N, B, hB, hex⟩ :=
      boxes_product (H₀ := H₀) hA M hM P₁ P₂ len₁ len₂ a1 b1 a2 b2 a3 b3
    -- the offset of the arc `i` in a tile arc that starts at `a`
    set off : ZMod l → ℕ → ℕ := fun a i => (((i * q : ℕ) : ZMod l) - a).val with hoff
    have hbase : ∀ (a : ZMod l) (i : ℕ), a + (off a i : ZMod l) = ((i * q : ℕ) : ZMod l) := by
      intro a i
      rw [hoff]
      simp only [ZMod.natCast_zmod_val]
      ring
    have hdesig : ∀ (a : ZMod l) (i m : ℕ), i < l / q → m < f i →
        g i + (m : ZMod l) = a + ((off a i + (d i + m) : ℕ) : ZMod l) ∧
          d i + m < cells_len q l i := by
      intro a i m hi hm
      obtain ⟨-, hfit, hg⟩ := hdes i hi
      refine ⟨?_, by omega⟩
      rw [Nat.cast_add, ← add_assoc, hbase, hg, Nat.cast_add _ m, add_assoc]
    set S : Finset (Fin N) := univ.filter fun j => ∃ i < l / q, ∃ k < l / q, ∃ t,
      off (A.corner t).1 i + cells_len q l i ≤ A.s₁ t ∧
      off (A.corner t).2 k + cells_len q l k ≤ A.s₂ t ∧
      B.corner j = (g i, g k) ∧ B.s₁ j = f i ∧ B.s₂ j = f k with hS
    have hinside : ∀ j i k t, i < l / q → k < l / q →
        off (A.corner t).1 i + cells_len q l i ≤ A.s₁ t →
        off (A.corner t).2 k + cells_len q l k ≤ A.s₂ t →
        B.corner j = (g i, g k) → B.s₁ j = f i → B.s₂ j = f k → B.box j ⊆ A.box t := by
      intro j i k t hi hk c1 c2 e1 e2 e3 y hy
      obtain ⟨m, m', hm, hm', y1, y2⟩ := (boxes_mem _ _ _ _).1 hy
      rw [e2] at hm
      rw [e3] at hm'
      rw [e1] at y1 y2
      obtain ⟨g1, g2⟩ := hdesig (A.corner t).1 i m hi hm
      obtain ⟨g3, g4⟩ := hdesig (A.corner t).2 k m' hk hm'
      exact (boxes_mem _ _ _ _).2 ⟨off (A.corner t).1 i + (d i + m),
        off (A.corner t).2 k + (d k + m'), by omega, by omega, y1.trans g1, y2.trans g3⟩
    refine ⟨N, B, S, hB, fun j hj => ?_, fun x => ?_, fun F => ?_⟩
    · obtain ⟨-, i, hi, k, hk, t, -, -, e1, e2, e3⟩ := mem_filter.1 hj
      refine mem_image.2 ⟨(i, k), mem_product.2 ⟨mem_range.2 hi, mem_range.2 hk⟩, ?_⟩
      rw [e1, e2, e3]
    · obtain ⟨t, ht⟩ := hA.cover x
      obtain ⟨o₁, o₂, ho₁, ho₂, x1, x2⟩ := (boxes_mem _ _ _ _).1 ht
      have hwin : ∀ s : ℕ, 1 / 2 ≤ h * s → 4 * q ≤ s + 3 := by
        intro s hs
        have h1 : h * (4 * q) ≤ h * (s + 3) := by linarith
        exact_mod_cast le_of_mul_le_mul_left h1 hh
      have axis : ∀ (a : ZMod l) (s o : ℕ), s ≤ l → 1 / 2 ≤ h * s → o < s →
          ∃ i < l / q, off a i + cells_len q l i ≤ s ∧ ∀ m < f i,
            cyclicDist (a + (o : ZMod l)) (g i + (m : ZMod l)) ≤ 4 * q - 4 := by
        intro a s o hsl hs ho
        have hws := hwin s hs
        set t₀ := min o (s - (4 * q - 3)) with ht₀
        obtain ⟨e, he, i, hi, h1⟩ := boxes_dense hq0 (show q ≤ l by omega) (a + (t₀ : ZMod l))
        have hoi : off a i = t₀ + e := by
          have h2 : ((i * q : ℕ) : ZMod l) - a = ((t₀ + e : ℕ) : ZMod l) := by
            rw [← h1, Nat.cast_add]; ring
          rw [hoff]
          simp only [h2]
          exact ZMod.val_natCast_of_lt (by omega)
        have hlen := (boxes_len hq0 hi).2.1
        refine ⟨i, hi, by omega, fun m hm => ?_⟩
        obtain ⟨g1, g2⟩ := hdesig a i m hi hm
        have e1 : a + (o : ZMod l) = a + (t₀ : ZMod l) + ((o - t₀ : ℕ) : ZMod l) := by
          rw [add_assoc, ← Nat.cast_add, Nat.add_sub_cancel' (min_le_left _ _)]
        have e2 : g i + (m : ZMod l) = a + (t₀ : ZMod l) + ((e + (d i + m) : ℕ) : ZMod l) := by
          rw [g1, hoi, add_assoc a, ← Nat.cast_add, Nat.add_assoc]
        rw [e1, e2]
        exact boxes_arc _ (by omega) (by omega)
      obtain ⟨i, hi, ci, di⟩ := axis _ _ _ (hA.side t).1.1 (hA.side t).1.2.1 ho₁
      obtain ⟨k, hk, ck, dk⟩ := axis _ _ _ (hA.side t).2.1 (hA.side t).2.2.1 ho₂
      obtain ⟨p₁, hp₁, q1, q2⟩ := a4 t i hi ci
      obtain ⟨p₂, hp₂, r1, r2⟩ := b4 t k hk ck
      obtain ⟨j, j1, j2, j3⟩ := hex t p₁ hp₁ p₂ hp₂
      have e1 : B.corner j = (g i, g k) := by rw [j1, q1, r1]
      refine ⟨j, mem_filter.2 ⟨mem_univ _, i, hi, k, hk, t, ci, ck, e1, j2.trans q2,
        j3.trans r2⟩, fun y hy => ?_⟩
      obtain ⟨m, m', hm, hm', y1, y2⟩ := (boxes_mem _ _ _ _).1 hy
      rw [j2, q2] at hm
      rw [j3, r2] at hm'
      rw [e1] at y1 y2
      have h1 : torusDist x y ≤ 4 * q - 4 := by
        unfold torusDist
        rw [x1, x2, y1, y2]
        exact max_le (di m hm) (dk m' hm')
      have h2 : (torusDist x y : ℝ) ≤ 4 * q - 4 := by
        have h3 : torusDist x y + 4 ≤ 4 * q := by omega
        have h4 : (torusDist x y : ℝ) + 4 ≤ 4 * q := by exact_mod_cast h3
        linarith
      have h5 := mul_le_mul_of_nonneg_left h2 hh.le
      linarith
    · set I₁ : κ → Finset ℕ := fun t => (range (l / q)).filter fun i =>
        off (A.corner t).1 i + cells_len q l i ≤ A.s₁ t with hI₁
      set I₂ : κ → Finset ℕ := fun t => (range (l / q)).filter fun i =>
        off (A.corner t).2 i + cells_len q l i ≤ A.s₂ t with hI₂
      -- every label over `F` comes from a pair of arcs inside a tile of `F`
      have hch : ∀ j ∈ S ∩ B.over A F, ∃ ik : ℕ × ℕ,
          ik ∈ F.biUnion (fun t => I₁ t ×ˢ I₂ t) ∧ B.corner j = (g ik.1, g ik.2) := by
        intro j hj
        obtain ⟨hjS, hjF⟩ := mem_inter.1 hj
        obtain ⟨-, i, hi, k, hk, t, c1, c2, e1, e2, e3⟩ := mem_filter.1 hjS
        obtain ⟨t', ht', hbox⟩ := (mem_filter.1 hjF).2
        have htt : t = t' := by
          by_contra hc
          have h1 : B.corner j ∈ B.box j := boxes_corner _ (hB.pos j).1 (hB.pos j).2
          exact disjoint_left.1 (hA.disjoint t t' hc)
            (hinside j i k t hi hk c1 c2 e1 e2 e3 h1) (hbox h1)
        refine ⟨(i, k), mem_biUnion.2 ⟨t, htt ▸ ht', mem_product.2 ⟨?_, ?_⟩⟩, e1⟩
        · exact mem_filter.2 ⟨mem_range.2 hi, c1⟩
        · exact mem_filter.2 ⟨mem_range.2 hk, c2⟩
      choose! φ hφ1 hφ2 using hch
      have hinj : (S ∩ B.over A F).card ≤ (F.biUnion fun t => I₁ t ×ˢ I₂ t).card := by
        refine card_le_card_of_injOn φ (fun j hj => hφ1 j hj) fun j hj j' hj' he => ?_
        have h1 : B.corner j = B.corner j' := by rw [hφ2 j hj, hφ2 j' hj', he]
        by_contra hne
        exact disjoint_left.1 (hB.disjoint j j' hne)
          (boxes_corner _ (hB.pos j).1 (hB.pos j).2)
          (h1 ▸ boxes_corner _ (hB.pos j').1 (hB.pos j').2)
      have harcs : ∀ (a : ZMod l) (s : ℕ), s ≤ l → h * s ≤ 2 * w →
          ((((range (l / q)).filter fun i => off a i + cells_len q l i ≤ s).card : ℕ) : ℝ) ≤
            4 * w * r⁻¹ := by
        intro a s hsl hs
        set I := (range (l / q)).filter fun i => off a i + cells_len q l i ≤ s with hI
        have h1 : (I ×ˢ range q).card ≤ (range s).card := by
          refine card_le_card_of_injOn (fun x => off a x.1 + x.2) (fun x hx => ?_) ?_
          · obtain ⟨hi, hm⟩ := mem_product.1 hx
            obtain ⟨hir, hfit⟩ := mem_filter.1 hi
            have h2 := (boxes_len hq0 (mem_range.1 hir)).1
            rw [mem_range] at hm
            refine mem_range.2 ?_
            dsimp only
            omega
          · rintro ⟨i, m⟩ hx ⟨i', m'⟩ hx' he
            obtain ⟨hi, hm⟩ := mem_product.1 hx
            obtain ⟨hi', hm'⟩ := mem_product.1 hx'
            rw [mem_range] at hm hm'
            have hlt : ∀ i ∈ I, ∀ m < q, i * q + m < l := by
              intro i hi m hm
              have h3 := mem_range.1 (mem_filter.1 hi).1
              have h4 : (i + 1) * q ≤ l :=
                (Nat.mul_le_mul_right _ h3).trans (Nat.div_mul_le_self _ _)
              rw [add_one_mul] at h4
              omega
            have h5 : ((i * q + m : ℕ) : ZMod l) = ((i' * q + m' : ℕ) : ZMod l) := by
              have h6 := congrArg (fun n : ℕ => a + (n : ZMod l)) he
              simp only [Nat.cast_add, ← add_assoc, hbase] at h6
              rw [Nat.cast_add, Nat.cast_add, h6]
            have h7 : i * q + m = i' * q + m' := boxes_cast (hlt i hi m hm) (hlt i' hi' m' hm') h5
            have h8 : ∀ a b : ℕ, b < q → (a * q + b) / q = a ∧ (a * q + b) % q = b := by
              intro a b hb
              constructor
              · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hq0, Nat.div_eq_of_lt hb, Nat.zero_add]
              · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
            have b1 := h8 i m hm
            have b2 := h8 i' m' hm'
            rw [h7] at b1
            exact Prod.ext (b1.1.symm.trans b2.1) (b1.2.symm.trans b2.2)
        rw [card_product, card_range, card_range] at h1
        have h2 : (I.card : ℝ) * q ≤ s := by exact_mod_cast h1
        have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 2 * h by positivity)
        have h4 := mul_le_mul_of_nonneg_left hq1' (Nat.cast_nonneg (α := ℝ) I.card)
        rw [← div_eq_mul_inv, le_div_iff₀ hr0]
        linarith
      have hterm : ∀ t ∈ F, (((I₁ t ×ˢ I₂ t).card : ℕ) : ℝ) ≤ 16 * w ^ 2 * u ^ 20 := by
        intro t _
        have h1 : ((I₁ t).card : ℝ) ≤ 4 * w * r⁻¹ :=
          harcs _ _ (hA.side t).1.1 (hA.side t).1.2.2
        have h2 : ((I₂ t).card : ℝ) ≤ 4 * w * r⁻¹ :=
          harcs _ _ (hA.side t).2.1 (hA.side t).2.2.2
        rw [card_product, Nat.cast_mul, hur]
        refine (mul_le_mul h1 h2 (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans h1)).trans_eq ?_
        ring
      have h1 := hinj.trans card_biUnion_le
      refine le_trans (b := ((∑ t ∈ F, (I₁ t ×ˢ I₂ t).card : ℕ) : ℝ)) (by exact_mod_cast h1) ?_
      rw [Nat.cast_sum]
      exact (sum_le_card_nsmul _ _ _ hterm).trans_eq (nsmul_eq_mul _ _)

end AndersonEdge
