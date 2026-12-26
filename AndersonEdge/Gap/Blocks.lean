module

public import AndersonEdge.Gap.Field

/-!
# Blocks of a polynomially small side

The partition into blocks of §69.2 [ss:limit:2], item 1, with singletons when the mesh is coarser,
the unit direction of a block, and the oscillation on one block.
-/

@[expose] public section

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- The rectangle of `a × b` sites with corner `z`. -/
def siteRect (z : Site l) (a b : ℕ) : Finset (Site l) :=
  (Finset.range a ×ˢ Finset.range b).image fun p => (z.1 + (p.1 : ZMod l), z.2 + (p.2 : ZMod l))

/-- A partition of the torus into rectangles of scaled sides at most `P⁻³ / 50`, or single sites,
none of them too small. §69.2 [ss:limit:2], item 1. The place of a seam plays no role. -/
structure IsBlocks (h P : ℝ) (𝓑 : Finset (Finset (Site l))) : Prop where
  /-- Two blocks are disjoint. -/
  disj : ∀ B ∈ 𝓑, ∀ B' ∈ 𝓑, B ≠ B' → Disjoint B B'
  /-- The blocks cover the torus. -/
  cover : ∀ x, ∃ B ∈ 𝓑, x ∈ B
  /-- Each block is a site, or a rectangle with both scaled sides at most `P⁻³ / 50`. -/
  rect : ∀ B ∈ 𝓑, ∃ (z : Site l) (a b : ℕ), 1 ≤ a ∧ 1 ≤ b ∧ B = siteRect z a b ∧
    B.card = a * b ∧ ((a = 1 ∧ b = 1) ∨ (a * h ≤ P⁻¹ ^ 3 / 50 ∧ b * h ≤ P⁻¹ ^ 3 / 50))
  /-- A block has at most half of the sites. -/
  half : ∀ B ∈ 𝓑, 2 * B.card ≤ l ^ 2
  /-- The scaled side of a block is at least a multiple of `P⁻³`. -/
  size : ∀ B ∈ 𝓑, P⁻¹ ^ 3 ≤ 200 * (h * Real.sqrt B.card)

/-- The unit vector proportional to `1_B - p_B`, with `p_B` the fraction of the sites in `B`,
§69.2 [ss:limit:2], item 2. -/
def blockVec (B : Finset (Site l)) (x : Site l) : ℝ :=
  ((if x ∈ B then 1 else 0) - B.card / (l : ℝ) ^ 2) /
    Real.sqrt (B.card * (1 - B.card / (l : ℝ) ^ 2))

/-- The sum of the squared deviations from the mean over a block, §69.2 [ss:limit:2], item 1. -/
def blockVar (B : Finset (Site l)) (p : Site l → ℝ) : ℝ :=
  ∑ x ∈ B, (p x - (∑ y ∈ B, p y) / B.card) ^ 2

/-- The scaled kinetic form restricted to the bonds inside a set. -/
def edgeSum (h : ℝ) (B : Finset (Site l)) (v : Site l → ℝ) : ℝ :=
  (h ^ 2)⁻¹ * ∑ x ∈ B, ((if x + (1, 0) ∈ B then (v (x + (1, 0)) - v x) ^ 2 else 0) +
    if x + (0, 1) ∈ B then (v (x + (0, 1)) - v x) ^ 2 else 0)

/-- One axis of `ℤ/l` cut into `l / k` intervals of `k` to `2k - 1` sites, §69.2 [ss:limit:2],
item 1: the lengths, the cover, and disjointness. -/
private lemma blocks_axis {l k : ℕ} [NeZero l] (hk : 1 ≤ k) (hkl : k ≤ l) :
    ∃ len : ℕ → ℕ, (∀ i < l / k, k ≤ len i ∧ len i + 1 ≤ 2 * k) ∧
      (∀ x : ZMod l, ∃ i < l / k, ∃ t < len i, x = ((i * k : ℕ) : ZMod l) + (t : ZMod l)) ∧
      ∀ i < l / k, ∀ i' < l / k, ∀ t < len i, ∀ t' < len i',
        ((i * k : ℕ) : ZMod l) + (t : ZMod l) = ((i' * k : ℕ) : ZMod l) + (t' : ZMod l) →
          i = i' := by
  have hk0 : 0 < k := hk
  have hq : 1 ≤ l / k := (Nat.one_le_div_iff hk0).2 hkl
  have hmod : l % k < k := Nat.mod_lt _ hk0
  have hdiv : k * (l / k) + l % k = l := Nat.div_add_mod l k
  set len : ℕ → ℕ := fun i => if i + 1 < l / k then k else k + l % k with hlen
  have hlast : (l / k - 1) * k + k = k * (l / k) := by
    rw [← Nat.succ_mul, mul_comm, Nat.succ_eq_add_one, Nat.sub_add_cancel hq]
  have hfit : ∀ i < l / k, ∀ t < len i, i * k + t < l ∧ min ((i * k + t) / k) (l / k - 1) = i := by
    intro i hi t ht
    by_cases h : i + 1 < l / k
    · have htk : t < k := by simpa [hlen, h] using ht
      have h1 : (i * k + t) / k = i := by
        rw [add_comm, Nat.add_mul_div_right _ _ hk0, Nat.div_eq_of_lt htk, zero_add]
      have h2 : (i + 1) * k ≤ k * (l / k) := by
        rw [mul_comm k]; exact Nat.mul_le_mul_right _ h.le
      rw [add_mul, one_mul] at h2
      exact ⟨by omega, by rw [h1]; omega⟩
    · have htk : t < k + l % k := by simpa [hlen, h] using ht
      have hi' : i = l / k - 1 := by omega
      have h1 : i ≤ (i * k + t) / k := (Nat.le_div_iff_mul_le hk0).2 (Nat.le_add_right _ _)
      rw [← hi'] at hlast ⊢
      exact ⟨by omega, min_eq_right h1⟩
  refine ⟨len, fun i _ => ?_, fun x => ?_, fun i hi i' hi' t ht t' ht' he => ?_⟩
  · simp only [hlen]; split_ifs <;> omega
  · have hx : x.val < l := ZMod.val_lt x
    set i := min (x.val / k) (l / k - 1) with hi
    have hik : i * k ≤ x.val :=
      (Nat.mul_le_mul_right k (min_le_left _ _)).trans (Nat.div_mul_le_self _ _)
    refine ⟨i, by omega, x.val - i * k, ?_, ?_⟩
    · by_cases h : i + 1 < l / k
      · have h1 : i = x.val / k := by omega
        have h2 : x.val - i * k = x.val % k := by
          rw [h1, mul_comm, Nat.mod_eq_sub_mul_div]
        simp only [hlen, h, ite_true, h2]
        exact Nat.mod_lt _ hk0
      · have h1 : i = l / k - 1 := by omega
        simp only [hlen, h, ite_false]
        rw [← h1] at hlast
        omega
    · rw [← Nat.cast_add, Nat.add_sub_cancel' hik, ZMod.natCast_zmod_val]
  · have h1 := hfit i hi t ht
    have h2 := hfit i' hi' t' ht'
    rw [← Nat.cast_add, ← Nat.cast_add] at he
    have h3 := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt h1.1, ZMod.val_natCast_of_lt h2.1] at h3
    rw [← h1.2, ← h2.2, h3]

omit [NeZero l] in
/-- The sites of a rectangle are the corner shifted by less than the sides, §69.2 [ss:limit:2]. -/
private lemma blocks_mem_rect (z x : Site l) (a b : ℕ) :
    x ∈ siteRect z a b ↔
      ∃ s < a, ∃ t < b, x.1 = z.1 + (s : ZMod l) ∧ x.2 = z.2 + (t : ZMod l) := by
  simp only [siteRect, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists,
    Prod.ext_iff]
  constructor
  · rintro ⟨s, t, ⟨hs, ht⟩, h1, h2⟩
    exact ⟨s, hs, t, ht, h1.symm, h2.symm⟩
  · rintro ⟨s, hs, t, ht, h1, h2⟩
    exact ⟨s, t, ⟨hs, ht⟩, h1.symm, h2.symm⟩

omit [NeZero l] in
/-- A rectangle with sides at most `l` has `a b` sites, §69.2 [ss:limit:2]. -/
private lemma blocks_card_rect (z : Site l) {a b : ℕ} (ha : a ≤ l) (hb : b ≤ l) :
    (siteRect z a b).card = a * b := by
  rw [siteRect, Finset.card_image_of_injOn, Finset.card_product, Finset.card_range,
    Finset.card_range]
  intro p hp q hq he
  rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp hq
  have key : ∀ m n : ℕ, m < l → n < l → (m : ZMod l) = n → m = n := by
    intro m n hm hn h
    have h' := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt hm, ZMod.val_natCast_of_lt hn] at h'
  rw [Prod.ext_iff] at he
  exact Prod.ext (key _ _ (hp.1.trans_le ha) (hq.1.trans_le ha) (add_left_cancel he.1))
    (key _ _ (hp.2.trans_le hb) (hq.2.trans_le hb) (add_left_cancel he.2))

/-- The partition exists, with at most `C P⁸` blocks: `s ≤ 4R` and blocks of scaled side at least
`P⁻³ / 200`, §69.2 [ss:limit:2], item 1. -/
theorem exists_blocks : ∃ C : ℝ, 0 < C ∧ ∀ (h R P : ℝ) (l : ℕ) [NeZero l], GapRange h R P l →
    ∃ 𝓑 : Finset (Finset (Site l)), IsBlocks h P 𝓑 ∧ (𝓑.card : ℝ) ≤ C * P ^ 8 := by
  refine ⟨640000, by norm_num, fun h R P l _ hR => ?_⟩
  have hh := hR.h_pos
  have hh1 := hR.h_le
  have hR20 := hR.R_ge
  have hP : 20 ≤ P := hR20.trans hR.R_le
  have hP0 : 0 < P := by linarith
  have hlh : 10 ≤ (l : ℝ) * h := by linarith [hR.side_ge]
  set δ : ℝ := P⁻¹ ^ 3 / 100 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    have hinv : P⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have h3 : P⁻¹ ^ 3 ≤ 1 := pow_le_one₀ (inv_nonneg.2 hP0.le) hinv
    rw [hδ]; linarith
  set k : ℕ := max 1 ⌊δ / h⌋₊ with hk
  have hk1 : 1 ≤ k := le_max_left _ _
  have hkcase : k = 1 ∨ (k : ℝ) * h ≤ δ := by
    rcases max_choice 1 ⌊δ / h⌋₊ with h1 | h1
    · exact Or.inl (hk.trans h1)
    · refine Or.inr ((le_div_iff₀ hh).1 ?_)
      rw [hk, h1]
      exact Nat.floor_le (div_nonneg hδ0.le hh.le)
  have hklow : δ < 2 * ((k : ℝ) * h) := by
    have h1 : δ / h < (⌊δ / h⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (⌊δ / h⌋₊ : ℝ) ≤ k := by exact_mod_cast le_max_right 1 ⌊δ / h⌋₊
    have h3 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have h4 : δ / h < 2 * (k : ℝ) := by linarith
    rw [div_lt_iff₀ hh] at h4
    linarith
  have h4k : 4 * k ≤ l := by
    have h1 : 4 * (k : ℝ) ≤ l := by
      rcases hkcase with h1 | h1
      · have h2 : (l : ℝ) * h ≤ l * 1 := mul_le_mul_of_nonneg_left hh1 (Nat.cast_nonneg _)
        rw [h1, Nat.cast_one]; linarith
      · exact le_of_mul_le_mul_right (by linarith) hh
    exact_mod_cast h1
  have hkl : k ≤ l := by omega
  obtain ⟨len, hlen, hcov, huniq⟩ := blocks_axis (l := l) hk1 hkl
  set q : ℕ := l / k with hq
  have hlenl : ∀ i < q, 2 * len i ≤ l := fun i hi => by
    have := (hlen i hi).2
    omega
  set blk : ℕ × ℕ → Finset (Site l) := fun p =>
    siteRect (((p.1 * k : ℕ) : ZMod l), ((p.2 * k : ℕ) : ZMod l)) (len p.1) (len p.2) with hblk
  set 𝓑 := (Finset.range q ×ˢ Finset.range q).image blk with h𝓑
  have hmem : ∀ B ∈ 𝓑, ∃ i < q, ∃ j < q, B = blk (i, j) := by
    intro B hB
    obtain ⟨⟨i, j⟩, hp, rfl⟩ := Finset.mem_image.1 hB
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    exact ⟨i, hp.1, j, hp.2, rfl⟩
  have hcard : ∀ i < q, ∀ j < q, (blk (i, j)).card = len i * len j := fun i hi j hj =>
    blocks_card_rect _ (show len i ≤ l by have := hlenl i hi; omega)
      (show len j ≤ l by have := hlenl j hj; omega)
  refine ⟨𝓑, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro B hB B' hB' hne
    obtain ⟨i, hi, j, hj, rfl⟩ := hmem B hB
    obtain ⟨i', hi', j', hj', rfl⟩ := hmem B' hB'
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨s, hs, t, ht, e1, e2⟩ := (blocks_mem_rect _ _ _ _).1 hx
    obtain ⟨s', hs', t', ht', e1', e2'⟩ := (blocks_mem_rect _ _ _ _).1 hx'
    have hii : i = i' := huniq i hi i' hi' s hs s' hs' (e1.symm.trans e1')
    have hjj : j = j' := huniq j hj j' hj' t ht t' ht' (e2.symm.trans e2')
    exact hne (by rw [hii, hjj])
  · intro x
    obtain ⟨i, hi, s, hs, e1⟩ := hcov x.1
    obtain ⟨j, hj, t, ht, e2⟩ := hcov x.2
    refine ⟨blk (i, j), Finset.mem_image_of_mem _ ?_, (blocks_mem_rect _ _ _ _).2
      ⟨s, hs, t, ht, e1, e2⟩⟩
    exact Finset.mem_product.2 ⟨Finset.mem_range.2 hi, Finset.mem_range.2 hj⟩
  · intro B hB
    obtain ⟨i, hi, j, hj, rfl⟩ := hmem B hB
    have hi1 := (hlen i hi).1
    have hj1 := (hlen j hj).1
    refine ⟨_, len i, len j, by omega, by omega, rfl, hcard i hi j hj, ?_⟩
    rcases hkcase with h1 | h1
    · have := (hlen i hi).2
      have := (hlen j hj).2
      exact Or.inl ⟨by omega, by omega⟩
    · have hside : ∀ i < q, (len i : ℝ) * h ≤ P⁻¹ ^ 3 / 50 := by
        intro i hi
        have h2 : len i ≤ 2 * k := by have := (hlen i hi).2; omega
        have h3 : (len i : ℝ) ≤ 2 * k := by exact_mod_cast h2
        have h4 := mul_le_mul_of_nonneg_right h3 hh.le
        have h5 : P⁻¹ ^ 3 / 50 = 2 * δ := by rw [hδ]; ring
        linarith
      exact Or.inr ⟨hside i hi, hside j hj⟩
  · intro B hB
    obtain ⟨i, hi, j, hj, rfl⟩ := hmem B hB
    rw [hcard i hi j hj, sq, ← mul_assoc]
    exact Nat.mul_le_mul (hlenl i hi) (by have := hlenl j hj; omega)
  · intro B hB
    obtain ⟨i, hi, j, hj, rfl⟩ := hmem B hB
    have h1 : (k : ℝ) ≤ Real.sqrt ((blk (i, j)).card : ℝ) := by
      rw [hcard i hi j hj, Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
      exact_mod_cast Nat.mul_le_mul (hlen i hi).1 (hlen j hj).1
    have h2 := mul_le_mul_of_nonneg_left h1 hh.le
    have h3 : P⁻¹ ^ 3 = 100 * δ := by rw [hδ]; ring
    linarith
  · have h1 : 𝓑.card ≤ q * q := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, Finset.card_range]
    have hqk : (q : ℝ) * k ≤ l := by exact_mod_cast Nat.div_mul_le_self l k
    have h2 : (q : ℝ) * δ ≤ 8 * P := by
      have h3 := mul_le_mul_of_nonneg_left hklow.le (Nat.cast_nonneg (α := ℝ) q)
      have h4 := mul_le_mul_of_nonneg_left hqk hh.le
      linarith [hR.side_le, hR.R_le]
    have h3 : (q : ℝ) ≤ 800 * P ^ 4 := by
      have h4 := mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ 100 * P ^ 3 by positivity)
      have h5 : (q : ℝ) * δ * (100 * P ^ 3) = q := by
        rw [hδ, inv_pow]; field_simp
      rw [h5] at h4
      linarith
    calc (𝓑.card : ℝ) ≤ (q : ℝ) * q := by exact_mod_cast h1
      _ ≤ (800 * P ^ 4) * (800 * P ^ 4) := mul_le_mul h3 h3 (Nat.cast_nonneg _) (by positivity)
      _ = 640000 * P ^ 8 := by ring

/-- The direction of a block is a unit vector of sum zero, and the perturbation matrix
`A_B = -diag(e_B) / h` has norm at most `300 P³`, §69.2 [ss:limit:2], item 2. -/
theorem blockVec_spec {h R P : ℝ} (hR : GapRange h R P l) {𝓑 : Finset (Finset (Site l))}
    (hB : IsBlocks h P 𝓑) {B : Finset (Site l)} (hm : B ∈ 𝓑) :
    ∑ x, blockVec B x ^ 2 = 1 ∧ ∑ x, blockVec B x = 0 ∧
      ∀ x, |blockVec B x / h| ≤ 300 * P ^ 3 := by
  have hh := hR.h_pos
  have hP : 20 ≤ P := hR.R_ge.trans hR.R_le
  have hP0 : 0 < P := by linarith
  have hl0 : (0 : ℝ) < (l : ℝ) ^ 2 := by
    have : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
    positivity
  obtain ⟨z, a, b, ha, hb, -, hcard, -⟩ := hB.rect B hm
  have hn : (0 : ℝ) < B.card := by exact_mod_cast hcard ▸ Nat.mul_pos ha hb
  have hhalf : 2 * (B.card : ℝ) ≤ (l : ℝ) ^ 2 := by exact_mod_cast hB.half B hm
  set p : ℝ := B.card / (l : ℝ) ^ 2 with hp
  have hlp : (l : ℝ) ^ 2 * p = B.card := mul_div_cancel₀ _ hl0.ne'
  have hp0 : 0 ≤ p := by positivity
  have hp2 : p ≤ 1 / 2 := by
    rw [hp, div_le_iff₀ hl0]; linarith
  have hD : (0 : ℝ) < B.card * (1 - p) := mul_pos hn (by linarith)
  have hind : ∑ x : Site l, (if x ∈ B then (1 : ℝ) else 0) = B.card := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have huniv : ∀ c : ℝ, ∑ _x : Site l, c = (l : ℝ) ^ 2 * c := by
    intro c
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod, ZMod.card,
      Nat.cast_mul, sq]
  have hvec : ∀ x, blockVec B x =
      ((if x ∈ B then 1 else 0) - p) / Real.sqrt (B.card * (1 - p)) := fun x => by
    rw [blockVec, ← hp]
  refine ⟨?_, ?_, fun x => ?_⟩
  · have h1 : ∀ x : Site l, ((if x ∈ B then (1 : ℝ) else 0) - p) ^ 2 =
        (1 - 2 * p) * (if x ∈ B then 1 else 0) + p ^ 2 := fun x => by
      split_ifs <;> ring
    have h2 : ∑ x : Site l, ((if x ∈ B then (1 : ℝ) else 0) - p) ^ 2 = B.card * (1 - p) := by
      rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_add_distrib, ← Finset.mul_sum, hind,
        huniv]
      linear_combination p * hlp
    simp only [hvec, div_pow, Real.sq_sqrt hD.le]
    rw [← Finset.sum_div, h2, div_self hD.ne']
  · simp only [hvec]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, hind, huniv, hlp, sub_self, zero_div]
  · have hs : 0 < Real.sqrt B.card := Real.sqrt_pos.2 hn
    have h1 : |blockVec B x * Real.sqrt B.card| ≤ 1 := by
      rw [← sq_le_one_iff_abs_le_one, mul_pow, Real.sq_sqrt hn.le, hvec, div_pow,
        Real.sq_sqrt hD.le, div_mul_eq_mul_div, div_le_one hD, mul_comm (B.card : ℝ)]
      refine mul_le_mul_of_nonneg_right ?_ hn.le
      split_ifs <;> nlinarith
    rw [abs_mul, abs_of_pos hs] at h1
    have h2 : 1 ≤ 200 * (h * Real.sqrt B.card) * P ^ 3 := by
      have h3 := mul_le_mul_of_nonneg_right (hB.size B hm) (pow_nonneg hP0.le 3)
      rwa [← mul_pow, inv_mul_cancel₀ hP0.ne', one_pow] at h3
    have h3 : |blockVec B x| ≤ 200 * P ^ 3 * h := by
      refine le_of_mul_le_mul_right (h1.trans (h2.trans_eq ?_)) hs
      ring
    rw [abs_div, abs_of_pos hh, div_le_iff₀ hh]
    refine h3.trans (mul_le_mul_of_nonneg_right ?_ hh.le)
    linarith [pow_nonneg hP0.le 3]

/-- The mean minimizes the sum of the squared deviations, §69.2 [ss:limit:2], item 1. -/
private lemma blocks_var_le {α : Type*} (s : Finset α) (f : α → ℝ) (c : ℝ) :
    ∑ x ∈ s, (f x - (∑ y ∈ s, f y) / s.card) ^ 2 ≤ ∑ x ∈ s, (f x - c) ^ 2 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hn : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  set m : ℝ := (∑ y ∈ s, f y) / s.card with hm
  have h0 : ∑ x ∈ s, (f x - m) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hm, mul_div_cancel₀ _ hn, sub_self]
  have h1 : ∀ x, (f x - c) ^ 2 = (f x - m) ^ 2 + 2 * (m - c) * (f x - m) + (m - c) ^ 2 :=
    fun x => by ring
  rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, h0, mul_zero, add_zero]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The discrete Poincaré inequality on an interval of `a` points with the constant `a² / 4`,
§69.2 [ss:limit:2], item 1. -/
private lemma blocks_poincare_line (g : ℕ → ℝ) (a : ℕ) :
    ∑ i ∈ Finset.range a, (g i - (∑ k ∈ Finset.range a, g k) / a) ^ 2 ≤
      (a : ℝ) ^ 2 / 4 * ∑ t ∈ Finset.range (a - 1), (g (t + 1) - g t) ^ 2 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  set D := ∑ t ∈ Finset.range (a - 1), (g (t + 1) - g t) ^ 2 with hD
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set m : ℝ := (∑ k ∈ Finset.range a, g k) / a with hm
  have h0 : ∑ i ∈ Finset.range a, (g i - m) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hm,
      mul_div_cancel₀ _ ha0.ne', sub_self]
  set V := ∑ i ∈ Finset.range a, (g i - m) ^ 2 with hV
  have hpairs : ∑ i ∈ Finset.range a, ∑ j ∈ Finset.range a, (g i - g j) ^ 2 = 2 * a * V := by
    have h1 : ∀ i j, (g i - g j) ^ 2 =
        (g i - m) ^ 2 - 2 * (g i - m) * (g j - m) + (g j - m) ^ 2 := fun i j => by ring
    have h2 : ∀ i, ∑ j ∈ Finset.range a, (g i - g j) ^ 2 = a * (g i - m) ^ 2 + V := by
      intro i
      rw [Finset.sum_congr rfl fun j _ => h1 i j, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, h0, mul_zero, sub_zero, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
    rw [Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← hV]
    ring
  have hstep : ∀ i j, i ≤ j → j < a → (g j - g i) ^ 2 ≤ ((j : ℝ) - i) * D := by
    intro i j hij hj
    rw [← Finset.sum_Ico_sub g hij, ← Nat.cast_sub hij, ← Nat.card_Ico]
    refine sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) fun _ _ _ => sq_nonneg _
    rw [Finset.mem_Ico] at ht
    rw [Finset.mem_range]
    omega
  have hpair : ∀ i ∈ Finset.range a, ∀ j ∈ Finset.range a,
      (g i - g j) ^ 2 ≤ |(i : ℝ) - j| * D := by
    intro i hi j hj
    rw [Finset.mem_range] at hi hj
    rcases le_total i j with hij | hij
    · have h1 : (i : ℝ) ≤ j := by exact_mod_cast hij
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h1), sub_sq_comm]
      exact hstep i j hij hj
    · have h1 : (j : ℝ) ≤ i := by exact_mod_cast hij
      rw [abs_of_nonneg (sub_nonneg.2 h1)]
      exact hstep j i hij hi
  have hdist : ∀ i ∈ Finset.range a,
      ∑ j ∈ Finset.range a, |(i : ℝ) - j| ≤ (a : ℝ) ^ 2 / 2 := by
    intro i hi
    have hi' : (i : ℝ) + 1 ≤ a := by exact_mod_cast Finset.mem_range.1 hi
    have hrefl := Finset.sum_range_reflect (fun j : ℕ => |(i : ℝ) - j|) a
    have hterm : ∀ j ∈ Finset.range a,
        |(i : ℝ) - j| + |(i : ℝ) - ((a - 1 - j : ℕ) : ℝ)| ≤ a := by
      intro j hj
      have hj' : j + 1 ≤ a := Finset.mem_range.1 hj
      have hjr : (j : ℝ) + 1 ≤ a := by exact_mod_cast hj'
      have hc : ((a - 1 - j : ℕ) : ℝ) = a - 1 - j := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      rw [hc]
      rcases abs_cases ((i : ℝ) - j) with h1 | h1 <;>
        rcases abs_cases ((i : ℝ) - (a - 1 - j)) with h2 | h2 <;> linarith
    have h2 := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib, hrefl, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
    nlinarith
  have h1 : 2 * (a : ℝ) * V ≤ a * ((a : ℝ) ^ 2 / 2 * D) := by
    rw [← hpairs]
    have h2 : ∀ i ∈ Finset.range a,
        ∑ j ∈ Finset.range a, (g i - g j) ^ 2 ≤ (a : ℝ) ^ 2 / 2 * D := by
      intro i hi
      refine (Finset.sum_le_sum (hpair i hi)).trans ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hdist i hi) hD0
    refine (Finset.sum_le_sum h2).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < 2 * a by positivity)
  refine h1.trans_eq ?_
  ring

/-- The discrete Poincaré inequality on a rectangle of `a × b` points with the constant
`(side)² / 4` for each axis, §69.2 [ss:limit:2], item 1. -/
private lemma blocks_poincare_rect (G : ℕ → ℕ → ℝ) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b,
        (G i j - (∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, G i j) / (a * b)) ^ 2 ≤
      (a : ℝ) ^ 2 / 4 * (∑ j ∈ Finset.range b, ∑ t ∈ Finset.range (a - 1),
          (G (t + 1) j - G t j) ^ 2) +
        (b : ℝ) ^ 2 / 4 * ∑ i ∈ Finset.range a, ∑ t ∈ Finset.range (b - 1),
          (G i (t + 1) - G i t) ^ 2 := by
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  set r : ℕ → ℝ := fun i => (∑ j ∈ Finset.range b, G i j) / b with hr
  set M : ℝ := (∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, G i j) / (a * b) with hM
  have hsum : ∀ i, ∑ j ∈ Finset.range b, G i j = b * r i := fun i => by
    rw [hr]; field_simp
  have hMr : (∑ i ∈ Finset.range a, r i) / a = M := by
    rw [hM, Finset.sum_congr rfl fun i _ => hsum i, ← Finset.mul_sum]
    field_simp
  have hsplit : ∀ i, ∑ j ∈ Finset.range b, (G i j - M) ^ 2 =
      (∑ j ∈ Finset.range b, (G i j - r i) ^ 2) + b * (r i - M) ^ 2 := by
    intro i
    have h0 : ∑ j ∈ Finset.range b, (G i j - r i) = 0 := by
      rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        sub_self]
    have h1 : ∀ j, (G i j - M) ^ 2 =
        (G i j - r i) ^ 2 + 2 * (r i - M) * (G i j - r i) + (r i - M) ^ 2 := fun j => by ring
    rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, h0, mul_zero, add_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hrows : ∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, (G i j - r i) ^ 2 ≤
      (b : ℝ) ^ 2 / 4 * ∑ i ∈ Finset.range a, ∑ t ∈ Finset.range (b - 1),
        (G i (t + 1) - G i t) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => blocks_poincare_line (G i) b
  have hincr : ∀ t, b * (r (t + 1) - r t) ^ 2 ≤
      ∑ j ∈ Finset.range b, (G (t + 1) j - G t j) ^ 2 := by
    intro t
    have h1 : b * (r (t + 1) - r t) = ∑ j ∈ Finset.range b, (G (t + 1) j - G t j) := by
      rw [Finset.sum_sub_distrib, hsum, hsum, mul_sub]
    have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.range b)
      (f := fun j => G (t + 1) j - G t j)
    rw [← h1, Finset.card_range] at h2
    refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) h2) hb0
    ring
  have hcols : (b : ℝ) * ∑ i ∈ Finset.range a, (r i - M) ^ 2 ≤
      (a : ℝ) ^ 2 / 4 * ∑ j ∈ Finset.range b, ∑ t ∈ Finset.range (a - 1),
        (G (t + 1) j - G t j) ^ 2 := by
    have h1 := blocks_poincare_line r a
    rw [hMr] at h1
    refine (mul_le_mul_of_nonneg_left h1 hb0.le).trans ?_
    rw [mul_left_comm, Finset.mul_sum, Finset.sum_comm (s := Finset.range b)]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => hincr t) (by positivity)
  rw [Finset.sum_congr rfl fun i _ => hsplit i, Finset.sum_add_distrib, ← Finset.mul_sum,
    add_comm ((a : ℝ) ^ 2 / 4 * _)]
  exact add_le_add hrows hcols

omit [NeZero l] in
/-- The discrete Poincaré inequality on a rectangle of sites with scaled sides at most `δ`, in
terms of the bonds inside it, §69.2 [ss:limit:2], item 1. -/
private lemma blocks_poincare_sites {h δ : ℝ} (hh : 0 < h) (z : Site l) {a b : ℕ} (ha : 1 ≤ a)
    (hb : 1 ≤ b) (hcard : (siteRect z a b).card = a * b) (haδ : a * h ≤ δ) (hbδ : b * h ≤ δ)
    (v : Site l → ℝ) :
    blockVar (siteRect z a b) v ≤ δ ^ 2 / 4 * edgeSum h (siteRect z a b) v := by
  set φ : ℕ × ℕ → Site l := fun p => (z.1 + (p.1 : ZMod l), z.2 + (p.2 : ZMod l)) with hφ
  have hB : siteRect z a b = (Finset.range a ×ˢ Finset.range b).image φ := by rw [siteRect]
  have hinj : Set.InjOn φ ↑(Finset.range a ×ˢ Finset.range b) := by
    refine Finset.card_image_iff.1 ?_
    rw [← hB, hcard, Finset.card_product, Finset.card_range, Finset.card_range]
  have hsum : ∀ f : Site l → ℝ, ∑ x ∈ siteRect z a b, f x =
      ∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, f (φ (i, j)) := fun f => by
    rw [hB, Finset.sum_image hinj, Finset.sum_product]
  have hmem : ∀ i < a, ∀ j < b, φ (i, j) ∈ siteRect z a b := fun i hi j hj => by
    rw [hB]
    exact Finset.mem_image_of_mem _
      (Finset.mem_product.2 ⟨Finset.mem_range.2 hi, Finset.mem_range.2 hj⟩)
  have hright : ∀ i j : ℕ, φ (i, j) + (1, 0) = φ (i + 1, j) := fun i j => by
    simp only [hφ, Prod.mk_add_mk, add_zero, Nat.cast_add, Nat.cast_one, add_assoc]
  have hup : ∀ i j : ℕ, φ (i, j) + (0, 1) = φ (i, j + 1) := fun i j => by
    simp only [hφ, Prod.mk_add_mk, add_zero, Nat.cast_add, Nat.cast_one, add_assoc]
  set G : ℕ → ℕ → ℝ := fun i j => v (φ (i, j)) with hG
  set E₁ := ∑ j ∈ Finset.range b, ∑ t ∈ Finset.range (a - 1), (G (t + 1) j - G t j) ^ 2 with hE₁
  set E₂ := ∑ i ∈ Finset.range a, ∑ t ∈ Finset.range (b - 1), (G i (t + 1) - G i t) ^ 2 with hE₂
  set f₁ : Site l → ℝ := fun x =>
    if x + (1, 0) ∈ siteRect z a b then (v (x + (1, 0)) - v x) ^ 2 else 0 with hf₁
  set f₂ : Site l → ℝ := fun x =>
    if x + (0, 1) ∈ siteRect z a b then (v (x + (0, 1)) - v x) ^ 2 else 0 with hf₂
  have hf₁0 : ∀ x, 0 ≤ f₁ x := fun x => by
    simp only [hf₁]; split_ifs <;> positivity
  have hf₂0 : ∀ x, 0 ≤ f₂ x := fun x => by
    simp only [hf₂]; split_ifs <;> positivity
  have h1 : E₁ ≤ ∑ x ∈ siteRect z a b, f₁ x := by
    rw [hsum, hE₁, Finset.sum_comm]
    have h2 : ∀ t ∈ Finset.range (a - 1), ∑ j ∈ Finset.range b, (G (t + 1) j - G t j) ^ 2 =
        ∑ j ∈ Finset.range b, f₁ (φ (t, j)) := by
      intro t ht
      rw [Finset.mem_range] at ht
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [hf₁, hright, hmem (t + 1) (by omega) j (Finset.mem_range.1 hj), ite_true, hG]
    rw [Finset.sum_congr rfl h2]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le _ _))
      fun _ _ _ => Finset.sum_nonneg fun _ _ => hf₁0 _
  have h2 : E₂ ≤ ∑ x ∈ siteRect z a b, f₂ x := by
    rw [hsum, hE₂]
    refine Finset.sum_le_sum fun i hi => ?_
    have h3 : ∀ t ∈ Finset.range (b - 1), (G i (t + 1) - G i t) ^ 2 = f₂ (φ (i, t)) := by
      intro t ht
      rw [Finset.mem_range] at ht
      simp only [hf₂, hup, hmem i (Finset.mem_range.1 hi) (t + 1) (by omega), ite_true, hG]
    rw [Finset.sum_congr rfl h3]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le _ _))
      fun _ _ _ => hf₂0 _
  have hedge : edgeSum h (siteRect z a b) v =
      ((∑ x ∈ siteRect z a b, f₁ x) + ∑ x ∈ siteRect z a b, f₂ x) / h ^ 2 := by
    rw [edgeSum, Finset.sum_add_distrib, div_eq_inv_mul]
  have hvar : blockVar (siteRect z a b) v ≤ (a : ℝ) ^ 2 / 4 * E₁ + (b : ℝ) ^ 2 / 4 * E₂ := by
    have h3 := blocks_poincare_rect G ha hb
    rw [blockVar, hsum, hsum v, hcard, Nat.cast_mul]
    exact h3
  have hside : ∀ n : ℕ, (n : ℝ) * h ≤ δ → (n : ℝ) ^ 2 / 4 ≤ (δ / h) ^ 2 / 4 := by
    intro n hn
    have h3 : (n : ℝ) ≤ δ / h := (le_div_iff₀ hh).2 hn
    have h4 := pow_le_pow_left₀ (Nat.cast_nonneg n) h3 2
    linarith
  have hE₁0 : 0 ≤ E₁ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hE₂0 : 0 ≤ E₂ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc blockVar (siteRect z a b) v ≤ (a : ℝ) ^ 2 / 4 * E₁ + (b : ℝ) ^ 2 / 4 * E₂ := hvar
    _ ≤ (δ / h) ^ 2 / 4 * E₁ + (δ / h) ^ 2 / 4 * E₂ :=
        add_le_add (mul_le_mul_of_nonneg_right (hside a haδ) hE₁0)
          (mul_le_mul_of_nonneg_right (hside b hbδ) hE₂0)
    _ = (δ / h) ^ 2 / 4 * (E₁ + E₂) := by ring
    _ ≤ (δ / h) ^ 2 / 4 * ((∑ x ∈ siteRect z a b, f₁ x) + ∑ x ∈ siteRect z a b, f₂ x) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
    _ = δ ^ 2 / 4 * edgeSum h (siteRect z a b) v := by rw [hedge]; ring

/-- The discrete Poincaré inequality on a block for a product `w v` with `w² ≤ P` and oscillation of
`w` at most `ω`, §69.2 [ss:limit:2], item 1. For a single site both sides may be zero. -/
theorem blockVar_mul_le {h R P : ℝ} (hR : GapRange h R P l) {𝓑 : Finset (Finset (Site l))}
    (hB : IsBlocks h P 𝓑) {B : Finset (Site l)} (hm : B ∈ 𝓑) (w v : Site l → ℝ) {ω : ℝ}
    (hw : ∀ x ∈ B, w x ^ 2 ≤ P) (ho : ∀ x ∈ B, ∀ y ∈ B, |w x - w y| ≤ ω) :
    blockVar B (fun x => w x * v x) ≤
      P * (P⁻¹ ^ 3 / 50) ^ 2 * edgeSum h B v + 2 * ω ^ 2 * ∑ x ∈ B, v x ^ 2 := by
  have hh := hR.h_pos
  have hP : 20 ≤ P := hR.R_ge.trans hR.R_le
  have hP0 : 0 < P := by linarith
  have hedge : 0 ≤ edgeSum h B v := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => add_nonneg ?_ ?_) <;>
      split_ifs <;> positivity
  have hmain : 0 ≤ P * (P⁻¹ ^ 3 / 50) ^ 2 * edgeSum h B v :=
    mul_nonneg (mul_nonneg hP0.le (sq_nonneg _)) hedge
  have hosc : 0 ≤ 2 * ω ^ 2 * ∑ x ∈ B, v x ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  obtain ⟨z, a, b, ha, hb, hrect, hcard, hsize⟩ := hB.rect B hm
  rcases hsize with ⟨ha1, hb1⟩ | ⟨haδ, hbδ⟩
  · obtain ⟨y, hy⟩ := Finset.card_eq_one.1 (show B.card = 1 by rw [hcard, ha1, hb1])
    have h0 : blockVar B (fun x => w x * v x) = 0 := by
      rw [hy, blockVar]
      simp
    rw [h0]
    exact add_nonneg hmain hosc
  have hPoin : blockVar B v ≤ (P⁻¹ ^ 3 / 50) ^ 2 / 4 * edgeSum h B v := by
    rw [hrect]
    exact blocks_poincare_sites hh z ha hb (hrect ▸ hcard) haδ hbδ v
  obtain ⟨y, hy⟩ := Finset.card_pos.1 (hcard ▸ Nat.mul_pos ha hb : 0 < B.card)
  set m : ℝ := (∑ x ∈ B, v x) / B.card with hmean
  have hpt : ∀ x ∈ B, (w x * v x - w y * m) ^ 2 ≤
      2 * P * (v x - m) ^ 2 + 2 * ω ^ 2 * v x ^ 2 := by
    intro x hx
    have h1 : (w x - w y) ^ 2 ≤ ω ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (ho x hx y hy) 2
      rwa [sq_abs] at this
    have h2 := mul_le_mul_of_nonneg_right (hw y hy) (sq_nonneg (v x - m))
    have h3 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (v x))
    have h4 : w x * v x - w y * m = w y * (v x - m) + (w x - w y) * v x := by ring
    rw [h4]
    refine (add_sq_le (a := w y * (v x - m)) (b := (w x - w y) * v x)).trans ?_
    rw [mul_pow, mul_pow]
    linarith
  have h1 : blockVar B (fun x => w x * v x) ≤
      2 * P * blockVar B v + 2 * ω ^ 2 * ∑ x ∈ B, v x ^ 2 := by
    refine (blocks_var_le B (fun x => w x * v x) (w y * m)).trans ((Finset.sum_le_sum hpt).trans
      (le_of_eq ?_))
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, blockVar, ← hmean]
  have h2 := mul_le_mul_of_nonneg_left hPoin (show (0 : ℝ) ≤ 2 * P by positivity)
  linarith

/-- The oscillation of `p` on a block from that of the pieces `θ_c p` of a quadratic partition of
unity, §69.2 [ss:limit:2], item 1. -/
theorem blockVar_glue {ι : Type*} (N : Finset ι) (θ : ι → Site l → ℝ) (B : Finset (Site l)) {η : ℝ}
    (h1 : ∀ x ∈ B, ∑ c ∈ N, θ c x ^ 2 = 1)
    (h2 : ∀ x ∈ B, ∀ y ∈ B, ∑ c ∈ N, (θ c x - θ c y) ^ 2 ≤ η ^ 2) (p : Site l → ℝ) :
    blockVar B p ≤
      2 * (∑ c ∈ N, blockVar B (fun x => θ c x * p x)) + 2 * η ^ 2 * ∑ x ∈ B, p x ^ 2 := by
  rcases B.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · simp [blockVar]
  set m : ι → ℝ := fun c => (∑ x ∈ B, θ c x * p x) / B.card with hm
  set k : ℝ := ∑ c ∈ N, θ c y * m c with hk
  have hpt : ∀ x ∈ B, (p x - k) ^ 2 ≤
      2 * (∑ c ∈ N, (θ c x * p x - m c) ^ 2) + 2 * η ^ 2 * p x ^ 2 := by
    intro x hx
    have hdec : p x - k = (∑ c ∈ N, θ c y * (θ c x * p x - m c)) +
        (∑ c ∈ N, θ c y * (θ c y - θ c x)) * p x := by
      have e : ∀ c, θ c y * (θ c x * p x - m c) + θ c y * (θ c y - θ c x) * p x =
          θ c y ^ 2 * p x - θ c y * m c := fun c => by ring
      rw [Finset.sum_mul, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun c _ => e c,
        Finset.sum_sub_distrib, ← Finset.sum_mul, h1 y hy, one_mul, ← hk]
    have hA : (∑ c ∈ N, θ c y * (θ c x * p x - m c)) ^ 2 ≤
        ∑ c ∈ N, (θ c x * p x - m c) ^ 2 := by
      refine (Finset.sum_mul_sq_le_sq_mul_sq N _ _).trans ?_
      rw [h1 y hy, one_mul]
    have hC : (∑ c ∈ N, θ c y * (θ c y - θ c x)) ^ 2 ≤ η ^ 2 := by
      refine (Finset.sum_mul_sq_le_sq_mul_sq N _ _).trans ?_
      rw [h1 y hy, one_mul]
      exact h2 y hy x hx
    have hC' := mul_le_mul_of_nonneg_right hC (sq_nonneg (p x))
    rw [← mul_pow] at hC'
    rw [hdec]
    refine (add_sq_le (a := ∑ c ∈ N, θ c y * (θ c x * p x - m c))
      (b := (∑ c ∈ N, θ c y * (θ c y - θ c x)) * p x)).trans ?_
    linarith
  refine (blocks_var_le B p k).trans ((Finset.sum_le_sum hpt).trans (le_of_eq ?_))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
  simp only [blockVar, hm]

end AndersonEdge
