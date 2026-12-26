module

public import AndersonEdge.Lower.CellMean

/-!
# The masses on the anchor cells (§35.4)

The local second norm (35.3) [eq:I3] of the outstanding diagonal, and the masses `b_J = ∑_{z ∈
J}|d_z|` of the anchor cells. All statements are for nonnegative masses, so they cover both signs,
partial restorations and every subcollection of the marked tiles.
-/

@[expose] public section

open Anderson2D (torusDist)
open AndersonEdge.Packet

noncomputable section

namespace AndersonEdge.Lower

variable {N : ℕ} [NeZero N]

/-- (35.3) [eq:I3] on scaled unit balls: `∑_{|z−x| ≤ 1/h}|d_z|² ≤ (hK)²` for every `x`. -/
def LocalSq (h K : ℝ) (d : Site N → ℝ) : Prop :=
  ∀ x : Site N, ∑ z with h * (torusDist z x : ℝ) ≤ 1, d z ^ 2 ≤ (h * K) ^ 2

/-- A finite family of disjoint rectangles with sides of at most `n` sites, of ratio at most `8`;
the marked cells of (35.4) [eq:I4]. -/
structure CellFamily {ι : Type*} (J : Finset ι) (corner : ι → Site N) (s₁ s₂ : ι → ℕ) (n : ℕ) :
    Prop where
  /-- The first side. -/
  side_fst : ∀ j ∈ J, 1 ≤ s₁ j ∧ s₁ j ≤ n
  /-- The second side. -/
  side_snd : ∀ j ∈ J, 1 ≤ s₂ j ∧ s₂ j ≤ n
  /-- The cells fit in the torus. -/
  fit : n ≤ N
  /-- The ratio of the sides. -/
  ratio : ∀ j ∈ J, s₁ j ≤ 8 * s₂ j ∧ s₂ j ≤ 8 * s₁ j
  /-- The cells are disjoint. -/
  disjoint : (J : Set ι).PairwiseDisjoint fun j => latBox (corner j) (s₁ j) (s₂ j)

open Classical in
/-- The density `b = b_J/|J|` on the cells and zero elsewhere, §35.4. -/
def cellDensity {ι : Type*} (J : Finset ι) (corner : ι → Site N) (s₁ s₂ : ι → ℕ) (b : ι → ℝ)
    (x : Site N) : ℝ :=
  ∑ j ∈ J, if x ∈ latBox (corner j) (s₁ j) (s₂ j) then b j / ((s₁ j : ℝ) * s₂ j) else 0

/-- The cyclic distance is the size of the least representative of the difference. -/
private lemma cellMass_cyclic (a b : ZMod N) :
    Anderson2D.cyclicDist a b = (a - b).valMinAbs.natAbs := by
  have h : (b - a).val = if a - b = 0 then 0 else N - (a - b).val := by
    rw [← ZMod.neg_val, neg_sub]
  rw [ZMod.valMinAbs_natAbs_eq_min, Anderson2D.cyclicDist, h]
  by_cases h0 : a - b = 0
  · simp [h0]
  · rw [ite_eq_right h0]

/-- Two residues at distance at most `r` differ by an integer of size at most `r`. -/
private lemma cellMass_offset {a b : ZMod N} {r : ℕ} (h : Anderson2D.cyclicDist a b ≤ r) :
    ∃ t : ℤ, t.natAbs ≤ r ∧ a = b + (t : ZMod N) :=
  ⟨(a - b).valMinAbs, cellMass_cyclic a b ▸ h, by rw [ZMod.coe_valMinAbs]; ring⟩

/-- A step by the integer `t` has cyclic distance at most `|t|`. -/
private lemma cellMass_cyclic_le (b : ZMod N) (t : ℤ) :
    Anderson2D.cyclicDist (b + (t : ZMod N)) b ≤ t.natAbs := by
  rw [cellMass_cyclic, add_sub_cancel_left]
  exact ZMod.natAbs_min_of_le_div_two N _ t (by rw [ZMod.coe_valMinAbs])
    (ZMod.natAbs_valMinAbs_le _)

omit [NeZero N] in
/-- The sites of a rectangle. -/
private lemma cellMass_mem (a w : Site N) (m₁ m₂ : ℕ) :
    w ∈ latBox a m₁ m₂ ↔
      ∃ i k : ℕ, i < m₁ ∧ k < m₂ ∧ w.1 = a.1 + (i : ZMod N) ∧ w.2 = a.2 + (k : ZMod N) := by
  unfold latBox
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨i, k⟩, h, rfl⟩
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at h
    exact ⟨i, k, h.1, h.2, rfl, rfl⟩
  · rintro ⟨i, k, hi, hk, h1, h2⟩
    exact ⟨(i, k), by simp [hi, hk], (Prod.ext h1 h2).symm⟩

omit [NeZero N] in
/-- A rectangle has at most `m₁ m₂` sites. -/
private lemma cellMass_card_le (a : Site N) (m₁ m₂ : ℕ) : (latBox a m₁ m₂).card ≤ m₁ * m₂ := by
  unfold latBox
  exact Finset.card_image_le.trans (by simp)

omit [NeZero N] in
/-- A rectangle with sides at most `N` has `m₁ m₂` sites. -/
private lemma cellMass_card (a : Site N) {m₁ m₂ : ℕ} (h₁N : m₁ ≤ N) (h₂N : m₂ ≤ N) :
    (latBox a m₁ m₂).card = m₁ * m₂ := by
  unfold latBox
  rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, Finset.card_range]
  intro p hp q hq h
  simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hp hq
  simp only [Prod.mk.injEq, add_right_inj] at h
  obtain ⟨e1, e2⟩ := h
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at e1 e2
  exact Prod.ext e1 e2

/-- A residue within `2R` of `x` is within `R` of one of `x - R`, `x`, `x + R`. -/
private lemma cellMass_three (x : ZMod N) (t : ℤ) (R : ℕ) (ht : t.natAbs ≤ 2 * R) :
    ∃ α ∈ ({-1, 0, 1} : Finset ℤ),
      Anderson2D.cyclicDist (x + (t : ZMod N)) (x + ((α * R : ℤ) : ZMod N)) ≤ R := by
  have key : ∀ α : ℤ, (t - α * R).natAbs ≤ R →
      Anderson2D.cyclicDist (x + (t : ZMod N)) (x + ((α * R : ℤ) : ZMod N)) ≤ R := by
    intro α hα
    have e : x + (t : ZMod N) = x + ((α * R : ℤ) : ZMod N) + ((t - α * R : ℤ) : ZMod N) := by
      push_cast; ring
    rw [e]
    exact (cellMass_cyclic_le _ _).trans hα
  by_cases h1 : t < -(R : ℤ)
  · exact ⟨-1, by decide, key _ (by omega)⟩
  by_cases h2 : (R : ℤ) < t
  · exact ⟨1, by decide, key _ (by omega)⟩
  exact ⟨0, by decide, key _ (by omega)⟩

/-- A sum of a nonnegative function is at most the sum over the sets of a cover of its support. -/
private lemma cellMass_sum_cover {α β : Type*} (S : Finset α) (C : Finset β)
    (B : β → Finset α) (f : α → ℝ) (hf : ∀ z, 0 ≤ f z)
    (hcov : ∀ z ∈ S, f z ≠ 0 → ∃ c ∈ C, z ∈ B c) :
    ∑ z ∈ S, f z ≤ ∑ c ∈ C, ∑ z ∈ B c, f z := by
  classical
  have h1 : ∀ z ∈ S, f z ≤ ∑ c ∈ C, if z ∈ B c then f z else 0 := by
    intro z hz
    have hnn : ∀ c ∈ C, 0 ≤ if z ∈ B c then f z else 0 := fun c _ => by
      split_ifs
      exacts [hf z, le_rfl]
    by_cases h : f z = 0
    · rw [h]
      exact Finset.sum_nonneg fun c _ => by split_ifs <;> exact le_rfl
    · obtain ⟨c, hc, hzc⟩ := hcov z hz h
      refine le_trans ?_ (Finset.single_le_sum hnn hc)
      rw [ite_eq_left hzc]
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [Finset.sum_ite_mem]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun z _ _ => hf z

/-- The mass of a cell, §35.4: `b_J ≤ (#J)^{1/2}‖d‖_{2,J} ≤ δK` with `δ = hn`. -/
theorem cellMass_le {h K : ℝ} (hh : 0 < h) (hK : 0 ≤ K) {d : Site N → ℝ} (hd : LocalSq h K d)
    (a : Site N) {m₁ m₂ n : ℕ} (h₁ : m₁ ≤ n) (h₂ : m₂ ≤ n) (hn : h * n ≤ 1) (hnN : n ≤ N) :
    ∑ x ∈ latBox a m₁ m₂, |d x| ≤ h * n * K := by
  have hsub : latBox a m₁ m₂ ⊆ Finset.univ.filter fun z => h * (torusDist z a : ℝ) ≤ 1 := by
    intro z hz
    obtain ⟨i, k, hi, hk, hz1, hz2⟩ := (cellMass_mem _ _ _ _).1 hz
    have e1 : Anderson2D.cyclicDist z.1 a.1 ≤ n := by
      have := cellMass_cyclic_le a.1 (i : ℤ)
      rw [Int.cast_natCast, ← hz1, Int.natAbs_natCast] at this
      omega
    have e2 : Anderson2D.cyclicDist z.2 a.2 ≤ n := by
      have := cellMass_cyclic_le a.2 (k : ℤ)
      rw [Int.cast_natCast, ← hz2, Int.natAbs_natCast] at this
      omega
    have e : torusDist z a ≤ n := max_le e1 e2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast e) hh.le).trans hn
  have hsq : ∑ x ∈ latBox a m₁ m₂, |d x| ^ 2 ≤ (h * K) ^ 2 := by
    simp only [sq_abs]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _).trans (hd a)
  have hcard : ((latBox a m₁ m₂).card : ℝ) ≤ (n : ℝ) ^ 2 := by
    have := (cellMass_card_le a m₁ m₂).trans (Nat.mul_le_mul h₁ h₂)
    rw [sq]
    exact_mod_cast this
  refine (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)).1 ?_
  calc (∑ x ∈ latBox a m₁ m₂, |d x|) ^ 2
      ≤ ((latBox a m₁ m₂).card : ℝ) * ∑ x ∈ latBox a m₁ m₂, |d x| ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ ≤ (n : ℝ) ^ 2 * (h * K) ^ 2 :=
        mul_le_mul hcard hsq (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
    _ = (h * n * K) ^ 2 := by ring

/-- The density of the masses of `d` satisfies the bound of `d`, up to a constant factor: it is the
average of `|d|` over the cells, §35.4. -/
theorem cellDensity_localSq {ι : Type*} {J : Finset ι} {corner : ι → Site N} {s₁ s₂ : ι → ℕ} {n : ℕ}
    (hJ : CellFamily J corner s₁ s₂ n) {h K : ℝ} (hh : 0 < h) (hn : h * n ≤ 1)
    {d : Site N → ℝ} (hd : LocalSq h K d) {b : ι → ℝ} (hb : ∀ j ∈ J, 0 ≤ b j)
    (hbd : ∀ j ∈ J, b j ≤ ∑ x ∈ latBox (corner j) (s₁ j) (s₂ j), |d x|) :
    LocalSq h (5 * K) (cellDensity J corner s₁ s₂ b) := by
  classical
  intro x
  set R := ⌊1 / h⌋₊ with hRdef
  have hnR : n ≤ R := Nat.le_floor ((le_div_iff₀' hh).2 hn)
  have hRh : h * (R : ℝ) ≤ 1 :=
    (le_div_iff₀' hh).1 (Nat.floor_le (one_div_pos.2 hh).le)
  have hball : ∀ z : Site N, h * (torusDist z x : ℝ) ≤ 1 → torusDist z x ≤ R := fun z hz =>
    Nat.le_floor ((le_div_iff₀' hh).2 hz)
  set T := J.filter fun j => ∃ z ∈ latBox (corner j) (s₁ j) (s₂ j), h * (torusDist z x : ℝ) ≤ 1
    with hT
  have hval : ∀ j ∈ J, ∀ z ∈ latBox (corner j) (s₁ j) (s₂ j),
      cellDensity J corner s₁ s₂ b z = b j / ((s₁ j : ℝ) * s₂ j) := by
    intro j hj z hz
    unfold cellDensity
    rw [Finset.sum_eq_single j]
    · rw [ite_eq_left hz]
    · intro i hi hij
      rw [ite_eq_right]
      exact fun hzi => Finset.disjoint_left.1 (hJ.disjoint hi hj hij) hzi hz
    · exact fun hj' => absurd hj hj'
  have hsupp : ∀ z, cellDensity J corner s₁ s₂ b z ≠ 0 →
      ∃ j ∈ J, z ∈ latBox (corner j) (s₁ j) (s₂ j) := by
    intro z hz
    by_contra hc
    push Not at hc
    unfold cellDensity at hz
    exact hz (Finset.sum_eq_zero fun j hj => ite_eq_right (hc j hj))
  have hcell : ∀ j ∈ J, ∑ z ∈ latBox (corner j) (s₁ j) (s₂ j),
      cellDensity J corner s₁ s₂ b z ^ 2 ≤
        ∑ z ∈ latBox (corner j) (s₁ j) (s₂ j), d z ^ 2 := by
    intro j hj
    have hs1 := hJ.side_fst j hj
    have hs2 := hJ.side_snd j hj
    have hcard : (latBox (corner j) (s₁ j) (s₂ j)).card = s₁ j * s₂ j :=
      cellMass_card _ (hs1.2.trans hJ.fit) (hs2.2.trans hJ.fit)
    have hm : 0 < (s₁ j : ℝ) * s₂ j := by
      have h1 : (0 : ℝ) < s₁ j := by exact_mod_cast hs1.1
      have h2 : (0 : ℝ) < s₂ j := by exact_mod_cast hs2.1
      positivity
    have hcs : b j ^ 2 ≤ ((s₁ j : ℝ) * s₂ j) *
        ∑ z ∈ latBox (corner j) (s₁ j) (s₂ j), d z ^ 2 := by
      have h1 := sq_sum_le_card_mul_sum_sq (s := latBox (corner j) (s₁ j) (s₂ j))
        (f := fun z => |d z|)
      simp only [sq_abs, hcard, Nat.cast_mul] at h1
      exact (pow_le_pow_left₀ (hb j hj) (hbd j hj) 2).trans h1
    rw [Finset.sum_congr rfl fun z hz => by rw [hval j hj z hz], Finset.sum_const, hcard,
      nsmul_eq_mul, Nat.cast_mul]
    have e : ((s₁ j : ℝ) * s₂ j) * (b j / ((s₁ j : ℝ) * s₂ j)) ^ 2 =
        b j ^ 2 / ((s₁ j : ℝ) * s₂ j) := by
      field_simp
    rw [e, div_le_iff₀' hm]
    exact hcs
  set I : Finset ℤ := {-1, 0, 1} with hI
  set c : ℤ × ℤ → Site N := fun α =>
    (x.1 + ((α.1 * R : ℤ) : ZMod N), x.2 + ((α.2 * R : ℤ) : ZMod N)) with hc
  have hcover : ∑ z ∈ T.biUnion (fun j => latBox (corner j) (s₁ j) (s₂ j)), d z ^ 2 ≤
      ∑ α ∈ I ×ˢ I, ∑ z with h * (torusDist z (c α) : ℝ) ≤ 1, d z ^ 2 := by
    refine cellMass_sum_cover _ _ _ _ (fun z => sq_nonneg _) fun w hw _ => ?_
    obtain ⟨j, hj, hwj⟩ := Finset.mem_biUnion.1 hw
    obtain ⟨hjJ, z, hz, hzx⟩ := Finset.mem_filter.1 hj
    obtain ⟨i, k, hi, hk, hz1, hz2⟩ := (cellMass_mem _ _ _ _).1 hz
    obtain ⟨i', k', hi', hk', hw1, hw2⟩ := (cellMass_mem _ _ _ _).1 hwj
    have hs1 := (hJ.side_fst j hjJ).2
    have hs2 := (hJ.side_snd j hjJ).2
    have hdist := hball z hzx
    obtain ⟨t₁, ht₁, e₁⟩ := cellMass_offset ((le_max_left _ _).trans hdist)
    obtain ⟨t₂, ht₂, e₂⟩ := cellMass_offset ((le_max_right _ _).trans hdist)
    have f1 : w.1 = x.1 + ((t₁ + i' - i : ℤ) : ZMod N) := by
      have h0 : (corner j).1 = x.1 + (t₁ : ZMod N) - (i : ZMod N) := by
        rw [← e₁, hz1]; ring
      rw [hw1, h0]; push_cast; ring
    have f2 : w.2 = x.2 + ((t₂ + k' - k : ℤ) : ZMod N) := by
      have h0 : (corner j).2 = x.2 + (t₂ : ZMod N) - (k : ZMod N) := by
        rw [← e₂, hz2]; ring
      rw [hw2, h0]; push_cast; ring
    obtain ⟨α, hα, g1⟩ := cellMass_three x.1 (t₁ + i' - i) R (by omega)
    obtain ⟨β, hβ, g2⟩ := cellMass_three x.2 (t₂ + k' - k) R (by omega)
    rw [← f1] at g1
    rw [← f2] at g2
    have g : torusDist w (c (α, β)) ≤ R := max_le g1 g2
    refine ⟨(α, β), Finset.mem_product.2 ⟨hα, hβ⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast g) hh.le).trans hRh
  have h9 : (I ×ˢ I).card = 9 := by rw [hI]; decide
  calc ∑ z with h * (torusDist z x : ℝ) ≤ 1, cellDensity J corner s₁ s₂ b z ^ 2
      ≤ ∑ j ∈ T, ∑ z ∈ latBox (corner j) (s₁ j) (s₂ j),
          cellDensity J corner s₁ s₂ b z ^ 2 := by
        refine cellMass_sum_cover _ _ _ _ (fun z => sq_nonneg _) fun z hz hne => ?_
        obtain ⟨j, hj, hzj⟩ := hsupp z fun h0 => hne (by rw [h0]; ring)
        exact ⟨j, Finset.mem_filter.2 ⟨hj, z, hzj, (Finset.mem_filter.1 hz).2⟩, hzj⟩
    _ ≤ ∑ j ∈ T, ∑ z ∈ latBox (corner j) (s₁ j) (s₂ j), d z ^ 2 :=
        Finset.sum_le_sum fun j hj => hcell j (Finset.mem_filter.1 hj).1
    _ = ∑ z ∈ T.biUnion (fun j => latBox (corner j) (s₁ j) (s₂ j)), d z ^ 2 :=
        (Finset.sum_biUnion (hJ.disjoint.subset
          (Finset.coe_subset.2 (Finset.filter_subset _ _)))).symm
    _ ≤ ∑ α ∈ I ×ˢ I, ∑ z with h * (torusDist z (c α) : ℝ) ≤ 1, d z ^ 2 := hcover
    _ ≤ ∑ _α ∈ I ×ˢ I, (h * K) ^ 2 := Finset.sum_le_sum fun α _ => hd (c α)
    _ = 9 * (h * K) ^ 2 := by rw [Finset.sum_const, h9, nsmul_eq_mul, Nat.cast_ofNat]
    _ ≤ (h * (5 * K)) ^ 2 := by nlinarith [sq_nonneg (h * K)]

/-- `∑_J b_J|v̄_J|² ≤ ∫ b|v|²dμ`, §35.4. -/
theorem cellMean_sum_le {ι : Type*} {J : Finset ι} {corner : ι → Site N} {s₁ s₂ : ι → ℕ} {n : ℕ}
    (hJ : CellFamily J corner s₁ s₂ n) {b : ι → ℝ} (hb : ∀ j ∈ J, 0 ≤ b j) (v : Site N → ℂ) :
    ∑ j ∈ J, b j * ‖boxMean (corner j) (s₁ j) (s₂ j) v‖ ^ 2 ≤
      ∑ x, cellDensity J corner s₁ s₂ b x * ‖v x‖ ^ 2 := by
  classical
  unfold cellDensity
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j hj => ?_
  have hs1 := hJ.side_fst j hj
  have hs2 := hJ.side_snd j hj
  have h1 := boxMean_sq_le (corner j) hs1.1 hs2.1 (hs1.2.trans hJ.fit) (hs2.2.trans hJ.fit) v
  refine (mul_le_mul_of_nonneg_left h1 (hb j hj)).trans (le_of_eq ?_)
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum, div_eq_mul_inv, mul_assoc]

end AndersonEdge.Lower
