module

public import AndersonEdge.Form.Grid
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Finite chaining on the grid

The net argument in the proof of Lemma 11 [gauge:fields], under a moment hypothesis on the
increments, so that it also serves (8.5) [disp:proxy:5].
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge

/-- The cyclic distance is the absolute value of the least-absolute-value representative. -/
private lemma chain_cyclicDist_eq {N : ℕ} [NeZero N] (a b : ZMod N) :
    cyclicDist a b = (a - b).valMinAbs.natAbs := by
  rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub a b, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

/-- The triangle inequality for the cyclic distance. -/
private lemma chain_cyclicDist_triangle {N : ℕ} [NeZero N] (a b c : ZMod N) :
    cyclicDist a c ≤ cyclicDist a b + cyclicDist b c := by
  rw [chain_cyclicDist_eq, chain_cyclicDist_eq, chain_cyclicDist_eq]
  have h := ZMod.natAbs_valMinAbs_add_le (a - b) (b - c)
  rw [sub_add_sub_cancel] at h
  exact h.trans (Int.natAbs_add_le _ _)

/-- The cyclic distance is symmetric. -/
private lemma chain_cyclicDist_comm {N : ℕ} (a b : ZMod N) : cyclicDist a b = cyclicDist b a :=
  min_comm _ _

/-- The cyclic distance of two residues is at most the difference of their representatives. -/
private lemma chain_cyclicDist_natCast {N u x : ℕ} [NeZero N] (hux : u ≤ x) (hx : x < N) :
    cyclicDist (u : ZMod N) (x : ZMod N) ≤ x - u := by
  refine (min_le_right _ _).trans_eq ?_
  rw [← Nat.cast_sub hux, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

/-- Dyadic blocks of two points at cyclic distance `d ≤ N / M` are equal or adjacent modulo
`M`. -/
private lemma chain_blocks_adjacent {N M u v d : ℕ} (hM : 0 < M) (hu : u < N)
    (hvu : v ≤ u) (hd : d = u - v ∨ d = N - (u - v)) (hdM : d * M ≤ N) :
    u * M / N = v * M / N ∨ u * M / N = v * M / N + 1 ∨
      (u * M / N = M - 1 ∧ v * M / N = 0) := by
  have hN : 0 < N := by omega
  rcases hd with hd | hd
  · have h1 : u * M ≤ v * M + N := by
      have h : u * M = v * M + d * M := by
        rw [← add_mul]
        congr 1
        omega
      omega
    have h2 : u * M / N ≤ v * M / N + 1 := by
      rw [← Nat.add_div_right _ hN]
      exact Nat.div_le_div_right h1
    have h3 : v * M / N ≤ u * M / N := Nat.div_le_div_right (Nat.mul_le_mul_right _ hvu)
    omega
  · refine Or.inr (Or.inr ⟨?_, ?_⟩)
    · have h1 : u * M / N < M :=
        (Nat.div_lt_iff_lt_mul hN).2 (by rw [mul_comm M]; exact Nat.mul_lt_mul_of_pos_right hu hM)
      have h2 : M - 1 ≤ u * M / N := by
        rw [Nat.le_div_iff_mul_le hN, Nat.sub_mul, one_mul, mul_comm M, Nat.sub_le_iff_le_add]
        have h3 : N * M ≤ (u + d) * M := Nat.mul_le_mul_right _ (by omega)
        rw [add_mul] at h3
        omega
      omega
    · have h1 : v * M < d * M := Nat.mul_lt_mul_of_pos_right (by omega) hM
      exact Nat.div_eq_of_lt (h1.trans_le hdM)

/-- Nets in one coordinate: a point `π j a` of level `j` within `N / 2 ^ j` of `a`, and at most
`5 · 2 ^ j` pairs of level `j`, which contain the successive steps and the pairs of points of
level `j` above two points at distance at most `N / 2 ^ j`. -/
private lemma chain_nets_one (N : ℕ) [NeZero N] :
    ∃ (π : ℕ → ZMod N → ZMod N) (P : ℕ → Finset (ZMod N × ZMod N)),
      (∀ a, π N a = a) ∧ (∀ j, (P j).card ≤ 5 * 2 ^ j) ∧
      (∀ j, ∀ e ∈ P j, cyclicDist e.1 e.2 * 2 ^ j ≤ 3 * N) ∧
      (∀ j a, (π j a, π (j + 1) a) ∈ P j) ∧
      (∀ j a b, cyclicDist a b * 2 ^ j ≤ N → (π j a, π j b) ∈ P j) := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  -- `rep j b` is the least integer that is at least `b N / 2 ^ j`
  let rep : ℕ → ℕ → ℕ := fun j b => (b * N + (2 ^ j - 1)) / 2 ^ j
  let blk : ℕ → ZMod N → ℕ := fun j a => a.val * 2 ^ j / N
  let π : ℕ → ZMod N → ZMod N := fun j a => (rep j (blk j a) : ZMod N)
  have hblk : ∀ j a, blk j a < 2 ^ j := by
    intro j a
    refine (Nat.div_lt_iff_lt_mul hN).2 ?_
    rw [mul_comm (2 ^ j)]
    exact Nat.mul_lt_mul_of_pos_right (ZMod.val_lt a) (Nat.two_pow_pos j)
  have hrep : ∀ j (a : ZMod N), rep j (blk j a) ≤ a.val ∧
      a.val * 2 ^ j < rep j (blk j a) * 2 ^ j + N ∧ rep j (blk j a) * 2 ^ j / N = blk j a := by
    intro j a
    have hM := Nat.two_pow_pos j
    have h1 : blk j a * N ≤ a.val * 2 ^ j := Nat.div_mul_le_self _ _
    have h2 : a.val * 2 ^ j < (blk j a + 1) * N := by
      have h := Nat.lt_div_mul_add (a := a.val * 2 ^ j) hN
      rw [add_mul, one_mul]
      exact h
    have h3 : rep j (blk j a) * 2 ^ j ≤ blk j a * N + (2 ^ j - 1) := Nat.div_mul_le_self _ _
    have h4 : blk j a * N + (2 ^ j - 1) < rep j (blk j a) * 2 ^ j + 2 ^ j :=
      Nat.lt_div_mul_add hM
    have h5 : blk j a * N ≤ rep j (blk j a) * 2 ^ j := by omega
    rw [add_mul, one_mul] at h2
    refine ⟨?_, by omega, ?_⟩
    · have h6 : rep j (blk j a) * 2 ^ j < (a.val + 1) * 2 ^ j := by
        rw [add_mul, one_mul]
        omega
      exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right h6)
    · refine Nat.div_eq_of_lt_le h5 ?_
      rw [add_mul, one_mul]
      have h6 : rep j (blk j a) * 2 ^ j ≤ a.val * 2 ^ j := by
        refine Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right
          (a := 2 ^ j) ?_))
        rw [Nat.succ_mul]
        omega
      omega
  have hval : ∀ j a, (π j a).val = rep j (blk j a) := fun j a => by
    simp only [π]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt ((hrep j a).1.trans_lt (ZMod.val_lt a))]
  have happ : ∀ j a, cyclicDist (π j a) a * 2 ^ j ≤ N := by
    intro j a
    obtain ⟨h1, h2, -⟩ := hrep j a
    have h3 := chain_cyclicDist_natCast (N := N) h1 (ZMod.val_lt a)
    rw [ZMod.natCast_zmod_val] at h3
    refine (Nat.mul_le_mul_right _ h3).trans ?_
    rw [Nat.sub_mul]
    omega
  have hnest : ∀ j a, π j (π (j + 1) a) = π j a := by
    intro j a
    have h : blk j (π (j + 1) a) = blk j a := by
      have h1 : ∀ x : ℕ, x * 2 ^ j / N = x * 2 ^ (j + 1) / N / 2 := fun x => by
        rw [Nat.div_div_eq_div_mul, pow_succ, ← mul_assoc, Nat.mul_div_mul_right _ _ two_pos]
      change (π (j + 1) a).val * 2 ^ j / N = a.val * 2 ^ j / N
      rw [h1, h1 a.val, hval, (hrep (j + 1) a).2.2]
    change (rep j (blk j (π (j + 1) a)) : ZMod N) = (rep j (blk j a) : ZMod N)
    rw [h]
  -- the pairs: successive steps, and neighbouring blocks of one level
  let step : ℕ → Finset (ZMod N × ZMod N) := fun j =>
    (Finset.range (2 ^ (j + 1))).image fun c =>
      (π j (rep (j + 1) c : ZMod N), (rep (j + 1) c : ZMod N))
  let adj : ℕ → Finset (ZMod N × ZMod N) := fun j =>
    (Finset.range (2 ^ j) ×ˢ Finset.range 3).image fun t =>
      ((rep j t.1 : ZMod N), (rep j ((t.1 + (2 ^ j - 1) + t.2) % 2 ^ j) : ZMod N))
  let P : ℕ → Finset (ZMod N × ZMod N) := fun j =>
    (step j ∪ adj j).filter fun e => cyclicDist e.1 e.2 * 2 ^ j ≤ 3 * N
  refine ⟨π, P, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    obtain ⟨h1, h2, -⟩ := hrep N a
    have h3 : rep N (blk N a) = a.val := by
      refine le_antisymm h1 (Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right (a := 2 ^ N) ?_))
      rw [Nat.succ_mul]
      exact h2.trans (Nat.add_lt_add_left Nat.lt_two_pow_self _)
    change (rep N (blk N a) : ZMod N) = a
    rw [h3, ZMod.natCast_zmod_val]
  · intro j
    refine (Finset.card_filter_le _ _).trans ((Finset.card_union_le _ _).trans ?_)
    have h1 : (step j).card ≤ 2 ^ (j + 1) :=
      Finset.card_image_le.trans_eq (Finset.card_range _)
    have h2 : (adj j).card ≤ 2 ^ j * 3 :=
      Finset.card_image_le.trans_eq (by rw [Finset.card_product, Finset.card_range,
        Finset.card_range])
    rw [pow_succ] at h1
    omega
  · intro j e he
    exact (Finset.mem_filter.1 he).2
  · intro j a
    refine Finset.mem_filter.2 ⟨Finset.mem_union_left _ (Finset.mem_image.2
      ⟨blk (j + 1) a, Finset.mem_range.2 (hblk _ _), ?_⟩), ?_⟩
    · change (π j (π (j + 1) a), π (j + 1) a) = (π j a, π (j + 1) a)
      rw [hnest]
    · have h := happ j (π (j + 1) a)
      rw [hnest] at h
      exact h.trans (Nat.le_mul_of_pos_left _ (by norm_num))
  · intro j a b hab
    refine Finset.mem_filter.2 ⟨Finset.mem_union_right _ ?_, ?_⟩
    · have hM := Nat.two_pow_pos j
      have key : ∃ t : ℕ, t < 3 ∧ (blk j a + (2 ^ j - 1) + t) % 2 ^ j = blk j b := by
        have ha := hblk j a
        have hb := hblk j b
        have hmod : ∀ x y : ℕ, y < 2 ^ j → (x = y ∨ x = y + 2 ^ j ∨ x = y + 2 * 2 ^ j) →
            x % 2 ^ j = y := by
          rintro x y hy (rfl | rfl | rfl)
          · exact Nat.mod_eq_of_lt hy
          · rw [Nat.add_mod_right, Nat.mod_eq_of_lt hy]
          · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]
        have hadj : blk j a = blk j b ∨ blk j a = blk j b + 1 ∨ blk j b = blk j a + 1 ∨
            (blk j a = 2 ^ j - 1 ∧ blk j b = 0) ∨ (blk j b = 2 ^ j - 1 ∧ blk j a = 0) := by
          have hdist : ∀ x y : ZMod N, y.val ≤ x.val →
              cyclicDist x y = x.val - y.val ∨ cyclicDist x y = N - (x.val - y.val) := by
            intro x y hxy
            have hsub : (x - y).val = x.val - y.val := ZMod.val_sub hxy
            have hneg : (y - x).val = if x - y = 0 then 0 else N - (x.val - y.val) := by
              rw [← neg_sub x y, ZMod.neg_val, hsub]
            unfold cyclicDist
            rw [hsub, hneg]
            split_ifs with h
            · rw [h, ZMod.val_zero] at hsub
              omega
            · exact min_choice _ _
          rcases le_total b.val a.val with h | h
          · have := chain_blocks_adjacent (M := 2 ^ j) hM (ZMod.val_lt a) h (hdist a b h) hab
            change blk j a = blk j b ∨ blk j a = blk j b + 1 ∨
              (blk j a = 2 ^ j - 1 ∧ blk j b = 0) at this
            omega
          · rw [chain_cyclicDist_comm] at hab
            have := chain_blocks_adjacent (M := 2 ^ j) hM (ZMod.val_lt b) h (hdist b a h) hab
            change blk j b = blk j a ∨ blk j b = blk j a + 1 ∨
              (blk j b = 2 ^ j - 1 ∧ blk j a = 0) at this
            omega
        rcases hadj with h | h | h | ⟨h, h'⟩ | ⟨h, h'⟩
        · exact ⟨1, by norm_num, hmod _ _ hb (by omega)⟩
        · exact ⟨0, by norm_num, hmod _ _ hb (by omega)⟩
        · exact ⟨2, by norm_num, hmod _ _ hb (by omega)⟩
        · exact ⟨2, by norm_num, hmod _ _ hb (by omega)⟩
        · exact ⟨0, by norm_num, hmod _ _ hb (by omega)⟩
      obtain ⟨t, ht, htb⟩ := key
      refine Finset.mem_image.2 ⟨(blk j a, t),
        Finset.mem_product.2 ⟨Finset.mem_range.2 (hblk _ _), Finset.mem_range.2 ht⟩, ?_⟩
      change ((rep j (blk j a) : ZMod N),
        (rep j ((blk j a + (2 ^ j - 1) + t) % 2 ^ j) : ZMod N)) = (π j a, π j b)
      rw [htb]
    · have h1 := chain_cyclicDist_triangle (π j a) a (π j b)
      have h2 := chain_cyclicDist_triangle a b (π j b)
      have h3 := Nat.mul_le_mul_right (2 ^ j) (h1.trans (Nat.add_le_add_left h2 _))
      rw [add_mul, add_mul, chain_cyclicDist_comm b] at h3
      have h4 := happ j a
      have h5 := happ j b
      change cyclicDist (π j a) (π j b) * 2 ^ j ≤ 3 * N
      omega

/-- Nets on the grid, proof of Lemma 11 [gauge:fields]: at most `25 · 4 ^ j` pairs of level `j`,
each at distance at most `3 · 2 ^ (-j)`. -/
private lemma chain_nets (N : ℕ) [NeZero N] :
    ∃ (π : ℕ → Site N → Site N) (E : ℕ → Finset (Site N × Site N)),
      (∀ x, π N x = x) ∧ (∀ j, (E j).card ≤ 25 * 4 ^ j) ∧
      (∀ j, ∀ e ∈ E j, torusDist e.1 e.2 * 2 ^ j ≤ 3 * N) ∧
      (∀ j x, (π j x, π (j + 1) x) ∈ E j) ∧
      (∀ j x y, torusDist x y * 2 ^ j ≤ N → (π j x, π j y) ∈ E j) := by
  obtain ⟨π, P, hπ, hcard, hdist, hstep, hnear⟩ := chain_nets_one N
  refine ⟨fun j x => (π j x.1, π j x.2),
    fun j => (P j ×ˢ P j).image fun t => ((t.1.1, t.2.1), (t.1.2, t.2.2)), ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simp only [hπ]
  · intro j
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, show 25 * 4 ^ j = (5 * 2 ^ j) * (5 * 2 ^ j) by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, mul_pow]
      ring]
    exact Nat.mul_le_mul (hcard j) (hcard j)
  · intro j e he
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 he
    rw [Finset.mem_product] at ht
    change max (cyclicDist t.1.1 t.1.2) (cyclicDist t.2.1 t.2.2) * 2 ^ j ≤ 3 * N
    rcases max_choice (cyclicDist t.1.1 t.1.2) (cyclicDist t.2.1 t.2.2) with h | h <;> rw [h]
    · exact hdist j _ ht.1
    · exact hdist j _ ht.2
  · intro j x
    exact Finset.mem_image.2 ⟨((π j x.1, π (j + 1) x.1), (π j x.2, π (j + 1) x.2)),
      Finset.mem_product.2 ⟨hstep j x.1, hstep j x.2⟩, rfl⟩
  · intro j x y h
    have h1 : cyclicDist x.1 y.1 * 2 ^ j ≤ N :=
      (Nat.mul_le_mul_right _ (le_max_left _ _)).trans h
    have h2 : cyclicDist x.2 y.2 * 2 ^ j ≤ N :=
      (Nat.mul_le_mul_right _ (le_max_right _ _)).trans h
    exact Finset.mem_image.2 ⟨((π j x.1, π j y.1), (π j x.2, π j y.2)),
      Finset.mem_product.2 ⟨hnear j _ _ h1, hnear j _ _ h2⟩, rfl⟩

/-- The periodic distance on the grid is smaller than the side. -/
private lemma chain_torusDist_lt {N : ℕ} [NeZero N] (x y : Site N) : torusDist x y < N :=
  max_lt ((min_le_left _ _).trans_lt (ZMod.val_lt _))
    ((min_le_left _ _).trans_lt (ZMod.val_lt _))

/-- The deterministic part of the chaining, proof of Lemma 11 [gauge:fields]: the Hölder seminorm
is bounded by the sum of the scale maxima with weights `2 ^ (α j)`. -/
private lemma chain_holderSemi_le {N : ℕ} [NeZero N] {α : ℝ} (hα : 0 < α)
    (π : ℕ → Site N → Site N) (E : ℕ → Finset (Site N × Site N)) (hπ : ∀ x, π N x = x)
    (hstep : ∀ j x, (π j x, π (j + 1) x) ∈ E j)
    (hnear : ∀ j x y, torusDist x y * 2 ^ j ≤ N → (π j x, π j y) ∈ E j)
    (g : Site N → ℝ) (M : ℕ → ℝ) (hM0 : ∀ j, 0 ≤ M j)
    (hM : ∀ j, ∀ e ∈ E j, |g e.1 - g e.2| ≤ M j) :
    holderSemi α g ≤ ∑ j ∈ Finset.range N, 3 * (2 : ℝ) ^ α * ((2 : ℝ) ^ α) ^ j * M j := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  set w : ℝ := (2 : ℝ) ^ α with hw
  have hw1 : 1 ≤ w := Real.one_le_rpow one_le_two hα.le
  have hw0 : 0 < w := lt_of_lt_of_le one_pos hw1
  have hterm : ∀ j, 0 ≤ 3 * w * w ^ j * M j := fun j =>
    mul_nonneg (by positivity) (hM0 j)
  refine ciSup_le fun p => ?_
  obtain ⟨x, y⟩ := p
  dsimp only
  by_cases hxy : x = y
  · subst hxy
    rw [sub_self, norm_zero, zero_div]
    exact Finset.sum_nonneg fun j _ => hterm j
  set d := torusDist x y with hd
  have hd0 : 0 < d := by
    refine Nat.pos_of_ne_zero fun h0 => hxy ?_
    have hc : ∀ a b : ZMod N, cyclicDist a b = 0 → a = b := by
      intro a b hab
      rw [chain_cyclicDist_eq, Int.natAbs_eq_zero, ZMod.valMinAbs_eq_zero, sub_eq_zero] at hab
      exact hab
    rw [hd, torusDist, Nat.max_eq_zero_iff] at h0
    exact Prod.ext (hc _ _ h0.1) (hc _ _ h0.2)
  have hdN : d < N := chain_torusDist_lt x y
  set j0 := Nat.log 2 (N / d) with hj0
  have hq : N / d ≠ 0 := (Nat.div_pos hdN.le hd0).ne'
  have hlow : d * 2 ^ j0 ≤ N :=
    (Nat.mul_le_mul_left d (Nat.pow_log_le_self 2 hq)).trans (Nat.mul_div_le N d)
  have hup : N < 2 ^ (j0 + 1) * d :=
    (Nat.div_lt_iff_lt_mul hd0).1 (Nat.lt_pow_succ_log_self one_lt_two _)
  have hj0N : j0 < N := by
    have h1 : 2 ^ j0 ≤ N :=
      (Nat.le_mul_of_pos_left _ hd0).trans hlow
    exact (Nat.pow_lt_pow_iff_right one_lt_two).1 (h1.trans_lt Nat.lt_two_pow_self)
  set S := ∑ j ∈ Finset.Ico j0 N, M j with hS
  have htel : ∀ z, |g z - g (π j0 z)| ≤ S := by
    intro z
    have h := Finset.sum_Ico_sub (fun j => g (π j z)) hj0N.le
    simp only [hπ] at h
    rw [← h]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_sub_comm]
    exact hM j _ (hstep j z)
  have hmid : |g (π j0 x) - g (π j0 y)| ≤ S :=
    (hM j0 _ (hnear j0 x y hlow)).trans
      (Finset.single_le_sum (fun j _ => hM0 j) (Finset.mem_Ico.2 ⟨le_rfl, hj0N⟩))
  have hdiff : |g x - g y| ≤ 3 * S := by
    have h1 := abs_le.1 (htel x)
    have h2 := abs_le.1 (htel y)
    have h3 := abs_le.1 hmid
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  have hr : (w ^ (j0 + 1))⁻¹ ≤ gridDist x y ^ α := by
    have h1 : ((2 : ℝ) ^ (j0 + 1))⁻¹ ≤ gridDist x y := by
      unfold gridDist
      rw [← hd, inv_eq_one_div, div_le_div_iff₀ (by positivity) hN, one_mul, mul_comm]
      exact_mod_cast hup.le
    have h2 := Real.rpow_le_rpow (by positivity) h1 hα.le
    rwa [Real.inv_rpow (by positivity), ← Real.rpow_pow_comm zero_le_two] at h2
  have hr0 : 0 < gridDist x y ^ α := lt_of_lt_of_le (by positivity) hr
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => hM0 j
  rw [div_le_iff₀ hr0, Real.norm_eq_abs]
  have hsum : 3 * w * w ^ j0 * S ≤ ∑ j ∈ Finset.range N, 3 * w * w ^ j * M j := by
    rw [hS, Finset.mul_sum]
    refine (Finset.sum_le_sum fun j hj => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j _ _ => hterm j)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hw1 (Finset.mem_Ico.1 hj).1) (by positivity)) (hM0 j)
    · exact Finset.mem_range.2 (Finset.mem_Ico.1 hj).2
  calc |g x - g y| ≤ 3 * S := hdiff
    _ = 3 * w * w ^ j0 * S * (w ^ (j0 + 1))⁻¹ := by
        rw [pow_succ]
        field_simp
    _ ≤ (∑ j ∈ Finset.range N, 3 * w * w ^ j * M j) * gridDist x y ^ α :=
        mul_le_mul hsum hr (by positivity) (Finset.sum_nonneg fun j _ => hterm j)

/-- `L^p` norm of a finite maximum: `‖max_i |F_i|‖_p ≤ n^{1/q} max_i ‖F_i‖_q` for `p ≤ q`. -/
theorem eLpNorm_iSup_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : ι → Ω → ℝ} {p q B : ℝ} (hp : 1 ≤ p)
    (hpq : p ≤ q) (hB : 0 ≤ B)
    (hFq : ∀ i, eLpNorm (F i) (ENNReal.ofReal q) μ ≤ ENNReal.ofReal B) :
    eLpNorm (fun ω => ⨆ i, |F i ω|) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal ((Fintype.card ι : ℝ) ^ (1 / q) * B) := by
  have hq0 : 0 < q := lt_of_lt_of_le one_pos (hp.trans hpq)
  have hF : ∀ i, AEStronglyMeasurable (F i) μ := fun i =>
    aestronglyMeasurable_of_eLpNorm_ne_top
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hFq i))
  have hM : AEStronglyMeasurable (fun ω => ⨆ i, |F i ω|) μ :=
    (AEMeasurable.iSup fun i => (hF i).aemeasurable.norm).aestronglyMeasurable
  have hpow : ∀ f : Ω → ℝ, AEStronglyMeasurable f μ →
      eLpNorm f (ENNReal.ofReal q) μ ^ q = ∫⁻ ω, ‖f ω‖ₑ ^ q ∂μ := by
    intro f hf
    have h := eLpNorm_nnreal_pow_eq_lintegral (p := q.toNNReal) (by simpa using hq0) hf
    rwa [Real.coe_toNNReal q hq0.le] at h
  refine (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hpq)).trans ?_
  rw [← ENNReal.rpow_le_rpow_iff hq0, hpow _ hM]
  have hpt : ∀ ω, ‖⨆ i, |F i ω|‖ₑ ^ q ≤ ∑ i, ‖F i ω‖ₑ ^ q := by
    intro ω
    obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => |F i ω|)
    rw [← hi, Real.eNorm_abs]
    exact Finset.single_le_sum (f := fun i => ‖F i ω‖ₑ ^ q) (fun _ _ => zero_le)
      (Finset.mem_univ i)
  have hcard : ENNReal.ofReal ((Fintype.card ι : ℝ) ^ (1 / q) * B) ^ q =
      ∑ _i : ι, ENNReal.ofReal B ^ q := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le, ← Real.rpow_mul (by positivity),
      one_div_mul_cancel hq0.ne', Real.rpow_one, ENNReal.ofReal_natCast, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
  calc ∫⁻ ω, ‖⨆ i, |F i ω|‖ₑ ^ q ∂μ ≤ ∫⁻ ω, ∑ i, ‖F i ω‖ₑ ^ q ∂μ := lintegral_mono hpt
    _ = ∑ i, ∫⁻ ω, ‖F i ω‖ₑ ^ q ∂μ :=
        lintegral_finsetSum' _ fun i _ => (hF i).eNorm.pow_const q
    _ ≤ ∑ _i : ι, ENNReal.ofReal B ^ q := Finset.sum_le_sum fun i _ => by
        rw [← hpow _ (hF i)]
        exact ENNReal.rpow_le_rpow (hFq i) hq0.le
    _ = ENNReal.ofReal ((Fintype.card ι : ℝ) ^ (1 / q) * B) ^ q := hcard.symm

/-- Chaining, proof of Lemma 11 [gauge:fields]: increments of size `K √p r^{α'}` in every `L^p`
give a Hölder seminorm of exponent `α < α'` of size `C K √p`. -/
theorem holderSemi_eLpNorm_le {α α' : ℝ} (hα : 0 < α) (hαα' : α < α') :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (G : Site N → Ω → ℝ) (K : ℝ), 0 ≤ K →
      (∀ p : ℝ, 2 ≤ p → ∀ x y, eLpNorm (fun ω => G x ω - G y ω) (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal (K * Real.sqrt p * gridDist x y ^ α')) →
      ∀ p : ℝ, 2 ≤ p →
        eLpNorm (fun ω => holderSemi α fun x => G x ω) (ENNReal.ofReal p) μ ≤
          ENNReal.ofReal (C * K * Real.sqrt p) := by
  have hα' : 0 < α' := hα.trans hαα'
  -- the ratio of the geometric series over the scales
  set r : ℝ := (2 : ℝ) ^ α * ((2 : ℝ) ^ α')⁻¹ with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by
    rw [hr, ← Real.rpow_neg zero_le_two, ← Real.rpow_add two_pos]
    exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hsum : Summable fun j : ℕ => ((j : ℝ) + 2) * r ^ j := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
      (r := r) (by rwa [Real.norm_of_nonneg hr0.le])
    have h2 := (summable_geometric_of_lt_one hr0.le hr1).mul_left 2
    refine (h1.add h2).congr fun j => ?_
    rw [pow_one, add_mul]
  set S : ℝ := ∑' j : ℕ, ((j : ℝ) + 2) * r ^ j with hS
  have hS0 : 0 < S :=
    hsum.tsum_pos (fun j => by positivity) 0 (by norm_num)
  refine ⟨3 * (2 : ℝ) ^ α * (100 * (3 : ℝ) ^ α') * S, by positivity, ?_⟩
  intro N _ Ω _ μ _ G K hK hG p hp
  obtain ⟨π, E, hπ, hcard, hdist, hstep, hnear⟩ := chain_nets N
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hne : ∀ j, Nonempty (E j) := fun j => ⟨⟨_, hstep j 0⟩⟩
  -- the largest increment of level `j`
  set M : ℕ → Ω → ℝ := fun j ω => ⨆ e : E j, |G e.val.1 ω - G e.val.2 ω| with hM
  have hGm : ∀ x y, AEStronglyMeasurable (fun ω => G x ω - G y ω) μ := fun x y =>
    aestronglyMeasurable_of_eLpNorm_ne_top
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hG 2 le_rfl x y))
  have hMbound : ∀ j : ℕ, eLpNorm (M j) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (100 * (K * (Real.sqrt p * ((j : ℝ) + 2)) *
        ((3 : ℝ) ^ α' * (((2 : ℝ) ^ α')⁻¹) ^ j))) := by
    intro j
    have := hne j
    set q : ℝ := p + j + 1 with hq
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hpq : p ≤ q := by linarith
    have hq1 : 1 ≤ q := by linarith
    set B : ℝ := K * Real.sqrt q * ((3 : ℝ) ^ α' * (((2 : ℝ) ^ α')⁻¹) ^ j) with hB
    have hB0 : 0 ≤ B := by positivity
    have hFq : ∀ e : E j, eLpNorm (fun ω => G e.val.1 ω - G e.val.2 ω) (ENNReal.ofReal q) μ ≤
        ENNReal.ofReal B := by
      intro e
      refine (hG q (by linarith) e.val.1 e.val.2).trans (ENNReal.ofReal_le_ofReal ?_)
      have hd : gridDist e.val.1 e.val.2 ≤ 3 / 2 ^ j := by
        unfold gridDist
        rw [div_le_div_iff₀ hN (by positivity)]
        exact_mod_cast hdist j e.val e.property
      have h0 : 0 ≤ gridDist e.val.1 e.val.2 := by
        unfold gridDist
        positivity
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (Real.rpow_le_rpow h0 hd hα'.le).trans_eq ?_
      rw [Real.div_rpow (by norm_num) (by positivity), ← Real.rpow_pow_comm zero_le_two,
        inv_pow, div_eq_mul_inv]
    refine (eLpNorm_iSup_le (by linarith) hpq hB0 hFq).trans (ENNReal.ofReal_le_ofReal ?_)
    have hcard' : (Fintype.card (E j) : ℝ) ^ (1 / q) ≤ 100 := by
      have h1 : (Fintype.card (E j) : ℝ) ≤ 25 * (4 : ℝ) ^ (j : ℝ) := by
        rw [Fintype.card_coe, Real.rpow_natCast]
        exact_mod_cast hcard j
      have hq0 : 0 < q := by linarith
      have h2 : 1 / q ≤ 1 := (div_le_one hq0).2 hq1
      have h3 : (j : ℝ) * (1 / q) ≤ 1 := by
        rw [mul_one_div]
        exact (div_le_one hq0).2 (by linarith)
      refine (Real.rpow_le_rpow (Nat.cast_nonneg _) h1 (by positivity)).trans ?_
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by norm_num),
        show (100 : ℝ) = 25 ^ (1 : ℝ) * 4 ^ (1 : ℝ) by norm_num]
      exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num) h2)
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) h3) (by positivity) (by positivity)
    have hsqrt : Real.sqrt q ≤ Real.sqrt p * ((j : ℝ) + 2) := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by linarith)]
      have h1 : q ≤ p * ((j : ℝ) + 2) := by nlinarith
      have h2 : (j : ℝ) + 2 ≤ ((j : ℝ) + 2) ^ 2 := by nlinarith
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith))
    exact mul_le_mul hcard' (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt hK)
      (by positivity)) hB0 (by norm_num)
  -- the pointwise bound of the seminorm
  set c : ℕ → ℝ := fun j => 3 * (2 : ℝ) ^ α * ((2 : ℝ) ^ α) ^ j with hc
  have hpt : ∀ ω, holderSemi α (fun x => G x ω) ≤ (∑ j ∈ Finset.range N, c j • M j) ω := by
    intro ω
    rw [Finset.sum_apply]
    refine chain_holderSemi_le hα π E hπ hstep hnear (fun x => G x ω) (fun j => M j ω)
      (fun j => Real.iSup_nonneg fun _ => abs_nonneg _) fun j e he => ?_
    exact le_ciSup (f := fun e : E j => |G e.val.1 ω - G e.val.2 ω|)
      (Finite.bddAbove_range _) ⟨e, he⟩
  have hsemi : AEStronglyMeasurable (fun ω => holderSemi α fun x => G x ω) μ :=
    (AEMeasurable.iSup fun e : Site N × Site N =>
      (hGm e.1 e.2).aemeasurable.norm.div_const _).aestronglyMeasurable
  have hsemi0 : ∀ ω, 0 ≤ holderSemi α (fun x => G x ω) := fun ω =>
    (holderNorm_bounds hα (fun x => G x ω) 0 0).2.2.1
  refine (eLpNorm_mono_ae_real hsemi (g := ∑ j ∈ Finset.range N, c j • M j)
    (Filter.Eventually.of_forall fun ω => ?_)).trans ?_
  · rw [Real.norm_of_nonneg (hsemi0 ω)]
    exact hpt ω
  refine (eLpNorm_sum_le (ENNReal.one_le_ofReal.2 (by linarith))).trans ?_
  set A : ℝ := 3 * (2 : ℝ) ^ α * (100 * (3 : ℝ) ^ α') * K * Real.sqrt p with hA
  have hA0 : 0 ≤ A := by positivity
  have hterm : ∀ j ∈ Finset.range N, eLpNorm (c j • M j) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (A * (((j : ℝ) + 2) * r ^ j)) := by
    intro j _
    have hc0 : 0 ≤ c j := by positivity
    rw [eLpNorm_const_smul, Real.eNorm_of_nonneg hc0]
    refine (mul_le_mul_right (hMbound j) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul hc0]
    congr 1
    simp only [hc, hA, hr, mul_pow]
    ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity, ← Finset.mul_sum]
  refine ENNReal.ofReal_le_ofReal ?_
  have htail : ∑ j ∈ Finset.range N, ((j : ℝ) + 2) * r ^ j ≤ S :=
    hsum.sum_le_tsum _ fun j _ => by positivity
  refine (mul_le_mul_of_nonneg_left htail hA0).trans_eq ?_
  rw [hA]
  ring

/-- The supremum is controlled by the value at one point and the Hölder seminorm. -/
theorem holderNorm_le_point {N : ℕ} [NeZero N] {α : ℝ} (hα : 0 < α) (f : Site N → ℝ)
    (x₀ : Site N) : holderNorm α f ≤ |f x₀| + 2 * holderSemi α f := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have h : (⨆ x, ‖f x‖) ≤ |f x₀| + holderSemi α f := by
    refine ciSup_le fun x => ?_
    obtain ⟨-, h1, h2, -⟩ := holderNorm_bounds hα f x x₀
    have h3 : gridDist x x₀ ^ α ≤ 1 := by
      refine Real.rpow_le_one (by unfold gridDist; positivity) ?_ hα.le
      unfold gridDist
      rw [div_le_one hN]
      exact_mod_cast (chain_torusDist_lt x x₀).le
    have h4 := norm_le_norm_add_norm_sub' (f x) (f x₀)
    rw [Real.norm_eq_abs (f x₀)] at h4
    exact h4.trans (add_le_add le_rfl (h1.trans (mul_le_of_le_one_right h2 h3)))
  unfold holderNorm
  linarith

end AndersonEdge
