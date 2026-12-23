module

public import Anderson2D.Spatial.Action
public import Anderson2D.Spatial.InterpDetail

/-!
# Epochs and the action bound

The interpolants of the incoming cell means at the epochs of a node track, their energy and
oscillation (6.10), (6.11), and the action bound (6.12) over the pieces of the track.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow

noncomputable section

namespace Anderson2D.Spatial

variable {l : ℕ} [NeZero l]

/-! ### Distances inside a comparable grid -/

section EpochGrid

/-- Two points of one arc of a comparable partition are at cyclic distance at most
`κ₊ℓ − 1`. -/
private theorem ae_cyc_le {k : ℕ} {cz : ZMod l → Fin k} {κm κp ℓ : ℝ}
    (h : ArcComparable cz κm κp ℓ) {x y : ZMod l} (hxy : cz x = cz y) :
    (cyclicDist x y : ℝ) + 1 ≤ κp * ℓ := by
  obtain ⟨a, len, -, -, hmem, -, hle⟩ := h (cz x)
  have hx : (x - a).val < len := (hmem x).1 rfl
  have hy : (y - a).val < len := (hmem y).1 hxy.symm
  have hd : cyclicDist x y + 1 ≤ len := by
    unfold cyclicDist
    rcases le_total (y - a).val (x - a).val with h1 | h1
    · have e := ZMod.val_sub h1
      rw [sub_sub_sub_cancel_right] at e
      have : (x - y).val + 1 ≤ len := by omega
      exact (Nat.add_le_add_right (min_le_left _ _) 1).trans this
    · have e := ZMod.val_sub h1
      rw [sub_sub_sub_cancel_right] at e
      have : (y - x).val + 1 ≤ len := by omega
      exact (Nat.add_le_add_right (min_le_right _ _) 1).trans this
  have : ((cyclicDist x y + 1 : ℕ) : ℝ) ≤ len := by exact_mod_cast hd
  push_cast at this
  linarith

/-- Two sites of one cell of a comparable grid are at distance at most `κ₊ℓ − 1`. -/
private theorem ae_cell_dist (G : CellGrid l) {κm κp ℓ : ℝ} (hG : G.Comparable κm κp ℓ)
    {a b : Site l} (hab : G.cell a = G.cell b) : (torusDist a b : ℝ) + 1 ≤ κp * ℓ := by
  have h1 := ae_cyc_le hG.1 (congrArg Prod.fst hab)
  have h2 := ae_cyc_le hG.2 (congrArg Prod.snd hab)
  unfold torusDist
  rcases le_total (cyclicDist a.1 b.1) (cyclicDist a.2 b.2) with h | h
  · rw [max_eq_right h]; exact h2
  · rw [max_eq_left h]; exact h1

/-- The cyclic distance of `a` and `b` is at most `a.val + b.val` in either order. -/
private theorem ae_val_diff (p q : ZMod l) : min (p - q).val (q - p).val ≤ p.val + q.val := by
  rcases le_total q.val p.val with h | h
  · rw [ZMod.val_sub h]
    omega
  · rw [ZMod.val_sub h]
    omega

/-- The triangle inequality for the cyclic distance. -/
private theorem ae_cyc_triangle (a b c : ZMod l) :
    cyclicDist a c ≤ cyclicDist a b + cyclicDist b c := by
  unfold cyclicDist
  have h1 : (a - c).val ≤ (a - b).val + (b - c).val := by
    have := ZMod.val_add_le (a - b) (b - c)
    rwa [sub_add_sub_cancel] at this
  have h2 : (c - a).val ≤ (c - b).val + (b - a).val := by
    have := ZMod.val_add_le (c - b) (b - a)
    rwa [sub_add_sub_cancel] at this
  have h3 := ae_val_diff (a - b) (c - b)
  have h4 := ae_val_diff (b - c) (b - a)
  rw [sub_sub_sub_cancel_right] at h3
  rw [sub_sub_sub_cancel_left] at h4
  have e1 : c - b - (a - b) = c - a := by ring
  have e2 : b - a - (b - c) = c - a := by ring
  rw [e1] at h3
  rw [e2] at h4
  omega

/-- The triangle inequality for the torus distance. -/
private theorem ae_dist_triangle (x y z : Site l) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  have h1 := ae_cyc_triangle x.1 y.1 z.1
  have h2 := ae_cyc_triangle x.2 y.2 z.2
  simp only [torusDist]
  omega

/-- Sites of two neighbouring cells of a comparable grid are at distance at most
`2κ₊ℓ − 1`. -/
private theorem ae_adj_dist (G : CellGrid l) {κm κp ℓ : ℝ} (hG : G.Comparable κm κp ℓ)
    {I I' : Fin G.k₁ × Fin G.k₂} (hI : G.Adj I I') {a b : Site l} (ha : G.cell a = I)
    (hb : G.cell b = I') : (torusDist a b : ℝ) + 1 ≤ 2 * κp * ℓ := by
  obtain ⟨-, a₀, b₀, ha₀, hb₀, hd⟩ := hI
  have h1 := ae_cell_dist G hG (ha.trans ha₀.symm)
  have h2 := ae_cell_dist G hG (hb₀.trans hb.symm)
  have t1 := ae_dist_triangle a a₀ b
  have t2 := ae_dist_triangle a₀ b₀ b
  have t : (torusDist a b : ℝ) ≤ torusDist a a₀ + (torusDist a₀ b₀ + torusDist b₀ b) := by
    exact_mod_cast t1.trans (Nat.add_le_add_left t2 _)
  rw [hd] at t
  push_cast at t
  linarith

omit [NeZero l] in
/-- A comparable grid at `(1/4, 4)` is comparable at `(κ₋, κ₊)` when `κ₋ ≤ 1/4` and
`4 ≤ κ₊`. -/
private theorem ae_comparable_mono (G : CellGrid l) {κm κp ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (h1 : κm ≤ 1 / 4) (h2 : 4 ≤ κp) (hG : G.Comparable (1 / 4) 4 ℓ) :
    G.Comparable κm κp ℓ := by
  have key : ∀ {k : ℕ} (cz : ZMod l → Fin k), ArcComparable cz (1 / 4) 4 ℓ →
      ArcComparable cz κm κp ℓ := fun cz h i => by
    obtain ⟨a, len, h0, hl, hm, hlo, hhi⟩ := h i
    refine ⟨a, len, h0, hl, hm, ?_, ?_⟩
    · rcases hlo with h | h
      · exact Or.inl (le_trans (mul_le_mul_of_nonneg_right h1 hℓ) h)
      · exact Or.inr h
    · exact hhi.trans (mul_le_mul_of_nonneg_right h2 hℓ)
  exact ⟨key _ hG.1, key _ hG.2⟩

/-- A cyclic arc touches at most three arcs of its partition, itself included. -/
private theorem ae_arc_touch {k : ℕ} {cz : ZMod l → Fin k} {κm κp ℓ : ℝ}
    (h : ArcComparable cz κm κp ℓ) (i : Fin k) :
    (Finset.univ.filter fun j => ∃ x y, cz x = i ∧ cz y = j ∧ cyclicDist x y ≤ 1).card ≤ 3 := by
  obtain ⟨a, len, -, hlenl, hmem, -, -⟩ := h i
  have hin : ∀ n : ℕ, n < len → cz (a + n) = i := fun n hn => (hmem _).2 (by
    rwa [add_sub_cancel_left, ZMod.val_natCast_of_lt (hn.trans_le hlenl)])
  have hrep : ∀ x, cz x = i → ∃ s < len, x = a + (s : ZMod l) := fun x hx =>
    ⟨(x - a).val, (hmem x).1 hx, by rw [ZMod.natCast_zmod_val]; ring⟩
  have hunit : ∀ w : ZMod l, w.val ≤ 1 → w = 0 ∨ w = 1 := fun w hw => by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hw with h0 | h1
    · exact Or.inl ((ZMod.val_eq_zero w).1 h0)
    · exact Or.inr (by rw [← ZMod.natCast_zmod_val w, h1, Nat.cast_one])
  have hsub : (Finset.univ.filter fun j => ∃ x y, cz x = i ∧ cz y = j ∧ cyclicDist x y ≤ 1) ⊆
      {i, cz (a - 1), cz (a + len)} := fun j hj => by
    obtain ⟨x, y, hx, hy, hd⟩ := (Finset.mem_filter.1 hj).2
    have hy' : y = x ∨ y = x + 1 ∨ y = x - 1 := by
      rcases min_le_iff.1 hd with h1 | h1
      · rcases hunit _ h1 with h0 | h0
        · exact Or.inl (sub_eq_zero.1 h0).symm
        · exact Or.inr (Or.inr (by rw [← h0]; ring))
      · rcases hunit _ h1 with h0 | h0
        · exact Or.inl (sub_eq_zero.1 h0)
        · exact Or.inr (Or.inl (by rw [← h0]; ring))
    obtain ⟨s, hs, rfl⟩ := hrep x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, ← hy]
    rcases hy' with rfl | rfl | rfl
    · exact Or.inl hx
    · rcases (Nat.succ_le_of_lt hs).lt_or_eq with hn | hn
      · refine Or.inl ?_
        rw [show a + (s : ZMod l) + 1 = a + ((s + 1 : ℕ) : ZMod l) by push_cast; ring]
        exact hin _ hn
      · refine Or.inr (Or.inr (congrArg cz ?_))
        rw [← hn]
        push_cast
        ring
    · cases s with
      | zero => exact Or.inr (Or.inl (congrArg cz (by simp)))
      | succ n =>
        refine Or.inl ?_
        rw [show a + ((n + 1 : ℕ) : ZMod l) - 1 = a + (n : ZMod l) by push_cast; ring]
        exact hin _ (by omega)
  exact (Finset.card_le_card hsub).trans Finset.card_le_three

omit [NeZero l] in
/-- The neighbour relation of a grid is symmetric. -/
private theorem ae_adj_symm (G : CellGrid l) {I I' : Fin G.k₁ × Fin G.k₂}
    (h : G.Adj I I') : G.Adj I' I := by
  obtain ⟨hne, a, b, ha, hb, hd⟩ := h
  refine ⟨hne.symm, b, a, hb, ha, ?_⟩
  rw [← hd]
  simp only [torusDist, cyclicDist, min_comm]

open scoped Classical in
/-- Summing a nonnegative cell function over neighbour pairs costs a factor `18`. -/
private theorem ae_adj_sum (G : CellGrid l) {κm κp ℓ : ℝ} (hG : G.Comparable κm κp ℓ)
    (h : Fin G.k₁ × Fin G.k₂ → ℝ) (hh : ∀ I, 0 ≤ h I) :
    ∑ I, ∑ I', (if G.Adj I I' then h I + h I' else 0) ≤ 18 * ∑ I, h I := by
  have hcard : ∀ I, (Finset.univ.filter fun I' => G.Adj I I').card ≤ 9 := fun I => by
    have hsub : (Finset.univ.filter fun I' => G.Adj I I') ⊆
        (Finset.univ.filter fun j => ∃ x y, G.cx x = I.1 ∧ G.cx y = j ∧ cyclicDist x y ≤ 1) ×ˢ
          (Finset.univ.filter fun j => ∃ x y, G.cy x = I.2 ∧ G.cy y = j ∧ cyclicDist x y ≤ 1) := by
      intro I' hI'
      obtain ⟨-, a, b, ha, hb, hd⟩ := (Finset.mem_filter.1 hI').2
      subst ha hb
      have h1 : cyclicDist a.1 b.1 ≤ 1 := hd ▸ le_max_left _ _
      have h2 : cyclicDist a.2 b.2 ≤ 1 := hd ▸ le_max_right _ _
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨a.1, b.1, rfl, rfl, h1⟩, ⟨a.2, b.2, rfl, rfl, h2⟩⟩
    refine (Finset.card_le_card hsub).trans ?_
    rw [Finset.card_product]
    exact Nat.mul_le_mul (ae_arc_touch hG.1 I.1) (ae_arc_touch hG.2 I.2)
  have h1 : ∑ I, ∑ I', (if G.Adj I I' then h I else 0) ≤ 9 * ∑ I, h I := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun I _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard I) (hh I)
  have h2 : ∑ I, ∑ I', (if G.Adj I I' then h I' else 0) =
      ∑ I, ∑ I', (if G.Adj I I' then h I else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun I' _ => ?_
    exact if_congr ⟨ae_adj_symm G, ae_adj_symm G⟩ rfl rfl
  have h3 : ∀ I I', (if G.Adj I I' then h I + h I' else 0) =
      (if G.Adj I I' then h I else 0) + (if G.Adj I I' then h I' else 0) := fun I I' => by
    split_ifs <;> simp
  simp only [h3, Finset.sum_add_distrib]
  rw [h2]
  linarith

/-- A `c`-mean over a cell of positive mass stays within `B` of `x` when every site of the
cell does. -/
private theorem ae_mean_dev (G : CellGrid l) (c f : Site l → ℝ) (hc : ∀ a, 0 ≤ c a)
    (I : Fin G.k₁ × Fin G.k₂) (hI : 0 < G.cellMass c I) (x B : ℝ)
    (hB : ∀ b, G.cell b = I → |x - f b| ≤ B) : |x - G.cellMean c f I| ≤ B := by
  have e : x - G.cellMean c f I =
      (∑ a, if G.cell a = I then c a * (x - f a) else 0) / G.cellMass c I := by
    rw [CellGrid.cellMean, eq_div_iff hI.ne', sub_mul, div_mul_cancel₀ _ hI.ne',
      CellGrid.cellMass, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> ring
  rw [e, abs_div, abs_of_pos hI, div_le_iff₀ hI]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [CellGrid.cellMass, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  split_ifs with h
  · rw [abs_mul, abs_of_nonneg (hc a), mul_comm B]
    exact mul_le_mul_of_nonneg_left (hB a h) (hc a)
  · simp

/-- `∑_a c(a) g(I(a)) = ∑_I c(I) g(I)`. -/
private theorem ae_sum_cells (G : CellGrid l) (c : Site l → ℝ)
    (g : Fin G.k₁ × Fin G.k₂ → ℝ) :
    ∑ a, c a * g (G.cell a) = ∑ I, G.cellMass c I * g I := by
  classical
  have e : ∀ a, c a * g (G.cell a) = ∑ I, if G.cell a = I then c a * g I else 0 := fun a => by
    rw [Finset.sum_ite_eq]; simp
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [CellGrid.cellMass, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> simp

/-- Oscillation and form from cell weights: if `|U(a) − U(b)| ≤ α_{I(b)}(1 + ρ_ab)³` on a grid
comparable to `ℓ ≥ 1`, then `Ω(U)² ≤ (1 + κ₊)⁶ ∑ α_I²`, and `𝒟_c(U) ≤ (m₊(1 + κ₊)⁶ +
18(1 + 2κ₊)⁶) ∑ α_I²` when the cell masses lie in `(0, m₊]`. -/
private theorem ae_alpha_bounds (G : CellGrid l) {κm κp ℓ : ℝ} (hG : G.Comparable κm κp ℓ)
    (hℓ : 1 ≤ ℓ) (hκp : 0 ≤ κp) (U : Site l → ℝ) (α : Fin G.k₁ × Fin G.k₂ → ℝ)
    (hα0 : ∀ I, 0 ≤ α I)
    (hα : ∀ a b, |U a - U b| ≤ α (G.cell b) * (1 + SpatialData.rho ℓ a b) ^ 3) :
    G.oscSq U ≤ (1 + κp) ^ 6 * ∑ I, α I ^ 2 ∧
      ∀ (c : Site l → ℝ) (mhi : ℝ), (∀ a, 0 ≤ c a) →
        (∀ I, 0 < G.cellMass c I ∧ G.cellMass c I ≤ mhi) →
        G.form c U ≤ (mhi * (1 + κp) ^ 6 + 18 * (1 + 2 * κp) ^ 6) * ∑ I, α I ^ 2 := by
  classical
  have hℓ0 : 0 < ℓ := one_pos.trans_le hℓ
  -- the scaled distance inside a cell and between neighbouring cells
  have hsame : ∀ a b, G.cell a = G.cell b → |U a - U b| ≤ α (G.cell b) * (1 + κp) ^ 3 := by
    intro a b hab
    refine (hα a b).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by
      have : 0 ≤ SpatialData.rho ℓ a b := div_nonneg (Nat.cast_nonneg _) hℓ0.le
      linarith) ?_ 3) (hα0 _))
    have hd := ae_cell_dist G hG hab
    have : SpatialData.rho ℓ a b ≤ κp := by
      rw [SpatialData.rho, div_le_iff₀ hℓ0]; linarith
    linarith
  have hadj : ∀ I I', G.Adj I I' → ∀ a b, G.cell a = I → G.cell b = I' →
      |U a - U b| ≤ α I' * (1 + 2 * κp) ^ 3 := by
    intro I I' hI a b ha hb
    rw [← hb]
    refine (hα a b).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by
      have : 0 ≤ SpatialData.rho ℓ a b := div_nonneg (Nat.cast_nonneg _) hℓ0.le
      linarith) ?_ 3) (hα0 _))
    have hd := ae_adj_dist G hG hI ha hb
    have : SpatialData.rho ℓ a b ≤ 2 * κp := by
      rw [SpatialData.rho, div_le_iff₀ hℓ0]; linarith
    linarith
  refine ⟨?_, fun c mhi hc hmass => ?_⟩
  · -- the oscillation
    rw [CellGrid.oscSq, Finset.mul_sum]
    refine Finset.sum_le_sum fun I _ => ?_
    have hX : 0 ≤ α I * (1 + κp) ^ 3 := mul_nonneg (hα0 I) (by positivity)
    have hup : (⨆ a : {a // G.cell a = I}, ⨆ b : {b // G.cell b = I}, (U a - U b)) ≤
        α I * (1 + κp) ^ 3 := by
      refine Real.iSup_le (fun a => Real.iSup_le (fun b => ?_) hX) hX
      have := hsame a.val b.val (a.property.trans b.property.symm)
      rw [b.property] at this
      exact (le_abs_self _).trans this
    have hlo : 0 ≤ (⨆ a : {a // G.cell a = I}, ⨆ b : {b // G.cell b = I}, (U a - U b)) := by
      refine Real.iSup_nonneg fun a => ?_
      have hb : BddAbove (Set.range fun b : {b // G.cell b = I} => U a - U b) :=
        (Set.finite_range _).bddAbove
      have := le_ciSup hb a
      simp only [sub_self] at this
      exact this
    calc _ ≤ (α I * (1 + κp) ^ 3) ^ 2 := pow_le_pow_left₀ hlo hup 2
      _ = (1 + κp) ^ 6 * α I ^ 2 := by ring
  · -- the form
    have hcell : ∀ a, (U a - G.cellMean c U (G.cell a)) ^ 2 ≤
        α (G.cell a) ^ 2 * (1 + κp) ^ 6 := by
      intro a
      have h := ae_mean_dev G c U hc (G.cell a) (hmass _).1 (U a) _ fun b hb =>
        (hsame a b hb.symm).trans (le_of_eq (by rw [hb]))
      calc _ = |U a - G.cellMean c U (G.cell a)| ^ 2 := (sq_abs _).symm
        _ ≤ (α (G.cell a) * (1 + κp) ^ 3) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
        _ = _ := by ring
    have hpair : ∀ I I', G.Adj I I' →
        (G.cellMean c U I - G.cellMean c U I') ^ 2 ≤
          (1 + 2 * κp) ^ 6 * α I ^ 2 + (1 + 2 * κp) ^ 6 * α I' ^ 2 := by
      intro I I' hI
      have hB0 : 0 ≤ α I' * (1 + 2 * κp) ^ 3 := mul_nonneg (hα0 I') (by positivity)
      have h1 : ∀ a, G.cell a = I → |U a - G.cellMean c U I'| ≤ α I' * (1 + 2 * κp) ^ 3 :=
        fun a ha => ae_mean_dev G c U hc I' (hmass I').1 (U a) _ fun b hb => hadj I I' hI a b ha hb
      have h2 : |G.cellMean c U I' - G.cellMean c U I| ≤ α I' * (1 + 2 * κp) ^ 3 :=
        ae_mean_dev G c U hc I (hmass I).1 _ _ fun b hb => by
          rw [abs_sub_comm]; exact h1 b hb
      rw [abs_sub_comm] at h2
      calc _ = |G.cellMean c U I - G.cellMean c U I'| ^ 2 := (sq_abs _).symm
        _ ≤ (α I' * (1 + 2 * κp) ^ 3) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
        _ ≤ _ := by nlinarith [sq_nonneg (α I), pow_nonneg (by linarith : (0:ℝ) ≤ 1 + 2 * κp) 6]
    have hS1 : (∑ a, c a * (U a - G.cellMean c U (G.cell a)) ^ 2) ≤
        mhi * (1 + κp) ^ 6 * ∑ I, α I ^ 2 := by
      calc _ ≤ ∑ a, c a * (α (G.cell a) ^ 2 * (1 + κp) ^ 6) :=
            Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hcell a) (hc a)
        _ = ∑ I, G.cellMass c I * (α I ^ 2 * (1 + κp) ^ 6) :=
            ae_sum_cells G c fun I => α I ^ 2 * (1 + κp) ^ 6
        _ ≤ ∑ I, mhi * (α I ^ 2 * (1 + κp) ^ 6) :=
            Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_right (hmass I).2 (by positivity)
        _ = _ := by rw [← Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; congr 1; ext; ring
    have hS2 : (∑ I, ∑ I', if G.Adj I I' then
          (G.cellMean c U I - G.cellMean c U I') ^ 2 else 0) ≤
        18 * (1 + 2 * κp) ^ 6 * ∑ I, α I ^ 2 := by
      calc _ ≤ ∑ I, ∑ I', if G.Adj I I' then
              (1 + 2 * κp) ^ 6 * α I ^ 2 + (1 + 2 * κp) ^ 6 * α I' ^ 2 else 0 := by
            refine Finset.sum_le_sum fun I _ => Finset.sum_le_sum fun I' _ => ?_
            split_ifs with h
            · exact hpair I I' h
            · exact le_rfl
        _ ≤ 18 * ∑ I, (1 + 2 * κp) ^ 6 * α I ^ 2 :=
            ae_adj_sum G hG _ fun I => by positivity
        _ = _ := by rw [← Finset.mul_sum]; ring
    have e : G.form c U = (∑ a, c a * (U a - G.cellMean c U (G.cell a)) ^ 2) +
        ∑ I, ∑ I', if G.Adj I I' then (G.cellMean c U I - G.cellMean c U I') ^ 2 else 0 := rfl
    rw [e]
    nlinarith

end EpochGrid

/-! ### Epochs of a node track -/

section EpochTrack

/-- Strictly increasing node times are monotone on `0 … k`. -/
private theorem ae_mono (T : Track l) {k : ℕ} (hs : ∀ j < k, T.s j < T.s (j + 1)) :
    ∀ i j, i ≤ j → j ≤ k → T.s i ≤ T.s j := by
  intro i j hij hjk
  induction j with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact le_rfl
  | succ j ih =>
    rcases Nat.lt_or_ge j i with h | h
    · obtain rfl : i = j + 1 := by omega
      exact le_rfl
    · exact (ih h (by omega)).trans (hs j (by omega)).le

/-- The epoch of node `j ≥ 0` (§6.2.2): `s_0 + 2m log 2 ≤ s_j < s_0 + 2(m + 1) log 2`. -/
private theorem ae_epoch_spec (T : Track l) (j : ℕ) (h : T.s 0 ≤ T.s j) :
    T.s 0 + 2 * (T.epoch j : ℝ) * Real.log 2 ≤ T.s j ∧
      T.s j < T.s 0 + 2 * ((T.epoch j : ℝ) + 1) * Real.log 2 := by
  have hl : 0 < 2 * Real.log 2 := by have := Real.log_pos one_lt_two; linarith
  have hx : 0 ≤ (T.s j - T.s 0) / (2 * Real.log 2) := div_nonneg (by linarith) hl.le
  have h1 := Nat.floor_le hx
  have h2 := Nat.lt_floor_add_one ((T.s j - T.s 0) / (2 * Real.log 2))
  have e : T.epoch j = ⌊(T.s j - T.s 0) / (2 * Real.log 2)⌋₊ := rfl
  rw [← e, le_div_iff₀ hl] at h1
  rw [← e, div_lt_iff₀ hl] at h2
  constructor <;> nlinarith

/-- Epochs are monotone in the node time. -/
private theorem ae_epoch_mono (T : Track l) {i j : ℕ} (h : T.s i ≤ T.s j) :
    T.epoch i ≤ T.epoch j :=
  Nat.floor_le_floor (div_le_div_of_nonneg_right (by linarith)
    (by have := Real.log_pos one_lt_two; linarith))

/-- Node `0` lies in epoch `0`. -/
private theorem ae_epoch_zero (T : Track l) : T.epoch 0 = 0 := by
  simp [Track.epoch]

/-- The scales at a node `j ≤ k` under the basic data and `ℓ_{s_0} ≤ l/2^n < 2ℓ_{s_0}`:
`2^n ≤ l`, `2 ≤ ℓ_{s_j}`, the epoch bounds of §6.2.2, and the lifted grid of the epoch
comparable to `ℓ_{s_j}`. -/
private theorem ae_setup (T : Track l) {m κm κp mlo mhi bin Bin J0 J60 : ℝ} {k n : ℕ}
    (hκ : κm ≤ 1 / 4 ∧ 4 ≤ κp) (hs : ∀ j < k, T.s j < T.s (j + 1))
    (hB : T.BasicHyp m κm κp mlo mhi bin Bin J0 J60 k)
    (hn1 : ellAt m (T.s 0) ≤ (l : ℝ) / 2 ^ n) (hn2 : (l : ℝ) / 2 ^ n < 2 * ellAt m (T.s 0))
    {j : ℕ} (hj : j ≤ k) :
    2 ^ n ≤ l ∧ 2 ≤ ellAt m (T.s j) ∧ T.s 0 ≤ T.s j ∧ T.epoch j ≤ n ∧
      (l : ℝ) / 2 ^ n * 2 ^ T.epoch j / 2 < ellAt m (T.s j) ∧
      ellAt m (T.s j) < 2 * ((l : ℝ) / 2 ^ n * 2 ^ T.epoch j) ∧
      (interpGrid l n (T.epoch j)).Comparable κm κp (ellAt m (T.s j)) := by
  obtain ⟨-, -, h2, hkl, -⟩ := hB
  have hm : 0 < m := by
    by_contra h
    have : m * Real.exp (T.s 0 / 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (Real.exp_pos _).le
    unfold ellAt at h2
    linarith
  have hmono := ae_mono T hs
  have h0j : T.s 0 ≤ T.s j := hmono 0 j (Nat.zero_le _) hj
  have hjk : T.s j ≤ T.s k := hmono j k hj le_rfl
  have hell : ∀ a b, a ≤ b → ellAt m a ≤ ellAt m b := fun a b hab =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hm.le
  have h2j : 2 ≤ ellAt m (T.s j) := h2.trans (hell _ _ h0j)
  have hjl : ellAt m (T.s j) ≤ l := (hell _ _ hjk).trans hkl
  have hl : 2 ^ n ≤ l := by
    have hp : (0 : ℝ) < 2 ^ n := by positivity
    have : (2 : ℝ) * 2 ^ n ≤ l := by
      have := h2.trans hn1
      rwa [le_div_iff₀ hp] at this
    have : ((2 ^ n : ℕ) : ℝ) ≤ l := by push_cast; linarith
    exact_mod_cast this
  have hspec := ae_epoch_spec T j h0j
  obtain ⟨h1, h3, h4⟩ := interp_epoch_scale m (T.s 0) (T.s j) l n (T.epoch j) hm ⟨hn1, hn2⟩
    hspec hjl
  have hG := interp_grid_comparable m (T.s 0) (T.s j) l n (T.epoch j) h2 ⟨hn1, hn2⟩ hspec hjl
  exact ⟨hl, h2j, h0j, h1, h3, h4, ae_comparable_mono _ (by linarith) hκ.1 hκ.2 hG⟩

/-- The coarse field against the incoming energy (first display of §6.2.2) on a node track:
`‖f − u↑‖²_{c_0} + G_X(u) ≤ C₁E_{s_0}(f)`. -/
private theorem ae_coarse (κm κp mlo mhi bin : ℝ) (hκ : 0 < κm ∧ κm ≤ 1 / 4 ∧ 4 ≤ κp)
    (hm : 0 < mlo ∧ mlo ≤ mhi) (hb : 0 < bin) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (T : Track l) (m Bin J0 J60 : ℝ) (k n : ℕ),
      (∀ j < k, T.s j < T.s (j + 1)) → T.BasicHyp m κm κp mlo mhi bin Bin J0 J60 k →
      ellAt m (T.s 0) ≤ (l : ℝ) / 2 ^ n → (l : ℝ) / 2 ^ n < 2 * ellAt m (T.s 0) →
      ∀ f : Site l → ℝ,
        (∑ a, (T.dat 0).c a * (f a - interpLift l n (interpCoarse l n (T.dat 0).c f) a) ^ 2) +
          interpGX (interpCoarse l n (T.dat 0).c f) ≤ C * (T.dat 0).energy f := by
  obtain ⟨C, hC, h⟩ := interp_coarse_energy κm κp mlo mhi bin ⟨hκ.1, by linarith⟩ hm hb
  refine ⟨C, hC, fun l _ T m Bin J0 J60 k n hs hB hn1 hn2 f => ?_⟩
  obtain ⟨hl, h2, -, -, -, -, hG0⟩ := ae_setup T ⟨hκ.2.1, hκ.2.2⟩ hs hB hn1 hn2 (Nat.zero_le k)
  obtain ⟨hM, hmass, -, -, ⟨Gin, hGin, hform⟩, -⟩ := hB
  rw [ae_epoch_zero] at hG0
  exact h l n (T.dat 0).c (ellAt m (T.s 0)) Gin (T.dat 0).energy hl
    (fun a => (hM 0 (Nat.zero_le _)).1.1 a) (by linarith) hGin hG0
    (fun I => ⟨(hmass 0 (Nat.zero_le _) Gin hGin I).1, (hmass 0 (Nat.zero_le _) Gin hGin I).2.1⟩)
    (fun I => ⟨(hmass 0 (Nat.zero_le _) _ hG0 I).1, (hmass 0 (Nat.zero_le _) _ hG0 I).2.1⟩)
    (fun g => (hform g).1) f

omit [NeZero l] in
/-- `G_X(u) ≥ 0`. -/
private theorem ae_gx_nonneg {N : ℕ} [NeZero N] (u : Site N → ℝ) : 0 ≤ interpGX u :=
  Finset.sum_nonneg fun _ _ => by positivity

/-- (6.10) line 1 and (6.11) with a lag: for `ep ≤ epoch j ≤ ep + lag` and every grid `G`
comparable at `s_j`, `Ω_G(u_ep↑)² ≤ CE_{s_0}(f)` and `𝒟_{c,G}(u_ep↑) ≤ CE_{s_0}(f)` for cell masses
of `c` in `(0, m₊]`; also `E_{s_0}(f) ≥ 0`. -/
private theorem ae_core (κm κp mlo mhi bin : ℝ) (hκ : 0 < κm ∧ κm ≤ 1 / 4 ∧ 4 ≤ κp)
    (hm : 0 < mlo ∧ mlo ≤ mhi) (hb : 0 < bin) (lag : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (T : Track l) (m Bin J0 J60 : ℝ) (k n : ℕ),
      (∀ j < k, T.s j < T.s (j + 1)) → T.BasicHyp m κm κp mlo mhi bin Bin J0 J60 k →
      ellAt m (T.s 0) ≤ (l : ℝ) / 2 ^ n → (l : ℝ) / 2 ^ n < 2 * ellAt m (T.s 0) →
      ∀ (f : Site l → ℝ) (j ep : ℕ), j ≤ k → ep ≤ T.epoch j → T.epoch j ≤ ep + lag →
        ∀ G : CellGrid l, G.Comparable κm κp (ellAt m (T.s j)) →
          0 ≤ (T.dat 0).energy f ∧
          G.oscSq (T.epochField n ep f) ≤ C * (T.dat 0).energy f ∧
          ∀ c : Site l → ℝ, (∀ a, 0 ≤ c a) → (∀ I, 0 < G.cellMass c I ∧ G.cellMass c I ≤ mhi) →
            G.form c (T.epochField n ep f) ≤ C * (T.dat 0).energy f := by
  obtain ⟨C₁, hC₁, h₁⟩ := ae_coarse κm κp mlo mhi bin hκ hm hb
  obtain ⟨Ce, hCe, he⟩ := interp_epoch κm κp (2 ^ (lag + 1)) ⟨hκ.1, by linarith⟩
    (one_le_pow₀ (by norm_num))
  have hmhi : 0 < mhi := hm.1.trans_le hm.2
  have hκp : 0 ≤ κp := by linarith
  set K := mhi * (1 + κp) ^ 6 + 18 * (1 + 2 * κp) ^ 6 + (1 + κp) ^ 6 with hK
  have hK0 : 0 < K := by positivity
  refine ⟨K * (Ce * C₁), by positivity, ?_⟩
  intro l _ T m Bin J0 J60 k n hs hB hn1 hn2 f j ep hj hep1 hep2 G hG
  obtain ⟨hl, h2j, -, hMn, hlo, hhi, -⟩ := ae_setup T ⟨hκ.2.1, hκ.2.2⟩ hs hB hn1 hn2 hj
  have hco := h₁ l T m Bin J0 J60 k n hs hB hn1 hn2 f
  set u := interpCoarse l n (T.dat 0).c f with hu
  have hS0 : 0 ≤ ∑ a, (T.dat 0).c a * (f a - interpLift l n u a) ^ 2 :=
    Finset.sum_nonneg fun a _ => mul_nonneg ((hB.1 0 (Nat.zero_le _)).1.1 a).le (sq_nonneg _)
  have hgx0 := ae_gx_nonneg u
  have hGX : interpGX u ≤ C₁ * (T.dat 0).energy f := by linarith
  have hE0 : 0 ≤ (T.dat 0).energy f := by
    by_contra h
    have : C₁ * (T.dat 0).energy f < 0 := mul_neg_of_pos_of_neg hC₁ (not_le.1 h)
    linarith
  have hr : (0 : ℝ) < (l : ℝ) / 2 ^ n := by
    have : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
    positivity
  have hpow1 : (2 : ℝ) ^ ep ≤ 2 ^ T.epoch j := pow_le_pow_right₀ (by norm_num) hep1
  have hpow2 : (2 : ℝ) ^ T.epoch j ≤ 2 ^ lag * 2 ^ ep := by
    rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hθ : (2 : ℝ) ^ (lag + 1) = 2 * 2 ^ lag := by rw [pow_succ]; ring
  have hlag1 : (1 : ℝ) ≤ 2 ^ lag := one_le_pow₀ (by norm_num)
  obtain ⟨α, hα0, hα, hαs⟩ := he l n ep u (ellAt m (T.s j)) G hl (hep1.trans hMn) (by linarith) hG
    (by
      rw [hθ]
      have : (l : ℝ) / 2 ^ n * 2 ^ ep ≤ (l : ℝ) / 2 ^ n * 2 ^ T.epoch j :=
        mul_le_mul_of_nonneg_left hpow1 hr.le
      nlinarith)
    (by
      rw [hθ]
      have : (l : ℝ) / 2 ^ n * 2 ^ T.epoch j ≤ (l : ℝ) / 2 ^ n * (2 ^ lag * 2 ^ ep) :=
        mul_le_mul_of_nonneg_left hpow2 hr.le
      nlinarith)
  obtain ⟨hosc, hform⟩ := ae_alpha_bounds G hG (by linarith) hκp (T.epochField n ep f) α hα0 hα
  have hαE : ∑ I, α I ^ 2 ≤ Ce * C₁ * (T.dat 0).energy f :=
    hαs.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hGX hCe.le)
  have hα2 : 0 ≤ ∑ I, α I ^ 2 := Finset.sum_nonneg fun I _ => sq_nonneg _
  have hfin : ∀ X, 0 ≤ X → X ≤ K → X * ∑ I, α I ^ 2 ≤ K * (Ce * C₁) * (T.dat 0).energy f :=
    fun X hX hXK => by
      calc X * ∑ I, α I ^ 2 ≤ K * ∑ I, α I ^ 2 := mul_le_mul_of_nonneg_right hXK hα2
        _ ≤ K * (Ce * C₁ * (T.dat 0).energy f) := mul_le_mul_of_nonneg_left hαE hK0.le
        _ = _ := by ring
  have p1 : 0 ≤ (1 + κp) ^ 6 := by positivity
  have p2 : 0 ≤ (1 + 2 * κp) ^ 6 := by positivity
  have p3 : 0 ≤ mhi * (1 + κp) ^ 6 := by positivity
  have hK1 : (1 + κp) ^ 6 ≤ K := by rw [hK]; linarith
  have hK2 : mhi * (1 + κp) ^ 6 + 18 * (1 + 2 * κp) ^ 6 ≤ K := by rw [hK]; linarith
  exact ⟨hE0, hosc.trans (hfin _ p1 hK1),
    fun c hc hmass => (hform c mhi hc hmass).trans (hfin _ (by positivity) hK2)⟩

omit [NeZero l] in
/-- The level-`(J + 1)` arc of a coordinate is read off its level-`J` dyadic index `q`:
`⌊q/2⌋`. -/
private theorem ae_arc_succ (n J : ℕ) (hJ : J < n) (t : ZMod l) (q : ZMod (2 ^ (n - J)))
    (hq : (((interpIdx l n t).val / 2 ^ J : ℕ) : ZMod (2 ^ (n - J))) = q) :
    (interpArc l n (J + 1) t).val = q.val / 2 % 2 ^ (n - (J + 1)) := by
  subst hq
  have h1 : (2 : ℕ) ^ n = 2 ^ J * 2 ^ (n - J) := by rw [← pow_add, Nat.add_sub_cancel' hJ.le]
  have h2 : (2 : ℕ) ^ (n - J) = 2 * 2 ^ (n - (J + 1)) := by
    rw [← pow_succ']; congr 1; omega
  obtain ⟨w, hw⟩ : ∃ w, t.val * 2 ^ n / l = w := ⟨_, rfl⟩
  simp only [interpArc, interpIdx, ZMod.val_natCast, hw]
  rw [h1, Nat.mod_mul_right_div_self, Nat.mod_mod, h2, Nat.mod_mul_right_div_self, Nat.mod_mod,
    Nat.div_div_eq_div_mul, ← pow_succ]

/-- Where a level-`J` coordinate hat does not vanish, the level-`J` index of `t` is `p` or
`p − 1`. -/
private theorem ae_hat1_ne (n J : ℕ) (p : ZMod (2 ^ (n - J))) (t : ZMod (2 ^ n))
    (h : interpHat1 n J p t ≠ 0) :
    ((t.val / 2 ^ J : ℕ) : ZMod (2 ^ (n - J))) = p ∨
      ((t.val / 2 ^ J : ℕ) : ZMod (2 ^ (n - J))) = p - 1 := by
  unfold interpHat1 at h
  by_cases h1 : p = ((t.val / 2 ^ J : ℕ) : ZMod (2 ^ (n - J)))
  · exact Or.inl h1.symm
  · by_cases h2 : p = ((t.val / 2 ^ J : ℕ) : ZMod (2 ^ (n - J))) + 1
    · right; rw [h2]; ring
    · simp [h1, h2] at h

/-- (6.10) line 2 on one level: `‖h_J↑‖²_c ≤ 4m₊ ∑_{Q ∈ 𝒬_J} A_Q²` when the level-`(J + 1)`
cells have `c`-mass at most `m₊`, `h_J = u_J − u_{J+1}`. -/
private theorem ae_step (n J : ℕ) (hJ : J < n) (c : Site l → ℝ) (hc : ∀ a, 0 ≤ c a) (mhi : ℝ)
    (hmass : ∀ I, (interpGrid l n (J + 1)).cellMass c I ≤ mhi) (u : Site (2 ^ n) → ℝ) :
    ∑ a, c a * (interpLift l n (interpU n u J) a - interpLift l n (interpU n u (J + 1)) a) ^ 2 ≤
      4 * mhi * ∑ k : Site (2 ^ (n - J)), interpA n u J k ^ 2 := by
  classical
  set β : Site (2 ^ (n - J)) → ℝ := fun k =>
    interpU n u J (interpCorner n J k) - interpU n u (J + 1) (interpCorner n J k) with hβ
  have hexp : ∀ x, interpU n u J x - interpU n u (J + 1) x = ∑ k, β k * interpHat n J k x := by
    intro x
    have h1 : interpU n u J x = ∑ k, interpU n u J (interpCorner n J k) * interpHat n J k x := by
      simp only [interp_node_eq n J hJ.le u]; rfl
    rw [h1, interp_nested n J hJ u x, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [hβ]; ring
  have hmhi : 0 ≤ mhi := by
    refine le_trans ?_ (hmass (⟨0, by simp [interpGrid]⟩, ⟨0, by simp [interpGrid]⟩))
    exact Finset.sum_nonneg fun a _ => by split_ifs <;> simp [hc a]
  -- the lifted support of a level-`J` hat meets at most four level-`(J + 1)` cells
  have hk : (interpGrid l n (J + 1)).k₁ = 2 ^ (n - (J + 1)) := rfl
  set g₁ : ZMod (2 ^ (n - J)) → Fin (interpGrid l n (J + 1)).k₁ := fun q =>
    ⟨q.val / 2 % 2 ^ (n - (J + 1)), hk ▸ Nat.mod_lt _ (Nat.two_pow_pos _)⟩ with hg₁
  set g₂ : ZMod (2 ^ (n - J)) → Fin (interpGrid l n (J + 1)).k₂ := fun q =>
    ⟨q.val / 2 % 2 ^ (n - (J + 1)), hk ▸ Nat.mod_lt _ (Nat.two_pow_pos _)⟩ with hg₂
  have hM : ∀ k : Site (2 ^ (n - J)),
      (∑ a, if interpHat n J k (interpSite l n a) ≠ 0 then c a else 0) ≤ 4 * mhi := by
    intro k
    set S := (({k.1, k.1 - 1} : Finset _).image g₁) ×ˢ (({k.2, k.2 - 1} : Finset _).image g₂)
      with hS
    have hcover : ∀ a, interpHat n J k (interpSite l n a) ≠ 0 →
        (interpGrid l n (J + 1)).cell a ∈ S := by
      intro a ha
      unfold interpHat at ha
      obtain ⟨ha1, ha2⟩ := mul_ne_zero_iff.1 ha
      have key : ∀ (t : ZMod l) (p : ZMod (2 ^ (n - J))),
          interpHat1 n J p (interpIdx l n t) ≠ 0 →
            ∃ q ∈ ({p, p - 1} : Finset _), (interpArc l n (J + 1) t).val = q.val / 2 %
              2 ^ (n - (J + 1)) := by
        intro t p hp
        refine ⟨((interpIdx l n t).val / 2 ^ J : ℕ), ?_, ae_arc_succ n J hJ t _ rfl⟩
        rcases ae_hat1_ne n J p _ hp with h | h <;> simp [h]
      obtain ⟨q₁, hq₁, e₁⟩ := key a.1 k.1 ha1
      obtain ⟨q₂, hq₂, e₂⟩ := key a.2 k.2 ha2
      refine Finset.mem_product.2 ⟨Finset.mem_image.2 ⟨q₁, hq₁, Fin.ext ?_⟩,
        Finset.mem_image.2 ⟨q₂, hq₂, Fin.ext ?_⟩⟩
      · exact e₁.symm
      · exact e₂.symm
    calc (∑ a, if interpHat n J k (interpSite l n a) ≠ 0 then c a else 0)
        ≤ ∑ a, ∑ e ∈ S, if (interpGrid l n (J + 1)).cell a = e then c a else 0 := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [Finset.sum_ite_eq]
          split_ifs with h1 h2
          · exact le_rfl
          · exact absurd (hcover a h1) h2
          · exact hc a
          · exact le_rfl
      _ = ∑ e ∈ S, (interpGrid l n (J + 1)).cellMass c e := by
          rw [Finset.sum_comm]; rfl
      _ ≤ ∑ e ∈ S, mhi := Finset.sum_le_sum fun e _ => hmass e
      _ = S.card * mhi := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 4 * mhi := by
          refine mul_le_mul_of_nonneg_right ?_ hmhi
          have : S.card ≤ 4 := by
            rw [hS, Finset.card_product]
            exact Nat.mul_le_mul (Finset.card_image_le.trans Finset.card_le_two)
              (Finset.card_image_le.trans Finset.card_le_two)
          exact_mod_cast this
  have h := interp_hat_l2 l n J c hc β (4 * mhi) hM
  calc _ = ∑ a, c a * (∑ k, β k * interpHat n J k (interpSite l n a)) ^ 2 :=
        Finset.sum_congr rfl fun a _ => by rw [interpLift, interpLift, hexp]
    _ ≤ 4 * mhi * ∑ k, β k ^ 2 := h
    _ = _ := by
        congr 1
        exact Finset.sum_congr rfl fun k _ => by rw [interpA, sq_abs]

end EpochTrack

/-! ### Integrals along a step -/

section EpochAnalysis

/-- Minkowski's inequality for finite sums. -/
private theorem ae_l2_add {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    Real.sqrt (∑ i ∈ s, (f i + g i) ^ 2) ≤
      Real.sqrt (∑ i ∈ s, f i ^ 2) + Real.sqrt (∑ i ∈ s, g i ^ 2) := by
  have hf := Real.sqrt_nonneg (∑ i ∈ s, f i ^ 2)
  have hg := Real.sqrt_nonneg (∑ i ∈ s, g i ^ 2)
  have hf2 := Real.sq_sqrt (Finset.sum_nonneg (s := s) fun i _ => sq_nonneg (f i))
  have hg2 := Real.sq_sqrt (Finset.sum_nonneg (s := s) fun i _ => sq_nonneg (g i))
  have hcs : ∑ i ∈ s, f i * g i ≤
      Real.sqrt (∑ i ∈ s, f i ^ 2) * Real.sqrt (∑ i ∈ s, g i ^ 2) := by
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun i _ => sq_nonneg (f i))]
    exact (le_abs_self _).trans (Real.abs_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq s f g))
  rw [Real.sqrt_le_left (by positivity)]
  have e : ∑ i ∈ s, (f i + g i) ^ 2 =
      (∑ i ∈ s, f i ^ 2) + 2 * (∑ i ∈ s, f i * g i) + ∑ i ∈ s, g i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  nlinarith

/-- Minkowski's inequality for the weighted norm `√(∑_a c(a) f_a²)`, `c ≥ 0`. -/
private theorem ae_wnorm_add (c x y : Site l → ℝ) (hc : ∀ a, 0 ≤ c a) :
    Real.sqrt (∑ a, c a * (x a + y a) ^ 2) ≤
      Real.sqrt (∑ a, c a * x a ^ 2) + Real.sqrt (∑ a, c a * y a ^ 2) := by
  have e : ∀ v : Site l → ℝ, ∑ a, c a * v a ^ 2 = ∑ a, (Real.sqrt (c a) * v a) ^ 2 :=
    fun v => Finset.sum_congr rfl fun a _ => by rw [mul_pow, Real.sq_sqrt (hc a)]
  rw [e, e, e]
  refine le_of_eq_of_le ?_ (ae_l2_add Finset.univ (fun a => Real.sqrt (c a) * x a)
    (fun a => Real.sqrt (c a) * y a))
  congr 1
  exact Finset.sum_congr rfl fun a _ => by ring

/-- `(∑ x_i)² ≤ (∑ Δ_i)(∑ B_i)` when `0 ≤ x_i`, `x_i² ≤ Δ_i B_i`, `Δ_i, B_i ≥ 0`. -/
private theorem ae_sum_cs {ι : Type*} (s : Finset ι) (x Δ B : ι → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i)
    (hΔ : ∀ i ∈ s, 0 ≤ Δ i) (hB : ∀ i ∈ s, 0 ≤ B i) (h : ∀ i ∈ s, x i ^ 2 ≤ Δ i * B i) :
    (∑ i ∈ s, x i) ^ 2 ≤ (∑ i ∈ s, Δ i) * ∑ i ∈ s, B i := by
  have h1 : ∑ i ∈ s, x i ≤ ∑ i ∈ s, Real.sqrt (Δ i) * Real.sqrt (B i) :=
    Finset.sum_le_sum fun i hi => by
      rw [← Real.sqrt_mul (hΔ i hi), ← Real.sqrt_sq (hx i hi)]
      exact Real.sqrt_le_sqrt (h i hi)
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (Δ i)) fun i => Real.sqrt (B i)
  have e1 : ∑ i ∈ s, Real.sqrt (Δ i) ^ 2 = ∑ i ∈ s, Δ i :=
    Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hΔ i hi)
  have e2 : ∑ i ∈ s, Real.sqrt (B i) ^ 2 = ∑ i ∈ s, B i :=
    Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hB i hi)
  rw [e1, e2] at h2
  have h0 : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg hx
  exact (pow_le_pow_left₀ h0 h1 2).trans h2

/-- The Cauchy–Schwarz inequality on an interval: `(∫_a^b g)² ≤ (b − a)∫_a^b g²`. -/
private theorem ae_int_cs {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : IntervalIntegrable g volume a b)
    (hg2 : IntervalIntegrable (fun u => g u ^ 2) volume a b) :
    (∫ u in a..b, g u) ^ 2 ≤ (b - a) * ∫ u in a..b, g u ^ 2 := by
  rcases hab.eq_or_lt with h | h
  · subst h; simp
  have hba : 0 < b - a := by linarith
  set I := ∫ u in a..b, g u with hI
  set m := I / (b - a) with hm
  have h0 : 0 ≤ ∫ u in a..b, (g u - m) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun u _ => sq_nonneg _
  have e : (∫ u in a..b, (g u - m) ^ 2) = (∫ u in a..b, g u ^ 2) - 2 * m * I + m ^ 2 * (b - a) := by
    have : ∀ u, (g u - m) ^ 2 = (g u ^ 2 - 2 * m * g u) + m ^ 2 := fun u => by ring
    simp_rw [this]
    rw [intervalIntegral.integral_add (hg2.sub (hg.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub hg2 (hg.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [e] at h0
  have hmI : m * (b - a) = I := div_mul_cancel₀ _ hba.ne'
  have : 0 ≤ (b - a) * ((∫ u in a..b, g u ^ 2) - 2 * m * I + m ^ 2 * (b - a)) :=
    mul_nonneg hba.le h0
  nlinarith

/-- A function that agrees on `(a, b)` with a function continuous on `[a, b]` is integrable on
`[a, b]`. -/
private theorem ae_ii_of_eqOn {E : Type*} [NormedAddCommGroup E] {f g : ℝ → E} {a b : ℝ}
    (hab : a ≤ b) (hg : ContinuousOn g (Set.Icc a b)) (h : Set.EqOn f g (Set.Ioo a b)) :
    IntervalIntegrable f MeasureTheory.volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
  exact (hg.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).congr_fun h.symm measurableSet_Ioo

/-- On `(a, b)` the derivative of a function is its derivative within `[a, b]`. -/
private theorem ae_deriv_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b : ℝ} : Set.EqOn (deriv f) (derivWithin f (Set.Icc a b)) (Set.Ioo a b) :=
  fun _ hu => (derivWithin_of_mem_nhds (Icc_mem_nhds hu.1 hu.2)).symm

/-- `u ↦ φ(u)√(∑_a c(a) ḟ(u)_a²)` is integrable on a step `[a, b]` of a `C¹` path. -/
private theorem ae_ii_norm (f : ℝ → Site l → ℝ) {a b : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 1 f (Set.Icc a b)) (φ : ℝ → ℝ) (hφ : Continuous φ) (c : Site l → ℝ) :
    IntervalIntegrable (fun u => φ u * Real.sqrt (∑ x, c x * deriv f u x ^ 2))
      MeasureTheory.volume a b := by
  have hd : ContinuousOn (derivWithin f (Set.Icc a b)) (Set.Icc a b) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  refine ae_ii_of_eqOn hab.le
    (g := fun u => φ u * Real.sqrt (∑ x, c x * derivWithin f (Set.Icc a b) u x ^ 2)) ?_ ?_
  · refine hφ.continuousOn.mul (ContinuousOn.sqrt (continuousOn_finsetSum _ fun x _ => ?_))
    exact continuousOn_const.mul ((continuous_apply x).comp_continuousOn hd |>.pow 2)
  · intro u hu
    simp only [ae_deriv_eq hu]

/-- `u ↦ ∑_a c(a) ḟ(u)_a²` is integrable on a step `[a, b]` of a `C¹` path. -/
private theorem ae_ii_sq (f : ℝ → Site l → ℝ) {a b : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 1 f (Set.Icc a b)) (c : Site l → ℝ) :
    IntervalIntegrable (fun u => ∑ x, c x * deriv f u x ^ 2) MeasureTheory.volume a b := by
  have hd : ContinuousOn (derivWithin f (Set.Icc a b)) (Set.Icc a b) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  refine ae_ii_of_eqOn hab.le
    (g := fun u => ∑ x, c x * derivWithin f (Set.Icc a b) u x ^ 2) ?_ ?_
  · refine continuousOn_finsetSum _ fun x _ => ?_
    exact continuousOn_const.mul ((continuous_apply x).comp_continuousOn hd |>.pow 2)
  · intro u hu
    simp only [ae_deriv_eq hu]

/-- One coordinate `u ↦ ḟ(u)_x` of the derivative is integrable on a step `[a, b]` of a `C¹`
path, and so is its square. -/
private theorem ae_ii_coord (f : ℝ → Site l → ℝ) {a b : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 1 f (Set.Icc a b)) (x : Site l) :
    IntervalIntegrable (fun u => deriv f u x) MeasureTheory.volume a b ∧
      IntervalIntegrable (fun u => deriv f u x ^ 2) MeasureTheory.volume a b := by
  have hd : ContinuousOn (derivWithin f (Set.Icc a b)) (Set.Icc a b) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have hx : ContinuousOn (fun u => derivWithin f (Set.Icc a b) u x) (Set.Icc a b) :=
    (continuous_apply x).comp_continuousOn hd
  exact ⟨ae_ii_of_eqOn hab.le hx fun u hu => by simp only [ae_deriv_eq hu],
    ae_ii_of_eqOn hab.le (hx.pow 2) fun u hu => by simp only [ae_deriv_eq hu]; rfl⟩

/-- One coordinate of a `C¹` step moves by at most the integral of its speed:
`|f(x)_s − f(a)_s| ≤ ∫_a^b |ḟ(t)_s| dt` for `x ∈ [a, b]`. -/
private theorem ae_ftc_coord (f : ℝ → Site l → ℝ) {a b : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 1 f (Set.Icc a b)) {x : ℝ} (hx : x ∈ Set.Icc a b) (s : Site l) :
    |f x s - f a s| ≤ ∫ t in a..b, |deriv f t s| := by
  have hint := (ae_ii_coord f hab hf s).1
  have hpos : 0 ≤ ∫ t in a..b, |deriv f t s| :=
    intervalIntegral.integral_nonneg hab.le fun _ _ => abs_nonneg _
  rcases hx.1.eq_or_lt with h | h
  · subst h; simpa using hpos
  have hint' : IntervalIntegrable (fun t => deriv f t s) volume a x := hint.mono_set (by
    rw [Set.uIcc_of_le hab.le, Set.uIcc_of_le h.le]
    exact Set.Icc_subset_Icc le_rfl hx.2)
  have hftc : ∫ t in a..x, deriv f t s = f x s - f a s := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h.le
      ((continuous_apply s).comp_continuousOn
        (hf.continuousOn.mono (Set.Icc_subset_Icc le_rfl hx.2))) (fun t ht => ?_) hint'
    have hdf : DifferentiableAt ℝ f t :=
      (hf.differentiableOn one_ne_zero t ⟨ht.1.le, ht.2.le.trans hx.2⟩).differentiableAt
        (Icc_mem_nhds ht.1 (ht.2.trans_le hx.2))
    exact (hasDerivAt_pi.1 hdf.hasDerivAt) s
  rw [← hftc]
  refine (intervalIntegral.abs_integral_le_integral_abs h.le).trans ?_
  exact intervalIntegral.integral_mono_interval le_rfl h.le hx.2
    (Filter.Eventually.of_forall fun _ => abs_nonneg _) hint.abs

/-- `(∫_a^b |ḟ_s|)² ≤ (b − a)∫_a^b ḟ_s²` on a step of a `C¹` path. -/
private theorem ae_coord_cs (f : ℝ → Site l → ℝ) {a b : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 1 f (Set.Icc a b)) (s : Site l) :
    (∫ t in a..b, |deriv f t s|) ^ 2 ≤ (b - a) * ∫ t in a..b, deriv f t s ^ 2 := by
  obtain ⟨h1, h2⟩ := ae_ii_coord f hab hf s
  have := ae_int_cs hab.le h1.abs (by simpa only [sq_abs] using h2)
  simpa only [sq_abs] using this

/-- `(∫_a^b √(∑ c ḟ²))² ≤ (b − a)∫_a^b ∑ c ḟ²` on a step of a `C¹` path, `c ≥ 0`. -/
private theorem ae_norm_cs (f : ℝ → Site l → ℝ) {a b : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 1 f (Set.Icc a b)) (c : Site l → ℝ) (hc : ∀ x, 0 ≤ c x) :
    (∫ u in a..b, Real.sqrt (∑ x, c x * deriv f u x ^ 2)) ^ 2 ≤
      (b - a) * ∫ u in a..b, ∑ x, c x * deriv f u x ^ 2 := by
  have h1 := ae_ii_norm f hab hf (fun _ => 1) continuous_const c
  simp only [one_mul] at h1
  have h2 := ae_ii_sq f hab hf c
  have e : ∀ u, Real.sqrt (∑ x, c x * deriv f u x ^ 2) ^ 2 = ∑ x, c x * deriv f u x ^ 2 :=
    fun u => Real.sq_sqrt (Finset.sum_nonneg fun x _ => mul_nonneg (hc x) (sq_nonneg _))
  have := ae_int_cs hab.le h1 (h2.congr fun u _ => (e u).symm)
  simpa only [e] using this

end EpochAnalysis

/-! ### Pieces of a node track -/

section EpochPieces

/-- The piece start of node `j`: the last piece start `≤ j` among the nodes `0 … k − 1`. -/
def actionEpoch_start (T : Track l) (k j : ℕ) : ℕ := ((T.pieceStarts k).filter (· ≤ j)).sup id

/-- Membership in the piece starts. -/
private theorem ae_mem_starts (T : Track l) {k p : ℕ} :
    p ∈ T.pieceStarts k ↔ p < k ∧ T.PieceStart p := by
  simp only [Track.pieceStarts, Finset.mem_filter, Finset.mem_range]

/-- Membership in the steps of a piece. -/
private theorem ae_mem_steps (T : Track l) {k p j : ℕ} :
    j ∈ T.pieceSteps k p ↔ j < k ∧ p ≤ j ∧ ∀ i ∈ Finset.Ioc p j, ¬ T.PieceStart i := by
  simp only [Track.pieceSteps, Finset.mem_filter, Finset.mem_range]

/-- The piece start of a node `j < k` is a piece start `≤ j`, the last one, and `j` is a step
of its piece. -/
private theorem ae_start_spec (T : Track l) {k j : ℕ} (hj : j < k) :
    actionEpoch_start T k j ∈ T.pieceStarts k ∧ actionEpoch_start T k j ≤ j ∧
      j ∈ T.pieceSteps k (actionEpoch_start T k j) ∧
      ∀ i ∈ T.pieceStarts k, i ≤ j → i ≤ actionEpoch_start T k j := by
  have h0 : 0 ∈ (T.pieceStarts k).filter (· ≤ j) :=
    Finset.mem_filter.2 ⟨(ae_mem_starts T).2 ⟨by omega, Or.inl rfl⟩, Nat.zero_le _⟩
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup _ ⟨0, h0⟩ id
  have hle : ∀ i ∈ T.pieceStarts k, i ≤ j → i ≤ actionEpoch_start T k j := fun i hi hij =>
    Finset.le_sup (f := id) (Finset.mem_filter.2 ⟨hi, hij⟩)
  have he' : actionEpoch_start T k j = i := he
  rw [Finset.mem_filter] at hi
  refine ⟨he' ▸ hi.1, he' ▸ hi.2, (ae_mem_steps T).2 ⟨hj, he' ▸ hi.2, fun i' hi' hps => ?_⟩, hle⟩
  rw [Finset.mem_Ioc] at hi'
  have := hle i' ((ae_mem_starts T).2 ⟨by omega, hps⟩) hi'.2
  omega

/-- Along a piece the epoch is constant and no node after its start is a return. -/
private theorem ae_piece (T : Track l) {k p j : ℕ} (h : j ∈ T.pieceSteps k p) :
    T.epoch j = T.epoch p ∧ ∀ i, p < i → i ≤ j → i ∉ T.ret := by
  obtain ⟨-, hpj, hnot⟩ := (ae_mem_steps T).1 h
  have hn : ∀ i, p < i → i ≤ j → T.epoch (i - 1) = T.epoch i ∧ i ∉ T.ret := fun i h1 h2 => by
    have := hnot i (Finset.mem_Ioc.2 ⟨h1, h2⟩)
    simp only [Track.PieceStart, not_or, not_not] at this
    exact ⟨this.2.1, this.2.2⟩
  refine ⟨?_, fun i h1 h2 => (hn i h1 h2).2⟩
  have key : ∀ i, p ≤ i → i ≤ j → T.epoch i = T.epoch p := by
    intro i hpi hij
    induction i with
    | zero =>
      obtain rfl : p = 0 := by omega
      rfl
    | succ i ih =>
      rcases Nat.lt_or_ge i p with h | h
      · obtain rfl : p = i + 1 := by omega
        rfl
      · rw [← ih h (by omega)]
        have := (hn (i + 1) (by omega) hij).1
        rw [Nat.add_sub_cancel] at this
        exact this.symm
  exact key j hpj le_rfl

/-- (6.1) as a two-sided comparison of the weights between node `v` and the incoming trace at
`w`, with no return strictly between. -/
private theorem ae_drift (T : Track l) {k v w : ℕ} {η : ℝ} (hvw : v < w) (hwk : w ≤ k)
    (hM : ∀ j ≤ k, (T.dat j).IsMarkov ∧ (T.pre j).IsMarkov) (hmd : T.MassDrift η k)
    (hret : ∀ j ∈ T.ret, ¬ (v < j ∧ j < w)) (a : Site l) :
    (T.pre w).c a ≤ Real.exp (η - (1 - η) * (T.s w - T.s v)) * (T.dat v).c a ∧
      (T.dat v).c a ≤ Real.exp ((1 + η) * (T.s w - T.s v) + η) * (T.pre w).c a := by
  have h := hmd v w hvw hwk hret a
  have hcv := (hM v (by omega)).1.1 a
  have hcw := (hM w hwk).2.1 a
  have hq := div_pos hcw hcv
  obtain ⟨h1, h2⟩ := abs_le.1 h
  constructor
  · have hlog : Real.log ((T.pre w).c a / (T.dat v).c a) ≤ η - (1 - η) * (T.s w - T.s v) := by
      linarith
    have := Real.exp_le_exp.2 hlog
    rw [Real.exp_log hq, div_le_iff₀ hcv] at this
    exact this
  · have hlog : -((1 + η) * (T.s w - T.s v) + η) ≤ Real.log ((T.pre w).c a / (T.dat v).c a) := by
      linarith
    have h3 := Real.exp_le_exp.2 hlog
    rw [Real.exp_log hq, le_div_iff₀ hcv] at h3
    have e : (T.dat v).c a = Real.exp ((1 + η) * (T.s w - T.s v) + η) *
        (Real.exp (-((1 + η) * (T.s w - T.s v) + η)) * (T.dat v).c a) := by
      rw [← mul_assoc, ← Real.exp_add]; simp
    rw [e]
    exact mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le

/-- The epoch grows by at most one per step when the steps are at most `1 < 2 log 2`. -/
private theorem ae_epoch_succ (T : Track l) {k j : ℕ} (hs : ∀ j < k, T.s j < T.s (j + 1))
    (hmesh : ∀ j < k, T.s (j + 1) - T.s j ≤ 1) (hj : j < k) :
    T.epoch (j + 1) ≤ T.epoch j + 1 := by
  have hl2 : 1 ≤ 2 * Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2); norm_num at this; linarith
  have hl : 0 < 2 * Real.log 2 := by linarith
  have h0 : T.s 0 ≤ T.s j := ae_mono T hs 0 j (Nat.zero_le _) hj.le
  have hx : 0 ≤ (T.s j - T.s 0) / (2 * Real.log 2) := div_nonneg (by linarith) hl.le
  have hm := hmesh j hj
  unfold Track.epoch
  rw [← Nat.floor_add_one hx]
  refine Nat.floor_le_floor ?_
  rw [div_add_one hl.ne', div_le_div_iff_of_pos_right hl]
  linarith

/-- Epochs are monotone along the nodes `0 … k`. -/
private theorem ae_epoch_le (T : Track l) {k i j : ℕ} (hs : ∀ j < k, T.s j < T.s (j + 1))
    (hij : i ≤ j) (hjk : j ≤ k) : T.epoch i ≤ T.epoch j :=
  ae_epoch_mono T (ae_mono T hs i j hij hjk)

/-- The nodes in `(q, p]` where the epoch changes number at most `epoch p − epoch q`. -/
private theorem ae_count_ep (T : Track l) {k q p : ℕ} (hs : ∀ j < k, T.s j < T.s (j + 1))
    (hpk : p ≤ k) :
    ((Finset.Ioc q p).filter fun j => T.epoch (j - 1) ≠ T.epoch j).card ≤
      T.epoch p - T.epoch q := by
  rw [← Nat.card_Ico]
  refine Finset.card_le_card_of_injOn (fun j => T.epoch (j - 1)) (fun j hj => ?_) ?_
  · simp only [Finset.coe_filter, Finset.mem_Ioc, Set.mem_ofPred_eq] at hj
    simp only [Finset.coe_Ico, Set.mem_Ico]
    have h1 := ae_epoch_le T hs (i := q) (j := j - 1) (by omega) (by omega)
    have h2 := ae_epoch_le T hs (i := j - 1) (j := j) (by omega) (by omega)
    have h3 := ae_epoch_le T hs (i := j) (j := p) hj.1.2 hpk
    omega
  · intro i hi j hj hij
    simp only [Finset.coe_filter, Finset.mem_Ioc, Set.mem_ofPred_eq] at hi hj
    simp only at hij
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have h1 := ae_epoch_le T hs (i := i - 1) (j := i) (by omega) (by omega)
      have h2 := ae_epoch_le T hs (i := i) (j := j - 1) (by omega) (by omega)
      omega
    · have h1 := ae_epoch_le T hs (i := j - 1) (j := j) (by omega) (by omega)
      have h2 := ae_epoch_le T hs (i := j) (j := i - 1) (by omega) (by omega)
      omega

/-- A finite set of nodes whose times lie in `[α, β]` with gaps at least `d₀ > 0` has at most
`1 + (β − α)/d₀` elements. -/
private theorem ae_card_le (t : ℕ → ℝ) {d₀ : ℝ} (hd₀ : 0 < d₀) (A : Finset ℕ)
    (hgap : ∀ i ∈ A, ∀ j ∈ A, i < j → d₀ ≤ t j - t i) (α β : ℝ)
    (hA : ∀ i ∈ A, α ≤ t i ∧ t i ≤ β) (hαβ : α ≤ β) :
    (A.card : ℝ) ≤ 1 + (β - α) / d₀ := by
  classical
  suffices H : ∀ β, (∀ i ∈ A, α ≤ t i ∧ t i ≤ β) → α ≤ β + d₀ →
      (A.card : ℝ) ≤ 1 + (β - α) / d₀ from H β hA (by linarith)
  clear hA hαβ β
  induction A using Finset.induction_on_max with
  | empty =>
    intro β _ h
    simp only [Finset.card_empty, Nat.cast_zero]
    have : -1 ≤ (β - α) / d₀ := by rw [le_div_iff₀ hd₀]; linarith
    linarith
  | insert a A hlt ih =>
    intro β hβ _
    have ha : a ∉ A := fun h => lt_irrefl a (hlt a h)
    have hgA : ∀ i ∈ A, ∀ j ∈ A, i < j → d₀ ≤ t j - t i := fun i hi j hj =>
      hgap i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
    have hta := hβ a (Finset.mem_insert_self a A)
    have h1 := ih hgA (t a - d₀) (fun i hi => ⟨(hβ i (Finset.mem_insert_of_mem hi)).1, by
      have := hgap i (Finset.mem_insert_of_mem hi) a (Finset.mem_insert_self a A) (hlt i hi)
      linarith⟩) (by linarith)
    rw [Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    have e : 1 + (t a - d₀ - α) / d₀ + 1 = 1 + (t a - α) / d₀ := by field_simp; ring
    have h2 : (t a - α) / d₀ ≤ (β - α) / d₀ := div_le_div_of_nonneg_right (by linarith) hd₀.le
    linarith

/-- A step of a piece ends less than `2 log 2 + 1 ≤ 3` after the start of the piece. -/
private theorem ae_piece_len (T : Track l) {k p j : ℕ} (hs : ∀ j < k, T.s j < T.s (j + 1))
    (hmesh : ∀ j < k, T.s (j + 1) - T.s j ≤ 1) (h : j ∈ T.pieceSteps k p) :
    T.s p ≤ T.s j ∧ T.s (j + 1) - T.s p ≤ 3 := by
  obtain ⟨hjk, hpj, -⟩ := (ae_mem_steps T).1 h
  have hep := (ae_piece T h).1
  have h0p := ae_mono T hs 0 p (Nat.zero_le _) (by omega)
  have h0j := ae_mono T hs 0 j (Nat.zero_le _) hjk.le
  have hp := ae_epoch_spec T p h0p
  have hj := ae_epoch_spec T j h0j
  rw [hep] at hj
  have hl : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); norm_num at this; linarith
  have := hmesh j hjk
  refine ⟨ae_mono T hs p j hpj hjk.le, ?_⟩
  nlinarith

/-- `∑_{i ∈ S} (s_{i+1} − s_i) ≤ s_e − s_p` for `S ⊆ [p, e)` and increasing node times. -/
private theorem ae_tele (T : Track l) {k p e : ℕ} (hs : ∀ j < k, T.s j < T.s (j + 1))
    (hek : e ≤ k) (S : Finset ℕ) (hS : S ⊆ Finset.Ico p e) (hpe : p ≤ e) :
    ∑ i ∈ S, (T.s (i + 1) - T.s i) ≤ T.s e - T.s p := by
  calc _ ≤ ∑ i ∈ Finset.Ico p e, (T.s (i + 1) - T.s i) :=
        Finset.sum_le_sum_of_subset_of_nonneg hS fun i hi _ => by
          have := hs i (by rw [Finset.mem_Ico] at hi; omega)
          linarith
    _ = T.s e - T.s p := by
        rw [Finset.sum_Ico_eq_sub _ hpe, Finset.sum_range_sub, Finset.sum_range_sub]
        ring

/-- The total length of a piece is at most `3`. -/
private theorem ae_piece_total (T : Track l) {k p : ℕ} (hs : ∀ j < k, T.s j < T.s (j + 1))
    (hmesh : ∀ j < k, T.s (j + 1) - T.s j ≤ 1) :
    ∑ i ∈ T.pieceSteps k p, (T.s (i + 1) - T.s i) ≤ 3 := by
  rcases (T.pieceSteps k p).eq_empty_or_nonempty with he | hne
  · rw [he, Finset.sum_empty]; norm_num
  obtain ⟨e, he, hsup⟩ := Finset.exists_mem_eq_sup _ hne id
  have hle : ∀ i ∈ T.pieceSteps k p, i ≤ e := fun i hi => by
    have := Finset.le_sup (f := id) hi
    rw [hsup] at this
    exact this
  obtain ⟨hek, hpe, -⟩ := (ae_mem_steps T).1 he
  have := ae_tele T hs (p := p) (e := e + 1) (by omega) _ (fun i hi => by
    obtain ⟨-, hpi, -⟩ := (ae_mem_steps T).1 hi
    exact Finset.mem_Ico.2 ⟨hpi, Nat.lt_succ_of_le (hle i hi)⟩) (by omega)
  exact this.trans (ae_piece_len T hs hmesh he).2

/-- Inside a piece: `|z_j(u)_a − U_a| ≤ |z_p(s_p)_a − U_a| + ∑_{i ∈ piece} ∫ |ż_i(t)_a| dt`. -/
private theorem ae_piece_pt (T : Track l) {k p j : ℕ} (hs : ∀ j < k, T.s j < T.s (j + 1))
    (z : ℕ → ℝ → Site l → ℝ) (hz : T.Admissible k z) (hj : j ∈ T.pieceSteps k p) {u : ℝ}
    (hu : u ∈ Set.Icc (T.s j) (T.s (j + 1))) (U : Site l → ℝ) (a : Site l) :
    |z j u a - U a| ≤ |z p (T.s p) a - U a| +
      ∑ i ∈ T.pieceSteps k p, ∫ t in T.s i..T.s (i + 1), |deriv (z i) t a| := by
  obtain ⟨hjk, hpj, -⟩ := (ae_mem_steps T).1 hj
  have hnr := (ae_piece T hj).2
  set g : ℕ → ℝ := fun i => ∫ t in T.s i..T.s (i + 1), |deriv (z i) t a| with hg
  have hg0 : ∀ i, i < k → 0 ≤ g i := fun i hi =>
    intervalIntegral.integral_nonneg (hs i hi).le fun _ _ => abs_nonneg _
  -- the nodes of the piece up to `j`
  have hnode : ∀ i, p ≤ i → i ≤ j →
      |z i (T.s i) a - z p (T.s p) a| ≤ ∑ i' ∈ Finset.Ico p i, g i' := by
    intro i hpi hij
    induction i with
    | zero =>
      obtain rfl : p = 0 := by omega
      simp
    | succ i ih =>
      rcases Nat.lt_or_ge i p with h | h
      · obtain rfl : p = i + 1 := by omega
        simp
      · have hc : z i (T.s (i + 1)) = z (i + 1) (T.s (i + 1)) := by
          have := hz.2 (i + 1) (by omega) (by omega)
          rw [Nat.add_sub_cancel,
            ite_eq_right_iff.2 (fun hr => absurd hr (hnr (i + 1) (by omega) hij))] at this
          · exact this
        have hstep := ae_ftc_coord (z i) (hs i (by omega)) (hz.1 i (by omega))
          (x := T.s (i + 1)) ⟨(hs i (by omega)).le, le_rfl⟩ a
        rw [Finset.sum_Ico_succ_top h]
        have := ih h (by omega)
        rw [← hc]
        calc |z i (T.s (i + 1)) a - z p (T.s p) a| ≤
              |z i (T.s (i + 1)) a - z i (T.s i) a| + |z i (T.s i) a - z p (T.s p) a| := by
              have := abs_add_le (z i (T.s (i + 1)) a - z i (T.s i) a)
                (z i (T.s i) a - z p (T.s p) a)
              ring_nf at this ⊢
              linarith
          _ ≤ _ := by linarith
  have h1 := hnode j hpj le_rfl
  have h2 := ae_ftc_coord (z j) (hs j hjk) (hz.1 j hjk) hu a
  have hsub : Finset.Ico p (j + 1) ⊆ T.pieceSteps k p := fun i hi => by
    rw [Finset.mem_Ico] at hi
    refine (ae_mem_steps T).2 ⟨by omega, hi.1, fun i' hi' => ?_⟩
    obtain ⟨-, -, hn⟩ := (ae_mem_steps T).1 hj
    exact hn i' (Finset.mem_Ioc.2 ⟨(Finset.mem_Ioc.1 hi').1, by
      have := (Finset.mem_Ioc.1 hi').2; omega⟩)
  have h3 : ∑ i ∈ Finset.Ico p (j + 1), g i ≤ ∑ i ∈ T.pieceSteps k p, g i :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun i hi _ =>
      hg0 i ((ae_mem_steps T).1 hi).1
  rw [Finset.sum_Ico_succ_top (by omega)] at h3
  have h2' : |z j u a - z j (T.s j) a| ≤ g j := h2
  have h4 : |z j u a - z p (T.s p) a| ≤
      |z j u a - z j (T.s j) a| + |z j (T.s j) a - z p (T.s p) a| := by
    calc _ = |(z j u a - z j (T.s j) a) + (z j (T.s j) a - z p (T.s p) a)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  have h5 : |z j u a - U a| ≤ |z j u a - z p (T.s p) a| + |z p (T.s p) a - U a| := by
    calc _ = |(z j u a - z p (T.s p) a) + (z p (T.s p) a - U a)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  linarith

/-- `∑_a c(a) (∑_{i ∈ piece} ∫ |ż_i(t)_a|)² ≤ L ∑_{i ∈ piece} ∫ ∑_a c(a) ż_i(t)_a²` with `L` the
length of the piece. -/
private theorem ae_piece_sq (T : Track l) {k p : ℕ} (hs : ∀ j < k, T.s j < T.s (j + 1))
    (z : ℕ → ℝ → Site l → ℝ) (hz : T.Admissible k z) (c : Site l → ℝ) (hc : ∀ a, 0 ≤ c a) :
    ∑ a, c a * (∑ i ∈ T.pieceSteps k p, ∫ t in T.s i..T.s (i + 1), |deriv (z i) t a|) ^ 2 ≤
      (∑ i ∈ T.pieceSteps k p, (T.s (i + 1) - T.s i)) *
        ∑ i ∈ T.pieceSteps k p, ∫ t in T.s i..T.s (i + 1), ∑ a, c a * deriv (z i) t a ^ 2 := by
  have hik : ∀ i ∈ T.pieceSteps k p, i < k := fun i hi => ((ae_mem_steps T).1 hi).1
  have hpt : ∀ a, (∑ i ∈ T.pieceSteps k p, ∫ t in T.s i..T.s (i + 1), |deriv (z i) t a|) ^ 2 ≤
      (∑ i ∈ T.pieceSteps k p, (T.s (i + 1) - T.s i)) *
        ∑ i ∈ T.pieceSteps k p, ∫ t in T.s i..T.s (i + 1), deriv (z i) t a ^ 2 := fun a =>
    ae_sum_cs _ _ _ _
      (fun i hi => intervalIntegral.integral_nonneg (hs i (hik i hi)).le fun _ _ => abs_nonneg _)
      (fun i hi => by have := hs i (hik i hi); linarith)
      (fun i hi => intervalIntegral.integral_nonneg (hs i (hik i hi)).le fun _ _ => sq_nonneg _)
      (fun i hi => ae_coord_cs (z i) (hs i (hik i hi)) (hz.1 i (hik i hi)) a)
  have hL : 0 ≤ ∑ i ∈ T.pieceSteps k p, (T.s (i + 1) - T.s i) :=
    Finset.sum_nonneg fun i hi => by have := hs i (hik i hi); linarith
  calc _ ≤ ∑ a, c a * ((∑ i ∈ T.pieceSteps k p, (T.s (i + 1) - T.s i)) *
        ∑ i ∈ T.pieceSteps k p, ∫ t in T.s i..T.s (i + 1), deriv (z i) t a ^ 2) :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hpt a) (hc a)
    _ = (∑ i ∈ T.pieceSteps k p, (T.s (i + 1) - T.s i)) *
        ∑ i ∈ T.pieceSteps k p, ∑ a, ∫ t in T.s i..T.s (i + 1), c a * deriv (z i) t a ^ 2 := by
        conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp_rw [intervalIntegral.integral_const_mul]
        rw [← Finset.mul_sum]
        ring
    _ = _ := by
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [intervalIntegral.integral_finsetSum fun a _ =>
          ((ae_ii_coord (z i) (hs i (hik i hi)) (hz.1 i (hik i hi)) a).2.const_mul (c a))]

end EpochPieces

/-! ### The recursion over the pieces -/

section EpochRecursion

/-- `𝒟_c(x + y) ≤ 2𝒟_c(x) + 2𝒟_c(y)` for `c ≥ 0`. -/
private theorem ae_form_add (G : CellGrid l) (c x y : Site l → ℝ) (hc : ∀ a, 0 ≤ c a) :
    G.form c (x + y) ≤ 2 * G.form c x + 2 * G.form c y := by
  classical
  have hmean : ∀ I, G.cellMean c (x + y) I = G.cellMean c x I + G.cellMean c y I := by
    intro I
    simp only [CellGrid.cellMean, ← add_div, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> simp [mul_add]
  have e : ∀ f : Site l → ℝ, G.form c f = (∑ a, c a * (f a - G.cellMean c f (G.cell a)) ^ 2) +
      ∑ I, ∑ I', if G.Adj I I' then (G.cellMean c f I - G.cellMean c f I') ^ 2 else 0 :=
    fun f => rfl
  rw [e, e, e]
  simp only [hmean, Pi.add_apply]
  have h1 : (∑ a, c a * (x a + y a - (G.cellMean c x (G.cell a) + G.cellMean c y (G.cell a))) ^ 2)
      ≤ 2 * (∑ a, c a * (x a - G.cellMean c x (G.cell a)) ^ 2) +
        2 * ∑ a, c a * (y a - G.cellMean c y (G.cell a)) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    nlinarith [mul_nonneg (hc a) (sq_nonneg ((x a - G.cellMean c x (G.cell a)) -
      (y a - G.cellMean c y (G.cell a))))]
  have h2 : (∑ I, ∑ I', if G.Adj I I' then (G.cellMean c x I + G.cellMean c y I -
      (G.cellMean c x I' + G.cellMean c y I')) ^ 2 else 0) ≤
      2 * (∑ I, ∑ I', if G.Adj I I' then (G.cellMean c x I - G.cellMean c x I') ^ 2 else 0) +
        2 * ∑ I, ∑ I', if G.Adj I I' then (G.cellMean c y I - G.cellMean c y I') ^ 2 else 0 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun I _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun I' _ => ?_
    split_ifs
    · nlinarith [sq_nonneg ((G.cellMean c x I - G.cellMean c x I') -
        (G.cellMean c y I - G.cellMean c y I'))]
    · simp
  linarith

/-- Unrolling `Y_p ≤ e^{Φ_p − Φ_{q(p)}} Y_{q(p)} + β_p` along the previous starts `q(p)`:
`Y_p ≤ ∑_{q ≤ p} e^{Φ_p − Φ_q} β_q`. -/
private theorem ae_unroll (PS : Finset ℕ) (h0 : 0 ∈ PS) (prev : ℕ → ℕ)
    (hprev : ∀ p ∈ PS, 0 < p → prev p ∈ PS ∧ prev p < p ∧ ∀ i ∈ PS, i < p → i ≤ prev p)
    (Y β Φ : ℕ → ℝ) (hY0 : Y 0 ≤ β 0)
    (hstep : ∀ p ∈ PS, 0 < p → Y p ≤ Real.exp (Φ p - Φ (prev p)) * Y (prev p) + β p) :
    ∀ p ∈ PS, Y p ≤ ∑ q ∈ PS.filter (· ≤ p), Real.exp (Φ p - Φ q) * β q := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
  intro hp
  rcases Nat.eq_zero_or_pos p with rfl | hp0
  · have : PS.filter (· ≤ 0) = {0} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_singleton, Nat.le_zero]
      constructor
      · exact fun h => h.2
      · rintro rfl; exact ⟨h0, rfl⟩
    rw [this, Finset.sum_singleton, sub_self, Real.exp_zero, one_mul]
    exact hY0
  · obtain ⟨hq, hqp, hmax⟩ := hprev p hp hp0
    have IH := ih (prev p) hqp hq
    have hset : PS.filter (· ≤ p) = insert p (PS.filter (· ≤ prev p)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hi, hip⟩
        rcases hip.lt_or_eq with h | h
        · exact Or.inr ⟨hi, hmax i hi h⟩
        · exact Or.inl h
      · rintro (rfl | ⟨hi, hiq⟩)
        · exact ⟨hp, le_rfl⟩
        · exact ⟨hi, by omega⟩
    have hnot : p ∉ PS.filter (· ≤ prev p) := by
      simp only [Finset.mem_filter, not_and, not_le]
      exact fun _ => hqp
    rw [hset, Finset.sum_insert hnot, sub_self, Real.exp_zero, one_mul]
    calc Y p ≤ Real.exp (Φ p - Φ (prev p)) * Y (prev p) + β p := hstep p hp hp0
      _ ≤ Real.exp (Φ p - Φ (prev p)) *
            (∑ q ∈ PS.filter (· ≤ prev p), Real.exp (Φ (prev p) - Φ q) * β q) + β p := by
          gcongr
      _ = _ := by
          rw [Finset.mul_sum, add_comm]
          congr 1
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [← mul_assoc, ← Real.exp_add]
          ring_nf

/-- `∑_{x ∈ X} r^{N(x)} ≤ 1/(1 − r)` for `0 ≤ r < 1` and `N` injective on `X`. -/
private theorem ae_geom (X : Finset ℕ) (N : ℕ → ℕ) (hN : Set.InjOn N X) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) : ∑ x ∈ X, r ^ N x ≤ 1 / (1 - r) := by
  classical
  rw [show ∑ x ∈ X, r ^ N x = ∑ i ∈ X.image N, r ^ i from (Finset.sum_image hN).symm]
  have hB : X.image N ⊆ Finset.range ((X.image N).sup id + 1) := fun i hi =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  calc _ ≤ ∑ i ∈ Finset.range ((X.image N).sup id + 1), r ^ i :=
        Finset.sum_le_sum_of_subset_of_nonneg hB fun _ _ _ => pow_nonneg hr0 _
    _ ≤ 1 / (1 - r) := by
        have h := geom_sum_mul r ((X.image N).sup id + 1)
        rw [le_div_iff₀ (by linarith), mul_comm]
        have : 0 ≤ r ^ ((X.image N).sup id + 1) := pow_nonneg hr0 _
        nlinarith

/-- The Schur test for the unrolled recursion: from `Y_p ≤ ∑_{q ≤ p} e^{C₀ − c₀N(q, p)} β_q`
with `N(·, p)` and `N(q, ·)` injective, `∑ Y_p² ≤ (e^{C₀}/(1 − e^{−c₀}))² ∑ β_q²`. -/
private theorem ae_schur (PS : Finset ℕ) (Y β : ℕ → ℝ) (N : ℕ → ℕ → ℕ) {C₀ c₀ : ℝ}
    (hc₀ : 0 < c₀) (hY0 : ∀ p ∈ PS, 0 ≤ Y p) (hβ : ∀ p ∈ PS, 0 ≤ β p)
    (hY : ∀ p ∈ PS, Y p ≤ ∑ q ∈ PS.filter (· ≤ p), Real.exp (C₀ - c₀ * N q p) * β q)
    (hinj1 : ∀ p ∈ PS, Set.InjOn (fun q => N q p) (PS.filter (· ≤ p)))
    (hinj2 : ∀ q ∈ PS, Set.InjOn (fun p => N q p) (PS.filter (q ≤ ·))) :
    ∑ p ∈ PS, Y p ^ 2 ≤ (Real.exp C₀ / (1 - Real.exp (-c₀))) ^ 2 * ∑ q ∈ PS, β q ^ 2 := by
  set r := Real.exp (-c₀) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by rw [hr, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  have h1r : 0 < 1 - r := by linarith
  set S := Real.exp C₀ / (1 - r) with hS
  have hS0 : 0 ≤ S := div_nonneg (Real.exp_pos _).le h1r.le
  have hw : ∀ q p, Real.exp (C₀ - c₀ * N q p) = Real.exp C₀ * r ^ N q p := fun q p => by
    rw [hr, ← Real.exp_natCast_mul, ← Real.exp_add]
    ring_nf
  have hsum1 : ∀ p ∈ PS, ∑ q ∈ PS.filter (· ≤ p), Real.exp (C₀ - c₀ * N q p) ≤ S := fun p hp => by
    simp_rw [hw]
    rw [← Finset.mul_sum, hS, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (ae_geom _ (fun q => N q p) (hinj1 p hp) hr0 hr1)
      (Real.exp_pos _).le
  have hsum2 : ∀ q ∈ PS, ∑ p ∈ PS.filter (q ≤ ·), Real.exp (C₀ - c₀ * N q p) ≤ S := fun q hq => by
    simp_rw [hw]
    rw [← Finset.mul_sum, hS, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (ae_geom _ (fun p => N q p) (hinj2 q hq) hr0 hr1)
      (Real.exp_pos _).le
  have hpt : ∀ p ∈ PS, Y p ^ 2 ≤
      S * ∑ q ∈ PS.filter (· ≤ p), Real.exp (C₀ - c₀ * N q p) * β q ^ 2 := fun p hp => by
    have hβ' : ∀ q ∈ PS.filter (· ≤ p), 0 ≤ β q := fun q hq => hβ q (Finset.mem_filter.1 hq).1
    have hcs := ae_sum_cs (PS.filter (· ≤ p)) (fun q => Real.exp (C₀ - c₀ * N q p) * β q)
      (fun q => Real.exp (C₀ - c₀ * N q p)) (fun q => Real.exp (C₀ - c₀ * N q p) * β q ^ 2)
      (fun q hq => mul_nonneg (Real.exp_pos _).le (hβ' q hq)) (fun q _ => (Real.exp_pos _).le)
      (fun q _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (fun q _ => le_of_eq (by ring))
    calc Y p ^ 2 ≤ (∑ q ∈ PS.filter (· ≤ p), Real.exp (C₀ - c₀ * N q p) * β q) ^ 2 :=
          pow_le_pow_left₀ (hY0 p hp) (hY p hp) 2
      _ ≤ _ := hcs.trans (mul_le_mul_of_nonneg_right (hsum1 p hp)
          (Finset.sum_nonneg fun q _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)))
  calc ∑ p ∈ PS, Y p ^ 2 ≤ ∑ p ∈ PS,
        S * ∑ q ∈ PS.filter (· ≤ p), Real.exp (C₀ - c₀ * N q p) * β q ^ 2 :=
        Finset.sum_le_sum hpt
    _ = S * ∑ q ∈ PS, ∑ p ∈ PS.filter (q ≤ ·), Real.exp (C₀ - c₀ * N q p) * β q ^ 2 := by
        rw [← Finset.mul_sum]
        congr 1
        refine Finset.sum_comm' fun p q => ?_
        simp only [Finset.mem_filter]
        tauto
    _ ≤ S * ∑ q ∈ PS, S * β q ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q hq => ?_) hS0
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hsum2 q hq) (sq_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, ← mul_assoc, sq]

/-- One piece of the recursion of §6.2.3: from the start `q` of a piece to the start `p` of the
next one, by the transport bound, (6.9) at a return `p`, and the change of target `U → V`. -/
private theorem ae_rec (T : Track l) {k : ℕ} {η mlo : ℝ} (lam : ℕ → ℝ) (lp : ℝ)
    (hs : ∀ j < k, T.s j < T.s (j + 1))
    (hM : ∀ j ≤ k, (T.dat j).IsMarkov ∧ (T.pre j).IsMarkov) (hcons : T.Consistent)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hmd : T.MassDrift η k) (hmlo : 0 < mlo)
    (z : ℕ → ℝ → Site l → ℝ) (hz : T.Admissible k z) (U V : Site l → ℝ) {p q : ℕ}
    (hpk : p < k) (hqp : q < p) (hnone : ∀ i ∈ T.ret, ¬ (q < i ∧ i < p))
    (hlp : lp = if p ∈ T.ret then lam p else 0)
    (hJ : p ∈ T.ret → (∀ I, mlo ≤ (T.grid p).cellMass (T.dat p).c I) ∧ 0 ≤ lam p ∧
      lam p ≤ Real.sqrt mlo / 2 ∧ ∀ I, Real.sqrt (∑ a, if (T.grid p).cell a = I then
        (Real.sqrt ((T.dat p).c a) - Real.sqrt ((T.pre p).c a)) ^ 2 else 0) ≤ lam p) :
    Real.sqrt ((T.dat p).sqNorm (z p (T.s p) - V)) ≤
      (1 + 2 * lp / Real.sqrt mlo) * (Real.exp (η / 2 - (1 - η) * (T.s p - T.s q) / 2) *
          Real.sqrt ((T.dat q).sqNorm (z q (T.s q) - U)) +
        ∑ j ∈ Finset.Ico q p, ∫ u in T.s j..T.s (j + 1),
          Real.exp (η / 2 - (1 - η) * (T.s p - u) / 2) *
            Real.sqrt ((T.dat j).sqNorm (deriv (z j) u))) +
      2 * lp * Real.sqrt ((T.grid p).oscSq U) + Real.sqrt ((T.dat p).sqNorm (U - V)) := by
  have hT := spatial_massTransport T k q p hqp hpk.le hs hM hη hη1 hmd hnone z hz U
  have hX : Real.sqrt ((T.dat p).sqNorm (z p (T.s p) - U)) ≤
      (1 + 2 * lp / Real.sqrt mlo) * Real.sqrt ((T.pre p).sqNorm (z (p - 1) (T.s p) - U)) +
        2 * lp * Real.sqrt ((T.grid p).oscSq U) := by
    by_cases hr : p ∈ T.ret
    · obtain ⟨hmass, hl0, hl1, hamp⟩ := hJ hr
      have hjmp := hz.2 p (by omega) hpk
      simp only [hr, ↓reduceIte] at hjmp hlp
      rw [hlp]
      rw [hjmp]
      exact (spatial_jumpDist (T.grid p) (T.pre p) (T.dat p) mlo (lam p) hmlo
        (hM p hpk.le).2.1 (hM p hpk.le).1.1 hmass hl0 hl1 hamp U (z p (T.s p))).1
    · have hjmp := hz.2 p (by omega) hpk
      simp only [hr, ↓reduceIte] at hjmp hlp
      rw [hlp]
      rw [hjmp, hcons p hr]
      simp
  have hY : Real.sqrt ((T.dat p).sqNorm (z p (T.s p) - V)) ≤
      Real.sqrt ((T.dat p).sqNorm (z p (T.s p) - U)) +
        Real.sqrt ((T.dat p).sqNorm (U - V)) := by
    have := ae_wnorm_add (T.dat p).c (z p (T.s p) - U) (U - V) fun a => (hM p hpk.le).1.1 a |>.le
    simp only [SpatialData.sqNorm, Pi.sub_apply] at this ⊢
    refine le_of_eq_of_le ?_ this
    congr 1
    exact Finset.sum_congr rfl fun a _ => by ring
  have hlp0 : 0 ≤ lp := by
    rw [hlp]; split_ifs with hr
    · exact (hJ hr).2.1
    · exact le_rfl
  have hfac : 0 ≤ 1 + 2 * lp / Real.sqrt mlo := by positivity
  have := mul_le_mul_of_nonneg_left hT hfac
  linarith

/-- The exponent along a run of pieces (§6.2.3): with `w_j = η/2 + 2λ_j/√m₋` at the piece
starts in `(q, p]` (`λ_j = 0` off the returns) and `N` their number,
`∑ w_j − (1 − η)(s_p − s_q)/2 ≤ 2 − N/(4K)`, `K = 1 + 1/d₀`. -/
private theorem ae_decay (T : Track l) {k : ℕ} {m κm κp d₀ Λ η mlo : ℝ} (lam : ℕ → ℝ)
    (hd₀ : 0 < d₀) (hmlo : 0 < mlo) (hs : ∀ j < k, T.s j < T.s (j + 1)) (hη : 0 ≤ η)
    (hηc : η ≤ 1 / (8 * (1 + 1 / d₀)) ∨ (T.ret = ∅ ∧ η ≤ 1 / 4))
    (hR : T.Returns m κm κp d₀ Λ lam k) (hΛ : Λ ≤ Real.sqrt mlo / 2)
    {q p : ℕ} (hqp : q ≤ p) (hpk : p < k) :
    (∑ j ∈ Finset.Ioc q p, if j ∈ T.pieceStarts k then
        η / 2 + 2 * (if j ∈ T.ret then lam j else 0) / Real.sqrt mlo else 0) -
      (1 - η) * (T.s p - T.s q) / 2 ≤
      2 - (((Finset.Ioc q p).filter (· ∈ T.pieceStarts k)).card : ℝ) / (4 * (1 + 1 / d₀)) := by
  classical
  obtain ⟨hRet, hgap, hsumΛ⟩ := hR
  set F := (Finset.Ioc q p).filter (· ∈ T.pieceStarts k) with hF
  set K := 1 + 1 / d₀ with hK
  have hK1 : 1 ≤ K := by rw [hK]; have : 0 < 1 / d₀ := by positivity
                         linarith
  have hsm := Real.sqrt_pos.2 hmlo
  have hΔ : 0 ≤ T.s p - T.s q := by linarith [ae_mono T hs q p hqp hpk.le]
  -- the weights of the returns
  have hlam0 : ∀ j ∈ T.ret, 0 < j → j ≤ k → 0 ≤ lam j := fun j hj hj0 hjk =>
    (Real.sqrt_nonneg _).trans (((hRet j hj hj0 hjk).2).1 ((T.grid j).cell 0))
  have hsumF : ∑ j ∈ F, (if j ∈ T.ret then lam j else 0) ≤ Λ := by
    rw [← Finset.sum_filter]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j hj _ => ?_)
      hsumΛ
    · simp only [Finset.mem_filter, hF, Finset.mem_Ioc] at hj ⊢
      exact ⟨hj.2, by omega, by omega⟩
    · simp only [Finset.mem_filter] at hj
      exact hlam0 j hj.1 hj.2.1 hj.2.2
  have hS : (∑ j ∈ Finset.Ioc q p, if j ∈ T.pieceStarts k then
        η / 2 + 2 * (if j ∈ T.ret then lam j else 0) / Real.sqrt mlo else 0) =
      η / 2 * F.card + 2 / Real.sqrt mlo * ∑ j ∈ F, (if j ∈ T.ret then lam j else 0) := by
    rw [← Finset.sum_filter, ← hF, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun j _ => by ring
  -- the epoch changes in `(q, p]`
  have hep : (((Finset.Ioc q p).filter fun j => T.epoch (j - 1) ≠ T.epoch j).card : ℝ) ≤
      (T.s p - T.s q) + 1 := by
    have h1 := ae_count_ep T hs (q := q) hpk.le
    have hle := ae_epoch_le T hs hqp hpk.le
    have hsq := ae_epoch_spec T q (ae_mono T hs 0 q (Nat.zero_le _) (by omega))
    have hsp := ae_epoch_spec T p (ae_mono T hs 0 p (Nat.zero_le _) hpk.le)
    have hl2 : 1 ≤ 2 * Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2); norm_num at this
      linarith
    have h2 : ((T.epoch p - T.epoch q : ℕ) : ℝ) ≤ (T.s p - T.s q) + 1 := by
      rw [Nat.cast_sub hle]
      have : 2 * Real.log 2 * ((T.epoch p : ℝ) - T.epoch q - 1) < T.s p - T.s q := by nlinarith
      have h3 : (T.epoch p : ℝ) - T.epoch q - 1 ≤
          2 * Real.log 2 * ((T.epoch p : ℝ) - T.epoch q - 1) ∨
          (T.epoch p : ℝ) - T.epoch q - 1 < 0 := by
        by_cases h : 0 ≤ (T.epoch p : ℝ) - T.epoch q - 1
        · left; nlinarith
        · right; linarith
      rcases h3 with h3 | h3 <;> linarith
    exact (Nat.cast_le.2 h1).trans h2
  have hsub : F ⊆ ((Finset.Ioc q p).filter fun j => T.epoch (j - 1) ≠ T.epoch j) ∪
      (Finset.Ioc q p).filter (· ∈ T.ret) := fun j hj => by
    simp only [hF, Finset.mem_filter, Finset.mem_Ioc] at hj
    obtain ⟨⟨hqj, hjp⟩, hps⟩ := hj
    obtain ⟨-, h0 | h1 | h2⟩ := (ae_mem_starts T).1 hps
    · omega
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨hqj, hjp⟩, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨hqj, hjp⟩, h2⟩)
  have hcard : (F.card : ℝ) ≤
      (((Finset.Ioc q p).filter fun j => T.epoch (j - 1) ≠ T.epoch j).card : ℝ) +
        ((Finset.Ioc q p).filter (· ∈ T.ret)).card := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hN0 : (0 : ℝ) ≤ F.card := Nat.cast_nonneg _
  rw [hS]
  rcases hηc with h1 | ⟨h0, h1⟩
  · -- with returns: `η ≤ 1/(8K)`
    have hret : (((Finset.Ioc q p).filter (· ∈ T.ret)).card : ℝ) ≤ 1 + (T.s p - T.s q) / d₀ :=
      ae_card_le T.s hd₀ _ (fun i hi j hj hij => hgap i (Finset.mem_filter.1 hi).2 j
        (Finset.mem_filter.1 hj).2 hij) (T.s q) (T.s p) (fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_Ioc] at hi
          exact ⟨ae_mono T hs q i hi.1.1.le (by omega), ae_mono T hs i p hi.1.2 hpk.le⟩)
        (by linarith)
    have hN : (F.card : ℝ) ≤ 2 + K * (T.s p - T.s q) := by
      rw [hK]; have : (T.s p - T.s q) / d₀ = 1 / d₀ * (T.s p - T.s q) := by ring
      linarith
    have hlm : 2 / Real.sqrt mlo * ∑ j ∈ F, (if j ∈ T.ret then lam j else 0) ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one hsm]; linarith
    have hηK : η * (8 * K) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at h1
    have hη8 : η ≤ 1 / 8 := by nlinarith
    generalize hL : ∑ j ∈ F, (if j ∈ T.ret then lam j else 0) = L at hlm
    generalize hΔ' : T.s p - T.s q = Δ at hN hΔ
    generalize hN' : (F.card : ℝ) = N at hN hN0
    have hK0 : 0 < K := by linarith
    have e1 : η * N ≤ N / (8 * K) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have e2 : N / (4 * K) + N / (8 * K) ≤ 3 / 4 + 3 / 8 * Δ := by
      rw [div_add_div _ _ (by positivity) (by positivity), div_le_iff₀ (by positivity)]
      nlinarith
    have e3 : (1 - η) * Δ ≥ 7 / 8 * Δ := by nlinarith
    have e4 : 0 ≤ N / (8 * K) := by positivity
    linarith
  · -- without returns: `η ≤ 1/4`
    have hret0 : ((Finset.Ioc q p).filter (· ∈ T.ret)) = ∅ := by
      rw [h0]; simp
    rw [hret0, Finset.card_empty, Nat.cast_zero, add_zero] at hcard
    have hlm : ∑ j ∈ F, (if j ∈ T.ret then lam j else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [h0]; simp
    rw [hlm, mul_zero, add_zero]
    have hN : (F.card : ℝ) ≤ 1 + (T.s p - T.s q) := by linarith
    have h4 : (F.card : ℝ) / (4 * K) ≤ F.card / 4 :=
      div_le_div_of_nonneg_left hN0 (by norm_num) (by linarith)
    nlinarith

/-- The step integrals `∫ ‖ż‖²` are nonnegative, and the incoming energy and their sum are at
most the action. -/
private theorem ae_action (T : Track l) {k : ℕ} (hs : ∀ j < k, T.s j < T.s (j + 1))
    (hM : ∀ j ≤ k, (T.dat j).IsMarkov ∧ (T.pre j).IsMarkov) (z : ℕ → ℝ → Site l → ℝ)
    (hE0 : 0 ≤ (T.dat 0).energy (z 0 (T.s 0))) :
    (∀ j < k, 0 ≤ ∫ u in T.s j..T.s (j + 1), (T.dat j).sqNorm (deriv (z j) u)) ∧
      (T.dat 0).energy (z 0 (T.s 0)) ≤ T.action k z ∧
      ∑ j ∈ Finset.range k, ∫ u in T.s j..T.s (j + 1), (T.dat j).sqNorm (deriv (z j) u) ≤
        T.action k z := by
  have hB : ∀ j < k, 0 ≤ ∫ u in T.s j..T.s (j + 1), (T.dat j).sqNorm (deriv (z j) u) :=
    fun j hj => intervalIntegral.integral_nonneg (hs j hj).le fun u _ =>
      Finset.sum_nonneg fun a _ => mul_nonneg ((hM j hj.le).1.1 a).le (sq_nonneg _)
  have hS : 0 ≤ ∑ j ∈ Finset.range k, ∫ u in T.s j..T.s (j + 1),
      (T.dat j).sqNorm (deriv (z j) u) :=
    Finset.sum_nonneg fun j hj => hB j (Finset.mem_range.1 hj)
  have e : T.action k z = (T.dat 0).energy (z 0 (T.s 0)) +
      ∑ j ∈ Finset.range k, ∫ u in T.s j..T.s (j + 1), (T.dat j).sqNorm (deriv (z j) u) := rfl
  exact ⟨hB, by linarith, by linarith⟩

/-- Sums over pairwise disjoint families of steps are at most the sum over all steps. -/
private theorem ae_disj_sum (X : Finset ℕ) (t : ℕ → Finset ℕ) (k : ℕ) (B : ℕ → ℝ)
    (hB : ∀ j < k, 0 ≤ B j) (hdisj : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → Disjoint (t x) (t y))
    (hsub : ∀ x ∈ X, t x ⊆ Finset.range k) :
    ∑ x ∈ X, ∑ j ∈ t x, B j ≤ ∑ j ∈ Finset.range k, B j := by
  classical
  rw [← Finset.sum_biUnion fun x hx y hy hxy => hdisj x hx y hy hxy]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset.2 hsub) fun j hj _ =>
    hB j (Finset.mem_range.1 hj)

/-- Dropping the left end of `(a, c]` past a member `b` of `S` lowers the count of `S`. -/
private theorem ae_count_left (S : Finset ℕ) {a b c : ℕ} (hab : a < b) (hbc : b ≤ c) (hb : b ∈ S) :
    ((Finset.Ioc b c).filter (· ∈ S)).card < ((Finset.Ioc a c).filter (· ∈ S)).card := by
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun x hx => ?_).2 ⟨b, ?_, ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_Ioc] at hx ⊢
    exact ⟨⟨by omega, hx.1.2⟩, hx.2⟩
  · simp only [Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨⟨hab, hbc⟩, hb⟩
  · simp

/-- Extending the right end of `(a, b]` to a member `c > b` of `S` raises the count of `S`. -/
private theorem ae_count_right (S : Finset ℕ) {a b c : ℕ} (hab : a ≤ b) (hbc : b < c)
    (hc : c ∈ S) :
    ((Finset.Ioc a b).filter (· ∈ S)).card < ((Finset.Ioc a c).filter (· ∈ S)).card := by
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun x hx => ?_).2 ⟨c, ?_, ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_Ioc] at hx ⊢
    exact ⟨⟨hx.1.1, by omega⟩, hx.2⟩
  · simp only [Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨⟨by omega, le_rfl⟩, hc⟩
  · simp only [Finset.mem_filter, Finset.mem_Ioc]
    omega

/-- `(a + b + c)² ≤ 3(a² + b² + c²)`. -/
private theorem ae_sq3 (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]

/-- The transported velocity term over the steps `[q, p)` of one piece of length `≤ 3`:
`(∑_j ∫ e^{η/2 − (1−η)(s_p − u)/2} ‖ż‖) ² ≤ 3e^{1/4} ∑_j ∫ ‖ż‖²` for `0 ≤ η ≤ 1/4`. -/
private theorem ae_Ibound (T : Track l) {k q p : ℕ} {η : ℝ} (hs : ∀ j < k, T.s j < T.s (j + 1))
    (hη : η ≤ 1 / 4) (z : ℕ → ℝ → Site l → ℝ) (hz : T.Admissible k z)
    (hM : ∀ j ≤ k, (T.dat j).IsMarkov ∧ (T.pre j).IsMarkov)
    (hqp : q < p) (hpk : p ≤ k) (hlen : T.s p - T.s q ≤ 3) :
    0 ≤ (∑ j ∈ Finset.Ico q p, ∫ u in T.s j..T.s (j + 1),
        Real.exp (η / 2 - (1 - η) * (T.s p - u) / 2) *
          Real.sqrt ((T.dat j).sqNorm (deriv (z j) u))) ∧
    (∑ j ∈ Finset.Ico q p, ∫ u in T.s j..T.s (j + 1),
        Real.exp (η / 2 - (1 - η) * (T.s p - u) / 2) *
          Real.sqrt ((T.dat j).sqNorm (deriv (z j) u))) ^ 2 ≤
      3 * Real.exp (1 / 4) *
        ∑ j ∈ Finset.Ico q p, ∫ u in T.s j..T.s (j + 1), (T.dat j).sqNorm (deriv (z j) u) := by
  have hjk : ∀ j ∈ Finset.Ico q p, j < k := fun j hj => by rw [Finset.mem_Ico] at hj; omega
  set g : ℕ → ℝ := fun j => ∫ u in T.s j..T.s (j + 1),
    Real.sqrt ((T.dat j).sqNorm (deriv (z j) u)) with hg
  have hg0 : ∀ j ∈ Finset.Ico q p, 0 ≤ g j := fun j hj =>
    intervalIntegral.integral_nonneg (hs j (hjk j hj)).le fun u _ => Real.sqrt_nonneg _
  have hI0 : ∀ j ∈ Finset.Ico q p, 0 ≤ ∫ u in T.s j..T.s (j + 1),
      Real.exp (η / 2 - (1 - η) * (T.s p - u) / 2) *
        Real.sqrt ((T.dat j).sqNorm (deriv (z j) u)) := fun j hj =>
    intervalIntegral.integral_nonneg (hs j (hjk j hj)).le fun u _ =>
      mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
  have hle : ∀ j ∈ Finset.Ico q p, (∫ u in T.s j..T.s (j + 1),
      Real.exp (η / 2 - (1 - η) * (T.s p - u) / 2) *
        Real.sqrt ((T.dat j).sqNorm (deriv (z j) u))) ≤ Real.exp (1 / 8) * g j := by
    intro j hj
    have hj' := hjk j hj
    have hab := hs j hj'
    have hjp : j + 1 ≤ p := by rw [Finset.mem_Ico] at hj; omega
    have hsp : T.s (j + 1) ≤ T.s p := ae_mono T hs (j + 1) p hjp hpk
    rw [hg]
    simp only
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab.le ?_ ?_ fun u hu => ?_
    · exact ae_ii_norm (z j) hab (hz.1 j hj') _ (by fun_prop) (T.dat j).c
    · exact ae_ii_norm (z j) hab (hz.1 j hj') _ continuous_const (T.dat j).c
    · refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Real.sqrt_nonneg _)
      have h1 : 0 ≤ (1 - η) * (T.s p - u) := mul_nonneg (by linarith) (by linarith [hu.2])
      linarith
  have hS0 : 0 ≤ ∑ j ∈ Finset.Ico q p, g j := Finset.sum_nonneg hg0
  have hIle : (∑ j ∈ Finset.Ico q p, ∫ u in T.s j..T.s (j + 1),
      Real.exp (η / 2 - (1 - η) * (T.s p - u) / 2) *
        Real.sqrt ((T.dat j).sqNorm (deriv (z j) u))) ≤
      Real.exp (1 / 8) * ∑ j ∈ Finset.Ico q p, g j := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hle
  have hIp := Finset.sum_nonneg hI0
  refine ⟨hIp, ?_⟩
  have hcs : (∑ j ∈ Finset.Ico q p, g j) ^ 2 ≤
      (∑ j ∈ Finset.Ico q p, (T.s (j + 1) - T.s j)) *
        ∑ j ∈ Finset.Ico q p, ∫ u in T.s j..T.s (j + 1), (T.dat j).sqNorm (deriv (z j) u) :=
    ae_sum_cs _ _ _ _ hg0 (fun j hj => by linarith [hs j (hjk j hj)])
      (fun j hj => intervalIntegral.integral_nonneg (hs j (hjk j hj)).le fun u _ =>
        Finset.sum_nonneg fun a _ => mul_nonneg ((hM j (hjk j hj).le).1.1 a).le (sq_nonneg _))
      (fun j hj => ae_norm_cs (z j) (hs j (hjk j hj)) (hz.1 j (hjk j hj)) (T.dat j).c
        fun a => ((hM j (hjk j hj).le).1.1 a).le)
  have hL : ∑ j ∈ Finset.Ico q p, (T.s (j + 1) - T.s j) ≤ 3 :=
    (ae_tele T hs hpk _ subset_rfl hqp.le).trans hlen
  have hB0 : 0 ≤ ∑ j ∈ Finset.Ico q p, ∫ u in T.s j..T.s (j + 1),
      (T.dat j).sqNorm (deriv (z j) u) :=
    Finset.sum_nonneg fun j hj => intervalIntegral.integral_nonneg (hs j (hjk j hj)).le
      fun u _ => Finset.sum_nonneg fun a _ =>
        mul_nonneg ((hM j (hjk j hj).le).1.1 a).le (sq_nonneg _)
  have he : Real.exp (1 / 8) ^ 2 = Real.exp (1 / 4) := by
    rw [sq, ← Real.exp_add]; norm_num
  calc _ ≤ (Real.exp (1 / 8) * ∑ j ∈ Finset.Ico q p, g j) ^ 2 := pow_le_pow_left₀ hIp hIle 2
    _ = Real.exp (1 / 4) * (∑ j ∈ Finset.Ico q p, g j) ^ 2 := by rw [mul_pow, he]
    _ ≤ Real.exp (1 / 4) * (3 * ∑ j ∈ Finset.Ico q p, ∫ u in T.s j..T.s (j + 1),
          (T.dat j).sqNorm (deriv (z j) u)) := by
        refine mul_le_mul_of_nonneg_left (hcs.trans ?_) (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_right hL hB0
    _ = _ := by ring

/-- The distances at the piece starts (§6.2.3, proof of (6.12)):
`∑_{p} ‖z_p(s_p) − u_{m(p)}↑‖²_{s_p} ≤ CA_t(z)` over the piece starts `p`, `m(p)` the epoch of `p`,
once `η ≤ 1/(8(1 + 1/d₀))` and `Λ ≤ √m₋/2` (or, without returns, `η ≤ 1/4`). -/
private theorem ae_Ysum (κm κp mlo mhi bin Bin J0 J60 d₀ : ℝ)
    (hκ : 0 < κm ∧ κm ≤ 1 / 4 ∧ 4 ≤ κp)
    (hm : 0 < mlo ∧ mlo ≤ mhi) (hb : 0 < bin ∧ bin ≤ Bin) (hd₀ : 0 < d₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (l : ℕ) [NeZero l] (T : Track l) (m η Λ : ℝ) (lam : ℕ → ℝ) (k n : ℕ),
      T.Consistent → 0 < k → (∀ j < k, T.s j < T.s (j + 1)) →
      (∀ j < k, T.s (j + 1) - T.s j ≤ 1) →
      T.BasicHyp m κm κp mlo mhi bin Bin J0 J60 k → 0 ≤ η →
      (η ≤ 1 / (8 * (1 + 1 / d₀)) ∨ (T.ret = ∅ ∧ η ≤ 1 / 4)) → T.MassDrift η k →
      0 ≤ Λ → Λ ≤ Real.sqrt mlo / 2 → T.Returns m κm κp d₀ Λ lam k →
      ellAt m (T.s 0) ≤ (l : ℝ) / 2 ^ n → (l : ℝ) / 2 ^ n < 2 * ellAt m (T.s 0) →
      ∀ z : ℕ → ℝ → Site l → ℝ, T.Admissible k z →
        ∑ p ∈ T.pieceStarts k,
          (T.dat p).sqNorm (z p (T.s p) - T.epochField n (T.epoch p) (z 0 (T.s 0))) ≤
            C * T.action k z := by
  classical
  obtain ⟨C1, hC1, h1core⟩ := ae_core κm κp mlo mhi bin hκ hm hb.1 1
  obtain ⟨Cc, hCc, hcoarse⟩ := ae_coarse κm κp mlo mhi bin hκ hm hb.1
  obtain ⟨Cd, hCd, hdet⟩ := interp_detail_sq
  have hmlo := hm.1
  have hmhi : 0 < mhi := hm.1.trans_le hm.2
  set K := 1 + 1 / d₀ with hK
  have hK1 : 1 ≤ K := by
    rw [hK]; have : 0 < 1 / d₀ := by positivity
    linarith
  set c₀ := 1 / (4 * K) with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  have hr1 : 0 < 1 - Real.exp (-c₀) := by
    have : Real.exp (-c₀) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
    linarith
  set Kβ := Cc + 36 * Real.exp (1 / 4) + 3 * mlo * C1 + 12 * mhi * Cd * Cc with hKβ
  have hKβ0 : 0 < Kβ := by positivity
  refine ⟨(Real.exp 2 / (1 - Real.exp (-c₀))) ^ 2 * Kβ, by positivity, ?_⟩
  intro l _ T m η Λ lam k n hcons hk hs hmesh hB hη0 hηc hmd hΛ0 hΛ hR hn1 hn2 z hz
  have hM := hB.1
  have hmass := hB.2.1
  have hsm := Real.sqrt_pos.2 hmlo
  have hη14 : η ≤ 1 / 4 := by
    rcases hηc with h | h
    · have : 1 / (8 * K) ≤ 1 / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    · exact h.2
  have hη1 : η ≤ 1 := by linarith
  -- the incoming energy and the action
  obtain ⟨f, hf⟩ : ∃ f, z 0 (T.s 0) = f := ⟨_, rfl⟩
  have hco := hcoarse l T m Bin J0 J60 k n hs hB hn1 hn2 f
  have hS0 : 0 ≤ ∑ a, (T.dat 0).c a *
      (f a - interpLift l n (interpCoarse l n (T.dat 0).c f) a) ^ 2 :=
    Finset.sum_nonneg fun a _ => mul_nonneg ((hM 0 (Nat.zero_le _)).1.1 a).le (sq_nonneg _)
  have hgx0 := ae_gx_nonneg (interpCoarse l n (T.dat 0).c f)
  have hE0 : 0 ≤ (T.dat 0).energy f := by
    by_contra h
    have : Cc * (T.dat 0).energy f < 0 := mul_neg_of_pos_of_neg hCc (not_le.1 h)
    linarith
  obtain ⟨hBj, hEA, hBA⟩ := ae_action T hs hM z (by rw [hf]; exact hE0)
  rw [hf] at hEA
  obtain ⟨B, hBdef⟩ : ∃ B : ℕ → ℝ,
      B = fun j => ∫ u in T.s j..T.s (j + 1), (T.dat j).sqNorm (deriv (z j) u) := ⟨_, rfl⟩
  have hB0 : ∀ j < k, 0 ≤ B j := fun j hj => by rw [hBdef]; exact hBj j hj
  have hBA' : ∑ j ∈ Finset.range k, B j ≤ T.action k z := by rw [hBdef]; exact hBA
  -- the weights of the returns
  have hlam0 : ∀ j ∈ T.ret, 0 < j → j ≤ k → 0 ≤ lam j := fun j hj hj0 hjk =>
    (Real.sqrt_nonneg _).trans (((hR.1 j hj hj0 hjk).2).1 ((T.grid j).cell 0))
  obtain ⟨lp, hlp⟩ : ∃ lp : ℕ → ℝ, lp = fun j => if j ∈ T.ret then lam j else 0 := ⟨_, rfl⟩
  have hlpsum : ∀ X ⊆ T.pieceStarts k, (∀ j ∈ X, 0 < j) → ∑ j ∈ X, lp j ≤ Λ := by
    intro X hX hX0
    rw [hlp]
    simp only
    rw [← Finset.sum_filter]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j hj _ => ?_)
      hR.2.2
    · simp only [Finset.mem_filter] at hj ⊢
      exact ⟨hj.2, hX0 j hj.1, ((ae_mem_starts T).1 (hX hj.1)).1.le⟩
    · simp only [Finset.mem_filter] at hj
      exact hlam0 j hj.1 hj.2.1 hj.2.2
  have hlp0 : ∀ j ∈ T.pieceStarts k, 0 < j → 0 ≤ lp j := fun j hj hj0 => by
    rw [hlp]; simp only; split_ifs with h
    · exact hlam0 j h hj0 ((ae_mem_starts T).1 hj).1.le
    · exact le_rfl
  have hlp1 : ∀ j ∈ T.pieceStarts k, 0 < j → lp j ≤ Real.sqrt mlo / 2 := fun j hj hj0 => by
    have := hlpsum {j} (by simpa using hj) (by simpa using hj0)
    rw [Finset.sum_singleton] at this
    linarith
  -- the previous piece start
  have hprev : ∀ p ∈ T.pieceStarts k, 0 < p →
      actionEpoch_start T k (p - 1) ∈ T.pieceStarts k ∧ actionEpoch_start T k (p - 1) < p ∧
        (∀ i ∈ T.pieceStarts k, i < p → i ≤ actionEpoch_start T k (p - 1)) ∧
        p - 1 ∈ T.pieceSteps k (actionEpoch_start T k (p - 1)) := fun p hp hp0 => by
    have hpk := ((ae_mem_starts T).1 hp).1
    obtain ⟨h1, h2, h3, h4⟩ := ae_start_spec T (k := k) (j := p - 1) (by omega)
    exact ⟨h1, by omega, fun i hi hip => h4 i hi (by omega), h3⟩
  have h0 : 0 ∈ T.pieceStarts k := (ae_mem_starts T).2 ⟨hk, Or.inl rfl⟩
  -- the objects of the recursion
  obtain ⟨U, hU⟩ : ∃ U : ℕ → Site l → ℝ, U = fun M => T.epochField n M f := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → ℝ,
      Y = fun p => Real.sqrt ((T.dat p).sqNorm (z p (T.s p) - U (T.epoch p))) := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I : ℕ → ℝ, I = fun p => ∑ j ∈ Finset.Ico (actionEpoch_start T k (p - 1)) p,
      ∫ u in T.s j..T.s (j + 1), Real.exp (η / 2 - (1 - η) * (T.s p - u) / 2) *
        Real.sqrt ((T.dat j).sqNorm (deriv (z j) u)) := ⟨_, rfl⟩
  obtain ⟨Om, hOm⟩ : ∃ Om : ℕ → ℝ,
      Om = fun p => (T.grid p).oscSq (U (T.epoch (actionEpoch_start T k (p - 1)))) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ → ℝ, D = fun p =>
      (T.dat p).sqNorm (U (T.epoch (actionEpoch_start T k (p - 1))) - U (T.epoch p)) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℝ, β = fun p => if p = 0 then Y 0 else
      (1 + 2 * lp p / Real.sqrt mlo) * I p + 2 * lp p * Real.sqrt (Om p) + Real.sqrt (D p) :=
    ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℕ → ℝ, w = fun j => if j ∈ T.pieceStarts k then
      η / 2 + 2 * lp j / Real.sqrt mlo else 0 := ⟨_, rfl⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℕ → ℝ,
      Φ = fun p => (∑ j ∈ Finset.Ioc 0 p, w j) - (1 - η) * (T.s p - T.s 0) / 2 := ⟨_, rfl⟩
  have hΦd : ∀ q p, q ≤ p → Φ p - Φ q =
      (∑ j ∈ Finset.Ioc q p, w j) - (1 - η) * (T.s p - T.s q) / 2 := fun q p hqp => by
    rw [hΦ]; simp only
    rw [← Finset.sum_Ioc_consecutive w (Nat.zero_le q) hqp]
    ring
  have hI0 : ∀ p ∈ T.pieceStarts k, 0 ≤ I p := fun p hp => by
    rw [hI]; simp only
    refine Finset.sum_nonneg fun j hj => ?_
    have hjk : j < k := by
      have := ((ae_mem_starts T).1 hp).1; rw [Finset.mem_Ico] at hj; omega
    exact intervalIntegral.integral_nonneg (hs j hjk).le fun u _ =>
      mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
  -- one step of the recursion
  have hstep : ∀ p ∈ T.pieceStarts k, 0 < p →
      Y p ≤ Real.exp (Φ p - Φ (actionEpoch_start T k (p - 1))) *
        Y (actionEpoch_start T k (p - 1)) + β p := by
    intro p hp hp0
    obtain ⟨hq, hqp, hmax, -⟩ := hprev p hp hp0
    set q := actionEpoch_start T k (p - 1) with hqdef
    have hpk := ((ae_mem_starts T).1 hp).1
    have hnone : ∀ i ∈ T.ret, ¬ (q < i ∧ i < p) := fun i hi hiq => by
      have := hmax i ((ae_mem_starts T).2 ⟨by omega, Or.inr (Or.inr hi)⟩) hiq.2
      omega
    have hJ : p ∈ T.ret → (∀ I, mlo ≤ (T.grid p).cellMass (T.dat p).c I) ∧ 0 ≤ lam p ∧
        lam p ≤ Real.sqrt mlo / 2 ∧ ∀ I, Real.sqrt (∑ a, if (T.grid p).cell a = I then
          (Real.sqrt ((T.dat p).c a) - Real.sqrt ((T.pre p).c a)) ^ 2 else 0) ≤ lam p := by
      intro hr
      obtain ⟨hcomp, hamp, -⟩ := hR.1 p hr hp0 hpk.le
      have h1 := hlp1 p hp hp0
      rw [hlp] at h1; simp only [hr, ↓reduceIte] at h1
      exact ⟨fun I => (hmass p hpk.le _ hcomp I).1, hlam0 p hr hp0 hpk.le, h1, hamp⟩
    have hrec := ae_rec T lam (lp p) hs hM hcons hη0 hη1 hmd hmlo z hz (U (T.epoch q))
      (U (T.epoch p)) hpk hqp hnone (by rw [hlp]) hJ
    have hw1 : ∑ j ∈ Finset.Ioc q p, w j = η / 2 + 2 * lp p / Real.sqrt mlo := by
      rw [Finset.sum_eq_single p (fun j hj hjp => ?_) (fun h => absurd
        (Finset.mem_Ioc.2 ⟨hqp, le_rfl⟩) h), hw]
      · simp only [hp, ↓reduceIte]
      · rw [hw]; simp only
        rw [ite_eq_right_iff.2]
        intro hj'
        exfalso
        rw [Finset.mem_Ioc] at hj
        have := hmax j hj' (lt_of_le_of_ne hj.2 hjp)
        omega
    have hexp : (1 + 2 * lp p / Real.sqrt mlo) * Real.exp (η / 2 - (1 - η) * (T.s p - T.s q) / 2)
        ≤ Real.exp (Φ p - Φ q) := by
      rw [hΦd q p hqp.le, hw1, show η / 2 + 2 * lp p / Real.sqrt mlo - (1 - η) * (T.s p - T.s q) / 2
        = 2 * lp p / Real.sqrt mlo + (η / 2 - (1 - η) * (T.s p - T.s q) / 2) by ring, Real.exp_add]
      exact mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp (2 * lp p / Real.sqrt mlo)])
        (Real.exp_pos _).le
    have hY0 : 0 ≤ Y q := by rw [hY]; exact Real.sqrt_nonneg _
    have hβp : β p = (1 + 2 * lp p / Real.sqrt mlo) * I p + 2 * lp p * Real.sqrt (Om p) +
        Real.sqrt (D p) := by rw [hβ]; simp only [hp0.ne', ↓reduceIte]
    rw [hβp]
    have e1 : Y p = Real.sqrt ((T.dat p).sqNorm (z p (T.s p) - U (T.epoch p))) := by rw [hY]
    have e2 : Y q = Real.sqrt ((T.dat q).sqNorm (z q (T.s q) - U (T.epoch q))) := by rw [hY]
    have e3 : I p = ∑ j ∈ Finset.Ico q p, ∫ u in T.s j..T.s (j + 1),
        Real.exp (η / 2 - (1 - η) * (T.s p - u) / 2) *
          Real.sqrt ((T.dat j).sqNorm (deriv (z j) u)) := by rw [hI]
    have e4 : Om p = (T.grid p).oscSq (U (T.epoch q)) := by rw [hOm]
    have e5 : D p = (T.dat p).sqNorm (U (T.epoch q) - U (T.epoch p)) := by rw [hD]
    rw [← e2, ← e3, ← e4, ← e5] at hrec
    rw [e1]
    have := mul_le_mul_of_nonneg_right hexp hY0
    calc _ ≤ _ := hrec
      _ = (1 + 2 * lp p / Real.sqrt mlo) * Real.exp (η / 2 - (1 - η) * (T.s p - T.s q) / 2) *
            Y q + ((1 + 2 * lp p / Real.sqrt mlo) * I p + 2 * lp p * Real.sqrt (Om p) +
            Real.sqrt (D p)) := by ring
      _ ≤ _ := by linarith
  have hsq : ∀ j ≤ k, ∀ g : Site l → ℝ, 0 ≤ (T.dat j).sqNorm g := fun j hj g =>
    Finset.sum_nonneg fun a _ => mul_nonneg ((hM j hj).1.1 a).le (sq_nonneg _)
  set PS := T.pieceStarts k with hPS
  have hPSk : ∀ p ∈ PS, p < k := fun p hp => ((ae_mem_starts T).1 hp).1
  -- the unrolled recursion
  have hβ0 : ∀ p ∈ PS, 0 ≤ β p := fun p hp => by
    rw [hβ]
    simp only
    split_ifs with h
    · rw [hY]; exact Real.sqrt_nonneg _
    · have h1 := hlp0 p hp (Nat.pos_of_ne_zero h)
      have h2 := hI0 p hp
      have h3 : 0 ≤ 2 * lp p / Real.sqrt mlo := div_nonneg (by linarith) hsm.le
      exact add_nonneg (add_nonneg (mul_nonneg (by linarith) h2)
        (mul_nonneg (by linarith) (Real.sqrt_nonneg _))) (Real.sqrt_nonneg _)
  have hunroll := ae_unroll PS h0 (fun p => actionEpoch_start T k (p - 1))
    (fun p hp hp0 => ⟨(hprev p hp hp0).1, (hprev p hp hp0).2.1, (hprev p hp hp0).2.2.1⟩)
    Y β Φ (by rw [hβ]; simp) hstep
  set N : ℕ → ℕ → ℕ := fun q p => ((Finset.Ioc q p).filter (· ∈ PS)).card with hN
  have hdec : ∀ q ∈ PS, ∀ p ∈ PS, q ≤ p → Φ p - Φ q ≤ 2 - c₀ * N q p := by
    intro q _ p hp hqp
    rw [hΦd q p hqp]
    have h := ae_decay T lam hd₀ hmlo hs hη0 hηc hR hΛ hqp (hPSk p hp)
    have e : ∑ j ∈ Finset.Ioc q p, w j = ∑ j ∈ Finset.Ioc q p, if j ∈ T.pieceStarts k then
        η / 2 + 2 * (if j ∈ T.ret then lam j else 0) / Real.sqrt mlo else 0 :=
      Finset.sum_congr rfl fun j _ => by rw [hw, hlp]
    have e2 : c₀ * (N q p : ℝ) = (N q p : ℝ) / (4 * (1 + 1 / d₀)) := by rw [hc₀, hK]; ring
    rw [e, e2]
    exact h
  have hYb : ∀ p ∈ PS, Y p ≤ ∑ q ∈ PS.filter (· ≤ p), Real.exp (2 - c₀ * N q p) * β q :=
    fun p hp => (hunroll p hp).trans (Finset.sum_le_sum fun q hq => by
      obtain ⟨hq1, hq2⟩ := Finset.mem_filter.1 hq
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (hdec q hq1 p hp hq2)) (hβ0 q hq1))
  have hinj1 : ∀ p ∈ PS, Set.InjOn (fun q => N q p) (PS.filter (· ≤ p)) := by
    intro p _ q1 hq1 q2 hq2 he
    obtain ⟨hq1, hq1p⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hq1)
    obtain ⟨hq2, hq2p⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hq2)
    simp only at he
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := ae_count_left PS h hq2p hq2; rw [hN] at he; simp only at he; omega
    · have := ae_count_left PS h hq1p hq1; rw [hN] at he; simp only at he; omega
  have hinj2 : ∀ q ∈ PS, Set.InjOn (fun p => N q p) (PS.filter (q ≤ ·)) := by
    intro q _ p1 hp1 p2 hp2 he
    obtain ⟨hp1, hp1q⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hp1)
    obtain ⟨hp2, hp2q⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hp2)
    simp only at he
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := ae_count_right PS hp1q h hp2; rw [hN] at he; simp only at he; omega
    · have := ae_count_right PS hp2q h hp1; rw [hN] at he; simp only at he; omega
  have hschur := ae_schur PS Y β N hc₀0 (fun p _ => by rw [hY]; exact Real.sqrt_nonneg _) hβ0
    hYb hinj1 hinj2
  -- the sources
  set u := interpCoarse l n (T.dat 0).c f with hu
  set A : ℕ → ℝ := fun J => ∑ q : Site (2 ^ (n - J)), interpA n u J q ^ 2 with hA
  have hA0 : ∀ J, 0 ≤ A J := fun J => Finset.sum_nonneg fun q _ => sq_nonneg _
  set e : ℕ → ℕ := fun p => T.epoch (actionEpoch_start T k (p - 1)) with he
  set gD : ℕ → ℝ := fun p => if e p < T.epoch p then A (e p) else 0 with hgD
  set X := PS.erase 0 with hX
  have hXmem : ∀ p ∈ X, p ∈ PS ∧ 0 < p := fun p hp =>
    ⟨Finset.mem_of_mem_erase hp, Nat.pos_of_ne_zero (Finset.ne_of_mem_erase hp)⟩
  -- facts about one piece
  have hpiece : ∀ p ∈ X, T.epoch (actionEpoch_start T k (p - 1)) ≤ T.epoch p ∧
      T.epoch p ≤ T.epoch (actionEpoch_start T k (p - 1)) + 1 ∧
      T.epoch (p - 1) = T.epoch (actionEpoch_start T k (p - 1)) ∧
      T.s p - T.s (actionEpoch_start T k (p - 1)) ≤ 3 := by
    intro p hp
    obtain ⟨hpPS, hp0⟩ := hXmem p hp
    have hpk := hPSk p hpPS
    obtain ⟨-, hqp, -, hsteps⟩ := hprev p hpPS hp0
    have h1 := (ae_piece T hsteps).1
    have h2 := ae_epoch_succ T hs hmesh (j := p - 1) (by omega)
    rw [show p - 1 + 1 = p by omega] at h2
    have h3 := (ae_piece_len T hs hmesh hsteps).2
    rw [show p - 1 + 1 = p by omega] at h3
    exact ⟨ae_epoch_le T hs hqp.le hpk.le, by omega, h1, h3⟩
  have hβp : ∀ p ∈ X, β p ^ 2 ≤ 36 * Real.exp (1 / 4) *
      (∑ j ∈ Finset.Ico (actionEpoch_start T k (p - 1)) p, B j) +
      12 * (Real.sqrt mlo / 2) * C1 * (T.dat 0).energy f * lp p + 12 * mhi * gD p := by
    intro p hp
    obtain ⟨hpPS, hp0⟩ := hXmem p hp
    have hpk := hPSk p hpPS
    obtain ⟨-, hqp, -, -⟩ := hprev p hpPS hp0
    obtain ⟨hpe1, hpe2, -, hlen⟩ := hpiece p hp
    set q := actionEpoch_start T k (p - 1) with hq
    have hlp0' := hlp0 p hpPS hp0
    have hlp1' := hlp1 p hpPS hp0
    have ha0 : 0 ≤ 2 * lp p / Real.sqrt mlo := div_nonneg (by linarith) hsm.le
    have ha1 : 2 * lp p / Real.sqrt mlo ≤ 1 := by
      rw [div_le_one hsm]; linarith
    -- the velocity term
    obtain ⟨hIp0, hIp⟩ := ae_Ibound T hs hη14 z hz hM hqp hpk.le hlen
    have hIeq : I p = ∑ j ∈ Finset.Ico q p, ∫ u in T.s j..T.s (j + 1),
        Real.exp (η / 2 - (1 - η) * (T.s p - u) / 2) *
          Real.sqrt ((T.dat j).sqNorm (deriv (z j) u)) := by rw [hI]
    have hBeq : ∑ j ∈ Finset.Ico q p, B j = ∑ j ∈ Finset.Ico q p, ∫ u in T.s j..T.s (j + 1),
        (T.dat j).sqNorm (deriv (z j) u) := by rw [hBdef]
    rw [← hIeq, ← hBeq] at hIp
    rw [← hIeq] at hIp0
    -- the oscillation term
    have hOm0 : 0 ≤ Om p := by
      rw [hOm]; exact Finset.sum_nonneg fun I _ => sq_nonneg _
    have hOm : lp p ^ 2 * Om p ≤ lp p * (Real.sqrt mlo / 2) * (C1 * (T.dat 0).energy f) := by
      by_cases hr : p ∈ T.ret
      · obtain ⟨hcomp, -, -⟩ := hR.1 p hr hp0 hpk.le
        have hosc := (h1core l T m Bin J0 J60 k n hs hB hn1 hn2 f p (T.epoch q) hpk.le hpe1
          hpe2 (T.grid p) hcomp).2.1
        have e4 : Om p = (T.grid p).oscSq (T.epochField n (T.epoch q) f) := by rw [hOm, hU]
        rw [← e4] at hosc
        calc lp p ^ 2 * Om p = lp p * (lp p * Om p) := by ring
          _ ≤ lp p * ((Real.sqrt mlo / 2) * Om p) := by
              gcongr
          _ ≤ lp p * ((Real.sqrt mlo / 2) * (C1 * (T.dat 0).energy f)) := by
              gcongr
          _ = _ := by ring
      · have : lp p = 0 := by rw [hlp]; simp [hr]
        rw [this]; simp
    -- the change of epoch
    have hD0 : 0 ≤ D p := by rw [hD]; exact hsq p hpk.le _
    have hDle : D p ≤ 4 * mhi * gD p := by
      rcases hpe1.lt_or_eq with hlt | heq
      · have hJ1 : T.epoch p = T.epoch q + 1 := by omega
        obtain ⟨-, -, -, hMn, -, -, hGM⟩ := ae_setup T ⟨hκ.2.1, hκ.2.2⟩ hs hB hn1 hn2 hpk.le
        rw [hJ1] at hMn hGM
        have hst := ae_step n (T.epoch q) (by omega) (T.dat p).c
          (fun a => ((hM p hpk.le).1.1 a).le) mhi (fun I => (hmass p hpk.le _ hGM I).2.1) u
        have e5 : D p = ∑ a, (T.dat p).c a * (interpLift l n (interpU n u (T.epoch q)) a -
            interpLift l n (interpU n u (T.epoch q + 1)) a) ^ 2 := by
          rw [hD, hU]
          change (T.dat p).sqNorm (T.epochField n (T.epoch q) f - T.epochField n (T.epoch p) f) = _
          rw [hJ1]; rfl
        have e6 : gD p = A (T.epoch q) := by
          rw [hgD]; simp only [he, ← hq, hlt, ↓reduceIte]
        rw [e5, e6]
        exact hst
      · have : D p = 0 := by
          have e : D p = (T.dat p).sqNorm (U (T.epoch q) - U (T.epoch p)) := by rw [hD]
          rw [e, heq, sub_self]
          simp [SpatialData.sqNorm]
        rw [this]
        have : 0 ≤ gD p := by rw [hgD]; simp only; split_ifs <;> simp [hA0]
        positivity
    -- assembling
    have hβeq : β p = (1 + 2 * lp p / Real.sqrt mlo) * I p + 2 * lp p * Real.sqrt (Om p) +
        Real.sqrt (D p) := by rw [hβ]; simp only [hp0.ne', ↓reduceIte]
    rw [hβeq]
    refine (ae_sq3 _ _ _).trans ?_
    have hx : ((1 + 2 * lp p / Real.sqrt mlo) * I p) ^ 2 ≤ 4 * I p ^ 2 := by
      rw [mul_pow]
      have : (1 + 2 * lp p / Real.sqrt mlo) ^ 2 ≤ 4 := by
        calc _ ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
          _ = 4 := by norm_num
      exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
    have hy : (2 * lp p * Real.sqrt (Om p)) ^ 2 = 4 * (lp p ^ 2 * Om p) := by
      rw [mul_pow, Real.sq_sqrt hOm0]; ring
    have hv : Real.sqrt (D p) ^ 2 = D p := Real.sq_sqrt hD0
    rw [hy, hv]
    generalize ((1 + 2 * lp p / Real.sqrt mlo) * I p) ^ 2 = X2 at hx ⊢
    generalize I p ^ 2 = I2 at hx hIp ⊢
    generalize lp p ^ 2 * Om p = L2 at hOm ⊢
    linarith
  -- summing the sources
  have hsumI : ∑ p ∈ X, ∑ j ∈ Finset.Ico (actionEpoch_start T k (p - 1)) p, B j ≤
      ∑ j ∈ Finset.range k, B j := by
    refine ae_disj_sum X (fun p => Finset.Ico (actionEpoch_start T k (p - 1)) p) k B hB0 ?_ ?_
    · intro p1 hp1 p2 hp2 hne
      obtain ⟨hp1PS, hp10⟩ := hXmem p1 hp1
      obtain ⟨hp2PS, hp20⟩ := hXmem p2 hp2
      refine Finset.disjoint_left.2 fun j hj1 hj2 => ?_
      rw [Finset.mem_Ico] at hj1 hj2
      rcases lt_or_gt_of_ne hne with h | h
      · have := (hprev p2 hp2PS hp20).2.2.1 p1 hp1PS h
        omega
      · have := (hprev p1 hp1PS hp10).2.2.1 p2 hp2PS h
        omega
    · intro p hp j hj
      rw [Finset.mem_Ico] at hj
      exact Finset.mem_range.2 (by have := hPSk p (hXmem p hp).1; omega)
  have hsumL : ∑ p ∈ X, lp p ≤ Λ := hlpsum X (Finset.erase_subset _ _) fun p hp => (hXmem p hp).2
  have hsumD : ∑ p ∈ X, gD p ≤ ∑ J ∈ Finset.range n, A J := by
    rw [hgD]
    simp only
    rw [← Finset.sum_filter]
    have hinj : Set.InjOn e (X.filter fun p => e p < T.epoch p) := by
      intro p1 hp1 p2 hp2 heq
      obtain ⟨hp1, hc1⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hp1)
      obtain ⟨hp2, hc2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hp2)
      by_contra hne
      have key : ∀ a ∈ X, ∀ b ∈ X, a < b → e a < T.epoch a → e a < e b := by
        intro a ha b hb hab hca
        obtain ⟨-, -, hb3, -⟩ := hpiece b hb
        have hbk := hPSk b (hXmem b hb).1
        have := ae_epoch_le T hs (i := a) (j := b - 1) (by omega) (by omega)
        simp only [he] at hca ⊢
        omega
      rcases lt_or_gt_of_ne hne with h | h
      · have := key p1 hp1 p2 hp2 h hc1; omega
      · have := key p2 hp2 p1 hp1 h hc2; omega
    rw [← Finset.sum_image hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun J hJ => ?_) fun J _ _ => hA0 J
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hJ
    obtain ⟨hpX, hc⟩ := Finset.mem_filter.1 hp
    obtain ⟨-, -, -, hMn, -, -, -⟩ := ae_setup T ⟨hκ.2.1, hκ.2.2⟩ hs hB hn1 hn2
      (hPSk p (hXmem p hpX).1).le
    exact Finset.mem_range.2 (by omega)
  have hdetail := hdet n u
  have hGX : interpGX u ≤ Cc * (T.dat 0).energy f := by rw [hu]; linarith
  -- the start
  have hY0sq : β 0 ^ 2 ≤ Cc * (T.dat 0).energy f := by
    have e0 : β 0 = Y 0 := by rw [hβ]; simp
    have e1 : U (T.epoch 0) = interpLift l n u := by
      rw [hU, ae_epoch_zero]
      change interpLift l n (interpU n u 0) = _
      congr 1
      funext x
      exact interp_zero n u x
    rw [e0, hY]
    simp only
    rw [Real.sq_sqrt (hsq 0 (Nat.zero_le _) _), e1, hf]
    have : (T.dat 0).sqNorm (f - interpLift l n u) =
        ∑ a, (T.dat 0).c a * (f a - interpLift l n u a) ^ 2 := rfl
    rw [this]
    linarith
  have hE0A : (T.dat 0).energy f ≤ T.action k z := hEA
  have hsumβ : ∑ q ∈ PS, β q ^ 2 ≤ Kβ * T.action k z := by
    rw [← Finset.add_sum_erase PS _ h0, ← hX]
    have h1 : ∑ p ∈ X, β p ^ 2 ≤ 36 * Real.exp (1 / 4) * (∑ j ∈ Finset.range k, B j) +
        12 * (Real.sqrt mlo / 2) * C1 * (T.dat 0).energy f * Λ +
        12 * mhi * (Cd * (Cc * (T.dat 0).energy f)) := by
      refine (Finset.sum_le_sum hβp).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum]
      have hc1 : 0 ≤ 12 * (Real.sqrt mlo / 2) * C1 * (T.dat 0).energy f := by positivity
      gcongr
      exact hsumD.trans (hdetail.trans (mul_le_mul_of_nonneg_left hGX hCd.le))
    have hΛ2 : Real.sqrt mlo / 2 * Λ ≤ mlo / 4 := by
      have : Real.sqrt mlo / 2 * Λ ≤ Real.sqrt mlo / 2 * (Real.sqrt mlo / 2) :=
        mul_le_mul_of_nonneg_left hΛ (by positivity)
      have h2 : Real.sqrt mlo * Real.sqrt mlo = mlo := Real.mul_self_sqrt hmlo.le
      linarith
    have hE : 0 ≤ (T.dat 0).energy f := hE0
    have hBA'' := hBA'
    have hb1 : 12 * (Real.sqrt mlo / 2) * C1 * (T.dat 0).energy f * Λ ≤
        3 * mlo * C1 * (T.dat 0).energy f := by
      have := mul_le_mul_of_nonneg_left hΛ2 (by positivity : (0 : ℝ) ≤ 12 * C1 * (T.dat 0).energy f)
      linarith
    rw [hKβ]
    have hp1 : 0 ≤ Real.exp (1 / 4) := (Real.exp_pos _).le
    have : 36 * Real.exp (1 / 4) * ∑ j ∈ Finset.range k, B j ≤
        36 * Real.exp (1 / 4) * T.action k z := by gcongr
    linarith [mul_le_mul_of_nonneg_left hE0A hCc.le,
      mul_le_mul_of_nonneg_left hE0A (by positivity : (0 : ℝ) ≤ 3 * mlo * C1),
      mul_le_mul_of_nonneg_left hE0A (by positivity : (0 : ℝ) ≤ 12 * mhi * Cd * Cc)]
  have hA0' : 0 ≤ T.action k z := hE0.trans hE0A
  rw [hf]
  have hYsq : ∑ p ∈ PS, (T.dat p).sqNorm (z p (T.s p) - T.epochField n (T.epoch p) f) =
      ∑ p ∈ PS, Y p ^ 2 := Finset.sum_congr rfl fun p hp => by
    rw [hY, hU]
    exact (Real.sq_sqrt (hsq p (hPSk p hp).le _)).symm
  rw [hYsq]
  calc _ ≤ _ := hschur
    _ ≤ (Real.exp 2 / (1 - Real.exp (-c₀))) ^ 2 * (Kβ * T.action k z) := by gcongr
    _ = _ := by ring

/-- On a step `i` of the piece starting at `p`, the weights compare as
`c_i ≤ e^{1/4} c_p` and `c_p ≤ e⁴ c_i`, for `0 ≤ η ≤ 1/4`. -/
private theorem ae_wcmp (T : Track l) {k p i : ℕ} {η : ℝ} (hs : ∀ j < k, T.s j < T.s (j + 1))
    (hmesh : ∀ j < k, T.s (j + 1) - T.s j ≤ 1)
    (hM : ∀ j ≤ k, (T.dat j).IsMarkov ∧ (T.pre j).IsMarkov) (hcons : T.Consistent)
    (hη : η ≤ 1 / 4) (hmd : T.MassDrift η k) (hi : i ∈ T.pieceSteps k p)
    (a : Site l) :
    (T.dat i).c a ≤ Real.exp (1 / 4) * (T.dat p).c a ∧
      (T.dat p).c a ≤ Real.exp 4 * (T.dat i).c a := by
  obtain ⟨hik, hpi, -⟩ := (ae_mem_steps T).1 hi
  obtain ⟨hsp, hlen⟩ := ae_piece_len T hs hmesh hi
  have hsi := hs i hik
  rcases hpi.lt_or_eq with hlt | rfl
  · have hnr := (ae_piece T hi).2
    have hret : ∀ j ∈ T.ret, ¬ (p < j ∧ j < i) := fun j hj h => hnr j h.1 h.2.le hj
    obtain ⟨h1, h2⟩ := ae_drift T hlt hik.le hM hmd hret a
    rw [hcons i (fun h => hnr i hlt le_rfl h)] at h1 h2
    have hcp := ((hM p (by omega)).1.1 a).le
    have hci := ((hM i hik.le).1.1 a).le
    constructor
    · refine h1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hcp)
      have : 0 ≤ (1 - η) * (T.s i - T.s p) := mul_nonneg (by linarith) (by linarith)
      linarith
    · refine h2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hci)
      have : (1 + η) * (T.s i - T.s p) ≤ 5 / 4 * 3 :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
      linarith
  · have hc := ((hM p hik.le).1.1 a).le
    constructor
    · exact le_mul_of_one_le_left hc (Real.one_le_exp (by norm_num))
    · exact le_mul_of_one_le_left hc (Real.one_le_exp (by norm_num))

/-- `q_J(z)² ≤ e⁴ ∑_{i ∈ J} ∫ ‖ż‖²_{s_i}` on the piece `J` starting at `p`. -/
private theorem ae_Qsq (T : Track l) {k p : ℕ} {η : ℝ} (hs : ∀ j < k, T.s j < T.s (j + 1))
    (hmesh : ∀ j < k, T.s (j + 1) - T.s j ≤ 1)
    (hM : ∀ j ≤ k, (T.dat j).IsMarkov ∧ (T.pre j).IsMarkov) (hcons : T.Consistent)
    (hη : η ≤ 1 / 4) (hmd : T.MassDrift η k) (z : ℕ → ℝ → Site l → ℝ)
    (hz : T.Admissible k z) :
    0 ≤ T.pieceQsq k p z ∧ T.pieceQsq k p z ≤ Real.exp 4 *
      ∑ i ∈ T.pieceSteps k p, ∫ u in T.s i..T.s (i + 1), (T.dat i).sqNorm (deriv (z i) u) := by
  constructor
  · refine Finset.sum_nonneg fun i hi => ?_
    obtain ⟨hik, hpi, -⟩ := (ae_mem_steps T).1 hi
    exact intervalIntegral.integral_nonneg (hs i hik).le fun u _ => Finset.sum_nonneg fun a _ =>
      mul_nonneg ((hM p (by omega)).1.1 a).le (sq_nonneg _)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  obtain ⟨hik, -, -⟩ := (ae_mem_steps T).1 hi
  have hab := hs i hik
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hab.le (ae_ii_sq (z i) hab (hz.1 i hik) _)
    ((ae_ii_sq (z i) hab (hz.1 i hik) (T.dat i).c).const_mul _) fun u _ => ?_
  change _ ≤ Real.exp 4 * ∑ a, (T.dat i).c a * deriv (z i) u a ^ 2
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (ae_wcmp T hs hmesh hM hcons hη hmd hi a).2 (sq_nonneg _)

/-- The envelope of one piece in `L²(c_p)`: with `M_a = |z_p(s_p)_a − U_a| + ∑_i ∫ |ż_i(a)|`,
`∑_a c_p(a) M_a² ≤ 2‖z_p(s_p) − U‖²_{s_p} + 6 q_J(z)²`. -/
private theorem ae_env (T : Track l) {k p : ℕ} (hs : ∀ j < k, T.s j < T.s (j + 1))
    (hmesh : ∀ j < k, T.s (j + 1) - T.s j ≤ 1)
    (hM : ∀ j ≤ k, (T.dat j).IsMarkov ∧ (T.pre j).IsMarkov) (hpk : p < k)
    (z : ℕ → ℝ → Site l → ℝ) (hz : T.Admissible k z) (U : Site l → ℝ) :
    ∑ a, (T.dat p).c a * (|z p (T.s p) a - U a| +
      ∑ i ∈ T.pieceSteps k p, ∫ t in T.s i..T.s (i + 1), |deriv (z i) t a|) ^ 2 ≤
      2 * (T.dat p).sqNorm (z p (T.s p) - U) + 6 * T.pieceQsq k p z := by
  have hc : ∀ a, 0 ≤ (T.dat p).c a := fun a => ((hM p hpk.le).1.1 a).le
  have hsq := ae_piece_sq T hs z hz (T.dat p).c hc (p := p)
  have hL := ae_piece_total T hs hmesh (p := p)
  have hQ0 : 0 ≤ T.pieceQsq k p z := Finset.sum_nonneg fun i hi => by
    obtain ⟨hik, -, -⟩ := (ae_mem_steps T).1 hi
    exact intervalIntegral.integral_nonneg (hs i hik).le fun u _ =>
      Finset.sum_nonneg fun a _ => mul_nonneg (hc a) (sq_nonneg _)
  have hQ : ∑ a, (T.dat p).c a *
      (∑ i ∈ T.pieceSteps k p, ∫ t in T.s i..T.s (i + 1), |deriv (z i) t a|) ^ 2 ≤
      3 * T.pieceQsq k p z :=
    hsq.trans (mul_le_mul_of_nonneg_right hL hQ0)
  have hpt : ∀ a, (T.dat p).c a * (|z p (T.s p) a - U a| +
      ∑ i ∈ T.pieceSteps k p, ∫ t in T.s i..T.s (i + 1), |deriv (z i) t a|) ^ 2 ≤
      2 * ((T.dat p).c a * (z p (T.s p) a - U a) ^ 2) + 2 * ((T.dat p).c a *
        (∑ i ∈ T.pieceSteps k p, ∫ t in T.s i..T.s (i + 1), |deriv (z i) t a|) ^ 2) := by
    intro a
    have key : ∀ x y : ℝ, (|x| + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := fun x y => by
      nlinarith [sq_nonneg (|x| - y), sq_abs x]
    have h := mul_le_mul_of_nonneg_left (key (z p (T.s p) a - U a)
      (∑ i ∈ T.pieceSteps k p, ∫ t in T.s i..T.s (i + 1), |deriv (z i) t a|)) (hc a)
    linarith
  calc _ ≤ ∑ a, (2 * ((T.dat p).c a * (z p (T.s p) a - U a) ^ 2) + 2 * ((T.dat p).c a *
        (∑ i ∈ T.pieceSteps k p, ∫ t in T.s i..T.s (i + 1), |deriv (z i) t a|) ^ 2)) :=
        Finset.sum_le_sum fun a _ => hpt a
    _ = 2 * (T.dat p).sqNorm (z p (T.s p) - U) + 2 * ∑ a, (T.dat p).c a *
        (∑ i ∈ T.pieceSteps k p, ∫ t in T.s i..T.s (i + 1), |deriv (z i) t a|) ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; rfl
    _ ≤ _ := by linarith

/-- `H_J(z)² ≤ 2‖z_p(s_p) − u_m↑‖²_{s_p} + 6 q_J(z)²` on the piece `J` starting at `p`. -/
private theorem ae_Hsq (T : Track l) {k n p : ℕ} (hs : ∀ j < k, T.s j < T.s (j + 1))
    (hmesh : ∀ j < k, T.s (j + 1) - T.s j ≤ 1)
    (hM : ∀ j ≤ k, (T.dat j).IsMarkov ∧ (T.pre j).IsMarkov) (hpk : p < k)
    (z : ℕ → ℝ → Site l → ℝ) (hz : T.Admissible k z) :
    T.pieceHsq k n p z ≤ 2 * (T.dat p).sqNorm (z p (T.s p) -
      T.epochField n (T.epoch p) (z 0 (T.s 0))) + 6 * T.pieceQsq k p z := by
  set U := T.epochField n (T.epoch p) (z 0 (T.s 0)) with hU
  refine le_trans (Finset.sum_le_sum fun a _ => ?_) (ae_env T hs hmesh hM hpk z hz U)
  have hc := ((hM p hpk.le).1.1 a).le
  refine mul_le_mul_of_nonneg_left ?_ hc
  have hM0 : 0 ≤ |z p (T.s p) a - U a| +
      ∑ i ∈ T.pieceSteps k p, ∫ t in T.s i..T.s (i + 1), |deriv (z i) t a| := by
    refine add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun i hi => ?_)
    obtain ⟨hik, -, -⟩ := (ae_mem_steps T).1 hi
    exact intervalIntegral.integral_nonneg (hs i hik).le fun t _ => abs_nonneg _
  refine pow_le_pow_left₀ (Real.sSup_nonneg fun x hx => ?_) (Real.sSup_le (fun x hx => ?_) hM0) 2
  · obtain ⟨j, -, u, -, rfl⟩ := hx
    exact abs_nonneg _
  · obtain ⟨j, hj, u, hu, rfl⟩ := hx
    exact ae_piece_pt T hs z hz hj hu U a

end EpochRecursion

/-- (6.10): with `ℓ_{s_0} ≤ l/2^n < 2ℓ_{s_0}`, `u` the incoming cell means of `f`
and `m` the epoch of node `j ≤ k`: on every grid comparable at `s_j`,
`Ω(u_m↑)² + 𝒟_c(u_m↑) ≤ CE_{s_0}(f)` for the step data and `𝒟_c(u_m↑) ≤ CE_{s_0}(f)` for the
incoming trace; and at the first node `j` of an epoch `m ≥ 1`,
`‖h_{m−1}↑‖² ≤ C∑_{Q ∈ 𝒬_{m−1}} A_Q²` in the incoming trace. -/
theorem spatial_epochInterp (κm κp mlo mhi bin : ℝ) (hκ : 0 < κm ∧ κm ≤ 1 / 4 ∧ 4 ≤ κp)
    (hm : 0 < mlo ∧ mlo ≤ mhi) (hb : 0 < bin) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (T : Track l) (m Bin J0 J60 : ℝ) (k n : ℕ),
      0 < k → (∀ j < k, T.s j < T.s (j + 1)) → (∀ j < k, T.s (j + 1) - T.s j ≤ 1) →
      T.BasicHyp m κm κp mlo mhi bin Bin J0 J60 k →
      ellAt m (T.s 0) ≤ (l : ℝ) / 2 ^ n → (l : ℝ) / 2 ^ n < 2 * ellAt m (T.s 0) →
      ∀ (f : Site l → ℝ) (j : ℕ), j ≤ k →
        (∀ G : CellGrid l, G.Comparable κm κp (ellAt m (T.s j)) →
          G.oscSq (T.epochField n (T.epoch j) f) +
              G.form (T.dat j).c (T.epochField n (T.epoch j) f) ≤ C * (T.dat 0).energy f ∧
            G.form (T.pre j).c (T.epochField n (T.epoch j) f) ≤ C * (T.dat 0).energy f) ∧
        (0 < j → T.epoch (j - 1) < T.epoch j →
          (T.pre j).sqNorm (T.epochField n (T.epoch j - 1) f - T.epochField n (T.epoch j) f) ≤
            C * ∑ q : Site (2 ^ (n - (T.epoch j - 1))),
              interpA n (interpCoarse l n (T.dat 0).c f) (T.epoch j - 1) q ^ 2) := by
  obtain ⟨C, hC, h⟩ := ae_core κm κp mlo mhi bin hκ hm hb 0
  have hmhi : 0 < mhi := hm.1.trans_le hm.2
  refine ⟨2 * C + 4 * mhi, by positivity, ?_⟩
  intro l _ T m Bin J0 J60 k n _ hs _ hB hn1 hn2 f j hj
  obtain ⟨-, -, -, hMn, -, -, hGM⟩ := ae_setup T ⟨hκ.2.1, hκ.2.2⟩ hs hB hn1 hn2 hj
  have hmass := hB.2.1 j hj
  have hpos := hB.1 j hj
  refine ⟨fun G hG => ?_, fun hj0 _ => ?_⟩
  · obtain ⟨hE0, hosc, hform⟩ := h l T m Bin J0 J60 k n hs hB hn1 hn2 f j (T.epoch j) hj le_rfl
      (by omega) G hG
    have h1 := hform (T.dat j).c (fun a => (hpos.1.1 a).le)
      (fun I => ⟨hm.1.trans_le (hmass G hG I).1, (hmass G hG I).2.1⟩)
    have h2 := hform (T.pre j).c (fun a => (hpos.2.1 a).le)
      (fun I => ⟨hm.1.trans_le (hmass G hG I).2.2.1, (hmass G hG I).2.2.2⟩)
    have h3 : 0 ≤ 4 * mhi * (T.dat 0).energy f := by positivity
    have h4 : 0 ≤ C * (T.dat 0).energy f := by positivity
    constructor <;> nlinarith
  · obtain ⟨J, hJ⟩ : ∃ J, T.epoch j - 1 = J := ⟨_, rfl⟩
    have hJ1 : T.epoch j = J + 1 := by
      have : 0 < T.epoch j := by
        have := ae_epoch_mono T (ae_mono T hs (j - 1) j (by omega) hj)
        omega
      omega
    rw [hJ1] at hMn hGM
    rw [hJ]
    have hst := ae_step n J (by omega) (T.pre j).c (fun a => (hpos.2.1 a).le) mhi
      (fun I => (hmass _ hGM I).2.2.2) (interpCoarse l n (T.dat 0).c f)
    have hA : 0 ≤ ∑ q : Site (2 ^ (n - J)),
        interpA n (interpCoarse l n (T.dat 0).c f) J q ^ 2 :=
      Finset.sum_nonneg fun q _ => sq_nonneg _
    rw [hJ1]
    refine hst.trans ?_
    nlinarith

/-- (6.11): on every grid comparable at a node `j` whose epoch lies in
`[m, m + lag]`, `Ω(u_m↑)² ≤ C_lag E_{s_0}(f)`. -/
theorem spatial_epochOsc (κm κp mlo mhi bin : ℝ) (hκ : 0 < κm ∧ κm ≤ 1 / 4 ∧ 4 ≤ κp)
    (hm : 0 < mlo ∧ mlo ≤ mhi) (hb : 0 < bin) (lag : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (T : Track l) (m Bin J0 J60 : ℝ) (k n : ℕ),
      0 < k → (∀ j < k, T.s j < T.s (j + 1)) →
      T.BasicHyp m κm κp mlo mhi bin Bin J0 J60 k →
      ellAt m (T.s 0) ≤ (l : ℝ) / 2 ^ n → (l : ℝ) / 2 ^ n < 2 * ellAt m (T.s 0) →
      ∀ (f : Site l → ℝ) (j ep : ℕ), j ≤ k → ep ≤ T.epoch j → T.epoch j ≤ ep + lag →
        ∀ G : CellGrid l, G.Comparable κm κp (ellAt m (T.s j)) →
          G.oscSq (T.epochField n ep f) ≤ C * (T.dat 0).energy f := by
  obtain ⟨C, hC, h⟩ := ae_core κm κp mlo mhi bin hκ hm hb lag
  exact ⟨C, hC, fun l _ T m Bin J0 J60 k n _ hs hB hn1 hn2 f j ep hj h1 h2 G hG =>
    (h l T m Bin J0 J60 k n hs hB hn1 hn2 f j ep hj h1 h2 G hG).2.1⟩

/-- (6.12): `∑_J (H_J(z)² + q_J(z)²) ≤ CA_t(z)` over the pieces, and
`𝒟_{c,s}(z(s)) ≤ CA_t(z)` on every grid comparable at the step or at the endpoint, once
`η ≤ η₀` and `Λ ≤ Λ₀` (or, without returns, `η ≤ 1/4`); `C, η₀, Λ₀` depend only on the basic
data and `d₀`. -/
theorem spatial_actionBound (κm κp mlo mhi bin Bin J0 J60 d₀ : ℝ)
    (hκ : 0 < κm ∧ κm ≤ 1 / 4 ∧ 4 ≤ κp)
    (hm : 0 < mlo ∧ mlo ≤ mhi) (hb : 0 < bin ∧ bin ≤ Bin) (hd₀ : 0 < d₀) :
    ∃ C η₀ Λ₀ : ℝ, 0 < C ∧ 0 < η₀ ∧ 0 < Λ₀ ∧
      ∀ (l : ℕ) [NeZero l] (T : Track l) (m η Λ : ℝ) (lam : ℕ → ℝ) (k n : ℕ),
      T.Consistent → 0 < k → (∀ j < k, T.s j < T.s (j + 1)) →
      (∀ j < k, T.s (j + 1) - T.s j ≤ 1) →
      T.BasicHyp m κm κp mlo mhi bin Bin J0 J60 k → 0 ≤ η →
      (η ≤ η₀ ∨ (T.ret = ∅ ∧ η ≤ 1 / 4)) → T.MassDrift η k →
      0 ≤ Λ → Λ ≤ Λ₀ → T.Returns m κm κp d₀ Λ lam k →
      ellAt m (T.s 0) ≤ (l : ℝ) / 2 ^ n → (l : ℝ) / 2 ^ n < 2 * ellAt m (T.s 0) →
      ∀ z : ℕ → ℝ → Site l → ℝ, T.Admissible k z →
        (∑ p ∈ T.pieceStarts k, (T.pieceHsq k n p z + T.pieceQsq k p z)) ≤
            C * T.action k z ∧
          (∀ j < k, ∀ u ∈ Set.Icc (T.s j) (T.s (j + 1)), ∀ G : CellGrid l,
            G.Comparable κm κp (ellAt m (T.s j)) → G.form (T.dat j).c (z j u) ≤ C * T.action k z) ∧
          ∀ G : CellGrid l, G.Comparable κm κp (ellAt m (T.s k)) →
            G.form (T.pre k).c (T.endVal k z) ≤ C * T.action k z := by
  classical
  obtain ⟨C0, hC0, h0core⟩ := ae_core κm κp mlo mhi bin hκ hm hb.1 0
  obtain ⟨C1, hC1, h1core⟩ := ae_core κm κp mlo mhi bin hκ hm hb.1 1
  obtain ⟨CY, hCY, hYs⟩ := ae_Ysum κm κp mlo mhi bin Bin J0 J60 d₀ hκ hm hb hd₀
  obtain ⟨Cg, hCg, hcg⟩ := spatial_changeGrid κm κp mlo mhi ⟨hκ.1, by linarith [hκ.2.1, hκ.2.2]⟩ hm
  have hmlo := hm.1
  set W := 2 * CY + 6 * Real.exp 4 with hW
  have hW0 : 0 < W := by positivity
  refine ⟨2 * CY + 7 * Real.exp 4 + 2 * C0 + 2 * C1 + 2 * Cg * Real.exp (1 / 4) * W,
    1 / (8 * (1 + 1 / d₀)), Real.sqrt mlo / 2, by positivity, by positivity,
    by have := Real.sqrt_pos.2 hmlo; positivity, ?_⟩
  intro l _ T m η Λ lam k n hcons hk hs hmesh hB hη0 hηc hmd hΛ0 hΛ hR hn1 hn2 z hz
  have hM := hB.1
  have hmass := hB.2.1
  have hη14 : η ≤ 1 / 4 := by
    rcases hηc with h | h
    · have hd : 0 < 1 / d₀ := by positivity
      have hK : 1 ≤ 1 + 1 / d₀ := by linarith
      have : 1 / (8 * (1 + 1 / d₀)) ≤ 1 / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    · exact h.2
  have hY := hYs l T m η Λ lam k n hcons hk hs hmesh hB hη0 hηc hmd hΛ0 hΛ hR hn1 hn2 z hz
  obtain ⟨f, hf⟩ : ∃ f, z 0 (T.s 0) = f := ⟨_, rfl⟩
  rw [hf] at hY
  -- the incoming energy and the action
  obtain ⟨G0, hG0, -⟩ := hB.2.2.2.2.1
  have hE0 : 0 ≤ (T.dat 0).energy f :=
    (h0core l T m Bin J0 J60 k n hs hB hn1 hn2 f 0 (T.epoch 0) (Nat.zero_le _) le_rfl
      (by omega) G0 hG0).1
  obtain ⟨hBj, hEA, hBA⟩ := ae_action T hs hM z (by rw [hf]; exact hE0)
  rw [hf] at hEA
  have hA0 : 0 ≤ T.action k z := hE0.trans hEA
  have hsq : ∀ j ≤ k, ∀ g : Site l → ℝ, 0 ≤ (T.dat j).sqNorm g := fun j hj g =>
    Finset.sum_nonneg fun a _ => mul_nonneg ((hM j hj).1.1 a).le (sq_nonneg _)
  set PS := T.pieceStarts k with hPS
  have hPSk : ∀ p ∈ PS, p < k := fun p hp => ((ae_mem_starts T).1 hp).1
  -- the pieces
  have hQ := fun p => ae_Qsq T (p := p) hs hmesh hM hcons hη14 hmd z hz
  have hQtot : ∑ p ∈ PS, T.pieceQsq k p z ≤ Real.exp 4 * T.action k z := by
    calc _ ≤ ∑ p ∈ PS, Real.exp 4 * ∑ i ∈ T.pieceSteps k p, ∫ u in T.s i..T.s (i + 1),
          (T.dat i).sqNorm (deriv (z i) u) := Finset.sum_le_sum fun p _ => (hQ p).2
      _ = Real.exp 4 * ∑ p ∈ PS, ∑ i ∈ T.pieceSteps k p, ∫ u in T.s i..T.s (i + 1),
          (T.dat i).sqNorm (deriv (z i) u) := by rw [Finset.mul_sum]
      _ ≤ Real.exp 4 * T.action k z := by
          refine mul_le_mul_of_nonneg_left (le_trans ?_ hBA) (Real.exp_pos _).le
          refine ae_disj_sum PS (T.pieceSteps k) k _ hBj (fun p hp q hq hpq => ?_)
            (fun p _ i hi => Finset.mem_range.2 ((ae_mem_steps T).1 hi).1)
          refine Finset.disjoint_left.2 fun i hi hi' => ?_
          obtain ⟨-, hpi, hp'⟩ := (ae_mem_steps T).1 hi
          obtain ⟨-, hqi, hq'⟩ := (ae_mem_steps T).1 hi'
          rcases lt_or_gt_of_ne hpq with h | h
          · exact hp' q (Finset.mem_Ioc.2 ⟨h, hqi⟩) ((ae_mem_starts T).1 hq).2
          · exact hq' p (Finset.mem_Ioc.2 ⟨h, hpi⟩) ((ae_mem_starts T).1 hp).2
  have hsq0 : ∀ p ∈ PS, 0 ≤ (T.dat p).sqNorm (z p (T.s p) - T.epochField n (T.epoch p) f) :=
    fun p hp => hsq p (hPSk p hp).le _
  have hWp : ∀ p ∈ PS, 2 * (T.dat p).sqNorm (z p (T.s p) - T.epochField n (T.epoch p) f) +
      6 * T.pieceQsq k p z ≤ W * T.action k z := by
    intro p hp
    have h1 := (Finset.single_le_sum hsq0 hp).trans hY
    have h2 := (Finset.single_le_sum (fun q _ => (hQ q).1) hp).trans hQtot
    rw [hW]
    linarith
  -- the envelope at a time of a step
  have hEnv : ∀ j < k, ∀ u ∈ Set.Icc (T.s j) (T.s (j + 1)),
      ∑ a, (T.dat (actionEpoch_start T k j)).c a *
        (z j u a - T.epochField n (T.epoch (actionEpoch_start T k j)) f a) ^ 2 ≤
        W * T.action k z := by
    intro j hj u hu
    obtain ⟨hpPS, -, hjs, -⟩ := ae_start_spec T hj
    set p := actionEpoch_start T k j with hp
    have hpk := hPSk p hpPS
    set U := T.epochField n (T.epoch p) f with hU
    have henv := ae_env T hs hmesh hM hpk z hz U
    refine le_trans (Finset.sum_le_sum fun a _ => ?_) (henv.trans (hWp p hpPS))
    refine mul_le_mul_of_nonneg_left ?_ ((hM p hpk.le).1.1 a).le
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (ae_piece_pt T hs z hz hjs hu U a) 2
  refine ⟨?_, ?_, ?_⟩
  · -- (6.12), first part
    have h1 : ∑ p ∈ PS, (T.pieceHsq k n p z + T.pieceQsq k p z) ≤
        ∑ p ∈ PS, (2 * (T.dat p).sqNorm (z p (T.s p) - T.epochField n (T.epoch p) f) +
          7 * T.pieceQsq k p z) := Finset.sum_le_sum fun p hp => by
      have := ae_Hsq T (n := n) hs hmesh hM (hPSk p hp) z hz
      rw [hf] at this
      linarith
    have h1' : ∑ p ∈ PS, (2 * (T.dat p).sqNorm (z p (T.s p) - T.epochField n (T.epoch p) f) +
        7 * T.pieceQsq k p z) = 2 * (∑ p ∈ PS, (T.dat p).sqNorm (z p (T.s p) -
          T.epochField n (T.epoch p) f)) + 7 * ∑ p ∈ PS, T.pieceQsq k p z := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    have h2 : 0 ≤ 2 * C0 + 2 * C1 + 2 * Cg * Real.exp (1 / 4) * W := by positivity
    have h3 := mul_nonneg h2 hA0
    linarith
  · -- the form at a time of a step
    intro j hj u hu G hG
    obtain ⟨hpPS, -, hjs, -⟩ := ae_start_spec T hj
    have hep := (ae_piece T hjs).1
    set p := actionEpoch_start T k j with hp
    set U := T.epochField n (T.epoch p) f with hU
    have hcj : ∀ a, 0 < (T.dat j).c a := (hM j hj.le).1.1
    have hmj := fun I => hmass j hj.le G hG I
    obtain ⟨-, hell, -⟩ := ae_setup T ⟨hκ.2.1, hκ.2.2⟩ hs hB hn1 hn2 hj.le
    have hU0 := (h0core l T m Bin J0 J60 k n hs hB hn1 hn2 f j (T.epoch p) hj.le hep.ge
      (by omega) G hG).2.2 (T.dat j).c (fun a => (hcj a).le)
      (fun I => ⟨hmlo.trans_le (hmj I).1, (hmj I).2.1⟩)
    have he := (hcg l (T.dat j).c (ellAt m (T.s j)) G G hcj (by linarith) hG hG
      (fun I => ⟨(hmj I).1, (hmj I).2.1⟩) (fun I => ⟨(hmj I).1, (hmj I).2.1⟩)
      (z j u - U)).2.2
    have hw : ∑ a, (T.dat j).c a * (z j u - U) a ^ 2 ≤ Real.exp (1 / 4) * (W * T.action k z) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hEnv j hj u hu) (Real.exp_pos _).le)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (ae_wcmp T hs hmesh hM hcons hη14 hmd hjs a).1 (sq_nonneg _)
    have hadd := ae_form_add G (T.dat j).c U (z j u - U) fun a => (hcj a).le
    rw [add_sub_cancel] at hadd
    have h3 : 0 ≤ 2 * CY + 7 * Real.exp 4 + 2 * C1 := by positivity
    have h4 : Cg * ∑ a, (T.dat j).c a * (z j u - U) a ^ 2 ≤
        Cg * (Real.exp (1 / 4) * (W * T.action k z)) := mul_le_mul_of_nonneg_left hw hCg.le
    have h5 := mul_le_mul_of_nonneg_left hEA hC0.le
    nlinarith
  · -- the form at the endpoint
    intro G hG
    have hk1 : k - 1 < k := by omega
    obtain ⟨hpPS, -, hjs, -⟩ := ae_start_spec T hk1
    have hep := (ae_piece T hjs).1
    have hnr := (ae_piece T hjs).2
    set p := actionEpoch_start T k (k - 1) with hp
    have hpk := hPSk p hpPS
    set U := T.epochField n (T.epoch p) f with hU
    have hsucc := ae_epoch_succ T hs hmesh hk1
    rw [Nat.sub_add_cancel hk] at hsucc
    have hle := ae_epoch_le T hs (i := p) (j := k) (by omega) le_rfl
    have hck : ∀ a, 0 < (T.pre k).c a := (hM k le_rfl).2.1
    have hmk := fun I => hmass k le_rfl G hG I
    obtain ⟨-, hell, -⟩ := ae_setup T ⟨hκ.2.1, hκ.2.2⟩ hs hB hn1 hn2 (le_refl k)
    have hU0 := (h1core l T m Bin J0 J60 k n hs hB hn1 hn2 f k (T.epoch p) le_rfl hle
      (by omega) G hG).2.2 (T.pre k).c (fun a => (hck a).le)
      (fun I => ⟨hmlo.trans_le (hmk I).2.2.1, (hmk I).2.2.2⟩)
    have hu : T.s k ∈ Set.Icc (T.s (k - 1)) (T.s (k - 1 + 1)) := by
      rw [Nat.sub_add_cancel hk]
      exact ⟨ae_mono T hs (k - 1) k (by omega) le_rfl, le_rfl⟩
    have e1 : T.endVal k z = z (k - 1) (T.s k) := rfl
    rw [e1]
    have he := (hcg l (T.pre k).c (ellAt m (T.s k)) G G hck (by linarith) hG hG
      (fun I => ⟨(hmk I).2.2.1, (hmk I).2.2.2⟩) (fun I => ⟨(hmk I).2.2.1, (hmk I).2.2.2⟩)
      (z (k - 1) (T.s k) - U)).2.2
    have hret : ∀ i ∈ T.ret, ¬ (p < i ∧ i < k) := fun i hi h => hnr i h.1 (by omega) hi
    have hw : ∑ a, (T.pre k).c a * (z (k - 1) (T.s k) - U) a ^ 2 ≤
        Real.exp (1 / 4) * (W * T.action k z) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hEnv (k - 1) hk1 (T.s k) hu)
        (Real.exp_pos _).le)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hd := (ae_drift T (by omega : p < k) le_rfl hM hmd hret a).1
      have hcp := ((hM p hpk.le).1.1 a).le
      have hsp := ae_mono T hs p k hpk.le le_rfl
      refine hd.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hcp)
      have : 0 ≤ (1 - η) * (T.s k - T.s p) := mul_nonneg (by linarith) (by linarith)
      linarith
    have hadd := ae_form_add G (T.pre k).c U (z (k - 1) (T.s k) - U) fun a => (hck a).le
    rw [add_sub_cancel] at hadd
    have h3 : 0 ≤ 2 * CY + 7 * Real.exp 4 + 2 * C0 := by positivity
    have h4 : Cg * ∑ a, (T.pre k).c a * (z (k - 1) (T.s k) - U) a ^ 2 ≤
        Cg * (Real.exp (1 / 4) * (W * T.action k z)) := mul_le_mul_of_nonneg_left hw hCg.le
    have h5 := mul_le_mul_of_nonneg_left hEA hC1.le
    nlinarith

end Anderson2D.Spatial
