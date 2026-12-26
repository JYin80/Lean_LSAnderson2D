module

public import AndersonEdge.Hybrid.Lifted
public import AndersonEdge.Lower.DiagonalPoint

/-!
# Cells and anchors

§35 [sec:compress], (35.4) [eq:I4]: the subdivision of the marked tiles into cells of scaled side
comparable to `δ = e^{−L}`, one anchor in every cell, the moved diagonal, and the mass near a point
(35.10) [eq:I11]. Any site of a cell may be its anchor.
-/

@[expose] public section

open Matrix Finset
open Anderson2D.Assign AndersonEdge.Packet AndersonEdge.Lower

noncomputable section

namespace AndersonEdge

variable {l l' : ℕ} [NeZero l] [NeZero l'] {Ω : Type}

/-- The cells of (35.4) [eq:I4] for the diagonal `d`: disjoint rectangles of scaled side at most
`2e^{−L}` that contain every site with `d ≠ 0`, and one anchor in each of them. -/
structure JumpCells (h Lc : ℝ) (d : Site l → ℝ) {ι : Type} (J : Finset ι) (corner : ι → Site l)
    (s₁ s₂ : ι → ℕ) (p : ι → Site l) : Prop where
  /-- The rectangles, and the bound of the scaled sides. -/
  family : ∃ n : ℕ, CellFamily J corner s₁ s₂ n ∧ h * n ≤ 2 * Real.exp (-Lc)
  /-- Every site with `d ≠ 0` lies in a cell. -/
  cover : ∀ x, d x ≠ 0 → ∃ j ∈ J, x ∈ latBox (corner j) (s₁ j) (s₂ j)
  /-- The anchor `p_J` is a site of `J`. -/
  anchor : ∀ j ∈ J, p j ∈ latBox (corner j) (s₁ j) (s₂ j)

/-- The rule of §35 [sec:compress] for the moved diagonal `Pd`: point sums at the anchors of the
cells if `h ≤ e^{−H₀}`, the literal diagonal if `h ≥ e^{−H₀}`. Both are allowed at equality. -/
def JumpRule (h Lc H₀ : ℝ) (d Pd : Site l → ℝ) : Prop :=
  (h ≤ Real.exp (-H₀) ∧ ∃ (ι : Type) (J : Finset ι) (corner : ι → Site l) (s₁ s₂ : ι → ℕ)
    (p : ι → Site l), JumpCells h Lc d J corner s₁ s₂ p ∧
      Pd = pointDiag J p fun j => ∑ x ∈ latBox (corner j) (s₁ j) (s₂ j), d x) ∨
  (Real.exp (-H₀) ≤ h ∧ Pd = d)

/-- What the estimates of §35.3 [sub:compress-4] read of the moved diagonal: `Pd` is the push
forward of `d` by a map `π` that moves the sites of `d` by a scaled distance at most `2e^{−L}`, and
either the mesh is at most `e^{−L}` or nothing is moved. -/
structure JumpMoved (h Lc : ℝ) (d Pd : Site l → ℝ) : Prop where
  /-- The map `π`. -/
  map : ∃ π : Site l → Site l, (∀ z, d z ≠ 0 → h * (torusDist z (π z) : ℝ) ≤ 2 * Real.exp (-Lc)) ∧
    ∀ a, Pd a = ∑ z with π z = a, d z
  /-- The mesh is small, or `U = 0`. -/
  fine : h ≤ Real.exp (-Lc) ∨ Pd = d

/-! ### Rectangles of the torus -/

omit [NeZero l] in
/-- The sites of a rectangle. -/
private lemma cells_mem (a x : Site l) (m₁ m₂ : ℕ) :
    x ∈ latBox a m₁ m₂ ↔
      ∃ i k : ℕ, i < m₁ ∧ k < m₂ ∧ x.1 = a.1 + (i : ZMod l) ∧ x.2 = a.2 + (k : ZMod l) := by
  unfold latBox
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨i, k⟩, h, rfl⟩
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at h
    exact ⟨i, k, h.1, h.2, rfl, rfl⟩
  · rintro ⟨i, k, hi, hk, h1, h2⟩
    exact ⟨(i, k), by simp [hi, hk], (Prod.ext h1 h2).symm⟩

omit [NeZero l] in
/-- Two points of an arc of at most `n` sites are at cyclic distance at most `n`. -/
private lemma cells_cyclic_arc (b : ZMod l) {i k n : ℕ} (hi : i ≤ n) (hk : k ≤ n) :
    cyclicDist (b + (i : ZMod l)) (b + (k : ZMod l)) ≤ n := by
  have key : ∀ i k : ℕ, k ≤ i → i ≤ n →
      ((b + (i : ZMod l)) - (b + (k : ZMod l))).val ≤ n := by
    intro i k h1 h2
    have e : (b + (i : ZMod l)) - (b + (k : ZMod l)) = ((i - k : ℕ) : ZMod l) := by
      rw [Nat.cast_sub h1]; ring
    rw [e, ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans (by omega)
  rcases le_total k i with h | h
  · exact (min_le_left _ _).trans (key i k h hi)
  · exact (min_le_right _ _).trans (key k i h hk)

omit [NeZero l] in
/-- Two sites of a rectangle with sides at most `n` are at distance at most `n`. -/
private lemma cells_dist_box (a x y : Site l) {m₁ m₂ n : ℕ} (h₁ : m₁ ≤ n) (h₂ : m₂ ≤ n)
    (hx : x ∈ latBox a m₁ m₂) (hy : y ∈ latBox a m₁ m₂) : torusDist x y ≤ n := by
  obtain ⟨i, k, hi, hk, e1, e2⟩ := (cells_mem _ _ _ _).1 hx
  obtain ⟨i', k', hi', hk', e1', e2'⟩ := (cells_mem _ _ _ _).1 hy
  unfold torusDist
  rw [e1, e2, e1', e2']
  exact max_le (cells_cyclic_arc _ (by omega) (by omega))
    (cells_cyclic_arc _ (by omega) (by omega))

omit [NeZero l] in
/-- The distance on the torus is symmetric. -/
private lemma cells_dist_comm (x y : Site l) :
    torusDist x y = torusDist y x := by
  simp only [torusDist, cyclicDist, min_comm]

/-- A residue within cyclic distance `r` of `x` is `x - r` plus an offset at most `2r`. -/
private lemma cells_torus_offset {x w : ZMod l} {r : ℕ} (h : cyclicDist w x ≤ r) :
    ∃ o : ℕ, o ≤ 2 * r ∧ w = x - (r : ZMod l) + (o : ZMod l) := by
  rcases min_le_iff.1 h with h | h
  · refine ⟨r + (w - x).val, by omega, ?_⟩
    rw [Nat.cast_add, ZMod.natCast_zmod_val]; ring
  · refine ⟨r - (x - w).val, by omega, ?_⟩
    rw [Nat.cast_sub h, ZMod.natCast_zmod_val]; ring

/-! ### Blocks on one axis -/

/-- The length of the block `i` of an axis of `t` sites cut into blocks of `m` sites, the remainder
joined to the last block. -/
def cells_len (m t i : ℕ) : ℕ := if i + 1 = t / m then t - i * m else m

/-! ### The moved diagonal -/

/-- Both rules give a moved diagonal, §35 [sec:compress]. -/
theorem jumpRule_moved {h Lc H₀ : ℝ} (hh : 0 < h) (hL : Lc ≤ H₀) {d Pd : Site l → ℝ}
    (hP : JumpRule h Lc H₀ d Pd) : JumpMoved h Lc d Pd := by
  classical
  rcases hP with ⟨hH, ι, J, corner, s₁, s₂, p, hC, rfl⟩ | ⟨-, rfl⟩
  · obtain ⟨n, hF, hn⟩ := hC.family
    set B : ι → Finset (Site l) := fun j => latBox (corner j) (s₁ j) (s₂ j) with hB
    set π : Site l → Site l := fun z => if hz : ∃ j ∈ J, z ∈ B j then p hz.choose else z with hπ
    have hπB : ∀ j ∈ J, ∀ z ∈ B j, π z = p j := by
      intro j hj z hz
      have he : ∃ j ∈ J, z ∈ B j := ⟨j, hj, hz⟩
      have h1 : he.choose = j := by
        by_contra hc
        exact Finset.disjoint_left.1 (hF.disjoint he.choose_spec.1 hj hc) he.choose_spec.2 hz
      rw [hπ]
      simp only [dite_eq_left he, h1]
    refine ⟨⟨π, fun z hz => ?_, fun a => ?_⟩,
      Or.inl (hH.trans (Real.exp_le_exp.2 (neg_le_neg hL)))⟩
    · obtain ⟨j, hj, hzj⟩ := hC.cover z hz
      rw [hπB j hj z hzj]
      have h1 : torusDist z (p j) ≤ n :=
        cells_dist_box _ _ _ (hF.side_fst j hj).2 (hF.side_snd j hj).2 hzj (hC.anchor j hj)
      exact (mul_le_mul_of_nonneg_left (by exact_mod_cast h1) hh.le).trans hn
    · have h1 : ∑ z with π z = a, d z = ∑ z ∈ J.biUnion B, if π z = a then d z else 0 := by
        rw [sum_filter]
        refine (sum_subset (subset_univ _) fun z _ hz => ?_).symm
        have h2 : d z = 0 := by
          by_contra hc
          obtain ⟨j, hj, hzj⟩ := hC.cover z hc
          exact hz (mem_biUnion.2 ⟨j, hj, hzj⟩)
        rw [h2, ite_self]
      rw [h1, sum_biUnion hF.disjoint]
      unfold pointDiag
      refine sum_congr rfl fun j hj => ?_
      rw [sum_congr rfl fun z hz => by rw [hπB j hj z hz]]
      split_ifs
      · rfl
      · rw [sum_const_zero]
  · refine ⟨⟨id, fun z _ => ?_, fun a => ?_⟩, Or.inr rfl⟩
    · have h1 : torusDist z z = 0 := by
        simp [torusDist, cyclicDist]
      rw [id, h1, Nat.cast_zero, mul_zero]
      positivity
    · simp only [id, sum_filter, sum_ite_eq', mem_univ, ite_true]

/-! ### The mass near a point -/

/-- A sum of a nonnegative function is at most the sum over the sets of a cover. -/
private lemma cells_sum_cover {α β : Type*} (S : Finset α) (C : Finset β)
    (B : β → Finset α) (f : α → ℝ) (hf : ∀ z, 0 ≤ f z) (hcov : ∀ z ∈ S, ∃ c ∈ C, z ∈ B c) :
    ∑ z ∈ S, f z ≤ ∑ c ∈ C, ∑ z ∈ B c, f z := by
  classical
  have h1 : ∀ z ∈ S, f z ≤ ∑ c ∈ C, if z ∈ B c then f z else 0 := by
    intro z hz
    obtain ⟨c, hc, hzc⟩ := hcov z hz
    refine le_trans ?_ (single_le_sum (fun c _ => ?_) hc)
    · rw [ite_eq_left hzc]
    · split_ifs
      exacts [hf z, le_rfl]
  refine (sum_le_sum h1).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun c _ => ?_
  rw [sum_ite_mem]
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun z _ _ => hf z

/-- The local second norm on scaled unit balls from the one on scaled unit squares; the two forms of
(35.3) [eq:I3]. -/
theorem localSq_of_diag {h Cq : ℝ} (hh : 0 < h ∧ h ≤ 1) (hl : 2 ≤ h * l) (hC : 0 ≤ Cq)
    {d : Site l → ℝ} (hd : LocalDiag h Cq d) : LocalSq h (3 * √Cq) d := by
  intro x
  obtain ⟨hh0, hh1⟩ := hh
  set m := ⌊1 / h⌋₊ with hm
  have hm1 : 1 ≤ m := Nat.le_floor (by rw [Nat.cast_one]; exact (one_le_div hh0).2 hh1)
  have hhm : h * m ≤ 1 := by
    have h1 : (m : ℝ) ≤ 1 / h := Nat.floor_le (by positivity)
    rw [le_div_iff₀ hh0] at h1
    linarith
  have hml : m ≤ l := by
    have h1 : h * (m : ℝ) ≤ h * l := by linarith
    exact_mod_cast le_of_mul_le_mul_left h1 hh0
  set B : ℕ × ℕ → Finset (Site l) := fun q =>
    latBox (x.1 - (m : ZMod l) + ((q.1 * m : ℕ) : ZMod l),
      x.2 - (m : ZMod l) + ((q.2 * m : ℕ) : ZMod l)) m m with hB
  have hcov : ∀ z ∈ univ.filter fun z : Site l => h * (torusDist z x : ℝ) ≤ 1,
      ∃ q ∈ range 3 ×ˢ range 3, z ∈ B q := by
    intro z hz
    have h1 : torusDist z x ≤ m := by
      refine Nat.le_floor ((le_div_iff₀' hh0).2 ?_)
      exact (mem_filter.1 hz).2
    obtain ⟨o₁, ho₁, e₁⟩ := cells_torus_offset ((le_max_left _ _).trans h1)
    obtain ⟨o₂, ho₂, e₂⟩ := cells_torus_offset ((le_max_right _ _).trans h1)
    have h3 : ∀ o ≤ 2 * m, o / m < 3 := fun o ho =>
      (Nat.div_lt_iff_lt_mul hm1).2 (by omega)
    refine ⟨(o₁ / m, o₂ / m), mem_product.2 ⟨mem_range.2 (h3 _ ho₁), mem_range.2 (h3 _ ho₂)⟩, ?_⟩
    refine (cells_mem _ _ _ _).2 ⟨o₁ % m, o₂ % m, Nat.mod_lt _ hm1, Nat.mod_lt _ hm1, ?_, ?_⟩
    · rw [e₁]
      change _ = x.1 - (m : ZMod l) + ((o₁ / m * m : ℕ) : ZMod l) + ((o₁ % m : ℕ) : ZMod l)
      rw [add_assoc, ← Nat.cast_add, Nat.div_add_mod']
    · rw [e₂]
      change _ = x.2 - (m : ZMod l) + ((o₂ / m * m : ℕ) : ZMod l) + ((o₂ % m : ℕ) : ZMod l)
      rw [add_assoc, ← Nat.cast_add, Nat.div_add_mod']
  refine (cells_sum_cover _ _ B (fun z => d z ^ 2) (fun z => sq_nonneg _) hcov).trans ?_
  refine (sum_le_sum (g := fun _ => Cq * h ^ 2) fun q _ => hd _ m hm1 hml hhm).trans_eq ?_
  rw [sum_const, card_product, card_range, nsmul_eq_mul, mul_pow, mul_pow, Real.sq_sqrt hC]
  push_cast
  ring

/-- (35.10) [eq:I11] at the scaled radius `s ≤ 1`: the absolute mass near a point is at most
`C(s + h)K`. -/
theorem near_mass : ∃ C : ℝ, 1 ≤ C ∧ ∀ (l : ℕ) [NeZero l] (h K s : ℝ) (d : Site l → ℝ), 0 < h →
    h ≤ 1 → 0 ≤ K → 0 ≤ s → s ≤ 1 → LocalSq h K d →
    ∀ x : Site l, ∑ z with h * (torusDist x z : ℝ) ≤ s, |d z| ≤ C * (s + h) * K := by
  refine ⟨2, one_le_two, fun l _ h K s d hh _ hK hs hs1 hd x => ?_⟩
  set r := ⌊s / h⌋₊ with hr
  have hrh : h * r ≤ s := by
    have h1 : (r : ℝ) ≤ s / h := Nat.floor_le (by positivity)
    rw [le_div_iff₀ hh] at h1
    linarith
  set S := univ.filter fun z : Site l => h * (torusDist x z : ℝ) ≤ s with hS
  have hcard : S.card ≤ (2 * r + 1) * (2 * r + 1) := by
    have h1 : S ⊆ latBox (x.1 - (r : ZMod l), x.2 - (r : ZMod l)) (2 * r + 1) (2 * r + 1) := by
      intro z hz
      have h2 : torusDist z x ≤ r := by
        rw [cells_dist_comm]
        exact Nat.le_floor ((le_div_iff₀' hh).2 (mem_filter.1 hz).2)
      obtain ⟨o₁, ho₁, e₁⟩ := cells_torus_offset ((le_max_left _ _).trans h2)
      obtain ⟨o₂, ho₂, e₂⟩ := cells_torus_offset ((le_max_right _ _).trans h2)
      exact (cells_mem _ _ _ _).2 ⟨o₁, o₂, by omega, by omega, e₁, e₂⟩
    refine (card_le_card h1).trans ?_
    unfold latBox
    exact card_image_le.trans (by rw [card_product, card_range])
  have hsq : ∑ z ∈ S, |d z| ^ 2 ≤ (h * K) ^ 2 := by
    refine le_trans ?_ (hd x)
    simp only [sq_abs]
    refine sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun z _ _ => sq_nonneg _
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rw [cells_dist_comm]
    exact (mem_filter.1 hz).2.trans hs1
  have hCS : (∑ z ∈ S, |d z|) ^ 2 ≤ ((2 * r + 1 : ℝ) * (h * K)) ^ 2 := by
    refine sq_sum_le_card_mul_sum_sq.trans ?_
    rw [mul_pow (2 * r + 1 : ℝ), sq (2 * r + 1 : ℝ)]
    refine mul_le_mul (by exact_mod_cast hcard) hsq (sum_nonneg fun z _ => sq_nonneg _) ?_
    positivity
  have h3 := (abs_le_of_sq_le_sq' hCS (by positivity)).2
  refine h3.trans ?_
  have h4 : (2 * r + 1 : ℝ) * h ≤ 2 * (s + h) := by linarith
  calc (2 * r + 1 : ℝ) * (h * K) = (2 * r + 1 : ℝ) * h * K := by ring
    _ ≤ 2 * (s + h) * K := mul_le_mul_of_nonneg_right h4 hK

/-- `|U_x| ≤ Ce^{−L}K` for `U = d − Pd`, (35.4) [eq:I4]; in the literal case `U = 0`. This bound
keeps the crude norm of the matrix. -/
theorem moved_le : ∃ C : ℝ, 1 ≤ C ∧ ∀ (l : ℕ) [NeZero l] (h Lc K : ℝ) (d Pd : Site l → ℝ), 0 < h →
    h ≤ 1 → 0 ≤ K → 2 ≤ Lc → LocalSq h K d → JumpMoved h Lc d Pd →
    ∀ x, |d x - Pd x| ≤ C * Real.exp (-Lc) * K := by
  obtain ⟨C, hC, H⟩ := near_mass
  refine ⟨3 * C + 1, by linarith, fun l _ h Lc K d Pd hh hh1 hK hL hd hM x => ?_⟩
  have hδ0 := Real.exp_pos (-Lc)
  rcases hM.fine with hf | hf
  swap
  · rw [hf, sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg (by linarith) hδ0.le) hK
  have hδ : 2 * Real.exp (-Lc) ≤ 1 := by
    have h1 : Real.exp (-Lc) ≤ Real.exp (-2) := Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (-2) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      have := Real.add_one_le_exp (2 : ℝ)
      linarith
    linarith
  have hdx : |d x| ≤ h * K := by
    refine abs_le_of_sq_le_sq ?_ (mul_nonneg hh.le hK)
    refine le_trans ?_ (hd x)
    refine single_le_sum (f := fun z => d z ^ 2) (fun z _ => sq_nonneg _)
      (mem_filter.2 ⟨mem_univ _, ?_⟩)
    have h1 : torusDist x x = 0 := by
      simp [torusDist, cyclicDist]
    rw [h1, Nat.cast_zero, mul_zero]
    exact zero_le_one
  obtain ⟨π, hπ, hPd⟩ := hM.map
  have hPx : |Pd x| ≤ C * (2 * Real.exp (-Lc) + h) * K := by
    rw [hPd x]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans ?_ (H l h K (2 * Real.exp (-Lc)) d hh hh1 hK (by positivity) hδ hd x)
    rw [sum_filter, sum_filter]
    refine sum_le_sum fun z _ => ?_
    by_cases h1 : π z = x
    · by_cases h2 : d z = 0
      · simp [h2]
      have h3 : h * (torusDist x z : ℝ) ≤ 2 * Real.exp (-Lc) := by
        rw [cells_dist_comm, ← h1]
        exact hπ z h2
      rw [ite_eq_left h1, ite_eq_left h3]
    · rw [ite_eq_right h1]
      split_ifs
      exacts [abs_nonneg _, le_rfl]
  have h1 : h * K ≤ Real.exp (-Lc) * K := mul_le_mul_of_nonneg_right hf hK
  have h2 : C * (2 * Real.exp (-Lc) + h) * K ≤ C * (3 * Real.exp (-Lc)) * K := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by linarith)) hK
    linarith
  calc |d x - Pd x| ≤ |d x| + |Pd x| := abs_sub _ _
    _ ≤ Real.exp (-Lc) * K + C * (3 * Real.exp (-Lc)) * K :=
        add_le_add (hdx.trans h1) (hPx.trans h2)
    _ = (3 * C + 1) * Real.exp (-Lc) * K := by ring

end AndersonEdge
