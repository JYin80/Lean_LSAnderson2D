module

public import AndersonEdge.Lift.ResDecay
public import AndersonEdge.Lift.RowMass
public import AndersonEdge.Native.Scale

/-!
# The masses of the perturbation

§24.1 [sub:native-legs-1]: the bounds (24.1) [eq:G59] for every subfamily of the signed blocks, the
same structure for the marks of §22.3 [sub:restart-5], and the masses of the matrix `W`.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Spatial
open AndersonEdge.Packet

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

omit [NeZero l] in
/-- A sum of real symmetric matrices is real symmetric. -/
private lemma pert_realSym_sum {ι : Type*} (s : Finset ι)
    (M : ι → Matrix (Site l) (Site l) ℂ) (hM : ∀ i, RealSym (M i)) : RealSym (∑ i ∈ s, M i) := by
  refine ⟨Matrix.IsHermitian.ext fun x y => ?_, fun x y => ?_⟩
  · rw [Matrix.sum_apply, Matrix.sum_apply, star_sum]
    exact Finset.sum_congr rfl fun i _ => (hM i).1.apply x y
  · rw [Matrix.sum_apply, Complex.im_sum]
    exact Finset.sum_eq_zero fun i _ => (hM i).2 x y

omit [NeZero l] in
/-- A square of side `m` has at most `m²` sites. -/
private lemma pert_box_card (x : Site l) (m : ℕ) : (latBox x m m).card ≤ m * m := by
  unfold latBox
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Finset.card_range]

omit [NeZero l] in
/-- Two points of a window of `m` consecutive points are at cyclic distance at most `m`. -/
private lemma pert_cyc_le (a : ZMod l) {i j m : ℕ} (hi : i < m) (hj : j < m) :
    cyclicDist (a + (i : ZMod l)) (a + (j : ZMod l)) ≤ m := by
  have key : ∀ {i j : ℕ}, i < m → j ≤ i →
      ((a + (i : ZMod l)) - (a + (j : ZMod l))).val ≤ m := by
    intro i j hi hji
    rw [add_sub_add_left_eq_sub, ← Nat.cast_sub hji, ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans (by omega)
  rcases le_total j i with h | h
  · exact (min_le_left _ _).trans (key hi h)
  · exact (min_le_right _ _).trans (key hj h)

omit [NeZero l] in
/-- Two sites of a square of side `m` are at distance at most `m`. -/
private lemma pert_box_dist {x y z : Site l} {m : ℕ} (hy : y ∈ latBox x m m)
    (hz : z ∈ latBox x m m) : torusDist y z ≤ m := by
  unfold latBox at hy hz
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hz
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hi hj
  exact max_le (pert_cyc_le x.1 hi.1 hj.1) (pert_cyc_le x.2 hi.2 hj.2)

/-- A window of `m` consecutive points meets at most two arcs, if every arc has length at least `m`
or is the whole circle. -/
private lemma pert_arc_two {k m : ℕ} (cz : ZMod l → Fin k)
    (hcz : ∀ i : Fin k, ∃ a : ZMod l, ∃ len : ℕ, len ≤ l ∧ (∀ t, cz t = i ↔ (t - a).val < len) ∧
      (m ≤ len ∨ len = l))
    (hm : m ≤ l) (a : ZMod l) :
    ((Finset.range m).image fun i : ℕ => cz (a + i)).card ≤ 2 := by
  have h1 : ((Finset.range m).image fun i : ℕ => cz (a + i)) ⊆
      {cz a, cz (a + ((m - 1 : ℕ) : ZMod l))} := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
    rw [Finset.mem_range] at hi
    rw [Finset.mem_insert, Finset.mem_singleton]
    obtain ⟨c, len, hlen, hmem, hor⟩ := hcz (cz (a + i))
    rcases hor with hml | hfull
    · have hs := (hmem (a + i)).1 rfl
      obtain ⟨s, hs'⟩ : ∃ s, s = (a + (i : ZMod l) - c).val := ⟨_, rfl⟩
      rw [← hs'] at hs
      have e : a + (i : ZMod l) - c = (s : ZMod l) := by rw [hs', ZMod.natCast_zmod_val]
      by_cases h : i ≤ s
      · left
        refine ((hmem a).2 ?_).symm
        have e2 : a - c = ((s - i : ℕ) : ZMod l) := by
          rw [Nat.cast_sub h, ← e]; ring
        rw [e2, ZMod.val_natCast_of_lt (by omega)]
        omega
      · right
        refine ((hmem _).2 ?_).symm
        have e2 : a + ((m - 1 : ℕ) : ZMod l) - c = ((m - 1 - i + s : ℕ) : ZMod l) := by
          rw [Nat.cast_add, Nat.cast_sub (by omega : i ≤ m - 1), ← e]; ring
        rw [e2, ZMod.val_natCast_of_lt (by omega)]
        omega
    · left
      refine ((hmem a).2 ?_).symm
      rw [hfull]
      exact ZMod.val_lt _
  exact (Finset.card_le_card h1).trans Finset.card_le_two

/-- The squares of side `m` with corners `(im, km)`, `i, k ≤ ⌊l/m⌋`, cover the torus. -/
private lemma pert_cover {m : ℕ} (hm : 0 < m) {F : Site l → ℝ} (hF : ∀ x, 0 ≤ F x) :
    ∑ x, F x ≤ ∑ i ∈ Finset.range (l / m + 1) ×ˢ Finset.range (l / m + 1),
      ∑ x ∈ latBox (((i.1 * m : ℕ) : ZMod l), ((i.2 * m : ℕ) : ZMod l)) m m, F x := by
  have one : ∀ s : ZMod l, s.val / m ∈ Finset.range (l / m + 1) ∧ s.val % m ∈ Finset.range m ∧
      ((s.val / m * m : ℕ) : ZMod l) + ((s.val % m : ℕ) : ZMod l) = s := by
    intro s
    refine ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (ZMod.val_lt s).le)),
      Finset.mem_range.2 (Nat.mod_lt _ hm), ?_⟩
    rw [← Nat.cast_add, Nat.div_add_mod', ZMod.natCast_zmod_val]
  have hx : ∀ x : Site l, x ∈ latBox
      (((x.1.val / m * m : ℕ) : ZMod l), ((x.2.val / m * m : ℕ) : ZMod l)) m m := fun x => by
    unfold latBox
    exact Finset.mem_image.2 ⟨(x.1.val % m, x.2.val % m),
      Finset.mem_product.2 ⟨(one x.1).2.1, (one x.2).2.1⟩,
      Prod.ext (one x.1).2.2 (one x.2).2.2⟩
  calc ∑ x, F x
      ≤ ∑ x, ∑ i ∈ Finset.range (l / m + 1) ×ˢ Finset.range (l / m + 1),
          if x ∈ latBox (((i.1 * m : ℕ) : ZMod l), ((i.2 * m : ℕ) : ZMod l)) m m
          then F x else 0 := by
        refine Finset.sum_le_sum fun x _ => ?_
        refine le_trans ?_ (Finset.single_le_sum (a := (x.1.val / m, x.2.val / m))
          (fun i _ => ?_) (Finset.mem_product.2 ⟨(one x.1).1, (one x.2).1⟩))
        · rw [ite_eq_left (hx x)]
        · split_ifs
          exacts [hF x, le_rfl]
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- A field with sum at most `A` on every square of side `m` has total at most `(⌊l/m⌋ + 1)²A`. -/
private lemma pert_total {m : ℕ} (hm : 0 < m) {F : Site l → ℝ} (hF : ∀ x, 0 ≤ F x) {A : ℝ}
    (hA : ∀ x, ∑ y ∈ latBox x m m, F y ≤ A) : ∑ x, F x ≤ ((l / m + 1 : ℕ) : ℝ) ^ 2 * A := by
  refine (pert_cover hm hF).trans ((Finset.sum_le_sum fun i _ => hA _).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_product, Finset.card_range, nsmul_eq_mul, Nat.cast_mul, sq]

omit [NeZero l] in
/-- The side `m = ⌊1/h⌋` of a unit square and the number of squares that cover the torus. -/
private lemma pert_side {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) (hl : 1 ≤ h * l) :
    ∃ m : ℕ, 0 < m ∧ m ≤ l ∧ h * m ≤ 1 ∧
      ((l / m + 1 : ℕ) : ℝ) ^ 2 * (h * m) ≤ 8 * (h * l) ^ 2 ∧
      ((l / m + 1 : ℕ) : ℝ) ^ 2 ≤ 16 * (h * l) ^ 2 := by
  obtain ⟨m, hmd⟩ : ∃ m, m = ⌊1 / h⌋₊ := ⟨_, rfl⟩
  have hm1 : 1 ≤ m :=
    hmd ▸ Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hh, one_mul]; exact h1)
  have hmh : (m : ℝ) ≤ 1 / h := hmd ▸ Nat.floor_le (by positivity)
  have hhm : h * m ≤ 1 := by rwa [le_div_iff₀ hh, mul_comm] at hmh
  have hml : m ≤ l := by
    have : (m : ℝ) ≤ l := hmh.trans (by rw [div_le_iff₀ hh, mul_comm]; exact hl)
    exact_mod_cast this
  have hhalf : 1 ≤ 2 * (h * m) := by
    have h2 : 1 / h < m + 1 := hmd ▸ Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hh] at h2
    have h3 : h ≤ h * m := le_mul_of_one_le_right hh.le (by exact_mod_cast hm1)
    linear_combination h2 + h3
  have hn : ((l / m + 1 : ℕ) : ℝ) * (h * m) ≤ 2 * (h * l) := by
    have h2 : (((l / m : ℕ) : ℝ)) * m ≤ l := by exact_mod_cast Nat.div_mul_le_self l m
    have h3 : (m : ℝ) ≤ l := by exact_mod_cast hml
    have h4 : ((l / m + 1 : ℕ) : ℝ) * m ≤ 2 * l := by
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      linear_combination h2 + h3
    calc ((l / m + 1 : ℕ) : ℝ) * (h * m) = h * (((l / m + 1 : ℕ) : ℝ) * m) := by ring
      _ ≤ h * (2 * l) := mul_le_mul_of_nonneg_left h4 hh.le
      _ = 2 * (h * l) := by ring
  obtain ⟨n, hnd⟩ : ∃ n : ℝ, n = ((l / m + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hn0 : 0 ≤ n := hnd ▸ Nat.cast_nonneg _
  refine ⟨m, hm1, hml, hhm, ?_⟩
  rw [← hnd] at hn ⊢
  have hn4 : n ≤ 4 * (h * l) := by
    have h2 := mul_le_mul_of_nonneg_left hhalf hn0
    linear_combination h2 + 2 * hn
  refine ⟨?_, ?_⟩
  · have h2 := mul_le_mul hn4 hn (mul_nonneg hn0 (mul_nonneg hh.le (Nat.cast_nonneg _)))
      (by positivity)
    linear_combination h2
  · exact (pow_le_pow_left₀ hn0 hn4 2).trans_eq (by ring)

/-- A square of scaled side at most one meets at most four tiles of pitch at least `4/h`, so the
absolute mass of `Δ` on it is at most `2hme₁`, §22.3 [sub:restart-5]. -/
private lemma pert_square {h κp e₁ : ℝ} {cg : CellGrid l} {Δ : Site l → ℝ} (hh : 0 < h)
    (he : 0 ≤ e₁) (hcg : cg.Comparable 4 κp (1 / h))
    (hΔ : ∀ I, Real.sqrt (∑ x with cg.cell x = I, Δ x ^ 2) ≤ h * e₁) (x : Site l) {m : ℕ}
    (hml : m ≤ l) (hhm : h * m ≤ 1) : ∑ y ∈ latBox x m m, |Δ y| ≤ 2 * (h * m) * e₁ := by
  have hlen : (m : ℝ) ≤ 4 * (1 / h) := by
    have h2 : (m : ℝ) ≤ 1 / h := by
      rw [le_div_iff₀ hh, mul_comm]
      exact hhm
    have h3 : 0 ≤ 1 / h := by positivity
    linarith
  have harc : ∀ {k : ℕ} (cz : ZMod l → Fin k), ArcComparable cz 4 κp (1 / h) →
      ∀ i : Fin k, ∃ a : ZMod l, ∃ len : ℕ, len ≤ l ∧ (∀ t, cz t = i ↔ (t - a).val < len) ∧
        (m ≤ len ∨ len = l) := by
    intro k cz hc i
    obtain ⟨a, len, -, hl, hmem, hor, -⟩ := hc i
    exact ⟨a, len, hl, hmem, hor.imp_left fun h4 => by exact_mod_cast hlen.trans h4⟩
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin cg.k₁ × Fin cg.k₂),
      S = ((Finset.range m).image fun i : ℕ => cg.cx (x.1 + i)) ×ˢ
        ((Finset.range m).image fun i : ℕ => cg.cy (x.2 + i)) := ⟨_, rfl⟩
  have hScard : S.card ≤ 4 := by
    rw [hS, Finset.card_product]
    exact Nat.mul_le_mul (pert_arc_two cg.cx (harc cg.cx hcg.1) hml x.1)
      (pert_arc_two cg.cy (harc cg.cy hcg.2) hml x.2)
  have hmaps : ∀ y ∈ latBox x m m, cg.cell y ∈ S := by
    intro y hy
    unfold latBox at hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
    rw [Finset.mem_product] at hi
    rw [hS, Finset.mem_product]
    exact ⟨Finset.mem_image.2 ⟨i.1, hi.1, rfl⟩, Finset.mem_image.2 ⟨i.2, hi.2, rfl⟩⟩
  have htile : ∀ I ∈ S, ∑ y ∈ latBox x m m with cg.cell y = I, Δ y ^ 2 ≤ (h * e₁) ^ 2 := by
    intro I _
    have hsub : (latBox x m m).filter (fun y => cg.cell y = I) ⊆
        Finset.univ.filter fun y => cg.cell y = I := fun y hy =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hy).2⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _).trans
      ((Real.sqrt_le_left (mul_nonneg hh.le he)).1 (hΔ I))
  have hsq : ∑ y ∈ latBox x m m, Δ y ^ 2 ≤ 4 * (h * e₁) ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine (Finset.sum_le_sum htile).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hScard) (sq_nonneg _)
  have hc : ((latBox x m m).card : ℝ) ≤ m * m := by exact_mod_cast pert_box_card x m
  refine le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (mul_nonneg zero_le_two (mul_nonneg hh.le (Nat.cast_nonneg _))) he) ?_
  calc (∑ y ∈ latBox x m m, |Δ y|) ^ 2
      ≤ (latBox x m m).card * ∑ y ∈ latBox x m m, |Δ y| ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ (m * m) * (4 * (h * e₁) ^ 2) := by
        simp_rw [sq_abs]
        exact mul_le_mul hc hsq (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = (2 * (h * m) * e₁) ^ 2 := by ring

omit [NeZero l] in
/-- A square of scaled side at most one holds at most one point. -/
private lemma pert_point {h σ : ℝ} {D : Site l → ℝ} (hh : 0 ≤ h) (hσ : 0 ≤ σ)
    (hD : ∀ x, |D x| ≤ σ)
    (hapart : ∀ x y, D x ≠ 0 → D y ≠ 0 → h * torusDist x y ≤ 1 → x = y) (x : Site l) {m : ℕ}
    (hhm : h * m ≤ 1) : ∑ y ∈ latBox x m m, |D y| ≤ σ := by
  by_cases h0 : ∃ y ∈ latBox x m m, D y ≠ 0
  · obtain ⟨y, hy, hy0⟩ := h0
    rw [Finset.sum_eq_single_of_mem y hy fun w hw hwy => ?_]
    · exact hD y
    rw [abs_eq_zero]
    by_contra hw0
    refine hwy (hapart w y hw0 hy0 (le_trans ?_ hhm))
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast pert_box_dist hw hy) hh
  · push Not at h0
    rw [Finset.sum_eq_zero fun y hy => by rw [h0 y hy, abs_zero]]
    exact hσ

/-- With `ε ≤ 1/16` the size `u` and the time `T` are at least `16`. -/
private lemma pert_scale {ε u h E T : ℝ} {l : ℕ} (hε : 0 < ε) (hε16 : ε ≤ 1 / 16)
    (hs : NatScale ε l u h E T) : 16 ≤ u ∧ 16 ≤ T := by
  have h16 : (16 : ℝ) ≤ 1 / ε := by
    rw [le_div_iff₀ hε]; linarith
  have hu : 16 ≤ u := h16.trans hs.large
  have hu0 : 0 < u := by linarith
  have hΛ : 1 ≤ Real.log u := by
    rw [Real.le_log_iff_exp_le hu0]
    linarith [Real.exp_one_lt_d9]
  have h1 : 1 ≤ ε * T := hΛ.trans hs.log_small
  have hT0 : 0 < T := pos_of_mul_pos_right (lt_of_lt_of_le one_pos h1) hε.le
  have h2 := mul_le_mul_of_nonneg_right hε16 hT0.le
  exact ⟨hu, by linarith⟩

/-- The row of a diagonal matrix has the absolute value of its diagonal entry. -/
private lemma pert_row_diag (g : Site l → ℂ) (y : Site l) : ∑ z, ‖diagonal g y z‖ = ‖g y‖ := by
  rw [Finset.sum_eq_single y]
  · rw [diagonal_apply_eq]
  · intro z _ hz
    rw [diagonal_apply_ne _ hz.symm, norm_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- A row of `diag g + M` is bounded by the value of `g` and the row of `M`. -/
private lemma pert_row_add (M : Matrix (Site l) (Site l) ℂ) (g : Site l → ℂ) (y : Site l) :
    ∑ z, ‖(diagonal g + M) y z‖ ≤ ‖g y‖ + ∑ z, ‖M y z‖ := by
  rw [← pert_row_diag g y, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [Matrix.add_apply]
  exact norm_add_le _ _

/-- The sum `T_*` of the retained blocks of (24.1) [eq:G59]: in the layer `j` the blocks of the
cells in `S j`. -/
def blockSum {nl : ℕ} (cg : Fin nl → CellGrid l) (B : Fin nl → Matrix (Site l) (Site l) ℂ)
    (S : ∀ j, Finset (Fin (cg j).k₁ × Fin (cg j).k₂)) : Matrix (Site l) (Site l) ℂ :=
  ∑ j, Matrix.of fun x y => if (cg j).cell x ∈ S j then B j x y else 0

/-- (24.1) [eq:G59] for every subfamily of the blocks, with explicit powers of the size `K` of the
layers: operator norm, rows of a square of scaled side at most one, and total mass. -/
theorem blockSum_mass : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (h K : ℝ) (nl : ℕ)
    (cg : Fin nl → CellGrid l) (B : Fin nl → Matrix (Site l) (Site l) ℂ)
    (S : ∀ j, Finset (Fin (cg j).k₁ × Fin (cg j).k₂)), 0 < h → h ≤ 1 → 1 ≤ h * l →
    SignedLayers h K cg B →
      OpNormLe (blockSum cg B S) (K ^ 2 * h ^ 2) ∧
      (∀ (x : Site l) (m : ℕ), 1 ≤ m → m ≤ l → h * m ≤ 1 →
        ∑ y ∈ latBox x m m, ∑ z, ‖blockSum cg B S y z‖ ≤ C * K ^ 5 * (h * m)) ∧
      ∑ x, ∑ y, ‖blockSum cg B S x y‖ ≤ C * K ^ 5 * (h * l) ^ 2 := by
  obtain ⟨_, _, H₁⟩ := layers_conj
  obtain ⟨C₂, hC₂, H₂⟩ := layers_rowMass
  obtain ⟨C₃, hC₃, H₃⟩ := resid_total
  refine ⟨C₂ + C₃, add_pos hC₂ hC₃, fun l _ h K nl cg B S hh h1 hl hB => ?_⟩
  have hS := layers_sub hB S
  have hK0 : 0 ≤ K := zero_le_one.trans hB.one_le
  have hK5 : 0 ≤ K ^ 5 := pow_nonneg hK0 _
  refine ⟨?_, fun x m hm hml hhm => ?_, ?_⟩
  · exact (H₁ l h K 0 nl cg _ (fun _ => 0) hh hS le_rfl (by rw [zero_mul]; exact zero_le_one)
      fun x y => by rw [sub_self, abs_zero, zero_mul]).1
  · refine (H₂ l h K nl cg _ hh h1 hS x m hm hml hhm).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₃.le)
      hK5) (mul_nonneg hh.le (Nat.cast_nonneg _))
  · have h2 := H₃ l h K 0 nl cg _ 0 hh h1 hl le_rfl hS fun x m _ _ _ => by simp
    have e : residSum (fun j => Matrix.of fun x y => if (cg j).cell x ∈ S j then B j x y else 0)
        0 = blockSum cg B S := by
      simp [residSum, blockSum]
    rw [e, Real.sqrt_zero, add_zero] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hC₂.le) hK5) (sq_nonneg _))

/-- (24.1) [eq:G59] in the form of the comparison of rows: with layers of size `u^κ` the matrix
`−T_*` is a perturbation of §24.1 without points, and its range is at most `u^κ/h`. -/
theorem blockSum_pert (κ : ℝ) (hκ : 0 ≤ κ) : ∃ ε : ℝ, 0 < ε ∧
    ∀ (l : ℕ) [NeZero l] (u h E T : ℝ) (nl : ℕ) (cg : Fin nl → CellGrid l)
    (B : Fin nl → Matrix (Site l) (Site l) ℂ) (S : ∀ j, Finset (Fin (cg j).k₁ × Fin (cg j).k₂)),
    NatScale ε l u h E T → SignedLayers h (u ^ κ) cg B →
      RowPert κ u h T 0 (-blockSum cg B S) 0 := by
  obtain ⟨C, hC, H⟩ := blockSum_mass
  have hp : 0 < 2 * (5 * κ + 1) + C := by positivity
  refine ⟨1 / (2 * (5 * κ + 1) + C), one_div_pos.2 hp, fun l _ u h E T nl cg B S hs hB => ?_⟩
  have hu : 2 * (5 * κ + 1) + C ≤ u := by
    have := hs.large
    rwa [one_div_one_div] at this
  have hu1 : 1 ≤ u := hs.base.size
  have hu0 : 0 < u := by linarith
  have hh := hs.base.mesh.1
  have hT : 0 ≤ T := (mul_nonneg_iff_of_pos_left (one_div_pos.2 hp)).1
    ((Real.log_nonneg hu1).trans hs.log_small)
  have hΛ : (5 * κ + 1) * Real.log u ≤ T := by
    have h2 : (5 * κ + 1) * (1 / (2 * (5 * κ + 1) + C)) ≤ 1 := by
      rw [mul_one_div, div_le_one hp]; linarith
    calc (5 * κ + 1) * Real.log u ≤ (5 * κ + 1) * (1 / (2 * (5 * κ + 1) + C) * T) :=
          mul_le_mul_of_nonneg_left hs.log_small (by positivity)
      _ = (5 * κ + 1) * (1 / (2 * (5 * κ + 1) + C)) * T := by ring
      _ ≤ 1 * T := mul_le_mul_of_nonneg_right h2 hT
      _ = T := one_mul T
  have hCK : C * (u ^ κ) ^ 5 ≤ Real.exp T := by
    have e : Real.exp ((5 * κ + 1) * Real.log u) = u * (u ^ κ) ^ 5 := by
      rw [show (5 * κ + 1) * Real.log u = Real.log u + ((5 : ℕ) : ℝ) * (Real.log u * κ) by
        push_cast; ring, Real.exp_add, Real.exp_log hu0, Real.exp_natCast_mul,
        ← Real.rpow_def_of_pos hu0]
    calc C * (u ^ κ) ^ 5 ≤ u * (u ^ κ) ^ 5 :=
          mul_le_mul_of_nonneg_right (by linarith)
            (pow_nonneg (Real.rpow_nonneg hu0.le _) _)
      _ = Real.exp ((5 * κ + 1) * Real.log u) := e.symm
      _ ≤ Real.exp T := Real.exp_le_exp.2 hΛ
  obtain ⟨-, hrows, htot⟩ := H l h (u ^ κ) nl cg B S hh hs.base.mesh.2
    (le_trans one_le_two hs.base.side) hB
  have hreal : RealSym (blockSum cg B S) := by
    unfold blockSum
    exact pert_realSym_sum _ _ (layers_sub hB S).real
  refine ⟨⟨hreal.1.neg, fun x y => by rw [Matrix.neg_apply, Complex.neg_im, hreal.2, neg_zero]⟩,
    ?_, fun x m hm hml hhm => ?_, fun x y hxy => ?_, fun x => by simp,
    fun x y hx => absurd (Pi.zero_apply x) hx⟩
  · simp only [Matrix.neg_apply, norm_neg]
    refine htot.trans ?_
    calc C * (u ^ κ) ^ 5 * (h * l) ^ 2 ≤ Real.exp T * Real.exp (6 * T) ^ 2 :=
          mul_le_mul hCK (pow_le_pow_left₀ (mul_nonneg hh.le (Nat.cast_nonneg _)) hs.side.2 2)
            (sq_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (13 * T) := by
          rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; push_cast; ring
  · simp only [Matrix.neg_apply, norm_neg]
    exact (hrows x m hm hml hhm).trans
      (mul_le_mul_of_nonneg_right hCK (mul_nonneg hh.le (Nat.cast_nonneg _)))
  · rw [Matrix.neg_apply, neg_eq_zero, blockSum, Matrix.sum_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Matrix.of_apply]
    split_ifs
    · exact hB.block j x y fun he => (hB.range j x y he).not_gt hxy
    · rfl

/-- The marks `diag Δ + zD` of §22.3 [sub:restart-5] are a perturbation of §24.1: `Δ` has second
norm at most `he^{−3P/2}` on each tile of pitch at least `4/h`, the points have size `e^{−P}` and
scaled distance above one, and `|z| ≤ e^{P/8}`; the points of `zD` have size `e^{−7P/8}`. The bound
`κp/h` of the pitch from above is arbitrary and may grow with `u`, as for the pitch `100√u/h`. -/
theorem marks_rowPert (κ : ℝ) (hκ : 0 ≤ κ) : ∃ ε : ℝ, 0 < ε ∧
    ∀ (l : ℕ) [NeZero l] (u h E T P z κp : ℝ) (cg : CellGrid l) (Δ D : Site l → ℝ),
    NatScale ε l u h E T → 0 ≤ P → cg.Comparable 4 κp (1 / h) →
    (∀ I, Real.sqrt (∑ x with cg.cell x = I, Δ x ^ 2) ≤ h * Real.exp (-(3 / 2 * P))) →
    (∀ x, |D x| ≤ Real.exp (-P)) →
    (∀ x y, D x ≠ 0 → D y ≠ 0 → h * torusDist x y ≤ 1 → x = y) → |z| ≤ Real.exp (P / 8) →
      RowPert κ u h T (Real.exp (-(7 / 8 * P))) (diagonal fun x => ((Δ x : ℝ) : ℂ))
        fun x => z * D x := by
  refine ⟨1 / 16, by norm_num, fun l _ u h E T P z κp cg Δ D hs hP hcg hΔ hD hapart hz => ?_⟩
  obtain ⟨hu, hT⟩ := pert_scale (by norm_num) le_rfl hs
  have hu0 : 0 < u := by linarith
  have hh := hs.base.mesh.1
  have hX : 17 ≤ Real.exp T := by linarith [Real.add_one_le_exp T]
  obtain ⟨e₁, he₁⟩ : ∃ e₁, e₁ = Real.exp (-(3 / 2 * P)) := ⟨_, rfl⟩
  rw [← he₁] at hΔ
  have he0 : 0 ≤ e₁ := he₁ ▸ (Real.exp_pos _).le
  have he1 : e₁ ≤ 1 := by rw [he₁, Real.exp_le_one_iff]; linarith
  have hsq : ∀ (x : Site l) (m : ℕ), m ≤ l → h * m ≤ 1 →
      ∑ y ∈ latBox x m m, |Δ y| ≤ 2 * (h * m) * e₁ :=
    fun x m hml hhm => pert_square hh he0 hcg hΔ x hml hhm
  have hrow : ∀ y, ∑ z, ‖(diagonal fun x => ((Δ x : ℝ) : ℂ)) y z‖ = |Δ y| := fun y => by
    rw [pert_row_diag, Complex.norm_real, Real.norm_eq_abs]
  refine ⟨⟨isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (Δ x)),
    fun x y => ?_⟩, ?_, fun x m _ hml hhm => ?_, fun x y hxy => ?_, fun x => ?_,
    fun x y hx hy hd => hapart x y (right_ne_zero_of_mul hx) (right_ne_zero_of_mul hy) hd⟩
  · by_cases hxy : x = y
    · subst hxy
      rw [diagonal_apply_eq, Complex.ofReal_im]
    · rw [diagonal_apply_ne _ hxy, Complex.zero_im]
  · obtain ⟨m, hm, hml, hhm, hn, -⟩ := pert_side (l := l) hh hs.base.mesh.2
      (le_trans one_le_two hs.base.side)
    simp only [hrow]
    refine (pert_total hm (fun x => abs_nonneg (Δ x)) fun x => hsq x m hml hhm).trans ?_
    have hS : (h * l) ^ 2 ≤ Real.exp T ^ 12 := by
      refine (pow_le_pow_left₀ (mul_nonneg hh.le (Nat.cast_nonneg _)) hs.side.2 2).trans_eq ?_
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
      congr 1; push_cast; ring
    have h13 : Real.exp (13 * T) = Real.exp T * Real.exp T ^ 12 := by
      rw [← pow_succ', ← Real.exp_natCast_mul]; norm_num
    rw [h13]
    calc ((l / m + 1 : ℕ) : ℝ) ^ 2 * (2 * (h * m) * e₁)
        = 2 * e₁ * (((l / m + 1 : ℕ) : ℝ) ^ 2 * (h * m)) := by ring
      _ ≤ 2 * 1 * (8 * (h * l) ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left he1 zero_le_two) hn
            (mul_nonneg (sq_nonneg _) (mul_nonneg hh.le (Nat.cast_nonneg _))) (by norm_num)
      _ = 16 * (h * l) ^ 2 := by ring
      _ ≤ Real.exp T * Real.exp T ^ 12 :=
          mul_le_mul (by linarith) hS (sq_nonneg _) (Real.exp_pos _).le
  · simp only [hrow]
    refine (hsq x m hml hhm).trans ?_
    have h2 : 2 * e₁ ≤ Real.exp T := by linarith
    have h3 : 0 ≤ h * m := mul_nonneg hh.le (Nat.cast_nonneg _)
    calc 2 * (h * m) * e₁ = 2 * e₁ * (h * m) := by ring
      _ ≤ Real.exp T * (h * m) := mul_le_mul_of_nonneg_right h2 h3
  · by_cases h0 : x = y
    · subst h0
      have hd : torusDist x x = 0 := by simp [torusDist, cyclicDist]
      rw [hd, Nat.cast_zero, mul_zero] at hxy
      exact absurd hxy (not_lt.2 (Real.rpow_nonneg hu0.le _))
    · exact diagonal_apply_ne _ h0
  · have e : Real.exp (-(7 / 8 * P)) = Real.exp (P / 8) * Real.exp (-P) := by
      rw [← Real.exp_add]; ring_nf
    rw [abs_mul, e]
    exact mul_le_mul hz (hD x) (abs_nonneg _) (Real.exp_pos _).le

/-- The masses of `W` in §24.1 [sub:native-legs-1]: the total with the points is at most `e^{14T}`,
and the rows in a square of scaled side `hm ≤ 1` without the points at most `e^{2T}hm`. -/
theorem pertW_mass (κ : ℝ) : ∃ ε : ℝ, 0 < ε ∧
    ∀ (l : ℕ) [NeZero l] (u h E T σ β : ℝ) (ν : Site l → ℂ) (U : Matrix (Site l) (Site l) ℂ)
    (D : Site l → ℝ), NatScale ε l u h E T → RowPert κ u h T σ U D → 0 ≤ σ → σ ≤ 1 → 0 ≤ β →
    β ≤ h ^ 2 / u → (∀ x, ‖ν x‖ ≤ 2 * Real.exp T) →
      ∑ x, ∑ y, ‖(pertW h β ν U + diagonal fun x => ((D x : ℝ) : ℂ)) x y‖ ≤ Real.exp (14 * T) ∧
      ∀ (x : Site l) (m : ℕ), 1 ≤ m → m ≤ l → h * m ≤ 1 →
        ∑ y ∈ latBox x m m, ∑ z, ‖pertW h β ν U y z‖ ≤ Real.exp (2 * T) * (h * m) := by
  refine ⟨1 / 16, by norm_num, fun l _ u h E T σ β ν U D hs hp hσ0 hσ1 hβ0 hβ hν => ?_⟩
  obtain ⟨hu, hT⟩ := pert_scale (by norm_num) le_rfl hs
  have hu0 : 0 < u := by linarith
  have hh := hs.base.mesh.1
  have hX : 17 ≤ Real.exp T := by linarith [Real.add_one_le_exp T]
  have hX0 : 0 < Real.exp T := Real.exp_pos _
  obtain ⟨g, hg⟩ : ∃ g : Site l → ℂ,
      g = fun x => ((h ^ 2 : ℝ) : ℂ) * Complex.I - (β : ℂ) * ν x := ⟨_, rfl⟩
  have hW : pertW h β ν U = diagonal g + U := by rw [hg, pertW]
  have hgn : ∀ y, ‖g y‖ ≤ h ^ 2 * (1 + 2 * Real.exp T) := fun y => by
    have h1 : ‖((h ^ 2 : ℝ) : ℂ) * Complex.I‖ = h ^ 2 := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg h)]
    have h2 : ‖(β : ℂ) * ν y‖ ≤ h ^ 2 * (2 * Real.exp T) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ0]
      exact mul_le_mul (hβ.trans (div_le_self (sq_nonneg h) (by linarith))) (hν y)
        (norm_nonneg _) (sq_nonneg h)
    rw [hg]
    refine (norm_sub_le _ _).trans ?_
    rw [h1]
    linear_combination h2
  have hg0 : 0 ≤ h ^ 2 * (1 + 2 * Real.exp T) := mul_nonneg (sq_nonneg h) (by positivity)
  refine ⟨?_, fun x m hm hml hhm => ?_⟩
  · have hS : (h * l) ^ 2 ≤ Real.exp T ^ 12 := by
      refine (pow_le_pow_left₀ (mul_nonneg hh.le (Nat.cast_nonneg _)) hs.side.2 2).trans_eq ?_
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
      congr 1; push_cast; ring
    have hU : ∑ x, ∑ y, ‖U x y‖ ≤ Real.exp T ^ 13 := by
      refine hp.total.trans_eq ?_
      rw [← Real.exp_natCast_mul]; norm_num
    have hG : ∑ x, ‖g x‖ ≤ Real.exp T ^ 12 * (1 + 2 * Real.exp T) := by
      refine (Finset.sum_le_sum fun x _ => hgn x).trans ?_
      have e : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
        simp [Site, ZMod.card, sq]
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, e]
      calc (l : ℝ) ^ 2 * (h ^ 2 * (1 + 2 * Real.exp T))
          = (h * l) ^ 2 * (1 + 2 * Real.exp T) := by ring
        _ ≤ Real.exp T ^ 12 * (1 + 2 * Real.exp T) :=
            mul_le_mul_of_nonneg_right hS (by positivity)
    have hD : ∑ x, |D x| ≤ 16 * Real.exp T ^ 12 := by
      obtain ⟨m, hm, -, hhm, -, hn⟩ := pert_side (l := l) hh hs.base.mesh.2
        (le_trans one_le_two hs.base.side)
      refine (pert_total hm (fun x => abs_nonneg (D x)) fun x =>
        pert_point hh.le hσ0 hp.point hp.apart x hhm).trans ?_
      calc ((l / m + 1 : ℕ) : ℝ) ^ 2 * σ ≤ (16 * (h * l) ^ 2) * 1 :=
            mul_le_mul hn hσ1 hσ0 (mul_nonneg (by norm_num) (sq_nonneg _))
        _ ≤ 16 * Real.exp T ^ 12 := by rw [mul_one]; linarith
    have hrow : ∀ x, ∑ y, ‖(pertW h β ν U + diagonal fun x => ((D x : ℝ) : ℂ)) x y‖ ≤
        ‖g x‖ + (∑ y, ‖U x y‖) + |D x| := fun x => by
      have e : pertW h β ν U + (diagonal fun x => ((D x : ℝ) : ℂ)) =
          (diagonal fun x => g x + ((D x : ℝ) : ℂ)) + U := by
        rw [hW, add_right_comm, diagonal_add]
      rw [e]
      refine (pert_row_add _ _ _).trans ?_
      have h1 := norm_add_le (g x) ((D x : ℝ) : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs] at h1
      linarith
    refine (Finset.sum_le_sum fun x _ => hrow x).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have h14 : Real.exp (14 * T) = Real.exp T ^ 14 := by
      rw [← Real.exp_natCast_mul]; norm_num
    rw [h14]
    obtain ⟨X, hXd⟩ : ∃ X, X = Real.exp T := ⟨_, rfl⟩
    rw [← hXd] at hX hG hU hD ⊢
    have h12 : 0 ≤ X ^ 12 := pow_nonneg (by linarith) _
    have a : 17 * X ^ 12 ≤ X ^ 13 := by
      rw [pow_succ' X 12]; exact mul_le_mul_of_nonneg_right hX h12
    have b : 4 * X ^ 13 ≤ X ^ 14 := by
      rw [pow_succ' X 13]
      exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by linarith) _)
    have c : X ^ 12 * (1 + 2 * X) = X ^ 12 + 2 * X ^ 13 := by ring
    linarith
  · have h2m : (h * m) ^ 2 ≤ h * m := by
      have h0 : 0 ≤ h * m := mul_nonneg hh.le (Nat.cast_nonneg _)
      rw [sq]
      exact mul_le_of_le_one_left h0 hhm
    have hc : ((latBox x m m).card : ℝ) ≤ m * m := by exact_mod_cast pert_box_card x m
    have hbox : ∑ y ∈ latBox x m m, ‖g y‖ ≤ h * m * (1 + 2 * Real.exp T) := by
      refine (Finset.sum_le_sum fun y _ => hgn y).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      calc ((latBox x m m).card : ℝ) * (h ^ 2 * (1 + 2 * Real.exp T))
          ≤ (m * m) * (h ^ 2 * (1 + 2 * Real.exp T)) := mul_le_mul_of_nonneg_right hc hg0
        _ = (h * m) ^ 2 * (1 + 2 * Real.exp T) := by ring
        _ ≤ h * m * (1 + 2 * Real.exp T) := mul_le_mul_of_nonneg_right h2m (by positivity)
    have h2T : 1 + 3 * Real.exp T ≤ Real.exp (2 * T) := by
      have e : Real.exp (2 * T) = Real.exp T * Real.exp T := by
        rw [← Real.exp_add, two_mul]
      rw [e]
      have := mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ Real.exp T by linarith) hX0.le
      linarith
    rw [hW]
    refine (Finset.sum_le_sum fun y _ => pert_row_add U g y).trans ?_
    rw [Finset.sum_add_distrib]
    refine (add_le_add hbox (hp.rows x m hm hml hhm)).trans ?_
    calc h * m * (1 + 2 * Real.exp T) + Real.exp T * (h * m)
        = (1 + 3 * Real.exp T) * (h * m) := by ring
      _ ≤ Real.exp (2 * T) * (h * m) :=
          mul_le_mul_of_nonneg_right h2T (mul_nonneg hh.le (Nat.cast_nonneg _))

end AndersonEdge
