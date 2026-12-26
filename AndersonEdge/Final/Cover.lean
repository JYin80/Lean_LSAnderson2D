module

public import AndersonEdge.Mesh.Compare
public import AndersonEdge.Period.Test

/-!
# Two periods with common coordinates

§65.5 [ss:last-scale:5]: the even period nearest to `N/λ`, the cover of a unit square of the fine
mesh by one ball of the coarse mesh in the coordinates of §8.1 [ss:proxy:1], and the distances
after the cover.
-/

@[expose] public section

noncomputable section

namespace AndersonEdge

/-- An even period `m` with `|m λ - N| ≤ λ`, §65.5 [ss:last-scale:5]. -/
theorem nearest_even_period {N lam : ℝ} (hlam : 0 < lam) (hN : 2 * lam ≤ N) :
    ∃ (m : ℕ) (_ : NeZero m), Even m ∧ |m * lam - N| ≤ lam := by
  set k := round (N / (2 * lam)) with hk
  have h1 := abs_sub_round (N / (2 * lam))
  rw [← hk] at h1
  have h2 : 1 ≤ N / (2 * lam) := by rwa [one_le_div (by positivity)]
  have h3 : 0 < k := by
    have : (0 : ℝ) < k := by linarith [(abs_le.1 h1).2]
    exact_mod_cast this
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le h3.le
  have hj0 : 0 < j := by omega
  have hjk : (k : ℝ) = j := by rw [hj]; simp
  refine ⟨2 * j, ⟨by omega⟩, even_two_mul j, ?_⟩
  have h4 : ((2 * j : ℕ) : ℝ) * lam - N = -(2 * lam) * (N / (2 * lam) - k) := by
    rw [hjk]; push_cast; field_simp; ring
  rw [h4, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * lam)]
  nlinarith

/-- A ball of radius `r` on the torus has at most `(2r + 1)²` sites. -/
theorem card_tball_le {l : ℕ} [NeZero l] (x : Site l) (r : ℕ) :
    (tball x r).card ≤ (2 * r + 1) ^ 2 := by
  have key : ∀ a b : ZMod l, cyclicDist b a ≤ r →
      b ∈ (Finset.range (2 * r + 1)).image fun k : ℕ => a - (r : ZMod l) + (k : ZMod l) := by
    intro a b h
    refine Finset.mem_image.2 ?_
    rcases min_le_iff.1 h with h | h
    · refine ⟨r + (b - a).val, Finset.mem_range.2 (by omega), ?_⟩
      push_cast
      rw [ZMod.natCast_zmod_val]
      ring
    · refine ⟨r - (a - b).val, Finset.mem_range.2 (by omega), ?_⟩
      rw [Nat.cast_sub h, ZMod.natCast_zmod_val]
      ring
  set I := fun a : ZMod l =>
    (Finset.range (2 * r + 1)).image fun k : ℕ => a - (r : ZMod l) + (k : ZMod l)
  have h2 : tball x r ⊆ I x.1 ×ˢ I x.2 := by
    intro z hz
    have h : torusDist z x ≤ r := (Finset.mem_filter.1 hz).2
    exact Finset.mem_product.2 ⟨key _ _ ((le_max_left _ _).trans h),
      key _ _ ((le_max_right _ _).trans h)⟩
  have h3 : ∀ a, (I a).card ≤ 2 * r + 1 := fun a =>
    Finset.card_image_le.trans_eq (Finset.card_range _)
  refine (Finset.card_le_card h2).trans ?_
  rw [Finset.card_product, sq]
  exact Nat.mul_le_mul (h3 _) (h3 _)

private theorem cov_cyclic_int {l : ℕ} [NeZero l] (x y : ZMod l) :
    cyclicDist x y = (x - y).valMinAbs.natAbs := by
  rw [ZMod.valMinAbs_natAbs_eq_min, cyclicDist, ← neg_sub x y, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

private theorem cov_triangle {l : ℕ} [NeZero l] (x y z : Site l) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  have key : ∀ x y z : ZMod l, cyclicDist x z ≤ cyclicDist x y + cyclicDist y z := by
    intro x y z
    rw [cov_cyclic_int, cov_cyclic_int, cov_cyclic_int, ← sub_add_sub_cancel x y z]
    exact (ZMod.natAbs_valMinAbs_add_le _ _).trans (Int.natAbs_add_le _ _)
  have h1 := key x.1 y.1 z.1
  have h2 := key x.2 y.2 z.2
  simp only [torusDist]
  omega

private theorem cov_symm {l : ℕ} (x y : Site l) : torusDist x y = torusDist y x := by
  simp only [torusDist, cyclicDist, min_comm]

/-- The distance of the centres of two balls of radius `r` is at most `2r` plus the distance of two
points of the balls. -/
theorem torusDist_ball_le {l : ℕ} [NeZero l] {x y z w : Site l} {r : ℕ} (hz : z ∈ tball x r)
    (hw : w ∈ tball y r) : torusDist x y ≤ torusDist z w + 2 * r := by
  have h1 : torusDist z x ≤ r := (Finset.mem_filter.1 hz).2
  have h2 : torusDist w y ≤ r := (Finset.mem_filter.1 hw).2
  have h3 := cov_triangle x z y
  have h4 := cov_triangle z w y
  rw [cov_symm x z] at h3
  omega

private theorem cov_cyclic_val {l : ℕ} [NeZero l] (a b : ZMod l) :
    (cyclicDist a b : ℝ) = min |(a.val : ℝ) - b.val| (l - |(a.val : ℝ) - b.val|) := by
  have key : ∀ a b : ZMod l, b.val ≤ a.val →
      (cyclicDist a b : ℝ) = min |(a.val : ℝ) - b.val| (l - |(a.val : ℝ) - b.val|) := by
    intro a b h
    have ha := ZMod.val_lt a
    have h1 : (a - b).val = a.val - b.val := ZMod.val_sub h
    rw [abs_of_nonneg (by rw [sub_nonneg]; exact_mod_cast h), cyclicDist, h1]
    rcases h.eq_or_lt with h2 | h2
    · have h3 : a = b := ZMod.val_injective l h2.symm
      subst h3
      simp
    · have h3 : a - b ≠ 0 := fun h4 => by rw [sub_eq_zero.1 h4] at h2; exact lt_irrefl _ h2
      have h4 : (b - a).val = l - (a.val - b.val) := by
        have : NeZero (a - b) := ⟨h3⟩
        rw [← neg_sub a b, ZMod.val_neg_of_ne_zero, h1]
      rw [h4, Nat.cast_min, Nat.cast_sub h, Nat.cast_sub (by omega), Nat.cast_sub h]
  rcases le_total b.val a.val with h | h
  · exact key a b h
  · have h1 : cyclicDist a b = cyclicDist b a := min_comm _ _
    rw [h1, key b a h, abs_sub_comm]

private theorem cov_lip (x y : ℝ) : |min |x| (1 - |x|) - min |y| (1 - |y|)| ≤ |x - y| := by
  have h1 := abs_sub_abs_le_abs_sub x y
  have h2 := abs_sub_abs_le_abs_sub y x
  rw [abs_sub_comm y x] at h2
  rw [abs_le]
  constructor <;> rcases min_cases |x| (1 - |x|) with h | h <;>
    rcases min_cases |y| (1 - |y|) with h' | h' <;> linarith

private theorem cov_cyclic_div {l : ℕ} [NeZero l] (a b : ZMod l) :
    (cyclicDist a b : ℝ) / l = min |(a.val : ℝ) / l - b.val / l|
      (1 - |(a.val : ℝ) / l - b.val / l|) := by
  have hl : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_neZero l
  rw [cov_cyclic_val, ← sub_div, abs_div, abs_of_pos hl, ← min_div_div_right hl.le, sub_div,
    div_self hl.ne']

private theorem cov_coord {N N' : ℕ} [NeZero N] [NeZero N'] {a b : ZMod N} {a' b' : ZMod N'}
    {p r : ℝ}
    (h1 : p ∈ Set.Ico ((a.val : ℝ) / N) ((a.val + 1) / N))
    (h2 : r ∈ Set.Ico ((b.val : ℝ) / N) ((b.val + 1) / N))
    (h3 : p ∈ Set.Ico ((a'.val : ℝ) / N') ((a'.val + 1) / N'))
    (h4 : r ∈ Set.Ico ((b'.val : ℝ) / N') ((b'.val + 1) / N')) :
    |(cyclicDist a b : ℝ) / N - (cyclicDist a' b' : ℝ) / N'| ≤ 1 / (N : ℝ) + 1 / (N' : ℝ) := by
  rw [cov_cyclic_div, cov_cyclic_div]
  refine (cov_lip _ _).trans ?_
  rw [Set.mem_Ico, add_div] at h1 h2 h3 h4
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

/-- The cells of two meshes that contain two given pieces have the same distances on the unit torus
up to one cell of each mesh, §65.5 [ss:last-scale:5]. -/
theorem refined_dist {ι : Type*} {N N' : ℕ} [NeZero N] [NeZero N'] {S : ι → Set (ℝ × ℝ)}
    {c : ι → Site N} {c' : ι → Site N'} (hc : IsRefined N S c) (hc' : IsRefined N' S c') {i j : ι}
    (hi : (S i).Nonempty) (hj : (S j).Nonempty) :
    |(torusDist (c i) (c j) : ℝ) / N - (torusDist (c' i) (c' j) : ℝ) / N'| ≤
      1 / (N : ℝ) + 1 / (N' : ℝ) := by
  obtain ⟨p, hp⟩ := hi
  obtain ⟨r, hr⟩ := hj
  obtain ⟨p1, p2⟩ := hc i hp
  obtain ⟨p3, p4⟩ := hc' i hp
  obtain ⟨r1, r2⟩ := hc j hr
  obtain ⟨r3, r4⟩ := hc' j hr
  have h1 := cov_coord p1 r1 p3 r3
  have h2 := cov_coord p2 r2 p4 r4
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_neZero N
  have hN' : (0 : ℝ) < N' := by exact_mod_cast Nat.pos_of_neZero N'
  rw [torusDist, torusDist, Nat.cast_max, Nat.cast_max, ← max_div_div_right hN.le,
    ← max_div_div_right hN'.le]
  exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le h1 h2)

/-- The cover of §65.5 [ss:last-scale:5]: the unit square of a site of the fine mesh lies in one
ball of radius `q` of the coarse mesh, and two unit squares at distance at least one fifth of the
side have covers at distance at least `N/20` units. -/
theorem exists_cover {ι : Type*} {N q m : ℕ} [NeZero (N * q)] [NeZero m] {lam : ℝ}
    {S : ι → Set (ℝ × ℝ)} {c : ι → Site m} {c' : ι → Site (N * q)} (hS : IsPieces S)
    (hc : IsRefined m S c) (hc' : IsRefined (N * q) S c') (hN : 100 ≤ N) (hq : 5 ≤ q)
    (hlam : 0 < lam) (hlam' : lam ≤ 1 / q) (hm : |m * lam - N| ≤ lam) :
    ∃ f : Site m → Site (N * q),
      (∀ x i, (S i).Nonempty → c i ∈ tball x (unitRad lam) → c' i ∈ tball (f x) q) ∧
      ∀ x y, m * lam / 5 ≤ lam * torusDist x y → ∀ z ∈ tball (f x) q, ∀ w ∈ tball (f y) q,
        (N : ℝ) / 20 ≤ (torusDist z w : ℝ) / q := by
  have hN' : (100 : ℝ) ≤ N := by exact_mod_cast hN
  have hq' : (5 : ℝ) ≤ q := by exact_mod_cast hq
  have hm0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_neZero m
  have hm' := abs_le.1 hm
  have hq0 : (0 : ℝ) < q := by linarith
  have hlq : lam * q ≤ 1 := by rwa [le_div_iff₀ hq0] at hlam'
  have hl5 : lam ≤ 1 / 5 := hlam'.trans (by gcongr)
  -- a piece in the cell of every site
  have hex : ∀ x : Site m, ∃ i, (S i).Nonempty ∧ c i = x := by
    intro x
    have hp : (((x.1.val : ℝ) / m, (x.2.val : ℝ) / m) : ℝ × ℝ) ∈
        Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1 := by
      have h1 : ∀ y : ZMod m, (y.val : ℝ) / m ∈ Set.Ico (0 : ℝ) 1 := fun y =>
        ⟨by positivity, by rw [div_lt_one hm0]; exact_mod_cast ZMod.val_lt y⟩
      exact ⟨h1 _, h1 _⟩
    rw [← hS.cover] at hp
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hp
    refine ⟨i, ⟨_, hi⟩, ?_⟩
    obtain ⟨h1, h2⟩ := hc i hi
    have key : ∀ y z : ZMod m, (z.val : ℝ) / m ∈ Set.Ico ((y.val : ℝ) / m) ((y.val + 1) / m) →
        y = z := by
      intro y z h
      obtain ⟨h3, h4⟩ := h
      rw [div_le_div_iff_of_pos_right hm0] at h3
      rw [div_lt_div_iff_of_pos_right hm0] at h4
      have h5 : y.val ≤ z.val := by exact_mod_cast h3
      have h6 : z.val < y.val + 1 := by exact_mod_cast h4
      exact ZMod.val_injective m (by omega)
    exact Prod.ext (key _ _ h1) (key _ _ h2)
  choose e he1 he2 using hex
  have hNq : ((N * q : ℕ) : ℝ) = N * q := by push_cast; ring
  refine ⟨fun x => c' (e x), fun x i hi hx => ?_, fun x y hxy z hz w hw => ?_⟩
  · have h1 := refined_dist hc hc' hi (he1 x)
    rw [he2] at h1
    have h2 : (torusDist (c i) x : ℝ) ≤ 1 / (2 * lam) := by
      have : torusDist (c i) x ≤ unitRad lam := (Finset.mem_filter.1 hx).2
      exact (Nat.cast_le.2 this).trans (Nat.floor_le (by positivity))
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    have h3 : (torusDist (c' i) (c' (e x)) : ℝ) / (N * q : ℕ) ≤
        1 / (2 * lam) / m + 1 / m + 1 / (N * q : ℕ) := by
      have h4 : (torusDist (c i) x : ℝ) / m ≤ 1 / (2 * lam) / m := by gcongr
      linarith [(abs_le.1 h1).1]
    have hpos : (0 : ℝ) < (N * q : ℕ) := by rw [hNq]; positivity
    rw [div_le_iff₀ hpos, add_mul, div_mul_cancel₀ _ hpos.ne', hNq] at h3
    have h5 : (1 / (2 * lam) / m + 1 / m) * (N * q) = (1 / 2 + lam) * (N * q) / (m * lam) := by
      field_simp
    have h6 : (1 / 2 + lam) * (N * q) / (m * lam) ≤ q - 1 := by
      have h8 : N - lam ≤ m * lam := by linarith
      rw [div_le_iff₀ (by linarith)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h8 (by linarith))
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ N) hq0.le]
    rw [h5] at h3
    have h7 : (torusDist (c' i) (c' (e x)) : ℝ) ≤ q := by linarith
    exact_mod_cast h7
  · have h1 := refined_dist hc hc' (he1 x) (he1 y)
    rw [he2, he2] at h1
    have h2 : (torusDist (c' (e x)) (c' (e y)) : ℝ) ≤ torusDist z w + 2 * q := by
      exact_mod_cast torusDist_ball_le hz hw
    have hpos : (0 : ℝ) < (N * q : ℕ) := by rw [hNq]; positivity
    have h3 : (1 : ℝ) / 5 ≤ (torusDist x y : ℝ) / m := by
      rw [le_div_iff₀ hm0]
      have : (1 / 5 * m : ℝ) * lam ≤ torusDist x y * lam := by linarith
      exact le_of_mul_le_mul_right this hlam
    have h4 : (1 : ℝ) / m ≤ 1 / 20 := by
      apply one_div_le_one_div_of_le (by norm_num)
      nlinarith
    have h5 : (3 : ℝ) / 20 - 1 / (N * q : ℕ) ≤ (torusDist (c' (e x)) (c' (e y)) : ℝ) /
        (N * q : ℕ) := by
      linarith [(abs_le.1 h1).2]
    rw [le_div_iff₀ hpos, sub_mul, div_mul_cancel₀ _ hpos.ne', hNq] at h5
    rw [le_div_iff₀ hq0]
    nlinarith

/-- The compression of §65.5 [ss:last-scale:5]: a block on one mesh is at most the covering block on
the other mesh plus the Hilbert–Schmidt norm of the difference in the common coordinates. -/
theorem hsOn_cover {ι : Type*} [Fintype ι] {N N' : ℕ} [NeZero N] [NeZero N'] {S : ι → Set (ℝ × ℝ)}
    {c : ι → Site N} {c' : ι → Site N'} (hS : IsPieces S) (hc : IsRefined N S c)
    (hc' : IsRefined N' S c') (G : Matrix (Site N) (Site N) ℂ) (G' : Matrix (Site N') (Site N') ℂ)
    {X Y : Finset (Site N)} {X' Y' : Finset (Site N')}
    (hX : ∀ i, (S i).Nonempty → c i ∈ X → c' i ∈ X')
    (hY : ∀ i, (S i).Nonempty → c i ∈ Y → c' i ∈ Y') :
    hsOn G X Y ≤ hsOn G' X' Y' +
      hsOn (meshLift S c G - meshLift S c' G') Finset.univ Finset.univ := by
  classical
  -- the Hilbert–Schmidt norm of a lifted block
  have lift : ∀ {M : ℕ} [NeZero M] {d : ι → Site M}, IsRefined M S d →
      ∀ (F : Matrix (Site M) (Site M) ℂ) (P Q : Finset (Site M)),
      ∑ i with d i ∈ P, ∑ j with d j ∈ Q, ‖meshLift S d F i j‖ ^ 2 =
        ∑ x ∈ P, ∑ y ∈ Q, ‖F x y‖ ^ 2 := by
    intro M _ d hd F P Q
    have hw : ∀ x : Site M, ∑ i with d i = x, ((M : ℝ) * Real.sqrt (pieceArea S i)) ^ 2 = 1 := by
      intro x
      have h := congrFun (congrFun (meshIso_isometry hS hd) x) x
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
      have h2 : ∀ i, (meshIso S d).conjTranspose x i * meshIso S d i x =
          ((if d i = x then ((M : ℝ) * Real.sqrt (pieceArea S i)) ^ 2 else 0 : ℝ) : ℂ) := by
        intro i
        simp only [Matrix.conjTranspose_apply, meshIso, Matrix.of_apply]
        split_ifs
        · rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, sq]
        · simp
      simp only [h2] at h
      rw [Finset.sum_filter]
      exact_mod_cast h
    have hent : ∀ i j, meshLift S d F i j = ((M * Real.sqrt (pieceArea S i) : ℝ) : ℂ) *
        F (d i) (d j) * ((M * Real.sqrt (pieceArea S j) : ℝ) : ℂ) := by
      intro i j
      simp only [meshLift, meshIso, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply,
        ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, apply_ite star, star_zero,
        mul_ite, mul_zero]
      rw [Complex.star_def, Complex.conj_ofReal]
    have hsq : ∀ i j, ‖meshLift S d F i j‖ ^ 2 = (M * Real.sqrt (pieceArea S i)) ^ 2 *
        (‖F (d i) (d j)‖ ^ 2 * (M * Real.sqrt (pieceArea S j)) ^ 2) := by
      intro i j
      rw [hent, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, mul_pow, mul_pow,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_assoc]
    have hfib : ∀ (P : Finset (Site M)) (φ : Site M → ℝ),
        ∑ i with d i ∈ P, (M * Real.sqrt (pieceArea S i)) ^ 2 * φ (d i) = ∑ x ∈ P, φ x := by
      intro P φ
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun i => d i ∈ P) (t := P)
        (g := d) fun i hi => (Finset.mem_filter.1 hi).2]
      refine Finset.sum_congr rfl fun x hx => ?_
      have h1 : ((Finset.univ.filter fun i => d i ∈ P).filter fun i => d i = x) =
          Finset.univ.filter fun i => d i = x := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        rintro rfl
        exact hx
      rw [h1]
      calc _ = ∑ i with d i = x, (M * Real.sqrt (pieceArea S i)) ^ 2 * φ x :=
            Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]
        _ = _ := by rw [← Finset.sum_mul, hw, one_mul]
    simp only [hsq, ← Finset.mul_sum]
    rw [hfib P fun x => ∑ j with d j ∈ Q, ‖F x (d j)‖ ^ 2 * (M * Real.sqrt (pieceArea S j)) ^ 2]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← hfib Q fun y => ‖F x y‖ ^ 2]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  -- the row of an empty piece vanishes
  have hzero : ∀ i j, ¬ ((S i).Nonempty ∧ (S j).Nonempty) → meshLift S c G i j = 0 := by
    intro i j h
    have h0 : ∀ i, ¬ (S i).Nonempty → pieceArea S i = 0 := by
      intro i hi
      rw [Set.not_nonempty_iff_eq_empty] at hi
      simp [pieceArea, hi]
    simp only [meshLift, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [not_and_or] at h
    rcases h with h | h
    · simp [meshIso, h0 i h]
    · simp [meshIso, h0 j h]
  set D := meshLift S c G - meshLift S c' G' with hD
  set I : Finset (ι × ι) := Finset.univ.filter fun z =>
    (S z.1).Nonempty ∧ (S z.2).Nonempty ∧ c z.1 ∈ X ∧ c z.2 ∈ Y with hI
  have h1 : hsOn G X Y = Real.sqrt (∑ z ∈ I, ‖meshLift S c G z.1 z.2‖ ^ 2) := by
    rw [hsOn, ← lift hc G X Y]
    refine congrArg Real.sqrt ?_
    rw [← Finset.sum_product', eq_comm]
    refine Finset.sum_subset (fun z hz => ?_) fun z hz hz' => ?_
    · obtain ⟨-, -, -, h3, h4⟩ := Finset.mem_filter.1 hz
      exact Finset.mem_product.2 ⟨by simpa using h3, by simpa using h4⟩
    · have h2 := Finset.mem_product.1 hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h2
      rw [hzero _ _ fun h => hz' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h.1, h.2, h2.1, h2.2⟩)]
      simp
  have h2 : Real.sqrt (∑ z ∈ I, ‖meshLift S c' G' z.1 z.2‖ ^ 2) ≤ hsOn G' X' Y' := by
    rw [hsOn, ← lift hc' G' X' Y']
    refine Real.sqrt_le_sqrt ?_
    rw [← Finset.sum_product']
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun _ _ _ => sq_nonneg _
    obtain ⟨-, h3, h4, h5, h6⟩ := Finset.mem_filter.1 hz
    exact Finset.mem_product.2 ⟨by simpa using hX _ h3 h5, by simpa using hY _ h4 h6⟩
  have h3 : Real.sqrt (∑ z ∈ I, ‖D z.1 z.2‖ ^ 2) ≤ hsOn D Finset.univ Finset.univ := by
    rw [hsOn, ← Finset.sum_product']
    exact Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg (fun z _ => by simp)
      fun _ _ _ => sq_nonneg _)
  have h4 : ∀ z : ι × ι, meshLift S c G z.1 z.2 = meshLift S c' G' z.1 z.2 + D z.1 z.2 := by
    intro z
    rw [hD, Matrix.sub_apply, add_sub_cancel]
  have h5 := norm_add_le (WithLp.toLp 2 fun z : I => meshLift S c' G' z.val.1 z.val.2)
    (WithLp.toLp 2 fun z : I => D z.val.1 z.val.2)
  rw [← WithLp.toLp_add, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    at h5
  simp only [Pi.add_apply, ← h4] at h5
  rw [Finset.sum_coe_sort I fun z => ‖meshLift S c G z.1 z.2‖ ^ 2,
    Finset.sum_coe_sort I fun z => ‖meshLift S c' G' z.1 z.2‖ ^ 2,
    Finset.sum_coe_sort I fun z => ‖D z.1 z.2‖ ^ 2] at h5
  rw [h1]
  linarith

end AndersonEdge
