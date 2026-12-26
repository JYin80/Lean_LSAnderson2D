module

public import AndersonEdge.Mesh.Derived
public import AndersonEdge.Shift.MeshProj

/-!
# The fields of two meshes on one space

Tiles of `100` units with the common refinement of two meshes of `q` and `q'` sites per unit. In the
language of §8.1 [ss:proxy:1] the cells of the refinement are pieces, the fields of the two meshes
are the cell averages, and a product of tile laws is a tile law. One tile law with a flag carries a
pure law on the fine mesh and its projection on the coarse mesh (§62).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

open Anderson2D.Transmission

/-- The cell of side `r` that contains a site. -/
def cellDiv (P Q r : ℕ) (x : Site P) : Site Q := ((x.1.val / r : ℕ), (x.2.val / r : ℕ))

/-! ### The cells of the refinement -/

/-- The cells of side `1 / M` are pieces, §8.1 [ss:proxy:1]. -/
private theorem meshGlue_pieces (M : ℕ) [NeZero M] : IsPieces (meshCell M) := by
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_neZero M
  have floor (a : ZMod M) (t : ℝ) (ht : t ∈ Set.Ico ((a.val : ℝ) / M) ((a.val + 1) / M)) :
      ⌊(M : ℝ) * t⌋₊ = a.val := by
    rw [Set.mem_Ico, div_le_iff₀ hM, lt_div_iff₀ hM, mul_comm t] at ht
    exact (Nat.floor_eq_iff ((Nat.cast_nonneg _).trans ht.1)).2 ht
  refine ⟨fun i => measurableSet_Ico.prod measurableSet_Ico, fun i j hij => ?_, ?_⟩
  · refine Set.disjoint_left.2 fun p hi hj => hij (Prod.ext ?_ ?_)
    · exact ZMod.val_injective M ((floor _ _ hi.1).symm.trans (floor _ _ hj.1))
    · exact ZMod.val_injective M ((floor _ _ hi.2).symm.trans (floor _ _ hj.2))
  · refine Set.Subset.antisymm (Set.iUnion_subset fun i p hp => ?_) fun p hp => ?_
    · have key (a : ZMod M) (t : ℝ) (ht : t ∈ Set.Ico ((a.val : ℝ) / M) ((a.val + 1) / M)) :
          t ∈ Set.Ico (0 : ℝ) 1 := by
        have h1 : (a.val : ℝ) + 1 ≤ M := by exact_mod_cast Nat.succ_le_of_lt (ZMod.val_lt a)
        refine ⟨le_trans (by positivity) ht.1, ht.2.trans_le ?_⟩
        rwa [div_le_one hM]
      exact ⟨key _ _ hp.1, key _ _ hp.2⟩
    · have key (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) :
          t ∈ Set.Ico ((((⌊(M : ℝ) * t⌋₊ : ZMod M)).val : ℝ) / M)
            ((((⌊(M : ℝ) * t⌋₊ : ZMod M)).val + 1) / M) := by
        have h0 : 0 ≤ (M : ℝ) * t := mul_nonneg hM.le ht.1
        have hlt : ⌊(M : ℝ) * t⌋₊ < M := (Nat.floor_lt h0).2 (mul_lt_of_lt_one_right hM ht.2)
        rw [ZMod.val_natCast_of_lt hlt, Set.mem_Ico, div_le_iff₀ hM, lt_div_iff₀ hM, mul_comm t]
        exact ⟨Nat.floor_le h0, Nat.lt_floor_add_one _⟩
      exact Set.mem_iUnion.2 ⟨((⌊(M : ℝ) * p.1⌋₊ : ZMod M), (⌊(M : ℝ) * p.2⌋₊ : ZMod M)),
        key _ hp.1, key _ hp.2⟩

/-- The cells of side `1 / (N r)` refine the mesh of side `N`, §8.1 [ss:proxy:1]. -/
private theorem meshGlue_refined {N r M : ℕ} [NeZero N] [NeZero M] (h : N * r = M) :
    IsRefined N (meshCell M) (cellDiv M N r) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_neZero N
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_neZero M
  have hr : 0 < r := Nat.pos_of_ne_zero fun h0 => NeZero.ne M (by rw [← h, h0, mul_zero])
  have hMr : (M : ℝ) = N * r := by exact_mod_cast h.symm
  have key (a : ZMod M) :
      Set.Ico ((a.val : ℝ) / M) ((a.val + 1) / M) ⊆
        Set.Ico (((((a.val / r : ℕ) : ZMod N)).val : ℝ) / N)
          (((((a.val / r : ℕ) : ZMod N)).val + 1) / N) := by
    have hlt : a.val / r < N := (Nat.div_lt_iff_lt_mul hr).2 (h ▸ ZMod.val_lt a)
    rw [ZMod.val_natCast_of_lt hlt]
    have h1 : ((a.val / r : ℕ) : ℝ) * r ≤ a.val := by
      exact_mod_cast Nat.div_mul_le_self a.val r
    have h2 : (a.val : ℝ) + 1 ≤ (((a.val / r : ℕ) : ℝ) + 1) * r := by
      exact_mod_cast Nat.lt_mul_of_div_lt (Nat.lt_succ_self (a.val / r)) hr
    refine Set.Ico_subset_Ico ?_ ?_
    · rw [div_le_div_iff₀ hN hM, hMr]
      nlinarith
    · rw [div_le_div_iff₀ hM hN, hMr]
      nlinarith
  exact fun x => Set.prod_mono (key _) (key _)

/-- A point of the cell `i` lies, in the scale of `m`, in the interval of the tile of `i`. -/
private theorem meshGlue_coarse {Q m : ℕ} [NeZero Q] [NeZero m] (i : ZMod (100 * m * Q)) {y : ℝ}
    (hy : y ∈ Set.Ico ((i.val : ℝ) / (100 * m * Q : ℕ)) ((i.val + 1) / (100 * m * Q : ℕ))) :
    i.val / (100 * Q) < m ∧ ((i.val / (100 * Q) : ℕ) : ℝ) ≤ m * y ∧
      m * y < (i.val / (100 * Q) : ℕ) + 1 := by
  have hn : 0 < 100 * Q := Nat.pos_of_neZero _
  have hn' : (0 : ℝ) < 100 * Q := by exact_mod_cast hn
  have hM : (0 : ℝ) < (100 * m * Q : ℕ) := by exact_mod_cast Nat.pos_of_neZero (100 * m * Q)
  have hlt : i.val / (100 * Q) < m := by
    rw [Nat.div_lt_iff_lt_mul hn]
    calc i.val < 100 * m * Q := ZMod.val_lt i
      _ = m * (100 * Q) := by ring
  have h1 : ((i.val / (100 * Q) : ℕ) : ℝ) * (100 * Q) ≤ i.val := by
    exact_mod_cast Nat.div_mul_le_self i.val (100 * Q)
  have h2 : (i.val : ℝ) + 1 ≤ (((i.val / (100 * Q) : ℕ) : ℝ) + 1) * (100 * Q) := by
    exact_mod_cast Nat.lt_mul_of_div_lt (Nat.lt_succ_self (i.val / (100 * Q))) hn
  obtain ⟨hy1, hy2⟩ := hy
  rw [div_le_iff₀ hM] at hy1
  rw [lt_div_iff₀ hM] at hy2
  have e : y * ((100 * m * Q : ℕ) : ℝ) = (m * y) * (100 * Q) := by push_cast; ring
  rw [e] at hy1 hy2
  exact ⟨hlt, le_of_mul_le_mul_right (h1.trans hy1) hn',
    lt_of_mul_lt_mul_right (hy2.trans_le h2) hn'.le⟩

/-- The tiles of `100` units have diameter at most `100` in the scaled side `100 m`, and a scaled
unit ball meets at most `4` of them, §8.1 [ss:proxy:1]. -/
private theorem meshGlue_tiling (Q m : ℕ) [NeZero Q] [NeZero m] :
    IsTiling 100 ((100 * m : ℕ) : ℝ) (meshCell (100 * m * Q)) (tileOf 100 Q m) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_neZero m
  refine ⟨fun i j hij p hp q hq => ?_, fun p => ?_⟩
  · have key (a b : ZMod (100 * m * Q)) (x y : ℝ)
        (hx : x ∈ Set.Ico ((a.val : ℝ) / (100 * m * Q : ℕ)) ((a.val + 1) / (100 * m * Q : ℕ)))
        (hy : y ∈ Set.Ico ((b.val : ℝ) / (100 * m * Q : ℕ)) ((b.val + 1) / (100 * m * Q : ℕ)))
        (h : (a.val / (100 * Q) : ZMod m) = (b.val / (100 * Q) : ℕ)) :
        |x - y - round (x - y)| ≤ 1 / m := by
      obtain ⟨ha, ha1, ha2⟩ := meshGlue_coarse a hx
      obtain ⟨hb, hb1, hb2⟩ := meshGlue_coarse b hy
      have e : a.val / (100 * Q) = b.val / (100 * Q) := by
        have := congrArg ZMod.val h
        rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at this
      rw [e] at ha1 ha2
      have h1 : |x - y| ≤ 1 / m := by
        rw [le_div_iff₀ hm, ← abs_of_pos hm, ← abs_mul, abs_le]
        constructor <;> nlinarith
      refine le_trans ?_ h1
      simpa using round_le (x - y) 0
    have h : squareDist p q ≤ 1 / m :=
      max_le (key i.1 j.1 _ _ hp.1 hq.1 (congrArg Prod.fst hij))
        (key i.2 j.2 _ _ hp.2 hq.2 (congrArg Prod.snd hij))
    calc ((100 * m : ℕ) : ℝ) * squareDist p q ≤ ((100 * m : ℕ) : ℝ) * (1 / m) := by gcongr
      _ = 100 := by push_cast; field_simp
  · have key (x y : ℝ) (a : ℕ) (h1 : (a : ℝ) ≤ m * y) (h2 : m * y < a + 1)
        (h3 : |x - y - round (x - y)| ≤ 1 / (100 * m)) :
        (a : ZMod m) ∈ ({(⌊(m : ℝ) * x - 1 / 100⌋ : ZMod m),
          (⌊(m : ℝ) * x - 1 / 100⌋ : ZMod m) + 1} : Finset (ZMod m)) := by
      set z := round (x - y)
      set K := ⌊(m : ℝ) * x - 1 / 100⌋ with hK
      have hK1 : (K : ℝ) ≤ m * x - 1 / 100 := Int.floor_le _
      have hK2 : (m : ℝ) * x - 1 / 100 < K + 1 := Int.lt_floor_add_one _
      have h4 : |(m : ℝ) * x - m * y - m * z| ≤ 1 / 100 := by
        rw [show (m : ℝ) * x - m * y - m * z = m * (x - y - z) by ring, abs_mul, abs_of_pos hm]
        calc (m : ℝ) * |x - y - z| ≤ m * (1 / (100 * m)) := by gcongr
          _ = 1 / 100 := by field_simp
      rw [abs_le] at h4
      have hlo : K < (a : ℤ) + m * z + 1 := by
        have : (K : ℝ) < (((a : ℤ) + m * z + 1 : ℤ) : ℝ) := by push_cast; linarith [h4.1]
        exact_mod_cast this
      have hhi : (a : ℤ) + m * z < K + 2 := by
        have : (((a : ℤ) + m * z : ℤ) : ℝ) < ((K + 2 : ℤ) : ℝ) := by push_cast; linarith [h4.2]
        exact_mod_cast this
      have e : (a : ZMod m) = (((a : ℤ) + m * z : ℤ) : ZMod m) := by simp
      have h5 : (a : ℤ) + m * z = K ∨ (a : ℤ) + m * z = K + 1 := by omega
      rw [e, Finset.mem_insert, Finset.mem_singleton]
      rcases h5 with h5 | h5 <;> rw [h5]
      · exact Or.inl rfl
      · exact Or.inr (by push_cast; rfl)
    let T (x : ℝ) : Finset (ZMod m) :=
      {(⌊(m : ℝ) * x - 1 / 100⌋ : ZMod m), (⌊(m : ℝ) * x - 1 / 100⌋ : ZMod m) + 1}
    have hsub : {t | ∃ i : Site (100 * m * Q), tileOf 100 Q m i = t ∧
        ∃ q ∈ meshCell (100 * m * Q) i, ((100 * m : ℕ) : ℝ) * squareDist p q ≤ 1} ⊆
        ((T p.1 ×ˢ T p.2 : Finset (ZMod m × ZMod m)) : Set (Site m)) := by
      rintro t ⟨i, rfl, q, hq, hR⟩
      have h : squareDist p q ≤ 1 / (100 * m) := by
        rw [le_div_iff₀ (by positivity), mul_comm]
        simpa using hR
      obtain ⟨-, a1, a2⟩ := meshGlue_coarse i.1 hq.1
      obtain ⟨-, b1, b2⟩ := meshGlue_coarse i.2 hq.2
      exact Finset.mem_product.2 ⟨key p.1 q.1 _ a1 a2 ((le_max_left _ _).trans h),
        key p.2 q.2 _ b1 b2 ((le_max_right _ _).trans h)⟩
    have h4 : (T p.1 ×ˢ T p.2).card ≤ 4 := by
      rw [Finset.card_product]
      exact Nat.mul_le_mul Finset.card_le_two Finset.card_le_two
    have h := (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans
      ((Set.ncard_coe_finset _).trans_le h4)
    exact le_trans (Nat.cast_le.2 h) (by norm_num)

/-! ### The fields of the two meshes -/

/-- The cell of side `1 / M` has area `M⁻²`. -/
private theorem meshGlue_area {M : ℕ} [NeZero M] (i : Site M) :
    Real.sqrt (pieceArea (meshCell M) i) = (M : ℝ)⁻¹ := by
  have h (a : ℝ) : volume (Set.Ico (a / M) ((a + 1) / M)) = ENNReal.ofReal (M : ℝ)⁻¹ := by
    rw [Real.volume_Ico, show (a + 1) / M - a / M = (M : ℝ)⁻¹ by ring]
  unfold pieceArea meshCell
  rw [Measure.volume_eq_prod, Measure.prod_prod, h, h, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), Real.sqrt_mul_self (by positivity)]

/-- A fine coordinate `i` over the coarse coordinate `x` has the tile of `x`, and its position in
the tile lies in the cell of the position of `x`. -/
private theorem meshGlue_coord {i x n r : ℕ} (h : i / r = x) :
    i / (n * r) = x / n ∧ i % (n * r) / r = x % n := by
  subst h
  exact ⟨by rw [Nat.div_div_eq_div_mul, mul_comm], by rw [Nat.mod_mul_left_div_self]⟩

/-- The fine coordinate with the tile of the coarse coordinate `x` and the position `y`. -/
private theorem meshGlue_lift {x y n r m : ℕ} (hx : x < m * n) (hy : y < n * r)
    (h : y / r = x % n) :
    x / n * (n * r) + y < m * (n * r) ∧ (x / n * (n * r) + y) / r = x ∧
      (x / n * (n * r) + y) % (n * r) = y := by
  have hr : 0 < r := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hy
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hy
  have hxm : x / n < m := (Nat.div_lt_iff_lt_mul hn).2 hx
  refine ⟨?_, ?_, ?_⟩
  · calc x / n * (n * r) + y < x / n * (n * r) + n * r := by omega
      _ = (x / n + 1) * (n * r) := by ring
      _ ≤ m * (n * r) := Nat.mul_le_mul_right _ hxm
  · rw [show x / n * (n * r) + y = y + r * (x / n * n) by ring, Nat.add_mul_div_left _ _ hr, h,
      Nat.mod_add_div']
  · rw [mul_comm (x / n), Nat.mul_add_mod, Nat.mod_eq_of_lt hy]

/-- For a refinement of `Q = q₀ r` sites per unit, the field of the mesh with `q₀` sites per unit is
glued from the averages of the tiles over cells of side `r`, §8.1 [ss:proxy:1]. -/
private theorem meshGlue_field {Q q₀ r m : ℕ} [NeZero Q] [NeZero q₀] [NeZero r] [NeZero m]
    (hQ : Q = q₀ * r) (g : Site m → TileField (100 * Q)) :
    meshField (meshCell (100 * m * Q)) (cellDiv (100 * m * Q) (100 * m * q₀) r)
        (gluePot 100 Q m 1 g) =
      gluePot 100 q₀ m 1 (fun c => cellAvg (100 * Q) (100 * q₀) r (g c)) := by
  funext x
  have hr : 0 < r := Nat.pos_of_neZero r
  have hM : 100 * m * Q = 100 * m * q₀ * r := by rw [hQ]; ring
  have hn : 100 * q₀ * r = 100 * Q := by rw [hQ]; ring
  have hN : 100 * m * q₀ = m * (100 * q₀) := by ring
  have hM' : 100 * m * Q = m * (100 * Q) := by ring
  have hc (a : ZMod (100 * m * Q)) (b : ZMod (100 * m * q₀))
      (e : ((a.val / r : ℕ) : ZMod (100 * m * q₀)) = b) : a.val / r = b.val := by
    have h : a.val / r < 100 * m * q₀ := by
      rw [Nat.div_lt_iff_lt_mul hr, ← hM]
      exact ZMod.val_lt a
    rw [← e, ZMod.val_natCast_of_lt h]
  have hco (a : ZMod (100 * m * Q)) (b : ZMod (100 * m * q₀)) (e : a.val / r = b.val) :
      a.val / (100 * Q) = b.val / (100 * q₀) ∧ a.val % (100 * Q) / r = b.val % (100 * q₀) := by
    rw [← hn]
    exact meshGlue_coord e
  have hli (b : ZMod (100 * m * q₀)) (y : Fin (100 * Q)) (h : y.val / r = b.val % (100 * q₀)) :
      ((b.val / (100 * q₀) * (100 * Q) + y.val : ℕ) : ZMod (100 * m * Q)).val =
          b.val / (100 * q₀) * (100 * Q) + y.val ∧
        (b.val / (100 * q₀) * (100 * Q) + y.val) / r = b.val ∧
        (b.val / (100 * q₀) * (100 * Q) + y.val) % (100 * Q) = y.val := by
    have h' := meshGlue_lift (x := b.val) (y := y.val) (n := 100 * q₀) (r := r) (m := m)
      (by rw [← hN]; exact ZMod.val_lt b) (by rw [hn]; exact y.isLt) h
    rw [hn, ← hM'] at h'
    exact ⟨ZMod.val_natCast_of_lt h'.1, h'.2⟩
  have hfac : ((100 * m * q₀ : ℕ) : ℝ) * ((100 * m * Q : ℕ) : ℝ)⁻¹ = (r : ℝ)⁻¹ := by
    have h1 : ((100 * m * q₀ : ℕ) : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne (100 * m * q₀)
    rw [hM, Nat.cast_mul (100 * m * q₀) r, mul_inv, mul_inv_cancel_left₀ h1]
  unfold meshField gluePot cellAvg
  simp only [Real.sqrt_one, div_one, meshGlue_area]
  rw [← Finset.mul_sum, ← mul_assoc, hfac, ← Finset.sum_filter]
  refine congrArg _ (Finset.sum_bij' (fun i _ => tilePos 100 Q m i)
    (fun y _ => (((x.1.val / (100 * q₀) * (100 * Q) + y.1.val : ℕ) : ZMod (100 * m * Q)),
      ((x.2.val / (100 * q₀) * (100 * Q) + y.2.val : ℕ) : ZMod (100 * m * Q))))
    (fun i hi => ?_) (fun y hy => ?_) (fun i hi => ?_) (fun y hy => ?_) (fun i hi => ?_))
  all_goals simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *
  · have h := Prod.ext_iff.1 hi
    have h1 := (hco i.1 x.1 (hc _ _ h.1)).2
    have h2 := (hco i.2 x.2 (hc _ _ h.2)).2
    exact ⟨by simpa [tilePos, Fin.val_ofNat] using h1, by simpa [tilePos, Fin.val_ofNat] using h2⟩
  · have h1 := hli x.1 y.1 (by simpa [tilePos, Fin.val_ofNat] using hy.1)
    have h2 := hli x.2 y.2 (by simpa [tilePos, Fin.val_ofNat] using hy.2)
    refine Prod.ext ?_ ?_
    · simp only [cellDiv]
      rw [h1.1, h1.2.1, ZMod.natCast_zmod_val]
    · simp only [cellDiv]
      rw [h2.1, h2.2.1, ZMod.natCast_zmod_val]
  · have h := Prod.ext_iff.1 hi
    have h1 := (hco i.1 x.1 (hc _ _ h.1)).1
    have h2 := (hco i.2 x.2 (hc _ _ h.2)).1
    refine Prod.ext ?_ ?_
    · simp only [tilePos, Fin.val_ofNat]
      rw [← h1, Nat.div_add_mod', ZMod.natCast_zmod_val]
    · simp only [tilePos, Fin.val_ofNat]
      rw [← h2, Nat.div_add_mod', ZMod.natCast_zmod_val]
  · have h1 := hli x.1 y.1 (by simpa [tilePos, Fin.val_ofNat] using hy.1)
    have h2 := hli x.2 y.2 (by simpa [tilePos, Fin.val_ofNat] using hy.2)
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · simp only [tilePos, Fin.val_ofNat]
      rw [h1.1, h1.2.2]
    · simp only [tilePos, Fin.val_ofNat]
      rw [h2.1, h2.2.2]
  · have h := Prod.ext_iff.1 hi
    have e : tileOf 100 Q m i = tileOf 100 q₀ m x := by
      simp only [tileOf]
      rw [(hco i.1 x.1 (hc _ _ h.1)).1, (hco i.2 x.2 (hc _ _ h.2)).1]
    rw [e]

/-! ### Laws of the tiles -/

/-- The cell averages are measurable. -/
private theorem meshGlue_meas_avg (P Q r : ℕ) : Measurable (cellAvg P Q r) := by
  refine Measurable.of_eval fun x => ?_
  refine (Finset.measurable_sum _ fun y _ => ?_).const_mul _
  split_ifs <;> fun_prop

/-- The field of density at most `3/2` on the refinement has averages of density at most `3/2`,
§62. -/
private theorem meshGlue_marginal {P Q r : ℕ} [NeZero r] (h : P = Q * r)
    {μ : Measure (TileField P)} (hμ : μ ≤ ENNReal.ofReal (3 / 2) • tileGauss P) :
    μ.map (cellAvg P Q r) ≤ ENNReal.ofReal (3 / 2) • tileGauss Q := by
  refine (Measure.map_mono hμ (meshGlue_meas_avg P Q r)).trans_eq ?_
  rw [Measure.map_smul _ (meshGlue_meas_avg P Q r).aemeasurable, cellAvg_gauss P Q r h]

/-- A renaming of the coordinates keeps the product standard Gaussian law. -/
private theorem meshGlue_reindex {ι κ : Type*} [Fintype ι] [Fintype κ] (e : κ ≃ ι) :
    (Measure.pi fun _ : ι => ProbabilityTheory.gaussianReal 0 1).map (fun g j => g (e j)) =
      Measure.pi fun _ : κ => ProbabilityTheory.gaussianReal 0 1 := by
  have h := measurePreserving_piCongrLeft (α := fun _ : κ => ℝ)
    (fun _ => ProbabilityTheory.gaussianReal 0 1) e.symm
  have e' : ⇑(MeasurableEquiv.piCongrLeft (fun _ : κ => ℝ) e.symm) =
      fun (g : ι → ℝ) j => g (e j) := by
    funext g j
    have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : κ => ℝ) e.symm g (e j)
    simpa using this
  rw [← e']
  exact h.map_eq

/-- The sites of one tile are the positions in the tile. -/
private theorem meshGlue_fibre (Q m : ℕ) [NeZero Q] [NeZero m] (t : Site m) :
    Function.Bijective fun i : {i : Site (100 * m * Q) // tileOf 100 Q m i = t} =>
      tilePos 100 Q m i.val := by
  have hn : 0 < 100 * Q := Nat.pos_of_neZero _
  have hM : 100 * m * Q = m * (100 * Q) := by ring
  have hlt (a : ZMod (100 * m * Q)) : a.val / (100 * Q) < m := by
    rw [Nat.div_lt_iff_lt_mul hn, ← hM]
    exact ZMod.val_lt a
  refine ⟨fun i j h => Subtype.ext ?_, fun y => ?_⟩
  · have key (a b : ZMod (100 * m * Q))
        (h1 : ((a.val / (100 * Q) : ℕ) : ZMod m) = (b.val / (100 * Q) : ℕ))
        (h2 : Fin.ofNat (100 * Q) a.val = Fin.ofNat (100 * Q) b.val) : a = b := by
      have e1 := congrArg ZMod.val h1
      rw [ZMod.val_natCast_of_lt (hlt a), ZMod.val_natCast_of_lt (hlt b)] at e1
      have e2 := congrArg Fin.val h2
      rw [Fin.val_ofNat, Fin.val_ofNat] at e2
      refine ZMod.val_injective _ ?_
      rw [← Nat.div_add_mod' a.val (100 * Q), ← Nat.div_add_mod' b.val (100 * Q), e1, e2]
    have ht := i.property.trans j.property.symm
    exact Prod.ext (key _ _ (congrArg Prod.fst ht) (congrArg Prod.fst h))
      (key _ _ (congrArg Prod.snd ht) (congrArg Prod.snd h))
  · have key (a : ZMod m) (z : Fin (100 * Q)) :
        ((a.val * (100 * Q) + z.val : ℕ) : ZMod (100 * m * Q)).val = a.val * (100 * Q) + z.val ∧
          (a.val * (100 * Q) + z.val) / (100 * Q) = a.val ∧
          (a.val * (100 * Q) + z.val) % (100 * Q) = z.val := by
      refine ⟨ZMod.val_natCast_of_lt ?_, ?_, ?_⟩
      · calc a.val * (100 * Q) + z.val < a.val * (100 * Q) + 100 * Q := by omega
          _ = (a.val + 1) * (100 * Q) := by ring
          _ ≤ m * (100 * Q) := Nat.mul_le_mul_right _ (ZMod.val_lt a)
          _ = 100 * m * Q := hM.symm
      · rw [mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt z.isLt, add_zero]
      · rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt z.isLt]
    have h1 := key t.1 y.1
    have h2 := key t.2 y.2
    refine ⟨⟨(((t.1.val * (100 * Q) + y.1.val : ℕ) : ZMod (100 * m * Q)),
      ((t.2.val * (100 * Q) + y.2.val : ℕ) : ZMod (100 * m * Q))), ?_⟩, ?_⟩
    · refine Prod.ext ?_ ?_
      · simp only [tileOf]
        rw [h1.1, h1.2.1, ZMod.natCast_zmod_val]
      · simp only [tileOf]
        rw [h2.1, h2.2.1, ZMod.natCast_zmod_val]
    · refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
      · simp only [tilePos, Fin.val_ofNat]
        rw [h1.1, h1.2.2]
      · simp only [tilePos, Fin.val_ofNat]
        rw [h2.1, h2.2.2]

/-- Independent tiles of density at most `3/2`, glued, are a tile law on the pieces,
§8.1 [ss:proxy:1]. -/
private theorem meshGlue_tileLaw {Q m : ℕ} [NeZero Q] [NeZero m]
    {μ : Measure (TileField (100 * Q))} (hμ : IsProbabilityMeasure μ)
    (h : μ ≤ ENNReal.ofReal (3 / 2) • tileGauss (100 * Q)) :
    MeshTileLaw (tileOf 100 Q m)
      ((Measure.pi fun _ : Site m => μ).map (gluePot 100 Q m 1)) := by
  let φ (t : Site m) (g : TileField (100 * Q))
      (i : {i : Site (100 * m * Q) // tileOf 100 Q m i = t}) : ℝ := g (tilePos 100 Q m i.val)
  have mφ (t : Site m) : Measurable (φ t) :=
    Measurable.of_eval fun i => measurable_pi_apply _
  have hp (t : Site m) : IsProbabilityMeasure (μ.map (φ t)) :=
    (Measure.isProbabilityMeasure_map_iff (mφ t).aemeasurable).2 hμ
  have h3 (t : Site m) : μ.map (φ t) ≤
      (3 : ℝ≥0∞) • Anderson2D.Grid.stdGauss {i // tileOf 100 Q m i = t} := by
    have e : (tileGauss (100 * Q)).map (φ t) =
        Anderson2D.Grid.stdGauss {i // tileOf 100 Q m i = t} :=
      meshGlue_reindex (Equiv.ofBijective _ (meshGlue_fibre Q m t))
    refine (Measure.map_mono h (mφ t)).trans ?_
    rw [Measure.map_smul _ (mφ t).aemeasurable, e]
    refine Measure.le_iff.2 fun s _ => ?_
    simp only [smul_apply, smul_eq_mul]
    gcongr
    exact ENNReal.ofReal_le_ofNat.2 (by norm_num)
  have key := meshTileLaw_of_le (tile := tileOf 100 Q m) (fun t => μ.map (φ t)) h3
  have m1 : Measurable fun (ω : ∀ t : Site m, {i // tileOf 100 Q m i = t} → ℝ)
      (i : Site (100 * m * Q)) => ω (tileOf 100 Q m i) ⟨i, rfl⟩ :=
    Measurable.of_eval fun i => (measurable_pi_apply _).comp (measurable_pi_apply _)
  have m2 : Measurable fun (G : Site m → TileField (100 * Q)) t => φ t (G t) :=
    Measurable.of_eval fun t => (mφ t).comp (measurable_pi_apply t)
  have e : (Measure.pi fun t => μ.map (φ t)).map
      (fun ω i => ω (tileOf 100 Q m i) ⟨i, rfl⟩) =
      (Measure.pi fun _ : Site m => μ).map (gluePot 100 Q m 1) := by
    have e1 : gluePot 100 Q m 1 =
        (fun (ω : ∀ t : Site m, {i // tileOf 100 Q m i = t} → ℝ) i =>
          ω (tileOf 100 Q m i) ⟨i, rfl⟩) ∘ fun G t => φ t (G t) := by
      funext G i
      simp only [gluePot, Real.sqrt_one, div_one, Function.comp_apply, φ]
    rw [e1, ← Measure.map_map m1 m2, Measure.pi_map_pi fun t => (mφ t).aemeasurable]
  rwa [e] at key

/-! ### The law with a flag -/

/-- The image of a density through the coarse field. -/
private theorem meshGlue_map_density {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {A : α → β} {F : β → ℝ≥0∞} (hA : Measurable A) (hF : Measurable F) :
    (μ.withDensity fun a => F (A a)).map A = (μ.map A).withDensity F := by
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hA hs, withDensity_apply _ (hA hs), withDensity_apply _ hs,
    setLIntegral_map hs hF hA]

/-- The flag and a coarse field of the two parts of a law with a flag. -/
private theorem meshGlue_flag_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ₁ μ₀ : Measure α) [SFinite μ₁] [SFinite μ₀] {A : α → β} (hA : Measurable A)
    (a b : Fin 3) :
    ((Measure.dirac true).prod μ₁ + (Measure.dirac false).prod μ₀).map
        (fun w : Bool × α => (if w.1 then a else b, A w.2)) =
      (μ₁.map A).map (Prod.mk a) + (μ₀.map A).map (Prod.mk b) := by
  have hm : Measurable fun w : Bool × α => (if w.1 then a else b, A w.2) :=
    ((measurable_of_finite fun c : Bool => if c then a else b).comp measurable_fst).prodMk
      (hA.comp measurable_snd)
  have e (c : Bool) : (fun w : Bool × α => (if w.1 then a else b, A w.2)) ∘ Prod.mk c =
      Prod.mk (if c then a else b) ∘ A := rfl
  rw [Measure.map_add _ _ hm, Measure.dirac_prod, Measure.dirac_prod,
    Measure.map_map hm measurable_prodMk_left, Measure.map_map hm measurable_prodMk_left,
    e, e, Measure.map_map measurable_prodMk_left hA, Measure.map_map measurable_prodMk_left hA,
    ite_eq_left rfl, ite_eq_right Bool.false_ne_true]

/-- The status and the field of one part of a tile law. -/
private theorem meshGlue_sample_map {L α : Type*} [MeasurableSpace L] [MeasurableSpace α]
    (a : Fin 3) (μ : Measure (L × α)) [SFinite μ] :
    ((Measure.dirac a).prod μ).map (fun w : Fin 3 × (L × α) => (w.1, w.2.2)) =
      (μ.map Prod.snd).map (Prod.mk a) := by
  have hm : Measurable fun w : Fin 3 × (L × α) => (w.1, w.2.2) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have e : (fun w : Fin 3 × (L × α) => (w.1, w.2.2)) ∘ Prod.mk a = Prod.mk a ∘ Prod.snd := rfl
  rw [Measure.dirac_prod, Measure.map_map hm measurable_prodMk_left, e,
    Measure.map_map measurable_prodMk_left measurable_snd]

/-- The field on presence has the density `F₁`. -/
private theorem meshGlue_present_snd {b q : ℕ} [NeZero b] [NeZero q] {t : Tile b q}
    {s : TileScale} (h : t.IsTileLaw s) :
    t.present.map Prod.snd = (tileGauss (b * q)).withDensity t.F₁ := by
  have := h.prior
  have : IsProbabilityMeasure (tileGauss (b * q)) := by
    unfold tileGauss
    infer_instance
  refine Measure.ext fun A hA => ?_
  have e : (Prod.snd : t.Lab × TileField (b * q) → TileField (b * q)) ⁻¹' A = Set.univ ×ˢ A := by
    ext
    simp
  rw [Measure.map_apply measurable_snd hA, e, Tile.present,
    withDensity_apply _ (MeasurableSet.univ.prod hA), withDensity_apply _ hA,
    ← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod_symm' _ h.meas_dens]
  simp only [Tile.F₁]

section Geometry

variable {q q' m : ℕ} [NeZero q] [NeZero q'] [NeZero m]

/-- The cells of the common refinement are pieces for both meshes, and the tiles of `100` units have
the geometry of §8.1 [ss:proxy:1] at the scaled side `R = 100 m`. -/
theorem refine_pieces : IsPieces (meshCell (100 * m * (q * q'))) ∧
    IsRefined (100 * m * q) (meshCell (100 * m * (q * q')))
      (cellDiv (100 * m * (q * q')) (100 * m * q) q') ∧
    IsRefined (100 * m * q') (meshCell (100 * m * (q * q')))
      (cellDiv (100 * m * (q * q')) (100 * m * q') q) ∧
    IsTiling 100 ((100 * m : ℕ) : ℝ) (meshCell (100 * m * (q * q'))) (tileOf 100 (q * q') m) :=
  ⟨meshGlue_pieces _, meshGlue_refined (by ring), meshGlue_refined (by ring),
    meshGlue_tiling (q * q') m⟩

/-- The field of the mesh with `q` sites per unit is glued from the cell averages of the tiles; the
same for `q'`, §8.1 [ss:proxy:1]. -/
theorem refine_field (g : Site m → TileField (100 * (q * q'))) :
    meshField (meshCell (100 * m * (q * q'))) (cellDiv (100 * m * (q * q')) (100 * m * q) q')
        (gluePot 100 (q * q') m 1 g) =
      gluePot 100 q m 1 (fun c => cellAvg (100 * (q * q')) (100 * q) q' (g c)) ∧
    meshField (meshCell (100 * m * (q * q'))) (cellDiv (100 * m * (q * q')) (100 * m * q') q)
        (gluePot 100 (q * q') m 1 g) =
      gluePot 100 q' m 1 (fun c => cellAvg (100 * (q * q')) (100 * q') q (g c)) :=
  ⟨meshGlue_field rfl g, meshGlue_field (mul_comm q q') g⟩

/-- Independent tiles of density at most `3/2` give a tile law on the pieces, and the tiles of the
two meshes have density at most `3/2`, §62. -/
theorem refine_law {μ : Measure (TileField (100 * (q * q')))} (hμ : IsProbabilityMeasure μ)
    (h : μ ≤ ENNReal.ofReal (3 / 2) • tileGauss (100 * (q * q'))) :
    MeshTileLaw (tileOf 100 (q * q') m)
      ((Measure.pi fun _ : Site m => μ).map (gluePot 100 (q * q') m 1)) ∧
    μ.map (cellAvg (100 * (q * q')) (100 * q) q') ≤ ENNReal.ofReal (3 / 2) • tileGauss (100 * q) ∧
    μ.map (cellAvg (100 * (q * q')) (100 * q') q) ≤ ENNReal.ofReal (3 / 2) • tileGauss (100 * q') :=
  ⟨meshGlue_tileLaw hμ h, meshGlue_marginal (by ring) h, meshGlue_marginal (by ring) h⟩

end Geometry

section Flag

variable {q : ℕ} [NeZero q]

/-- The law of a flag and of the field of the common refinement in one tile: the flag has the
density `p F₁` and its absence the density `1 - p F_c`, both through the field of the fine mesh
(§62). -/
def flagLaw (p : ℝ) (F₁ Fc : TileField (100 * q) → ℝ≥0∞) (q' : ℕ) :
    Measure (Bool × TileField (100 * (q * q'))) :=
  (Measure.dirac true).prod ((tileGauss (100 * (q * q'))).withDensity fun g =>
    ENNReal.ofReal p * F₁ (cellAvg (100 * (q * q')) (100 * q) q' g)) +
  (Measure.dirac false).prod ((tileGauss (100 * (q * q'))).withDensity fun g =>
    1 - ENNReal.ofReal p * Fc (cellAvg (100 * (q * q')) (100 * q) q' g))

variable {q' : ℕ} [NeZero q'] {s s' : TileScale} {t : Tile 100 q} {t' : Tile 100 q'} {ν : Measure ℝ}

/-- For a pure tile law the law with a flag is a probability law, its field has density at most
`3/2`, and the flag with the field of the fine mesh has the law of the tile (§62). -/
theorem flagLaw_fine (h : t.IsTileLaw s) (hp : s.p' = 0) (hν : IsProbabilityMeasure ν)
    (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) : IsProbabilityMeasure (flagLaw s.p t.F₁ (t.Fc ν) q') ∧
      (flagLaw s.p t.F₁ (t.Fc ν) q').map Prod.snd ≤
        ENNReal.ofReal (3 / 2) • tileGauss (100 * (q * q')) ∧
      (flagLaw s.p t.F₁ (t.Fc ν) q').map (fun w =>
          (if w.1 then (1 : Fin 3) else 0, cellAvg (100 * (q * q')) (100 * q) q' w.2)) =
        (t.law s ν).map fun w => (w.1, w.2.2) := by
  have := h.prior
  have := hν
  have hγ : IsProbabilityMeasure (tileGauss (100 * (q * q'))) := by
    unfold tileGauss
    infer_instance
  have : IsProbabilityMeasure t.present := ⟨h.mass⟩
  have hγ₀ : IsProbabilityMeasure (tileGauss (100 * q)) := by
    unfold tileGauss
    infer_instance
  have hP : 100 * (q * q') = 100 * q * q' := by ring
  have mA := meshGlue_meas_avg (100 * (q * q')) (100 * q) q'
  have mF : Measurable t.F₁ := Measurable.lintegral_prod_left' h.meas_dens
  have mc : Measurable (t.Fc ν) := Measurable.lintegral_prod_left'
    (f := fun w : ℝ × TileField (100 * q) => t.shiftDens w.1 w.2) h.meas_shift
  have mT : Measurable fun w : t.Sample => (w.1, w.2.2) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have mW : Measurable fun w : Bool × TileField (100 * (q * q')) =>
      (if w.1 then (1 : Fin 3) else 0, cellAvg (100 * (q * q')) (100 * q) q' w.2) :=
    ((measurable_of_finite fun c : Bool => if c then (1 : Fin 3) else 0).comp
      measurable_fst).prodMk (mA.comp measurable_snd)
  have hlaw : (flagLaw s.p t.F₁ (t.Fc ν) q').map (fun w =>
        (if w.1 then (1 : Fin 3) else 0, cellAvg (100 * (q * q')) (100 * q) q' w.2)) =
      (t.law s ν).map fun w => (w.1, w.2.2) := by
    have habs : t.absent s ν = fun x => 1 - ENNReal.ofReal s.p * t.Fc ν x := by
      funext x
      simp only [Tile.absent, hp, ENNReal.ofReal_zero, zero_mul, add_zero]
    have e1 := meshGlue_map_density (tileGauss (100 * (q * q')))
      (F := fun x => ENNReal.ofReal s.p * t.F₁ x) mA (mF.const_mul _)
    have e0 := meshGlue_map_density (tileGauss (100 * (q * q')))
      (F := fun x => 1 - ENNReal.ofReal s.p * t.Fc ν x) mA
      (measurable_const.sub (mc.const_mul _))
    have e2 : ENNReal.ofReal s.p • (tileGauss (100 * q)).withDensity t.F₁ =
        (tileGauss (100 * q)).withDensity fun x => ENNReal.ofReal s.p * t.F₁ x :=
      (withDensity_smul _ mF).symm
    unfold flagLaw
    rw [meshGlue_flag_map _ _ mA, e1, e0, cellAvg_gauss _ _ _ hP]
    unfold Tile.law
    rw [hp, ENNReal.ofReal_zero, zero_smul, Measure.prod_zero, add_zero, Measure.map_add _ _ mT,
      meshGlue_sample_map, meshGlue_sample_map, Measure.map_smul _ measurable_snd.aemeasurable,
      meshGlue_present_snd h, e2,
      Measure.map_snd_prod, measure_univ, one_smul, habs]
  have hsnd : (flagLaw s.p t.F₁ (t.Fc ν) q').map Prod.snd ≤
      ENNReal.ofReal (3 / 2) • tileGauss (100 * (q * q')) := by
    have hpΛ : s.p * s.Λ ≤ 1 / 2 := by
      have h1 := h.small
      rw [hp, zero_mul, add_zero] at h1
      exact h1
    have hF (x : TileField (100 * q)) : ENNReal.ofReal s.p * t.F₁ x ≤ ENNReal.ofReal (1 / 2) := by
      have h1 : t.F₁ x ≤ ENNReal.ofReal s.Λ :=
        (lintegral_mono fun ℓ => h.sup_dens (ℓ, x)).trans (by simp)
      calc ENNReal.ofReal s.p * t.F₁ x ≤ ENNReal.ofReal s.p * ENNReal.ofReal s.Λ := by gcongr
        _ = ENNReal.ofReal (s.p * s.Λ) := (ENNReal.ofReal_mul h.p_pos.le).symm
        _ ≤ _ := ENNReal.ofReal_le_ofReal hpΛ
    have mf : Measurable fun g => ENNReal.ofReal s.p *
        t.F₁ (cellAvg (100 * (q * q')) (100 * q) q' g) := (mF.comp mA).const_mul _
    unfold flagLaw
    rw [Measure.map_add _ _ measurable_snd, Measure.map_snd_prod, Measure.map_snd_prod,
      measure_univ, measure_univ, one_smul, one_smul, ← withDensity_add_left mf,
      ← withDensity_const]
    refine withDensity_mono (ae_of_all _ fun g => ?_)
    have h32 : ENNReal.ofReal (1 / 2) + 1 = ENNReal.ofReal (3 / 2) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    exact (add_le_add (hF _) tsub_le_self).trans h32.le
  refine ⟨?_, hsnd, hlaw⟩
  have h2 : IsProbabilityMeasure ((t.law s ν).map fun w => (w.1, w.2.2)) :=
    (Measure.isProbabilityMeasure_map_iff mT.aemeasurable).2 (Tile.law_isProbability h hν hR)
  rw [← hlaw] at h2
  exact (Measure.isProbabilityMeasure_map_iff mW.aemeasurable).1 h2

/-- The flag with the field of the coarse mesh has the law of the projected densities: they are the
second alternative of the coarse tile (§62). -/
theorem flagLaw_coarse (h : t.IsTileLaw s) (hν : IsProbabilityMeasure ν)
    (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) (h' : t'.IsTileLaw s') (hp : s'.p' = s.p)
    (h₁ : t'.lateIn = meshProj 100 q q' t.F₁) (hc : t'.lateOut = meshProj 100 q q' (t.Fc ν)) :
    (flagLaw s.p t.F₁ (t.Fc ν) q').map (fun w =>
        (if w.1 then (2 : Fin 3) else 0, cellAvg (100 * (q * q')) (100 * q') q w.2)) =
      (t'.lateLaw s').map fun w => (w.1, w.2.2) := by
  have := h.prior
  have := h'.prior
  have := hν
  have hγ : IsProbabilityMeasure (tileGauss (100 * (q * q'))) := by
    unfold tileGauss
    infer_instance
  have hγ' : IsProbabilityMeasure (tileGauss (100 * q')) := by
    unfold tileGauss
    infer_instance
  have mA := meshGlue_meas_avg (100 * (q * q')) (100 * q) q'
  have mB := meshGlue_meas_avg (100 * (q * q')) (100 * q') q
  have mF : Measurable t.F₁ := Measurable.lintegral_prod_left' h.meas_dens
  have mc : Measurable (t.Fc ν) := Measurable.lintegral_prod_left'
    (f := fun w : ℝ × TileField (100 * q) => t.shiftDens w.1 w.2) h.meas_shift
  have mG : Measurable fun x => 1 - ENNReal.ofReal s.p * t.Fc ν x :=
    measurable_const.sub (mc.const_mul _)
  have mPF := (meshProj_bounds (b := 100) (q := q) (q' := q') mF).1
  have mPc := (meshProj_bounds (b := 100) (q := q) (q' := q') mc).1
  have mT : Measurable fun w : t'.Sample => (w.1, w.2.2) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hpΛ : s.p * s.Λ ≤ 1 / 2 := by
    have h1 := h.small
    have h2 := mul_nonneg h.late_nonneg.1 h.dens_nonneg.2
    linarith
  have hFc (x : TileField (100 * q)) : ENNReal.ofReal s.p * t.Fc ν x ≤ 1 := by
    calc ENNReal.ofReal s.p * t.Fc ν x ≤ ENNReal.ofReal s.p * ENNReal.ofReal s.Λ := by
          gcongr
          exact Tile.Fc_le h hν hR x
      _ = ENNReal.ofReal (s.p * s.Λ) := (ENNReal.ofReal_mul h.p_pos.le).symm
      _ ≤ 1 := ENNReal.ofReal_le_one.2 (by linarith)
  have hproj : meshProj 100 q q' (fun x => 1 - ENNReal.ofReal s.p * t.Fc ν x) =
      fun v => 1 - ENNReal.ofReal s.p * meshProj 100 q q' (t.Fc ν) v := by
    funext v
    unfold meshProj
    have ms : Measurable fun (g : TileField (100 * (q * q'))) y =>
        g y + (v (Fin.ofNat (100 * q') (y.1.val / q), Fin.ofNat (100 * q') (y.2.val / q)) -
          cellAvg (100 * (q * q')) (100 * q') q g
            (Fin.ofNat (100 * q') (y.1.val / q), Fin.ofNat (100 * q') (y.2.val / q))) / q := by
      refine Measurable.of_eval fun y => ?_
      have h3 : Measurable fun g : TileField (100 * (q * q')) =>
          cellAvg (100 * (q * q')) (100 * q') q g
            (Fin.ofNat (100 * q') (y.1.val / q), Fin.ofNat (100 * q') (y.2.val / q)) :=
        (measurable_pi_apply _).comp mB
      fun_prop
    have mI := mc.comp (mA.comp ms)
    simp only [Function.comp_def] at mI
    rw [lintegral_sub (mI.const_mul _)
      (ne_top_of_le_ne_top ENNReal.one_ne_top ((lintegral_mono fun g => hFc _).trans (by simp)))
      (ae_of_all _ fun g => hFc _), lintegral_one, measure_univ, lintegral_const_mul _ mI]
  have e1 : ((tileGauss (100 * (q * q'))).withDensity fun g => ENNReal.ofReal s.p *
        t.F₁ (cellAvg (100 * (q * q')) (100 * q) q' g)).map
        (cellAvg (100 * (q * q')) (100 * q') q) =
      ENNReal.ofReal s.p • (tileGauss (100 * q')).withDensity (meshProj 100 q q' t.F₁) := by
    have e : (fun g => ENNReal.ofReal s.p * t.F₁ (cellAvg (100 * (q * q')) (100 * q) q' g)) =
        ENNReal.ofReal s.p • fun g => t.F₁ (cellAvg (100 * (q * q')) (100 * q) q' g) := rfl
    have mFA : Measurable fun g => t.F₁ (cellAvg (100 * (q * q')) (100 * q) q' g) := mF.comp mA
    rw [e, withDensity_smul _ mFA, Measure.map_smul _ mB.aemeasurable, meshProj_spec mF]
  have e0 : ((tileGauss (100 * (q * q'))).withDensity fun g => 1 - ENNReal.ofReal s.p *
        t.Fc ν (cellAvg (100 * (q * q')) (100 * q) q' g)).map
        (cellAvg (100 * (q * q')) (100 * q') q) =
      (tileGauss (100 * q')).withDensity
        fun v => 1 - ENNReal.ofReal s.p * meshProj 100 q q' (t.Fc ν) v := by
    have e := meshProj_spec (q' := q') mG
    rw [hproj] at e
    exact e
  have e2 : ENNReal.ofReal s.p • (tileGauss (100 * q')).withDensity (meshProj 100 q q' t.F₁) =
      ENNReal.ofReal s.p • (tileGauss (100 * q')).withDensity t'.lateIn := by
    rw [h₁]
  unfold flagLaw Tile.lateLaw
  rw [meshGlue_flag_map _ _ mB, e1, e0, e2, hp, hc, Measure.map_add _ _ mT,
    meshGlue_sample_map, meshGlue_sample_map, Measure.map_smul _ measurable_snd.aemeasurable,
    Measure.map_snd_prod,
    Measure.map_snd_prod, measure_univ, one_smul, one_smul]

end Flag

end AndersonEdge
