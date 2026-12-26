module

public import AndersonEdge.Lift.Close
public import AndersonEdge.Lift.Group
public import AndersonEdge.Lift.Reps

/-!
# The comparison of the two endpoint pencils

§23.2 [sub:warm-lift-2]: the extension of (23.4) [eq:G43] from representatives to all sites, and the
probability of the event.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Spatial

noncomputable section

namespace AndersonEdge

/-! ### Distances and forms -/

/-- Two sites of one cell are at scaled distance at most `δ = hn`, §22.1 [sub:restart-1]. -/
private lemma compare_cell_dist {l : ℕ} [NeZero l] {cg : CellGrid l} {o : Site l → Site l}
    {h n : ℝ} (hh : 0 < h) (hs : CellSampling cg o n) (x : Site l) :
    h * torusDist x (o x) ≤ h * n := by
  have hn : 0 < n := by linarith [hs.side.1]
  have key : ∀ {k : ℕ} (cz : ZMod l → Fin k), ArcComparable cz (1 - 1 / n) (1 + 1 / n) n →
      ∀ s t, cz s = cz t → (cyclicDist s t : ℝ) ≤ n := fun cz hc s t hst => by
    obtain ⟨a, m, -, -, hm, -, hup⟩ := hc (cz s)
    rw [add_mul, one_mul, one_div_mul_cancel hn.ne'] at hup
    have h1 := (hm s).1 rfl
    have h2 := (hm t).1 hst.symm
    have h3 : cyclicDist s t < m := by
      unfold cyclicDist
      rcases le_total (s - a).val (t - a).val with h | h
      · have h4 := ZMod.val_sub h
        rw [sub_sub_sub_cancel_right] at h4
        omega
      · have h4 := ZMod.val_sub h
        rw [sub_sub_sub_cancel_right] at h4
        omega
    have h5 : (cyclicDist s t : ℝ) + 1 ≤ m := by exact_mod_cast h3
    linarith
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (hs.rep_mem x)
  refine mul_le_mul_of_nonneg_left ?_ hh.le
  unfold torusDist
  rw [Nat.cast_max]
  exact max_le (key cg.cx hs.cells.1 _ _ e1.symm) (key cg.cy hs.cells.2 _ _ e2.symm)

/-- The torus distance is symmetric, §2 [sec:results]. -/
private lemma compare_dist_comm {l : ℕ} [NeZero l] (x y : Site l) :
    torusDist x y = torusDist y x :=
  Return.transferSquares_torusDist_comm x y

/-- The triangle inequality for scaled distances, §2 [sec:results]. -/
private lemma compare_dist_tri {l : ℕ} [NeZero l] {h : ℝ} (hh : 0 < h) (x y z : Site l) :
    h * torusDist x z ≤ h * torusDist x y + h * torusDist y z := by
  have h1 : (torusDist x z : ℝ) ≤ torusDist x y + torusDist y z := by
    exact_mod_cast Return.transferSquares_torusDist_triangle x y z
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left h1 hh.le

/-- The bounds (22.2) [eq:G28] and (22.3) [eq:G29] hold with larger constants. -/
private lemma compare_good_mono {l : ℕ} [NeZero l] {h a a' K K' : ℝ} (hh : 0 < h) (ha : a ≤ a')
    (hK : K ≤ K') {Z : Site l → ℝ} (hZ : LocalGood h a 0 K Z) : LocalGood h a' 0 K' Z := by
  refine ⟨fun x m₁ m₂ h1 h2 h3 h4 f g => (hZ.box x m₁ m₂ h1 h2 h3 h4 f g).trans ?_,
    fun f => (hZ.full f).trans ?_⟩
  · have hm : 0 ≤ h * max (m₁ : ℝ) m₂ + 0 :=
      add_nonneg (mul_nonneg hh.le (le_max_of_le_left (Nat.cast_nonneg _))) le_rfl
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha hm) (by positivity)
  · have h1 : 0 ≤ ∑ x, ‖f x‖ ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK (sq_nonneg h)) h1
    linarith

/-! ### The modulus on one grid -/

/-- The spectral term `h²(iH − a)` of §23.2 [sub:warm-lift-2] satisfies the hypotheses of (22.4)
[eq:G30] with the constants `u⁶` and `H + 1`. -/
private lemma compare_unitHeight {l : ℕ} [NeZero l] {u h H a : ℝ} (hu : 1 ≤ u) (hH : 1 ≤ H)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {X : Site l → ℝ} (hX : LocalGood h (u ^ 6) 0 (u ^ 6) X) :
    UnitHeight h (u ^ 6) 0 (u ^ 6) (H + 1) X (stdHt h H a) := by
  have h6 : 1 ≤ u ^ 6 := one_le_pow₀ hu
  refine ⟨⟨h6, h6, by linarith, le_rfl, zero_le_one⟩, hX, fun x => ?_, fun x => ?_⟩
  · rw [stdHt, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg h), mul_comm]
    refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) (sq_nonneg h)
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ha0]
    linarith
  · have e : (stdHt h H a x).im = h ^ 2 * H := by
      simp only [stdHt, Complex.im_ofReal_mul, Complex.sub_im, Complex.mul_I_im,
        Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    rw [e]
    exact le_mul_of_one_le_right (sq_nonneg h) hH

/-- The modulus (22.4) [eq:G30] in the first argument at the height `H ≤ u^{D₀}`, with the loss
`u^{8+2κ}√δ`, `κ = max(6, D₀)`: the diagonal, the imaginary parts (the free kernel is real), and the
entries at scaled distance at least `√δ`. -/
private lemma compare_modulus (D₀ : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l]
    (u h δ H a : ℝ) (X : Site l → ℝ), RestartScale l u h 4 → δ ≤ 1 / 16 → 1 ≤ H → H ≤ u ^ D₀ →
    0 ≤ a → a ≤ 1 → LocalGood h (u ^ 6) 0 (u ^ 6) X → ∀ x x', h * torusDist x x' ≤ δ →
      ‖unitG 4 (stdHt h H a) X x x - unitG 4 (stdHt h H a) X x' x'‖ ≤
          C * u ^ (8 + 2 * max 6 D₀) * Real.sqrt δ ∧
        (∀ z, |(unitG 4 (stdHt h H a) X x z).im - (unitG 4 (stdHt h H a) X x' z).im| ≤
          C * u ^ (8 + 2 * max 6 D₀) * Real.sqrt δ) ∧
        ∀ z, Real.sqrt δ ≤ h * torusDist x z →
          ‖unitG 4 (stdHt h H a) X x z - unitG 4 (stdHt h H a) X x' z‖ ≤
            C * u ^ (8 + 2 * max 6 D₀) * Real.sqrt δ := by
  obtain ⟨C₁, hC₁, H₁⟩ := restart_modulus
  obtain ⟨C₂, hC₂, H₂⟩ := restart_modulus_entry
  refine ⟨9 * (C₁ + C₂), by positivity, ?_⟩
  intro l _ u h δ H a X hs hδ hH hHD ha0 ha1 hX x x' hd
  have hu1 : 1 ≤ u := hs.size
  have hu0 : 0 < u := by linarith
  have hU := compare_unitHeight hu1 hH ha0 ha1 hX
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = max 6 D₀ := ⟨_, rfl⟩
  rw [← hκ]
  -- the constants
  have hsum : u ^ 6 + (H + 1) ≤ 3 * u ^ κ := by
    have h1 : u ^ 6 ≤ u ^ κ := by
      rw [← Real.rpow_natCast u 6]
      exact Real.rpow_le_rpow_of_exponent_le hu1 (by rw [hκ]; exact_mod_cast le_max_left _ _)
    have h2 : H ≤ u ^ κ :=
      hHD.trans (Real.rpow_le_rpow_of_exponent_le hu1 (hκ ▸ le_max_right _ _))
    have h3 : 1 ≤ u ^ 6 := one_le_pow₀ hu1
    linarith
  have hP : u ^ 6 * (u ^ 6 + (H + 1)) ^ 2 * u ^ 2 ≤ 9 * u ^ (8 + 2 * κ) := by
    have h0 : 0 ≤ u ^ 6 + (H + 1) := by positivity
    have e : u ^ (8 + 2 * κ) = u ^ 8 * (u ^ κ) ^ 2 := by
      rw [Real.rpow_add hu0, ← Real.rpow_natCast u 8, ← Real.rpow_natCast (u ^ κ) 2,
        ← Real.rpow_mul hu0.le, mul_comm κ]
      norm_num
    calc u ^ 6 * (u ^ 6 + (H + 1)) ^ 2 * u ^ 2 ≤ u ^ 6 * (3 * u ^ κ) ^ 2 * u ^ 2 := by gcongr
      _ = _ := by rw [e]; ring
  have hbd : ∀ C : ℝ, 0 < C → C ≤ C₁ + C₂ →
      C * (u ^ 6 * (u ^ 6 + (H + 1)) ^ 2 * u ^ 2) * Real.sqrt (h * torusDist x x' + 0) ≤
        9 * (C₁ + C₂) * u ^ (8 + 2 * κ) * Real.sqrt δ := fun C hC hCC => by
    refine mul_le_mul ?_ (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _) (by positivity)
    calc _ ≤ (C₁ + C₂) * (9 * u ^ (8 + 2 * κ)) := by gcongr
      _ = _ := by ring
  have hM := H₁ l u h 4 _ _ _ _ X _ hs hU x x'
  obtain ⟨hD, hE⟩ := H₂ l u h 4 _ _ _ _ X _ hs hU x x' (hd.trans hδ)
  refine ⟨hD.trans (hbd C₂ hC₂ (by linarith)), fun z => ?_, fun z hz => ?_⟩
  · refine le_trans ?_ ((hM z (hd.trans hδ)).1.trans (hbd C₁ hC₁ (by linarith)))
    refine le_trans (le_of_eq ?_) (Complex.abs_im_le_norm _)
    have hK := (freeMass_kernel (l := l) hs.mesh.1).2.1
    rw [Matrix.add_apply, Matrix.add_apply, hK x z, hK x' z, Complex.sub_im, Complex.add_im,
      Complex.add_im, Complex.ofReal_im, Complex.ofReal_im, add_zero, add_zero]
  · refine (hE z ((Real.sqrt_le_sqrt (by linarith)).trans hz)).trans (hbd C₂ hC₂ (by linarith))

/-! ### The extension to all sites -/

/-- The extension to all sites at the end of §23.2 [sub:warm-lift-2]: from the comparison at the
representatives at accuracy `D₁` and the modulus (22.4) [eq:G30] on each grid, with the loss
`u^{C₀}√δ`; `b` and `D₁` are large after `D`. -/
theorem compare_extend (D₀ D : ℝ) (hD₀ : 0 ≤ D₀) (hD : 0 < D) : ∃ D₁ b₀ : ℝ, 0 < D₁ ∧
    ∀ b : ℝ, b₀ ≤ b → ∃ u₀ : ℝ, ∀ (l l' : ℕ) [NeZero l] [NeZero l']
    (u h h' δ η H c a a' : ℝ) (a₀ : ZMod l → ZMod l') (cg' : CellGrid l') (o : Site l → Site l)
    (o' : Site l' → Site l') (p : ℕ) (X : Site l → ℝ) (X' : Site l' → ℝ), u₀ ≤ u →
    RestartScale l u h 4 → RestartScale l' u h' 4 → LiftMap h h' η a₀ → η ≤ δ → h' ≤ δ →
    δ ≤ 2 * u ^ (-b) → CellPair h h' δ a₀ cg' o o' p → 1 ≤ H → H ≤ u ^ D₀ → 0 ≤ a → a ≤ 1 →
    0 ≤ a' → a' ≤ 1 → LocalGood h (u ^ 6) 0 (u ^ 6) X → LocalGood h' (u ^ 6) 0 (u ^ 6) X' →
    (∀ x y, o x = x → o y = y → ‖unitG 4 (stdHt h H a) X x y -
      unitG 4 (stdHt h' H a') X' (fibreSite a₀ x) (fibreSite a₀ y) -
        (if x = y then (c : ℂ) else 0)‖ ≤ u ^ (-D₁)) →
    LiftClose u h h' δ D H c a a' a₀ X X' := by
  have _ := hD₀
  obtain ⟨C, hC, HM⟩ := compare_modulus D₀
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = max 6 D₀ := ⟨_, rfl⟩
  rw [← hκ] at HM
  have hκ6 : 6 ≤ κ := hκ ▸ le_max_left _ _
  refine ⟨D + 1, 2 * D + 4 * κ + 18, by linarith, fun b hb => ⟨max 32 (8 * C + 1), ?_⟩⟩
  intro l l' _ _ u h h' δ η H c a a' a₀ cg' o o' p X X' hu hs hs' hmap hη hh'δ hδb hcp hH hHD
    ha0 ha1 ha0' ha1' hX hX' hrep
  have hu32 : 32 ≤ u := (le_max_left _ _).trans hu
  have huC : 8 * C + 1 ≤ u := (le_max_right _ _).trans hu
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have hh := hs.mesh.1
  have hh' := hs'.mesh.1
  have hδ0 : 0 < δ := hh'.trans_le hh'δ
  have hδ16 : δ ≤ 1 / 16 := by
    have h1 : u ^ (-b) ≤ 1 / 32 := by
      refine (Real.rpow_le_rpow_of_exponent_le hu1 (by linarith : -b ≤ -1)).trans ?_
      rw [Real.rpow_neg_one, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) hu32
    linarith
  -- the total loss
  obtain ⟨R, hR⟩ : ∃ R, R = C * u ^ (8 + 2 * κ) * Real.sqrt δ := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  have hsqrt : Real.sqrt δ ≤ 2 * u ^ (-(b / 2)) := by
    have h0 : 0 < u ^ (-(b / 2)) := Real.rpow_pos_of_pos hu0 _
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have e : (u ^ (-(b / 2))) ^ 2 = u ^ (-b) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
      congr 1
      push_cast
      ring
    rw [mul_pow, e]
    linarith [Real.rpow_pos_of_pos hu0 (-b)]
  have hR4 : 4 * R ≤ 8 * C * u ^ (-(D + 1)) := by
    have h1 : u ^ (8 + 2 * κ) * u ^ (-(b / 2)) ≤ u ^ (-(D + 1)) := by
      rw [← Real.rpow_add hu0]
      exact Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
    calc 4 * R ≤ 4 * (C * u ^ (8 + 2 * κ) * (2 * u ^ (-(b / 2)))) := by rw [hR]; gcongr
      _ = 8 * C * (u ^ (8 + 2 * κ) * u ^ (-(b / 2))) := by ring
      _ ≤ _ := by gcongr
  have htot : 4 * R + u ^ (-(D + 1)) ≤ u ^ (-D) := by
    have h0 := Real.rpow_pos_of_pos hu0 (-(D + 1))
    have e : u ^ (-D) = u * u ^ (-(D + 1)) := by
      rw [← Real.rpow_one_add' hu0.le (by linarith)]
      ring_nf
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_right huC h0.le]
  -- the distances to the representatives
  have hdo : ∀ x, h * torusDist x (o x) ≤ δ := fun x =>
    (compare_cell_dist hh hcp.fine x).trans_eq (mul_div_cancel₀ _ hh.ne')
  have hdo' : ∀ x, h' * torusDist (fibreSite a₀ x) (fibreSite a₀ (o x)) ≤ δ := fun x => by
    rw [hcp.rep x]
    exact (compare_cell_dist hh' hcp.coarse _).trans_eq hcp.size.2.symm
  have hoo : ∀ x, o (o x) = o x := fun x => hcp.fine.rep_const _ _ (hcp.fine.rep_mem x)
  -- the two moduli and the comparison at the representatives
  obtain ⟨G, hG⟩ : ∃ G, G = unitG 4 (stdHt h H a) X := ⟨_, rfl⟩
  obtain ⟨G', hG'⟩ : ∃ G', G' = unitG 4 (stdHt h' H a') X' := ⟨_, rfl⟩
  have hsym : ∀ x y, G x y = G y x := fun x y => by rw [hG]; exact unitG_symm _ _ _ _ _
  have hsym' : ∀ x y, G' x y = G' y x := fun x y => by rw [hG']; exact unitG_symm _ _ _ _ _
  have M := fun x => HM l u h δ H a X hs hδ16 hH hHD ha0 ha1 hX x (o x) (hdo x)
  have M' := fun x => HM l' u h' δ H a' X' hs' hδ16 hH hHD ha0' ha1' hX' _ _ (hdo' x)
  rw [← hG, ← hR] at M
  rw [← hG', ← hR] at M'
  rw [← hG, ← hG'] at hrep
  refine ⟨hX.full, hX'.full, ?_⟩
  rw [← hG, ← hG']
  refine ⟨fun x => ?_, fun x y => ?_, fun x y hxy => ?_⟩
  · -- the diagonal
    have h1 := (M x).1
    have h2 := (M' x).1
    have h3 := hrep (o x) (o x) (hoo x) (hoo x)
    rw [ite_eq_left rfl] at h3
    have e : G x x - G' (fibreSite a₀ x) (fibreSite a₀ x) - (c : ℂ) =
        (G x x - G (o x) (o x)) -
          (G' (fibreSite a₀ x) (fibreSite a₀ x) -
            G' (fibreSite a₀ (o x)) (fibreSite a₀ (o x))) +
          (G (o x) (o x) - G' (fibreSite a₀ (o x)) (fibreSite a₀ (o x)) - (c : ℂ)) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
    linarith
  · -- the imaginary parts
    have h1 := (M x).2.1 y
    have h2 := (M y).2.1 (o x)
    have h3 := (M' x).2.1 (fibreSite a₀ y)
    have h4 := (M' y).2.1 (fibreSite a₀ (o x))
    rw [hsym y, hsym (o y)] at h2
    rw [hsym' (fibreSite a₀ y), hsym' (fibreSite a₀ (o y))] at h4
    have h5 := (Complex.abs_im_le_norm _).trans (hrep (o x) (o y) (hoo x) (hoo y))
    have e : (if o x = o y then (c : ℂ) else 0).im = 0 := by
      split_ifs
      · exact Complex.ofReal_im c
      · exact Complex.zero_im
    rw [Complex.sub_im, Complex.sub_im, e, sub_zero] at h5
    rw [abs_le] at h1 h2 h3 h4 h5 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]
  · -- the separated entries
    obtain ⟨s, hs0⟩ : ∃ s, s = δ ^ (1 / 8 : ℝ) := ⟨_, rfl⟩
    rw [← hs0] at hxy
    have hsp : 0 < s := hs0 ▸ Real.rpow_pos_of_pos hδ0 _
    have hs1 : s ≤ 1 := hs0 ▸ Real.rpow_le_one hδ0.le (by linarith) (by norm_num)
    have hs8 : δ = s ^ 8 := by
      rw [hs0, ← Real.rpow_natCast, ← Real.rpow_mul hδ0.le]
      norm_num
    have hδs : δ ≤ s := hs8 ▸ pow_le_of_le_one hsp.le hs1 (by norm_num)
    have hqs : Real.sqrt δ ≤ s := by
      rw [hs8, show s ^ 8 = (s ^ 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]
      exact pow_le_of_le_one hsp.le hs1 (by norm_num)
    have t1 := compare_dist_tri hh x (o x) y
    have t2 := compare_dist_tri hh (o x) (o y) y
    have t3 := compare_dist_tri hh' (fibreSite a₀ x) (fibreSite a₀ (o x)) (fibreSite a₀ y)
    have t4 := (abs_le.1 (hmap.dist x y)).1
    have d1 := hdo x
    have d2 := hdo y
    have d3 := hdo' x
    rw [compare_dist_comm (o y) y] at t2
    have hne : o x ≠ o y := fun hxo => by
      have h0 : torusDist (o y) (o y) = 0 := by
        simp only [torusDist, cyclicDist, sub_self, ZMod.val_zero, min_self, max_self]
      rw [hxo, h0, Nat.cast_zero, mul_zero] at t2
      rw [hxo] at t1 d1
      linarith
    have h1 := (M x).2.2 y (by linarith)
    have h2 := (M y).2.2 (o x) (by rw [compare_dist_comm]; linarith)
    have h3 := (M' x).2.2 (fibreSite a₀ y) (by linarith)
    have h4 := (M' y).2.2 (fibreSite a₀ (o x)) (by rw [compare_dist_comm]; linarith)
    rw [hsym y, hsym (o y)] at h2
    rw [hsym' (fibreSite a₀ y), hsym' (fibreSite a₀ (o y))] at h4
    have h5 := hrep (o x) (o y) (hoo x) (hoo y)
    rw [ite_eq_right hne, sub_zero] at h5
    have e : G x y - G' (fibreSite a₀ x) (fibreSite a₀ y) =
        ((G x y - G (o x) y) + (G (o x) y - G (o x) (o y))) -
          ((G' (fibreSite a₀ x) (fibreSite a₀ y) - G' (fibreSite a₀ (o x)) (fibreSite a₀ y)) +
            (G' (fibreSite a₀ (o x)) (fibreSite a₀ y) -
              G' (fibreSite a₀ (o x)) (fibreSite a₀ (o y)))) +
          (G (o x) (o y) - G' (fibreSite a₀ (o x)) (fibreSite a₀ (o y))) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
      (add_le_add (norm_add_le _ _) (norm_add_le _ _))) le_rfl).trans ?_)
    linarith

/-! ### The event -/

/-- Five events of failure `e^{−a₁u}`, `a₁ = a_Tc_T + 1`, have total probability at most
`e^{−a_TT}` for `T ≤ c_Tu`, §23.2 [sub:warm-lift-2]. -/
private lemma compare_five_exp {aT cT u T : ℝ} (haT : 0 < aT) (hT : T ≤ cT * u) (hu : 4 ≤ u) :
    5 * Real.exp (-((aT * cT + 1) * u)) ≤ Real.exp (-(aT * T)) := by
  have h1 : (5 : ℝ) ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have h2 := mul_le_mul_of_nonneg_left hT haT.le
  calc 5 * Real.exp (-((aT * cT + 1) * u)) ≤
        Real.exp u * Real.exp (-((aT * cT + 1) * u)) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp (u + -((aT * cT + 1) * u)) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)

/-- The mesh rows of §23.2 [sub:warm-lift-2]: `δ ≤ 1`, `h' ≤ δ²` and `8u^{−B} ≤ δ` for
`B ≥ 2b + 2`. -/
private lemma compare_mesh {u b B δ h' : ℝ} (hu : 16 ≤ u) (hb : 1 ≤ b) (hB : 2 * b + 2 ≤ B)
    (hδ1 : u ^ (-b) / 2 ≤ δ) (hδ2 : δ ≤ 2 * u ^ (-b)) (hh : h' ≤ 2 * u ^ (-B)) :
    δ ≤ 1 ∧ h' ≤ δ ^ 2 ∧ 8 * u ^ (-B) ≤ δ := by
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  obtain ⟨w, hw⟩ : ∃ w, w = u ^ (-b) := ⟨_, rfl⟩
  rw [← hw] at hδ1 hδ2
  have hw0 : 0 < w := hw ▸ Real.rpow_pos_of_pos hu0 _
  have hinv : u⁻¹ ≤ 1 / 16 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hu
  have hinv0 : 0 < u⁻¹ := inv_pos.2 hu0
  have hw1 : w ≤ 1 / 16 := by
    rw [hw]
    refine (Real.rpow_le_rpow_of_exponent_le hu1 (by linarith : -b ≤ -1)).trans ?_
    rwa [Real.rpow_neg_one]
  have hBw : u ^ (-B) ≤ w ^ 2 * u⁻¹ := by
    have e : w ^ 2 * u⁻¹ = u ^ (-(2 * b + 1)) := by
      rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hu0.le, ← Real.rpow_neg_one,
        ← Real.rpow_add hu0]
      congr 1
      push_cast
      ring
    rw [e]
    exact Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
  have hBw2 : u ^ (-B) ≤ w ^ 2 / 16 := by
    have := mul_le_mul_of_nonneg_left hinv (sq_nonneg w)
    linarith
  refine ⟨by linarith, ?_, ?_⟩
  · have h1 : (w / 2) ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (by positivity) hδ1 2
    linarith [show (w / 2) ^ 2 = w ^ 2 / 4 by ring, sq_nonneg w]
  · nlinarith

/-- The local bounds of an ungrouped endpoint of variance `v ≤ 2h²/u` hold with the constants `u⁶`
outside probability `e^{−a₁u}`, from (22.2) [eq:G28] and (22.3) [eq:G29]. -/
private lemma compare_good (Cl a₁ : ℝ) (hCl : 0 < Cl) (ha₁ : 1 ≤ a₁) : ∃ u₀ : ℝ,
    ∀ (l : ℕ) [NeZero l] (u h E v : ℝ), u₀ ≤ u → RestartScale l u h E → Real.log l ≤ Cl * u →
    0 ≤ v → v ≤ 2 * h ^ 2 / u →
      (fieldLaw fun _ : Site l => v) {X | ¬ LocalGood h (u ^ 6) 0 (u ^ 6) X} ≤
        ENNReal.ofReal (Real.exp (-(a₁ * u))) := by
  obtain ⟨C, hC, HC⟩ := localGood_tail 2 Cl two_pos hCl
  refine ⟨C * a₁, fun l _ u h E v hu hs hlog hv0 hv => ?_⟩
  have hu1 : 1 ≤ u := hs.size
  have hu0 : 0 < u := by linarith
  have hsq : Real.sqrt (a₁ * u * u) ≤ a₁ * u := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have := mul_le_mul_of_nonneg_right ha₁ (show 0 ≤ a₁ * u * u by positivity)
    linarith
  have h1 : C * Real.sqrt (a₁ * u * u) ≤ u ^ 6 :=
    calc C * Real.sqrt (a₁ * u * u) ≤ C * (a₁ * u) := by gcongr
      _ = C * a₁ * u := by ring
      _ ≤ u * u := by gcongr
      _ = u ^ 2 := by ring
      _ ≤ u ^ 6 := pow_le_pow_right₀ hu1 (by norm_num)
  have h2 : C * (a₁ * u * u) ≤ u ^ 6 :=
    calc C * (a₁ * u * u) = C * a₁ * u ^ 2 := by ring
      _ ≤ u * u ^ 2 := by gcongr
      _ = u ^ 3 := by ring
      _ ≤ u ^ 6 := pow_le_pow_right₀ hu1 (by norm_num)
  refine (measure_mono ?_).trans (HC l u h E 0 (a₁ * u) _ hs hlog le_rfl (Or.inl rfl)
    (fun _ => hv0) (packVar_native hs.mesh.1 hu0 hv0 hv) (le_mul_of_one_le_left hu0.le ha₁))
  exact fun X hX hg => hX (compare_good_mono hs.mesh.1 h1 h2 hg)

/-- (23.4) [eq:G43] with arbitrarily high polynomial precision: for `b` large after `D, a₀, c_T,
D₀`, `B` large after `b`, and `u` large after both, the event (23.4) fails with probability at most
`e^{−a₀T}`, uniformly in `d ≥ 0`. -/
theorem lift_compare (cT D₀ D aT : ℝ) (hcT : 0 < cT) (hD₀ : 0 ≤ D₀) (hD : 0 < D) (haT : 0 < aT) :
    ∃ b₀ : ℝ, ∀ b : ℝ, b₀ ≤ b → ∃ B₀ : ℝ, ∀ B : ℝ, B₀ ≤ B → ∃ u₀ : ℝ,
    ∀ (l l' : ℕ) [NeZero l] [NeZero l'] (u T M d h M' d' h' δ η H : ℝ) (a₀ : ZMod l → ZMod l')
    (cg' : CellGrid l') (o : Site l → Site l) (o' : Site l' → Site l') (p : ℕ), u₀ ≤ u →
    LiftScale cT b B u T M d h M' d' h' δ l l' → LiftMap h h' η a₀ → η ≤ 8 * u ^ (-B) →
    CellPair h h' δ a₀ cg' o o' p → 1 ≤ H → H ≤ u ^ D₀ →
      ((fieldLaw fun _ : Site l => warmVar u h).prod (fieldLaw fun _ : Site l' => warmVar u h'))
        {q | ¬ LiftClose u h h' δ D H (liftShift h h') (liftScalar u d h (liftShift h h'))
          (d' / h' ^ 2) a₀ q.1 (coupleField a₀ cg' (δ / h) p q.1 q.2)} ≤
        ENNReal.ofReal (Real.exp (-(aT * T))) := by
  have ha₁ : 1 ≤ aT * cT + 1 := by
    have := mul_pos haT hcT
    linarith
  obtain ⟨a₁, ha⟩ : ∃ a₁, a₁ = aT * cT + 1 := ⟨_, rfl⟩
  rw [← ha] at ha₁
  have ha₁0 : 0 < a₁ := by linarith
  have hCl : 0 < 6 * cT + 7 := by linarith
  obtain ⟨D₁, be, hD₁, He⟩ := compare_extend D₀ D hD₀ hD
  obtain ⟨bg, Hg⟩ := group_compare (6 * cT + 7) D₀ (D₁ + 1) a₁ hCl hD₀ (by linarith) ha₁0
  obtain ⟨br, Hr⟩ := compare_reps cT D₀ (D₁ + 1) a₁ hcT hD₀ (by linarith) ha₁0
  obtain ⟨ul, Hl⟩ := compare_good (6 * cT + 7) a₁ hCl ha₁
  refine ⟨max 1 (max be (max bg br)), fun b hb => ?_⟩
  simp only [max_le_iff] at hb
  obtain ⟨hb1, hbe, hbg, hbr⟩ := hb
  obtain ⟨ue, He⟩ := He b hbe
  obtain ⟨ug, Hg⟩ := Hg b hbg
  obtain ⟨Br, Hr⟩ := Hr b hbr
  refine ⟨max Br (2 * b + 2), fun B hB => ?_⟩
  have hB2 : 2 * b + 2 ≤ B := (le_max_right _ _).trans hB
  obtain ⟨ur, Hr⟩ := Hr B ((le_max_left _ _).trans hB)
  obtain ⟨us, -, Hs⟩ := lift_restart cT b B hcT (by linarith)
  refine ⟨max (max ul ue) (max (max ug ur) (max us 16)), ?_⟩
  intro l l' _ _ u T M d h M' d' h' δ η H a₀ cg' o o' p hu hsc hmap hη hcp hH hHD
  simp only [max_le_iff] at hu
  obtain ⟨⟨hul, hue⟩, ⟨hug, hur⟩, hus, hu16⟩ := hu
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  obtain ⟨hrs, hrs', hvol, hvol'⟩ := Hs u T M d h M' d' h' δ l l' hus hsc
  obtain ⟨hh, hhh, hh1⟩ := hmap.mesh
  have hh' : 0 < h' := hh.trans_le hhh
  have hhδ : h * (δ / h) = δ := mul_div_cancel₀ _ hh.ne'
  have hpδ : h' * p = δ := hcp.size.2.symm
  obtain ⟨hδ1, hmesh, hηδ⟩ :=
    compare_mesh hu16 hb1 hB2 hsc.square.1 hsc.square.2 hsc.mesh.2
  have hδ0 : 0 ≤ δ := by
    rw [← hpδ]
    exact mul_nonneg hh'.le (Nat.cast_nonneg _)
  have hh'δ : h' ≤ δ := hmesh.trans (pow_le_of_le_one hδ0 hδ1 two_ne_zero)
  -- the scalars and the variances
  have hT : 0 < T := (Real.sqrt_pos.2 hu0).trans_le hsc.clock.1
  obtain ⟨-, ha0, ha1, ha0', ha1'⟩ := lift_scalar hu1 hT hsc.fine hsc.coarse hhh hh1
  have Hr := Hr l l' u T M d h M' d' h' δ η H a₀ cg' o o' p hur hsc hmap hcp hH hHD
  obtain ⟨c, hc⟩ : ∃ c, c = liftShift h h' := ⟨_, rfl⟩
  obtain ⟨a, haa⟩ : ∃ a, a = liftScalar u d h (liftShift h h') := ⟨_, rfl⟩
  obtain ⟨a', haa'⟩ : ∃ a', a' = d' / h' ^ 2 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = (1 - Real.exp (-(60 * Real.log u))) / u := ⟨_, rfl⟩
  have hvar : ∀ g, warmVar u g = g ^ 2 * v := fun g => by
    rw [warmVar, hv]
    ring
  have hexp1 : Real.exp (-(60 * Real.log u)) ≤ 1 :=
    Real.exp_le_one_iff.2 (by linarith [Real.log_nonneg hu1])
  have hv0 : 0 ≤ v := by
    rw [hv]
    exact div_nonneg (by linarith) hu0.le
  have hv2 : v ≤ 2 / u := by
    rw [hv]
    exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-(60 * Real.log u))]) hu0.le
  have hvg : ∀ g : ℝ, 0 ≤ g ^ 2 * v ∧ g ^ 2 * v ≤ 2 * g ^ 2 / u := fun g =>
    ⟨by positivity, (mul_le_mul_of_nonneg_left hv2 (sq_nonneg g)).trans_eq (by ring)⟩
  simp only [hvar, ← haa, ← haa'] at Hr ⊢
  simp only [← hc] at Hr ⊢
  rw [← haa] at ha0 ha1
  rw [← haa'] at ha0' ha1'
  -- the laws
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = fieldLaw fun _ : Site l => h ^ 2 * v := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν, ν = fieldLaw fun _ : Site l' => h' ^ 2 * v := ⟨_, rfl⟩
  have : IsProbabilityMeasure μ := by rw [hμ]; unfold fieldLaw; infer_instance
  have : IsProbabilityMeasure ν := by rw [hν]; unfold fieldLaw; infer_instance
  obtain ⟨hψm, hψ⟩ := couple_law hh hv0 hcp
  rw [← hμ, ← hν] at hψ Hr ⊢
  obtain ⟨ψ, hψe⟩ : ∃ ψ : (Site l → ℝ) × (Site l' → ℝ) → Site l' → ℝ,
    ψ = fun q => coupleField a₀ cg' (δ / h) p q.1 q.2 := ⟨_, rfl⟩
  have hψa : ∀ q, coupleField a₀ cg' (δ / h) p q.1 q.2 = ψ q := fun q => by rw [hψe]
  rw [← hψe] at hψm hψ
  simp only [hψa] at Hr ⊢
  -- the five events
  obtain ⟨B₁, hB₁⟩ : ∃ B₁, B₁ = {X | ∃ x y, u ^ (-(D₁ + 1)) <
      ‖unitG 4 (stdHt h H a) X x y -
        unitG 4 (stdHt h H a) (groupField (liftCells a₀ cg') o (δ / h) X) x y‖} := ⟨_, rfl⟩
  obtain ⟨B₂, hB₂⟩ : ∃ B₂, B₂ = {X | ∃ x y, u ^ (-(D₁ + 1)) <
      ‖unitG 4 (stdHt h' H a') X x y -
        unitG 4 (stdHt h' H a') (groupField cg' o' p X) x y‖} := ⟨_, rfl⟩
  obtain ⟨B₃, hB₃⟩ : ∃ B₃, B₃ = {q : (Site l → ℝ) × (Site l' → ℝ) |
      ∃ x y, o x = x ∧ o y = y ∧ u ^ (-(D₁ + 1)) <
        ‖unitG 4 (stdHt h H a) (groupField (liftCells a₀ cg') o (δ / h) q.1) x y -
          unitG 4 (stdHt h' H a') (groupField cg' o' p (ψ q)) (fibreSite a₀ x) (fibreSite a₀ y) -
            (if x = y then (c : ℂ) else 0)‖} := ⟨_, rfl⟩
  obtain ⟨B₄, hB₄⟩ : ∃ B₄ : Set (Site l → ℝ), B₄ = {X | ¬ LocalGood h (u ^ 6) 0 (u ^ 6) X} :=
    ⟨_, rfl⟩
  obtain ⟨B₅, hB₅⟩ : ∃ B₅ : Set (Site l' → ℝ), B₅ = {X | ¬ LocalGood h' (u ^ 6) 0 (u ^ 6) X} :=
    ⟨_, rfl⟩
  have m1 : μ B₁ ≤ ENNReal.ofReal (Real.exp (-(a₁ * u))) := by
    rw [hμ, hB₁]
    exact Hg l u h 4 (δ / h) _ H a (liftCells a₀ cg') o hug hrs hvol hcp.fine
      (hhδ.symm ▸ hsc.square.2) (hhδ.symm ▸ hhh.trans hmesh) (hvg h).1 (hvg h).2 hH hHD ha0 ha1
  have m2 : ν B₂ ≤ ENNReal.ofReal (Real.exp (-(a₁ * u))) := by
    rw [hν, hB₂]
    exact Hg l' u h' 4 p _ H a' cg' o' hug hrs' hvol' hcp.coarse
      (hpδ.symm ▸ hsc.square.2) (hpδ.symm ▸ hmesh) (hvg h').1 (hvg h').2 hH hHD ha0' ha1'
  rw [← hB₃] at Hr
  have m4 : μ B₄ ≤ ENNReal.ofReal (Real.exp (-(a₁ * u))) := by
    rw [hμ, hB₄]
    exact Hl l u h 4 _ hul hrs hvol (hvg h).1 (hvg h).2
  have m5 : ν B₅ ≤ ENNReal.ofReal (Real.exp (-(a₁ * u))) := by
    rw [hν, hB₅]
    exact Hl l' u h' 4 _ hul hrs' hvol' (hvg h').1 (hvg h').2
  -- off the five events the extension applies
  have h3u : 3 * u ^ (-(D₁ + 1)) ≤ u ^ (-D₁) := by
    have e : u ^ (-D₁) = u * u ^ (-(D₁ + 1)) := by
      rw [← Real.rpow_one_add' hu0.le (by linarith)]
      ring_nf
    rw [e]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_pos_of_pos hu0 _).le
  have hsub : {q : (Site l → ℝ) × (Site l' → ℝ) |
      ¬ LiftClose u h h' δ D H c a a' a₀ q.1 (ψ q)} ⊆
      (Prod.fst ⁻¹' B₁ ∪ ψ ⁻¹' B₂) ∪ (Prod.fst ⁻¹' B₄ ∪ ψ ⁻¹' B₅) ∪ B₃ := by
    intro q hq
    by_contra hn
    simp only [Set.mem_union, Set.mem_preimage, not_or, hB₁, hB₂, hB₃, hB₄, hB₅,
      Set.mem_ofPred_eq, not_not, not_exists, not_and, not_lt] at hn
    obtain ⟨⟨⟨n1, n2⟩, n4, n5⟩, n3⟩ := hn
    refine hq (He l l' u h h' δ η H c a a' a₀ cg' o o' p q.1 (ψ q) hue hrs hrs' hmap
      (hη.trans hηδ) hh'δ hsc.square.2 hcp hH hHD ha0 ha1 ha0' ha1' n4 n5 fun x y hx hy => ?_)
    have k1 := n1 x y
    have k2 := n2 (fibreSite a₀ x) (fibreSite a₀ y)
    have k3 := n3 x y hx hy
    refine le_trans ?_ h3u
    rw [show ∀ s s' t t' e : ℂ, s - t - e = (s - s') - (t - t') + (s' - t' - e) from
      fun s s' t t' e => by ring]
    refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans
      ((add_le_add (add_le_add k1 k2) k3).trans_eq (by ring)))
  refine (measure_mono hsub).trans ?_
  have p1 : ∀ S : Set (Site l → ℝ), (μ.prod ν) (Prod.fst ⁻¹' S) ≤ μ S := fun S => by
    refine (Measure.le_map_apply measurable_fst.aemeasurable _).trans ?_
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have p2 : ∀ S : Set (Site l' → ℝ), (μ.prod ν) (ψ ⁻¹' S) ≤ ν S := fun S => by
    refine (Measure.le_map_apply hψm.aemeasurable _).trans ?_
    rw [hψ]
  refine (measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans (add_le_add
    ((measure_union_le _ _).trans (add_le_add ((p1 _).trans m1) ((p2 _).trans m2)))
    ((measure_union_le _ _).trans (add_le_add ((p1 _).trans m4) ((p2 _).trans m5))))) Hr).trans ?_)
  have hE := (Real.exp_pos (-(a₁ * u))).le
  rw [← ENNReal.ofReal_add hE hE, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) hE]
  refine ENNReal.ofReal_le_ofReal ?_
  have := compare_five_exp (cT := cT) haT hsc.clock.2 (show 4 ≤ u by linarith)
  rw [← ha] at this
  linarith

end AndersonEdge
