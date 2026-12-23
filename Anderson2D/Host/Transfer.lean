module

public import Anderson2D.Host.Spatial
public import Anderson2D.Host.Patch

/-!
# Transfer of the spatial bounds to the host

The spatial bounds (17.2) of the primary squares carry over to the host torus: the moments
`J_b` and the weighted mixed bounds in both orientations on near entries by the comparison of
Green functions on the windows, the tails by the decay of the Green function, and the global
mixed bound from the weighted bound at `v = 3`.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Evol Anderson2D.Spatial

noncomputable section

namespace Anderson2D.Host

/-! ### The torus distance -/

section TransferDist

variable {l : ℕ} [NeZero l]

/-- The cyclic distance is the absolute value of the least-absolute-value representative. -/
private theorem transfer_cyclicDist_eq (x y : ZMod l) :
    cyclicDist x y = (x - y).valMinAbs.natAbs := by
  rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub x y, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

/-- Adding an integer `k` moves the least-absolute-value representative by at most `|k|`. -/
private theorem transfer_valMinAbs_add_le (a : ZMod l) (k : ℤ) :
    (a + k).valMinAbs.natAbs ≤ a.valMinAbs.natAbs + k.natAbs := by
  have h := ZMod.natAbs_min_of_le_div_two l (a + k).valMinAbs (a.valMinAbs + k)
    (by push_cast [ZMod.coe_valMinAbs]; rfl) (ZMod.natAbs_valMinAbs_le _)
  omega

/-- The cyclic distance is symmetric. -/
private theorem transfer_cyclicDist_comm (a b : ZMod l) : cyclicDist a b = cyclicDist b a := by
  rw [transfer_cyclicDist_eq, transfer_cyclicDist_eq, ← neg_sub, ZMod.natAbs_valMinAbs_neg]

/-- The triangle inequality for the cyclic distance. -/
private theorem transfer_cyclicDist_triangle (a b c : ZMod l) :
    cyclicDist a c ≤ cyclicDist a b + cyclicDist b c := by
  rw [transfer_cyclicDist_eq, transfer_cyclicDist_eq, transfer_cyclicDist_eq]
  have h := transfer_valMinAbs_add_le (a - b) (b - c).valMinAbs
  rw [ZMod.coe_valMinAbs, sub_add_sub_cancel] at h
  omega

/-- The torus distance is symmetric. -/
private theorem transfer_dist_comm (x y : Site l) : torusDist x y = torusDist y x := by
  rw [torusDist, torusDist, transfer_cyclicDist_comm x.1, transfer_cyclicDist_comm x.2]

/-- The triangle inequality for the torus distance. -/
private theorem transfer_dist_triangle (x y z : Site l) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  have h1 := transfer_cyclicDist_triangle x.1 y.1 z.1
  have h2 := transfer_cyclicDist_triangle x.2 y.2 z.2
  simp only [torusDist]
  omega

/-- At most `2ρ + 1` points of a cycle lie within cyclic distance `ρ` of a point. -/
private theorem transfer_card_cyclic (a : ZMod l) (ρ : ℕ) :
    (Finset.univ.filter (fun c : ZMod l => cyclicDist a c ≤ ρ)).card ≤ 2 * ρ + 1 := by
  have hinj : Set.InjOn (fun c : ZMod l => (a - c).valMinAbs)
      (Finset.univ.filter (fun c : ZMod l => cyclicDist a c ≤ ρ) : Set (ZMod l)) := by
    intro c _ c' _ h
    have h1 := congrArg (fun k : ℤ => (k : ZMod l)) h
    simp only [ZMod.coe_valMinAbs] at h1
    simpa using h1
  have hmaps : ∀ c ∈ Finset.univ.filter (fun c : ZMod l => cyclicDist a c ≤ ρ),
      (a - c).valMinAbs ∈ Finset.Icc (-(ρ : ℤ)) ρ := by
    intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    rw [transfer_cyclicDist_eq] at hc
    simp only [Finset.mem_Icc]
    omega
  have h := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Int.card_Icc] at h
  omega

/-- At most `(2ρ + 1)²` sites lie within distance `ρ` of a site. -/
private theorem transfer_card_ball (x : Site l) (ρ : ℕ) :
    (Finset.univ.filter (fun z : Site l => torusDist x z ≤ ρ)).card ≤ (2 * ρ + 1) ^ 2 := by
  have hsub : Finset.univ.filter (fun z : Site l => torusDist x z ≤ ρ) ⊆
      (Finset.univ.filter (fun c : ZMod l => cyclicDist x.1 c ≤ ρ)) ×ˢ
        (Finset.univ.filter (fun c : ZMod l => cyclicDist x.2 c ≤ ρ)) := by
    intro z hz
    have hz' : torusDist x z ≤ ρ := (Finset.mem_filter.1 hz).2
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨(le_max_left _ _).trans hz', (le_max_right _ _).trans hz'⟩
  refine (Finset.card_le_card hsub).trans ?_
  rw [Finset.card_product, sq]
  exact Nat.mul_le_mul (transfer_card_cyclic _ _) (transfer_card_cyclic _ _)

/-- A finite set inside the ball `B(x, ρ)` has at most `(2ρ + 1)²` sites. -/
private theorem transfer_card_le (S : Finset (Site l)) (x : Site l) (ρ : ℕ)
    (hS : ∀ z ∈ S, torusDist x z ≤ ρ) : (S.card : ℝ) ≤ (2 * ρ + 1) ^ 2 := by
  have h : S ⊆ Finset.univ.filter (fun z : Site l => torusDist x z ≤ ρ) := fun z hz =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hS z hz⟩
  have h2 := (Finset.card_le_card h).trans (transfer_card_ball x ρ)
  exact_mod_cast h2

/-! ### The distance to a set -/

omit [NeZero l] in
/-- `d(z, S) ≤ d(z, y)` for `y ∈ S`. -/
private theorem transfer_setDist_le (S : Finset (Site l)) (z y : Site l) (hy : y ∈ S) :
    setDist S z ≤ torusDist z y := by
  unfold setDist
  refine csInf_le ⟨0, ?_⟩ ⟨y, hy, rfl⟩
  rintro _ ⟨y', -, rfl⟩
  exact Nat.cast_nonneg _

omit [NeZero l] in
/-- `d(z, S) ≥ 0`. -/
private theorem transfer_setDist_nonneg (S : Finset (Site l)) (z : Site l) :
    0 ≤ setDist S z := by
  unfold setDist
  refine Real.sInf_nonneg ?_
  rintro _ ⟨y', -, rfl⟩
  exact Nat.cast_nonneg _

omit [NeZero l] in
/-- The distance to a nonempty set is attained. -/
private theorem transfer_setDist_attained (S : Finset (Site l)) (hS : S.Nonempty) (z : Site l) :
    ∃ y ∈ S, setDist S z = torusDist z y := by
  unfold setDist
  have hne : ((fun y => (torusDist z y : ℝ)) '' (S : Set (Site l))).Nonempty :=
    (Finset.coe_nonempty.2 hS).image _
  have hfin : ((fun y => (torusDist z y : ℝ)) '' (S : Set (Site l))).Finite :=
    (S.finite_toSet).image _
  obtain ⟨y, hy, hy'⟩ := hne.csInf_mem hfin
  exact ⟨y, hy, hy'.symm⟩

omit [NeZero l] in
/-- A map preserving the distances from `z` to the points of `S` preserves `d(z, S)`. -/
private theorem transfer_setDist_image {n : ℕ} [NeZero n] (S : Finset (Site l))
    (e : Site l → Site n) (z : Site l) (h : ∀ y ∈ S, torusDist (e z) (e y) = torusDist z y) :
    setDist (S.image e) (e z) = setDist S z := by
  unfold setDist
  congr 1
  rw [Finset.coe_image, Set.image_image]
  refine Set.image_congr fun y hy => ?_
  rw [h y hy]

end TransferDist

/-! ### Tiles, windows and rectangles -/

section TransferGeom

/-- A site within `r` of a tile, moved by at most `r'`, lies within `r + r'` of the tile. -/
private theorem transfer_near_trans {L k : ℕ} [NeZero L] {a : ℕ × ℕ} {r r' : ℕ} {x y : Site L}
    (hx : NearTile L k a r x) (hxy : torusDist y x ≤ r') : NearTile L k a (r + r') y := by
  obtain ⟨z, hz1, hz2, hz⟩ := hx
  exact ⟨z, hz1, hz2, (transfer_dist_triangle y x z).trans (by omega)⟩

/-- `NearTile` is monotone in the radius. -/
private theorem transfer_near_mono {L k : ℕ} [NeZero L] {a : ℕ × ℕ} {r r' : ℕ} {x : Site L}
    (hx : NearTile L k a r x) (hr : r ≤ r') : NearTile L k a r' x := by
  obtain ⟨z, hz1, hz2, hz⟩ := hx
  exact ⟨z, hz1, hz2, hz.trans hr⟩

/-- Every site lies in its own tile. -/
private theorem transfer_near_self {L k : ℕ} [NeZero L] (x : Site L) :
    NearTile L k (tileOf L k x.1, tileOf L k x.2) 0 x :=
  ⟨x, rfl, rfl, by simp [torusDist, cyclicDist]⟩

/-- The sites of `rect s w₁ w₂` lie within `max(w₁, w₂)` of `s`. -/
private theorem transfer_rect_dist {l : ℕ} [NeZero l] {s y : Site l} {w₁ w₂ q : ℕ}
    (hy : y ∈ rect s w₁ w₂) (hq₁ : w₁ ≤ q) (hq₂ : w₂ ≤ q) : torusDist s y ≤ q := by
  simp only [rect, Finset.mem_filter, Finset.mem_univ, true_and] at hy
  simp only [torusDist, cyclicDist]
  have h1 : min (s.1 - y.1).val (y.1 - s.1).val ≤ (y.1 - s.1).val := min_le_right _ _
  have h2 : min (s.2 - y.2).val (y.2 - s.2).val ≤ (y.2 - s.2).val := min_le_right _ _
  omega

/-- The axis map of a window is a translation: `e(t + m) = e(t) + m` for `t` in the window and
`m ≤ N_tile`. -/
private theorem transfer_axisEmb_add {L k n : ℕ} [NeZero L] (hk : 4 ≤ k) (i : ℕ) (t : ZMod L)
    (ht : (t - (tileStart L k ((i : ℤ) - 1) : ZMod L)).val < winLen L k i) (m : ℕ)
    (hm : m ≤ tileLen L k) :
    axisEmb L k n i (t + (m : ZMod L)) = axisEmb L k n i t + (m : ZMod n) := by
  obtain ⟨-, -, w3⟩ := winLen_bounds (L := L) hk i
  have hmL : m < L := by omega
  have hv : (t + (m : ZMod L) - (tileStart L k ((i : ℤ) - 1) : ZMod L)).val =
      (t - (tileStart L k ((i : ℤ) - 1) : ZMod L)).val + m := by
    rw [show t + (m : ZMod L) - (tileStart L k ((i : ℤ) - 1) : ZMod L) =
        (t - (tileStart L k ((i : ℤ) - 1) : ZMod L)) + (m : ZMod L) by ring, ZMod.val_add,
      ZMod.val_natCast, Nat.mod_eq_of_lt hmL]
    exact Nat.mod_eq_of_lt (by omega)
  unfold axisEmb
  rw [hv]
  push_cast
  ring

/-- The image of a rectangle inside a window is the rectangle of the same sides at the image
of its corner. -/
private theorem transfer_rect_image {L k n : ℕ} [NeZero L] [NeZero n] (hk : 4 ≤ k) (a : ℕ × ℕ)
    (s : Site L) (hs : inWindow L k a s) (w₁ w₂ : ℕ)
    (hw₁ : w₁ ≤ tileLen L k) (hw₂ : w₂ ≤ tileLen L k) :
    (rect s w₁ w₂).image (primEmb L k n a) = rect (primEmb L k n a s) w₁ w₂ := by
  obtain ⟨-, -, w3⟩ := winLen_bounds (L := L) hk a.1
  have hNL : tileLen L k < L := by
    obtain ⟨v1, -, v3⟩ := winLen_bounds (L := L) hk a.1
    have : 1 ≤ winLen L k a.1 ∨ winLen L k a.1 = 0 := by omega
    rcases this with h | h
    · omega
    · have hN0 : tileLen L k = 0 := by omega
      have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
      omega
  have hemb : ∀ i j : ℕ, i ≤ tileLen L k → j ≤ tileLen L k →
      primEmb L k n a (s + ((i : ZMod L), (j : ZMod L))) =
        primEmb L k n a s + ((i : ZMod n), (j : ZMod n)) := by
    intro i j hi hj
    simp only [primEmb, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]
    rw [transfer_axisEmb_add hk a.1 s.1 hs.1 i hi, transfer_axisEmb_add hk a.2 s.2 hs.2 j hj]
  ext y
  simp only [Finset.mem_image, rect, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
    have hx : x = s + (((x.1 - s.1).val : ZMod L), ((x.2 - s.2).val : ZMod L)) := by
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      ext <;> simp
    rw [hx, hemb _ _ (by omega) (by omega)]
    simp only [Prod.fst_add, Prod.snd_add, add_sub_cancel_left, ZMod.val_natCast]
    exact ⟨(Nat.mod_le _ _).trans_lt hx1, (Nat.mod_le _ _).trans_lt hx2⟩
  · rintro ⟨hy1, hy2⟩
    refine ⟨s + (((y.1 - (primEmb L k n a s).1).val : ZMod L),
      ((y.2 - (primEmb L k n a s).2).val : ZMod L)), ⟨?_, ?_⟩, ?_⟩
    · simp only [Prod.fst_add, add_sub_cancel_left, ZMod.val_natCast]
      rw [Nat.mod_eq_of_lt (by omega)]
      exact hy1
    · simp only [Prod.snd_add, add_sub_cancel_left, ZMod.val_natCast]
      rw [Nat.mod_eq_of_lt (by omega)]
      exact hy2
    · rw [hemb _ _ (by omega) (by omega)]
      have e1 : (((y.1 - (primEmb L k n a s).1).val : ℕ) : ZMod n) =
          y.1 - (primEmb L k n a s).1 := ZMod.natCast_zmod_val _
      have e2 : (((y.2 - (primEmb L k n a s).2).val : ℕ) : ZMod n) =
          y.2 - (primEmb L k n a s).2 := ZMod.natCast_zmod_val _
      rw [e1, e2]
      ext <;> simp

end TransferGeom

/-! ### Scalar comparisons -/

section TransferScalar

/-- `|√p − √q| ≤ |p − q|` for `p, q ≥ 1/4`. -/
private theorem transfer_sqrt_diff {p q : ℝ} (hp : 1 / 4 ≤ p) (hq : 1 / 4 ≤ q) :
    |Real.sqrt p - Real.sqrt q| ≤ |p - q| := by
  have h4 : Real.sqrt (1 / 4) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hp' : 1 / 2 ≤ Real.sqrt p := h4 ▸ Real.sqrt_le_sqrt hp
  have hq' : 1 / 2 ≤ Real.sqrt q := h4 ▸ Real.sqrt_le_sqrt hq
  have e : (Real.sqrt p - Real.sqrt q) * (Real.sqrt p + Real.sqrt q) = p - q := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ p by linarith)
    have := Real.sq_sqrt (show (0 : ℝ) ≤ q by linarith)
    nlinarith
  rw [← e, abs_mul, abs_of_pos (by linarith : 0 < Real.sqrt p + Real.sqrt q)]
  nlinarith [abs_nonneg (Real.sqrt p - Real.sqrt q)]

/-- `|√s₁√s₂ − √t₁√t₂| ≤ 3η` for `s_i, t_i ∈ [1/2, 3/2]` with `|s_i − t_i| ≤ η`. -/
private theorem transfer_sqrt_prod_diff {s₁ s₂ t₁ t₂ η : ℝ} (hs₁ : 1 / 2 ≤ s₁) (hs₁' : s₁ ≤ 3 / 2)
    (hs₂ : 1 / 2 ≤ s₂) (ht₁ : 1 / 2 ≤ t₁) (ht₂ : 1 / 2 ≤ t₂) (ht₂' : t₂ ≤ 3 / 2)
    (h₁ : |s₁ - t₁| ≤ η) (h₂ : |s₂ - t₂| ≤ η) :
    |Real.sqrt s₁ * Real.sqrt s₂ - Real.sqrt t₁ * Real.sqrt t₂| ≤ 3 * η := by
  rw [← Real.sqrt_mul (by linarith), ← Real.sqrt_mul (by linarith)]
  refine (transfer_sqrt_diff (by nlinarith) (by nlinarith)).trans ?_
  have e : s₁ * s₂ - t₁ * t₂ = s₁ * (s₂ - t₂) + t₂ * (s₁ - t₁) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < s₁), abs_of_pos (by linarith : 0 < t₂)]
  have hη : 0 ≤ η := (abs_nonneg _).trans h₁
  nlinarith [abs_nonneg (s₂ - t₂), abs_nonneg (s₁ - t₁)]

/-- The entries `β√s₁ g √s₂` of `C` differ by at most `(3/2)β|g − g'| + 3β|g'|η`. -/
private theorem transfer_C_diff {β s₁ s₂ t₁ t₂ η : ℝ} (hβ : 0 ≤ β) (hs₁ : 1 / 2 ≤ s₁)
    (hs₁' : s₁ ≤ 3 / 2) (hs₂ : 1 / 2 ≤ s₂) (hs₂' : s₂ ≤ 3 / 2) (ht₁ : 1 / 2 ≤ t₁)
    (ht₂ : 1 / 2 ≤ t₂) (ht₂' : t₂ ≤ 3 / 2) (h₁ : |s₁ - t₁| ≤ η) (h₂ : |s₂ - t₂| ≤ η)
    (g g' : ℂ) :
    ‖(β : ℂ) * (Real.sqrt s₁ : ℂ) * g * (Real.sqrt s₂ : ℂ) -
        (β : ℂ) * (Real.sqrt t₁ : ℂ) * g' * (Real.sqrt t₂ : ℂ)‖ ≤
      β * (3 / 2) * ‖g - g'‖ + β * ‖g'‖ * (3 * η) := by
  have hA : Real.sqrt s₁ * Real.sqrt s₂ ≤ 3 / 2 := by
    rw [← Real.sqrt_mul (by linarith)]
    rw [show (3 / 2 : ℝ) = Real.sqrt ((3 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hA0 : 0 ≤ Real.sqrt s₁ * Real.sqrt s₂ := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have e : (β : ℂ) * (Real.sqrt s₁ : ℂ) * g * (Real.sqrt s₂ : ℂ) -
      (β : ℂ) * (Real.sqrt t₁ : ℂ) * g' * (Real.sqrt t₂ : ℂ) =
      ((β * (Real.sqrt s₁ * Real.sqrt s₂) : ℝ) : ℂ) * (g - g') +
        ((β * (Real.sqrt s₁ * Real.sqrt s₂ - Real.sqrt t₁ * Real.sqrt t₂) : ℝ) : ℂ) * g' := by
    push_cast
    ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hβ hA0), abs_mul β, abs_of_nonneg hβ]
  have hd := transfer_sqrt_prod_diff hs₁ hs₁' hs₂ ht₁ ht₂ ht₂' h₁ h₂
  have hg := norm_nonneg (g - g')
  have hg' := norm_nonneg g'
  have h1 : β * (Real.sqrt s₁ * Real.sqrt s₂) * ‖g - g'‖ ≤ β * (3 / 2) * ‖g - g'‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA hβ) hg
  have h2 : β * |Real.sqrt s₁ * Real.sqrt s₂ - Real.sqrt t₁ * Real.sqrt t₂| * ‖g'‖ ≤
      β * ‖g'‖ * (3 * η) := by
    have := mul_le_mul_of_nonneg_left hd (mul_nonneg hβ hg')
    linarith
  linarith

/-- `|a⁴/s² − b⁴/t²| ≤ 16B³E + 48B⁴η` for `a, b ∈ [0, B]`, `|a − b| ≤ E`, `s, t ∈ [1/2, 3/2]`
and `|s − t| ≤ η`. -/
private theorem transfer_quartic_diff {a b s t B E η : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (haB : a ≤ B)
    (hbB : b ≤ B) (hab : |a - b| ≤ E) (hs : 1 / 2 ≤ s) (hs' : s ≤ 3 / 2) (ht : 1 / 2 ≤ t)
    (ht' : t ≤ 3 / 2) (hst : |s - t| ≤ η) :
    |a ^ 4 / s ^ 2 - b ^ 4 / t ^ 2| ≤ 16 * B ^ 3 * E + 48 * B ^ 4 * η := by
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  have hB : 0 ≤ B := ha.trans haB
  have e : a ^ 4 / s ^ 2 - b ^ 4 / t ^ 2 =
      (a - b) * ((a + b) * (a ^ 2 + b ^ 2)) / s ^ 2 +
        b ^ 4 * ((t - s) * (t + s)) / (s ^ 2 * t ^ 2) := by
    field_simp
    ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have hs2 : 1 / 4 ≤ s ^ 2 := by nlinarith
  have ht2 : 1 / 4 ≤ t ^ 2 := by nlinarith
  have hst2 : 1 / 16 ≤ s ^ 2 * t ^ 2 := by nlinarith
  rw [abs_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < s ^ 2),
    abs_of_pos (by positivity : (0 : ℝ) < s ^ 2 * t ^ 2), abs_mul, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ a + b),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ a ^ 2 + b ^ 2),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ b ^ 4), abs_of_pos (by linarith : (0 : ℝ) < t + s),
    abs_sub_comm t s]
  have hE : 0 ≤ E := (abs_nonneg _).trans hab
  have hη : 0 ≤ η := (abs_nonneg _).trans hst
  have hP : (a + b) * (a ^ 2 + b ^ 2) ≤ 4 * B ^ 3 := by
    have h1 : a + b ≤ 2 * B := by linarith
    have h2 : a ^ 2 + b ^ 2 ≤ 2 * B ^ 2 := by nlinarith
    nlinarith [mul_le_mul h1 h2 (by positivity) (by positivity)]
  have hb4 : b ^ 4 ≤ B ^ 4 := pow_le_pow_left₀ hb hbB 4
  have hT1 : |a - b| * ((a + b) * (a ^ 2 + b ^ 2)) / s ^ 2 ≤ 16 * B ^ 3 * E := by
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul hab hP (by positivity) hE
    have := mul_le_mul_of_nonneg_left hs2 (mul_nonneg (pow_nonneg hB 3) hE)
    nlinarith [pow_nonneg hB 3]
  have hT2 : b ^ 4 * (|s - t| * (t + s)) / (s ^ 2 * t ^ 2) ≤ 48 * B ^ 4 * η := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : |s - t| * (t + s) ≤ η * 3 := mul_le_mul hst (by linarith) (by linarith) hη
    have h2 : b ^ 4 * (|s - t| * (t + s)) ≤ B ^ 4 * (η * 3) :=
      mul_le_mul hb4 h1 (by positivity) (by positivity)
    have := mul_le_mul_of_nonneg_left hst2 (mul_nonneg (pow_nonneg hB 4) hη)
    nlinarith [pow_nonneg hB 4]
  linarith

/-- `t² ≤ (1 + 2η)² s²` when `|s − t| ≤ η`, `s ≥ 1/2` and `t ≥ 0`. -/
private theorem transfer_sq_ratio {s t η : ℝ} (hs : 1 / 2 ≤ s) (ht : 0 ≤ t) (hst : |s - t| ≤ η) :
    t ^ 2 ≤ (1 + 2 * η) ^ 2 * s ^ 2 := by
  have h1 : t ≤ s + η := by linarith [neg_abs_le (s - t)]
  have hη : 0 ≤ η := (abs_nonneg _).trans hst
  have h2 : t ≤ (1 + 2 * η) * s := by nlinarith
  rw [← mul_pow]
  exact pow_le_pow_left₀ ht h2 2

/-- `|Im u − Im u'| ≤ |u − u'|`. -/
private theorem transfer_im_diff (u u' : ℂ) : |u.im - u'.im| ≤ ‖u - u'‖ := by
  rw [← Complex.sub_im]
  exact Complex.abs_im_le_norm _

end TransferScalar

/-! ### The response data of a root -/

section TransferResp

variable {l : ℕ} [NeZero l]

/-- `‖C_xz‖ = β√y_x√y_z‖G_xz‖` for the response data `(K, β, G(ν), ν)`. -/
private theorem transfer_C_norm {K β : ℝ} (hβ : 0 ≤ β) (H : Matrix (Site l) (Site l) ℂ)
    (ν : Site l → ℂ) (x z : Site l) :
    ‖(resp K β H ν).C x z‖ =
      β * Real.sqrt (ν x).im * Real.sqrt (ν z).im * ‖green H β ν x z‖ := by
  have e : (resp K β H ν).C x z = (β : ℂ) * ((Real.sqrt (ν x).im : ℝ) : ℂ) *
      green H β ν x z * ((Real.sqrt (ν z).im : ℝ) : ℂ) := rfl
  rw [e, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hβ,
    abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
  ring

/-- `C` is symmetric at a root of a real symmetric `ℋ`. -/
private theorem transfer_C_symm {K β : ℝ} {H : Matrix (Site l) (Site l) ℂ} (hH : RealSym H)
    {ν : Site l → ℂ} (hν : IsPositiveRoot H 0 β ν) (x z : Site l) :
    (resp K β H ν).C z x = (resp K β H ν).C x z := by
  have hG : green H β ν z x = green H β ν x z := root_resolvent_symm hH.1 hH.2 hν.1 x z
  have e : ∀ a b, (resp K β H ν).C a b = (β : ℂ) * ((Real.sqrt (ν a).im : ℝ) : ℂ) *
      green H β ν a b * ((Real.sqrt (ν b).im : ℝ) : ℂ) := fun _ _ => rfl
  rw [e, e, hG]
  ring

/-- The term of `J_j` at `(x, z)`: `c_z ρ_xz^{2j} D_xz² = (d(x, z)√h)^{2j} βK‖G_xz‖⁴/y_x²`. -/
private theorem transfer_Jterm {K β : ℝ} (hK : 0 < K) (hβ : 0 < β) (H : Matrix (Site l) (Site l) ℂ)
    (ν : Site l → ℂ) (hy : ∀ a, 0 < (ν a).im) (x z : Site l) (j : ℕ) :
    (resp K β H ν).mass z * (resp K β H ν).rho x z ^ (2 * j) * (resp K β H ν).D x z ^ 2 =
      ((torusDist x z : ℝ) * Real.sqrt (β / K)) ^ (2 * j) *
        (β * K * ‖green H β ν x z‖ ^ 4 / (ν x).im ^ 2) := by
  have hCn : ‖(resp K β H ν).C x z‖ ^ 2 =
      β ^ 2 * (ν x).im * (ν z).im * ‖green H β ν x z‖ ^ 2 := by
    rw [transfer_C_norm hβ.le, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (hy x).le,
      Real.sq_sqrt (hy z).le]
  have hmass : ∀ a, (resp K β H ν).mass a = β / K * (ν a).im ^ 2 := fun _ => rfl
  have hrho : (resp K β H ν).rho x z = (torusDist x z : ℝ) * Real.sqrt (β / K) := rfl
  have hm : (resp K β H ν).m = K := rfl
  have hD : (resp K β H ν).D x z =
      β ^ 2 * (ν x).im * (ν z).im * ‖green H β ν x z‖ ^ 2 /
        (K * (β / K * (ν x).im ^ 2) * (β / K * (ν z).im ^ 2)) := by
    unfold RespData.D
    rw [hCn, hmass, hmass, hm]
  rw [hD, hmass, hrho]
  have hx := (hy x).ne'
  have hz := (hy z).ne'
  field_simp

end TransferResp

/-! ### The mixed norms -/

section TransferNorm

variable {l : ℕ} [NeZero l]

/-- `‖u‖_{4,c} = (Σ c⁻¹|u|⁴)^{1/4}`. -/
private theorem transfer_w4_eq (c : Site l → ℝ) (u : Site l → ℂ) :
    wNorm 4 c u = (∑ a, (c a)⁻¹ * ‖u a‖ ^ 4) ^ (1 / 4 : ℝ) := by
  unfold wNorm
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show (1 : ℝ) - 4 / 2 = -1 by norm_num, Real.rpow_neg_one,
    show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- `‖x‖_{4/3,c} = (Σ c^{1/3}|x|^{4/3})^{3/4}`. -/
private theorem transfer_w43_eq (c : Site l → ℝ) (x : Site l → ℂ) :
    wNorm (4 / 3) c x = (∑ a, c a ^ (1 / 3 : ℝ) * ‖x a‖ ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) := by
  unfold wNorm
  rw [show (1 : ℝ) / (4 / 3) = 3 / 4 by norm_num, show (1 : ℝ) - 4 / 3 / 2 = 1 / 3 by norm_num]

/-- `‖x‖_{4/3,c} ≥ 0` for `c > 0`. -/
private theorem transfer_w43_nonneg (c : Site l → ℝ) (hc : ∀ a, 0 < c a) (x : Site l → ℂ) :
    0 ≤ wNorm (4 / 3) c x := by
  rw [transfer_w43_eq]
  exact Real.rpow_nonneg (Finset.sum_nonneg fun a _ =>
    mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)) _

/-- `(A^{1/4} f)^4 = A f⁴` for `A, f ≥ 0`. -/
private theorem transfer_rpow4 {A f : ℝ} (hA : 0 ≤ A) (hf : 0 ≤ f) :
    (A ^ (1 / 4 : ℝ) * f) ^ (4 : ℝ) = A * f ^ 4 := by
  rw [Real.mul_rpow (Real.rpow_nonneg hA _) hf, ← Real.rpow_mul hA,
    show (1 / 4 : ℝ) * 4 = 1 by norm_num, Real.rpow_one,
    show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- `(S⁴)^{1/4} = S` for `S ≥ 0`. -/
private theorem transfer_root4 {S : ℝ} (hS : 0 ≤ S) : (S ^ 4) ^ (1 / 4 : ℝ) = S := by
  rw [show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
  exact Real.pow_rpow_inv_natCast hS (by norm_num)

/-- The triangle inequality for `‖·‖_{4,c}` under a pointwise bound `|u| ≤ f + g`. -/
private theorem transfer_mink (c : Site l → ℝ) (hc : ∀ a, 0 < c a) (u : Site l → ℂ)
    (f g : Site l → ℝ) (hf : ∀ a, 0 ≤ f a) (hg : ∀ a, 0 ≤ g a) (hu : ∀ a, ‖u a‖ ≤ f a + g a) :
    wNorm 4 c u ≤ (∑ a, (c a)⁻¹ * f a ^ 4) ^ (1 / 4 : ℝ) +
      (∑ a, (c a)⁻¹ * g a ^ 4) ^ (1 / 4 : ℝ) := by
  rw [transfer_w4_eq]
  set F : Site l → ℝ := fun a => (c a)⁻¹ ^ (1 / 4 : ℝ) * f a with hF
  set G : Site l → ℝ := fun a => (c a)⁻¹ ^ (1 / 4 : ℝ) * g a with hG
  have hci : ∀ a, 0 ≤ (c a)⁻¹ := fun a => (inv_pos.2 (hc a)).le
  have hF0 : ∀ a ∈ Finset.univ, 0 ≤ F a := fun a _ =>
    mul_nonneg (Real.rpow_nonneg (hci a) _) (hf a)
  have hG0 : ∀ a ∈ Finset.univ, 0 ≤ G a := fun a _ =>
    mul_nonneg (Real.rpow_nonneg (hci a) _) (hg a)
  have hM := Real.Lp_add_le_of_nonneg (p := 4) Finset.univ (by norm_num) hF0 hG0
  have eF : ∀ a, F a ^ (4 : ℝ) = (c a)⁻¹ * f a ^ 4 := fun a => transfer_rpow4 (hci a) (hf a)
  have eG : ∀ a, G a ^ (4 : ℝ) = (c a)⁻¹ * g a ^ 4 := fun a => transfer_rpow4 (hci a) (hg a)
  have eFG : ∀ a, (F a + G a) ^ (4 : ℝ) = (c a)⁻¹ * (f a + g a) ^ 4 := fun a => by
    rw [show F a + G a = (c a)⁻¹ ^ (1 / 4 : ℝ) * (f a + g a) by simp only [hF, hG]; ring]
    exact transfer_rpow4 (hci a) (add_nonneg (hf a) (hg a))
  simp only [eF, eG, eFG] at hM
  refine le_trans ?_ hM
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun a _ =>
    mul_nonneg (hci a) (by positivity)) (Finset.sum_le_sum fun a _ => ?_) (by norm_num)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hu a) 4) (hci a)

/-- `Σ aᵢ⁴ ≤ (Σ aᵢ)⁴` for `a ≥ 0`. -/
private theorem transfer_sum_pow4 {ι : Type*} (S : Finset ι) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∑ i ∈ S, a i ^ 4 ≤ (∑ i ∈ S, a i) ^ 4 := by
  have hS : 0 ≤ ∑ i ∈ S, a i := Finset.sum_nonneg fun i _ => ha i
  have h : ∀ i ∈ S, a i ^ 4 ≤ a i * (∑ j ∈ S, a j) ^ 3 := fun i hi => by
    have h1 : a i ≤ ∑ j ∈ S, a j := Finset.single_le_sum (fun j _ => ha j) hi
    have h2 : a i ^ 3 ≤ (∑ j ∈ S, a j) ^ 3 := pow_le_pow_left₀ (ha i) h1 3
    calc a i ^ 4 = a i * a i ^ 3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (ha i)
  calc ∑ i ∈ S, a i ^ 4 ≤ ∑ i ∈ S, a i * (∑ j ∈ S, a j) ^ 3 := Finset.sum_le_sum h
    _ = (∑ i ∈ S, a i) ^ 4 := by rw [← Finset.sum_mul]; ring

/-- `‖g‖_{4,c} ≤ κ ‖g‖₁` when `c⁻¹ ≤ κ⁴`. -/
private theorem transfer_l4_l1 (c : Site l → ℝ) (hc : ∀ a, 0 < c a) {κ : ℝ} (hκ : 0 ≤ κ)
    (hcκ : ∀ a, (c a)⁻¹ ≤ κ ^ 4) (g : Site l → ℝ) (hg : ∀ a, 0 ≤ g a) :
    (∑ a, (c a)⁻¹ * g a ^ 4) ^ (1 / 4 : ℝ) ≤ κ * ∑ a, g a := by
  have h1 : ∑ a, (c a)⁻¹ * g a ^ 4 ≤ ∑ a, (κ * g a) ^ 4 := Finset.sum_le_sum fun a _ => by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (hcκ a) (pow_nonneg (hg a) 4)
  have h2 := transfer_sum_pow4 Finset.univ (fun a => κ * g a) fun a => mul_nonneg hκ (hg a)
  have h3 : 0 ≤ ∑ a, κ * g a := Finset.sum_nonneg fun a _ => mul_nonneg hκ (hg a)
  calc (∑ a, (c a)⁻¹ * g a ^ 4) ^ (1 / 4 : ℝ) ≤ ((∑ a, κ * g a) ^ 4) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun a _ =>
          mul_nonneg (inv_pos.2 (hc a)).le (pow_nonneg (hg a) 4)) (h1.trans h2) (by norm_num)
    _ = κ * ∑ a, g a := by rw [transfer_root4 h3, Finset.mul_sum]

/-- `|x_a| ≤ κ ‖x‖_{4/3,c}` when `c⁻¹ ≤ κ⁴`. -/
private theorem transfer_entry_le (c : Site l → ℝ) (hc : ∀ a, 0 < c a) {κ : ℝ} (hκ : 0 < κ)
    (hcκ : ∀ a, (c a)⁻¹ ≤ κ ^ 4) (x : Site l → ℂ) (a : Site l) :
    ‖x a‖ ≤ κ * wNorm (4 / 3) c x := by
  rw [transfer_w43_eq]
  set S := ∑ b, c b ^ (1 / 3 : ℝ) * ‖x b‖ ^ (4 / 3 : ℝ) with hS
  have hterm : ∀ b, 0 ≤ c b ^ (1 / 3 : ℝ) * ‖x b‖ ^ (4 / 3 : ℝ) := fun b =>
    mul_nonneg (Real.rpow_nonneg (hc b).le _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hSa : c a ^ (1 / 3 : ℝ) * ‖x a‖ ^ (4 / 3 : ℝ) ≤ S :=
    Finset.single_le_sum (f := fun b => c b ^ (1 / 3 : ℝ) * ‖x b‖ ^ (4 / 3 : ℝ))
      (fun b _ => hterm b) (Finset.mem_univ a)
  have hκ4 : 0 < κ ^ 4 := by positivity
  have hca : (κ ^ 4)⁻¹ ≤ c a := by
    have := hcκ a
    rw [inv_le_comm₀ (hc a) hκ4] at this
    exact this
  have hk43 : κ ^ (4 / 3 : ℝ) = (κ ^ 4) ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hκ.le]
    norm_num
  set t := ‖x a‖ / κ with ht
  have ht0 : 0 ≤ t := div_nonneg (norm_nonneg _) hκ.le
  have htS : t ^ (4 / 3 : ℝ) ≤ S := by
    rw [ht, Real.div_rpow (norm_nonneg _) hκ.le, hk43]
    have h1 : ((κ ^ 4) ^ (1 / 3 : ℝ))⁻¹ ≤ c a ^ (1 / 3 : ℝ) := by
      rw [← Real.inv_rpow hκ4.le]
      exact Real.rpow_le_rpow (inv_nonneg.2 hκ4.le) hca (by norm_num)
    have h2 : ‖x a‖ ^ (4 / 3 : ℝ) / (κ ^ 4) ^ (1 / 3 : ℝ) ≤
        c a ^ (1 / 3 : ℝ) * ‖x a‖ ^ (4 / 3 : ℝ) := by
      rw [div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (norm_nonneg _) _)
    exact h2.trans hSa
  have htt : t = (t ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_mul ht0]
    norm_num
  have h3 : t ≤ S ^ (3 / 4 : ℝ) := by
    rw [htt]
    exact Real.rpow_le_rpow (Real.rpow_nonneg ht0 _) htS (by norm_num)
  rw [ht, div_le_iff₀ hκ] at h3
  linarith

/-- A mixed bound persists under a larger constant. -/
private theorem transfer_mix_mono {c : Site l → ℝ} (hc : ∀ a, 0 < c a)
    {A : Matrix (Site l) (Site l) ℂ} {t t' : ℝ} (h : MixLe c A t) (htt : t ≤ t') :
    MixLe c A t' := fun x =>
  (h x).trans (mul_le_mul_of_nonneg_right htt (transfer_w43_nonneg c hc x))

/-- A mixed bound of a matrix with a nonzero diagonal entry has a nonnegative constant. -/
private theorem transfer_mix_nonneg {c : Site l → ℝ} (hc : ∀ a, 0 < c a)
    {A : Matrix (Site l) (Site l) ℂ} {t : ℝ} (h : MixLe c A t) (j : Site l) (hj : A j j ≠ 0) :
    0 ≤ t := by
  set x : Site l → ℂ := fun b => if b = j then 1 else 0 with hx
  have hAx : (A *ᵥ x) j = A j j := by
    simp only [mulVec, dotProduct, hx, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  have hpos : 0 < wNorm 4 c (A *ᵥ x) := by
    rw [transfer_w4_eq]
    refine Real.rpow_pos_of_pos ?_ _
    have h1 : (c j)⁻¹ * ‖(A *ᵥ x) j‖ ^ 4 ≤ ∑ a, (c a)⁻¹ * ‖(A *ᵥ x) a‖ ^ 4 :=
      Finset.single_le_sum (f := fun a => (c a)⁻¹ * ‖(A *ᵥ x) a‖ ^ 4)
        (fun a _ => mul_nonneg (inv_pos.2 (hc a)).le (pow_nonneg (norm_nonneg _) 4))
        (Finset.mem_univ j)
    have h2 : 0 < (c j)⁻¹ * ‖(A *ᵥ x) j‖ ^ 4 := by
      rw [hAx]
      exact mul_pos (inv_pos.2 (hc j)) (pow_pos (norm_pos_iff.2 hj) 4)
    linarith
  have hw := transfer_w43_nonneg c hc x
  by_contra hneg
  have := h x
  nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_lt (not_le.1 hneg)) hw]

end TransferNorm

/-! ### Transfer of a mixed bound along a chart -/

section TransferMix

/-- A mixed bound `‖Aₚ‖ ≤ t` on the primary torus transfers to a host matrix `A` whose columns
live on `I`, whose entries on `N × I` are within `Δ` of those of `Aₚ` along `e`, and whose columns
have mass at most `T` off `N`; the masses agree up to the factor `1 + ε` (Section 17.2). -/
private theorem transfer_mix_core {L n : ℕ} [NeZero L] [NeZero n]
    (c : Site L → ℝ) (cp : Site n → ℝ) (hc : ∀ z, 0 < c z) (hcp : ∀ w, 0 < cp w)
    (A : Matrix (Site L) (Site L) ℂ) (Ap : Matrix (Site n) (Site n) ℂ)
    (I Nr : Finset (Site L)) (e : Site L → Site n)
    {κ ε Δ T t nI nN : ℝ} (hκ : 0 < κ) (hε : 0 ≤ ε) (ht : 0 ≤ t) (hΔ : 0 ≤ Δ) (hT : 0 ≤ T)
    (hcκ : ∀ z, (c z)⁻¹ ≤ κ ^ 4)
    (hA0 : ∀ z y, y ∉ I → A z y = 0)
    (hinjN : Set.InjOn e Nr) (hinjI : Set.InjOn e I)
    (hcN : ∀ z ∈ Nr, (c z)⁻¹ ≤ (1 + ε) * (cp (e z))⁻¹)
    (hcI : ∀ y ∈ I, cp (e y) ≤ (1 + ε) * c y)
    (hnear : ∀ z ∈ Nr, ∀ y ∈ I, ‖A z y - Ap (e z) (e y)‖ ≤ Δ)
    (hfar : ∀ y ∈ I, ∑ z ∈ Finset.univ.filter (fun z => z ∉ Nr), ‖A z y‖ ≤ T)
    (hnI : (I.card : ℝ) ≤ nI) (hnN : (Nr.card : ℝ) ≤ nN)
    (hmix : MixLe cp Ap t) :
    MixLe c A ((1 + ε) ^ 2 * t + κ ^ 2 * nI * (nN * Δ + T)) := by
  classical
  intro x
  set W := wNorm (4 / 3) c x with hW
  have hW0 : 0 ≤ W := transfer_w43_nonneg c hc x
  set x' : Site n → ℂ := fun w => ∑ y ∈ I, if e y = w then x y else 0 with hx'
  set u := A *ᵥ x with hu
  set up := Ap *ᵥ x' with hup
  -- the two outputs as sums over `I`
  have hu_eq : ∀ z, u z = ∑ y ∈ I, A z y * x y := fun z => by
    simp only [hu, mulVec, dotProduct]
    refine (Finset.sum_subset (Finset.subset_univ I) fun y _ hy => ?_).symm
    rw [hA0 z y hy, zero_mul]
  have hup_eq : ∀ z, up (e z) = ∑ y ∈ I, Ap (e z) (e y) * x y := fun z => by
    simp only [hup, hx', mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [mul_ite, mul_zero]
    rw [Finset.sum_ite_eq]
    simp
  have hx'e : ∀ y ∈ I, x' (e y) = x y := fun y hy => by
    simp only [hx']
    rw [Finset.sum_eq_single y]
    · simp
    · intro y' hy' hne
      rw [ite_eq_right]
      exact fun h => hne (hinjI hy' hy h)
    · intro h
      exact absurd hy h
  have hx'0 : ∀ w, w ∉ I.image e → x' w = 0 := fun w hw => by
    simp only [hx']
    refine Finset.sum_eq_zero fun y hy => ?_
    rw [ite_eq_right]
    exact fun h => hw (Finset.mem_image.2 ⟨y, hy, h⟩)
  -- `Σ_I |x| ≤ |I| κ ‖x‖_{4/3,c}`
  have hxI : ∑ y ∈ I, ‖x y‖ ≤ nI * (κ * W) := by
    calc ∑ y ∈ I, ‖x y‖ ≤ ∑ _y ∈ I, κ * W :=
          Finset.sum_le_sum fun y _ => transfer_entry_le c hc hκ hcκ x y
      _ = (I.card : ℝ) * (κ * W) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ nI * (κ * W) := mul_le_mul_of_nonneg_right hnI (mul_nonneg hκ.le hW0)
  -- the input norm on the primary torus
  have hx'W : wNorm (4 / 3) cp x' ≤ (1 + ε) * W := by
    rw [transfer_w43_eq, hW, transfer_w43_eq]
    set S := ∑ a, c a ^ (1 / 3 : ℝ) * ‖x a‖ ^ (4 / 3 : ℝ) with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun a _ =>
      mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)
    have h1 : ∑ w, cp w ^ (1 / 3 : ℝ) * ‖x' w‖ ^ (4 / 3 : ℝ) =
        ∑ y ∈ I, cp (e y) ^ (1 / 3 : ℝ) * ‖x y‖ ^ (4 / 3 : ℝ) := by
      rw [← Finset.sum_subset (Finset.subset_univ (I.image e)) fun w _ hw => by
        rw [hx'0 w hw, norm_zero, Real.zero_rpow (by norm_num), mul_zero]]
      rw [Finset.sum_image hinjI]
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [hx'e y hy]
    have h2 : ∑ y ∈ I, cp (e y) ^ (1 / 3 : ℝ) * ‖x y‖ ^ (4 / 3 : ℝ) ≤ (1 + ε) * S := by
      calc ∑ y ∈ I, cp (e y) ^ (1 / 3 : ℝ) * ‖x y‖ ^ (4 / 3 : ℝ)
          ≤ ∑ y ∈ I, (1 + ε) * (c y ^ (1 / 3 : ℝ) * ‖x y‖ ^ (4 / 3 : ℝ)) :=
            Finset.sum_le_sum fun y hy => by
              rw [← mul_assoc]
              refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _)
              calc cp (e y) ^ (1 / 3 : ℝ) ≤ ((1 + ε) * c y) ^ (1 / 3 : ℝ) :=
                    Real.rpow_le_rpow (hcp _).le (hcI y hy) (by norm_num)
                _ = (1 + ε) ^ (1 / 3 : ℝ) * c y ^ (1 / 3 : ℝ) :=
                    Real.mul_rpow (by linarith) (hc y).le
                _ ≤ (1 + ε) * c y ^ (1 / 3 : ℝ) :=
                    mul_le_mul_of_nonneg_right
                      (Real.rpow_le_self_of_one_le (by linarith) (by norm_num))
                      (Real.rpow_nonneg (hc y).le _)
        _ = (1 + ε) * ∑ y ∈ I, c y ^ (1 / 3 : ℝ) * ‖x y‖ ^ (4 / 3 : ℝ) := by
            rw [Finset.mul_sum]
        _ ≤ (1 + ε) * S := mul_le_mul_of_nonneg_left
            (Finset.sum_le_univ_sum_of_nonneg fun a =>
              mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _))
            (by linarith)
    rw [h1]
    calc (∑ y ∈ I, cp (e y) ^ (1 / 3 : ℝ) * ‖x y‖ ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ)
        ≤ ((1 + ε) * S) ^ (3 / 4 : ℝ) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun y _ =>
            mul_nonneg (Real.rpow_nonneg (hcp _).le _) (Real.rpow_nonneg (norm_nonneg _) _))
            h2 (by norm_num)
      _ = (1 + ε) ^ (3 / 4 : ℝ) * S ^ (3 / 4 : ℝ) := Real.mul_rpow (by linarith) hS0
      _ ≤ (1 + ε) * S ^ (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by linarith) (by norm_num))
            (Real.rpow_nonneg hS0 _)
  -- the pointwise splitting
  set f : Site L → ℝ := fun z => if z ∈ Nr then ‖up (e z)‖ else 0 with hf
  set g : Site L → ℝ := fun z => if z ∈ Nr then ‖u z - up (e z)‖ else ‖u z‖ with hg
  have hf0 : ∀ z, 0 ≤ f z := fun z => by simp only [hf]; split_ifs <;> positivity
  have hg0 : ∀ z, 0 ≤ g z := fun z => by simp only [hg]; split_ifs <;> positivity
  have hfg : ∀ z, ‖u z‖ ≤ f z + g z := fun z => by
    simp only [hf, hg]
    split_ifs
    · calc ‖u z‖ = ‖up (e z) + (u z - up (e z))‖ := by rw [add_sub_cancel]
        _ ≤ _ := norm_add_le _ _
    · rw [zero_add]
  have hmain := transfer_mink c hc u f g hf0 hg0 hfg
  -- the near part
  have hfpart : (∑ z, (c z)⁻¹ * f z ^ 4) ^ (1 / 4 : ℝ) ≤ (1 + ε) * (t * ((1 + ε) * W)) := by
    have h1 : ∑ z, (c z)⁻¹ * f z ^ 4 ≤ (1 + ε) * ∑ w, (cp w)⁻¹ * ‖up w‖ ^ 4 := by
      have e1 : ∑ z, (c z)⁻¹ * f z ^ 4 = ∑ z ∈ Nr, (c z)⁻¹ * ‖up (e z)‖ ^ 4 := by
        rw [← Finset.sum_subset (Finset.subset_univ Nr) fun z _ hz => by
          simp only [hf, ite_eq_right hz]; ring]
        refine Finset.sum_congr rfl fun z hz => ?_
        simp only [hf, ite_eq_left hz]
      rw [e1]
      calc ∑ z ∈ Nr, (c z)⁻¹ * ‖up (e z)‖ ^ 4
          ≤ ∑ z ∈ Nr, (1 + ε) * ((cp (e z))⁻¹ * ‖up (e z)‖ ^ 4) :=
            Finset.sum_le_sum fun z hz => by
              rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_right (hcN z hz) (pow_nonneg (norm_nonneg _) 4)
        _ = (1 + ε) * ∑ w ∈ Nr.image e, (cp w)⁻¹ * ‖up w‖ ^ 4 := by
            rw [Finset.sum_image hinjN, Finset.mul_sum]
        _ ≤ (1 + ε) * ∑ w, (cp w)⁻¹ * ‖up w‖ ^ 4 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg fun w =>
              mul_nonneg (inv_pos.2 (hcp w)).le (pow_nonneg (norm_nonneg _) 4)) (by linarith)
    have hS0 : 0 ≤ ∑ w, (cp w)⁻¹ * ‖up w‖ ^ 4 := Finset.sum_nonneg fun w _ =>
      mul_nonneg (inv_pos.2 (hcp w)).le (pow_nonneg (norm_nonneg _) 4)
    calc (∑ z, (c z)⁻¹ * f z ^ 4) ^ (1 / 4 : ℝ)
        ≤ ((1 + ε) * ∑ w, (cp w)⁻¹ * ‖up w‖ ^ 4) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun z _ =>
            mul_nonneg (inv_pos.2 (hc z)).le (pow_nonneg (hf0 z) 4)) h1 (by norm_num)
      _ = (1 + ε) ^ (1 / 4 : ℝ) * wNorm 4 cp up := by
          rw [Real.mul_rpow (by linarith) hS0, transfer_w4_eq]
      _ ≤ (1 + ε) * wNorm 4 cp up := by
          refine mul_le_mul_of_nonneg_right
            (Real.rpow_le_self_of_one_le (by linarith) (by norm_num)) ?_
          rw [transfer_w4_eq]
          exact Real.rpow_nonneg hS0 _
      _ ≤ (1 + ε) * (t * ((1 + ε) * W)) :=
          mul_le_mul_of_nonneg_left ((hmix x').trans (mul_le_mul_of_nonneg_left hx'W ht))
            (by linarith)
  -- the error part
  have hgsum : ∑ z, g z ≤ (nN * Δ + T) * ∑ y ∈ I, ‖x y‖ := by
    have hsplit : ∑ z, g z = (∑ z ∈ Nr, ‖u z - up (e z)‖) +
        ∑ z ∈ Finset.univ.filter (fun z => z ∉ Nr), ‖u z‖ := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z => z ∈ Nr)]
      congr 1
      · rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
        exact Finset.sum_congr rfl fun z hz => by simp only [hg, ite_eq_left hz]
      · exact Finset.sum_congr rfl fun z hz => by
          simp only [hg, ite_eq_right (Finset.mem_filter.1 hz).2]
    have hXI : 0 ≤ ∑ y ∈ I, ‖x y‖ := Finset.sum_nonneg fun y _ => norm_nonneg _
    have hnear' : ∀ z ∈ Nr, ‖u z - up (e z)‖ ≤ Δ * ∑ y ∈ I, ‖x y‖ := fun z hz => by
      rw [hu_eq, hup_eq, ← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y hy => ?_
      rw [← sub_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right (hnear z hz y hy) (norm_nonneg _)
    have hfar' : ∑ z ∈ Finset.univ.filter (fun z => z ∉ Nr), ‖u z‖ ≤ T * ∑ y ∈ I, ‖x y‖ := by
      calc ∑ z ∈ Finset.univ.filter (fun z => z ∉ Nr), ‖u z‖
          ≤ ∑ z ∈ Finset.univ.filter (fun z => z ∉ Nr), ∑ y ∈ I, ‖A z y‖ * ‖x y‖ :=
            Finset.sum_le_sum fun z _ => by
              rw [hu_eq]
              refine (norm_sum_le _ _).trans (le_of_eq ?_)
              exact Finset.sum_congr rfl fun y _ => norm_mul _ _
        _ = ∑ y ∈ I, (∑ z ∈ Finset.univ.filter (fun z => z ∉ Nr), ‖A z y‖) * ‖x y‖ := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun y _ => by rw [Finset.sum_mul]
        _ ≤ ∑ y ∈ I, T * ‖x y‖ :=
            Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_right (hfar y hy) (norm_nonneg _)
        _ = T * ∑ y ∈ I, ‖x y‖ := by rw [Finset.mul_sum]
    rw [hsplit]
    have h1 : ∑ z ∈ Nr, ‖u z - up (e z)‖ ≤ nN * Δ * ∑ y ∈ I, ‖x y‖ := by
      calc ∑ z ∈ Nr, ‖u z - up (e z)‖ ≤ ∑ _z ∈ Nr, Δ * ∑ y ∈ I, ‖x y‖ :=
            Finset.sum_le_sum hnear'
        _ = (Nr.card : ℝ) * (Δ * ∑ y ∈ I, ‖x y‖) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ nN * (Δ * ∑ y ∈ I, ‖x y‖) :=
            mul_le_mul_of_nonneg_right hnN (mul_nonneg hΔ hXI)
        _ = nN * Δ * ∑ y ∈ I, ‖x y‖ := by ring
    nlinarith
  have hgpart : (∑ z, (c z)⁻¹ * g z ^ 4) ^ (1 / 4 : ℝ) ≤ κ * ((nN * Δ + T) * (nI * (κ * W))) := by
    refine (transfer_l4_l1 c hc hκ.le hcκ g hg0).trans (mul_le_mul_of_nonneg_left ?_ hκ.le)
    refine hgsum.trans (mul_le_mul_of_nonneg_left hxI ?_)
    exact add_nonneg (mul_nonneg ((Nat.cast_nonneg _).trans hnN) hΔ) hT
  calc wNorm 4 c u ≤ _ := hmain
    _ ≤ (1 + ε) * (t * ((1 + ε) * W)) + κ * ((nN * Δ + T) * (nI * (κ * W))) :=
        add_le_add hfpart hgpart
    _ = ((1 + ε) ^ 2 * t + κ ^ 2 * nI * (nN * Δ + T)) * W := by ring

end TransferMix

/-! ### The moments on the host -/

section TransferJ

/-- The transfer of `J_b` (Section 17.2): rows of the host are truncated at `ρ ≤ N_tile`; on the
truncated row the terms are those of the primary square of the tile of the center up to the
comparison of the Green functions and of the fields, and the tail is bounded by `Tb`. -/
private theorem transfer_J {L k n : ℕ} [NeZero L] [NeZero n] (hk4 : 4 ≤ k) (hkL : k ≤ L)
    (hn : n = 6 * tileLen L k) {K β B Eb η Tb Cb : ℝ} (hK : 0 < K) (hβ : 0 < β) (hh : β / K ≤ 1)
    {H : Matrix (Site L) (Site L) ℂ} {ν : Site L → ℂ}
    {Hp : Fin k × Fin k → Matrix (Site n) (Site n) ℂ} {νp : Fin k × Fin k → Site n → ℂ}
    (hy : ∀ x, 1 / 2 ≤ (ν x).im ∧ (ν x).im ≤ 3 / 2)
    (hyp : ∀ a w, 1 / 2 ≤ (νp a w).im ∧ (νp a w).im ≤ 3 / 2)
    (hGb : ∀ x z, ‖green H β ν x z‖ ≤ B)
    (hGpb : ∀ a w w', ‖green (Hp a) β (νp a) w w'‖ ≤ B)
    (hloc : ∀ (a : Fin k × Fin k) (x : Site L),
      NearTile L k (a.1.val, a.2.val) (tileLen L k / 3) x →
        ‖ν x - νp a (primEmb L k n (a.1.val, a.2.val) x)‖ ≤ η)
    (hcmp : ∀ (a : Fin k × Fin k) (y z : Site L), NearTile L k (a.1.val, a.2.val) 0 y →
      inWindow L k (a.1.val, a.2.val) z →
        ‖green H β ν y z - green (Hp a) β (νp a) (primEmb L k n (a.1.val, a.2.val) y)
          (primEmb L k n (a.1.val, a.2.val) z)‖ ≤ Eb)
    (b ρ : ℕ) (hρ : ρ ≤ tileLen L k)
    (htail : ∀ y, ∑ z ∈ Finset.univ.filter (fun z => ρ < torusDist y z),
      (1 + (torusDist y z : ℝ)) ^ (2 * b) * ‖green H β ν y z‖ ≤ Tb)
    (hJp : ∀ a, (resp K β (Hp a) (νp a)).J b ≤ Cb)
    (hnum : (2 * (ρ : ℝ) + 1) ^ 2 * ((1 + (ρ : ℝ)) ^ (2 * b) *
      (β * K * (16 * B ^ 3 * Eb + 48 * B ^ 4 * η))) + 4 * β * K * B ^ 3 * Tb ≤ 1) :
    (resp K β H ν).J b ≤ Cb + 1 := by
  classical
  have hy0 : ∀ x, 0 < (ν x).im := fun x => by linarith [(hy x).1]
  have hyp0 : ∀ a w, 0 < (νp a w).im := fun a w => by linarith [(hyp a w).1]
  have hB : 0 ≤ B := (norm_nonneg _).trans (hGb 0 0)
  have hsh : Real.sqrt (β / K) ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hh
  have hsh0 : 0 ≤ Real.sqrt (β / K) := Real.sqrt_nonneg _
  have hk1 : 1 ≤ k := by omega
  have hβK : 0 ≤ β * K := (mul_pos hβ hK).le
  unfold RespData.J
  refine ciSup_le fun x => ?_
  set a : Fin k × Fin k := (⟨tileOf L k x.1, (tileOf_spec hk1 x.1).1⟩,
    ⟨tileOf L k x.2, (tileOf_spec hk1 x.2).1⟩) with ha
  set e := primEmb L k n (a.1.val, a.2.val) with he
  have hx0 : NearTile L k (a.1.val, a.2.val) 0 x := transfer_near_self x
  have hwin : ∀ z, torusDist x z ≤ ρ → inWindow L k (a.1.val, a.2.val) z := fun z hz =>
    window_depth hk4 hx0 (by omega) z hz
  have hball := primEmb_ball hk4 hkL hn (a.1.val, a.2.val) x ρ hwin
  have hinj : Set.InjOn e {z | inWindow L k (a.1.val, a.2.val) z} := primEmb_injOn hk4 hkL hn _
  have hηx : ‖ν x - νp a (e x)‖ ≤ η := hloc a x (transfer_near_mono hx0 (Nat.zero_le _))
  have hx00 : torusDist x x ≤ ρ := by simp [torusDist, cyclicDist]
  have hEb0 : 0 ≤ Eb := (norm_nonneg _).trans (hcmp a x x hx0 (hwin x hx00))
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hηx
  have hErr0 : 0 ≤ β * K * (16 * B ^ 3 * Eb + 48 * B ^ 4 * η) := by positivity
  set g : Site L → ℝ := fun z => β * K * ‖green H β ν x z‖ ^ 4 / (ν x).im ^ 2 with hg
  set g' : Site n → ℝ := fun w =>
    β * K * ‖green (Hp a) β (νp a) (e x) w‖ ^ 4 / (νp a (e x)).im ^ 2 with hg'
  set T : Site L → ℝ := fun z => ((torusDist x z : ℝ) * Real.sqrt (β / K)) ^ (2 * b) * g z
    with hT
  set T' : Site n → ℝ := fun w => ((torusDist (e x) w : ℝ) * Real.sqrt (β / K)) ^ (2 * b) * g' w
    with hT'
  have hT'0 : ∀ w, 0 ≤ T' w := fun w => mul_nonneg
    (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) hsh0) _)
    (div_nonneg (mul_nonneg hβK (pow_nonneg (norm_nonneg _) 4)) (sq_nonneg _))
  have hsum : ∀ z ∈ (Finset.univ : Finset (Site L)),
      (resp K β H ν).mass z * (resp K β H ν).rho x z ^ (2 * b) * (resp K β H ν).D x z ^ 2 =
        T z := fun z _ => transfer_Jterm hK hβ H ν hy0 x z b
  rw [Finset.sum_congr rfl hsum]
  have hprim : ∑ w, T' w ≤ Cb := by
    have h1 := hJp a
    unfold RespData.J at h1
    refine le_trans ?_ h1
    have h2 : ∑ w, T' w = ∑ w, (resp K β (Hp a) (νp a)).mass w *
        (resp K β (Hp a) (νp a)).rho (e x) w ^ (2 * b) * (resp K β (Hp a) (νp a)).D (e x) w ^ 2 :=
      (Finset.sum_congr rfl fun w _ => transfer_Jterm hK hβ (Hp a) (νp a) (hyp0 a) (e x) w b).symm
    rw [h2]
    exact le_ciSup (f := fun c => ∑ w, (resp K β (Hp a) (νp a)).mass w *
        (resp K β (Hp a) (νp a)).rho c w ^ (2 * b) * (resp K β (Hp a) (νp a)).D c w ^ 2)
      (Set.finite_range _).bddAbove (e x)
  -- the truncated row
  set Bl := Finset.univ.filter (fun z : Site L => torusDist x z ≤ ρ) with hBl
  have hΔ : ∀ z ∈ Bl, T z ≤ T' (e z) +
      (1 + (ρ : ℝ)) ^ (2 * b) * (β * K * (16 * B ^ 3 * Eb + 48 * B ^ 4 * η)) := by
    intro z hz
    have hzρ : torusDist x z ≤ ρ := (Finset.mem_filter.1 hz).2
    have hd : torusDist (e x) (e z) = torusDist x z := hball.1 z hzρ
    have hG := hcmp a x z hx0 (hwin z hzρ)
    have hq := transfer_quartic_diff (norm_nonneg (green H β ν x z))
      (norm_nonneg (green (Hp a) β (νp a) (e x) (e z))) (hGb x z) (hGpb a _ _)
      ((abs_norm_sub_norm_le _ _).trans hG) (hy x).1 (hy x).2 (hyp a (e x)).1 (hyp a (e x)).2
      ((transfer_im_diff _ _).trans hηx)
    have hw0 : 0 ≤ ((torusDist x z : ℝ) * Real.sqrt (β / K)) ^ (2 * b) :=
      pow_nonneg (mul_nonneg (Nat.cast_nonneg _) hsh0) _
    have hw1 : ((torusDist x z : ℝ) * Real.sqrt (β / K)) ^ (2 * b) ≤ (1 + (ρ : ℝ)) ^ (2 * b) := by
      refine pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hsh0) ?_ _
      have : (torusDist x z : ℝ) ≤ ρ := by exact_mod_cast hzρ
      nlinarith
    have hdiff : g z - g' (e z) = β * K * (‖green H β ν x z‖ ^ 4 / (ν x).im ^ 2 -
        ‖green (Hp a) β (νp a) (e x) (e z)‖ ^ 4 / (νp a (e x)).im ^ 2) := by
      simp only [hg, hg']
      ring
    have hgd : g z - g' (e z) ≤ β * K * (16 * B ^ 3 * Eb + 48 * B ^ 4 * η) := by
      rw [hdiff]
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hq) hβK
    have hT'z : T' (e z) = ((torusDist x z : ℝ) * Real.sqrt (β / K)) ^ (2 * b) * g' (e z) := by
      simp only [hT', hd]
    calc T z = T' (e z) + ((torusDist x z : ℝ) * Real.sqrt (β / K)) ^ (2 * b) *
          (g z - g' (e z)) := by rw [hT'z]; simp only [hT]; ring
      _ ≤ T' (e z) + (1 + (ρ : ℝ)) ^ (2 * b) * (β * K * (16 * B ^ 3 * Eb + 48 * B ^ 4 * η)) := by
          exact add_le_add_right ((mul_le_mul_of_nonneg_left hgd hw0).trans
            (mul_le_mul_of_nonneg_right hw1 hErr0)) _
  have hnear : ∑ z ∈ Bl, T z ≤ (∑ w, T' w) + (2 * (ρ : ℝ) + 1) ^ 2 *
      ((1 + (ρ : ℝ)) ^ (2 * b) * (β * K * (16 * B ^ 3 * Eb + 48 * B ^ 4 * η))) := by
    have hinjB : Set.InjOn e Bl := fun z hz z' hz' h =>
      hinj (hwin z (Finset.mem_filter.1 hz).2) (hwin z' (Finset.mem_filter.1 hz').2) h
    have hcard : (Bl.card : ℝ) ≤ (2 * (ρ : ℝ) + 1) ^ 2 :=
      transfer_card_le Bl x ρ fun z hz => (Finset.mem_filter.1 hz).2
    have hE0 : 0 ≤ (1 + (ρ : ℝ)) ^ (2 * b) * (β * K * (16 * B ^ 3 * Eb + 48 * B ^ 4 * η)) :=
      by positivity
    calc ∑ z ∈ Bl, T z ≤ ∑ z ∈ Bl, (T' (e z) +
          (1 + (ρ : ℝ)) ^ (2 * b) * (β * K * (16 * B ^ 3 * Eb + 48 * B ^ 4 * η))) :=
          Finset.sum_le_sum hΔ
      _ = (∑ w ∈ Bl.image e, T' w) + (Bl.card : ℝ) *
          ((1 + (ρ : ℝ)) ^ (2 * b) * (β * K * (16 * B ^ 3 * Eb + 48 * B ^ 4 * η))) := by
          rw [Finset.sum_add_distrib, Finset.sum_image hinjB, Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := add_le_add (Finset.sum_le_univ_sum_of_nonneg hT'0)
          (mul_le_mul_of_nonneg_right hcard hE0)
  -- the tail
  have hfar : ∑ z ∈ Finset.univ.filter (fun z => ¬ torusDist x z ≤ ρ), T z ≤
      4 * β * K * B ^ 3 * Tb := by
    have hfilt : Finset.univ.filter (fun z : Site L => ¬ torusDist x z ≤ ρ) =
        Finset.univ.filter (fun z => ρ < torusDist x z) :=
      Finset.filter_congr fun z _ => not_le
    rw [hfilt]
    calc ∑ z ∈ Finset.univ.filter (fun z => ρ < torusDist x z), T z
        ≤ ∑ z ∈ Finset.univ.filter (fun z => ρ < torusDist x z),
            4 * β * K * B ^ 3 * ((1 + (torusDist x z : ℝ)) ^ (2 * b) * ‖green H β ν x z‖) :=
          Finset.sum_le_sum fun z _ => by
            have hw : ((torusDist x z : ℝ) * Real.sqrt (β / K)) ^ (2 * b) ≤
                (1 + (torusDist x z : ℝ)) ^ (2 * b) := by
              refine pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hsh0) ?_ _
              have := Nat.cast_nonneg (α := ℝ) (torusDist x z)
              nlinarith
            have hgz : g z ≤ 4 * β * K * B ^ 3 * ‖green H β ν x z‖ := by
              simp only [hg]
              have hG := hGb x z
              have hG0 := norm_nonneg (green H β ν x z)
              have hyx := hy x
              rw [div_le_iff₀ (by nlinarith)]
              have h3 : ‖green H β ν x z‖ ^ 3 ≤ B ^ 3 := pow_le_pow_left₀ hG0 hG 3
              have h4 : ‖green H β ν x z‖ ^ 4 ≤ B ^ 3 * ‖green H β ν x z‖ := by
                calc ‖green H β ν x z‖ ^ 4 = ‖green H β ν x z‖ ^ 3 * ‖green H β ν x z‖ := by ring
                  _ ≤ _ := mul_le_mul_of_nonneg_right h3 hG0
              have h5 : 1 / 4 ≤ (ν x).im ^ 2 := by nlinarith
              have h6 : 0 ≤ β * K * (B ^ 3 * ‖green H β ν x z‖) :=
                mul_nonneg hβK (mul_nonneg (pow_nonneg hB 3) hG0)
              nlinarith [mul_le_mul_of_nonneg_left h4 hβK, mul_le_mul_of_nonneg_left h5 h6]
            calc T z = ((torusDist x z : ℝ) * Real.sqrt (β / K)) ^ (2 * b) * g z := rfl
              _ ≤ (1 + (torusDist x z : ℝ)) ^ (2 * b) * (4 * β * K * B ^ 3 * ‖green H β ν x z‖) :=
                  mul_le_mul hw hgz (div_nonneg (mul_nonneg hβK (pow_nonneg (norm_nonneg _) 4))
                    (sq_nonneg _)) (by positivity)
              _ = _ := by ring
      _ = 4 * β * K * B ^ 3 * ∑ z ∈ Finset.univ.filter (fun z => ρ < torusDist x z),
            (1 + (torusDist x z : ℝ)) ^ (2 * b) * ‖green H β ν x z‖ := by rw [Finset.mul_sum]
      _ ≤ 4 * β * K * B ^ 3 * Tb :=
          mul_le_mul_of_nonneg_left (htail x) (by positivity)
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z => torusDist x z ≤ ρ)]
  linarith

end TransferJ

/-! ### The weighted mixed bounds on the host -/

section TransferW

variable {l : ℕ} [NeZero l]

/-- The entries of `diag((1 + ρ_{·S})^v) S₀ 1_S`. -/
private theorem transfer_weighted_apply (d : RespData l) (v : ℕ) (S : Finset (Site l))
    (S₀ : Matrix (Site l) (Site l) ℂ) (z y : Site l) :
    weighted d v S S₀ z y =
      (((1 + setDist S z * Real.sqrt d.h) ^ v : ℝ) : ℂ) * S₀ z y * (if y ∈ S then 1 else 0) := by
  unfold weighted
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- The orientation `C` or `C*` of the response data. -/
private theorem transfer_orient_norm {K β : ℝ} {H : Matrix (Site l) (Site l) ℂ} (hH : RealSym H)
    {ν : Site l → ℂ} (hν : IsPositiveRoot H 0 β ν) (o : Bool) (z y : Site l) :
    ‖(if o then (resp K β H ν).Cᴴ else (resp K β H ν).C) z y‖ = ‖(resp K β H ν).C y z‖ := by
  cases o
  · simp only [Bool.false_eq_true, ite_false]
    rw [transfer_C_symm hH hν]
  · simp only [ite_true, conjTranspose_apply, norm_star]

/-- Differences of entries in either orientation. -/
private theorem transfer_orient_diff {n : ℕ} [NeZero n] {K β : ℝ}
    {H : Matrix (Site l) (Site l) ℂ} (hH : RealSym H) {ν : Site l → ℂ}
    (hν : IsPositiveRoot H 0 β ν) {Hp : Matrix (Site n) (Site n) ℂ} (hHp : RealSym Hp)
    {νp : Site n → ℂ} (hνp : IsPositiveRoot Hp 0 β νp) (o : Bool) (z y : Site l) (z' y' : Site n) :
    ‖(if o then (resp K β H ν).Cᴴ else (resp K β H ν).C) z y -
        (if o then (resp K β Hp νp).Cᴴ else (resp K β Hp νp).C) z' y'‖ =
      ‖(resp K β H ν).C y z - (resp K β Hp νp).C y' z'‖ := by
  cases o
  · simp only [Bool.false_eq_true, ite_false]
    rw [transfer_C_symm hH hν, transfer_C_symm hHp hνp]
  · simp only [ite_true, conjTranspose_apply, ← star_sub, norm_star]

/-- The diagonal entries of `C` and `C*` at a positive root do not vanish. -/
private theorem transfer_orient_diag {K β : ℝ} (hβ : 0 < β) {H : Matrix (Site l) (Site l) ℂ}
    {ν : Site l → ℂ} (hν : IsPositiveRoot H 0 β ν) (o : Bool) (j : Site l) :
    (if o then (resp K β H ν).Cᴴ else (resp K β H ν).C) j j ≠ 0 := by
  have hG : green H β ν j j = ν j := (hν.2.1 j).symm
  have hC : (resp K β H ν).C j j ≠ 0 := by
    intro h0
    have h1 := congrArg norm h0
    rw [transfer_C_norm hβ.le, norm_zero, hG] at h1
    have hy := hν.2.2 j
    have h2 : 0 < Real.sqrt (ν j).im := Real.sqrt_pos.2 hy
    have h3 : 0 < ‖ν j‖ := norm_pos_iff.2 fun h => by rw [h] at hy; simp at hy
    have : 0 < β * Real.sqrt (ν j).im * Real.sqrt (ν j).im * ‖ν j‖ := by positivity
    linarith
  cases o
  · simpa using hC
  · simpa [conjTranspose_apply] using hC

end TransferW

set_option maxHeartbeats 1000000 in
-- one proof term compares all entries of a rectangle in a single context
/-- The transfer of the weighted mixed bound for one rectangle and one orientation
(Section 17.2): near outputs are compared on the window of the tile of the corner of the
rectangle, far outputs are bounded by the tail `Tv` of the Green function. -/
private theorem transfer_W {L k n : ℕ} [NeZero L] [NeZero n] (hk4 : 4 ≤ k) (hkL : k ≤ L)
    (hn : n = 6 * tileLen L k) {K β B Eb η Tv Cv κ : ℝ} (hK : 0 < K) (hβ : 0 < β) (hβ4 : β ≤ 4)
    (hh : β / K ≤ 1) (hκ : 0 < κ) (hκh : 4 * (β / K)⁻¹ ≤ κ ^ 4)
    {H : Matrix (Site L) (Site L) ℂ} {ν : Site L → ℂ}
    {Hp : Fin k × Fin k → Matrix (Site n) (Site n) ℂ} {νp : Fin k × Fin k → Site n → ℂ}
    (hH : RealSym H) (hν : IsPositiveRoot H 0 β ν) (hHp : ∀ a, RealSym (Hp a))
    (hνp : ∀ a, IsPositiveRoot (Hp a) 0 β (νp a))
    (hy : ∀ x, 1 / 2 ≤ (ν x).im ∧ (ν x).im ≤ 3 / 2)
    (hyp : ∀ a w, 1 / 2 ≤ (νp a w).im ∧ (νp a w).im ≤ 3 / 2)
    (hGpb : ∀ a w w', ‖green (Hp a) β (νp a) w w'‖ ≤ B) (hβB : β * B ≤ 4)
    (hloc : ∀ (a : Fin k × Fin k) (x : Site L),
      NearTile L k (a.1.val, a.2.val) (tileLen L k / 3) x →
        ‖ν x - νp a (primEmb L k n (a.1.val, a.2.val) x)‖ ≤ η)
    (Q ρ : ℕ) (hQρ : 3 * Q + ρ ≤ tileLen L k / 3)
    (hcmp : ∀ (a : Fin k × Fin k) (y z : Site L), NearTile L k (a.1.val, a.2.val) Q y →
      inWindow L k (a.1.val, a.2.val) z →
        ‖green H β ν y z - green (Hp a) β (νp a) (primEmb L k n (a.1.val, a.2.val) y)
          (primEmb L k n (a.1.val, a.2.val) z)‖ ≤ Eb)
    (v : ℕ)
    (htail : ∀ y, ∑ z ∈ Finset.univ.filter (fun z => ρ < torusDist y z),
      (1 + (torusDist y z : ℝ)) ^ v * ‖green H β ν y z‖ ≤ Tv)
    (hprim : ∀ (a : Fin k × Fin k) (s : Site n) (w₁ w₂ : ℕ), 1 ≤ w₁ → 1 ≤ w₂ →
      (w₁ : ℝ) * Real.sqrt (resp K β (Hp a) (νp a)).h ≤ 1 →
      (w₂ : ℝ) * Real.sqrt (resp K β (Hp a) (νp a)).h ≤ 1 →
      MixLe (resp K β (Hp a) (νp a)).mass
          (weighted (resp K β (Hp a) (νp a)) v (rect s w₁ w₂) (resp K β (Hp a) (νp a)).C) Cv ∧
        MixLe (resp K β (Hp a) (νp a)).mass
          (weighted (resp K β (Hp a) (νp a)) v (rect s w₁ w₂) (resp K β (Hp a) (νp a)).Cᴴ) Cv)
    (s : Site L) (w₁ w₂ : ℕ) (hw₁ : 1 ≤ w₁) (hw₂ : 1 ≤ w₂) (hw₁Q : w₁ ≤ Q) (hw₂Q : w₂ ≤ Q)
    (hs₁ : (w₁ : ℝ) * Real.sqrt (resp K β H ν).h ≤ 1)
    (hs₂ : (w₂ : ℝ) * Real.sqrt (resp K β H ν).h ≤ 1) (o : Bool)
    (hnum : (1 + 2 * η) ^ 4 * Cv + κ ^ 2 * (2 * (Q : ℝ) + 1) ^ 2 *
      ((2 * ((Q : ℝ) + ρ) + 1) ^ 2 * ((1 + (ρ : ℝ)) ^ v * (6 * Eb + 12 * η)) + 6 * Tv) ≤ Cv + 1) :
    MixLe (resp K β H ν).mass
      (weighted (resp K β H ν) v (rect s w₁ w₂)
        (if o then (resp K β H ν).Cᴴ else (resp K β H ν).C)) (Cv + 1) := by
  classical
  have hk1 : 1 ≤ k := by omega
  have hN3 : tileLen L k / 3 ≤ tileLen L k := Nat.div_le_self _ _
  have hy0 : ∀ x, 0 < (ν x).im := fun x => by linarith [(hy x).1]
  have hyp0 : ∀ a w, 0 < (νp a w).im := fun a w => by linarith [(hyp a w).1]
  have hhpos : 0 < β / K := div_pos hβ hK
  have hhd : (resp K β H ν).h = β / K := rfl
  have hsh : Real.sqrt (β / K) ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hh
  have hsh0 : 0 ≤ Real.sqrt (β / K) := Real.sqrt_nonneg _
  -- the tile of the corner
  set a : Fin k × Fin k := (⟨tileOf L k s.1, (tileOf_spec hk1 s.1).1⟩,
    ⟨tileOf L k s.2, (tileOf_spec hk1 s.2).1⟩) with ha
  set a₀ : ℕ × ℕ := (a.1.val, a.2.val) with ha₀
  set e := primEmb L k n a₀ with he
  have hs0 : NearTile L k a₀ 0 s := transfer_near_self s
  have hinj : Set.InjOn e {z | inWindow L k a₀ z} := primEmb_injOn hk4 hkL hn _
  set I := rect s w₁ w₂ with hI
  have hIne : s ∈ I := by
    simp only [hI, rect, Finset.mem_filter, Finset.mem_univ, true_and, sub_self, ZMod.val_zero]
    omega
  have hId : ∀ y ∈ I, torusDist s y ≤ Q := fun y hy' => transfer_rect_dist hy' hw₁Q hw₂Q
  have hInear : ∀ y ∈ I, NearTile L k a₀ Q y := fun y hy' => by
    have := transfer_near_trans hs0 (show torusDist y s ≤ Q by
      rw [transfer_dist_comm]; exact hId y hy')
    simpa using this
  set Nr := Finset.univ.filter (fun z => setDist I z ≤ ρ) with hNr
  have hNrd : ∀ z ∈ Nr, torusDist s z ≤ Q + ρ := fun z hz => by
    have hz' := (Finset.mem_filter.1 hz).2
    obtain ⟨y₀, hy₀, hy₀'⟩ := transfer_setDist_attained I ⟨s, hIne⟩ z
    have h1 : torusDist z y₀ ≤ ρ := by
      have : (torusDist z y₀ : ℝ) ≤ ρ := hy₀' ▸ hz'
      exact_mod_cast this
    have h2 := transfer_dist_triangle s y₀ z
    rw [transfer_dist_comm y₀ z] at h2
    have := hId y₀ hy₀
    omega
  have hNrnear : ∀ z ∈ Nr, NearTile L k a₀ (Q + ρ) z := fun z hz => by
    have := transfer_near_trans hs0 (show torusDist z s ≤ Q + ρ by
      rw [transfer_dist_comm]; exact hNrd z hz)
    simpa using this
  have hNrwin : ∀ z ∈ Nr, inWindow L k a₀ z := fun z hz =>
    window_depth (ρ := 0) hk4 (hNrnear z hz) (by omega) z (by simp [torusDist, cyclicDist])
  have hIwin : ∀ y ∈ I, inWindow L k a₀ y := fun y hy' =>
    window_depth (ρ := 0) hk4 (hInear y hy') (by omega) y (by simp [torusDist, cyclicDist])
  -- distances from `I` are preserved on the near outputs
  have hdist : ∀ z ∈ Nr, ∀ y ∈ I, torusDist (e z) (e y) = torusDist z y := by
    intro z hz y hy'
    have hball := primEmb_ball hk4 hkL hn a₀ y (2 * Q + ρ) fun y' hy'' =>
      window_depth hk4 (hInear y hy') (by omega) y' hy''
    have hyz : torusDist y z ≤ 2 * Q + ρ := by
      have h1 := transfer_dist_triangle y s z
      rw [transfer_dist_comm y s] at h1
      have := hId y hy'
      have := hNrd z hz
      omega
    rw [transfer_dist_comm, hball.1 z hyz, transfer_dist_comm]
  have hsw : inWindow L k a₀ s := hIwin s hIne
  have hNle : Q ≤ tileLen L k := by omega
  have himage : I.image e = rect (e s) w₁ w₂ :=
    transfer_rect_image hk4 a₀ s hsw w₁ w₂ (hw₁Q.trans hNle) (hw₂Q.trans hNle)
  have hsetDist : ∀ z ∈ Nr, setDist (rect (e s) w₁ w₂) (e z) = setDist I z := fun z hz => by
    rw [← himage]
    exact transfer_setDist_image I e z (hdist z hz)
  -- the primary bound
  set dp := resp K β (Hp a) (νp a) with hdp
  have hdph : dp.h = β / K := rfl
  have hprim' := hprim a (e s) w₁ w₂ hw₁ hw₂ (by rw [hdph]; rwa [hhd] at hs₁)
    (by rw [hdph]; rwa [hhd] at hs₂)
  set S₀ := if o then (resp K β H ν).Cᴴ else (resp K β H ν).C with hS₀
  set S₀p := if o then dp.Cᴴ else dp.C with hS₀p
  have hmix : MixLe dp.mass (weighted dp v (rect (e s) w₁ w₂) S₀p) Cv := by
    cases o
    · simpa [hS₀p] using hprim'.1
    · simpa [hS₀p] using hprim'.2
  have hmassp : ∀ w, 0 < dp.mass w := fun w => mul_pos hhpos (pow_pos (hyp0 a w) 2)
  have hmass : ∀ z, 0 < (resp K β H ν).mass z := fun z => mul_pos hhpos (pow_pos (hy0 z) 2)
  have hCv : 0 ≤ Cv := by
    refine transfer_mix_nonneg hmassp hmix (e s) ?_
    rw [transfer_weighted_apply]
    have h1 : e s ∈ rect (e s) w₁ w₂ := himage ▸ Finset.mem_image_of_mem e hIne
    rw [ite_eq_left h1, mul_one]
    refine mul_ne_zero ?_ (transfer_orient_diag hβ (hνp a) o (e s))
    have h2 : 0 < (1 + setDist (rect (e s) w₁ w₂) (e s) * Real.sqrt dp.h) ^ v :=
      pow_pos (by
        have := transfer_setDist_nonneg (rect (e s) w₁ w₂) (e s)
        have := Real.sqrt_nonneg dp.h
        nlinarith) v
    exact_mod_cast h2.ne'
  -- the hypotheses of the core transfer
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hloc a s (transfer_near_mono hs0 (Nat.zero_le _)))
  have hEb0 : 0 ≤ Eb :=
    (norm_nonneg _).trans (hcmp a s s (transfer_near_mono hs0 (Nat.zero_le _)) hsw)
  have hTv0 : 0 ≤ Tv := (Finset.sum_nonneg fun z _ =>
    mul_nonneg (pow_nonneg (by positivity) _) (norm_nonneg _)).trans (htail s)
  have hyz : ∀ x, NearTile L k a₀ (Q + ρ) x → |(ν x).im - (νp a (e x)).im| ≤ η := fun x hx =>
    (transfer_im_diff _ _).trans (hloc a x (transfer_near_mono hx (by omega)))
  have hcκ : ∀ z, ((resp K β H ν).mass z)⁻¹ ≤ κ ^ 4 := fun z => by
    have h1 : (resp K β H ν).mass z = β / K * (ν z).im ^ 2 := rfl
    rw [h1, mul_inv]
    have h2 : ((ν z).im ^ 2)⁻¹ ≤ 4 := by
      rw [inv_le_comm₀ (pow_pos (hy0 z) 2) (by norm_num)]
      nlinarith [(hy z).1]
    calc (β / K)⁻¹ * ((ν z).im ^ 2)⁻¹ ≤ (β / K)⁻¹ * 4 :=
          mul_le_mul_of_nonneg_left h2 (inv_pos.2 hhpos).le
      _ ≤ κ ^ 4 := by linarith
  have hratio : ∀ x, NearTile L k a₀ (Q + ρ) x →
      (νp a (e x)).im ^ 2 ≤ (1 + 2 * η) ^ 2 * (ν x).im ^ 2 := fun x hx =>
    transfer_sq_ratio (hy x).1 (hyp0 a (e x)).le (hyz x hx)
  have hcN : ∀ z ∈ Nr, ((resp K β H ν).mass z)⁻¹ ≤
      (1 + ((1 + 2 * η) ^ 2 - 1)) * (dp.mass (e z))⁻¹ := fun z hz => by
    rw [add_sub_cancel]
    have h1 : (resp K β H ν).mass z = β / K * (ν z).im ^ 2 := rfl
    have h2 : dp.mass (e z) = β / K * (νp a (e z)).im ^ 2 := rfl
    have hA : 0 < β / K * (ν z).im ^ 2 := mul_pos hhpos (pow_pos (hy0 z) 2)
    have hB : 0 < β / K * (νp a (e z)).im ^ 2 := mul_pos hhpos (pow_pos (hyp0 a (e z)) 2)
    rw [h1, h2, ← div_eq_mul_inv, le_div_iff₀ hB, inv_mul_le_iff₀ hA]
    have := hratio z (hNrnear z hz)
    nlinarith [hhpos]
  have hcI : ∀ y ∈ I, dp.mass (e y) ≤ (1 + ((1 + 2 * η) ^ 2 - 1)) * (resp K β H ν).mass y :=
    fun y hy' => by
      rw [add_sub_cancel]
      have h1 : (resp K β H ν).mass y = β / K * (ν y).im ^ 2 := rfl
      have h2 : dp.mass (e y) = β / K * (νp a (e y)).im ^ 2 := rfl
      rw [h1, h2]
      have := hratio y (transfer_near_mono (hInear y hy') (by omega))
      nlinarith [hhpos]
  have hA0 : ∀ z y, y ∉ I → weighted (resp K β H ν) v I S₀ z y = 0 := fun z y hy' => by
    rw [transfer_weighted_apply, ite_eq_right hy', mul_zero]
  have hinjN : Set.InjOn e Nr := fun z hz z' hz' h => hinj (hNrwin z hz) (hNrwin z' hz') h
  have hinjI : Set.InjOn e I := fun z hz z' hz' h => hinj (hIwin z hz) (hIwin z' hz') h
  have hnear : ∀ z ∈ Nr, ∀ y ∈ I, ‖weighted (resp K β H ν) v I S₀ z y -
      weighted dp v (rect (e s) w₁ w₂) S₀p (e z) (e y)‖ ≤
        (1 + (ρ : ℝ)) ^ v * (6 * Eb + 12 * η) := by
    intro z hz y hy'
    have hey : e y ∈ rect (e s) w₁ w₂ := himage ▸ Finset.mem_image_of_mem e hy'
    rw [transfer_weighted_apply, transfer_weighted_apply, ite_eq_left hy', ite_eq_left hey,
      mul_one, mul_one,
      hsetDist z hz, hdph, ← hhd, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hsd0 := transfer_setDist_nonneg I z
    have hsdρ : setDist I z ≤ ρ := (Finset.mem_filter.1 hz).2
    have hw0 : 0 ≤ 1 + setDist I z * Real.sqrt (resp K β H ν).h := by
      have := Real.sqrt_nonneg (resp K β H ν).h
      nlinarith
    rw [abs_of_nonneg (pow_nonneg hw0 v)]
    refine mul_le_mul (pow_le_pow_left₀ hw0 ?_ v) ?_ (norm_nonneg _) (by positivity)
    · rw [hhd]
      nlinarith
    rw [hS₀, hS₀p, transfer_orient_diff hH hν (hHp a) (hνp a) o]
    have hG := hcmp a y z (hInear y hy') (hNrwin z hz)
    have hyy := hyz y (transfer_near_mono (hInear y hy') (by omega))
    have hzz := hyz z (hNrnear z hz)
    have hCd := transfer_C_diff hβ.le (hy y).1 (hy y).2 (hy z).1 (hy z).2 (hyp a (e y)).1
      (hyp a (e z)).1 (hyp a (e z)).2 hyy hzz (green H β ν y z)
      (green (Hp a) β (νp a) (e y) (e z))
    have hgp := hGpb a (e y) (e z)
    calc ‖(resp K β H ν).C y z - dp.C (e y) (e z)‖
        ≤ β * (3 / 2) * ‖green H β ν y z - green (Hp a) β (νp a) (e y) (e z)‖ +
            β * ‖green (Hp a) β (νp a) (e y) (e z)‖ * (3 * η) := hCd
      _ ≤ 4 * (3 / 2) * Eb + 4 * (3 * η) := by
          have h1 : β * (3 / 2) * ‖green H β ν y z - green (Hp a) β (νp a) (e y) (e z)‖ ≤
              4 * (3 / 2) * Eb :=
            mul_le_mul (by linarith) hG (norm_nonneg _) (by norm_num)
          have h2 : β * ‖green (Hp a) β (νp a) (e y) (e z)‖ ≤ 4 :=
            (mul_le_mul_of_nonneg_left hgp hβ.le).trans hβB
          have h3 := mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ 3 * η by positivity)
          linarith
      _ = 6 * Eb + 12 * η := by ring
  have hfar : ∀ y ∈ I, ∑ z ∈ Finset.univ.filter (fun z => z ∉ Nr),
      ‖weighted (resp K β H ν) v I S₀ z y‖ ≤ 6 * Tv := by
    intro y hy'
    have hsub : Finset.univ.filter (fun z => z ∉ Nr) ⊆
        Finset.univ.filter (fun z => ρ < torusDist y z) := by
      intro z hz
      have hz' := (Finset.mem_filter.1 hz).2
      simp only [hNr, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hz'
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      have h1 := transfer_setDist_le I z y hy'
      rw [transfer_dist_comm] at h1
      exact_mod_cast hz'.trans_le h1
    have hterm : ∀ z ∈ Finset.univ.filter (fun z => z ∉ Nr),
        ‖weighted (resp K β H ν) v I S₀ z y‖ ≤
          6 * ((1 + (torusDist y z : ℝ)) ^ v * ‖green H β ν y z‖) := by
      intro z _
      rw [transfer_weighted_apply, ite_eq_left hy', mul_one, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, hS₀, transfer_orient_norm hH hν o, transfer_C_norm hβ.le]
      have hw0 : 0 ≤ 1 + setDist I z * Real.sqrt (resp K β H ν).h := by
        have := Real.sqrt_nonneg (resp K β H ν).h
        have := transfer_setDist_nonneg I z
        nlinarith
      rw [abs_of_nonneg (pow_nonneg hw0 v)]
      have hw1 : (1 + setDist I z * Real.sqrt (resp K β H ν).h) ^ v ≤
          (1 + (torusDist y z : ℝ)) ^ v := by
        refine pow_le_pow_left₀ hw0 ?_ v
        have h1 := transfer_setDist_le I z y hy'
        rw [transfer_dist_comm] at h1
        have := transfer_setDist_nonneg I z
        rw [hhd]
        nlinarith
      have hsq : Real.sqrt (ν y).im * Real.sqrt (ν z).im ≤ 3 / 2 := by
        rw [← Real.sqrt_mul (hy0 y).le]
        rw [show (3 / 2 : ℝ) = Real.sqrt ((3 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by nlinarith [(hy y).2, (hy z).2, (hy y).1, (hy z).1])
      have hc : β * Real.sqrt (ν y).im * Real.sqrt (ν z).im ≤ 6 := by
        have := mul_le_mul hβ4 hsq (by positivity) (by norm_num)
        linarith [mul_assoc β (Real.sqrt (ν y).im) (Real.sqrt (ν z).im)]
      have hc0 : 0 ≤ β * Real.sqrt (ν y).im * Real.sqrt (ν z).im := by positivity
      calc (1 + setDist I z * Real.sqrt (resp K β H ν).h) ^ v *
            (β * Real.sqrt (ν y).im * Real.sqrt (ν z).im * ‖green H β ν y z‖)
          ≤ (1 + (torusDist y z : ℝ)) ^ v * (6 * ‖green H β ν y z‖) :=
            mul_le_mul hw1 (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
              (mul_nonneg hc0 (norm_nonneg _)) (by positivity)
        _ = _ := by ring
    calc ∑ z ∈ Finset.univ.filter (fun z => z ∉ Nr), ‖weighted (resp K β H ν) v I S₀ z y‖
        ≤ ∑ z ∈ Finset.univ.filter (fun z => z ∉ Nr),
            6 * ((1 + (torusDist y z : ℝ)) ^ v * ‖green H β ν y z‖) := Finset.sum_le_sum hterm
      _ ≤ ∑ z ∈ Finset.univ.filter (fun z => ρ < torusDist y z),
            6 * ((1 + (torusDist y z : ℝ)) ^ v * ‖green H β ν y z‖) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => by positivity
      _ = 6 * ∑ z ∈ Finset.univ.filter (fun z => ρ < torusDist y z),
            (1 + (torusDist y z : ℝ)) ^ v * ‖green H β ν y z‖ := by rw [Finset.mul_sum]
      _ ≤ 6 * Tv := mul_le_mul_of_nonneg_left (htail y) (by norm_num)
  have hnI : (I.card : ℝ) ≤ (2 * (Q : ℝ) + 1) ^ 2 := transfer_card_le I s Q hId
  have hnN : (Nr.card : ℝ) ≤ (2 * ((Q : ℝ) + ρ) + 1) ^ 2 := by
    have := transfer_card_le Nr s (Q + ρ) hNrd
    push_cast at this
    exact this
  have hcore := transfer_mix_core (resp K β H ν).mass dp.mass hmass hmassp
    (weighted (resp K β H ν) v I S₀) (weighted dp v (rect (e s) w₁ w₂) S₀p) I Nr e hκ
    (by nlinarith : (0 : ℝ) ≤ (1 + 2 * η) ^ 2 - 1) hCv (by positivity) (by positivity) hcκ hA0
    hinjN hinjI hcN hcI hnear hfar hnI hnN hmix
  refine transfer_mix_mono hmass hcore ?_
  have e1 : (1 + ((1 + 2 * η) ^ 2 - 1)) ^ 2 = (1 + 2 * η) ^ 4 := by ring
  rw [e1]
  linarith

/-! ### The numerical bounds -/

section TransferNum

/-- The error of the transfer of `J_b` in terms of `N`, with `B = 4/β`, `K/β ≤ Z`, `β⁻¹ ≤ Z`
and `Z³ ≤ N`. -/
private theorem transfer_numJ (b : ℕ) {β K Z N ρ E η Eb Tb : ℝ} (hβ : 0 < β) (hK : 0 < K)
    (hu : K / β ≤ Z) (hw : β⁻¹ ≤ Z) (hZ1 : 1 ≤ Z) (hZN : Z ^ 3 ≤ N) (hρ0 : 0 ≤ ρ)
    (hρN : 2 * ρ + 1 ≤ N) (hρN' : 1 + ρ ≤ N) (hE : 0 ≤ E) (hEb0 : 0 ≤ Eb)
    (hEb : Eb ≤ 2457 * N * E) (hη0 : 0 ≤ η) (hη : η ≤ E) (hTb0 : 0 ≤ Tb)
    (hTb : Tb ≤ 257 * N * N ^ (2 * b) * E) :
    (2 * ρ + 1) ^ 2 * ((1 + ρ) ^ (2 * b) *
      (β * K * (16 * (4 / β) ^ 3 * Eb + 48 * (4 / β) ^ 4 * η))) + 4 * β * K * (4 / β) ^ 3 * Tb ≤
      3000000 * N ^ (2 * b + 4) * E := by
  have hN1 : 1 ≤ N := by nlinarith
  have hX0 : 0 ≤ K / β * β⁻¹ := by positivity
  have hY0 : 0 ≤ K / β * β⁻¹ ^ 2 := by positivity
  have hX : K / β * β⁻¹ ≤ N := by
    have h1 : K / β * β⁻¹ ≤ Z * Z := mul_le_mul hu hw (by positivity) (by linarith)
    nlinarith
  have hY : K / β * β⁻¹ ^ 2 ≤ N := by
    have h1 : β⁻¹ ^ 2 ≤ Z ^ 2 := pow_le_pow_left₀ (by positivity) hw 2
    have h2 : K / β * β⁻¹ ^ 2 ≤ Z * Z ^ 2 := mul_le_mul hu h1 (by positivity) (by linarith)
    nlinarith
  have e1 : β * K * (16 * (4 / β) ^ 3 * Eb + 48 * (4 / β) ^ 4 * η) =
      1024 * (K / β * β⁻¹) * Eb + 12288 * (K / β * β⁻¹ ^ 2) * η := by
    field_simp
    ring
  have e2 : 4 * β * K * (4 / β) ^ 3 * Tb = 256 * (K / β * β⁻¹) * Tb := by
    field_simp
    ring
  rw [e1, e2]
  have hP0 : 0 ≤ N ^ (2 * b) * E := by positivity
  calc (2 * ρ + 1) ^ 2 * ((1 + ρ) ^ (2 * b) *
        (1024 * (K / β * β⁻¹) * Eb + 12288 * (K / β * β⁻¹ ^ 2) * η)) +
        256 * (K / β * β⁻¹) * Tb
      ≤ N ^ 2 * (N ^ (2 * b) * (1024 * N * (2457 * N * E) + 12288 * N * E)) +
          256 * N * (257 * N * N ^ (2 * b) * E) := by gcongr
    _ = N ^ (2 * b) * E * (2515968 * N ^ 4 + 12288 * N ^ 3 + 65792 * N ^ 2) := by ring
    _ ≤ N ^ (2 * b) * E * (3000000 * N ^ 4) := by
        refine mul_le_mul_of_nonneg_left ?_ hP0
        have h3 : N ^ 3 ≤ N ^ 4 := pow_le_pow_right₀ hN1 (by norm_num)
        have h2 : N ^ 2 ≤ N ^ 4 := pow_le_pow_right₀ hN1 (by norm_num)
        have h0 : 0 ≤ N ^ 4 := by positivity
        linarith
    _ = 3000000 * N ^ (2 * b + 4) * E := by ring

/-- The constant of the transfer of the weighted bound: `(1 + 2η)⁴C_v` plus the additive
error is at most `C_v + 1`, with `κ = 2Z`, `(2Q + 1)² ≤ N` and `Z² ≤ N`. -/
private theorem transfer_numW (v : ℕ) {Z N Q ρ E η Eb Tv Cv : ℝ} (hZN : Z ^ 2 ≤ N)
    (hQ0 : 0 ≤ Q) (hQN : (2 * Q + 1) ^ 2 ≤ N) (hρ0 : 0 ≤ ρ) (hQρN : 2 * (Q + ρ) + 1 ≤ N)
    (hρN' : 1 + ρ ≤ N) (hE : 0 ≤ E) (hEb0 : 0 ≤ Eb) (hEb : Eb ≤ 2457 * N * E) (hη0 : 0 ≤ η)
    (hη : η ≤ E) (hE11 : E ≤ 1 / 11) (hTv0 : 0 ≤ Tv) (hTv : Tv ≤ 257 * N * N ^ v * E)
    (hnum : 140000 * N ^ (v + 5) * E ≤ 1) (hCv : 22 * E * Cv ≤ 1) :
    (1 + 2 * η) ^ 4 * Cv + (2 * Z) ^ 2 * (2 * Q + 1) ^ 2 *
      ((2 * (Q + ρ) + 1) ^ 2 * ((1 + ρ) ^ v * (6 * Eb + 12 * η)) + 6 * Tv) ≤ Cv + 1 := by
  have hN1 : 1 ≤ N := by nlinarith
  have hmass : (1 + 2 * η) ^ 4 * Cv ≤ Cv + 1 / 2 := by
    have hη11 : η ≤ 1 / 11 := hη.trans hE11
    have h1 : (1 + 2 * η) ^ 4 ≤ 1 + 11 * η := by
      have h2 : 24 * η + 32 * η ^ 2 + 16 * η ^ 3 ≤ 3 := by
        have : η ^ 2 ≤ 1 / 121 := by nlinarith
        have : η ^ 3 ≤ 1 / 1331 := by nlinarith
        nlinarith
      nlinarith
    rcases le_or_gt Cv 0 with hc | hc
    · have : 1 ≤ (1 + 2 * η) ^ 4 := one_le_pow₀ (by linarith)
      nlinarith
    · have h3 : 11 * η * Cv ≤ 1 / 2 := by nlinarith
      nlinarith
  have hadd : (2 * Z) ^ 2 * (2 * Q + 1) ^ 2 *
      ((2 * (Q + ρ) + 1) ^ 2 * ((1 + ρ) ^ v * (6 * Eb + 12 * η)) + 6 * Tv) ≤ 1 / 2 := by
    have hZ2 : (2 * Z) ^ 2 ≤ 4 * N := by nlinarith
    have hP0 : 0 ≤ N ^ v * E := by positivity
    calc (2 * Z) ^ 2 * (2 * Q + 1) ^ 2 *
          ((2 * (Q + ρ) + 1) ^ 2 * ((1 + ρ) ^ v * (6 * Eb + 12 * η)) + 6 * Tv)
        ≤ (4 * N) * N * (N ^ 2 * (N ^ v * (6 * (2457 * N * E) + 12 * E)) +
            6 * (257 * N * N ^ v * E)) := by gcongr
      _ = N ^ v * E * (58968 * N ^ 5 + 48 * N ^ 4 + 6168 * N ^ 3) := by ring
      _ ≤ N ^ v * E * (70000 * N ^ 5) := by
          refine mul_le_mul_of_nonneg_left ?_ hP0
          have h4 : N ^ 4 ≤ N ^ 5 := pow_le_pow_right₀ hN1 (by norm_num)
          have h3 : N ^ 3 ≤ N ^ 5 := pow_le_pow_right₀ hN1 (by norm_num)
          have h0 : 0 ≤ N ^ 5 := by positivity
          linarith
      _ = 70000 * N ^ (v + 5) * E := by ring
      _ ≤ 1 / 2 := by linarith
  linarith

end TransferNum

/-! ### The transfer at a fixed `M` -/

set_option maxHeartbeats 1000000 in
-- one proof term assembles all bounds of the transfer in a single context
/-- The transfer of (17.2) at a fixed `M ≥ 10` with `M^{4000} ≤ N_tile` and the numerical
smallness of the errors at the orders `𝔅` and `{3} ∪ 𝔙` (Section 17.2). -/
private theorem transfer_main (𝔅 𝔙 : Finset ℕ) (Cb Cv : ℕ → ℝ) (M : ℝ) (hM : 10 ≤ M)
    (L : ℕ) [NeZero L] (k : ℕ) (hk4 : 4 ≤ k) (hkL : k ≤ L) (n : ℕ) [NeZero n]
    (hn : n = 6 * tileLen L k) (hN : M ^ 4000 ≤ (tileLen L k : ℝ))
    (hF2 : ∀ b ∈ 𝔅, 72 * (b : ℝ) ≤ M ∧
      3000000 * (tileLen L k : ℝ) ^ (2 * b + 4) * Real.exp (-M) ≤ 1)
    (hF3 : ∀ v ∈ insert 3 𝔙, 36 * (v : ℝ) ≤ M ∧
      140000 * (tileLen L k : ℝ) ^ (v + 5) * Real.exp (-M) ≤ 1 ∧ 22 * Real.exp (-M) * Cv v ≤ 1)
    (K β : ℝ) (hβ : 0 < β) (hβZ : β⁻¹ ≤ M ^ 100) (hKβ1 : 1 ≤ K / β) (hKβ2 : K / β ≤ M ^ 100)
    (w : ℂ) (hw : w.im = 1)
    (H : Matrix (Site L) (Site L) ℂ) (Hp : Fin k × Fin k → Matrix (Site n) (Site n) ℂ)
    (νp : Fin k × Fin k → Site n → ℂ)
    (hH : RealSym H) (hHR : RangeLe H (M ^ 100)) (hHS : RowSumLe H (M ^ 100))
    (hHp : ∀ a, RealSym (Hp a) ∧ RangeLe (Hp a) (M ^ 100) ∧ RowSumLe (Hp a) (M ^ 100))
    (hagree : ∀ a x z, inWindow L k (a.1.val, a.2.val) x → inWindow L k (a.1.val, a.2.val) z →
        Hp a (primEmb L k n (a.1.val, a.2.val) x) (primEmb L k n (a.1.val, a.2.val) z) =
          H x z)
    (hprim : ∀ a, IsPositiveRoot (Hp a) 0 β (νp a) ∧ (∀ x, ‖νp a x - w‖ ≤ 1 / 16) ∧
        SpatialBounds (resp K β (Hp a) (νp a)) 𝔅 (insert 3 𝔙) Cb Cv)
    (ν : Site L → ℂ) (hν : IsPositiveRoot H 0 β ν) (hνw : ∀ x, ‖ν x - w‖ ≤ 1 / 2)
    (hloc : ∀ (a : Fin k × Fin k) (x : Site L),
        NearTile L k (a.1.val, a.2.val) (tileLen L k / 3) x →
          ‖ν x - νp a (primEmb L k n (a.1.val, a.2.val) x)‖ ≤ Real.exp (-(M ^ 100) ^ 5)) :
    SpatialBounds (resp K β H ν) 𝔅 𝔙 (fun b => Cb b + 1)
      (fun v => max (Cv v + 1) (123 * (Cv 3 + 1))) := by
  classical
  set N := tileLen L k with hNdef
  set Z := M ^ 100 with hZdef
  set η := Real.exp (-Z ^ 5) with hηdef
  set E := Real.exp (-M) with hEdef
  have hM1 : 1 ≤ M := by linarith
  have hM0 : 0 < M := by linarith
  have hZM : M ≤ Z := by
    rw [hZdef]
    calc M = M ^ 1 := (pow_one M).symm
      _ ≤ M ^ 100 := pow_le_pow_right₀ hM1 (by norm_num)
  have hZ3 : 3 ≤ Z := by linarith
  have hZ1 : 1 ≤ Z := by linarith
  have hZ40 : Z ^ 40 ≤ (N : ℝ) := by
    rw [hZdef, ← pow_mul]
    exact hN
  have hZN : ∀ j : ℕ, j ≤ 40 → Z ^ j ≤ (N : ℝ) := fun j hj =>
    (pow_le_pow_right₀ hZ1 hj).trans hZ40
  have hK : 0 < K := by
    have := (le_div_iff₀ hβ).1 hKβ1
    linarith
  have hh1 : β / K ≤ 1 := by
    rw [div_le_one hK]
    have := (le_div_iff₀ hβ).1 hKβ1
    linarith
  have hhpos : 0 < β / K := div_pos hβ hK
  -- the fields
  have hy : ∀ x, 1 / 2 ≤ (ν x).im ∧ (ν x).im ≤ 3 / 2 := fun x => by
    have h1 := (transfer_im_diff (ν x) w).trans (hνw x)
    rw [hw] at h1
    constructor <;> linarith [abs_le.1 h1]
  have hyp : ∀ a w', 1 / 2 ≤ (νp a w').im ∧ (νp a w').im ≤ 3 / 2 := fun a w' => by
    have h1 := (transfer_im_diff (νp a w') w).trans ((hprim a).2.1 w')
    rw [hw] at h1
    constructor <;> linarith [abs_le.1 h1]
  have hβ4 : β ≤ 4 := root_beta_le hH.1 hβ hν fun x => (hy x).1
  have hGb : ∀ x z, ‖green H β ν x z‖ ≤ 4 / β := fun x z => by
    have h1 := (green_decay hH hZ3 hHR hHS hβ hβZ fun x => (hy x).1).2 x z
    refine h1.trans (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_))
    have : 0 ≤ (Z ^ 8)⁻¹ * (torusDist x z : ℝ) := by positivity
    linarith
  have hGpb : ∀ a w' w'', ‖green (Hp a) β (νp a) w' w''‖ ≤ 4 / β := fun a w' w'' => by
    have h1 := (green_decay (hHp a).1 hZ3 (hHp a).2.1 (hHp a).2.2 hβ hβZ
      fun x => (hyp a x).1).2 w' w''
    refine h1.trans (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_))
    have : 0 ≤ (Z ^ 8)⁻¹ * (torusDist w' w'' : ℝ) := by positivity
    linarith
  have hβB : β * (4 / β) ≤ 4 := le_of_eq (by field_simp)
  -- the small quantities
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hE11 : E ≤ 1 / 11 := by
    rw [hEdef, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    have := Real.add_one_le_exp M
    linarith
  have hη0 : 0 ≤ η := (Real.exp_pos _).le
  have hηE : η ≤ E := by
    rw [hηdef, hEdef, Real.exp_le_exp, neg_le_neg_iff]
    calc M ≤ Z := hZM
      _ = Z ^ 1 := (pow_one Z).symm
      _ ≤ Z ^ 5 := pow_le_pow_right₀ hZ1 (by norm_num)
  -- the lengths
  set Q : ℕ := ⌊M ^ 50⌋₊ with hQdef
  have hM50 : 1 ≤ M ^ 50 := one_le_pow₀ hM1
  have hQ : (Q : ℝ) ≤ M ^ 50 := Nat.floor_le (by positivity)
  have hQ1 : 1 ≤ Q := Nat.le_floor (by exact_mod_cast hM50)
  have hM4000 : 48 * M ^ 801 ≤ M ^ 4000 := by
    have h1 : M ^ 4000 = M ^ 801 * M ^ 3199 := by rw [← pow_add]
    have h2 : 48 ≤ M ^ 3199 := by
      calc (48 : ℝ) ≤ M ^ 2 := by nlinarith
        _ ≤ M ^ 3199 := pow_le_pow_right₀ hM1 (by norm_num)
    rw [h1]
    nlinarith [pow_pos hM0 801]
  have hM50' : M ^ 50 ≤ M ^ 801 := pow_le_pow_right₀ hM1 (by norm_num)
  have hNQ : 24 * (Q + 1) ≤ N := by
    have h1 : (24 * ((Q : ℝ) + 1)) ≤ N := by nlinarith
    exact_mod_cast h1
  set ρ := N / 8 with hρdef
  set r := N / 3 - Q with hrdef
  have hρN : ρ ≤ N := Nat.div_le_self _ _
  have hρ10 : N ≤ 10 * ρ := by omega
  have hr4 : N ≤ 4 * r := by omega
  have hQρ : 3 * Q + ρ ≤ N / 3 := by omega
  have hQr : Q + r ≤ N / 3 := by omega
  have hNr : (N : ℝ) ≤ 4 * r := by exact_mod_cast hr4
  have hNρ : (N : ℝ) ≤ 10 * ρ := by exact_mod_cast hρ10
  have hZ8 : Z ^ 8 = M ^ 800 := by rw [hZdef, ← pow_mul]
  have hM801 : M * Z ^ 8 = M ^ 801 := by rw [hZ8, ← pow_succ']
  have hexp_r : Real.exp (-(Z ^ 8)⁻¹ * r / 2) ≤ E := by
    rw [hEdef, Real.exp_le_exp]
    have hZ8p : 0 < Z ^ 8 := by positivity
    have h1 : 2 * M * Z ^ 8 ≤ r := by nlinarith
    have h2 : M ≤ (Z ^ 8)⁻¹ * r / 2 := by
      rw [le_div_iff₀ (by norm_num), inv_mul_eq_div, le_div_iff₀ hZ8p]
      linarith
    linarith
  have hexp_ρ : Real.exp (-(Z ^ 8)⁻¹ * ρ / 4) ≤ E := by
    rw [hEdef, Real.exp_le_exp]
    have hZ8p : 0 < Z ^ 8 := by positivity
    have h1 : 4 * M * Z ^ 8 ≤ ρ := by nlinarith
    have h2 : M ≤ (Z ^ 8)⁻¹ * ρ / 4 := by
      rw [le_div_iff₀ (by norm_num), inv_mul_eq_div, le_div_iff₀ hZ8p]
      linarith
    linarith
  have hNreal1 : (1 : ℝ) ≤ N := by
    have : (1 : ℝ) ≤ Z ^ 40 := one_le_pow₀ hZ1
    linarith
  have hρ1 : 1 + (ρ : ℝ) ≤ N := by
    have : 8 * ρ ≤ N := Nat.mul_div_le N 8
    have : (8 * ρ : ℝ) ≤ N := by exact_mod_cast this
    linarith
  have hρ2 : 2 * (ρ : ℝ) + 1 ≤ N := by
    have : 8 * ρ ≤ N := Nat.mul_div_le N 8
    have : (8 * ρ : ℝ) ≤ N := by exact_mod_cast this
    linarith
  -- the chart of a tile
  have hchart : ∀ a : Fin k × Fin k, ChartPair {x | inWindow L k (a.1.val, a.2.val) x}
      (fun x => x) (primEmb L k n (a.1.val, a.2.val)) H (Hp a) := fun a =>
    { inj₁ := fun _ _ _ _ h => h
      inj₂ := primEmb_injOn hk4 hkL hn _
      ball₁ := fun y ρ' _ => ⟨fun _ _ => rfl, fun w' hw' => ⟨w', hw', rfl⟩⟩
      ball₂ := fun y ρ' hy' => primEmb_ball hk4 hkL hn _ y ρ' hy'
      agree := fun y hy' y' hy'' => (hagree a y y' hy' hy'').symm }
  -- the comparison of the Green functions
  have hcmp : ∀ (a : Fin k × Fin k) (y z : Site L), NearTile L k (a.1.val, a.2.val) Q y →
      inWindow L k (a.1.val, a.2.val) z →
        ‖green H β ν y z - green (Hp a) β (νp a) (primEmb L k n (a.1.val, a.2.val) y)
          (primEmb L k n (a.1.val, a.2.val) z)‖ ≤ 2457 * N * E := by
    intro a y z hyQ hz
    have hx : ∀ y', torusDist y y' ≤ r → y' ∈ {x | inWindow L k (a.1.val, a.2.val) x} :=
      fun y' hy' => window_depth hk4 hyQ (by omega) y' hy'
    have hη' : ∀ y', torusDist y y' ≤ r →
        ‖ν y' - νp a (primEmb L k n (a.1.val, a.2.val) y')‖ ≤ η := fun y' hy' => by
      refine hloc a y' (transfer_near_mono (transfer_near_trans hyQ ?_) hQr)
      rw [transfer_dist_comm]
      exact hy'
    have hΦ : ∀ y' ∈ {x | inWindow L k (a.1.val, a.2.val) x},
        ‖ν y' - νp a (primEmb L k n (a.1.val, a.2.val) y')‖ ≤ 1 := fun y' _ => by
      have h1 := hνw y'
      have h2 := (hprim a).2.1 (primEmb L k n (a.1.val, a.2.val) y')
      calc ‖ν y' - νp a (primEmb L k n (a.1.val, a.2.val) y')‖
          = ‖(ν y' - w) - (νp a (primEmb L k n (a.1.val, a.2.val) y') - w)‖ := by ring_nf
        _ ≤ ‖ν y' - w‖ + ‖νp a (primEmb L k n (a.1.val, a.2.val) y') - w‖ := norm_sub_le _ _
        _ ≤ 1 := by linarith
    have hG := green_compare hH (hHp a).1 hZ3 hHR hHS (hHp a).2.1 (hHp a).2.2 hβ hβZ
      (fun x => (hy x).1) (fun x => (hyp a x).1) (hchart a) hx hη' hΦ (z := z) hz
    refine hG.trans ?_
    have h19 := hZN 19 (by norm_num)
    have h17 := hZN 17 (by norm_num)
    calc 2200 * Z ^ 19 * Real.exp (-(Z ^ 8)⁻¹ * r / 2) + 257 * Z ^ 17 * η
        ≤ 2200 * N * E + 257 * N * E := by gcongr
      _ = 2457 * N * E := by ring
  -- the tails
  have htail : ∀ p : ℕ, 36 * (p : ℝ) ≤ M → ∀ y, ∑ z ∈ Finset.univ.filter
      (fun z => ρ < torusDist y z), (1 + (torusDist y z : ℝ)) ^ p * ‖green H β ν y z‖ ≤
        257 * N * N ^ p * E := by
    intro p hp y
    have hρp : 4 * (p : ℝ) * Z ^ 8 ≤ ρ := by
      have h1 : 4 * (p : ℝ) * Z ^ 8 ≤ M * Z ^ 8 / 9 := by
        have : (0 : ℝ) ≤ Z ^ 8 := by positivity
        nlinarith
      rw [hM801] at h1
      nlinarith
    have hT := green_tail hH hZ3 hHR hHS hβ hβZ (fun x => (hy x).1) p ρ hρp y
    refine hT.trans ?_
    have h17 := hZN 17 (by norm_num)
    have hρp' : (1 + (ρ : ℝ)) ^ p ≤ (N : ℝ) ^ p := pow_le_pow_left₀ (by positivity) hρ1 p
    have h2 : 257 * Z ^ 17 * (1 + (ρ : ℝ)) ^ p * Real.exp (-(Z ^ 8)⁻¹ * ρ / 4) ≤
        257 * N * N ^ p * E := by gcongr
    exact h2
  -- the masses
  have hmass : ∀ z, 0 < (resp K β H ν).mass z := fun z =>
    mul_pos hhpos (pow_pos (show 0 < (ν z).im by linarith [(hy z).1]) 2)
  -- the moments
  have hJ : ∀ b ∈ 𝔅, (resp K β H ν).J b ≤ Cb b + 1 := by
    intro b hb
    obtain ⟨hb72, hbnum⟩ := hF2 b hb
    refine transfer_J hk4 hkL hn hK hβ hh1 hy hyp hGb hGpb hloc
      (fun a y z hy0 hz => hcmp a y z (transfer_near_mono hy0 (Nat.zero_le _)) hz) b ρ hρN
      (htail (2 * b) (by push_cast; linarith)) (fun a => ((hprim a).2.2.1 b hb)) ?_
    refine (transfer_numJ b hβ hK (hZdef ▸ hKβ2) (hZdef ▸ hβZ) hZ1 (hZN 3 (by norm_num))
      (Nat.cast_nonneg _) hρ2 hρ1 hE0 (by positivity) le_rfl hη0 hηE (by positivity)
      le_rfl).trans hbnum
  -- the weighted bounds
  have hW : ∀ v ∈ insert 3 𝔙, ∀ (s : Site L) (w₁ w₂ : ℕ), 1 ≤ w₁ → 1 ≤ w₂ →
      (w₁ : ℝ) * Real.sqrt (resp K β H ν).h ≤ 1 → (w₂ : ℝ) * Real.sqrt (resp K β H ν).h ≤ 1 →
      ∀ o : Bool, MixLe (resp K β H ν).mass (weighted (resp K β H ν) v (rect s w₁ w₂)
        (if o then (resp K β H ν).Cᴴ else (resp K β H ν).C)) (Cv v + 1) := by
    intro v hv s w₁ w₂ hw₁ hw₂ hs₁ hs₂ o
    obtain ⟨hv36, hvnum, hvC⟩ := hF3 v hv
    have hsh : (M ^ 50)⁻¹ ≤ Real.sqrt (resp K β H ν).h := by
      have hh : (resp K β H ν).h = β / K := rfl
      rw [hh]
      have h1 : (M ^ 100)⁻¹ ≤ β / K := by
        rw [inv_le_comm₀ (by positivity) hhpos, inv_div]
        exact hKβ2
      have h2 : Real.sqrt ((M ^ 100)⁻¹) = (M ^ 50)⁻¹ := by
        rw [Real.sqrt_inv, show M ^ 100 = (M ^ 50) ^ 2 by rw [← pow_mul],
          Real.sqrt_sq (by positivity)]
      rw [← h2]
      exact Real.sqrt_le_sqrt h1
    have hwQ : ∀ w' : ℕ, (w' : ℝ) * Real.sqrt (resp K β H ν).h ≤ 1 → w' ≤ Q := fun w' hw' => by
      refine Nat.le_floor ?_
      have h1 : (w' : ℝ) * (M ^ 50)⁻¹ ≤ 1 :=
        (mul_le_mul_of_nonneg_left hsh (Nat.cast_nonneg _)).trans hw'
      rw [← div_eq_mul_inv, div_le_one (by positivity)] at h1
      exact h1
    have hprimv : ∀ (a : Fin k × Fin k) (s' : Site n) (w₁' w₂' : ℕ), 1 ≤ w₁' → 1 ≤ w₂' →
        (w₁' : ℝ) * Real.sqrt (resp K β (Hp a) (νp a)).h ≤ 1 →
        (w₂' : ℝ) * Real.sqrt (resp K β (Hp a) (νp a)).h ≤ 1 →
        MixLe (resp K β (Hp a) (νp a)).mass (weighted (resp K β (Hp a) (νp a)) v
            (rect s' w₁' w₂') (resp K β (Hp a) (νp a)).C) (Cv v) ∧
          MixLe (resp K β (Hp a) (νp a)).mass (weighted (resp K β (Hp a) (νp a)) v
            (rect s' w₁' w₂') (resp K β (Hp a) (νp a)).Cᴴ) (Cv v) :=
      fun a s' w₁' w₂' h1 h2 h3 h4 => ((hprim a).2.2.2 v hv).2 s' w₁' w₂' h1 h2 h3 h4
    have hκh : 4 * (β / K)⁻¹ ≤ (2 * Z) ^ 4 := by
      rw [inv_div]
      have h1 : Z ≤ Z ^ 4 := by
        calc Z = Z ^ 1 := (pow_one Z).symm
          _ ≤ Z ^ 4 := pow_le_pow_right₀ hZ1 (by norm_num)
      have h2 : (2 * Z) ^ 4 = 16 * Z ^ 4 := by ring
      have h3 : 0 ≤ Z ^ 4 := by positivity
      rw [h2]
      linarith
    have hQN : (2 * (Q : ℝ) + 1) ^ 2 ≤ N := by
      have h1 : 2 * (Q : ℝ) + 1 ≤ 3 * M ^ 50 := by linarith
      have hM50M : M ≤ M ^ 50 := by
        calc M = M ^ 1 := (pow_one M).symm
          _ ≤ M ^ 50 := pow_le_pow_right₀ hM1 (by norm_num)
      have h2 : 3 * M ^ 50 ≤ Z := by
        rw [hZdef, show M ^ 100 = M ^ 50 * M ^ 50 by rw [← pow_add]]
        nlinarith
      have h3 : (2 * (Q : ℝ) + 1) ^ 2 ≤ Z ^ 2 := pow_le_pow_left₀ (by positivity) (h1.trans h2) 2
      exact h3.trans (hZN 2 (by norm_num))
    have hQρN : 2 * ((Q : ℝ) + ρ) + 1 ≤ N := by
      have : 2 * (Q + ρ) + 1 ≤ N := by omega
      exact_mod_cast this
    exact transfer_W hk4 hkL hn hK hβ hβ4 hh1 (by positivity : (0 : ℝ) < 2 * Z) hκh hH hν
      (fun a => (hHp a).1) (fun a => (hprim a).1) hy hyp hGpb hβB hloc Q ρ hQρ hcmp v
      (htail v hv36) hprimv s w₁ w₂ hw₁ hw₂ (hwQ w₁ hs₁) (hwQ w₂ hs₂) hs₁ hs₂ o
      (transfer_numW v (hZN 2 (by norm_num)) (Nat.cast_nonneg _) hQN (Nat.cast_nonneg _) hQρN
        hρ1 hE0 (by positivity) le_rfl hη0 hηE hE11 (by positivity) le_rfl hvnum hvC)
  -- the assembly
  have hh0 : 0 < (resp K β H ν).h := hhpos
  have hh1' : (resp K β H ν).h ≤ 1 := hh1
  refine ⟨hJ, fun v hv => ⟨?_, fun s w₁ w₂ h1 h2 h3 h4 => ⟨?_, ?_⟩⟩⟩
  · have hglob := spatial_global (resp K β H ν) (Cv 3 + 1) hmass hh0 hh1'
      fun s w₁ w₂ h1 h2 h3 h4 => by
        simpa using hW 3 (Finset.mem_insert_self 3 𝔙) s w₁ w₂ h1 h2 h3 h4 false
    exact transfer_mix_mono hmass hglob (le_max_right _ _)
  · exact transfer_mix_mono hmass
      (by simpa using hW v (Finset.mem_insert_of_mem hv) s w₁ w₂ h1 h2 h3 h4 false)
      (le_max_left _ _)
  · exact transfer_mix_mono hmass
      (by simpa using hW v (Finset.mem_insert_of_mem hv) s w₁ w₂ h1 h2 h3 h4 true)
      (le_max_left _ _)

/-! ### Large `M` -/

section TransferLarge

open Filter

/-- `C (2M^{B₀})^a e^{−M} ≤ 1` for all large `M`. -/
private theorem transfer_ev_poly (C B₀ : ℝ) (a : ℕ) :
    ∀ᶠ M : ℝ in atTop, C * (2 * M ^ B₀) ^ a * Real.exp (-M) ≤ 1 := by
  have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (B₀ * a) 1 one_pos
  set D := |C| * 2 ^ a + 1 with hD
  have hD0 : 0 < D := by positivity
  have hev : ∀ᶠ M : ℝ in atTop, M ^ (B₀ * a) * Real.exp (-1 * M) < 1 / D :=
    ht (Iio_mem_nhds (by positivity))
  filter_upwards [hev, eventually_gt_atTop 0] with M h1 h2
  rw [neg_one_mul] at h1
  have e : (2 * M ^ B₀) ^ a = 2 ^ a * M ^ (B₀ * a) := by
    rw [mul_pow, Real.rpow_mul h2.le, Real.rpow_natCast]
  rw [e]
  have hX : 0 ≤ M ^ (B₀ * a) * Real.exp (-M) :=
    mul_nonneg (Real.rpow_nonneg h2.le _) (Real.exp_pos _).le
  calc C * (2 ^ a * M ^ (B₀ * a)) * Real.exp (-M) = C * 2 ^ a * (M ^ (B₀ * a) * Real.exp (-M)) := by
        ring
    _ ≤ |C| * 2 ^ a * (M ^ (B₀ * a) * Real.exp (-M)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)) hX
    _ ≤ D * (M ^ (B₀ * a) * Real.exp (-M)) := mul_le_mul_of_nonneg_right (by linarith) hX
    _ ≤ D * (1 / D) := mul_le_mul_of_nonneg_left h1.le hD0.le
    _ = 1 := by field_simp

/-- `22 e^{−M} C ≤ 1` for all large `M`. -/
private theorem transfer_ev_exp (C : ℝ) : ∀ᶠ M : ℝ in atTop, 22 * Real.exp (-M) * C ≤ 1 := by
  set D := 22 * |C| + 1 with hD
  have hD0 : 0 < D := by positivity
  have hev : ∀ᶠ M : ℝ in atTop, Real.exp (-M) < 1 / D :=
    Real.tendsto_exp_neg_atTop_nhds_zero (Iio_mem_nhds (by positivity))
  filter_upwards [hev] with M h1
  have h0 := (Real.exp_pos (-M)).le
  calc 22 * Real.exp (-M) * C ≤ 22 * Real.exp (-M) * |C| :=
        mul_le_mul_of_nonneg_left (le_abs_self C) (by positivity)
    _ ≤ D * Real.exp (-M) := by nlinarith [abs_nonneg C]
    _ ≤ D * (1 / D) := mul_le_mul_of_nonneg_left h1.le hD0.le
    _ = 1 := by field_simp

/-- The numerical conditions of the transfer at the orders `𝔅` and `{3} ∪ 𝔙` hold for all large
`M`. -/
private theorem transfer_eventually (𝔅 𝔙 : Finset ℕ) (Cv : ℕ → ℝ) (B₀ : ℝ) :
    ∀ᶠ M : ℝ in atTop, 10 ≤ M ∧
      (∀ b ∈ 𝔅, 72 * (b : ℝ) ≤ M ∧
        3000000 * (2 * M ^ B₀) ^ (2 * b + 4) * Real.exp (-M) ≤ 1) ∧
      ∀ v ∈ insert 3 𝔙, 36 * (v : ℝ) ≤ M ∧
        140000 * (2 * M ^ B₀) ^ (v + 5) * Real.exp (-M) ≤ 1 ∧ 22 * Real.exp (-M) * Cv v ≤ 1 := by
  have h1 : ∀ᶠ M : ℝ in atTop, ∀ b ∈ 𝔅, 72 * (b : ℝ) ≤ M ∧
      3000000 * (2 * M ^ B₀) ^ (2 * b + 4) * Real.exp (-M) ≤ 1 :=
    (eventually_all_finset 𝔅).2 fun b _ =>
      (eventually_ge_atTop _).and (transfer_ev_poly _ _ _)
  have h2 : ∀ᶠ M : ℝ in atTop, ∀ v ∈ insert 3 𝔙, 36 * (v : ℝ) ≤ M ∧
      140000 * (2 * M ^ B₀) ^ (v + 5) * Real.exp (-M) ≤ 1 ∧ 22 * Real.exp (-M) * Cv v ≤ 1 :=
    (eventually_all_finset (insert 3 𝔙)).2 fun v _ =>
      (eventually_ge_atTop _).and ((transfer_ev_poly _ _ _).and (transfer_ev_exp _))
  exact (eventually_ge_atTop 10).and (h1.and h2)

end TransferLarge

/-- The transfer of (17.2) to the host (Section 17.2): for orders `𝔅`, `𝔙` and
constants `C_b`, `C_v`, `B₀ > 4000` and `M ≥ M₀`, primary squares that agree with the host on
their windows, with positive roots within `1/16` of `w` (`Im w = 1`) and (17.2) at `𝔅`,
`{3} ∪ 𝔙`, and a host positive root within `1/2` of `w` and within `e^{−Z^5}` (`Z = M^{100}`) of
the primary root of `a` on the `N_tile/3` neighbourhood of every tile `a`, give (17.2) on the
host at `𝔅`, `𝔙` with `C_b + 1` and `max(C_v + 1, 123(C_3 + 1))`. -/
theorem spatial_transfer (𝔅 𝔙 : Finset ℕ) (Cb Cv : ℕ → ℝ) (B₀ : ℝ) (hB₀ : 4000 < B₀) :
    ∃ M₀ : ℝ, 1 < M₀ ∧
      ∀ M : ℝ, M₀ ≤ M → ∀ (L : ℕ) [NeZero L] (k : ℕ), k = tileCount L (tileTarget M B₀) →
      4 ≤ k → ∀ (n : ℕ) [NeZero n], n = 6 * tileLen L k →
      ∀ K β : ℝ, 0 < β → β⁻¹ ≤ M ^ 100 → 1 ≤ K / β → K / β ≤ M ^ 100 →
      ∀ w : ℂ, w.im = 1 →
      ∀ (H : Matrix (Site L) (Site L) ℂ) (Hp : Fin k × Fin k → Matrix (Site n) (Site n) ℂ)
        (νp : Fin k × Fin k → Site n → ℂ),
      RealSym H → RangeLe H (M ^ 100) → RowSumLe H (M ^ 100) →
      (∀ a, RealSym (Hp a) ∧ RangeLe (Hp a) (M ^ 100) ∧ RowSumLe (Hp a) (M ^ 100)) →
      (∀ a x z, inWindow L k (a.1.val, a.2.val) x → inWindow L k (a.1.val, a.2.val) z →
        Hp a (primEmb L k n (a.1.val, a.2.val) x) (primEmb L k n (a.1.val, a.2.val) z) =
          H x z) →
      (∀ a, IsPositiveRoot (Hp a) 0 β (νp a) ∧ (∀ x, ‖νp a x - w‖ ≤ 1 / 16) ∧
        SpatialBounds (resp K β (Hp a) (νp a)) 𝔅 (insert 3 𝔙) Cb Cv) →
      ∀ ν : Site L → ℂ, IsPositiveRoot H 0 β ν → (∀ x, ‖ν x - w‖ ≤ 1 / 2) →
      (∀ (a : Fin k × Fin k) (x : Site L),
        NearTile L k (a.1.val, a.2.val) (tileLen L k / 3) x →
          ‖ν x - νp a (primEmb L k n (a.1.val, a.2.val) x)‖ ≤ Real.exp (-(M ^ 100) ^ 5)) →
      SpatialBounds (resp K β H ν) 𝔅 𝔙 (fun b => Cb b + 1)
        (fun v => max (Cv v + 1) (123 * (Cv 3 + 1))) := by
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.1 (transfer_eventually 𝔅 𝔙 Cv B₀)
  refine ⟨max M₁ 10, lt_of_lt_of_le (by norm_num) (le_max_right _ _), ?_⟩
  intro M hM L _ k hk hk4 n _ hn K β hβ hβZ hKβ1 hKβ2 w hw H Hp νp hH hHR hHS hHp hagree hprim
    ν hν hνw hloc
  obtain ⟨h10, hb, hv⟩ := hM₁ M (le_trans (le_max_left _ _) hM)
  have hM1 : 1 ≤ M := by linarith
  have hMX : M ≤ M ^ B₀ := by
    have := Real.rpow_le_rpow_of_exponent_le hM1 (show (1 : ℝ) ≤ B₀ by linarith)
    rwa [Real.rpow_one] at this
  have hN₀ : 1 ≤ tileTarget M B₀ := by
    have h1 : M ^ B₀ ≤ (⌈M ^ B₀⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (1 : ℝ) ≤ ⌈M ^ B₀⌉₊ := by linarith
    exact_mod_cast h2
  obtain ⟨hN1, -, hkL, hN4⟩ := tileLen_bounds hN₀ hk hk4
  have hNX : M ^ B₀ ≤ (tileLen L k : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hN1)
  have hNX2 : (tileLen L k : ℝ) ≤ 2 * M ^ B₀ := by
    have h1 : (4 * tileLen L k : ℝ) < 5 * tileTarget M B₀ := by exact_mod_cast hN4
    have h2 : (tileTarget M B₀ : ℝ) < M ^ B₀ + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hN4000 : M ^ 4000 ≤ (tileLen L k : ℝ) := by
    have h1 : M ^ (4000 : ℝ) ≤ M ^ B₀ := Real.rpow_le_rpow_of_exponent_le hM1 hB₀.le
    rw [show (4000 : ℝ) = ((4000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
    linarith
  have hpow : ∀ j : ℕ, (tileLen L k : ℝ) ^ j ≤ (2 * M ^ B₀) ^ j := fun j =>
    pow_le_pow_left₀ (Nat.cast_nonneg _) hNX2 j
  have hE := (Real.exp_pos (-M)).le
  exact transfer_main 𝔅 𝔙 Cb Cv M h10 L k hk4 hkL n hn hN4000
    (fun b hb' => ⟨(hb b hb').1, le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hpow _) (by norm_num)) hE) (hb b hb').2⟩)
    (fun v hv' => ⟨(hv v hv').1, le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hpow _) (by norm_num)) hE) (hv v hv').2.1, (hv v hv').2.2⟩)
    K β hβ hβZ hKβ1 hKβ2 w hw H Hp νp hH hHR hHS hHp hagree hprim ν hν hνw hloc

end Anderson2D.Host
