module

public import AndersonEdge.Layers.Array
public import AndersonEdge.Layers.Hop

/-!
# Paths in the fine regime

The chain of strides from the marked site to a pin at positive depth, the transmission of a reading
along it, and the last hop near the boundary of the layer, (50.4) [eq:P73]; §50.2
[sub:propagation-2].
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge.Layers

open Readings Pins

variable {N : ℕ} [NeZero N] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- A chain of `n` strides inside the radius `R`: the hop `s` has the spacing `b s` with
`ρ r^σ ≤ Cb b`, the length at most `b r^{-0.04}`, and room for a square of radius `K₀ b r^{0.06}`.
In the fine regime `σ = 3`, in the literal regime `σ = 0.08`. -/
structure StrideChain (Cb K₀ σ r R : ℝ) (p : Patch N κ) (n : ℕ) (pin : ℕ → κ)
    (b : ℕ → ℝ) : Prop where
  /-- The spacing. -/
  space : ∀ s < n, p.ρ * r ^ σ ≤ Cb * b s ∧ b s * r ^ (0.06 : ℝ) ≤ r ^ (-0.03 : ℝ)
  /-- The length of a hop. -/
  hop : ∀ s < n, ∀ x ∈ p.cell (pin s), ∀ y ∈ p.cell (pin (s + 1)),
    sdist p.h x y ≤ b s * r ^ (-0.04 : ℝ)
  /-- The room about the inner end of a hop. -/
  room : ∀ s < n, ∀ x, ∀ y ∈ p.cell (pin s), sdist p.h x y ≤ K₀ * (b s * r ^ (0.06 : ℝ)) →
    x ∈ p.regionOf (p.cellsIn R)
  /-- The pins are inside the radius. -/
  mem : ∀ s ≤ n, pin s ∈ p.cellsIn R

/-! ### The torus and the cells -/

section Geometry

private theorem finePath_cyc (x y : ZMod N) : cyclicDist x y = (x - y).valMinAbs.natAbs := by
  rw [ZMod.valMinAbs_natAbs_eq_min, cyclicDist, ← neg_sub x y, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

private theorem finePath_cyc_int (u v : ℤ) :
    cyclicDist (u : ZMod N) (v : ZMod N) ≤ (u - v).natAbs := by
  rw [finePath_cyc, ← Int.cast_sub]
  exact ZMod.natAbs_min_of_le_div_two N _ _ (ZMod.coe_valMinAbs _) (ZMod.natAbs_valMinAbs_le _)

private theorem finePath_torus (x y : Site N) :
    torusDist x y = max (x.1 - y.1).valMinAbs.natAbs (x.2 - y.2).valMinAbs.natAbs := by
  rw [torusDist, finePath_cyc, finePath_cyc]

omit [NeZero N] in
private theorem finePath_comm (h : ℝ) (x y : Site N) : sdist h x y = sdist h y x := by
  simp only [sdist, torusDist, cyclicDist, min_comm]

private theorem finePath_tri {h : ℝ} (hh : 0 < h) (x y z : Site N) :
    sdist h x z ≤ sdist h x y + sdist h y z := by
  have key : ∀ a b c : ZMod N, (a - c).valMinAbs.natAbs ≤
      (a - b).valMinAbs.natAbs + (b - c).valMinAbs.natAbs := fun a b c => by
    have h := ZMod.natAbs_valMinAbs_add_le (a - b) (b - c)
    rw [sub_add_sub_cancel] at h
    exact h.trans (Int.natAbs_add_le _ _)
  have h1 := key x.1 y.1 z.1
  have h2 := key x.2 y.2 z.2
  have h3 : torusDist x z ≤ torusDist x y + torusDist y z := by
    simp only [finePath_torus]
    omega
  have h4 : (torusDist x z : ℝ) ≤ torusDist x y + torusDist y z := by exact_mod_cast h3
  simp only [sdist]
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left h4 hh.le

omit [NeZero N] in
/-- Two sites of a rectangle of scale `ρ` are at distance at most `C ρ`. -/
private theorem finePath_diam {h ρ C : ℝ} (hh : 0 < h) {Q : Finset (Site N)} (hQ : IsBox h ρ C Q)
    {x y : Site N} (hx : x ∈ Q) (hy : y ∈ Q) : sdist h x y ≤ C * ρ := by
  obtain ⟨a, m₁, m₂, rfl, -, -, -, -, -, u1, -, u2⟩ := hQ
  have key : ∀ (c : ZMod N) (i j m : ℕ), i < m → j < m →
      cyclicDist (c + (i : ZMod N)) (c + (j : ZMod N)) ≤ m := by
    intro c i j m hi hj
    rw [cyclicDist, add_sub_add_left_eq_sub, add_sub_add_left_eq_sub]
    rcases le_total i j with hij | hij
    · rw [← Nat.cast_sub hij, ZMod.val_natCast]
      exact (min_le_right _ _).trans ((Nat.mod_le _ _).trans (by omega))
    · rw [← Nat.cast_sub hij, ZMod.val_natCast]
      exact (min_le_left _ _).trans ((Nat.mod_le _ _).trans (by omega))
  simp only [Packet.latBox, Finset.mem_image, Finset.mem_product, Finset.mem_range] at hx hy
  obtain ⟨i, ⟨i1, i2⟩, rfl⟩ := hx
  obtain ⟨j, ⟨j1, j2⟩, rfl⟩ := hy
  have h1 : (cyclicDist (a.1 + (i.1 : ZMod N)) (a.1 + (j.1 : ZMod N)) : ℝ) ≤ m₁ := by
    exact_mod_cast key a.1 _ _ _ i1 j1
  have h2 : (cyclicDist (a.2 + (i.2 : ZMod N)) (a.2 + (j.2 : ZMod N)) : ℝ) ≤ m₂ := by
    exact_mod_cast key a.2 _ _ _ i2 j2
  rw [sdist, torusDist, Nat.cast_max, mul_max_of_nonneg _ _ hh.le]
  exact max_le ((mul_le_mul_of_nonneg_left h1 hh.le).trans u1)
    ((mul_le_mul_of_nonneg_left h2 hh.le).trans u2)

omit [Fintype κ] [DecidableEq κ] in
private theorem finePath_rad (p : Patch N κ) (hh : 0 < p.h) (x y : Site N) :
    p.radOf x ≤ sdist p.h x y + p.radOf y :=
  finePath_tri hh x y 0

omit [DecidableEq κ] in
private theorem finePath_mem_in {p : Patch N κ} {R : ℝ} {l : κ} :
    l ∈ p.cellsIn R ↔ ∀ x ∈ p.cell l, p.radOf x ≤ R := by
  classical
  rw [Patch.cellsIn, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]

omit [Fintype κ] [DecidableEq κ] in
/-- A cell has a site. -/
private theorem finePath_cell {C η : ℝ} {p : Patch N κ} (hp : IsPatch C η p) (l : κ) :
    (p.cell l).Nonempty := by
  obtain ⟨a, m₁, m₂, e, h1, h2, -⟩ := hp.box l
  rw [e, Packet.latBox]
  exact ((Finset.nonempty_range_iff.2 (by omega)).product
    (Finset.nonempty_range_iff.2 (by omega))).image _

omit [Fintype κ] [DecidableEq κ] in
/-- A site lies in one cell. -/
private theorem finePath_cell_unique {C η : ℝ} {p : Patch N κ} (hp : IsPatch C η p) {l m : κ}
    {x : Site N} (hl : x ∈ p.cell l) (hm : x ∈ p.cell m) : l = m := by
  by_contra h
  exact Finset.disjoint_left.1 (hp.disj l m h) hl hm

omit [DecidableEq κ] in
/-- The sites of radius at most `R - C ρ` lie in cells inside the radius `R`. -/
private theorem finePath_region {C Cg Cn r k R S : ℝ} {p : Patch N κ} (h : IsSquare C Cg Cn r k p)
    {x : Site N} (h1 : p.radOf x ≤ S) (h2 : S ≤ 75 * Real.sqrt r) (h3 : S + C * p.ρ ≤ R) :
    x ∈ p.regionOf (p.cellsIn R) := by
  obtain ⟨l, -, hl⟩ := h.lower x (h1.trans h2)
  refine ⟨l, finePath_mem_in.2 fun y hy => ?_, hl⟩
  have hh := h.patch.mesh_pos
  linarith [finePath_rad p hh y x, finePath_diam hh (h.patch.box l) hy hl]

omit [DecidableEq κ] in
/-- The fine alternative of the two regimes. -/
private theorem finePath_scale {C Cg Cn r k : ℝ} {p : Patch N κ} (h : IsSquare C Cg Cn r k p)
    (hl : ¬ p.IsLiteral) : p.ρ = r ^ (-20 : ℝ) := by
  rcases h.regime with h1 | h1
  exacts [h1.1, absurd h1.1 hl]

/-- The segment from the marked site to a site `x`, parametrized by the radius, with its points
rounded to sites. -/
private theorem finePath_segment {h : ℝ} (hh : 0 < h) (x : Site N) : ∃ z : ℝ → Site N, z 0 = 0 ∧
    z (sdist h x 0) = x ∧ (∀ τ, 0 ≤ τ → sdist h (z τ) 0 ≤ τ + h) ∧
    ∀ τ τ', τ ≤ τ' → sdist h (z τ) (z τ') ≤ τ' - τ + h := by
  obtain ⟨m, hm⟩ : ∃ m, m = sdist h x 0 := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℤ, u = x.1.valMinAbs := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℤ, v = x.2.valMinAbs := ⟨_, rfl⟩
  have hmu : m = h * (max u.natAbs v.natAbs : ℕ) := by
    rw [hm, sdist, finePath_torus, hu, hv]
    simp
  have hm0 : 0 ≤ m := by rw [hmu]; positivity
  have abs_le_m : ∀ a : ℤ, a.natAbs ≤ max u.natAbs v.natAbs → h * |(a : ℝ)| ≤ m := fun a ha => by
    rw [hmu, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast ha) hh.le
  -- one coordinate
  have step : ∀ a : ℤ, h * |(a : ℝ)| ≤ m → ∀ τ τ' : ℝ, τ ≤ τ' →
      h * ((round (τ / m * a) - round (τ' / m * a)).natAbs : ℝ) ≤ τ' - τ + h := by
    intro a ha τ τ' hτ
    have h1 := abs_le.1 (abs_sub_round (τ / m * a))
    have h2 := abs_le.1 (abs_sub_round (τ' / m * a))
    have h3 : h * |τ / m * a - τ' / m * a| ≤ τ' - τ := by
      rcases hm0.eq_or_lt with h0 | h0
      · rw [← h0]
        simpa using hτ
      · have e : τ / m * a - τ' / m * a = (τ - τ') / m * a := by ring
        rw [e, abs_mul, abs_div, abs_of_pos h0, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hτ)]
        calc h * ((τ' - τ) / m * |(a : ℝ)|) = (τ' - τ) * (h * |(a : ℝ)|) / m := by ring
          _ ≤ (τ' - τ) * m / m := by
              have := sub_nonneg.2 hτ
              gcongr
          _ = _ := by field_simp
    have h4 : ((round (τ / m * a) - round (τ' / m * a)).natAbs : ℝ) ≤
        |τ / m * a - τ' / m * a| + 1 := by
      rw [← Int.cast_natCast (R := ℝ), ← Int.abs_eq_natAbs, Int.cast_abs, Int.cast_sub]
      have h5 := abs_le.1 (le_refl |τ / m * a - τ' / m * a|)
      exact abs_le.2 ⟨by linarith [h1.1, h1.2, h2.1, h2.2], by linarith [h1.1, h1.2, h2.1, h2.2]⟩
    calc _ ≤ h * (|τ / m * a - τ' / m * a| + 1) := mul_le_mul_of_nonneg_left h4 hh.le
      _ ≤ _ := by linarith
  have hu' := abs_le_m u (le_max_left _ _)
  have hv' := abs_le_m v (le_max_right _ _)
  obtain ⟨z, hz⟩ : ∃ z : ℝ → Site N, z = fun τ =>
      (((round (τ / m * u) : ℤ) : ZMod N), ((round (τ / m * v) : ℤ) : ZMod N)) := ⟨_, rfl⟩
  have z0 : z 0 = 0 := by
    rw [hz]
    simp
  have far : ∀ τ τ', τ ≤ τ' → sdist h (z τ) (z τ') ≤ τ' - τ + h := fun τ τ' hτ => by
    rw [hz, sdist, torusDist, Nat.cast_max, mul_max_of_nonneg _ _ hh.le]
    exact max_le
      ((mul_le_mul_of_nonneg_left (by exact_mod_cast finePath_cyc_int _ _) hh.le).trans
        (step u hu' τ τ' hτ))
      ((mul_le_mul_of_nonneg_left (by exact_mod_cast finePath_cyc_int _ _) hh.le).trans
        (step v hv' τ τ' hτ))
  refine ⟨z, z0, ?_, fun τ hτ => ?_, far⟩
  · have key : ∀ a : ℤ, h * |(a : ℝ)| ≤ m → round (m / m * a) = a := fun a ha => by
      rcases hm0.eq_or_lt with h0 | h0
      · rw [← h0] at ha
        have h1 : |(a : ℝ)| ≤ 0 := by
          by_contra h2
          linarith [mul_pos hh (not_le.1 h2)]
        have h2 : (a : ℝ) = 0 := abs_eq_zero.1 (le_antisymm h1 (abs_nonneg _))
        rw [h2, mul_zero, round_zero]
        exact_mod_cast h2.symm
      · rw [div_self h0.ne', one_mul, round_intCast]
    rw [← hm, hz]
    refine Prod.ext ?_ ?_ <;> dsimp only
    · rw [key u hu', hu, ZMod.coe_valMinAbs]
    · rw [key v hv', hv, ZMod.coe_valMinAbs]
  · have h1 := far 0 τ hτ
    rw [z0, sub_zero] at h1
    rwa [finePath_comm]

end Geometry

/-! ### The strides -/

/-- A walk from `0` to `d < R` with steps `min x (y D)` at the remaining depth `D`: the depth
decreases linearly or geometrically. -/
private theorem finePath_walk {d R x y : ℝ} (hd : 0 ≤ d) (hR : d < R) (hx : 0 < x) (hy : 0 < y)
    (hy1 : y < 1) : ∃ τ : ℕ → ℝ, τ 0 = 0 ∧ (∀ s, 0 ≤ τ s ∧ τ s ≤ d) ∧
    (∀ s, τ s ≤ τ (s + 1) ∧ τ (s + 1) - τ s ≤ min x ((R - τ s) * y)) ∧
    ∀ s : ℕ, R / x + Real.log (R / (R - d)) / y ≤ s → τ s = d := by
  obtain ⟨τ, h0, hs⟩ : ∃ τ : ℕ → ℝ, τ 0 = 0 ∧
      ∀ s, τ (s + 1) = min d (τ s + min x ((R - τ s) * y)) :=
    ⟨fun s => Nat.rec 0 (fun _ t => min d (t + min x ((R - t) * y))) s, rfl, fun s => rfl⟩
  have hle : ∀ s, τ s ≤ d := fun s => by
    cases s with
    | zero => rw [h0]; exact hd
    | succ s => rw [hs]; exact min_le_left _ _
  have hstep : ∀ s, 0 < min x ((R - τ s) * y) := fun s =>
    lt_min hx (mul_pos (by linarith [hle s]) hy)
  have hmono : ∀ s, τ s ≤ τ (s + 1) := fun s => by
    rw [hs]
    exact le_min (hle s) (by linarith [hstep s])
  have hnn : ∀ s, 0 ≤ τ s := fun s => by
    induction s with
    | zero => rw [h0]
    | succ s ih => exact ih.trans (hmono s)
  refine ⟨τ, h0, fun s => ⟨hnn s, hle s⟩, fun s => ⟨hmono s, ?_⟩, ?_⟩
  · rw [hs]
    linarith [min_le_right d (τ s + min x ((R - τ s) * y))]
  have hR0 : 0 < R := hd.trans_lt hR
  have count : ∀ s : ℕ, τ s = d ∨ (s : ℝ) ≤ τ s / x + Real.log (R / (R - τ s)) / y := by
    intro s
    induction s with
    | zero =>
      right
      rw [h0]
      simp [hR0.ne']
    | succ s ih =>
      rcases le_or_gt d (τ s + min x ((R - τ s) * y)) with h1 | h1
      · left
        rw [hs, min_eq_left h1]
      have e : τ (s + 1) = τ s + min x ((R - τ s) * y) := by rw [hs, min_eq_right h1.le]
      have h2 : (s : ℝ) ≤ τ s / x + Real.log (R / (R - τ s)) / y := by
        rcases ih with h3 | h3
        · linarith [hstep s]
        · exact h3
      right
      have hD : 0 < R - τ s := by linarith [hle s]
      have hD' : 0 < R - τ (s + 1) := by linarith [hle (s + 1)]
      have l1 : Real.log (R / (R - τ s)) = Real.log R - Real.log (R - τ s) :=
        Real.log_div hR0.ne' hD.ne'
      have l2 : Real.log (R / (R - τ (s + 1))) = Real.log R - Real.log (R - τ (s + 1)) :=
        Real.log_div hR0.ne' hD'.ne'
      push_cast
      rw [l1] at h2
      rw [l2]
      rcases min_cases x ((R - τ s) * y) with ⟨h3, -⟩ | ⟨h3, -⟩
      · have h4 : Real.log (R - τ (s + 1)) ≤ Real.log (R - τ s) :=
          Real.log_le_log hD' (by linarith [hmono s])
        have h5 : τ (s + 1) / x = τ s / x + 1 := by
          rw [e, h3]
          field_simp
        have h6 : (Real.log R - Real.log (R - τ s)) / y ≤
            (Real.log R - Real.log (R - τ (s + 1))) / y := by gcongr
        linarith
      · have h4 : R - τ (s + 1) = (R - τ s) * (1 - y) := by
          rw [e, h3]
          ring
        have h5 : Real.log (R - τ (s + 1)) ≤ Real.log (R - τ s) - y := by
          rw [h4, Real.log_mul hD.ne' (by linarith)]
          linarith [Real.log_le_sub_one_of_pos (show 0 < 1 - y by linarith)]
        have h6 : (Real.log R - Real.log (R - τ s)) / y + 1 ≤
            (Real.log R - Real.log (R - τ (s + 1))) / y := by
          rw [div_add_one hy.ne']
          gcongr
          linarith
        have h7 : τ s / x ≤ τ (s + 1) / x := by
          have := hmono s
          gcongr
        linarith
  intro s hs'
  by_contra hne
  have h1 := (count s).resolve_left hne
  have h2 : τ s < d := lt_of_le_of_ne (hle s) hne
  have h3 : τ s / x < R / x := by
    gcongr
    linarith
  have h4 : Real.log (R / (R - τ s)) / y ≤ Real.log (R / (R - d)) / y := by
    have h5 : 0 < R - d := by linarith
    have h6 : 0 < R - τ s := by linarith
    gcongr
  linarith

/-! ### Large values of `r` -/

section Large

open Filter Topology Asymptotics

private theorem finePath_rpow_lt {a b : ℝ} (h : a < b) :
    (fun r : ℝ => r ^ a) =o[atTop] fun r : ℝ => r ^ b := by
  refine isLittleO_of_tendsto' ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with r hr h0
    exact absurd h0 (Real.rpow_pos_of_pos hr b).ne'
  · refine (tendsto_rpow_neg_atTop (sub_pos.2 h)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    rw [← Real.rpow_sub hr, neg_sub]

private theorem finePath_const_lt (a : ℝ) {b : ℝ} (hb : 0 < b) :
    (fun _ : ℝ => a) =o[atTop] fun r : ℝ => r ^ b :=
  (isLittleO_const_left).2 (Or.inr (tendsto_norm_atTop_atTop.comp (tendsto_rpow_atTop hb)))

/-- A power times a function of lower order. -/
private theorem finePath_mul_lt {f : ℝ → ℝ} {a b c : ℝ} (hc : a + b = c)
    (hf : f =o[atTop] fun r : ℝ => r ^ b) :
    (fun r : ℝ => r ^ a * f r) =o[atTop] fun r : ℝ => r ^ c := by
  refine ((isBigO_refl (fun r : ℝ => r ^ a) atTop).mul_isLittleO hf).congr' .rfl ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [← Real.rpow_add hr, hc]

/-- A bound from the lower order of the left side. -/
private theorem finePath_bound {f : ℝ → ℝ} {b η : ℝ} (hη : 0 < η)
    (hf : f =o[atTop] fun r : ℝ => r ^ b) : ∀ᶠ r : ℝ in atTop, f r ≤ η * r ^ b := by
  filter_upwards [hf.bound hη, eventually_gt_atTop 0] with r h1 hr
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hr.le _)] at h1
  exact (Real.le_norm_self _).trans h1

/-- The number of strides: `r^{0.65}` in the interior and `r^{0.11} log r` near a face, against
`r^{0.66}`. -/
private theorem finePath_count (K₀ : ℝ) : ∀ᶠ r : ℝ in atTop,
    140 * K₀ * r ^ (0.65 : ℝ) + 2 * K₀ * (r ^ (0.11 : ℝ) * (Real.log 700 + 2.65 * Real.log r)) +
      1 ≤ r ^ (0.66 : ℝ) := by
  have h1 : (fun r : ℝ => Real.log 700 + 2.65 * Real.log r) =o[atTop] fun r : ℝ => r ^ (0.55 : ℝ) :=
    (finePath_const_lt _ (by norm_num)).add
      ((isLittleO_log_rpow_atTop (by norm_num)).const_mul_left _)
  have h := finePath_bound one_pos ((((finePath_rpow_lt (a := 0.65) (b := 0.66)
    (by norm_num)).const_mul_left (140 * K₀)).add ((finePath_mul_lt (a := 0.11) (c := 0.66)
      (by norm_num) h1).const_mul_left (2 * K₀))).add (finePath_const_lt 1 (by norm_num)))
  filter_upwards [h] with r hr
  linarith

end Large

/-- The fine path: at most `r^{0.66}` strides to each pin of depth at least `r^{-2.15}/10`. -/
theorem exists_fine_path : ∀ C Cg Cn K₀ : ℝ, 1 ≤ C → 1 ≤ Cg → 1 ≤ Cn → 1 ≤ K₀ →
    ∃ r₀ : ℝ, ∀ (r k : ℝ) (N : ℕ) [NeZero N] (κ : Type) [Fintype κ] [DecidableEq κ] (p : Patch N κ)
    (R : ℝ) (j : κ), r₀ ≤ r → IsSquare C Cg Cn r k p → ¬ p.IsLiteral → 60 * Real.sqrt r ≤ R →
    R ≤ 70 * Real.sqrt r → j ∈ p.cellsIn (R - r ^ (-2.15 : ℝ) / 10) →
    ∃ (n : ℕ) (pin : ℕ → κ) (b : ℕ → ℝ), StrideChain 1 K₀ 3 r R p n pin b ∧ 1 ≤ n ∧
      (n : ℝ) ≤ r ^ (0.66 : ℝ) ∧ 0 ∈ p.cell (pin 0) ∧ pin n = j := by
  intro C Cg Cn K₀ hC _ _ hK
  obtain ⟨r₁, L⟩ := Filter.eventually_atTop.1 ((finePath_count K₀).and
    ((tendsto_rpow_atTop (show (0 : ℝ) < 0.01 by norm_num)).eventually_ge_atTop 2))
  refine ⟨max r₁ (200 * C * K₀), ?_⟩
  intro r k N _ κ _ _ p R j hr hsq hl hR hR' hj
  obtain ⟨g1, g2⟩ := max_le_iff.1 hr
  obtain ⟨Lc, L2⟩ := L r g1
  have hCK : 1 ≤ C * K₀ := by nlinarith
  have r100 : 100 ≤ r := by linarith
  have r0 : 0 < r := by linarith
  have r1 : 1 ≤ r := by linarith
  have rp : ∀ s : ℝ, 0 < r ^ s := fun s => Real.rpow_pos_of_pos r0 s
  have ra : ∀ s t : ℝ, r ^ s * r ^ t = r ^ (s + t) := fun s t => (Real.rpow_add r0 s t).symm
  have mono : ∀ {s t : ℝ}, s ≤ t → r ^ s ≤ r ^ t := fun h =>
    Real.rpow_le_rpow_of_exponent_le r1 h
  have hs1 : 1 ≤ Real.sqrt r := Real.one_le_sqrt.2 r1
  have hp := hsq.patch
  have hh := hp.mesh_pos
  have hhρ := hp.mesh_le
  have hρ0 : 0 < p.ρ := hh.trans_le hhρ
  have hρ := finePath_scale hsq hl
  have hC0 : 0 < C := by linarith
  have hK0 : 0 < K₀ := by linarith
  -- the scale of the cells is negligible
  have small : 200 * (C * K₀) * p.ρ ≤ r ^ (-3 : ℝ) := by
    calc _ ≤ r * r ^ (-20 : ℝ) := by rw [hρ]; gcongr; linarith
      _ = r ^ (-19 : ℝ) := by
          nth_rewrite 1 [← Real.rpow_one r]
          rw [ra]
          norm_num
      _ ≤ _ := mono (by norm_num)
  have hCρ : p.ρ ≤ C * p.ρ := le_mul_of_one_le_left hρ0.le hC
  have hCKρ : C * p.ρ ≤ C * K₀ * p.ρ := by
    have h := le_mul_of_one_le_right hC0.le hK
    gcongr
  have r3a : r ^ (-3 : ℝ) ≤ r ^ (-2.26 : ℝ) := mono (by norm_num)
  have r3b : r ^ (-3 : ℝ) ≤ r ^ (-2.15 : ℝ) := mono (by norm_num)
  -- the segment
  obtain ⟨xj, hxj⟩ := finePath_cell hp j
  obtain ⟨d, hd⟩ : ∃ d, d = p.radOf xj := ⟨_, rfl⟩
  have hdR : d ≤ R - r ^ (-2.15 : ℝ) / 10 := hd ▸ finePath_mem_in.1 hj xj hxj
  have hd0 : 0 ≤ d := by
    rw [hd, Patch.radOf, sdist]
    positivity
  obtain ⟨z, z0, zd, zr, zz⟩ := finePath_segment hh xj
  replace zd : z d = xj := hd ▸ zd
  -- the cells of its points
  have hcell : ∀ τ : ℝ, ∃ l, 0 ≤ τ → τ ≤ d → z τ ∈ p.cell l := fun τ => by
    by_cases h : 0 ≤ τ ∧ τ ≤ d
    · have h1 : p.radOf (z τ) ≤ τ + p.h := zr τ h.1
      obtain ⟨l, -, hl⟩ := hsq.lower (z τ) (by
        linarith [h.2, hp.scale_le, rp (-2.15)])
      exact ⟨l, fun _ _ => hl⟩
    · exact ⟨j, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose c hc using hcell
  -- the walk
  obtain ⟨q, hq⟩ : ∃ q, q = (2 * K₀)⁻¹ := ⟨_, rfl⟩
  have hq0 : 0 < q := hq ▸ by positivity
  have hqK : K₀ * q = 1 / 2 := by rw [hq]; field_simp
  have hq1 : q ≤ 1 / 2 := by nlinarith
  obtain ⟨τ, t0, tr, ts, te⟩ := finePath_walk hd0 (show d < R by linarith [rp (-2.15)])
    (mul_pos hq0 (rp (-0.15))) (mul_pos hq0 (rp (-0.11)))
    (by
      have : r ^ (-0.11 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos r1 (by norm_num)
      nlinarith [rp (-0.11)])
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℝ, b = fun s =>
    q * min (r ^ (-0.10 : ℝ)) ((R - τ s) * r ^ (-0.06 : ℝ)) := ⟨_, rfl⟩
  have depth : ∀ s, r ^ (-2.15 : ℝ) / 10 ≤ R - τ s := fun s => by linarith [(tr s).2]
  -- the bounds of `b`
  have b_low : ∀ s, q * r ^ (-2.21 : ℝ) / 10 ≤ b s := fun s => by
    have h1 : r ^ (-2.21 : ℝ) / 10 ≤ min (r ^ (-0.10 : ℝ)) ((R - τ s) * r ^ (-0.06 : ℝ)) := by
      refine le_min ?_ ?_
      · have : r ^ (-2.21 : ℝ) ≤ r ^ (-0.10 : ℝ) := mono (by norm_num)
        linarith [rp (-2.21)]
      · have : r ^ (-2.21 : ℝ) / 10 = r ^ (-2.15 : ℝ) / 10 * r ^ (-0.06 : ℝ) := by
          rw [div_mul_eq_mul_div, ra]
          norm_num
        rw [this]
        exact mul_le_mul_of_nonneg_right (depth s) (rp _).le
    rw [hb, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h1 hq0.le
  have hb0 : ∀ s, 0 < b s := fun s =>
    lt_of_lt_of_le (by have := rp (-2.21); positivity) (b_low s)
  have b_step : ∀ s, τ (s + 1) - τ s ≤ b s * r ^ (-0.05 : ℝ) := fun s => by
    refine (ts s).2.trans (le_of_eq ?_)
    have e1 : r ^ (-0.15 : ℝ) = r ^ (-0.10 : ℝ) * r ^ (-0.05 : ℝ) := by rw [ra]; norm_num
    have e2 : r ^ (-0.11 : ℝ) = r ^ (-0.06 : ℝ) * r ^ (-0.05 : ℝ) := by rw [ra]; norm_num
    have e3 : (R - τ s) * (q * r ^ (-0.11 : ℝ)) = q * ((R - τ s) * r ^ (-0.11 : ℝ)) := by ring
    rw [hb, e3, ← mul_min_of_nonneg _ _ hq0.le, e1, e2, ← mul_assoc (R - τ s),
      ← min_mul_of_nonneg _ _ (rp (-0.05)).le, mul_assoc]
  have b_room : ∀ s, K₀ * (b s * r ^ (0.06 : ℝ)) ≤ (R - τ s) / 2 := fun s => by
    calc _ ≤ K₀ * (q * ((R - τ s) * r ^ (-0.06 : ℝ)) * r ^ (0.06 : ℝ)) := by
          have h1 := min_le_right (r ^ (-0.10 : ℝ)) ((R - τ s) * r ^ (-0.06 : ℝ))
          have h2 := rp 0.06
          rw [hb]
          dsimp only
          gcongr
      _ = K₀ * q * (R - τ s) * (r ^ (-0.06 : ℝ) * r ^ (0.06 : ℝ)) := by ring
      _ = _ := by
          rw [hqK, ra, neg_add_cancel, Real.rpow_zero]
          ring
  have hcz : ∀ s, z (τ s) ∈ p.cell (c (τ s)) := fun s => hc _ (tr s).1 (tr s).2
  have near : ∀ s, ∀ x ∈ p.cell (c (τ s)), sdist p.h x (z (τ s)) ≤ C * p.ρ := fun s x hx =>
    finePath_diam hh (hp.box _) hx (hcz s)
  have hrad : ∀ s, p.radOf (z (τ s)) ≤ τ s + p.h := fun s => zr _ (tr s).1
  have hρs : 6 * (C * p.ρ) ≤ r ^ (-2.15 : ℝ) / 20 := by
    linarith
  have hρb : ∀ s, 3 * (C * p.ρ) ≤ b s * r ^ (-0.05 : ℝ) := fun s => by
    have h1 : q * r ^ (-2.26 : ℝ) / 10 ≤ b s * r ^ (-0.05 : ℝ) := by
      calc _ = q * r ^ (-2.21 : ℝ) / 10 * r ^ (-0.05 : ℝ) := by
            rw [show (-2.26 : ℝ) = -2.21 + -0.05 by norm_num, Real.rpow_add r0]
            ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (b_low s) (rp _).le
    refine le_trans ?_ h1
    have h2 : 200 * (C * K₀) * p.ρ ≤ r ^ (-2.26 : ℝ) := small.trans r3a
    calc 3 * (C * p.ρ) ≤ 10 * (C * p.ρ) := by linarith [mul_pos hC0 hρ0]
      _ = q * (200 * (C * K₀) * p.ρ) / 10 := by
          rw [hq]
          field_simp
          norm_num
      _ ≤ _ := by gcongr
  obtain ⟨n, hn⟩ : ∃ n, n = ⌊r ^ (0.66 : ℝ)⌋₊ := ⟨_, rfl⟩
  have hn1 : r ^ (0.66 : ℝ) - 1 ≤ n := by
    rw [hn]
    linarith [Nat.lt_floor_add_one (r ^ (0.66 : ℝ))]
  have hnd : τ n = d := by
    refine te n (le_trans ?_ hn1)
    have h1 : R / (q * r ^ (-0.15 : ℝ)) ≤ 140 * K₀ * r ^ (0.65 : ℝ) := by
      rw [div_le_iff₀ (mul_pos hq0 (rp _))]
      calc R ≤ 70 * r ^ (0.5 : ℝ) := by
            rw [show (0.5 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
            exact hR'
        _ = 140 * (K₀ * q) * (r ^ (0.65 : ℝ) * r ^ (-0.15 : ℝ)) := by
            rw [hqK, ra]
            norm_num
        _ = _ := by ring
    have h2 : Real.log (R / (R - d)) ≤ Real.log 700 + 2.65 * Real.log r := by
      rw [← Real.log_rpow r0, ← Real.log_mul (by norm_num) (rp _).ne']
      have h3 : 0 < R - d := by linarith [rp (-2.15)]
      refine Real.log_le_log (div_pos (by linarith) h3) ?_
      rw [div_le_iff₀ h3]
      calc R ≤ 70 * r ^ (0.5 : ℝ) := by
            rw [show (0.5 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
            exact hR'
        _ = 700 * r ^ (2.65 : ℝ) * (r ^ (-2.15 : ℝ) / 10) := by
            rw [show 700 * r ^ (2.65 : ℝ) * (r ^ (-2.15 : ℝ) / 10) =
              70 * (r ^ (2.65 : ℝ) * r ^ (-2.15 : ℝ)) by ring, ra]
            norm_num
        _ ≤ _ := by
            have := rp 2.65
            gcongr
            linarith
    have h3 : Real.log (R / (R - d)) / (q * r ^ (-0.11 : ℝ)) ≤
        2 * K₀ * (r ^ (0.11 : ℝ) * (Real.log 700 + 2.65 * Real.log r)) := by
      rw [div_le_iff₀ (mul_pos hq0 (rp _))]
      calc _ ≤ _ := h2
        _ = 2 * (K₀ * q) * (r ^ (0.11 : ℝ) * r ^ (-0.11 : ℝ)) *
            (Real.log 700 + 2.65 * Real.log r) := by
            rw [hqK, ra, add_neg_cancel, Real.rpow_zero]
            ring
        _ = _ := by ring
    linarith
  refine ⟨n, fun s => c (τ s), b, ⟨fun s _ => ⟨?_, ?_⟩, fun s _ x hx y hy => ?_,
    fun s _ x y hy hxy => ?_, fun s _ => ?_⟩, ?_, ?_, ?_, ?_⟩
  · -- the spacing
    rw [one_mul]
    have h1 : q * r ^ (-2.21 : ℝ) / 10 ≤ b s := b_low s
    refine le_trans ?_ h1
    have h2 : 20 * K₀ * r ^ (-17 : ℝ) ≤ r ^ (-2.21 : ℝ) := by
      calc _ ≤ r * r ^ (-17 : ℝ) := by
            gcongr
            nlinarith
        _ = r ^ (-16 : ℝ) := by
            nth_rewrite 1 [← Real.rpow_one r]
            rw [ra]
            norm_num
        _ ≤ _ := mono (by norm_num)
    calc p.ρ * r ^ (3 : ℝ) = r ^ (-17 : ℝ) := by rw [hρ, ra]; norm_num
      _ = q * (20 * K₀ * r ^ (-17 : ℝ)) / 10 := by
          rw [show q * (20 * K₀ * r ^ (-17 : ℝ)) / 10 = 2 * (K₀ * q) * r ^ (-17 : ℝ) by ring, hqK]
          ring
      _ ≤ _ := by gcongr
  · -- the radius of the square
    calc b s * r ^ (0.06 : ℝ) ≤ 1 / 2 * r ^ (-0.10 : ℝ) * r ^ (0.06 : ℝ) := by
          have h1 := min_le_left (r ^ (-0.10 : ℝ)) ((R - τ s) * r ^ (-0.06 : ℝ))
          have h2 := rp 0.06
          rw [hb]
          dsimp only
          have h3 : 0 ≤ min (r ^ (-0.10 : ℝ)) ((R - τ s) * r ^ (-0.06 : ℝ)) :=
            le_min (rp _).le (mul_nonneg (by linarith [depth s, rp (-2.15)]) (rp _).le)
          gcongr
      _ = 1 / 2 * r ^ (-0.04 : ℝ) := by rw [mul_assoc, ra]; norm_num
      _ ≤ 1 * r ^ (-0.03 : ℝ) := by
          have := rp (-0.04)
          gcongr
          · norm_num
          · norm_num
      _ = _ := one_mul _
  · -- the length
    have h1 := near s x hx
    have h2 := near (s + 1) y hy
    rw [finePath_comm] at h2
    have h3 := zz _ _ (ts s).1
    have h4 := finePath_tri hh x (z (τ s)) y
    have h5 := finePath_tri hh (z (τ s)) (z (τ (s + 1))) y
    have h6 : 2 * (b s * r ^ (-0.05 : ℝ)) ≤ b s * r ^ (-0.04 : ℝ) := by
      have e : r ^ (-0.04 : ℝ) = r ^ (0.01 : ℝ) * r ^ (-0.05 : ℝ) := by rw [ra]; norm_num
      rw [e]
      have := mul_pos (hb0 s) (rp (-0.05))
      nlinarith
    linarith [b_step s, hρb s]
  · -- the room
    have h1 := near s y hy
    have h2 := finePath_rad p hh x y
    have h3 := finePath_rad p hh y (z (τ s))
    have h4 := b_room s
    have h5 := depth s
    have h6 := hrad s
    refine finePath_region hsq (S := R - C * p.ρ) (by linarith) ?_ (by linarith)
    linarith [mul_pos hC0 hρ0]
  · rw [finePath_mem_in]
    intro x hx
    have h1 := near s x hx
    have h2 := finePath_rad p hh x (z (τ s))
    linarith [depth s, hrad s, rp (-2.15)]
  · rw [hn, Nat.one_le_floor_iff]
    exact Real.one_le_rpow r1 (by norm_num)
  · rw [hn]
    exact Nat.floor_le (rp _).le
  · have h1 := hcz 0
    rw [t0, z0] at h1
    dsimp only
    rwa [t0]
  · have h1 := hcz n
    rw [hnd, zd] at h1
    dsimp only
    rw [hnd]
    exact finePath_cell_unique hp h1 hxj

/-! ### Norms of the compression -/

section Norms

open Matrix
open Anderson2D.Boundary (vecSq)
open scoped Matrix.Norms.L2Operator

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

omit [DecidableEq V] in
private theorem finePath_vecSq (v : V → ℂ) : vecSq v = ‖WithLp.toLp 2 v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, vecSq]

/-- The response to a source is bounded by the height. -/
private theorem finePath_response {ε : ℝ} (hε : 0 < ε) {A : Matrix V V ℂ}
    (hA : HasHeight ε A) (J : Matrix V ι ℝ) {z : ι → ℂ} (hz : ∀ m, (z m).im ≤ 0)
    (u : V → ℂ) : vecSq (arrG A J z *ᵥ u) ≤ ε⁻¹ ^ 2 * vecSq u := by
  have h1 := (arr_isUnit hε hA J hz).2
  have h2 := (Matrix.l2_opNorm_mulVec (arrG A J z) (WithLp.toLp 2 u)).trans
    (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
  rw [finePath_vecSq, finePath_vecSq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h2 2

omit [Fintype ι] in
/-- The part of a column in `P` is bounded by the block on `P`. -/
private theorem finePath_column (Y : Matrix ι ι ℂ) {P : Finset ι} {j : ι} (hj : j ∈ P) :
    ∑ l ∈ P, ‖Y l j‖ ^ 2 ≤ ‖blkOn Y P P‖ ^ 2 := by
  have h1 := Matrix.l2_opNorm_mulVec (blkOn Y P P)
    (WithLp.toLp 2 (Pi.single (⟨j, hj⟩ : P) (1 : ℂ)))
  have h2 : ‖WithLp.toLp 2 (blkOn Y P P *ᵥ Pi.single ⟨j, hj⟩ 1)‖ ^ 2 = ∑ l ∈ P, ‖Y l j‖ ^ 2 := by
    rw [← finePath_vecSq, vecSq, Matrix.mulVec_single_one]
    exact Finset.sum_coe_sort P fun l => ‖Y l j‖ ^ 2
  rw [← h2]
  refine pow_le_pow_left₀ (norm_nonneg _) (h1.trans_eq ?_) 2
  rw [PiLp.toLp_single, PiLp.norm_single, norm_one, mul_one]

omit [Fintype ι] in
/-- A smaller block has a smaller norm. -/
private theorem finePath_blk_mono (Y : Matrix ι ι ℂ) {K P : Finset ι} (hK : K ⊆ P) :
    ‖blkOn Y K K‖ ≤ ‖blkOn Y P P‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  obtain ⟨u, hu⟩ : ∃ u : ι → ℂ, u = fun l => if h : l ∈ K then x ⟨l, h⟩ else 0 := ⟨_, rfl⟩
  have hux : ∀ l : K, u l = x l := fun l => by rw [hu]; simp
  have hu0 : ∀ l ∉ K, u l = 0 := fun l hl => by rw [hu]; simp [hl]
  have e1 : ‖WithLp.toLp 2 (fun l : P => u l)‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    calc ∑ l : P, ‖u l‖ ^ 2 = ∑ l ∈ P, ‖u l‖ ^ 2 := Finset.sum_coe_sort P fun l => ‖u l‖ ^ 2
      _ = ∑ l ∈ K, ‖u l‖ ^ 2 := (Finset.sum_subset hK fun l _ hl => by simp [hu0 l hl]).symm
      _ = ∑ l : K, ‖u l‖ ^ 2 := (Finset.sum_coe_sort K fun l => ‖u l‖ ^ 2).symm
      _ = _ := Finset.sum_congr rfl fun l _ => by rw [hux]
  have e2 : ∀ i : ι, ∑ l : K, Y i l * x l = ∑ l : P, Y i l * u l := fun i => by
    calc _ = ∑ l : K, Y i l * u l := Finset.sum_congr rfl fun l _ => by rw [hux]
      _ = ∑ l ∈ K, Y i l * u l := Finset.sum_coe_sort K fun l => Y i l * u l
      _ = ∑ l ∈ P, Y i l * u l := Finset.sum_subset hK fun l _ hl => by simp [hu0 l hl]
      _ = _ := (Finset.sum_coe_sort P fun l => Y i l * u l).symm
  have h1 := Matrix.l2_opNorm_mulVec (blkOn Y P P) (WithLp.toLp 2 fun l : P => u l)
  have h2 : ‖WithLp.toLp 2 (fun l : P => u l)‖ = ‖x‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 e1
  rw [h2] at h1
  refine le_trans (le_of_sq_le_sq ?_ (norm_nonneg _)) h1
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  calc _ = ∑ i ∈ K, ‖∑ l : P, Y i l * u l‖ ^ 2 := by
        rw [← Finset.sum_coe_sort K]
        exact Finset.sum_congr rfl fun i _ => by rw [← e2]; rfl
    _ ≤ ∑ i ∈ P, ‖∑ l : P, Y i l * u l‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hK fun _ _ _ => sq_nonneg _
    _ = _ := by
        rw [← Finset.sum_coe_sort P]
        rfl

/-- An entry of the compression is a reading of the response to a column. -/
private theorem finePath_entry (A : Matrix V V ℂ) (J : Matrix V ι ℝ) (z : ι → ℂ)
    (i j : ι) : arrY A J z i j = arrR A J z (fun x => (J x j : ℂ)) i := by
  rw [arrR, arrV, arrY, Matrix.mul_assoc, Matrix.mul_apply, dotProduct]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.transpose_apply, colC, Matrix.map_apply]
  rfl

end Norms

/-! ### The columns of a square -/

section Columns

open Anderson2D.Boundary (vecSq)

omit [Fintype κ] in
/-- The sum of the squares of a column. -/
private theorem finePath_col_sq {C η : ℝ} {p : Patch N κ} (hp : IsPatch C η p) (hC : 0 ≤ C)
    (T : Finset κ) (l : κ) : ∑ x, p.colsOf T x l ^ 2 ≤ C ^ 2 := by
  have hh := hp.mesh_pos
  have hρ : 0 < p.ρ := hh.trans_le hp.mesh_le
  by_cases hl : l ∈ T
  · have h1 : p.h * (C / p.ρ) ≤ C := by
      rw [mul_div_assoc', div_le_iff₀ hρ, mul_comm]
      exact mul_le_mul_of_nonneg_left hp.mesh_le hC
    calc _ = p.h ^ 2 * Packet.latMass p.h (p.e l) := by
          simp only [Patch.colsOf, Matrix.of_apply, ite_eq_left hl, mul_pow, ← Finset.mul_sum,
            Packet.latMass]
          ring
      _ ≤ p.h ^ 2 * (C / p.ρ) ^ 2 := by gcongr; exact (hp.read l).mass
      _ = (p.h * (C / p.ρ)) ^ 2 := by ring
      _ ≤ C ^ 2 := by gcongr
  · simp only [Patch.colsOf, Matrix.of_apply, ite_eq_right hl]
    simp [sq_nonneg]

omit [DecidableEq κ] in
private theorem finePath_mesh {C Cg Cn r k : ℝ} {p : Patch N κ} (h : IsSquare C Cg Cn r k p) :
    p.h⁻¹ ≤ Real.exp (Cn * k) := by
  rw [← neg_neg (Cn * k), Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos _) h.mesh

omit [NeZero N] in
private theorem finePath_col_apply (p : Patch N κ) (l : κ) (x : Site N) :
    p.colsOf Finset.univ x l = p.h ^ 2 * p.e l x := by
  rw [Patch.colsOf, Matrix.of_apply, ite_eq_left (Finset.mem_univ l)]

omit [Fintype κ] [DecidableEq κ] in
private theorem finePath_patch_mono {C η η' : ℝ} {p : Patch N κ} (h : IsPatch C η p)
    (hη : η ≤ η') : IsPatch C η' p :=
  ⟨h.mesh_pos, h.mesh_le, h.scale_le, h.side, h.box, h.disj,
    fun l => ⟨(h.read l).toIsBump, (h.read l).total.trans hη, (h.read l).margin⟩,
    h.read_o.imp fun _ e => ⟨e.toIsBump, e.total.trans hη, e.margin⟩, h.room⟩

private theorem finePath_guard_mono {C m₀ h : ℝ} {S S' : Set (Site N)} {V : Site N → ℝ}
    (hS : S' ⊆ S) (hg : GuardOK C m₀ h S V) : GuardOK C m₀ h S' V := by
  have key : ∀ f : Site N → ℝ, Packet.SuppIn S' f → Packet.SuppIn S f := fun f hf x hx =>
    hf x fun h' => hx (hS h')
  exact ⟨fun s h1 h2 a f hf => hg.small s h1 h2 a f fun x hx => hf x fun h' => hx ⟨hS h'.1, h'.2⟩,
    fun f hf => hg.lower f (key f hf), fun f g hf hg' => hg.upper f g (key f hf) (key g hg')⟩

private theorem finePath_local_mono (h : ℝ) {S S' : Set (Site N)} (hS : S' ⊆ S)
    (v : Site N → ℂ) : bondOn S' v + massOn h S' v ≤ bondOn S v + massOn h S v := by
  have key : ∀ {P P' : Prop} {_ : Decidable P} {_ : Decidable P'} {a : ℝ}, (P' → P) → 0 ≤ a →
      (if P' then a else 0) ≤ if P then a else 0 := fun {P P' _ _ a} hP ha => by
    by_cases h' : P'
    · rw [ite_eq_left h', ite_eq_left (hP h')]
    · rw [ite_eq_right h']
      split_ifs
      exacts [ha, le_rfl]
  refine add_le_add (Finset.sum_le_sum fun x _ => add_le_add ?_ ?_)
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (sq_nonneg _))
  · exact key (fun h' => ⟨hS h'.1, hS h'.2⟩) (sq_nonneg _)
  · exact key (fun h' => ⟨hS h'.1, hS h'.2⟩) (sq_nonneg _)
  · exact key (fun h' => hS h') (sq_nonneg _)

private theorem finePath_mass_univ (h : ℝ) (v : Site N → ℂ) :
    massOn h Set.univ v = h ^ 2 * vecSq v := by
  simp only [massOn, Set.mem_univ, ite_true, vecSq]

omit [DecidableEq κ] in
/-- On the cells in `P` only the readings of these cells act. -/
private theorem finePath_restrict {C η ε : ℝ} {p : Patch N κ} (hp : IsPatch C η p) {z₀ : ℂ}
    {v φ : Site N → ℂ} (P : Finset κ) (h : p.SolvesCells Finset.univ ε z₀ v φ) :
    p.SolvesCells P ε z₀ v φ := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a, fun x hx => ?_⟩
  obtain ⟨m, hm, hxm⟩ := hx
  have h1 : ∑ l, a l * (p.e l x : ℂ) = ∑ l ∈ P, a l * p.e l x := by
    refine (Finset.sum_subset (Finset.subset_univ P) fun l _ hl => ?_).symm
    have h2 : p.e l x = 0 := by
      by_contra h3
      obtain ⟨Q, hQ, -, h4⟩ := (hp.read l).supp
      have h5 : x ∈ p.cell l := hQ (by
        by_contra h6
        exact h3 (h4 x h6))
      exact hl (finePath_cell_unique hp h5 hxm ▸ hm)
    rw [h2, Complex.ofReal_zero, mul_zero]
  rw [ha x ⟨m, Finset.mem_univ m, hxm⟩, h1]

end Columns

/-! ### The collar of a stride -/

section Collar

open Filter Topology Asymptotics
open Anderson2D.Boundary (vecSq)
open scoped Matrix.Norms.L2Operator

/-- The collar for large `r`: the readings cost `r^D exp (A r^α)`, and the boundary term is
small. -/
private theorem finePath_collar_large (K C c B D A α θ : ℝ) (hK : 0 < K) (hC : 1 ≤ C) (hc : 0 < c)
    (hB : 0 ≤ B) (hθ : 0 < θ) (hα : α < θ) : ∀ᶠ r : ℝ in atTop, ∀ k : ℝ, k ≤ r ^ (20 / 19 : ℝ) →
    K * (r ^ D * Real.exp (A * r ^ α)) +
      K * C ^ 2 * (Real.exp (B * k) * Real.exp (-(c * r ^ (3 : ℝ)))) ≤ Real.exp (r ^ θ) := by
  have a1 := finePath_bound one_pos (((finePath_const_lt (Real.log (2 * K)) hθ).add
    ((isLittleO_log_rpow_atTop hθ).const_mul_left D)).add
      ((finePath_rpow_lt hα).const_mul_left A))
  have a2 := finePath_bound one_pos (finePath_const_lt (Real.log (2 * (K * C ^ 2))) hθ)
  have a3 := finePath_bound hc
    ((finePath_rpow_lt (a := 20 / 19) (b := 3) (by norm_num)).const_mul_left B)
  filter_upwards [a1, a2, a3, eventually_gt_atTop 0] with r h1 h2 h3 r0 k hk
  rw [one_mul] at h1 h2
  have e1 : K * (r ^ D * Real.exp (A * r ^ α)) ≤ Real.exp (r ^ θ) / 2 := by
    rw [le_div_iff₀ two_pos]
    calc _ = Real.exp (Real.log (2 * K) + D * Real.log r + A * r ^ α) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity), Real.rpow_def_of_pos r0,
            mul_comm (Real.log r)]
          ring
      _ ≤ _ := Real.exp_le_exp.2 h1
  have e2 : K * C ^ 2 * (Real.exp (B * k) * Real.exp (-(c * r ^ (3 : ℝ)))) ≤
      Real.exp (r ^ θ) / 2 := by
    have h4 : Real.exp (B * k) * Real.exp (-(c * r ^ (3 : ℝ))) ≤ 1 := by
      rw [← Real.exp_add, Real.exp_le_one_iff]
      have := mul_le_mul_of_nonneg_left hk hB
      linarith
    have h5 : 2 * (K * C ^ 2) ≤ Real.exp (r ^ θ) := by
      rw [← Real.exp_log (show 0 < 2 * (K * C ^ 2) by positivity)]
      exact Real.exp_le_exp.2 h2
    have h6 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ K * C ^ 2 by positivity)
    linarith
  linarith

/-- The collar bound of §49.4 [sub:readings-4] for the response to a column of a cell in `P`, when
the block of the compression on `P` is at most `r^{D/2} exp (A r^α / 2)`, in the fine regime. The
collar has the distance `r^{-17}` from the outside of the cells in `P`. -/
private theorem finePath_collar {C Cg Cn : ℝ} (Cs D A : ℝ) {α θ : ℝ} (hC : 1 ≤ C) (hCg : 1 ≤ Cg)
    (hCn : 1 ≤ Cn) (hCs : 0 < Cs) (hθ : 0 < θ) (hα : α < θ) : ∃ r₀ : ℝ, ∀ (r k : ℝ) (N : ℕ)
    [NeZero N] (κ : Type) [Fintype κ] [DecidableEq κ] (p : Patch N κ) (P : Finset κ)
    (Z : Matrix (Site N) (Site N) ℂ) (z₀ : ℂ) (j : κ) (z : κ → ℂ) (Y : Set (Site N)), r₀ ≤ r →
    IsSquare C Cg Cn r k p → p.ρ = r ^ (-20 : ℝ) → p.IsExt Finset.univ z₀ Z → ‖z₀‖ ≤ r⁻¹ →
    j ∈ P → (∀ m, (z m).im ≤ 0) →
    ‖blkOn (arrY (p.matOf (Real.exp (-(Cs * k))) Z) (p.colsOf Finset.univ) z) P P‖ ^ 2 ≤
      r ^ D * Real.exp (A * r ^ α) →
    Y ⊆ p.awayFrom (p.regionOf P)ᶜ (r ^ (-17 : ℝ)) →
    let v : Site N → ℂ := Matrix.mulVec
      (arrG (p.matOf (Real.exp (-(Cs * k))) Z) (p.colsOf Finset.univ) z)
        fun x => ((p.h ^ 2 * p.e j x : ℝ) : ℂ)
    bondOn Y v + massOn p.h Y v ≤ Real.exp (r ^ θ) := by
  obtain ⟨c₁, c, K, hc₁, hc, hK, H⟩ := interior_bound C Cg hC hCg
  obtain ⟨r₁, L⟩ := Filter.eventually_atTop.1 (finePath_collar_large K C c
    ((K + 2) * Cn + 2 * Cs) (20 * K + D) A α θ hK hC hc (by positivity) hθ hα)
  refine ⟨max r₁ (max 2 c₁⁻¹), ?_⟩
  intro r k N _ κ _ _ p P Z z₀ j z Y hr hsq hρr hZ hz₀ hj hzim hblk hY v
  simp only [max_le_iff] at hr
  obtain ⟨g1, g2, g3⟩ := hr
  have r0 : 0 < r := by linarith
  have r1 : 1 ≤ r := by linarith
  have rp : ∀ s : ℝ, 0 < r ^ s := fun s => Real.rpow_pos_of_pos r0 s
  have hk : r ≤ k := hsq.range.2.1
  have hp := hsq.patch
  have hh := hp.mesh_pos
  have hC0 : 0 ≤ C := by linarith
  have hrc : r⁻¹ ≤ c₁ := inv_le_of_inv_le₀ hc₁ g3
  obtain ⟨ε, hε⟩ : ∃ ε, ε = Real.exp (-(Cs * k)) := ⟨_, rfl⟩
  have ε0 : 0 < ε := hε ▸ Real.exp_pos _
  have ε1 : ε ≤ 1 := by
    rw [hε, Real.exp_le_one_iff]
    nlinarith
  rw [← hε] at hblk
  obtain ⟨u, hu⟩ : ∃ u : Site N → ℂ, u = fun x => ((p.h ^ 2 * p.e j x : ℝ) : ℂ) := ⟨_, rfl⟩
  have hv : v = Matrix.mulVec (arrG (p.matOf ε Z) (p.colsOf Finset.univ) z) u := by rw [hε, hu]
  have hucol : u = fun x => ((p.colsOf Finset.univ x j : ℝ) : ℂ) := by
    rw [hu]
    exact funext fun x => by rw [finePath_col_apply p j x]
  obtain ⟨hA, S⟩ := ext_solves hp ε0 hZ
  obtain ⟨s1, s2⟩ := S z u hzim (Or.inr ⟨j, Finset.mem_univ j, fun x => by rw [hu]⟩)
  rw [← hv] at s1 s2
  -- the potential
  have hm1 : 1 ≤ Real.sqrt (k / r) := by
    rw [Real.one_le_sqrt, one_le_div r0]
    exact hk
  have hmρ : Real.sqrt (k / r) * p.ρ ≤ c₁ := by
    have h1 : Real.sqrt (k / r) ≤ r := by
      refine Real.sqrt_le_iff.2 ⟨r0.le, ?_⟩
      rw [div_le_iff₀ r0]
      calc k ≤ r ^ (20 / 19 : ℝ) := hsq.range.2.2
        _ ≤ r ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le r1 (by norm_num)
        _ = _ := by rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    calc _ ≤ r * r ^ (-20 : ℝ) := by rw [hρr]; gcongr
      _ = r ^ (-19 : ℝ) := by
          nth_rewrite 1 [← Real.rpow_one r]
          rw [← Real.rpow_add r0]
          norm_num
      _ ≤ r ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le r1 (by norm_num)
      _ ≤ c₁ := by rwa [Real.rpow_neg_one]
  have hη : r⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ two_pos g2
  have hsub : p.regionOf P ⊆ p.regionOf Finset.univ := fun x hx => by
    obtain ⟨l, -, hl⟩ := hx
    exact ⟨l, Finset.mem_univ _, hl⟩
  have main := H N κ p (Real.sqrt (k / r)) P (finePath_patch_mono hp hη) hm1
    (finePath_guard_mono hsub hsq.guard) hmρ ε 0 z₀ v 0 ε0.le ε1 (hz₀.trans hrc)
    (finePath_restrict hp P s1) le_rfl (fun g _ => by simp [pairC]) (r ^ (-17 : ℝ)) (rp _).le
  refine (finePath_local_mono p.h hY v).trans (main.trans ?_)
  refine le_trans (add_le_add ?_ ?_) (L r g1 k hsq.range.2.2)
  · -- the readings
    have h1 : ∑ l ∈ P, ‖pairC p.h (p.e l) v‖ ^ 2 ≤ r ^ D * Real.exp (A * r ^ α) := by
      refine le_trans (le_of_eq ?_) ((finePath_column _ hj).trans hblk)
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [s2 l (Finset.mem_univ l), finePath_entry, ← hucol]
    have h3 : p.ρ ^ (-K) = r ^ (20 * K) := by
      rw [hρr, ← Real.rpow_mul r0.le]
      exact congrArg (r ^ ·) (by ring)
    have h5 := rp (20 * K)
    calc _ ≤ K * r ^ (20 * K) * (r ^ D * Real.exp (A * r ^ α) + 0 ^ 2) := by rw [h3]; gcongr
      _ = _ := by
          rw [Real.rpow_add r0]
          ring
  · -- the boundary
    have h1 : massOn p.h Set.univ v ≤ p.h⁻¹ ^ 2 * Real.exp (2 * Cs * k) * C ^ 2 := by
      have h2 := finePath_response (by positivity) hA (p.colsOf Finset.univ) hzim u
      have h3 : vecSq u ≤ C ^ 2 := by
        refine le_trans (le_of_eq ?_) (finePath_col_sq hp hC0 Finset.univ j)
        rw [vecSq, hucol]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have h4 : ε⁻¹ ^ 2 = Real.exp (2 * Cs * k) := by
        rw [hε, ← Real.exp_neg, ← Real.exp_natCast_mul]
        exact congrArg Real.exp (by push_cast; ring)
      rw [finePath_mass_univ, hv]
      calc _ ≤ p.h ^ 2 * ((ε * p.h ^ 2)⁻¹ ^ 2 * C ^ 2) := by gcongr; exact h2.trans (by gcongr)
        _ = p.h⁻¹ ^ 2 * ε⁻¹ ^ 2 * C ^ 2 := by field_simp
        _ = _ := by rw [h4]
    have h2 : p.h ^ (-K) * p.h⁻¹ ^ 2 ≤ Real.exp ((K + 2) * Cn * k) := by
      have e : p.h ^ (-K) * p.h⁻¹ ^ 2 = p.h⁻¹ ^ (K + 2) := by
        rw [Real.rpow_neg hh.le, ← Real.inv_rpow hh.le, Real.rpow_add (inv_pos.2 hh)]
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [e]
      calc _ ≤ Real.exp (Cn * k) ^ (K + 2) :=
            Real.rpow_le_rpow (inv_nonneg.2 hh.le) (finePath_mesh hsq) (by positivity)
        _ = _ := by
            rw [← Real.exp_mul]
            exact congrArg Real.exp (by ring)
    have h3 : c * r ^ (-17 : ℝ) / p.ρ = c * r ^ (3 : ℝ) := by
      rw [hρr, Real.rpow_neg r0.le 20, div_inv_eq_mul, mul_assoc, ← Real.rpow_add r0]
      norm_num
    have h0 := Real.rpow_pos_of_pos hh (-K)
    rw [h3]
    calc _ ≤ K * p.h ^ (-K) * Real.exp (-(c * r ^ (3 : ℝ))) *
          (p.h⁻¹ ^ 2 * Real.exp (2 * Cs * k) * C ^ 2) := by gcongr
      _ = K * C ^ 2 * (p.h ^ (-K) * p.h⁻¹ ^ 2 * Real.exp (2 * Cs * k) *
          Real.exp (-(c * r ^ (3 : ℝ)))) := by ring
      _ ≤ K * C ^ 2 * (Real.exp ((K + 2) * Cn * k) * Real.exp (2 * Cs * k) *
          Real.exp (-(c * r ^ (3 : ℝ)))) := by gcongr
      _ = _ := by
          rw [← Real.exp_add]
          exact congrArg (fun s => K * C ^ 2 * (Real.exp s * Real.exp (-(c * r ^ (3 : ℝ)))))
            (by ring)

end Collar

/-! ### One stride -/

/-- The logarithm of the cost of a hop with at most `m` further pins, where the compression is at
most `Λ`: `m (8 log (64/w) + 4 log (1 + 4wΛ))` and powers of `r`. -/
def fine_cost (r W Cn m Λ : ℝ) : ℝ :=
  m * (8 * Real.log (64 * r ^ W) + 4 * Real.log (1 + 4 * r ^ (-W) * Λ)) +
    4 * Real.log (5 * r ^ (8 * Cn)) + 2 * W * Real.log r + Real.log 24

/-- The constant of `hop_last` with the test `R₀ = c = 1`. -/
private theorem finePath_cost {r W Cn m Λ : ℝ} {l : ℕ} (hr : 1 ≤ r) (hW : 0 ≤ W) (hCn : 0 ≤ Cn)
    (hΛ : 0 ≤ Λ) (hl : (l : ℝ) ≤ m) : 1 ≤ Real.exp (fine_cost r W Cn m Λ) *
      ((r ^ (-W)) ^ 2 * 1 ^ 2 / (24 * (1 + 4 * r ^ (-W) / layerA r W Cn) ^ 4) *
        ((16 * (3 + 1 / r ^ (-W))) ^ (8 * l) * (1 + 4 * r ^ (-W) * Λ) ^ (4 * l))⁻¹) := by
  have r0 : 0 < r := by linarith
  have rp : ∀ s : ℝ, 0 < r ^ s := fun s => Real.rpow_pos_of_pos r0 s
  have hWi : 1 / r ^ (-W) = r ^ W := by rw [Real.rpow_neg r0.le, one_div, inv_inv]
  have hW1 : 1 ≤ r ^ W := Real.one_le_rpow hr hW
  have hn1 : 1 ≤ r ^ (8 * Cn) := Real.one_le_rpow hr (by linarith)
  have ha : 4 * r ^ (-W) / layerA r W Cn = 4 * r ^ (8 * Cn) := by
    have h1 := (rp (-W)).ne'
    have h2 := (rp (8 * Cn)).ne'
    rw [layerA, Real.rpow_neg r0.le (8 * Cn)]
    field_simp
  have x1 : 1 ≤ 16 * (3 + r ^ W) := by linarith
  have x2 : 1 ≤ 1 + 4 * r ^ (-W) * Λ := by
    have := rp (-W)
    linarith [show 0 ≤ 4 * r ^ (-W) * Λ by positivity]
  have p1 : (16 * (3 + r ^ W)) ^ (8 * l) ≤ Real.exp (m * (8 * Real.log (64 * r ^ W))) := by
    calc _ ≤ (64 * r ^ W) ^ (8 * l) := pow_le_pow_left₀ (by linarith) (by linarith) _
      _ = Real.exp (l * (8 * Real.log (64 * r ^ W))) := by
          rw [← Real.exp_log (pow_pos (show 0 < 64 * r ^ W by linarith) _), Real.log_pow]
          exact congrArg Real.exp (by push_cast; ring)
      _ ≤ _ := by
          have := Real.log_nonneg (show 1 ≤ 64 * r ^ W by linarith)
          gcongr
  have p2 : (1 + 4 * r ^ (-W) * Λ) ^ (4 * l) ≤
      Real.exp (m * (4 * Real.log (1 + 4 * r ^ (-W) * Λ))) := by
    calc _ = Real.exp (l * (4 * Real.log (1 + 4 * r ^ (-W) * Λ))) := by
          rw [← Real.exp_log (pow_pos (show 0 < 1 + 4 * r ^ (-W) * Λ by linarith) _),
            Real.log_pow]
          exact congrArg Real.exp (by push_cast; ring)
      _ ≤ _ := by
          have := Real.log_nonneg x2
          gcongr
  have p3 : (1 + 4 * r ^ (8 * Cn)) ^ 4 ≤ Real.exp (4 * Real.log (5 * r ^ (8 * Cn))) := by
    calc _ ≤ (5 * r ^ (8 * Cn)) ^ 4 := by gcongr; linarith
      _ = _ := by
          rw [← Real.exp_log (pow_pos (show 0 < 5 * r ^ (8 * Cn) by linarith) _), Real.log_pow]
          norm_num
  have p4 : ((r ^ (-W)) ^ 2)⁻¹ = Real.exp (2 * W * Real.log r) := by
    rw [Real.rpow_def_of_pos r0, ← Real.exp_natCast_mul, ← Real.exp_neg]
    exact congrArg Real.exp (by push_cast; ring)
  have e : Real.exp (fine_cost r W Cn m Λ) = Real.exp (m * (8 * Real.log (64 * r ^ W))) *
      Real.exp (m * (4 * Real.log (1 + 4 * r ^ (-W) * Λ))) *
        Real.exp (4 * Real.log (5 * r ^ (8 * Cn))) * ((r ^ (-W)) ^ 2)⁻¹ * 24 := by
    refine Eq.trans ?_ (congrArg (_ * ·) (Real.exp_log (show (0 : ℝ) < 24 by norm_num)))
    rw [p4, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    exact congrArg Real.exp (by rw [fine_cost]; ring)
  rw [hWi, ha, e]
  have w2 : 0 < (r ^ (-W)) ^ 2 := pow_pos (rp _) 2
  have y1 : 0 < (16 * (3 + r ^ W)) ^ (8 * l) := pow_pos (by linarith) _
  have y2 : 0 < (1 + 4 * r ^ (-W) * Λ) ^ (4 * l) := pow_pos (by linarith) _
  have y3 : 0 < (1 + 4 * r ^ (8 * Cn)) ^ 4 := pow_pos (by linarith) _
  calc (1 : ℝ) = (16 * (3 + r ^ W)) ^ (8 * l) * (1 + 4 * r ^ (-W) * Λ) ^ (4 * l) *
        (1 + 4 * r ^ (8 * Cn)) ^ 4 * ((r ^ (-W)) ^ 2)⁻¹ * 24 *
          ((r ^ (-W)) ^ 2 * 1 ^ 2 / (24 * (1 + 4 * r ^ (8 * Cn)) ^ 4) *
            ((16 * (3 + r ^ W)) ^ (8 * l) * (1 + 4 * r ^ (-W) * Λ) ^ (4 * l))⁻¹) := by
        field_simp
    _ ≤ _ := by gcongr

/-- The mean square of the reading at a pin `j` with the damping through the radius `R`, over the
bases in `S`. -/
def pinMean (r W Cn : ℝ) (p : Patch N κ) (A : Matrix (Site N) (Site N) ℂ) (a b : κ → ℝ) (R : ℝ)
    (q : Site N → ℂ) (S : Set (κ → ℝ)) (j : κ) : ℝ≥0∞ :=
  ∫⁻ t, S.indicator (fun t => ENNReal.ofReal (‖arrR A (p.colsOf Finset.univ)
    (dampAt t (layerA r W Cn) (p.cellsIn R)) q j‖ ^ 2)) t ∂boxLaw a b

/-- The mean square of the central reading with the damping through the radius `R`. -/
def cenMean (r W Cn : ℝ) (p : Patch N κ) (A : Matrix (Site N) (Site N) ℂ) (a b : κ → ℝ) (R : ℝ)
    (q : Site N → ℂ) : ℝ≥0∞ :=
  ∫⁻ t, ENNReal.ofReal (‖arrV A (p.colsOf Finset.univ) (dampAt t (layerA r W Cn) (p.cellsIn R)) q
    fun x => p.h ^ 2 * p.o x‖ ^ 2) ∂boxLaw a b

section Stride

open Filter Topology Asymptotics
open scoped Matrix.Norms.L2Operator

/-- One hop of a reading, (50.4) [eq:P73], from a reading `g` in the cell `l` to the pin `j` inside
the radius `R`, over the bases in `S`: the cells in `P` contain the room of the test (49.5)
[eq:P69], `Λ` bounds the block of the compression on `P`, and the collar is bounded by
`exp (r^θ)`. -/
theorem fine_stride : ∀ C Cg Cn Cz θ β : ℝ, 1 ≤ C → 1 ≤ Cg → 1 ≤ Cn → 3 ≤ Cz → 0 < θ → θ < β →
    β ≤ 1 / 4 → ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ W : ℝ, Cn + 2 ≤ W → ∀ Cs : ℝ, 0 < Cs → ∃ r₀ : ℝ,
    ∀ (r k : ℝ) (N : ℕ) [NeZero N] (κ : Type) [Fintype κ] [DecidableEq κ] (p : Patch N κ)
    (R : ℝ) (Z : Matrix (Site N) (Site N) ℂ) (z₀ : ℂ) (a b : κ → ℝ) (q : Site N → ℂ)
    (P : Finset κ) (d : ℝ) (l j : κ) (g : Site N → ℝ) (S : Set (κ → ℝ)) (Λ : ℝ), r₀ ≤ r →
    IsSquare C Cg Cn r k p → p.IsExt Finset.univ z₀ Z → z₀.im ≤ 0 → ‖z₀‖ ≤ r ^ (-W) →
    PinBox (r ^ (-W)) a b → j ∈ p.cellsIn R → p.ρ * r ^ (0.08 : ℝ) ≤ Cz * d →
    d * r ^ β ≤ r ^ (-0.03 : ℝ) → IsReading p.h p.ρ C r⁻¹ (p.cell l) g →
    (∀ x ∈ p.cell l, ∀ y ∈ p.cell j, sdist p.h x y ≤ d * r ^ (-0.04 : ℝ)) →
    (∀ x, ∀ y ∈ p.cell l, sdist p.h x y ≤ K₀ * (d * r ^ β) → x ∈ p.regionOf P) → 0 ≤ Λ →
    let A := p.matOf (Real.exp (-(Cs * k))) Z
    let J := p.colsOf Finset.univ
    (∀ t ∈ Set.Icc a b, t ∈ S →
      ‖blkOn (arrY A J (dampAt t (layerA r W Cn) (p.cellsIn R))) P P‖ ≤ Λ ∧ ∀ K ⊆ P,
        let z' : κ → ℂ := fun m =>
          dampAt t (layerA r W Cn) (p.cellsIn R) m - if m ∈ K then Complex.I else 0
        let v : Site N → ℂ := Matrix.mulVec (arrG A J z') fun x => ((p.h ^ 2 * p.e j x : ℝ) : ℂ)
        let Y : Set (Site N) := {x | ∃ y ∈ p.cell l, d * r ^ β / 2 ≤ sdist p.h x y ∧
          sdist p.h x y ≤ K₀ * (d * r ^ β)}
        bondOn Y v + massOn p.h Y v ≤ Real.exp (r ^ θ)) →
    pinMean r W Cn p A a b R q S j ≤
      ENNReal.ofReal (Real.exp (fine_cost r W Cn (K₀ * r ^ (2 * β)) Λ)) *
        ∫⁻ t, ENNReal.ofReal (‖arrV A J (dampAt t (layerA r W Cn) (p.cellsIn R)) q
          fun x => p.h ^ 2 * g x‖ ^ 2) ∂boxLaw a b := by
  intro C Cg Cn Cz θ β hC hCg hCn hCz hθ hβ hβ'
  obtain ⟨K₀, hK₀, E⟩ := entry_power C Cg Cn Cz θ β hC hCg hCn (by linarith) hθ hβ hβ'
  refine ⟨K₀, hK₀, fun W hW Cs hCs => ?_⟩
  obtain ⟨r₁, E⟩ := E W hW
  obtain ⟨r₃, L⟩ := Filter.eventually_atTop.1 (Real.isLittleO_log_id_atTop.bound hCs)
  refine ⟨max r₁ (max r₃ 1), ?_⟩
  intro r k N _ κ _ _ p R Z z₀ a b q P d l j g S Λ hr hsq hZ hz₀ hz₀' hB hj hd hdβ hg hdist
    hroom hΛ A J hyp
  simp only [max_le_iff] at hr
  obtain ⟨g1, g3, r1⟩ := hr
  have r0 : 0 < r := by linarith
  have hW0 : 0 ≤ W := by linarith
  have rp : ∀ s : ℝ, 0 < r ^ s := fun s => Real.rpow_pos_of_pos r0 s
  have hp := hsq.patch
  have hh := hp.mesh_pos
  have hk : r ≤ k := hsq.range.2.1
  have hsub : p.regionOf P ⊆ p.regionOf Finset.univ := fun x hx => by
    obtain ⟨m, -, hm⟩ := hx
    exact ⟨m, Finset.mem_univ _, hm⟩
  obtain ⟨w, hw⟩ : ∃ w, w = r ^ (-W) := ⟨_, rfl⟩
  have w0 : 0 < w := hw ▸ rp _
  have ha0 : 0 < layerA r W Cn := mul_pos (rp _) (rp _)
  have haw : layerA r W Cn ≤ w := by
    rw [layerA, ← hw]
    exact mul_le_of_le_one_right w0.le
      (Real.rpow_le_one_of_one_le_of_nonpos r1 (by linarith))
  obtain ⟨K, -, hjK, hlK, hcard, hKP, F⟩ := E r k N κ p Finset.univ d l j g g1 hsq hd hdβ hg
    (Finset.mem_univ j) hdist fun x y hy hxy => hsub (hroom x y hy hxy)
  -- the sparse set lies in `P`
  have hKP' : K ⊆ P := fun m hm => by
    obtain ⟨x, hx⟩ := finePath_cell hp m
    obtain ⟨y, hy⟩ := finePath_cell hp l
    obtain ⟨m', hm', hx'⟩ := hroom x y hy (hKP m hm x hx y hy)
    exact finePath_cell_unique hp hx' hx ▸ hm'
  have hA : HasHeight (Real.exp (-(Cs * k)) * p.h ^ 2) A := (ext_solves hp (Real.exp_pos _) hZ).1
  have hεr : Real.exp (-(Cs * k)) ≤ r⁻¹ := by
    rw [Real.exp_neg]
    refine inv_anti₀ r0 ?_
    have h1 := (Real.le_norm_self _).trans (L r g3)
    rw [id, Real.norm_of_nonneg r0.le] at h1
    calc r = Real.exp (Real.log r) := (Real.exp_log r0).symm
      _ ≤ _ := Real.exp_le_exp.2 (h1.trans (by gcongr))
  have hE : ∀ t ∈ Set.Icc a b, t ∈ S →
      EntryTest A J (layerA r W Cn) 1 1 (p.cellsIn R) K (fun x => p.h ^ 2 * g x) j t ∧
        ‖blkOn (arrY A J (dampAt t (layerA r W Cn) (p.cellsIn R))) K K‖ ≤ Λ := by
    intro t ht hS
    obtain ⟨h1, h2⟩ := hyp t ht hS
    refine ⟨?_, (finePath_blk_mono _ hKP').trans h1⟩
    have h3 := F z₀ Z (Real.exp (-(Cs * k))) (dampAt t (layerA r W Cn) (p.cellsIn R)) hZ
      (Real.exp_pos _) hεr hz₀ (hz₀'.trans (by rw [← hw]; nlinarith)) (fun m => by
        have h4 : |t m| ≤ 2 * w := abs_le.2 ⟨((hw ▸ hB.left m).1).trans (ht.1 m),
          (ht.2 m).trans (hw ▸ hB.right m).2⟩
        have h5 : ‖(if m ∈ p.cellsIn R then ((layerA r W Cn : ℝ) : ℂ) * Complex.I else 0)‖ ≤
            w := by
          split_ifs
          · rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos ha0]
            exact haw
          · rw [norm_zero]
            exact w0.le
        refine ⟨?_, ?_⟩
        · unfold dampAt
          split_ifs <;> simp [ha0.le]
        · rw [dampAt, ← hw]
          refine (norm_sub_le _ _).trans ?_
          rw [Complex.norm_real, Real.norm_eq_abs]
          nlinarith) (h2 K hKP')
    unfold EntryTest
    simpa only [Complex.ofReal_one, one_mul] using h3
  have key := hop_last (mul_pos (Real.exp_pos _) (pow_pos hh 2)) ha0 hA J hB zero_le_one
    zero_le_one hΛ (fun x => p.h ^ 2 * g x) hj hjK q hE
  have cost := finePath_cost (Cn := Cn) r1 hW0 (by linarith) hΛ hcard
  refine le_trans ?_ (mul_le_mul_right key _)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact le_mul_of_one_le_left zero_le (by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal cost)

/-- The collar of a hop in the fine regime, (49.4) [eq:P68]: the room has twice the radius of the
test, and the block of the compression on `P` is at most `r^M exp (B r^α)`, `α < θ`. The bound is
uniform in the sparse set `K ⊆ P`. -/
theorem fine_collar : ∀ C Cg Cn Cs W M B α β θ K₀ : ℝ, 1 ≤ C → 1 ≤ Cg → 1 ≤ Cn → 0 < Cs → 1 ≤ W →
    0 ≤ M → 0 ≤ B → 0 ≤ β → 0 < θ → α < θ → 1 ≤ K₀ → ∃ r₀ : ℝ, ∀ (r k : ℝ) (N : ℕ) [NeZero N]
    (κ : Type) [Fintype κ] [DecidableEq κ] (p : Patch N κ) (R : ℝ)
    (Z : Matrix (Site N) (Site N) ℂ) (z₀ : ℂ) (t : κ → ℝ) (P : Finset κ) (d : ℝ) (l j : κ),
    r₀ ≤ r → IsSquare C Cg Cn r k p → ¬ p.IsLiteral → p.IsExt Finset.univ z₀ Z →
    ‖z₀‖ ≤ r ^ (-W) → j ∈ P → p.ρ * r ^ (3 : ℝ) ≤ d →
    (∀ x, ∀ y ∈ p.cell l, sdist p.h x y ≤ 2 * K₀ * (d * r ^ β) → x ∈ p.regionOf P) →
    let A := p.matOf (Real.exp (-(Cs * k))) Z
    let J := p.colsOf Finset.univ
    ‖blkOn (arrY A J (dampAt t (layerA r W Cn) (p.cellsIn R))) P P‖ ≤
      r ^ M * Real.exp (B * r ^ α) → ∀ K ⊆ P,
    let z' : κ → ℂ := fun m =>
      dampAt t (layerA r W Cn) (p.cellsIn R) m - if m ∈ K then Complex.I else 0
    let v : Site N → ℂ := Matrix.mulVec (arrG A J z') fun x => ((p.h ^ 2 * p.e j x : ℝ) : ℂ)
    let Y : Set (Site N) := {x | ∃ y ∈ p.cell l, d * r ^ β / 2 ≤ sdist p.h x y ∧
      sdist p.h x y ≤ K₀ * (d * r ^ β)}
    bondOn Y v + massOn p.h Y v ≤ Real.exp (r ^ θ) := by
  intro C Cg Cn Cs W M B α β θ K₀ hC hCg hCn hCs hW hM hB hβ hθ hα hK₀
  obtain ⟨r₂, G⟩ := finePath_collar Cs (4 * M + 1) (4 * B) hC hCg hCn hCs hθ hα
  refine ⟨max r₂ 4, ?_⟩
  intro r k N _ κ _ _ p R Z z₀ t P d l j hr hsq hlit hZ hz₀' hjP hd hroom A J h2 K hK
  obtain ⟨g2, r4⟩ := max_le_iff.1 hr
  have r0 : 0 < r := by linarith
  have r1 : 1 ≤ r := by linarith
  have rp : ∀ s : ℝ, 0 < r ^ s := fun s => Real.rpow_pos_of_pos r0 s
  have hp := hsq.patch
  have hh := hp.mesh_pos
  have hρ0 : 0 < p.ρ := hh.trans_le hp.mesh_le
  have hρ := finePath_scale hsq hlit
  have d0 : 0 < d := (mul_pos hρ0 (rp 3)).trans_le hd
  have hA : HasHeight (Real.exp (-(Cs * k)) * p.h ^ 2) A := (ext_solves hp (Real.exp_pos _) hZ).1
  have ha0 : 0 < layerA r W Cn := mul_pos (rp _) (rp _)
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = r ^ M * Real.exp (B * r ^ α) := ⟨_, rfl⟩
  have hΛ1 : 1 ≤ Λ := by
    rw [hΛ]
    have h1 := Real.one_le_rpow r1 hM
    have h2 := Real.one_le_exp (mul_nonneg hB (rp α).le)
    nlinarith
  have hdβ0 : d ≤ d * r ^ β := le_mul_of_one_le_right d0.le (Real.one_le_rpow r1 hβ)
  rw [← hΛ] at h2
  have hzim : ∀ m, (dampAt t (layerA r W Cn) (p.cellsIn R) m).im ≤ 0 := fun m => by
    unfold dampAt
    split_ifs <;> simp [ha0.le]
  refine G r k N κ p P Z z₀ j _ _ g2 hsq hρ hZ (hz₀'.trans ?_) hjP (fun m => ?_) ?_ ?_
  · rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le r1 (by linarith)
  · rw [Complex.sub_im]
    have := hzim m
    split_ifs
    · rw [Complex.I_im]
      linarith
    · rwa [Complex.zero_im, sub_zero]
  · have h1 := unit_damped (mul_pos (Real.exp_pos _) (pow_pos hh 2)) hA J hzim hK
    have h3 : ‖blkOn (arrY A J fun m => dampAt t (layerA r W Cn) (p.cellsIn R) m -
        if m ∈ K then Complex.I else 0) P P‖ ≤ 2 * Λ ^ 2 := by
      have h4 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      nlinarith
    calc _ ≤ (2 * Λ ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
      _ = 4 * Λ ^ 4 := by ring
      _ ≤ r * Λ ^ 4 := by gcongr
      _ = _ := by
          have e1 : (r ^ M) ^ 4 = r ^ (4 * M) := by
            rw [← Real.rpow_mul_natCast r0.le]
            exact congrArg (r ^ ·) (by push_cast; ring)
          have e2 : Real.exp (B * r ^ α) ^ 4 = Real.exp (4 * B * r ^ α) := by
            rw [← Real.exp_natCast_mul]
            exact congrArg Real.exp (by push_cast; ring)
          rw [hΛ, mul_pow, e1, e2, Real.rpow_add r0, Real.rpow_one]
          ring
  · rintro x ⟨y, hy, -, hxy⟩ x' hx'
    by_contra h1
    rw [not_le] at h1
    refine hx' (hroom x' y hy ?_)
    have h2 := finePath_tri hh x' x y
    rw [finePath_comm] at h1
    have h3 : r ^ (-17 : ℝ) ≤ K₀ * (d * r ^ β) := by
      calc r ^ (-17 : ℝ) = p.ρ * r ^ (3 : ℝ) := by rw [hρ, ← Real.rpow_add r0]; norm_num
        _ ≤ d * r ^ β := hd.trans hdβ0
        _ ≤ _ := le_mul_of_one_le_left (by linarith) hK₀
    linarith

/-- The hop in the fine regime, with the collar from `interior_bound`: the room has twice the
radius of the test, and the block on `P` is at most `r^M exp (B r^α)`. -/
private theorem finePath_step {C Cg Cn θ β : ℝ} (hC : 1 ≤ C) (hCg : 1 ≤ Cg) (hCn : 1 ≤ Cn)
    (hθ : 0 < θ) (hβ : θ < β) (hβ' : β ≤ 1 / 4) : ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ W : ℝ, Cn + 2 ≤ W →
    ∀ Cs M B α : ℝ, 0 < Cs → 0 ≤ M → 0 ≤ B → α < θ → ∃ r₀ : ℝ, ∀ (r k : ℝ) (N : ℕ) [NeZero N]
    (κ : Type) [Fintype κ] [DecidableEq κ] (p : Patch N κ) (R : ℝ)
    (Z : Matrix (Site N) (Site N) ℂ) (z₀ : ℂ) (a b : κ → ℝ) (q : Site N → ℂ) (P : Finset κ)
    (d : ℝ) (l j : κ) (g : Site N → ℝ) (S : Set (κ → ℝ)), r₀ ≤ r → IsSquare C Cg Cn r k p →
    ¬ p.IsLiteral → p.IsExt Finset.univ z₀ Z → z₀.im ≤ 0 → ‖z₀‖ ≤ r ^ (-W) →
    PinBox (r ^ (-W)) a b → j ∈ p.cellsIn R → j ∈ P → p.ρ * r ^ (3 : ℝ) ≤ d →
    d * r ^ β ≤ r ^ (-0.03 : ℝ) → IsReading p.h p.ρ C r⁻¹ (p.cell l) g →
    (∀ x ∈ p.cell l, ∀ y ∈ p.cell j, sdist p.h x y ≤ d * r ^ (-0.04 : ℝ)) →
    (∀ x, ∀ y ∈ p.cell l, sdist p.h x y ≤ 2 * K₀ * (d * r ^ β) → x ∈ p.regionOf P) →
    let A := p.matOf (Real.exp (-(Cs * k))) Z
    let J := p.colsOf Finset.univ
    (∀ t ∈ Set.Icc a b, t ∈ S → ‖blkOn (arrY A J (dampAt t (layerA r W Cn) (p.cellsIn R))) P P‖ ≤
      r ^ M * Real.exp (B * r ^ α)) →
    pinMean r W Cn p A a b R q S j ≤ ENNReal.ofReal (Real.exp
      (fine_cost r W Cn (K₀ * r ^ (2 * β)) (r ^ M * Real.exp (B * r ^ α)))) *
        ∫⁻ t, ENNReal.ofReal (‖arrV A J (dampAt t (layerA r W Cn) (p.cellsIn R)) q
          fun x => p.h ^ 2 * g x‖ ^ 2) ∂boxLaw a b := by
  obtain ⟨K₀, hK₀, E⟩ := fine_stride C Cg Cn 3 θ β hC hCg hCn le_rfl hθ hβ hβ'
  refine ⟨K₀, hK₀, fun W hW Cs M B α hCs hM hB hα => ?_⟩
  obtain ⟨r₁, E⟩ := E W hW Cs hCs
  obtain ⟨r₂, G⟩ := fine_collar C Cg Cn Cs W M B α β θ K₀ hC hCg hCn hCs (by linarith) hM hB
    (by linarith) hθ hα hK₀
  refine ⟨max r₁ (max r₂ 1), ?_⟩
  intro r k N _ κ _ _ p R Z z₀ a b q P d l j g S hr hsq hlit hZ hz₀ hz₀' hBox hj hjP hd hdβ hg
    hdist hroom A J hblk
  simp only [max_le_iff] at hr
  obtain ⟨g1, g2, r1⟩ := hr
  have r0 : 0 < r := by linarith
  have rp : ∀ s : ℝ, 0 < r ^ s := fun s => Real.rpow_pos_of_pos r0 s
  have hρ0 : 0 < p.ρ := hsq.patch.mesh_pos.trans_le hsq.patch.mesh_le
  have d0 : 0 < d := (mul_pos hρ0 (rp 3)).trans_le hd
  refine E r k N κ p R Z z₀ a b q P d l j g S _ g1 hsq hZ hz₀ hz₀' hBox hj ?_ hdβ hg hdist ?_
    (mul_nonneg (rp M).le (Real.exp_pos _).le) fun t ht hS => ⟨hblk t ht hS,
      G r k N κ p R Z z₀ t P d l j g2 hsq hlit hZ hz₀' hjP hd hroom (hblk t ht hS)⟩
  · have h1 : r ^ (0.08 : ℝ) ≤ r ^ (3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le r1 (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left h1 hρ0.le
    linarith
  · intro x y hy hxy
    refine hroom x y hy (hxy.trans ?_)
    have : 0 ≤ K₀ * (d * r ^ β) := by have := rp β; positivity
    linarith

/-- The cost of `r^ν` hops with `K₀ r^{2β}` further pins each, against `r^{0.9}`: the exponent is
`0.78` for the interior strides and `0.56` for the last hop, up to logarithms. -/
private theorem finePath_total (W Cn K₀ M B : ℝ) {ν β α η : ℝ} (hK : 0 ≤ K₀) (hW : 0 ≤ W)
    (hB : 0 ≤ B) (hM : 0 ≤ M) (hα : 0 < α) (hβ : 0 < β) (hν : ν + 2 * β + α < 0.9)
    (hη : 0 < η) : ∀ᶠ r : ℝ in atTop,
    r ^ ν * fine_cost r W Cn (K₀ * r ^ (2 * β)) (r ^ M * Real.exp (B * r ^ α)) ≤
      η * r ^ (0.9 : ℝ) := by
  have h1 : (fun r : ℝ => 8 * (Real.log 64 + W * Real.log r) +
      4 * (Real.log 5 + M * Real.log r + B * r ^ α)) =o[atTop]
        fun r : ℝ => r ^ (0.9 - (ν + 2 * β)) := by
    have h0 : 0 < 0.9 - (ν + 2 * β) := by linarith
    have lg := isLittleO_log_rpow_atTop h0
    exact (((finePath_const_lt _ h0).add (lg.const_mul_left W)).const_mul_left 8).add
      ((((finePath_const_lt _ h0).add (lg.const_mul_left M)).add
        ((finePath_rpow_lt (by linarith)).const_mul_left B)).const_mul_left 4)
  have h2 : (fun r : ℝ => 4 * (Real.log 5 + 8 * Cn * Real.log r) + 2 * W * Real.log r +
      Real.log 24) =o[atTop] fun r : ℝ => r ^ (0.9 - ν) := by
    have h0 : 0 < 0.9 - ν := by linarith
    have lg := isLittleO_log_rpow_atTop h0
    exact ((((finePath_const_lt _ h0).add (lg.const_mul_left (8 * Cn))).const_mul_left 4).add
      (lg.const_mul_left (2 * W))).add (finePath_const_lt _ h0)
  have h3 := finePath_bound hη (((finePath_mul_lt (a := ν + 2 * β) (c := 0.9) (by ring)
    h1).const_mul_left K₀).add (finePath_mul_lt (a := ν) (c := 0.9) (by ring) h2))
  filter_upwards [h3, eventually_ge_atTop 1] with r h r1
  have r0 : 0 < r := by linarith
  have rp : ∀ s : ℝ, 0 < r ^ s := fun s => Real.rpow_pos_of_pos r0 s
  refine le_trans ?_ h
  have l1 : ∀ c s : ℝ, 0 < c → Real.log (c * r ^ s) = Real.log c + s * Real.log r :=
    fun c s hc => by rw [Real.log_mul hc.ne' (rp s).ne', Real.log_rpow r0]
  have l2 : Real.log (1 + 4 * r ^ (-W) * (r ^ M * Real.exp (B * r ^ α))) ≤
      Real.log 5 + M * Real.log r + B * r ^ α := by
    have e : Real.log 5 + M * Real.log r + B * r ^ α =
        Real.log (5 * r ^ M * Real.exp (B * r ^ α)) := by
      rw [Real.log_mul (by have := rp M; positivity) (Real.exp_pos _).ne', Real.log_exp,
        l1 5 M (by norm_num)]
    rw [e]
    have w1 : r ^ (-W) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos r1 (by linarith)
    have x1 : 1 ≤ r ^ M * Real.exp (B * r ^ α) := by
      have h1 := Real.one_le_rpow r1 hM
      have h2 := Real.one_le_exp (mul_nonneg hB (rp α).le)
      nlinarith
    have w0 := rp (-W)
    refine Real.log_le_log (by positivity) ?_
    have := mul_le_mul_of_nonneg_right w1 (zero_le_one.trans x1)
    linarith
  rw [fine_cost, l1 64 W (by norm_num), l1 5 (8 * Cn) (by norm_num), Real.rpow_add r0]
  have h4 : 0 ≤ r ^ ν * (K₀ * r ^ (2 * β)) := by
    have := rp ν
    have := rp (2 * β)
    positivity
  have h5 := mul_le_mul_of_nonneg_left l2 h4
  linarith

end Stride

/-- The mean square of a reading is the mean for the pin. -/
private theorem finePath_pinMean (r W Cn : ℝ) (p : Patch N κ) (A : Matrix (Site N) (Site N) ℂ)
    (a b : κ → ℝ) (R : ℝ) (q : Site N → ℂ) (i : κ) :
    ∫⁻ t, ENNReal.ofReal (‖arrV A (p.colsOf Finset.univ) (dampAt t (layerA r W Cn) (p.cellsIn R)) q
      fun x => p.h ^ 2 * p.e i x‖ ^ 2) ∂boxLaw a b = pinMean r W Cn p A a b R q Set.univ i := by
  rw [pinMean, Set.indicator_univ]
  refine lintegral_congr fun t => ?_
  rw [arrR, show (fun x => p.colsOf Finset.univ x i) = fun x => p.h ^ 2 * p.e i x from
    funext fun x => finePath_col_apply p i x]

section Fine

open scoped Matrix.Norms.L2Operator

/-- (50.4) [eq:P73] in the interior of a fine layer, without a condition on the exterior. The source
`q` is arbitrary. -/
theorem fine_interior : ∀ C Cg Cn : ℝ, 1 ≤ C → 1 ≤ Cg → 1 ≤ Cn → ∃ W₀ : ℝ, ∀ W : ℝ, W₀ ≤ W →
    ∀ Cs η : ℝ, 0 < Cs → 0 < η → ∃ r₀ : ℝ, ∀ (r k : ℝ) (N : ℕ) [NeZero N] (κ : Type) [Fintype κ]
    [DecidableEq κ] (p : Patch N κ) (R : ℝ) (Z : Matrix (Site N) (Site N) ℂ) (z₀ : ℂ)
    (a b : κ → ℝ) (q : Site N → ℂ) (j : κ), r₀ ≤ r → IsSquare C Cg Cn r k p → ¬ p.IsLiteral →
    60 * Real.sqrt r ≤ R → R ≤ 70 * Real.sqrt r → p.IsExt Finset.univ z₀ Z → z₀.im ≤ 0 →
    ‖z₀‖ ≤ r ^ (-W) → PinBox (r ^ (-W)) a b → j ∈ p.cellsIn (R - r ^ (-2.15 : ℝ) / 10) →
    let A := p.matOf (Real.exp (-(Cs * k))) Z
    pinMean r W Cn p A a b R q Set.univ j ≤
      ENNReal.ofReal (Real.exp (η * r ^ (0.9 : ℝ))) * cenMean r W Cn p A a b R q := by
  intro C Cg Cn hC hCg hCn
  obtain ⟨K₀, hK₀, E⟩ := finePath_step (θ := 0.05) (β := 0.06) hC hCg hCn (by norm_num)
    (by norm_num) (by norm_num)
  refine ⟨Cn + 2, fun W hW Cs η hCs hη => ?_⟩
  obtain ⟨r₁, E⟩ := E W hW Cs (W + 8 * Cn) 0 0.01 hCs (by linarith) le_rfl (by norm_num)
  obtain ⟨r₂, G⟩ := exists_fine_path C Cg Cn (2 * K₀) hC hCg hCn (by linarith)
  obtain ⟨r₃, L⟩ := Filter.eventually_atTop.1 (finePath_total W Cn K₀ (W + 8 * Cn) 0 (ν := 0.66)
    (β := 0.06) (α := 0.01) (by linarith) (by linarith) le_rfl (by linarith) (by norm_num)
    (by norm_num) (by norm_num) hη)
  refine ⟨max r₁ (max r₂ (max r₃ 1)), ?_⟩
  intro r k N _ κ _ _ p R Z z₀ a b q j hr hsq hlit hR hR' hZ hz₀ hz₀' hB hj A
  simp only [max_le_iff] at hr
  obtain ⟨g1, g2, g3, r1⟩ := hr
  have r0 : 0 < r := by linarith
  have rp : ∀ s : ℝ, 0 < r ^ s := fun s => Real.rpow_pos_of_pos r0 s
  have hp := hsq.patch
  obtain ⟨n, pin, d, ch, hn1, hn, h0, hnj⟩ := G r k N κ p R j g2 hsq hlit hR hR' hj
  have ha0 : 0 < layerA r W Cn := mul_pos (rp _) (rp _)
  have hA : HasHeight (Real.exp (-(Cs * k)) * p.h ^ 2) A := (ext_solves hp (Real.exp_pos _) hZ).1
  -- the block on the damped cells
  have hblk : ∀ t ∈ Set.Icc a b, t ∈ Set.univ → ‖blkOn (arrY A (p.colsOf Finset.univ)
      (dampAt t (layerA r W Cn) (p.cellsIn R))) (p.cellsIn R) (p.cellsIn R)‖ ≤
        r ^ (W + 8 * Cn) * Real.exp (0 * r ^ (0.01 : ℝ)) := fun t _ _ => by
    refine (arr_blocks (mul_pos (Real.exp_pos _) (pow_pos hp.mesh_pos 2)) hA _ (fun m => ?_) ha0
      (fun m hm => ?_) (p.cellsIn R)).1.trans_eq ?_
    · unfold dampAt
      split_ifs <;> simp [ha0.le]
    · simp [dampAt, hm]
    · rw [zero_mul, Real.exp_zero, mul_one, layerA, ← Real.rpow_add r0, ← Real.rpow_neg r0.le]
      exact congrArg (r ^ ·) (by ring)
  obtain ⟨c, hc⟩ : ∃ c, c = fine_cost r W Cn (K₀ * r ^ (2 * 0.06 : ℝ))
    (r ^ (W + 8 * Cn) * Real.exp (0 * r ^ (0.01 : ℝ))) := ⟨_, rfl⟩
  have step := fun (s : ℕ) (hs : s < n) (g : Site N → ℝ)
      (hg : IsReading p.h p.ρ C r⁻¹ (p.cell (pin s)) g) =>
    E r k N κ p R Z z₀ a b q (p.cellsIn R) (d s) (pin s) (pin (s + 1)) g Set.univ g1 hsq hlit hZ
      hz₀ hz₀' hB (ch.mem (s + 1) hs) (ch.mem (s + 1) hs) ((ch.space s hs).1.trans_eq (one_mul _))
      (ch.space s hs).2 hg (ch.hop s hs) (ch.room s hs) hblk
  rw [← hc] at step
  -- the first stride and the others
  have chain : ∀ s, 1 ≤ s → s ≤ n → pinMean r W Cn p A a b R q Set.univ (pin s) ≤
      ENNReal.ofReal (Real.exp c) ^ s * cenMean r W Cn p A a b R q := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base =>
      intro h1
      obtain ⟨l, hl, hgl⟩ := hsq.centre
      rw [finePath_cell_unique hp hl h0] at hgl
      rw [pow_one]
      exact step 0 h1 p.o hgl
    | succ s hs ih =>
      intro h1
      have h2 := step s h1 (p.e (pin s)) (hp.read (pin s))
      rw [finePath_pinMean] at h2
      refine h2.trans ?_
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_right (ih (by omega)) _
  have h1 := chain n hn1 le_rfl
  rw [hnj] at h1
  refine h1.trans (mul_le_mul_left ?_ _)
  rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_natCast_mul]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have h2 := L r g3
  rw [← hc] at h2
  rcases le_total 0 c with h3 | h3
  · exact (mul_le_mul_of_nonneg_right hn h3).trans h2
  · have h4 : (n : ℝ) * c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h3
    exact h4.trans (mul_nonneg hη.le (rp _).le)

/-- (50.4) [eq:P73] for every pin of a fine layer, on the successful exteriors. -/
theorem fine_last : ∀ C Cg Cn : ℝ, 1 ≤ C → 1 ≤ Cg → 1 ≤ Cn → ∃ W₀ : ℝ, ∀ W : ℝ, W₀ ≤ W →
    ∀ Cs η : ℝ, 0 < Cs → 0 < η → ∃ r₀ : ℝ, ∀ (r k : ℝ) (N : ℕ) [NeZero N] (κ : Type) [Fintype κ]
    [DecidableEq κ] (p : Patch N κ) (R : ℝ) (Z : Matrix (Site N) (Site N) ℂ) (z₀ : ℂ)
    (a b : κ → ℝ) (q : Site N → ℂ) (j : κ), r₀ ≤ r → IsSquare C Cg Cn r k p → ¬ p.IsLiteral →
    60 * Real.sqrt r ≤ R → R ≤ 70 * Real.sqrt r → p.IsExt Finset.univ z₀ Z → z₀.im ≤ 0 →
    ‖z₀‖ ≤ r ^ (-W) → PinBox (r ^ (-W)) a b → j ∈ p.cellsIn R →
    let A := p.matOf (Real.exp (-(Cs * k))) Z
    pinMean r W Cn p A a b R q (GoodExt r W Cn p A a b R) j ≤
      ENNReal.ofReal (Real.exp (η * r ^ (0.9 : ℝ))) * cenMean r W Cn p A a b R q := by
  intro C Cg Cn hC hCg hCn
  obtain ⟨K₀, hK₀, E⟩ := finePath_step (θ := 0.18) (β := 0.2) hC hCg hCn (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨W₀, I⟩ := fine_interior C Cg Cn hC hCg hCn
  refine ⟨max W₀ (Cn + 2), fun W hW Cs η hCs hη => ?_⟩
  obtain ⟨hW₀, hW⟩ := max_le_iff.1 hW
  obtain ⟨C', r₄, Q⟩ := array_success Cn W hCn (by linarith)
  obtain ⟨M, hM⟩ : ∃ M, M = max C' 0 := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := hM ▸ le_max_right _ _
  obtain ⟨r₁, E⟩ := E W hW Cs M 1 0.16 hCs hM0 zero_le_one (by norm_num)
  obtain ⟨r₂, I⟩ := I W hW₀ Cs (η / 2) hCs (half_pos hη)
  obtain ⟨r₃, L⟩ := Filter.eventually_atTop.1 (finePath_total W Cn K₀ M 1 (ν := 0)
    (β := 0.2) (α := 0.16) (by linarith) (by linarith) zero_le_one hM0 (by norm_num)
    (by norm_num) (by norm_num) (half_pos hη))
  obtain ⟨r₅, L'⟩ := Filter.eventually_atTop.1
    ((tendsto_rpow_atTop (show (0 : ℝ) < 0.8 by norm_num)).eventually_ge_atTop (4 * K₀))
  refine ⟨max (max r₁ r₂) (max (max r₃ r₄) (max r₅ (100 * C))), ?_⟩
  intro r k N _ κ _ _ p R Z z₀ a b q j hr hsq hlit hR hR' hZ hz₀ hz₀' hB hj A
  simp only [max_le_iff] at hr
  obtain ⟨⟨g1, g2⟩, ⟨g3, g4⟩, g6, g7⟩ := hr
  have r100 : 100 ≤ r := by linarith
  have r0 : 0 < r := by linarith
  have r1 : 1 ≤ r := by linarith
  have rp : ∀ s : ℝ, 0 < r ^ s := fun s => Real.rpow_pos_of_pos r0 s
  have ra : ∀ s t : ℝ, r ^ s * r ^ t = r ^ (s + t) := fun s t => (Real.rpow_add r0 s t).symm
  have mono : ∀ {s t : ℝ}, s ≤ t → r ^ s ≤ r ^ t := fun h =>
    Real.rpow_le_rpow_of_exponent_le r1 h
  have hp := hsq.patch
  have hh := hp.mesh_pos
  have hhρ := hp.mesh_le
  have hρ0 : 0 < p.ρ := hh.trans_le hhρ
  have hρ := finePath_scale hsq hlit
  have hC0 : 0 < C := by linarith
  have hCρ : p.ρ ≤ C * p.ρ := le_mul_of_one_le_left hρ0.le hC
  have hs1 : 1 ≤ Real.sqrt r := Real.one_le_sqrt.2 r1
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = r ^ (-2.15 : ℝ) / 10 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := hδ ▸ by have := rp (-2.15); positivity
  have hle : ∀ S j', pinMean r W Cn p A a b R q S j' ≤ pinMean r W Cn p A a b R q Set.univ j' :=
    fun S j' => lintegral_mono fun t => by
      rw [Set.indicator_univ]
      exact Set.indicator_le_self _ _ _
  by_cases hjin : j ∈ p.cellsIn (R - δ)
  · refine (hle _ j).trans ((I r k N κ p R Z z₀ a b q j g2 hsq hlit hR hR' hZ hz₀ hz₀' hB
      (hδ ▸ hjin)).trans (mul_le_mul_left ?_ _))
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have := rp 0.9
    nlinarith
  -- the pin near the boundary and the inner pin on its segment
  obtain ⟨xj, hxj, hxd⟩ : ∃ x ∈ p.cell j, R - δ < p.radOf x := by
    rw [finePath_mem_in] at hjin
    push Not at hjin
    exact hjin
  have hxR := finePath_mem_in.1 hj xj hxj
  have small : 100 * (C * p.ρ) ≤ r ^ (-3 : ℝ) := by
    calc _ = 100 * C * p.ρ := by ring
      _ ≤ r * r ^ (-20 : ℝ) := by rw [hρ]; gcongr
      _ = r ^ (-19 : ℝ) := by
          nth_rewrite 1 [← Real.rpow_one r]
          rw [ra]
          norm_num
      _ ≤ _ := mono (by norm_num)
  have r3 : r ^ (-3 : ℝ) ≤ r ^ (-2.15 : ℝ) := mono (by norm_num)
  have hCδ : 6 * (C * p.ρ) ≤ δ := by
    rw [hδ]
    linarith
  have hδ1 : δ ≤ 1 := by
    have h1 : r ^ (-2.15 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos r1 (by norm_num)
    rw [hδ]
    linarith
  obtain ⟨z, -, zd, zr, zz⟩ := finePath_segment hh xj
  have hτ0 : 0 ≤ R - 2 * δ := by linarith
  have hτd : R - 2 * δ ≤ p.radOf xj := by linarith
  have hzr : p.radOf (z (R - 2 * δ)) ≤ R - 2 * δ + p.h := zr _ hτ0
  obtain ⟨i, hi, hzi⟩ := finePath_region hsq (R := R - δ) hzr (by linarith) (by linarith)
  have hzx : sdist p.h (z (R - 2 * δ)) xj ≤ 2 * δ + p.h := by
    have h1 := zz _ _ hτd
    replace zd : z (p.radOf xj) = xj := zd
    rw [zd] at h1
    linarith
  have hstep : layerStep r p = r⁻¹ := by
    unfold layerStep
    split_ifs
    rfl
  have hlB : layerB r p = Real.exp (1 * r ^ (0.16 : ℝ)) := by
    unfold layerB
    split_ifs
    rw [one_mul]
  have hrinv : r⁻¹ = r ^ (-1 : ℝ) := (Real.rpow_neg_one r).symm
  have hri1 : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ r1
  have e18 : r ^ (-2 : ℝ) * r ^ (0.2 : ℝ) = r ^ (-1.8 : ℝ) := by rw [ra]; norm_num
  have hroom : 4 * K₀ * r ^ (-1.8 : ℝ) ≤ r⁻¹ := by
    calc _ ≤ r ^ (0.8 : ℝ) * r ^ (-1.8 : ℝ) := mul_le_mul_of_nonneg_right (L' r g6) (rp _).le
      _ = _ := by rw [ra, hrinv]; norm_num
  have hCr : 100 * (C * p.ρ) ≤ r⁻¹ := small.trans (by rw [hrinv]; exact mono (by norm_num))
  have hA : HasHeight (Real.exp (-(Cs * k)) * p.h ^ 2) A := (ext_solves hp (Real.exp_pos _) hZ).1
  have hsucc : ∀ t ∈ Set.Icc a b, t ∈ GoodExt r W Cn p A a b R →
      ‖blkOn (arrY A (p.colsOf Finset.univ) (dampAt t (layerA r W Cn) (p.cellsIn R)))
        (p.cellsIn (R + layerStep r p)) (p.cellsIn (R + layerStep r p))‖ ≤
          r ^ M * Real.exp (1 * r ^ (0.16 : ℝ)) := fun t ht hgood => by
    refine (Q r N κ p A _ R a b g4 hh (mul_pos (Real.exp_pos _) (pow_pos hh 2)) hA hB t ht
      hgood).trans ?_
    rw [hlB]
    exact mul_le_mul_of_nonneg_right (mono (hM ▸ le_max_left _ _)) (Real.exp_pos _).le
  have hjP : j ∈ p.cellsIn (R + layerStep r p) := finePath_mem_in.2 fun x hx => by
    have := finePath_mem_in.1 hj x hx
    rw [hstep]
    linarith [inv_pos.2 r0]
  have last := E r k N κ p R Z z₀ a b q (p.cellsIn (R + layerStep r p)) (r ^ (-2 : ℝ)) i j (p.e i)
    (GoodExt r W Cn p A a b R) g1 hsq hlit hZ hz₀ hz₀' hB hj hjP
    (by rw [hρ, ra]; exact mono (by norm_num))
    (by rw [e18]; exact mono (by norm_num)) (hp.read i)
    (fun x hx y hy => by
      have h1 := finePath_diam hh (hp.box i) hx hzi
      have h2 := finePath_diam hh (hp.box j) hxj hy
      have h3 := finePath_tri hh x (z (R - 2 * δ)) y
      have h4 := finePath_tri hh (z (R - 2 * δ)) xj y
      have h5 : 3 * δ ≤ r ^ (-2 : ℝ) * r ^ (-0.04 : ℝ) := by
        have h6 : r ^ (-2.15 : ℝ) ≤ r ^ (-2.04 : ℝ) := mono (by norm_num)
        rw [ra, show (-2 + -0.04 : ℝ) = -2.04 by norm_num, hδ]
        linarith [rp (-2.15)]
      linarith)
    (fun x y hy hxy => by
      rw [e18] at hxy
      have h1 := finePath_mem_in.1 hi y hy
      have h2 := finePath_rad p hh x y
      have h3 : 0 < C * p.ρ := mul_pos hC0 hρ0
      have h4 : 0 < r⁻¹ := inv_pos.2 r0
      refine finePath_region hsq (S := R + r⁻¹ / 2) (by linarith) (by linarith) ?_
      rw [hstep]
      linarith)
    hsucc
  rw [finePath_pinMean] at last
  have inner := I r k N κ p R Z z₀ a b q i g2 hsq hlit hR hR' hZ hz₀ hz₀' hB (hδ ▸ hi)
  refine last.trans ((mul_le_mul_right inner _).trans ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) _
  have h1 := L r g3
  rw [Real.rpow_zero, one_mul] at h1
  linarith

end Fine

end AndersonEdge.Layers
