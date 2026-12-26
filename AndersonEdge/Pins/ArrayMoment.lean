module

public import AndersonEdge.Pins.SignedPair
public import AndersonEdge.Readings.Square

/-!
# The signed pair on the ring

The averages (48.3) [eq:P61] and (48.6) [eq:P64] for the ring between the radii `20 √r` and `R` of a
square, uniformly in the exterior, and the lower bound of the defect, §§48.2, 48.3
[sub:fractional-2], [sub:fractional-3].
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge.Pins

open Readings Anderson2D.Boundary

variable {N : ℕ} [NeZero N] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The pairs kept in §48.2 [sub:fractional-2]: distinct cells between the radii `40 √r` and
`56 √r` at distance at most `Cp ρ r²`; neighbouring sites in the literal regime. -/
structure NearPair (Cp r : ℝ) (p : Patch N κ) (i j : κ) : Prop where
  /-- The cells are distinct. -/
  ne : i ≠ j
  /-- The radii. -/
  radii : i ∈ p.cellsRing (40 * Real.sqrt r) (56 * Real.sqrt r) ∧
    j ∈ p.cellsRing (40 * Real.sqrt r) (56 * Real.sqrt r)
  /-- The distance. -/
  dist : ∃ x ∈ p.cell i, ∃ y ∈ p.cell j, sdist p.h x y ≤ Cp * p.ρ * r ^ 2
  /-- The literal regime. -/
  literal : p.IsLiteral → p.AdjCell i j

/-! ### Large values of `r` -/

section Large

open Filter Topology Asymptotics

private lemma array_rpow_lt {a b : ℝ} (h : a < b) :
    (fun r : ℝ => r ^ a) =o[atTop] fun r : ℝ => r ^ b := by
  refine isLittleO_of_tendsto' ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with r hr h0
    exact absurd h0 (Real.rpow_pos_of_pos hr b).ne'
  · refine (tendsto_rpow_neg_atTop (sub_pos.2 h)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    rw [← Real.rpow_sub hr, neg_sub]

private lemma array_const_lt (a : ℝ) {b : ℝ} (hb : 0 < b) :
    (fun _ : ℝ => a) =o[atTop] fun r : ℝ => r ^ b :=
  (isLittleO_const_left).2 (Or.inr (tendsto_norm_atTop_atTop.comp (tendsto_rpow_atTop hb)))

private lemma array_exp_zero (A : ℝ) {b s : ℝ} (hb : 0 < b) (hs : 0 < s) :
    Tendsto (fun r : ℝ => r ^ A * Real.exp (-(b * r ^ s))) atTop (𝓝 0) := by
  refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (A / s) b hb).comp
    (tendsto_rpow_atTop hs)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [Function.comp_apply, ← Real.rpow_mul hr.le, mul_div_cancel₀ _ hs.ne', neg_mul]

/-- The logarithm of the bound of (48.3) [eq:P61] is of lower order than `r^{0.9}`. -/
private lemma array_exponents (Cn C₁ K₀ L c W : ℝ) {η : ℝ} (hη : 0 < η) : ∀ᶠ r : ℝ in atTop,
    C₁ * r ^ (20 / 19 - 0.155 : ℝ) + (Real.log 7 + W * Real.log r + r ^ (0.16 : ℝ)) +
      (r ^ Cn * Real.exp (-(1 / 2 * r ^ (0.16 : ℝ))) +
        48 * (r ^ (Cn + 0.155) * Real.exp (-(1 / 2 * r ^ (0.005 : ℝ))))) +
      K₀ * (r ^ (0.4 : ℝ) * (L + r ^ (0.16 : ℝ) + (W + 0.155) * Real.log r)) + c ≤
        η * r ^ (0.9 : ℝ) := by
  have p9 : (0 : ℝ) < 0.9 := by norm_num
  have lg : Real.log =o[atTop] fun r : ℝ => r ^ (0.9 : ℝ) := isLittleO_log_rpow_atTop p9
  have z : ∀ f : ℝ → ℝ, Tendsto f atTop (𝓝 0) → f =o[atTop] fun r : ℝ => r ^ (0.9 : ℝ) :=
    fun f hf => ((isLittleO_one_iff ℝ).2 hf).trans (array_const_lt 1 p9)
  have a1 := (array_rpow_lt (a := 20 / 19 - 0.155) (b := 0.9) (by norm_num)).const_mul_left C₁
  have a2 := ((array_const_lt (Real.log 7) p9).add (lg.const_mul_left W)).add
    (array_rpow_lt (a := 0.16) (b := 0.9) (by norm_num))
  have a3 := (z _ (array_exp_zero Cn (b := 1 / 2) (s := 0.16) (by norm_num) (by norm_num))).add
    ((z _ (array_exp_zero (Cn + 0.155) (b := 1 / 2) (s := 0.005) (by norm_num)
      (by norm_num))).const_mul_left 48)
  have a4 : (fun r : ℝ => r ^ (0.4 : ℝ) * (L + r ^ (0.16 : ℝ) + (W + 0.155) * Real.log r))
      =o[atTop] fun r : ℝ => r ^ (0.9 : ℝ) := by
    have h1 : (fun r : ℝ => L + r ^ (0.16 : ℝ) + (W + 0.155) * Real.log r) =o[atTop]
        fun r : ℝ => r ^ (0.5 : ℝ) :=
      ((array_const_lt L (by norm_num)).add (array_rpow_lt (by norm_num))).add
        ((isLittleO_log_rpow_atTop (by norm_num)).const_mul_left _)
    refine ((isBigO_refl (fun r : ℝ => r ^ (0.4 : ℝ)) atTop).mul_isLittleO h1).congr' .rfl ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    rw [← Real.rpow_add hr]
    norm_num
  have h := ((((a1.add a2).add a3).add (a4.const_mul_left K₀)).add
    (array_const_lt c p9)).bound hη
  filter_upwards [h, eventually_gt_atTop 0] with r h1 hr
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hr.le _)] at h1
  exact (Real.le_norm_self _).trans h1

/-- The bound of `pair_moment` at `1 - s = r^{-0.155}`, `r_* = exp (-r^{0.16}/2)`. -/
private lemma array_moment_bound (Cn C₁ K₀ R₀ c W : ℝ) {η : ℝ} (hC₁ : 0 < C₁) (hR₀ : 0 ≤ R₀)
    (hc : 0 < c) (hc1 : c ≤ 1) (hW : 0 ≤ W) (hη : 0 < η) :
    ∀ᶠ r : ℝ in atTop, ∀ (k : ℝ) (n m : ℕ), k ≤ r ^ (20 / 19 : ℝ) → (n : ℝ) ≤ r ^ Cn →
      (m : ℝ) ≤ K₀ * r ^ (0.4 : ℝ) → ∀ δ q w : ℝ, δ = r ^ (-0.155 : ℝ) →
      q = Real.exp (-(r ^ (0.16 : ℝ) / 2)) → w = r ^ (-W) →
      Real.exp (C₁ * k) ^ δ * (7 / (w * q ^ 2)) ^ (1 - δ) * (1 + q + 48 * q ^ δ / δ) ^ n *
        (((1 + 4 / q ^ 2) ^ (1 - δ) * (8 * (3 + R₀ / w) / δ)) ^ m * c ^ (-(1 - δ))) ≤
          Real.exp (η * r ^ (0.9 : ℝ)) := by
  filter_upwards [array_exponents Cn C₁ K₀ (Real.log (40 * (3 + R₀))) (-Real.log c) W hη,
    eventually_ge_atTop 1] with r hr r1 k n m hk hn hm δ q w hδ hq hw
  have r0 : 0 < r := by linarith
  have rp : ∀ s : ℝ, 0 < r ^ s := fun s => Real.rpow_pos_of_pos r0 s
  have lr : 0 ≤ Real.log r := Real.log_nonneg r1
  have δ0 : 0 < δ := hδ ▸ rp _
  have δ1 : δ ≤ 1 := hδ ▸ Real.rpow_le_one_of_one_le_of_nonpos r1 (by norm_num)
  have q0 : 0 < q := hq ▸ Real.exp_pos _
  have w0 : 0 < w := hw ▸ rp _
  have hδi : δ⁻¹ = r ^ (0.155 : ℝ) := by rw [hδ, ← Real.rpow_neg r0.le, neg_neg]
  have hδi' : δ⁻¹ = Real.exp (0.155 * Real.log r) := by
    rw [hδi, Real.rpow_def_of_pos r0, mul_comm]
  have hwi : w⁻¹ = Real.exp (W * Real.log r) := by
    rw [hw, ← Real.rpow_neg r0.le, neg_neg, Real.rpow_def_of_pos r0, mul_comm]
  have hq2 : (q ^ 2)⁻¹ = Real.exp (r ^ (0.16 : ℝ)) := by
    rw [hq, ← Real.exp_natCast_mul, ← Real.exp_neg]
    exact congrArg Real.exp (by push_cast; ring)
  have r16 := rp 0.16
  -- the cap
  have b1 : Real.exp (C₁ * k) ^ δ ≤ Real.exp (C₁ * r ^ (20 / 19 - 0.155 : ℝ)) := by
    rw [← Real.exp_mul, Real.exp_le_exp, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC₁.le
    calc k * δ ≤ r ^ (20 / 19 : ℝ) * δ := mul_le_mul_of_nonneg_right hk δ0.le
      _ = _ := by rw [hδ, ← Real.rpow_add r0]; norm_num
  -- the displacement
  have b2 : (7 / (w * q ^ 2)) ^ (1 - δ) ≤
      Real.exp (Real.log 7 + W * Real.log r + r ^ (0.16 : ℝ)) := by
    have e : 7 / (w * q ^ 2) = Real.exp (Real.log 7 + W * Real.log r + r ^ (0.16 : ℝ)) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num), ← hwi, ← hq2]
      field_simp
    have h1 : 1 ≤ 7 / (w * q ^ 2) := by
      rw [e]
      refine Real.one_le_exp ?_
      have := Real.log_nonneg (show (1 : ℝ) ≤ 7 by norm_num)
      positivity
    calc _ ≤ (7 / (w * q ^ 2)) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
      _ = _ := by rw [Real.rpow_one, e]
  -- the change of the variables
  have hqδ : q ^ δ = Real.exp (-(1 / 2 * r ^ (0.005 : ℝ))) := by
    rw [hq, ← Real.exp_mul, hδ]
    refine congrArg Real.exp ?_
    have : r ^ (0.005 : ℝ) = r ^ (0.16 : ℝ) * r ^ (-0.155 : ℝ) := by
      rw [← Real.rpow_add r0]; norm_num
    rw [this]
    ring
  have hq' : q = Real.exp (-(1 / 2 * r ^ (0.16 : ℝ))) := by
    rw [hq]
    exact congrArg Real.exp (by ring)
  have b3 : (1 + q + 48 * q ^ δ / δ) ^ n ≤
      Real.exp (r ^ Cn * Real.exp (-(1 / 2 * r ^ (0.16 : ℝ))) +
        48 * (r ^ (Cn + 0.155) * Real.exp (-(1 / 2 * r ^ (0.005 : ℝ))))) := by
    have x0 : 0 ≤ 48 * q ^ δ / δ := by have := Real.rpow_nonneg q0.le δ; positivity
    calc _ ≤ Real.exp (q + 48 * q ^ δ / δ) ^ n := by
          refine pow_le_pow_left₀ (by linarith) ?_ n
          linarith [Real.add_one_le_exp (q + 48 * q ^ δ / δ)]
      _ = Real.exp (n * (q + 48 * q ^ δ / δ)) := by rw [← Real.exp_natCast_mul]
      _ ≤ Real.exp (r ^ Cn * (q + 48 * q ^ δ / δ)) := by gcongr
      _ = _ := by
          refine congrArg Real.exp ?_
          rw [Real.rpow_add r0, ← hδi, ← hqδ, ← hq']
          ring
  -- the sparse set
  have b4 : ((1 + 4 / q ^ 2) ^ (1 - δ) * (8 * (3 + R₀ / w) / δ)) ^ m ≤
      Real.exp (K₀ * (r ^ (0.4 : ℝ) *
        (Real.log (40 * (3 + R₀)) + r ^ (0.16 : ℝ) + (W + 0.155) * Real.log r))) := by
    have eq : 1 ≤ (q ^ 2)⁻¹ := hq2 ▸ Real.one_le_exp r16.le
    have ew : 1 ≤ w⁻¹ := hwi ▸ Real.one_le_exp (by positivity)
    have h1 : (1 + 4 / q ^ 2) ^ (1 - δ) ≤ 5 * (q ^ 2)⁻¹ := by
      have h0 : 1 ≤ 1 + 4 / q ^ 2 := by have : 0 ≤ 4 / q ^ 2 := by positivity
                                        linarith
      calc _ ≤ (1 + 4 / q ^ 2) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h0 (by linarith)
        _ ≤ _ := by rw [Real.rpow_one, div_eq_mul_inv]; linarith
    have h2 : 8 * (3 + R₀ / w) / δ ≤ 8 * ((3 + R₀) * w⁻¹) * δ⁻¹ := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      have : 3 + R₀ * w⁻¹ ≤ (3 + R₀) * w⁻¹ := by linarith
      gcongr
    have hL : 0 ≤ Real.log (40 * (3 + R₀)) := Real.log_nonneg (by linarith)
    have h3 : (1 + 4 / q ^ 2) ^ (1 - δ) * (8 * (3 + R₀ / w) / δ) ≤
        Real.exp (Real.log (40 * (3 + R₀)) + r ^ (0.16 : ℝ) + (W + 0.155) * Real.log r) := by
      calc _ ≤ 5 * (q ^ 2)⁻¹ * (8 * ((3 + R₀) * w⁻¹) * δ⁻¹) := by
            have : 0 ≤ R₀ / w := by positivity
            gcongr
        _ = 40 * (3 + R₀) * (q ^ 2)⁻¹ * (w⁻¹ * δ⁻¹) := by ring
        _ = _ := by
            rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity), add_mul, Real.exp_add,
              hq2, hwi, hδi']
    have h0 : 0 ≤ (1 + 4 / q ^ 2) ^ (1 - δ) * (8 * (3 + R₀ / w) / δ) := by positivity
    refine (pow_le_pow_left₀ h0 h3 m).trans ?_
    rw [← Real.exp_natCast_mul, ← mul_assoc]
    gcongr
  -- the test
  have b5 : c ^ (-(1 - δ)) ≤ Real.exp (-Real.log c) := by
    calc _ ≤ c ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hc hc1 (by linarith)
      _ = _ := by rw [Real.rpow_neg_one, Real.exp_neg, Real.exp_log hc]
  have p3 : 0 ≤ 1 + q + 48 * q ^ δ / δ := by positivity
  have p4 : 0 ≤ (1 + 4 / q ^ 2) ^ (1 - δ) * (8 * (3 + R₀ / w) / δ) := by positivity
  calc _ ≤ Real.exp (C₁ * r ^ (20 / 19 - 0.155 : ℝ)) *
        Real.exp (Real.log 7 + W * Real.log r + r ^ (0.16 : ℝ)) *
        Real.exp (r ^ Cn * Real.exp (-(1 / 2 * r ^ (0.16 : ℝ))) +
          48 * (r ^ (Cn + 0.155) * Real.exp (-(1 / 2 * r ^ (0.005 : ℝ))))) *
        (Real.exp (K₀ * (r ^ (0.4 : ℝ) *
          (Real.log (40 * (3 + R₀)) + r ^ (0.16 : ℝ) + (W + 0.155) * Real.log r))) *
            Real.exp (-Real.log c)) := by gcongr
    _ ≤ _ := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        linarith

/-- The collar for large `r`: the readings cost `exp (2 r^{0.16})` and a power of `r`, and the
boundary term is small. -/
private lemma array_collar_large (K C c B D : ℝ) (hK : 0 < K) (hC : 1 ≤ C) (hc : 0 < c)
    (hB : 0 ≤ B) : ∀ᶠ r : ℝ in atTop, ∀ k : ℝ, k ≤ r ^ (20 / 19 : ℝ) →
    K * (r ^ D * Real.exp (2 * r ^ (0.16 : ℝ))) +
      K * C ^ 2 * (Real.exp (B * k) * Real.exp (-(c * r ^ (20.5 : ℝ)))) ≤
        Real.exp (r ^ (0.18 : ℝ)) := by
  have p : (0 : ℝ) < 0.18 := by norm_num
  have a1 := (((array_const_lt (Real.log (2 * K)) p).add
    ((isLittleO_log_rpow_atTop p).const_mul_left D)).add
      ((array_rpow_lt (a := 0.16) (b := 0.18) (by norm_num)).const_mul_left 2)).bound one_pos
  have a2 := (array_const_lt (Real.log (2 * (K * C ^ 2))) p).bound one_pos
  have a3 := ((array_rpow_lt (a := 20 / 19) (b := 20.5) (by norm_num)).const_mul_left B).bound hc
  filter_upwards [a1, a2, a3, eventually_gt_atTop 0] with r h1 h2 h3 r0 k hk
  have rp : ∀ s : ℝ, 0 < r ^ s := fun s => Real.rpow_pos_of_pos r0 s
  rw [one_mul, Real.norm_of_nonneg (rp _).le] at h1 h2
  rw [Real.norm_of_nonneg (rp _).le] at h3
  replace h1 := (Real.le_norm_self _).trans h1
  replace h2 := (Real.le_norm_self _).trans h2
  replace h3 := (Real.le_norm_self _).trans h3
  have e1 : K * (r ^ D * Real.exp (2 * r ^ (0.16 : ℝ))) ≤ Real.exp (r ^ (0.18 : ℝ)) / 2 := by
    rw [le_div_iff₀ two_pos]
    calc _ = Real.exp (Real.log (2 * K) + D * Real.log r + 2 * r ^ (0.16 : ℝ)) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity), Real.rpow_def_of_pos r0,
            mul_comm (Real.log r)]
          ring
      _ ≤ _ := Real.exp_le_exp.2 h1
  have e2 : K * C ^ 2 * (Real.exp (B * k) * Real.exp (-(c * r ^ (20.5 : ℝ)))) ≤
      Real.exp (r ^ (0.18 : ℝ)) / 2 := by
    have h4 : Real.exp (B * k) * Real.exp (-(c * r ^ (20.5 : ℝ))) ≤ 1 := by
      rw [← Real.exp_add, Real.exp_le_one_iff]
      have := mul_le_mul_of_nonneg_left hk hB
      linarith
    have h5 : 2 * (K * C ^ 2) ≤ Real.exp (r ^ (0.18 : ℝ)) := by
      rw [← Real.exp_log (show 0 < 2 * (K * C ^ 2) by positivity)]
      exact Real.exp_le_exp.2 h2
    have h6 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ K * C ^ 2 by positivity)
    linarith
  linarith

end Large

/-! ### Cells of the ring -/

section Geometry

private lemma array_cyc (x y : ZMod N) : cyclicDist x y = (x - y).valMinAbs.natAbs := by
  rw [ZMod.valMinAbs_natAbs_eq_min, cyclicDist, ← neg_sub x y, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

private lemma array_torus (x y : Site N) :
    torusDist x y = max (x.1 - y.1).valMinAbs.natAbs (x.2 - y.2).valMinAbs.natAbs := by
  rw [torusDist, array_cyc, array_cyc]

omit [NeZero N] in
private lemma array_comm (h : ℝ) (x y : Site N) : sdist h x y = sdist h y x := by
  simp only [sdist, torusDist, cyclicDist, min_comm]

private lemma array_tri {h : ℝ} (hh : 0 < h) (x y z : Site N) :
    sdist h x z ≤ sdist h x y + sdist h y z := by
  have key : ∀ a b c : ZMod N, (a - c).valMinAbs.natAbs ≤
      (a - b).valMinAbs.natAbs + (b - c).valMinAbs.natAbs := fun a b c => by
    have h := ZMod.natAbs_valMinAbs_add_le (a - b) (b - c)
    rw [sub_add_sub_cancel] at h
    exact h.trans (Int.natAbs_add_le _ _)
  have h1 := key x.1 y.1 z.1
  have h2 := key x.2 y.2 z.2
  have h3 : torusDist x z ≤ torusDist x y + torusDist y z := by
    simp only [array_torus]
    omega
  have h4 : (torusDist x z : ℝ) ≤ torusDist x y + torusDist y z := by exact_mod_cast h3
  simp only [sdist]
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left h4 hh.le

omit [NeZero N] in
/-- Two sites of a rectangle of scale `ρ` are at distance at most `C ρ`. -/
private lemma array_diam {h ρ C : ℝ} (hh : 0 < h) {Q : Finset (Site N)} (hQ : IsBox h ρ C Q)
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

private lemma array_hop_dist {x y : Site N} (h : hopping N x y ≠ 0) : torusDist y x ≤ 1 := by
  have h1 : (1 : ZMod N).valMinAbs.natAbs ≤ 1 := by
    rw [ZMod.valMinAbs_natAbs_eq_min]
    exact (min_le_left _ _).trans ((ZMod.val_one_eq_one_mod N).trans_le (Nat.mod_le _ _))
  have h2 : (-1 : ZMod N).valMinAbs.natAbs ≤ 1 := by rwa [ZMod.natAbs_valMinAbs_neg]
  have h3 : y = x + (1, 0) ∨ y = x - (1, 0) ∨ y = x + (0, 1) ∨ y = x - (0, 1) := by
    by_contra h0
    simp only [not_or] at h0
    refine h ?_
    rw [hopping, Matrix.of_apply, ite_eq_right h0.1, ite_eq_right h0.2.1, ite_eq_right h0.2.2.1,
      ite_eq_right h0.2.2.2]
    norm_num
  rcases h3 with rfl | rfl | rfl | rfl <;> simpa [array_torus] using by assumption

omit [Fintype κ] [DecidableEq κ] in
private lemma array_rad (p : Patch N κ) (hh : 0 < p.h) (x y : Site N) :
    p.radOf x ≤ sdist p.h x y + p.radOf y :=
  array_tri hh x y 0

omit [DecidableEq κ] in
private lemma array_mem_ring {p : Patch N κ} {R₁ R : ℝ} {l : κ} :
    l ∈ p.cellsRing R₁ R ↔ ∀ x ∈ p.cell l, R₁ ≤ p.radOf x ∧ p.radOf x ≤ R := by
  classical
  rw [Patch.cellsRing, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]

omit [DecidableEq κ] in
/-- A cell with a site between the radii `30 √r` and `59 √r` belongs to the ring. -/
private lemma array_cell_ring {C η r R : ℝ} {p : Patch N κ} (hp : IsPatch C η p) (hC : 0 ≤ C)
    (hr : C ≤ Real.sqrt r) (hR : 60 * Real.sqrt r ≤ R) {l : κ} {x : Site N} (hx : x ∈ p.cell l)
    (h1 : 30 * Real.sqrt r ≤ p.radOf x) (h2 : p.radOf x ≤ 59 * Real.sqrt r) :
    l ∈ p.cellsRing (20 * Real.sqrt r) R := by
  refine array_mem_ring.2 fun y hy => ?_
  have hh := hp.mesh_pos
  have d : sdist p.h x y ≤ Real.sqrt r := (array_diam hh (hp.box l) hx hy).trans
    ((mul_le_of_le_one_right hC hp.scale_le).trans hr)
  have a1 := array_rad p hh x y
  have a2 := array_rad p hh y x
  rw [array_comm] at a2
  have : 0 ≤ Real.sqrt r := Real.sqrt_nonneg r
  constructor <;> linarith

omit [DecidableEq κ] in
/-- The sites between the radii `30 √r` and `59 √r` are covered by the ring. -/
private lemma array_region {C Cg Cn r k R : ℝ} {p : Patch N κ} (h : IsSquare C Cg Cn r k p)
    (hC : 0 ≤ C) (hr : C ≤ Real.sqrt r) (hR : 60 * Real.sqrt r ≤ R) {x : Site N}
    (h1 : 30 * Real.sqrt r ≤ p.radOf x) (h2 : p.radOf x ≤ 59 * Real.sqrt r) :
    x ∈ p.regionOf (p.cellsRing (20 * Real.sqrt r) R) := by
  obtain ⟨l, -, hl⟩ := h.lower x (by linarith [Real.sqrt_nonneg r])
  exact ⟨l, array_cell_ring h.patch hC hr hR hl h1 h2, hl⟩

omit [DecidableEq κ] in
private lemma array_near_ring {r R : ℝ} {p : Patch N κ} (hR : 60 * Real.sqrt r ≤ R) {l : κ}
    (h : l ∈ p.cellsRing (40 * Real.sqrt r) (56 * Real.sqrt r)) :
    l ∈ p.cellsRing (20 * Real.sqrt r) R := by
  refine array_mem_ring.2 fun x hx => ?_
  have h1 := array_mem_ring.1 h x hx
  have : 0 ≤ Real.sqrt r := Real.sqrt_nonneg r
  constructor <;> linarith [h1.1, h1.2]

omit [Fintype κ] [DecidableEq κ] in
private lemma array_patch_mono {C η η' : ℝ} {p : Patch N κ} (h : IsPatch C η p) (hη : η ≤ η') :
    IsPatch C η' p :=
  ⟨h.mesh_pos, h.mesh_le, h.scale_le, h.side, h.box, h.disj,
    fun l => ⟨(h.read l).toIsBump, (h.read l).total.trans hη, (h.read l).margin⟩,
    h.read_o.imp fun _ e => ⟨e.toIsBump, e.total.trans hη, e.margin⟩, h.room⟩

private lemma array_guard_mono {C m₀ h : ℝ} {S S' : Set (Site N)} {V : Site N → ℝ}
    (hS : S' ⊆ S) (hg : GuardOK C m₀ h S V) : GuardOK C m₀ h S' V := by
  have key : ∀ f : Site N → ℝ, Packet.SuppIn S' f → Packet.SuppIn S f := fun f hf x hx =>
    hf x fun h' => hx (hS h')
  exact ⟨fun s h1 h2 a f hf => hg.small s h1 h2 a f fun x hx => hf x fun h' => hx ⟨hS h'.1, h'.2⟩,
    fun f hf => hg.lower f (key f hf), fun f g hf hg' => hg.upper f g (key f hf) (key g hg')⟩

private lemma array_local_mono (h : ℝ) {S S' : Set (Site N)} (hS : S' ⊆ S)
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

end Geometry

/-! ### Norms of the compression -/

section Norms

open Matrix
open scoped Matrix.Norms.L2Operator

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

omit [DecidableEq V] in
private lemma array_vecSq (v : V → ℂ) : vecSq v = ‖WithLp.toLp 2 v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, vecSq]

omit [DecidableEq V] in
private lemma array_vecSq_nonneg (v : V → ℂ) : 0 ≤ vecSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The response to a source is bounded by the height. -/
private lemma array_response {ε : ℝ} (hε : 0 < ε) {A : Matrix V V ℂ}
    (hA : HasHeight ε A) (J : Matrix V ι ℝ) {z : ι → ℂ} (hz : ∀ m, (z m).im ≤ 0)
    (u : V → ℂ) : vecSq (arrG A J z *ᵥ u) ≤ ε⁻¹ ^ 2 * vecSq u := by
  have h1 := (arr_isUnit hε hA J hz).2
  have h2 := (Matrix.l2_opNorm_mulVec (arrG A J z) (WithLp.toLp 2 u)).trans
    (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
  rw [array_vecSq, array_vecSq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h2 2

omit [DecidableEq V] in
/-- The norm of the columns, from the sums of the squares. -/
private lemma array_cols {B : ℝ} (J : Matrix V ι ℝ) (hB : ∀ l, ∑ x, J x l ^ 2 ≤ B) :
    ‖colC J‖ ^ 2 ≤ Fintype.card ι * B := by
  have hB' : 0 ≤ Fintype.card ι * B := by
    rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_nonneg fun l _ => (Finset.sum_nonneg fun x _ => sq_nonneg (J x l)).trans (hB l)
  have h1 : ‖colC J‖ ≤ Real.sqrt (Fintype.card ι * B) := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun u => ?_
    have h2 : vecSq (colC J *ᵥ WithLp.ofLp u) ≤ Fintype.card ι * B * ‖u‖ ^ 2 := by
      have h3 : ∀ x, ‖(colC J *ᵥ WithLp.ofLp u) x‖ ^ 2 ≤ (∑ l, J x l ^ 2) * ‖u‖ ^ 2 := fun x => by
        have h4 : ‖(colC J *ᵥ WithLp.ofLp u) x‖ ≤ ∑ l, |J x l| * ‖u l‖ := by
          rw [Matrix.mulVec, dotProduct]
          refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun l _ => ?_))
          rw [norm_mul, colC, Matrix.map_apply, Complex.norm_real, Real.norm_eq_abs]
        refine (pow_le_pow_left₀ (norm_nonneg _) h4 2).trans
          ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (le_of_eq ?_))
        simp only [sq_abs, EuclideanSpace.norm_sq_eq]
      calc _ ≤ ∑ x, (∑ l, J x l ^ 2) * ‖u‖ ^ 2 := Finset.sum_le_sum fun x _ => h3 x
        _ = (∑ l, ∑ x, J x l ^ 2) * ‖u‖ ^ 2 := by rw [← Finset.sum_mul, Finset.sum_comm]
        _ ≤ (∑ _l : ι, B) * ‖u‖ ^ 2 := by gcongr with l; exact hB l
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    rw [array_vecSq] at h2
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt hB']
    exact h2
  calc _ ≤ Real.sqrt (Fintype.card ι * B) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = _ := Real.sq_sqrt hB'

/-- The compression is bounded by the height and the sums of the squares of the columns. -/
private lemma array_norm {ε B : ℝ} (hε : 0 < ε) {A : Matrix V V ℂ} (hA : HasHeight ε A)
    (J : Matrix V ι ℝ) {z : ι → ℂ} (hz : ∀ m, (z m).im ≤ 0) (hB : ∀ l, ∑ x, J x l ^ 2 ≤ B) :
    ‖arrY A J z‖ ≤ ε⁻¹ * (Fintype.card ι * B) := by
  have hJ : (colC J)ᵀ = (colC J)ᴴ := by
    ext i j
    simp [colC]
  have h1 := (arr_isUnit hε hA J hz).2
  rw [arrY, hJ]
  calc _ ≤ ‖(colC J)ᴴ‖ * ‖arrG A J z‖ * ‖colC J‖ :=
        (Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ = ‖arrG A J z‖ * ‖colC J‖ ^ 2 := by rw [Matrix.l2_opNorm_conjTranspose]; ring
    _ ≤ _ := mul_le_mul h1 (array_cols J hB) (sq_nonneg _) (inv_nonneg.2 hε.le)

/-- With the damping `β` at every column the readings of a column are square summable. -/
private lemma array_column {ε β : ℝ} (hε : 0 < ε) {A : Matrix V V ℂ} (hA : HasHeight ε A)
    (J : Matrix V ι ℝ) {z : ι → ℂ} (hβ : 0 < β) (hz : ∀ m, (z m).im ≤ -β) (j : ι) :
    ∑ l, ‖arrY A J z l j‖ ^ 2 ≤ β⁻¹ ^ 2 := by
  have h0 := (arr_blocks hε hA J (fun m => (hz m).trans (neg_nonpos.2 hβ.le)) hβ
    (P := Finset.univ) (fun m _ => hz m) Finset.univ).1
  set M := blkOn (arrY A J z) Finset.univ Finset.univ with hM
  have h1 := Matrix.l2_opNorm_mulVec M
    (WithLp.toLp 2 (Pi.single (⟨j, Finset.mem_univ j⟩ : (Finset.univ : Finset ι)) (1 : ℂ)))
  have h2 : ‖WithLp.toLp 2 (M *ᵥ Pi.single ⟨j, Finset.mem_univ j⟩ 1)‖ ^ 2 =
      ∑ l, ‖arrY A J z l j‖ ^ 2 := by
    rw [← array_vecSq, vecSq, Matrix.mulVec_single_one]
    exact Finset.sum_coe_sort Finset.univ fun l => ‖arrY A J z l j‖ ^ 2
  rw [← h2]
  refine pow_le_pow_left₀ (norm_nonneg _) (h1.trans ?_) 2
  rw [PiLp.toLp_single, PiLp.norm_single, norm_one, mul_one]
  exact h0

/-- An entry of the compression is a reading of the response to a column. -/
private lemma array_entry (A : Matrix V V ℂ) (J : Matrix V ι ℝ) (z : ι → ℂ)
    (i j : ι) : arrY A J z i j = arrE A J z (fun x => J x i) j := by
  rw [arrE, arrV, arrY, Matrix.mul_assoc, Matrix.mul_apply, dotProduct]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.transpose_apply, colC, Matrix.map_apply]
  rfl

end Norms

/-! ### The columns of a square -/

section Columns

open Matrix

omit [Fintype κ] in
/-- The sum of the squares of a column. -/
private lemma array_col_sq {C η : ℝ} {p : Patch N κ} (hp : IsPatch C η p) (hC : 0 ≤ C)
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
private lemma array_mesh {C Cg Cn r k : ℝ} {p : Patch N κ} (h : IsSquare C Cg Cn r k p) :
    p.h⁻¹ ≤ Real.exp (Cn * k) := by
  rw [← neg_neg (Cn * k), Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos _) h.mesh

omit [NeZero N] [Fintype κ] in
private lemma array_col_apply (p : Patch N κ) {T : Finset κ} {l : κ} (hl : l ∈ T) (x : Site N) :
    p.colsOf T x l = p.h ^ 2 * p.e l x := by
  rw [Patch.colsOf, Matrix.of_apply, ite_eq_left hl]

end Columns

/-! ### The defect -/

section Defect

open Matrix
open scoped ComplexOrder

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

omit [Fintype V] [DecidableEq V] in
private lemma array_pencil_apply (A : Matrix V V ℂ) (J : Matrix V ι ℝ) (z : ι → ℂ) (x y : V) :
    arrA A J z x y = A x y + ∑ m, (J x m : ℂ) * z m * J y m := by
  rw [arrA, Matrix.add_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, colC, Matrix.map_apply, Matrix.transpose_apply]

omit [Fintype V] in
/-- Real pins keep the height. -/
private lemma array_pencil_real {ε : ℝ} {A : Matrix V V ℂ} (hA : HasHeight ε A)
    (J : Matrix V ι ℝ) (s : ι → ℝ) : HasHeight ε (arrA A J (pinC s)) := by
  obtain ⟨S, hS⟩ : ∃ S : Matrix V V ℂ, S = colC J * diagonal (pinC s) * (colC J)ᵀ := ⟨_, rfl⟩
  have hT : Sᵀ = S := by
    rw [hS, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hr : S.map star = S := by
    ext x y
    rw [hS, Matrix.map_apply, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, colC, Matrix.map_apply, Matrix.transpose_apply, pinC,
      star_sum, star_mul', Complex.star_def, Complex.conj_ofReal]
  have hH : Sᴴ = S := by rw [Matrix.conjTranspose, hT, hr]
  have e : arrA A J (pinC s) = A + S := by rw [arrA, hS]
  rw [e]
  refine ⟨by rw [Matrix.transpose_add, hA.symm, hT], ?_⟩
  rw [Matrix.conjTranspose_add, hH, add_sub_add_right_eq_sub]
  exact hA.height

omit [Fintype V] [DecidableEq V] in
/-- The coefficients of the pair, as a real change followed by the damping of the two columns. -/
private lemma array_pencil_pair (A : Matrix V V ℂ) (J : Matrix V ι ℝ) (w : ℝ) {i j : ι}
    (hij : i ≠ j) (t : ι → ℝ) :
    arrA (arrA A J (pinC fun l => if l = i ∨ l = j then 0 else t l)) (J.submatrix id ![i, j])
      (fun _ => -((w : ℂ) * Complex.I)) = arrA A J (pairZ w 0 i j t) := by
  ext x y
  rw [array_pencil_apply, array_pencil_apply, array_pencil_apply, add_assoc]
  refine congrArg (A x y + ·) ?_
  have e : ∀ l, (J x l : ℂ) * pairZ w 0 i j t l * J y l =
      (J x l : ℂ) * pinC (fun l => if l = i ∨ l = j then 0 else t l) l * J y l +
        if l ∈ ({i, j} : Finset ι) then (J x l : ℂ) * -((w : ℂ) * Complex.I) * J y l else 0 := by
    intro l
    by_cases hl : l = i ∨ l = j
    · have hl' : l ∈ ({i, j} : Finset ι) := by
        rwa [Finset.mem_insert, Finset.mem_singleton]
      rw [pairZ, pinC, ite_eq_left hl, ite_eq_left hl, ite_eq_left hl']
      simp
    · have hl' : l ∉ ({i, j} : Finset ι) := by
        rwa [Finset.mem_insert, Finset.mem_singleton]
      rw [pairZ, pinC, ite_eq_right hl, ite_eq_right hl, ite_eq_right hl']
      simp
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]
  rw [Finset.sum_pair hij, Fin.sum_univ_two]
  simp

/-- The compression to the pair, from the pencil with the real pins included. -/
private lemma array_pairY (A : Matrix V V ℂ) (J : Matrix V ι ℝ) (w : ℝ) {i j : ι}
    (hij : i ≠ j) (t : ι → ℝ) :
    arrY (arrA A J (pinC fun l => if l = i ∨ l = j then 0 else t l)) (J.submatrix id ![i, j])
      (fun _ => -((w : ℂ) * Complex.I)) = pairY A J w i j t := by
  rw [pairY, arrY, arrY, arrG, arrG, array_pencil_pair A J w hij t]
  ext a b
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, colC, Matrix.transpose_apply,
    Matrix.map_apply, id_eq]

omit [Fintype V] [DecidableEq V] [Fintype ι] in
private lemma array_pairZ {w β : ℝ} (hw : 0 ≤ w) (hβ : 0 ≤ β) (i j : ι) (t : ι → ℝ)
    (ht : ∀ l, |t l| ≤ 2 * w) (l : ι) :
    (pairZ w β i j t l).im ≤ 0 ∧ ‖pairZ w β i j t l‖ ≤ 2 * w + β := by
  unfold pairZ
  split_ifs
  · constructor
    · simpa using hw
    · rw [norm_neg, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hw]
      linarith
  · constructor
    · simpa using hβ
    · refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_of_nonneg hβ, mul_one]
      linarith [ht l]

end Defect

/-- The defect on the ring, §48.3 [sub:fractional-3], at every point of the box. -/
theorem array_defect : ∀ C Cg Cn Cs W : ℝ, 1 ≤ C → 1 ≤ Cg → 1 ≤ Cn → 0 < Cs → 0 < W →
    ∃ C' r₀ : ℝ, ∀ (r k : ℝ) (N : ℕ) [NeZero N] (κ : Type) [Fintype κ] [DecidableEq κ]
    (p : Patch N κ) (R : ℝ) (Z : Matrix (Site N) (Site N) ℂ) (i j : κ) (t : κ → ℝ), r₀ ≤ r →
    IsSquare C Cg Cn r k p →
    let T := p.cellsRing (20 * Real.sqrt r) R
    let w := r ^ (-W)
    p.IsExt T 0 Z → i ∈ T → j ∈ T → i ≠ j → (∀ l, |t l| ≤ 2 * w) → ∀ v : Fin 2 → ℂ,
      Real.exp (-(C' * k)) * vecSq v ≤ vecSq v -
        vecSq (Matrix.mulVec (pairS (pairY (p.matOf (Real.exp (-(Cs * k))) Z) (p.colsOf T) w i j t)
          w) v) := by
  intro C Cg Cn Cs W hC hCg hCn hCs hW
  obtain ⟨C₁, r₁, H⟩ := lift_pair C Cg Cn hC hCg hCn
  refine ⟨W + Cs + 2 * Cn + C₁, max r₁ (max 1 (2 ^ W⁻¹)), ?_⟩
  intro r k N _ κ _ _ p R Z i j t hr hsq T w hZ hi hj hij ht v
  simp only [max_le_iff] at hr
  obtain ⟨g1, g2, g3⟩ := hr
  have r0 : 0 < r := by linarith
  have hk : r ≤ k := hsq.range.2.1
  have hk0 : 0 < k := by linarith
  have hh := hsq.patch.mesh_pos
  have w0 : 0 < w := Real.rpow_pos_of_pos r0 _
  have w2 : 2 * w ≤ 1 := by
    have h1 : 2 ≤ r ^ W := by
      calc (2 : ℝ) = (2 ^ W⁻¹) ^ W := by
            rw [← Real.rpow_mul two_pos.le, inv_mul_cancel₀ hW.ne', Real.rpow_one]
        _ ≤ r ^ W := Real.rpow_le_rpow (by positivity) g3 hW.le
    have h2 : w = (r ^ W)⁻¹ := Real.rpow_neg r0.le W
    rw [h2, ← div_eq_mul_inv, div_le_one (by positivity)]
    exact h1
  obtain ⟨ε, hε⟩ : ∃ ε, ε = Real.exp (-(Cs * k)) := ⟨_, rfl⟩
  have ε0 : 0 < ε := hε ▸ Real.exp_pos _
  have ε1 : ε ≤ 1 := by rw [hε, Real.exp_le_one_iff]; nlinarith
  rw [← hε]
  have hA := (ext_solves hsq.patch ε0 hZ).1
  have hA' := array_pencil_real hA (p.colsOf T) fun l => if l = i ∨ l = j then 0 else t l
  have lift : ∀ c : Fin 2 → ℂ, ∃ φ : Site N → ℂ,
      Matrix.mulVec (Matrix.transpose (colC ((p.colsOf T).submatrix id ![i, j]))) φ = c ∧
      vecSq (Matrix.mulVec (arrA (arrA (p.matOf ε Z) (p.colsOf T)
        (pinC fun l => if l = i ∨ l = j then 0 else t l)) ((p.colsOf T).submatrix id ![i, j])
          fun _ => -((w : ℂ) * Complex.I)) φ) ≤ Real.exp (C₁ * k / 2) ^ 2 * vecSq c := fun c => by
    obtain ⟨φ, -, h2, h3⟩ := H r k N κ p T i j 0 Z ε (pairZ w 0 i j t) g1 hsq hi hj hij hZ ε0.le ε1
      (by simp) (fun m => (array_pairZ w0.le le_rfl i j t ht m).2.trans (by linarith)) c
    refine ⟨φ, ?_, ?_⟩
    · rw [← h2]
      ext a
      rw [Matrix.mulVec, dotProduct]
      fin_cases a <;> simp [colC]
    · rw [array_pencil_pair _ _ _ hij, ← Real.exp_natCast_mul]
      refine h3.trans (le_of_eq (congrArg (fun s => Real.exp s * vecSq c) ?_))
      push_cast
      ring
  have main := pair_defect (by positivity) w0 (Real.exp_pos (C₁ * k / 2)) hA' _ lift v
  rw [array_pairY _ _ _ hij] at main
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (array_vecSq_nonneg v)) main
  have h1 : Real.exp (-(W * k)) ≤ w := by
    have h0 : w = Real.exp (Real.log r * -W) := Real.rpow_def_of_pos r0 _
    rw [h0, Real.exp_le_exp]
    nlinarith [Real.log_le_sub_one_of_pos r0]
  have h2 : Real.exp (-(2 * Cn * k)) ≤ p.h ^ 2 := by
    calc _ = Real.exp (-(Cn * k)) ^ 2 := by
          rw [← Real.exp_natCast_mul]
          exact congrArg Real.exp (by push_cast; ring)
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le hsq.mesh 2
  calc Real.exp (-((W + Cs + 2 * Cn + C₁) * k)) =
        Real.exp (-(W * k)) * (ε * Real.exp (-(2 * Cn * k))) * (Real.exp (C₁ * k / 2) ^ 2)⁻¹ := by
          rw [hε, ← Real.exp_natCast_mul, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add,
            ← Real.exp_add]
          exact congrArg Real.exp (by push_cast; ring)
    _ ≤ w * (ε * p.h ^ 2) * (Real.exp (C₁ * k / 2) ^ 2)⁻¹ := by gcongr
    _ ≤ 4 * w * (ε * p.h ^ 2) * (Real.exp (C₁ * k / 2) ^ 2)⁻¹ := by
        gcongr
        linarith
    _ = _ := (div_eq_mul_inv _ _).symm

/-! ### The entry test for the pair -/

section Test

omit [Fintype κ] in
/-- The damping `β` at every column. -/
private lemma array_damped {w β R₀ : ℝ} (hβ : β ≤ w) (hR : 0 ≤ R₀) (i j : κ) (t : κ → ℝ)
    (K : Finset κ) (l : κ) :
    (pairZ w β i j t l - if l ∈ K then (R₀ : ℂ) * Complex.I else 0).im ≤ -β := by
  have h1 : (pairZ w β i j t l).im ≤ -β := by
    unfold pairZ
    split_ifs
    · simpa using hβ
    · simp
  have h2 : 0 ≤ (if l ∈ K then (R₀ : ℂ) * Complex.I else 0).im := by
    split_ifs
    · simpa using hR
    · simp
  rw [Complex.sub_im]
  linarith

private lemma array_mass_univ (h : ℝ) (v : Site N → ℂ) :
    massOn h Set.univ v = h ^ 2 * vecSq v := by
  simp only [massOn, Set.mem_univ, ite_true, vecSq]

/-- The collar bound of §49.4 [sub:readings-4] for the response to a column, when every column has
the damping `b_* = w exp (-r^{0.16})`, in the fine regime. -/
private lemma array_collar {C Cg : ℝ} (Cn Cs W : ℝ) (hC : 1 ≤ C) (hCg : 1 ≤ Cg) (hCn : 1 ≤ Cn)
    (hCs : 0 < Cs) : ∃ r₀ : ℝ, ∀ (r k : ℝ) (N : ℕ) [NeZero N] (κ : Type) [Fintype κ]
    [DecidableEq κ] (p : Patch N κ) (T : Finset κ) (Z : Matrix (Site N) (Site N) ℂ) (j : κ)
    (z : κ → ℂ) (Y : Set (Site N)), r₀ ≤ r → IsSquare C Cg Cn r k p → p.ρ = r ^ (-20 : ℝ) →
    p.IsExt T 0 Z → j ∈ T →
    (∀ m, (z m).im ≤ -(r ^ (-W) * Real.exp (-(r ^ (0.16 : ℝ) / 2)) ^ 2)) →
    Y ⊆ p.awayFrom (p.regionOf T)ᶜ (Real.sqrt r) →
    let v : Site N → ℂ := Matrix.mulVec (arrG (p.matOf (Real.exp (-(Cs * k))) Z) (p.colsOf T) z)
      fun x => ((p.h ^ 2 * p.e j x : ℝ) : ℂ)
    bondOn Y v + massOn p.h Y v ≤ Real.exp (r ^ (0.18 : ℝ)) := by
  obtain ⟨c₁, c, K, hc₁, hc, hK, H⟩ := interior_bound C Cg hC hCg
  obtain ⟨r₁, L⟩ := Filter.eventually_atTop.1 (array_collar_large K C c ((K + 2) * Cn + 2 * Cs)
    (20 * K + 2 * W) hK hC hc (by positivity))
  refine ⟨max r₁ (max 2 c₁⁻¹), ?_⟩
  intro r k N _ κ _ _ p T Z j z Y hr hsq hρr hZ hj hz hY v
  simp only [max_le_iff] at hr
  obtain ⟨g1, g2, g3⟩ := hr
  have r0 : 0 < r := by linarith
  have r1 : 1 ≤ r := by linarith
  have rp : ∀ s : ℝ, 0 < r ^ s := fun s => Real.rpow_pos_of_pos r0 s
  have hk : r ≤ k := hsq.range.2.1
  have hp := hsq.patch
  have hh := hp.mesh_pos
  have hh1 : p.h ≤ 1 := hp.mesh_le.trans hp.scale_le
  have hC0 : 0 ≤ C := by linarith
  obtain ⟨ε, hε⟩ : ∃ ε, ε = Real.exp (-(Cs * k)) := ⟨_, rfl⟩
  have ε0 : 0 < ε := hε ▸ Real.exp_pos _
  have ε1 : ε ≤ 1 := by
    rw [hε, Real.exp_le_one_iff]
    nlinarith
  obtain ⟨β, hβ⟩ : ∃ β, β = r ^ (-W) * Real.exp (-(r ^ (0.16 : ℝ) / 2)) ^ 2 := ⟨_, rfl⟩
  have β0 : 0 < β := by rw [hβ]; have := rp (-W); positivity
  rw [← hβ] at hz
  obtain ⟨u, hu⟩ : ∃ u : Site N → ℂ, u = fun x => ((p.h ^ 2 * p.e j x : ℝ) : ℂ) := ⟨_, rfl⟩
  have hv : v = Matrix.mulVec (arrG (p.matOf ε Z) (p.colsOf T) z) u := by rw [hε, hu]
  have hzim : ∀ m, (z m).im ≤ 0 := fun m => (hz m).trans (neg_nonpos.2 β0.le)
  obtain ⟨hA, S⟩ := ext_solves hp ε0 hZ
  obtain ⟨s1, s2⟩ := S z u hzim (Or.inr ⟨j, hj, fun x => by rw [hu]⟩)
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
      _ ≤ c₁ := by
          rw [Real.rpow_neg_one]
          exact inv_le_of_inv_le₀ hc₁ g3
  have hη : r⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ two_pos g2
  have hsub : p.regionOf T ⊆ p.regionOf Finset.univ := fun x hx => by
    obtain ⟨l, -, hl⟩ := hx
    exact ⟨l, Finset.mem_univ _, hl⟩
  have main := H N κ p (Real.sqrt (k / r)) T (array_patch_mono hp hη) hm1
    (array_guard_mono hsub hsq.guard) hmρ ε 0 0 v 0 ε0.le ε1 (by simpa using hc₁.le) s1 le_rfl
    (fun g _ => by simp [pairC]) (Real.sqrt r) (Real.sqrt_nonneg r)
  refine (array_local_mono p.h hY v).trans (main.trans ?_)
  refine le_trans (add_le_add ?_ ?_) (L r g1 k hsq.range.2.2)
  · -- the readings
    have h1 : ∑ l ∈ T, ‖pairC p.h (p.e l) v‖ ^ 2 ≤ β⁻¹ ^ 2 := by
      calc _ = ∑ l ∈ T, ‖arrY (p.matOf ε Z) (p.colsOf T) z l j‖ ^ 2 := by
            refine Finset.sum_congr rfl fun l hl => ?_
            have h2 : u = fun x => ((p.colsOf T x j : ℝ) : ℂ) := by
              rw [hu]
              exact funext fun x => by rw [array_col_apply p hj x]
            rw [s2 l hl, array_entry, arrE, arrR, ← h2]
        _ ≤ ∑ l, ‖arrY (p.matOf ε Z) (p.colsOf T) z l j‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
        _ ≤ _ := array_column (by positivity) hA _ β0 hz j
    have h3 : p.ρ ^ (-K) = r ^ (20 * K) := by
      rw [hρr, ← Real.rpow_mul r0.le]
      exact congrArg (r ^ ·) (by ring)
    have h4 : β⁻¹ ^ 2 = r ^ (2 * W) * Real.exp (2 * r ^ (0.16 : ℝ)) := by
      have e1 : (r ^ (-W))⁻¹ ^ 2 = r ^ (2 * W) := by
        rw [← Real.rpow_neg r0.le, neg_neg, ← Real.rpow_natCast, ← Real.rpow_mul r0.le]
        exact congrArg (r ^ ·) (by push_cast; ring)
      have e2 : (Real.exp (-(r ^ (0.16 : ℝ) / 2)) ^ 2)⁻¹ ^ 2 = Real.exp (2 * r ^ (0.16 : ℝ)) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_neg, ← Real.exp_natCast_mul]
        exact congrArg Real.exp (by push_cast; ring)
      rw [hβ, mul_inv, mul_pow, e1, e2]
    have h5 := rp (20 * K)
    calc _ ≤ K * r ^ (20 * K) * (β⁻¹ ^ 2 + 0 ^ 2) := by rw [h3]; gcongr
      _ = _ := by
          rw [h4, Real.rpow_add r0]
          ring
  · -- the boundary
    have h1 : massOn p.h Set.univ v ≤ p.h⁻¹ ^ 2 * Real.exp (2 * Cs * k) * C ^ 2 := by
      have h2 := array_response (by positivity) hA (p.colsOf T) hzim u
      have h3 : vecSq u ≤ C ^ 2 := by
        refine le_trans (le_of_eq ?_) (array_col_sq hp hC0 T j)
        rw [vecSq, hu]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, array_col_apply p hj x]
      have h4 : ε⁻¹ ^ 2 = Real.exp (2 * Cs * k) := by
        rw [hε, ← Real.exp_neg, ← Real.exp_natCast_mul]
        exact congrArg Real.exp (by push_cast; ring)
      rw [array_mass_univ, hv]
      calc _ ≤ p.h ^ 2 * ((ε * p.h ^ 2)⁻¹ ^ 2 * C ^ 2) := by gcongr; exact h2.trans (by gcongr)
        _ = p.h⁻¹ ^ 2 * ε⁻¹ ^ 2 * C ^ 2 := by field_simp
        _ = _ := by rw [h4]
    have h2 : p.h ^ (-K) * p.h⁻¹ ^ 2 ≤ Real.exp ((K + 2) * Cn * k) := by
      have e : p.h ^ (-K) * p.h⁻¹ ^ 2 = p.h⁻¹ ^ (K + 2) := by
        rw [Real.rpow_neg hh.le, ← Real.inv_rpow hh.le, Real.rpow_add (inv_pos.2 hh)]
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [e]
      calc _ ≤ Real.exp (Cn * k) ^ (K + 2) :=
            Real.rpow_le_rpow (inv_nonneg.2 hh.le) (array_mesh hsq) (by positivity)
        _ = _ := by
            rw [← Real.exp_mul]
            exact congrArg Real.exp (by ring)
    have h3 : c * Real.sqrt r / p.ρ = c * r ^ (20.5 : ℝ) := by
      rw [hρr, Real.rpow_neg r0.le, div_inv_eq_mul, Real.sqrt_eq_rpow, mul_assoc,
        ← Real.rpow_add r0]
      norm_num
    have h0 := Real.rpow_pos_of_pos hh (-K)
    rw [h3]
    calc _ ≤ K * p.h ^ (-K) * Real.exp (-(c * r ^ (20.5 : ℝ))) *
          (p.h⁻¹ ^ 2 * Real.exp (2 * Cs * k) * C ^ 2) := by gcongr
      _ = K * C ^ 2 * (p.h ^ (-K) * p.h⁻¹ ^ 2 * Real.exp (2 * Cs * k) *
          Real.exp (-(c * r ^ (20.5 : ℝ)))) := by ring
      _ ≤ K * C ^ 2 * (Real.exp ((K + 2) * Cn * k) * Real.exp (2 * Cs * k) *
          Real.exp (-(c * r ^ (20.5 : ℝ)))) := by gcongr
      _ = _ := by
          rw [← Real.exp_add]
          exact congrArg (fun s => K * C ^ 2 * (Real.exp s * Real.exp (-(c * r ^ (20.5 : ℝ)))))
            (by ring)

/-- The test (49.5) [eq:P69] at the displaced coefficients of (48.4) [eq:P62], fine regime. -/
private lemma array_test_fine {C Cg Cn : ℝ} (Cp : ℝ) (hC : 1 ≤ C) (hCg : 1 ≤ Cg) (hCn : 1 ≤ Cn) :
    ∃ K₀ : ℝ, ∀ W Cs : ℝ, Cn + 2 ≤ W → 0 < Cs → ∃ r₀ : ℝ, ∀ (r k : ℝ) (N : ℕ)
    [NeZero N] (κ : Type) [Fintype κ] [DecidableEq κ] (p : Patch N κ) (R : ℝ)
    (Z : Matrix (Site N) (Site N) ℂ) (i j : κ), r₀ ≤ r → IsSquare C Cg Cn r k p →
    60 * Real.sqrt r ≤ R → p.ρ = r ^ (-20 : ℝ) → p.IsExt (p.cellsRing (20 * Real.sqrt r) R) 0 Z →
    NearPair Cp r p i j → ∃ K : Finset κ, i ∉ K ∧ j ∉ K ∧ (K.card : ℝ) ≤ K₀ * r ^ (0.4 : ℝ) ∧
      ∀ t : κ → ℝ, (∀ l, |t l| ≤ 2 * r ^ (-W)) →
        1 ≤ ‖arrY (p.matOf (Real.exp (-(Cs * k))) Z) (p.colsOf (p.cellsRing (20 * Real.sqrt r) R))
          (fun l => pairZ (r ^ (-W)) (r ^ (-W) * Real.exp (-(r ^ (0.16 : ℝ) / 2)) ^ 2) i j t l -
            if l ∈ K then ((1 : ℝ) : ℂ) * Complex.I else 0) i j‖ := by
  obtain ⟨K₀, hK₀, E⟩ := entry_power C Cg Cn 3 0.18 0.2 hC hCg hCn (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  refine ⟨K₀, fun W Cs hW hCs => ?_⟩
  obtain ⟨r₁, E⟩ := E W hW
  obtain ⟨r₂, G⟩ := array_collar Cn Cs W hC hCg hCn hCs
  obtain ⟨r₃, L⟩ := Filter.eventually_atTop.1 (Real.isLittleO_log_id_atTop.bound hCs)
  refine ⟨max (max r₁ r₂) (max r₃ (max K₀ (max (C ^ 2) (max (2 * C + Cp) 1)))), ?_⟩
  intro r k N _ κ _ _ p R Z i j hr hsq hR hρr hZ hP
  simp only [max_le_iff] at hr
  obtain ⟨⟨g1, g2⟩, g3, g4, g5, g6, r1⟩ := hr
  have r0 : 0 < r := by linarith
  have rp : ∀ s : ℝ, 0 < r ^ s := fun s => Real.rpow_pos_of_pos r0 s
  have hk : r ≤ k := hsq.range.2.1
  have hp := hsq.patch
  have hh := hp.mesh_pos
  have hC0 : 0 ≤ C := by linarith
  have hCr : C ≤ Real.sqrt r := Real.le_sqrt_of_sq_le g5
  have hs1 : 1 ≤ Real.sqrt r := Real.one_le_sqrt.2 r1
  obtain ⟨T, hT⟩ : ∃ T, T = p.cellsRing (20 * Real.sqrt r) R := ⟨_, rfl⟩
  have hi : i ∈ T := hT ▸ array_near_ring hR hP.radii.1
  have hj : j ∈ T := hT ▸ array_near_ring hR hP.radii.2
  have reg : ∀ x, 30 * Real.sqrt r ≤ p.radOf x → p.radOf x ≤ 59 * Real.sqrt r →
      x ∈ p.regionOf T := fun x h1 h2 => hT ▸ array_region hsq hC0 hCr hR h1 h2
  rw [← hT] at hZ ⊢
  -- the scale `b = ρ r⁴`
  have hb : p.ρ * r ^ (4 : ℝ) = r ^ (-16 : ℝ) := by
    rw [hρr, ← Real.rpow_add r0]
    norm_num
  have hbβ : K₀ * (p.ρ * r ^ (4 : ℝ) * r ^ (0.2 : ℝ)) ≤ 1 := by
    rw [hb, ← Real.rpow_add r0]
    calc _ ≤ r * r ^ (-1 : ℝ) := by
          gcongr
          norm_num
      _ = 1 := by rw [Real.rpow_neg_one, mul_inv_cancel₀ r0.ne']
  have near : ∀ x, ∀ y ∈ p.cell i, sdist p.h x y ≤ K₀ * (p.ρ * r ^ (4 : ℝ) * r ^ (0.2 : ℝ)) →
      39 * Real.sqrt r ≤ p.radOf x ∧ p.radOf x ≤ 57 * Real.sqrt r := fun x y hy hxy => by
    have h1 := array_mem_ring.1 hP.radii.1 y hy
    have h2 := array_rad p hh x y
    have h3 := array_rad p hh y x
    rw [array_comm] at h3
    constructor <;> linarith [h1.1, h1.2]
  have hρ0 : 0 < p.ρ := hh.trans_le hp.mesh_le
  obtain ⟨K, -, hjK, hiK, hcard, -, F⟩ := E r k N κ p T (p.ρ * r ^ (4 : ℝ)) i j (p.e i) g1 hsq
    (by
      calc p.ρ * r ^ (0.08 : ℝ) ≤ p.ρ * r ^ (4 : ℝ) := by
            gcongr
            norm_num
        _ ≤ _ := by linarith [mul_pos hρ0 (rp 4)])
    (by
      rw [hb, ← Real.rpow_add r0]
      exact Real.rpow_le_rpow_of_exponent_le r1 (by norm_num))
    (hp.read i) hj
    (fun x hx y hy => by
      obtain ⟨x', hx', y', hy', hd⟩ := hP.dist
      have h1 := array_diam hh (hp.box i) hx hx'
      have h2 := array_diam hh (hp.box j) hy' hy
      have h3 := array_tri hh x x' y
      have h4 := array_tri hh x' y' y
      have h5 : 1 ≤ r ^ 2 := one_le_pow₀ r1
      calc sdist p.h x y ≤ 2 * C * p.ρ * 1 + Cp * p.ρ * r ^ 2 := by linarith
        _ ≤ 2 * C * p.ρ * r ^ 2 + Cp * p.ρ * r ^ 2 := by gcongr
        _ = p.ρ * ((2 * C + Cp) * r ^ 2) := by ring
        _ ≤ p.ρ * (r * r ^ 2) := by gcongr
        _ = p.ρ * r ^ (3 : ℝ) := by
            rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            ring
        _ ≤ p.ρ * r ^ (4 + -0.04 : ℝ) := by
            gcongr
            norm_num
        _ = _ := by rw [Real.rpow_add r0, mul_assoc])
    (fun x y hy hxy => reg x (by linarith [(near x y hy hxy).1])
      (by linarith [(near x y hy hxy).2]))
  refine ⟨K, hiK, hjK, hcard.trans_eq (by norm_num), fun t ht => ?_⟩
  obtain ⟨w, hw⟩ : ∃ w, w = r ^ (-W) := ⟨_, rfl⟩
  have w0 : 0 < w := hw ▸ rp _
  obtain ⟨β, hβ⟩ : ∃ β, β = w * Real.exp (-(r ^ (0.16 : ℝ) / 2)) ^ 2 := ⟨_, rfl⟩
  have β0 : 0 < β := by rw [hβ]; positivity
  have βw : β ≤ w := by
    rw [hβ]
    refine mul_le_of_le_one_right w0.le (pow_le_one₀ (Real.exp_pos _).le ?_)
    rw [Real.exp_le_one_iff]
    linarith [rp 0.16]
  have F1 := F 0 Z (Real.exp (-(Cs * k))) (pairZ w β i j t) hZ (Real.exp_pos _) (by
      rw [Real.exp_neg]
      refine inv_anti₀ r0 ?_
      have h1 := (Real.le_norm_self _).trans (L r g3)
      rw [id, Real.norm_of_nonneg r0.le] at h1
      calc r = Real.exp (Real.log r) := (Real.exp_log r0).symm
        _ ≤ _ := Real.exp_le_exp.2 (h1.trans (by gcongr)))
    (by simp) (by rw [norm_zero]; have := rp (-W); positivity)
    (fun m => by
      have h1 := array_pairZ w0.le β0.le i j t (hw ▸ ht) m
      exact ⟨h1.1, h1.2.trans (by rw [← hw]; linarith)⟩)
  have F2 := F1 (G r k N κ p T Z j _ _ g2 hsq hρr hZ hj (fun m => by
      have h1 := array_damped βw zero_le_one i j t K m
      rw [Complex.ofReal_one, one_mul] at h1
      rw [← hw, ← hβ]
      exact h1)
    (fun x hx y hy => by
      obtain ⟨y', hy', -, h1⟩ := hx
      have h2 := near x y' hy' h1
      by_contra h3
      rw [not_le] at h3
      have h4 := array_rad p hh x y
      have h5 := array_rad p hh y x
      rw [array_comm] at h5
      exact hy (reg y (by linarith) (by linarith))))
  have e1 : (fun x => p.colsOf T x i) = fun x => p.h ^ 2 * p.e i x :=
    funext fun x => array_col_apply p hi x
  rw [← hw, ← hβ, array_entry, e1, Complex.ofReal_one, one_mul]
  exact F2

/-- The test for adjacent sites at the displaced coefficients of (48.4) [eq:P62], literal regime. -/
private lemma array_test_literal {C Cg Cn : ℝ} (Cp : ℝ) (hC : 1 ≤ C) (hCg : 1 ≤ Cg)
    (hCn : 1 ≤ Cn) : ∃ R₀ c : ℝ, 0 ≤ R₀ ∧ 0 < c ∧ ∀ W Cs : ℝ, Cn + 2 ≤ W → 0 < Cs →
    ∃ r₀ : ℝ, ∀ (r k : ℝ) (N : ℕ) [NeZero N] (κ : Type) [Fintype κ] [DecidableEq κ]
    (p : Patch N κ) (R : ℝ) (Z : Matrix (Site N) (Site N) ℂ) (i j : κ), r₀ ≤ r →
    IsSquare C Cg Cn r k p → 60 * Real.sqrt r ≤ R → p.IsLiteral → k ≤ C * r →
    p.IsExt (p.cellsRing (20 * Real.sqrt r) R) 0 Z →
    NearPair Cp r p i j → ∃ K : Finset κ, i ∉ K ∧ j ∉ K ∧ (K.card : ℝ) ≤ 8 * r ^ (0.4 : ℝ) ∧
      ∀ t : κ → ℝ, (∀ l, |t l| ≤ 2 * r ^ (-W)) →
        c ≤ ‖arrY (p.matOf (Real.exp (-(Cs * k))) Z) (p.colsOf (p.cellsRing (20 * Real.sqrt r) R))
          (fun l => pairZ (r ^ (-W)) (r ^ (-W) * Real.exp (-(r ^ (0.16 : ℝ) / 2)) ^ 2) i j t l -
            if l ∈ K then (R₀ : ℂ) * Complex.I else 0) i j‖ := by
  obtain ⟨R₀, c, hR₀, hc, E⟩ := entry_literal C Cg Cn hC hCg hCn
  refine ⟨R₀, c, by linarith, hc, fun W Cs hW hCs => ⟨max (C ^ 2) 3, ?_⟩⟩
  intro r k N _ κ _ _ p R Z i j hr hsq hR hlit hkC hZ hP
  simp only [max_le_iff] at hr
  obtain ⟨g1, g2⟩ := hr
  have r0 : 0 < r := by linarith
  have r1 : 1 ≤ r := by linarith
  have rp : ∀ s : ℝ, 0 < r ^ s := fun s => Real.rpow_pos_of_pos r0 s
  have hk : r ≤ k := hsq.range.2.1
  have hp := hsq.patch
  have hh := hp.mesh_pos
  have hh1 : p.h ≤ 1 := hp.mesh_le.trans hp.scale_le
  have hCr : C ≤ Real.sqrt r := Real.le_sqrt_of_sq_le g1
  have hs1 : 1 ≤ Real.sqrt r := Real.one_le_sqrt.2 r1
  obtain ⟨T, hT⟩ : ∃ T, T = p.cellsRing (20 * Real.sqrt r) R := ⟨_, rfl⟩
  have hi : i ∈ T := hT ▸ array_near_ring hR hP.radii.1
  have hj : j ∈ T := hT ▸ array_near_ring hR hP.radii.2
  have adj : ∀ l ∈ p.cellsRing (40 * Real.sqrt r) (56 * Real.sqrt r), ∀ m, p.AdjCell l m →
      m ∈ T := by
    rintro l hl m ⟨x, hx, y, hy, hxy⟩
    have h1 := array_mem_ring.1 hl x hx
    have h2 : sdist p.h y x ≤ 1 := by
      have h0 : (torusDist y x : ℝ) ≤ 1 := by exact_mod_cast array_hop_dist hxy
      calc sdist p.h y x ≤ 1 * 1 := mul_le_mul hh1 h0 (Nat.cast_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have h3 := array_rad p hh y x
    have h4 := array_rad p hh x y
    rw [array_comm] at h4
    rw [hT]
    exact array_cell_ring hp (by linarith) hCr hR hy (by linarith [h1.1]) (by linarith [h1.2])
  rw [← hT] at hZ ⊢
  obtain ⟨K, -, hiK, hjK, hcard, -, F⟩ := E r k N κ p T i j (by linarith) hsq hlit hkC hi hj hP.ne
    (Or.inl ⟨hP.literal hlit, fun m hm => hm.elim (adj i hP.radii.1 m) (adj j hP.radii.2 m)⟩)
    (fun x hx => by linarith [(array_mem_ring.1 hP.radii.1 x hx).2])
  refine ⟨K, hiK, hjK, ?_, fun t ht => ?_⟩
  · calc (K.card : ℝ) ≤ 8 * 1 := by rw [mul_one]; exact_mod_cast hcard
      _ ≤ _ := by gcongr; exact Real.one_le_rpow r1 (by norm_num)
  obtain ⟨w, hw⟩ : ∃ w, w = r ^ (-W) := ⟨_, rfl⟩
  have w0 : 0 < w := hw ▸ rp _
  have w3 : 3 * w ≤ 1 := by
    have h1 : w ≤ r⁻¹ := by
      rw [hw, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le r1 (by linarith)
    have h2 : r⁻¹ ≤ 3⁻¹ := inv_anti₀ (by norm_num) g2
    linarith
  obtain ⟨β, hβ⟩ : ∃ β, β = w * Real.exp (-(r ^ (0.16 : ℝ) / 2)) ^ 2 := ⟨_, rfl⟩
  have β0 : 0 < β := by rw [hβ]; positivity
  have βw : β ≤ w := by
    rw [hβ]
    refine mul_le_of_le_one_right w0.le (pow_le_one₀ (Real.exp_pos _).le ?_)
    rw [Real.exp_le_one_iff]
    linarith [rp 0.16]
  have F1 := F 0 Z (Real.exp (-(Cs * k))) (pairZ w β i j t) hZ (Real.exp_pos _) (by
      rw [Real.exp_le_one_iff]
      nlinarith)
    (by simp) (by simp)
    (fun m => by
      have h1 := array_pairZ w0.le β0.le i j t (hw ▸ ht) m
      exact ⟨h1.1, h1.2.trans (by linarith)⟩)
  have e1 : (fun x => p.colsOf T x i) = fun x => p.h ^ 2 * p.e i x :=
    funext fun x => array_col_apply p hi x
  rw [← hw, ← hβ, array_entry, e1]
  exact F1

omit [Fintype κ] [DecidableEq κ] in
private lemma array_box {w : ℝ} {a b t : κ → ℝ} (h : PinBox w a b) (ht : t ∈ Set.Icc a b) (l : κ) :
    |t l| ≤ 2 * w :=
  abs_le.2 ⟨(h.left l).1.trans (ht.1 l), (ht.2 l).trans (h.right l).2⟩

/-- (48.3) [eq:P61] from the test with `#K ≤ K₀ r^{0.4}`. -/
private lemma array_of_test (Cn C₁ K₀ R₀ c W : ℝ) {η : ℝ} (hC₁ : 0 < C₁) (hR₀ : 0 ≤ R₀)
    (hc : 0 < c) (hW : 0 ≤ W) (hη : 0 < η) : ∃ r₀ : ℝ, ∀ (r k ε : ℝ) (V κ : Type) [Fintype V]
    [DecidableEq V] [Fintype κ] [DecidableEq κ] (A : Matrix V V ℂ) (J : Matrix V κ ℝ) (i j : κ)
    (a b : κ → ℝ) (K : Finset κ), r₀ ≤ r → k ≤ r ^ (20 / 19 : ℝ) →
    (Fintype.card κ : ℝ) ≤ r ^ Cn → 0 < ε → HasHeight ε A → PinBox (r ^ (-W)) a b → i ≠ j →
    i ∉ K → j ∉ K → (K.card : ℝ) ≤ K₀ * r ^ (0.4 : ℝ) →
    (∀ t : κ → ℝ, (∀ l, |t l| ≤ 2 * r ^ (-W)) → c ≤ ‖arrY A J
      (fun l => pairZ (r ^ (-W)) (r ^ (-W) * Real.exp (-(r ^ (0.16 : ℝ) / 2)) ^ 2) i j t l -
        if l ∈ K then (R₀ : ℂ) * Complex.I else 0) i j‖) →
    ∫⁻ t, pairQuot (Real.exp (C₁ * k)) (arrY A J (pairZ (r ^ (-W)) 0 i j t)) i j ∂boxLaw a b ≤
      ENNReal.ofReal (Real.exp (η * r ^ (0.9 : ℝ))) := by
  obtain ⟨r₁, L⟩ := Filter.eventually_atTop.1 (array_moment_bound Cn C₁ K₀ R₀ (min c 1) W hC₁ hR₀
    (lt_min hc one_pos) (min_le_right _ _) hW hη)
  obtain ⟨r₂, M⟩ := Filter.eventually_atTop.1
    ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 0.155 by norm_num)).eventually_le_const
      (show (0 : ℝ) < 1 / 2 by norm_num))
  refine ⟨max r₁ (max r₂ 1), ?_⟩
  intro r k ε V κ _ _ _ _ A J i j a b K hr hk hn hε hA hB hij hiK hjK hK htest
  simp only [max_le_iff] at hr
  obtain ⟨g1, g2, r1⟩ := hr
  have r0 : 0 < r := by linarith
  have hδ0 : 0 < r ^ (-0.155 : ℝ) := Real.rpow_pos_of_pos r0 _
  have hδ1 := M r g2
  have key := pair_moment (s := 1 - r ^ (-0.155 : ℝ)) (H := Real.exp (C₁ * k)) (R₀ := R₀)
    (c := min c 1) hε hA J hB (Real.rpow_le_one_of_one_le_of_nonpos r1 (by linarith))
    (Real.exp_pos (-(r ^ (0.16 : ℝ) / 2))) (by
      rw [Real.exp_le_one_iff]
      linarith [Real.rpow_pos_of_pos r0 0.16]) (by linarith) (by linarith) (Real.exp_pos _) hR₀
    (lt_min hc one_pos) hij hiK hjK
    (fun t ht => (min_le_left _ _).trans (htest t fun l => array_box hB ht l))
  rw [sub_sub_cancel] at key
  exact key.trans (ENNReal.ofReal_le_ofReal
    (L r g1 k (Fintype.card κ) K.card hk hn hK _ _ _ rfl rfl rfl))

end Test

/-- (48.3) [eq:P61]: for each `C₁` and each `η > 0`, with the height `e^{-Cs k}`, uniformly in the
radius `R` and in the exterior. -/
theorem array_pair_moment : ∀ C Cg Cn Cp : ℝ, 1 ≤ C → 1 ≤ Cg → 1 ≤ Cn → 1 ≤ Cp → ∃ W₀ : ℝ,
    ∀ W : ℝ, W₀ ≤ W → ∀ Cs C₁ η : ℝ, 0 < Cs → 0 < C₁ → 0 < η → ∃ r₀ : ℝ, ∀ (r k : ℝ) (N : ℕ)
    [NeZero N] (κ : Type) [Fintype κ] [DecidableEq κ] (p : Patch N κ) (R : ℝ)
    (Z : Matrix (Site N) (Site N) ℂ) (i j : κ) (a b : κ → ℝ), r₀ ≤ r →
    IsSquare C Cg Cn r k p → 60 * Real.sqrt r ≤ R → R ≤ 70 * Real.sqrt r →
    let T := p.cellsRing (20 * Real.sqrt r) R
    let w := r ^ (-W)
    p.IsExt T 0 Z → PinBox w a b → NearPair Cp r p i j →
    ∫⁻ t, pairQuot (Real.exp (C₁ * k)) (arrY (p.matOf (Real.exp (-(Cs * k))) Z) (p.colsOf T)
        (pairZ w 0 i j t)) i j ∂boxLaw a b ≤ ENNReal.ofReal (Real.exp (η * r ^ (0.9 : ℝ))) := by
  intro C Cg Cn Cp hC hCg hCn _
  obtain ⟨K₀, F⟩ := array_test_fine Cp hC hCg hCn
  obtain ⟨R₀, c, hR₀, hc, G⟩ := array_test_literal Cp hC hCg hCn
  refine ⟨Cn + 2, fun W hW Cs C₁ η hCs hC₁ hη => ?_⟩
  obtain ⟨r₁, F⟩ := F W Cs hW hCs
  obtain ⟨r₂, G⟩ := G W Cs hW hCs
  obtain ⟨r₃, F'⟩ := array_of_test Cn C₁ K₀ 1 1 W hC₁ zero_le_one one_pos (by linarith) hη
  obtain ⟨r₄, G'⟩ := array_of_test Cn C₁ 8 R₀ c W hC₁ hR₀ hc (by linarith) hη
  refine ⟨max (max r₁ r₂) (max r₃ r₄), ?_⟩
  intro r k N _ κ _ _ p R Z i j a b hr hsq hR _ T w hZ hB hP
  simp only [max_le_iff] at hr
  obtain ⟨⟨g1, g2⟩, g3, g4⟩ := hr
  have hh := hsq.patch.mesh_pos
  have hε : 0 < Real.exp (-(Cs * k)) * p.h ^ 2 := by positivity
  have hA := (ext_solves hsq.patch (Real.exp_pos (-(Cs * k))) hZ).1
  rcases hsq.regime with ⟨h1, -⟩ | ⟨h1, -, h2⟩
  · obtain ⟨K, k1, k2, k3, k4⟩ := F r k N κ p R Z i j g1 hsq hR h1 hZ hP
    exact F' r k _ _ κ _ _ i j a b K g3 hsq.range.2.2 hsq.card hε hA hB hP.ne k1 k2 k3 k4
  · obtain ⟨K, k1, k2, k3, k4⟩ := G r k N κ p R Z i j g2 hsq hR h1 h2 hZ hP
    exact G' r k _ _ κ _ _ i j a b K g4 hsq.range.2.2 hsq.card hε hA hB hP.ne k1 k2 k3 k4

open Filter Asymptotics in
/-- The factors `1/w` and `log² (1/ϑ)` of (48.6) [eq:P64] for large `r`. -/
private lemma array_prefactor (C₀ C' W : ℝ) {η : ℝ} (hC₀ : 0 < C₀) (hC' : 0 ≤ C') (hη : 0 < η) :
    ∀ᶠ r : ℝ in atTop, ∀ k : ℝ, 0 ≤ k → k ≤ r ^ (20 / 19 : ℝ) →
      C₀ * (1 + C' * k) ^ 2 / r ^ (-W) ≤ Real.exp (η * r ^ (0.9 : ℝ)) := by
  have p9 : (0 : ℝ) < 0.9 := by norm_num
  have h := ((array_const_lt (Real.log (C₀ * (1 + C') ^ 2)) p9).add
    ((isLittleO_log_rpow_atTop p9).const_mul_left (W + 3))).bound hη
  filter_upwards [h, eventually_ge_atTop 1] with r h1 r1 k hk0 hk
  have r0 : 0 < r := by linarith
  rw [Real.norm_of_nonneg (Real.rpow_nonneg r0.le _)] at h1
  replace h1 := (Real.le_norm_self _).trans h1
  have rW := Real.rpow_pos_of_pos r0 W
  have h2 : 1 + C' * k ≤ (1 + C') * r ^ (3 / 2 : ℝ) := by
    have h3 : k ≤ r ^ (3 / 2 : ℝ) := hk.trans (Real.rpow_le_rpow_of_exponent_le r1 (by norm_num))
    have h4 : 1 ≤ r ^ (3 / 2 : ℝ) := Real.one_le_rpow r1 (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left h3 hC']
  have h3 : (r ^ (3 / 2 : ℝ)) ^ 2 = r ^ (3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul r0.le]
    norm_num
  calc _ = C₀ * (1 + C' * k) ^ 2 * r ^ W := by
        rw [Real.rpow_neg r0.le, div_inv_eq_mul]
    _ ≤ C₀ * ((1 + C') * r ^ (3 / 2 : ℝ)) ^ 2 * r ^ W := by gcongr
    _ = C₀ * (1 + C') ^ 2 * r ^ (W + 3) := by
        rw [mul_pow, h3, Real.rpow_add r0]
        ring
    _ = Real.exp (Real.log (C₀ * (1 + C') ^ 2) + (W + 3) * Real.log r) := by
        rw [Real.exp_add, Real.exp_log (by positivity), Real.rpow_def_of_pos r0,
          mul_comm (Real.log r)]
    _ ≤ _ := Real.exp_le_exp.2 h1

open Filter Asymptotics in
private lemma array_count (C Cn : ℝ) (hC : 1 ≤ C) :
    ∀ᶠ r : ℝ in atTop, r ^ Cn * C ^ 2 ≤ Real.exp r := by
  have h := ((array_const_lt (Real.log (C ^ 2)) one_pos).add
    ((isLittleO_log_rpow_atTop one_pos).const_mul_left Cn)).bound one_pos
  filter_upwards [h, eventually_gt_atTop 0] with r h1 r0
  rw [Real.rpow_one, Real.norm_of_nonneg r0.le, one_mul] at h1
  calc _ = Real.exp (Real.log (C ^ 2) + Cn * Real.log r) := by
        rw [Real.exp_add, Real.exp_log (by positivity), Real.rpow_def_of_pos r0,
          mul_comm (Real.log r), mul_comm]
    _ ≤ _ := Real.exp_le_exp.2 ((Real.le_norm_self _).trans h1)

open scoped Matrix.Norms.L2Operator in
/-- (48.6) [eq:P64] in terms of the average (48.3) [eq:P61], with the bound `Λ` of the compression
from the height and the sums of the squares of the columns. -/
private lemma array_signed_moment : ∃ C : ℝ, 0 < C ∧ ∀ (V ι : Type) [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] (ε w a₁ ϑ Λ B : ℝ) (a b : ι → ℝ) (A : Matrix V V ℂ)
    (J : Matrix V ι ℝ) (i j : ι) (q : V → ℂ), 0 < ε → HasHeight ε A → PinBox w a b → w ≤ 1 →
    0 < a₁ → a₁ ≤ w → i ≠ j → 0 < ϑ → ϑ ≤ 1 / 2 → (∀ l, ∑ x, J x l ^ 2 ≤ B) →
    ε⁻¹ * (Fintype.card ι * B) ≤ Λ →
    (∀ t ∈ Set.Icc a b, ∀ v, ϑ * vecSq v ≤ vecSq v -
      vecSq (Matrix.mulVec (pairS (pairY A J w i j t) w) v)) →
    ∫⁻ t, ENNReal.ofReal |(star (arrR A J (pinC t) q i) * arrR A J (pinC t) q j).im|
        ∂boxLaw a b ≤
      ENNReal.ofReal (C * (1 + Real.log ϑ⁻¹) ^ 2 / w *
          vecSq (arrR A J (dampAt 0 a₁ Finset.univ) q)) *
        ∫⁻ t, pairQuot (2 * w * (1 + Λ) / ϑ ^ 2) (arrY A J (pairZ w 0 i j t)) i j ∂boxLaw a b := by
  obtain ⟨C, hC, H⟩ := signed_pair_moment
  refine ⟨C, hC, fun V ι _ _ _ _ ε w a₁ ϑ Λ B a b A J i j q hε hA hB hw ha haw hij hϑ hϑ2 hJ hΛ
    hD => H V ι ε w a₁ ϑ Λ a b A J i j q hε hA hB hw ha haw hij hϑ hϑ2 fun t ht =>
      ⟨(array_norm hε hA J (fun m => (array_pairZ hB.pos.le le_rfl i j t (array_box hB ht) m).1)
        hJ).trans hΛ, hD t ht⟩⟩

/-- (48.6) [eq:P64], with the common damping `a₁ = w n^{-8}`, `n = r^{Cn}`: the source `q` vanishes
on the ring and is otherwise arbitrary. -/
theorem array_signed_pair : ∀ C Cg Cn Cp : ℝ, 1 ≤ C → 1 ≤ Cg → 1 ≤ Cn → 1 ≤ Cp → ∃ W₀ : ℝ,
    ∀ W : ℝ, W₀ ≤ W → ∀ Cs η : ℝ, 0 < Cs → 0 < η → ∃ r₀ : ℝ, ∀ (r k : ℝ) (N : ℕ)
    [NeZero N] (κ : Type) [Fintype κ] [DecidableEq κ] (p : Patch N κ) (R : ℝ)
    (Z : Matrix (Site N) (Site N) ℂ) (i j : κ) (a b : κ → ℝ) (q : Site N → ℂ), r₀ ≤ r →
    IsSquare C Cg Cn r k p → 60 * Real.sqrt r ≤ R → R ≤ 70 * Real.sqrt r →
    let T := p.cellsRing (20 * Real.sqrt r) R
    let w := r ^ (-W)
    let A := p.matOf (Real.exp (-(Cs * k))) Z
    p.IsExt T 0 Z → PinBox w a b → NearPair Cp r p i j → (∀ x ∈ p.regionOf T, q x = 0) →
    ∫⁻ t, ENNReal.ofReal |(star (arrR A (p.colsOf T) (pinC t) q i) *
        arrR A (p.colsOf T) (pinC t) q j).im| ∂boxLaw a b ≤
      ENNReal.ofReal (Real.exp (η * r ^ (0.9 : ℝ)) *
        vecSq (arrR A (p.colsOf T) (dampAt 0 (w * r ^ (-(8 * Cn))) Finset.univ) q)) := by
  intro C Cg Cn Cp hC hCg hCn hCp
  obtain ⟨W₀, F⟩ := array_pair_moment C Cg Cn Cp hC hCg hCn hCp
  obtain ⟨C₀, hC₀, S⟩ := array_signed_moment
  refine ⟨max W₀ 1, fun W hW Cs η hCs hη => ?_⟩
  obtain ⟨hW0, hW1⟩ := max_le_iff.1 hW
  obtain ⟨C₂, r₁, D⟩ := array_defect C Cg Cn Cs W hC hCg hCn hCs (by linarith)
  obtain ⟨C', hC'⟩ : ∃ C', C' = max C₂ 1 := ⟨_, rfl⟩
  have hC'1 : 1 ≤ C' := hC' ▸ le_max_right _ _
  have hC'2 : C₂ ≤ C' := hC' ▸ le_max_left _ _
  obtain ⟨r₂, F⟩ := F W hW0 Cs (Cs + 2 * Cn + 2 * C' + 4) (η / 2) hCs (by linarith) (by linarith)
  obtain ⟨r₃, P⟩ := Filter.eventually_atTop.1 (array_prefactor C₀ C' W hC₀ (by linarith)
    (half_pos hη))
  obtain ⟨r₄, Q⟩ := Filter.eventually_atTop.1 (array_count C Cn hC)
  refine ⟨max (max r₁ r₂) (max r₃ (max r₄ 1)), ?_⟩
  intro r k N _ κ _ _ p R Z i j a b q hr hsq hR hR' T w A hZ hB hP _
  simp only [max_le_iff] at hr
  obtain ⟨⟨g1, g2⟩, g3, g4, r1⟩ := hr
  have r0 : 0 < r := by linarith
  have hk : r ≤ k := hsq.range.2.1
  have hk1 : 1 ≤ k := r1.trans hk
  have hh := hsq.patch.mesh_pos
  have w0 : 0 < w := Real.rpow_pos_of_pos r0 _
  have w1 : w ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos r1 (by linarith)
  have hε : 0 < Real.exp (-(Cs * k)) * p.h ^ 2 := by positivity
  have hA : HasHeight (Real.exp (-(Cs * k)) * p.h ^ 2) A :=
    (ext_solves hsq.patch (Real.exp_pos (-(Cs * k))) hZ).1
  have hi : i ∈ T := array_near_ring hR hP.radii.1
  have hj : j ∈ T := array_near_ring hR hP.radii.2
  have s8 := Real.rpow_pos_of_pos r0 (-(8 * Cn))
  have s8' : r ^ (-(8 * Cn)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos r1 (by linarith)
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = Real.exp ((Cs + 2 * Cn + 1) * k) := ⟨_, rfl⟩
  have Λ1 : 1 ≤ Λ := hΛ ▸ Real.one_le_exp (by positivity)
  obtain ⟨ϑ, hϑ⟩ : ∃ ϑ, ϑ = Real.exp (-(C' * k)) := ⟨_, rfl⟩
  have ϑ0 : 0 < ϑ := hϑ ▸ Real.exp_pos _
  have e2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hϑ2 : ϑ ≤ 1 / 2 := by
    rw [hϑ, Real.exp_neg, one_div]
    exact inv_anti₀ two_pos (e2.trans (Real.exp_le_exp.2 (one_le_mul_of_one_le_of_one_le hC'1 hk1)))
  have hY : (Real.exp (-(Cs * k)) * p.h ^ 2)⁻¹ * (Fintype.card κ * C ^ 2) ≤ Λ := by
    have h2 : p.h⁻¹ ^ 2 ≤ Real.exp (Cn * k) ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.2 hh.le) (array_mesh hsq) 2
    calc _ = Real.exp (Cs * k) * p.h⁻¹ ^ 2 * (Fintype.card κ * C ^ 2) := by
          rw [mul_inv, ← Real.exp_neg, neg_neg, inv_pow]
      _ ≤ Real.exp (Cs * k) * Real.exp (Cn * k) ^ 2 * Real.exp k := by
          gcongr
          calc _ ≤ r ^ Cn * C ^ 2 := by gcongr; exact hsq.card
            _ ≤ Real.exp r := Q r g4
            _ ≤ _ := Real.exp_le_exp.2 hk
      _ = Λ := by
          rw [hΛ, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
          exact congrArg Real.exp (by push_cast; ring)
  have main := S (Site N) κ _ w (w * r ^ (-(8 * Cn))) ϑ Λ _ a b A (p.colsOf T) i j q hε hA hB w1
    (by positivity) (mul_le_of_le_one_right w0.le s8') hP.ne ϑ0 hϑ2
    (array_col_sq hsq.patch (by linarith) T) hY fun t ht v => by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (array_vecSq_nonneg v))
        (D r k N κ p R Z i j t g1 hsq hZ hi hj hP.ne (array_box hB ht) v)
      rw [hϑ, Real.exp_le_exp]
      exact neg_le_neg (mul_le_mul_of_nonneg_right hC'2 (by linarith))
  have cap : 2 * w * (1 + Λ) / ϑ ^ 2 ≤ Real.exp ((Cs + 2 * Cn + 2 * C' + 4) * k) := by
    calc _ ≤ 2 * 1 * (Λ + Λ) / ϑ ^ 2 := by gcongr
      _ = 2 * 2 * Λ * (ϑ ^ 2)⁻¹ := by ring
      _ ≤ Real.exp k * Real.exp k * Λ * (ϑ ^ 2)⁻¹ := by
          have h1 : 2 ≤ Real.exp k := e2.trans (Real.exp_le_exp.2 hk1)
          gcongr
      _ = Real.exp ((Cs + 2 * Cn + 2 * C' + 3) * k) := by
          rw [hΛ, hϑ, ← Real.exp_natCast_mul, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add,
            ← Real.exp_add]
          exact congrArg Real.exp (by push_cast; ring)
      _ ≤ _ := Real.exp_le_exp.2 (by gcongr; norm_num)
  have quot : ∫⁻ t, pairQuot (2 * w * (1 + Λ) / ϑ ^ 2)
      (arrY A (p.colsOf T) (pairZ w 0 i j t)) i j ∂boxLaw a b ≤
        ENNReal.ofReal (Real.exp (η / 2 * r ^ (0.9 : ℝ))) := by
    refine le_trans (lintegral_mono fun t => ?_)
      (F r k N κ p R Z i j a b g2 hsq hR hR' hZ hB hP)
    unfold pairQuot
    exact min_le_min_right _ (ENNReal.ofReal_le_ofReal cap)
  obtain ⟨y, hy⟩ : ∃ y, y = vecSq (arrR A (p.colsOf T)
    (dampAt 0 (w * r ^ (-(8 * Cn))) Finset.univ) q) := ⟨_, rfl⟩
  have y0 : 0 ≤ y := hy ▸ array_vecSq_nonneg _
  rw [← hy] at main ⊢
  have hlog : Real.log ϑ⁻¹ = C' * k := by rw [hϑ, ← Real.exp_neg, neg_neg, Real.log_exp]
  have pre := P r g3 k (by linarith) hsq.range.2.2
  rw [hlog] at main
  refine main.trans ((mul_le_mul_right quot _).trans ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ ≤ Real.exp (η / 2 * r ^ (0.9 : ℝ)) * y * Real.exp (η / 2 * r ^ (0.9 : ℝ)) := by gcongr
    _ = Real.exp (η / 2 * r ^ (0.9 : ℝ)) * Real.exp (η / 2 * r ^ (0.9 : ℝ)) * y := by ring
    _ = _ := by
        rw [← Real.exp_add, ← add_mul, add_halves]

end AndersonEdge.Pins
