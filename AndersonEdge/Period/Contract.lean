module

public import AndersonEdge.Cuts.BlockDecay
public import AndersonEdge.Period.Test

/-!
# The contraction over one period

The two radial cuts of §10.3 [ss:two-cuts:3], the contraction of `B(x, y)` by
`κ = C_p T² N^{2 - B/4}` over the length `m`, and the fractional moments
(10.2) [disp:two-cuts:2].
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- The number `κ = C_p T² N^{2 - B/4}` of §10.1 [ss:two-cuts:1]. -/
def periodRatio (C T N B : ℝ) : ℝ := C * T ^ 2 * N ^ (2 - B / 4)

/-- The cutoff `φ` of §10.3 [ss:two-cuts:3]: `1` up to the scaled radius `N/4`, on a ramp of `L`
sites. -/
def innerCut {l : ℕ} [NeZero l] (lam : ℝ) (m : ℕ) (x : Site l) : Site l → ℝ :=
  radCut x ((m + 3) / 4) (scaleLen lam 1)

/-- The cutoff `ψ` of §10.3 [ss:two-cuts:3]: `0` up to the scaled radius `3N/4`, on a ramp of `L`
sites. -/
def outerCut {l : ℕ} [NeZero l] (lam : ℝ) (m : ℕ) (x z : Site l) : ℝ :=
  1 - radCut x ((3 * m + 3) / 4) (scaleLen lam 1) z

/-! ### Distances -/

section Geometry

variable {l : ℕ} [NeZero l]

/-- The cyclic distance is the absolute value of the representative of the difference. -/
private theorem contract_cyclic (a b : ZMod l) :
    cyclicDist a b = (a - b).valMinAbs.natAbs := by
  rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub a b, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

omit [NeZero l] in
/-- The torus distance is symmetric. -/
private theorem contract_symm (x y : Site l) : torusDist x y = torusDist y x := by
  simp only [torusDist, cyclicDist, min_comm]

/-- The triangle inequality for the torus distance. -/
private theorem contract_tri (x y z : Site l) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  have h : ∀ a b d : ZMod l, cyclicDist a d ≤ cyclicDist a b + cyclicDist b d := by
    intro a b d
    simp only [contract_cyclic]
    have := ZMod.natAbs_valMinAbs_add_le (a - b) (b - d)
    rw [sub_add_sub_cancel] at this
    exact this.trans (Int.natAbs_add_le _ _)
  have h1 := h x.1 y.1 z.1
  have h2 := h x.2 y.2 z.2
  simp only [torusDist]
  omega

/-- Two sites are at distance at most half the side. -/
private theorem contract_half (x y : Site l) : 2 * torusDist x y ≤ l := by
  have h : torusDist x y ≤ l / 2 := by
    simp only [torusDist, contract_cyclic]
    exact max_le (ZMod.natAbs_valMinAbs_le _) (ZMod.natAbs_valMinAbs_le _)
  omega

/-- Membership in a ball. -/
private theorem contract_mem {x z : Site l} {r : ℕ} : z ∈ tball x r ↔ torusDist z x ≤ r := by
  simp [tball]

/-- Balls about distant centres are disjoint. -/
private theorem contract_disjoint {x y : Site l} {r r' : ℕ} (h : r + r' < torusDist x y) :
    Disjoint (tball x r) (tball y r') := by
  rw [Finset.disjoint_left]
  intro z hz hz'
  have h1 := contract_mem.1 hz
  have h2 := contract_mem.1 hz'
  have := contract_tri x z y
  rw [contract_symm x z] at this
  omega

omit [NeZero l] in
/-- The radial cutoff is one up to distance `R`. -/
private theorem contract_one {x z : Site l} {R w : ℕ} (hw : 1 ≤ w) (h : torusDist z x ≤ R) :
    radCut x R w z = 1 := by
  have h1 : (torusDist z x : ℝ) ≤ R := by exact_mod_cast h
  have h2 : (0 : ℝ) < w := by exact_mod_cast hw
  have : 1 ≤ ((R : ℝ) + w - torusDist z x) / w := by
    rw [le_div_iff₀ h2]
    linarith
  rw [radCut, min_eq_left this, max_eq_right zero_le_one]

omit [NeZero l] in
/-- The radial cutoff vanishes from distance `R + w` on. -/
private theorem contract_zero {x z : Site l} {R w : ℕ} (h : R + w ≤ torusDist z x) :
    radCut x R w z = 0 := by
  have h1 : (R : ℝ) + w ≤ torusDist z x := by exact_mod_cast h
  exact max_eq_left ((min_le_right _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)))

/-- The complement of a cutoff has the same active centres. -/
private theorem contract_compl (L : ℕ) (φ : Site l → ℝ) :
    cutNodes L (fun z => 1 - φ z) = cutNodes L φ := by
  classical
  unfold cutNodes
  refine Finset.filter_congr fun i _ => ?_
  simp only [ne_eq, sub_right_inj]

end Geometry

/-! ### Lengths -/

section Length

variable {lam : ℝ}

/-- The length `L = ⌈1/λ⌉`: `1 ≤ λL ≤ 5/4`. -/
private theorem contract_len (h0 : 0 < lam) (h1 : lam ≤ 1 / 4) :
    1 ≤ lam * scaleLen lam 1 ∧ lam * scaleLen lam 1 ≤ 5 / 4 ∧ 1 ≤ scaleLen lam 1 := by
  have e : scaleLen lam 1 = ⌈1 / lam⌉₊ := by simp [scaleLen, formLen]
  have a1 : 1 / lam ≤ scaleLen lam 1 := e ▸ Nat.le_ceil _
  have a2 : (scaleLen lam 1 : ℝ) < 1 / lam + 1 := e ▸ Nat.ceil_lt_add_one (by positivity)
  have a3 : lam * (1 / lam) = 1 := mul_one_div_cancel h0.ne'
  refine ⟨?_, ?_, ?_⟩
  · exact a3.symm.le.trans (mul_le_mul_of_nonneg_left a1 h0.le)
  · nlinarith [mul_le_mul_of_nonneg_left a2.le h0.le]
  · rw [e]
    exact Nat.one_le_ceil_iff.2 (by positivity)

/-- The scale `s = 1` with the kinetic coefficient `h⁻²` of §10.1 [ss:two-cuts:1]. -/
private theorem contract_scale (h0 : 0 < lam) (h1 : lam ≤ 1 / 4) :
    IsScale lam 1 (invDisorder lam) := by
  have e : lam * Real.sqrt 1 = lam := by simp
  refine ⟨h0, by linarith, le_rfl, by rw [e]; linarith, ?_, ?_⟩
  · rw [e, invDisorder, inv_mul_cancel₀ (by positivity)]
  · have h := (contract_len h0 h1).1
    change _ ≤ (scaleLen lam 1 : ℝ) ^ 2
    rw [invDisorder, inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith

/-- A side of scaled length at least `2048` is at least `1000 L`. -/
private theorem contract_side (h0 : 0 < lam) (h1 : lam ≤ 1 / 4) {m : ℕ}
    (hN : 2048 ≤ m * lam) : 1000 * scaleLen lam 1 ≤ m := by
  have h := (contract_len h0 h1).2.1
  have : (1000 * scaleLen lam 1 : ℝ) ≤ m := by nlinarith
  exact_mod_cast this

/-- The energy condition of the a priori bound, from `1 + |u| ≤ T`. -/
private theorem contract_energy {u T : ℝ} (hT : 1 + |u| ≤ T) : 1 ≤ T ∧
    shiftedEdge lam ≤ shiftedEdge lam - lam ^ 2 * u + (T - 1) * (lam * Real.sqrt 1) ^ 2 := by
  refine ⟨by linarith [abs_nonneg u], ?_⟩
  have : u ≤ T - 1 := by linarith [le_abs_self u]
  rw [Real.sqrt_one, mul_one]
  nlinarith [sq_nonneg lam]

end Length

/-! ### The two cuts -/

/-- The position of the first cut, §10.3 [ss:two-cuts:3]: it lies inside `D`, away from the seam and
from `Q_x`, and its centres are at scaled distance `N/4 ± 3` from `x`. -/
theorem innerCut_spec {lam : ℝ} (hlam : 0 < lam) (hlam' : lam ≤ 1 / 4) {l m : ℕ} [NeZero l]
    [NeZero m] (hN : 2048 ≤ m * lam) (hm : m ≤ l) (x : Site l) :
    IsCut (scaleLen lam 1) 1 (innerCut lam m x) ∧ (∀ z ∉ liftSquare x m, innerCut lam m x z = 0) ∧
      (∀ z ∈ tball x (10 * scaleLen lam 1), innerCut lam m x z = 1) ∧
      (∀ z, innerCut lam m x z ≠ 0 → 2 * torusDist z x + 3 ≤ m) ∧
      ∀ i ∈ cutNodes (scaleLen lam 1) (innerCut lam m x),
        tball i (10 * scaleLen lam 1) ⊆ liftSquare x m ∧
        Disjoint (tball i (10 * scaleLen lam 1)) (tball x (10 * scaleLen lam 1)) ∧
        |lam * torusDist i x - m * lam / 4| ≤ 3 ∧
        ∀ z, torusDist z i ≤ 5 * scaleLen lam 1 → 2 * torusDist z x + 3 ≤ m := by
  obtain ⟨-, hL2, hL1⟩ := contract_len hlam hlam'
  have hL := contract_side hlam hlam' hN
  obtain ⟨C, -, hnod⟩ := cutNodes_radCut
  have hI := (hnod l (scaleLen lam 1) ((m + 3) / 4) (scaleLen lam 1) x hL1 (by omega) hL1).2
  refine ⟨(radCut_isCut hL1 (by rw [one_mul]) x _).1, fun z hz => ?_, fun z hz => ?_,
    fun z hz => ?_, fun i hi => ?_⟩
  · have : ¬2 * torusDist z x < m := fun h => hz ((mem_liftSquare hm x z).1 h)
    exact contract_zero (by omega)
  · have := contract_mem.1 hz
    exact contract_one hL1 (by omega)
  · by_contra h
    exact hz (contract_zero (by omega))
  · obtain ⟨h1, h2⟩ := hI i hi
    refine ⟨fun z hz => ?_, contract_disjoint (by omega), ?_, fun z hz => ?_⟩
    · have a1 := contract_mem.1 hz
      have a2 := contract_tri z i x
      exact (mem_liftSquare hm x z).1 (by omega)
    · have b1 : 4 * torusDist i x ≤ m + 3 + 8 * scaleLen lam 1 := by omega
      have b2 : m ≤ 4 * torusDist i x + 4 * scaleLen lam 1 := by omega
      have c1 : (4 * torusDist i x : ℝ) ≤ m + 3 + 8 * scaleLen lam 1 := by exact_mod_cast b1
      have c2 : (m : ℝ) ≤ 4 * torusDist i x + 4 * scaleLen lam 1 := by exact_mod_cast b2
      have d1 := mul_le_mul_of_nonneg_left c1 hlam.le
      have d2 := mul_le_mul_of_nonneg_left c2 hlam.le
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · have := contract_tri z i x
      omega

/-- The position of the second cut, §10.3 [ss:two-cuts:3]: it lies outside `D` and away from `Q_y`,
and its centres are at most `N` closer to `y`. -/
theorem outerCut_spec {lam : ℝ} (hlam : 0 < lam) (hlam' : lam ≤ 1 / 4) {l m : ℕ} [NeZero l]
    [NeZero m] (hN : 2048 ≤ m * lam) {x y : Site l}
    (hxy : 2 * m ≤ torusDist x y) :
    IsCut (scaleLen lam 1) 1 (outerCut lam m x) ∧ (∀ z ∈ liftSquare x m, outerCut lam m x z = 0) ∧
      (∀ z ∈ tball y (10 * scaleLen lam 1), outerCut lam m x z = 1) ∧
      ∀ j ∈ cutNodes (scaleLen lam 1) (outerCut lam m x),
        Disjoint (tball j (10 * scaleLen lam 1)) (liftSquare x m) ∧
        Disjoint (tball j (10 * scaleLen lam 1)) (tball y (10 * scaleLen lam 1)) ∧
        torusDist x y ≤ torusDist j y + m := by
  obtain ⟨-, -, hL1⟩ := contract_len hlam hlam'
  have hL := contract_side hlam hlam' hN
  have hl := contract_half x y
  obtain ⟨C, -, hnod⟩ := cutNodes_radCut
  have hI := (hnod l (scaleLen lam 1) ((3 * m + 3) / 4) (scaleLen lam 1) x hL1 (by omega) hL1).2
  refine ⟨(radCut_isCut hL1 (by rw [one_mul]) x _).2, fun z hz => ?_, fun z hz => ?_,
    fun j hj => ?_⟩
  · have := (mem_liftSquare (by omega) x z).2 hz
    rw [outerCut, contract_one hL1 (by omega), sub_self]
  · have a1 := contract_mem.1 hz
    have a2 := contract_tri x z y
    rw [contract_symm x z] at a2
    rw [outerCut, contract_zero (by omega), sub_zero]
  · have hj' : j ∈ cutNodes (scaleLen lam 1)
        (radCut x ((3 * m + 3) / 4) (scaleLen lam 1)) := by
      rw [← contract_compl]
      exact hj
    obtain ⟨h1, h2⟩ := hI j hj'
    have h3 := contract_tri x j y
    rw [contract_symm x j] at h3
    refine ⟨?_, contract_disjoint (by omega), by omega⟩
    rw [Finset.disjoint_left]
    intro z hz hz'
    have a1 := contract_mem.1 hz
    have a2 := (mem_liftSquare (by omega) x z).2 hz'
    have a3 := contract_tri j z x
    rw [contract_symm j z] at a3
    omega

/-- Each cut has `O(N)` active centres, §10.3 [ss:two-cuts:3]. -/
theorem cuts_card : ∃ C : ℝ, 0 < C ∧ ∀ lam : ℝ, 0 < lam → lam ≤ 1 / 4 → ∀ (l m : ℕ) [NeZero l],
    2048 ≤ m * lam → m ≤ l → ∀ x : Site l,
      ((cutNodes (scaleLen lam 1) (innerCut lam m x)).card : ℝ) ≤ C * (m * lam) ∧
        ((cutNodes (scaleLen lam 1) (outerCut lam m x)).card : ℝ) ≤ C * (m * lam) := by
  obtain ⟨C, hC, hnod⟩ := cutNodes_radCut
  refine ⟨4 * C, by positivity, ?_⟩
  intro lam hlam hlam' l m _ hN hm x
  obtain ⟨hL0, -, hL1⟩ := contract_len hlam hlam'
  have hL := contract_side hlam hlam' hN
  have hLp : (0 : ℝ) < scaleLen lam 1 := by exact_mod_cast hL1
  have key : ∀ R : ℕ, R ≤ m →
      ((cutNodes (scaleLen lam 1) (radCut x R (scaleLen lam 1))).card : ℝ) ≤
        4 * C * (m * lam) := by
    intro R hR
    have h := (hnod l (scaleLen lam 1) R (scaleLen lam 1) x hL1 (by omega) hL1).1
    have hR' : (R : ℝ) ≤ m := by exact_mod_cast hR
    have h1 : (R : ℝ) / scaleLen lam 1 ≤ m * lam := by
      rw [div_le_iff₀ hLp]
      calc (R : ℝ) ≤ m * 1 := by rwa [mul_one]
        _ ≤ m * (lam * scaleLen lam 1) := mul_le_mul_of_nonneg_left hL0 (Nat.cast_nonneg _)
        _ = _ := by ring
    rw [add_div, div_self hLp.ne'] at h
    nlinarith
  refine ⟨key _ (by omega), ?_⟩
  have e : cutNodes (scaleLen lam 1) (outerCut lam m x) = cutNodes (scaleLen lam 1)
      (radCut x ((3 * m + 3) / 4) (scaleLen lam 1)) := contract_compl _ _
  rw [e]
  exact key _ (by omega)

/-! ### The contraction -/

/-- Products of constants in front of a value in `[0, ∞]`. -/
private theorem contract_assoc {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (S : ℝ≥0∞) :
    ENNReal.ofReal a * (ENNReal.ofReal b * (ENNReal.ofReal b *
      (ENNReal.ofReal c * ENNReal.ofReal d * S))) =
        ENNReal.ofReal (a * (b * (b * (c * d)))) * S := by
  rw [ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb, ENNReal.ofReal_mul hb,
    ENNReal.ofReal_mul hc]
  ring

/-- The contraction at the end of §10.3 [ss:two-cuts:3], from (10.8) [disp:two-cuts:8] and the
test. -/
theorem period_contraction {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1 / 16) : ∃ C : ℝ, 0 < C ∧
    ∀ sg lam u T B : ℝ, IsEdgeSign sg → 0 < lam → lam ≤ 1 / 4 → 1 + |u| ≤ T →
    ∀ (l m : ℕ) [NeZero l] [NeZero m], 2048 ≤ m * lam → PeriodTest lam u p B m →
    ∀ x y : Site l, 2 * m ≤ torusDist x y →
      cutB sg lam (invDisorder lam) (shiftedEdge lam - lam ^ 2 * u) (scaleLen lam 1) p x y ≤
        ENNReal.ofReal (periodRatio C T (m * lam) B) *
          ⨆ (j : Site l) (_ : torusDist x y ≤ torusDist j y + m),
            cutB sg lam (invDisorder lam) (shiftedEdge lam - lam ^ 2 * u) (scaleLen lam 1) p
              j y := by
  obtain ⟨C1, h1, H1⟩ := cut_recursion hp hp' (le_refl (1 : ℝ))
  obtain ⟨C2, h2, H2⟩ := inner_factor_le hp hp'
  obtain ⟨C3, h3, H3⟩ := weight_factor_le hp hp'
  obtain ⟨C4, h4, H4⟩ := cuts_card
  refine ⟨C1 * C4 ^ 2 * C3 * C2, by positivity, ?_⟩
  intro sg lam u T B hsg hlam hlam' hT l m _ _ hN ht x y hxy
  have hsc := contract_scale hlam hlam'
  have hL := contract_side hlam hlam' hN
  have hL1 := (contract_len hlam hlam').2.2
  have hT1 := (contract_energy (lam := lam) hT).1
  have hml : 4 * m ≤ l := by have := contract_half x y; omega
  have hm : m ≤ l := by omega
  have hNp : (0 : ℝ) < m * lam := by linarith
  obtain ⟨a1, a2, a3, a4, a5⟩ := innerCut_spec hlam hlam' hN hm x
  obtain ⟨b1, b2, b3, b4⟩ := outerCut_spec hlam hlam' hN hxy
  have hmain := H1 sg lam 1 (invDisorder lam) (shiftedEdge lam - lam ^ 2 * u) hsg hsc l (by omega)
    x y (liftSquare x m)
    (fun V => innerK sg lam (invDisorder lam) (shiftedEdge lam - lam ^ 2 * u) m x V)
    (innerCut lam m x) (outerCut lam m x)
    (fun V => innerK_isHermitian _ _ _ _ x V) (innerK_measurable _ _ _ _ x)
    (fun V V' h => innerK_congr _ _ _ _ x h)
    (innerK_ae_isUnit hm sg _ hlam.ne' (inv_ne_zero (pow_ne_zero _ hlam.ne')) x)
    (fun V a b hab => innerK_eq_torusK hsg hm _ _ _ x V a b (by
      rcases hab with hb | ⟨i, hi, ha⟩
      · exact Or.inr (a4 _ hb)
      · exact Or.inl ((a5 i hi).2.2.2 _ ha)))
    a1 b1 a2 b2 a3 b3 (fun i hi => ⟨(a5 i hi).1, (a5 i hi).2.1⟩)
    (fun j hj => ⟨(b4 j hj).1, (b4 j hj).2.1⟩)
  refine hmain.trans ?_
  set S : ℝ≥0∞ := ⨆ (j : Site l) (_ : torusDist x y ≤ torusDist j y + m),
    cutB sg lam (invDisorder lam) (shiftedEdge lam - lam ^ 2 * u) (scaleLen lam 1) p j y with hS
  set w : ℝ≥0∞ := ENNReal.ofReal (C3 * T ^ (1 + 2 * p)) with hw
  set f : ℝ≥0∞ := ENNReal.ofReal (C2 * (m * lam) ^ (-(B / 4)) * T ^ (3 * p / 4)) with hf
  set I := cutNodes (scaleLen lam 1) (innerCut lam m x)
  set I' := cutNodes (scaleLen lam 1) (outerCut lam m x)
  have hcard := H4 lam hlam hlam' l m hN hm x
  have hI : (I.card : ℝ≥0∞) ≤ ENNReal.ofReal (C4 * (m * lam)) := by
    rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hcard.1
  have hI' : (I'.card : ℝ≥0∞) ≤ ENNReal.ofReal (C4 * (m * lam)) := by
    rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hcard.2
  have hsum : ∑ i ∈ I, ∑ j ∈ I', (∫⁻ V, ENNReal.ofReal
        (barWeight sg lam (invDisorder lam) (shiftedEdge lam - lam ^ 2 * u)
            (tball x (10 * scaleLen lam 1)) V ^ 2 *
          barWeight sg lam (invDisorder lam) (shiftedEdge lam - lam ^ 2 * u)
            (tball i (10 * scaleLen lam 1)) V ^ (4 * p)) ∂noiseLaw l) ^ (1 / 2 : ℝ) *
      (∫⁻ V, ENNReal.ofReal
          ((1 + |meanShift lam (invDisorder lam) (tball i (10 * scaleLen lam 1)) V|) ^ (2 * p) *
            opOn (extendOn (innerK sg lam (invDisorder lam) (shiftedEdge lam - lam ^ 2 * u) m x
              V)⁻¹) (tball i (5 * scaleLen lam 1)) (tball x (10 * scaleLen lam 1)) ^ (2 * p))
          ∂noiseLaw l) ^ (1 / 2 : ℝ) *
      cutB sg lam (invDisorder lam) (shiftedEdge lam - lam ^ 2 * u) (scaleLen lam 1) p j y ≤
      ∑ _i ∈ I, ∑ _j ∈ I', w * f * S := by
    refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
    refine mul_le_mul' (mul_le_mul' ?_ ?_) ?_
    · exact H3 sg lam u T hsg hlam hlam' hT l (by omega) x i
    · exact H2 sg lam u T B hsg hlam hlam' hT l m hm hN ht x i (a5 i hi).2.2.1
    · exact le_iSup₂_of_le j (b4 j hj).2.2 le_rfl
  refine (mul_le_mul' le_rfl hsum).trans ?_
  rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  calc _ ≤ ENNReal.ofReal (C1 * Real.sqrt 1) * (ENNReal.ofReal (C4 * (m * lam)) *
        (ENNReal.ofReal (C4 * (m * lam)) * (w * f * S))) := by gcongr
    _ = ENNReal.ofReal (C1 * Real.sqrt 1 * (C4 * (m * lam) * (C4 * (m * lam) *
        (C3 * T ^ (1 + 2 * p) * (C2 * (m * lam) ^ (-(B / 4)) * T ^ (3 * p / 4)))))) * S := by
        have t1 : 0 ≤ T := by linarith
        rw [hw, hf]; exact contract_assoc (by positivity) (by positivity) (by positivity) S
    _ ≤ _ := by
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
        have t1 : 0 < T := by linarith
        have e1 : T ^ (1 + 2 * p) * T ^ (3 * p / 4) ≤ T ^ 2 := by
          rw [← Real.rpow_add t1, ← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hT1 (by push_cast; linarith)
        have e2 : ((m : ℝ) * lam) ^ 2 * (m * lam) ^ (-(B / 4)) = (m * lam) ^ (2 - B / 4) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hNp]; congr 1
        rw [periodRatio, ← e2, Real.sqrt_one]
        have e3 : 0 ≤ C1 * C4 ^ 2 * C3 * C2 * (((m : ℝ) * lam) ^ 2 * (m * lam) ^ (-(B / 4))) := by
          positivity
        calc _ = C1 * C4 ^ 2 * C3 * C2 * (((m : ℝ) * lam) ^ 2 * (m * lam) ^ (-(B / 4))) *
              (T ^ (1 + 2 * p) * T ^ (3 * p / 4)) := by ring
          _ ≤ C1 * C4 ^ 2 * C3 * C2 * (((m : ℝ) * lam) ^ 2 * (m * lam) ^ (-(B / 4))) * T ^ 2 :=
              mul_le_mul_of_nonneg_left e1 e3
          _ = _ := by ring

/-- `κ` increases with its constant. -/
private theorem contract_ratio_mono {C C' T N B : ℝ} (h : C ≤ C') (hN : 0 ≤ N) :
    periodRatio C T N B ≤ periodRatio C' T N B := by
  unfold periodRatio; gcongr

/-- `κ` is positive. -/
private theorem contract_ratio_pos {C T N B : ℝ} (h : 0 < C) (hT : 0 < T) (hN : 0 < N) :
    0 < periodRatio C T N B := by
  unfold periodRatio; positivity

/-- (10.2) [disp:two-cuts:2], at both edges, on every torus of side at least `10 N` in scaled
units. The constant depends on `p` only and is the one in `κ`. -/
theorem block_transmission {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1 / 16) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ C : ℝ, C₀ ≤ C → ∀ sg lam u T B : ℝ, IsEdgeSign sg → 0 < lam → lam ≤ 1 / 4 → 1 + |u| ≤ T →
    ∀ (m : ℕ) [NeZero m], 2048 ≤ m * lam → PeriodTest lam u p B m →
    periodRatio C T (m * lam) B ≤ 1 / 2 → ∀ (l : ℕ) [NeZero l], 10 * m ≤ l → ∀ x y : Site l,
      ∫⁻ V, ENNReal.ofReal (hsOn (scaledK sg lam u V)⁻¹ (tball x (10 * scaleLen lam 1))
          (tball y (10 * scaleLen lam 1)) ^ p) ∂noiseLaw l ≤
        ENNReal.ofReal (C * T ^ (1 + p) * if torusDist x y < 4 * m then 1 else
          periodRatio C T (m * lam) B ^ ((torusDist x y : ℝ) / (2 * m))) := by
  obtain ⟨C1, h1, H1⟩ := period_contraction hp hp'
  obtain ⟨C2, h2, H2⟩ := cutB_apriori hp (by linarith : p < 1 / 2)
  refine ⟨max 1 (max C1 C2), le_max_left _ _, ?_⟩
  intro C hC sg lam u T B hsg hlam hlam' hT m _ hN ht hκ l _ hl x y
  have hC1 : C1 ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans hC)
  have hC2 : C2 ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans hC)
  have hC0 : 1 ≤ C := (le_max_left _ _).trans hC
  have hNp : (0 : ℝ) < m * lam := by linarith
  obtain ⟨hT1, hTe⟩ := contract_energy (lam := lam) hT
  have hL := contract_side hlam hlam' hN
  have hL1 := (contract_len hlam hlam').2.2
  have hsc := contract_scale hlam hlam'
  set κ := periodRatio C T (m * lam) B with hκd
  have hκ0 : 0 < κ := contract_ratio_pos (by linarith) (by linarith) hNp
  set G : Site l → Site l → ℝ≥0∞ := fun x y =>
    cutB sg lam (invDisorder lam) (shiftedEdge lam - lam ^ 2 * u) (scaleLen lam 1) p x y with hG
  have hap : ∀ x y, G x y ≤ ENNReal.ofReal (C * T ^ (1 + p)) := fun x y => by
    refine (H2 sg lam 1 (invDisorder lam) _ T hsg hsc hT1 hTe l (by omega) x y).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [Real.one_rpow, mul_one]; gcongr
  have hle : ∫⁻ V, ENNReal.ofReal (hsOn (scaledK sg lam u V)⁻¹ (tball x (10 * scaleLen lam 1))
      (tball y (10 * scaleLen lam 1)) ^ p) ∂noiseLaw l ≤ G x y := by
    refine lintegral_mono fun V => ENNReal.ofReal_le_ofReal ?_
    exact le_mul_of_one_le_left (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (opWeight_spec _).1
  refine hle.trans ?_
  by_cases hd : torusDist x y < 4 * m
  · rw [ite_eq_left hd, mul_one]; exact hap x y
  rw [ite_eq_right hd]
  set β : ℕ → ℝ≥0∞ := fun ρ => ⨆ (x : Site l) (y : Site l) (_ : ρ ≤ torusDist x y), G x y with hβ
  have hexp : Real.exp (-(Real.log κ⁻¹)) = κ := by
    rw [Real.log_inv, neg_neg, Real.exp_log hκ0]
  have hit := cut_iterate (β := β) (a := Real.log κ⁻¹) (m := m)
    (Real.log_nonneg (by rw [one_le_inv₀ hκ0]; linarith)) (Nat.pos_of_ne_zero (NeZero.ne m))
    (by
      intro ρ hρ
      refine iSup_le fun x => iSup_le fun y => iSup_le fun hxy => ?_
      refine (H1 sg lam u T B hsg hlam hlam' hT l m hN ht x y (hρ.trans hxy)).trans ?_
      rw [hexp]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal (contract_ratio_mono hC1 hNp.le)) ?_
      refine iSup_le fun j => iSup_le fun hj => ?_
      exact le_iSup_of_le j (le_iSup_of_le y (le_iSup_of_le (by omega) le_rfl)))
    (ρ := torusDist x y) (not_lt.1 hd)
  have hx : G x y ≤ β (torusDist x y) :=
    le_iSup_of_le x (le_iSup_of_le y (le_iSup_of_le le_rfl le_rfl))
  refine hx.trans (hit.trans ?_)
  have hsup : ⨆ ρ', β ρ' ≤ ENNReal.ofReal (C * T ^ (1 + p)) :=
    iSup_le fun ρ => iSup_le fun x => iSup_le fun y => iSup_le fun _ => hap x y
  refine (mul_le_mul' le_rfl hsup).trans ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [Real.rpow_def_of_pos hκ0, mul_comm, Real.log_inv]
  congr 2; ring

end AndersonEdge
