module

public import AndersonEdge.Curve.Kernel
public import AndersonEdge.Volume.Couple
public import AndersonEdge.Volume.Distance
public import AndersonEdge.Volume.Match

/-!
# The comparison of two tori for one sample

On the good events of two tori every state of the first one in the energy window is matched with a
state of the second one or has a tail, §69.4 [ss:limit:4]. The sums of the tests over the states are
compared in one direction; the exchange of the tori gives the other one.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal Matrix

noncomputable section

namespace AndersonEdge

/-- A Lipschitz energy test supported in `[v - 1, v + 1]`, §69.4 [ss:limit:4], normalized to sup
norm and Lipschitz constant at most one. -/
structure IsEnergyTest (v : ℝ) (z : ℝ → ℝ) : Prop where
  /-- The bounds of the test. -/
  test : IsBLTest z
  /-- The support of the test. -/
  supp : ∀ u, 1 < |u - v| → z u = 0

/-- The radius in sites of the central ball `X` of the local weight: `h m ≤ 1` and `X` has scaled
area at least one, end of §69.3 [ss:limit:3]. -/
structure IsCentral (h : ℝ) (m : ℕ) : Prop where
  /-- The ball has scaled radius at most one. -/
  le : h * m ≤ 1
  /-- The ball has scaled area at least one. -/
  area : 1 ≤ h ^ 2 * (2 * m + 1) ^ 2

/-- The cyclic distance is the size of the representative of least absolute value. -/
private theorem compare_cyclic {l : ℕ} [NeZero l] (a b : ZMod l) :
    cyclicDist a b = (a - b).valMinAbs.natAbs := by
  rw [ZMod.valMinAbs_natAbs_eq_min, cyclicDist, ← neg_sub a b, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

/-- An integer of absolute value less than `l / 2` represents its residue. -/
private theorem compare_rep {l : ℕ} [NeZero l] {k : ℤ} (h : 2 * k.natAbs < l) :
    (k : ZMod l).valMinAbs = k :=
  (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by constructor <;> omega⟩

/-- A ball that does not wrap around the torus has `(2m + 1)²` sites: the central balls `X` of two
tori have the same number of sites. -/
theorem tball_card {l : ℕ} [NeZero l] (a : Site l) {m : ℕ} (hm : 2 * m + 1 ≤ l) :
    (tball a m).card = (2 * m + 1) ^ 2 := by
  have key : ∀ b : ZMod l, (Finset.univ.filter fun c : ZMod l => cyclicDist c b ≤ m).card =
      2 * m + 1 := fun b => by
    have e : (Finset.univ.filter fun c : ZMod l => cyclicDist c b ≤ m) =
        (Finset.Icc (-(m : ℤ)) m).image fun k : ℤ => (k : ZMod l) + b := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_Icc]
      constructor
      · intro hc
        rw [compare_cyclic] at hc
        exact ⟨(c - b).valMinAbs, by omega, by rw [ZMod.coe_valMinAbs, sub_add_cancel]⟩
      · rintro ⟨k, hk, rfl⟩
        rw [compare_cyclic, add_sub_cancel_right, compare_rep (by omega)]
        omega
    have hinj : Set.InjOn (fun k : ℤ => (k : ZMod l) + b) (Finset.Icc (-(m : ℤ)) m) := by
      intro j hj k hk hjk
      rw [Finset.coe_Icc, Set.mem_Icc] at hj hk
      have h1 := congrArg ZMod.valMinAbs (add_right_cancel hjk)
      rwa [compare_rep (by omega), compare_rep (by omega)] at h1
    rw [e, Finset.card_image_of_injOn hinj, Int.card_Icc]
    omega
  have hp : tball a m = (Finset.univ.filter fun c : ZMod l => cyclicDist c a.1 ≤ m) ×ˢ
      Finset.univ.filter fun c : ZMod l => cyclicDist c a.2 ≤ m := by
    ext x
    simp [tball, torusDist]
  rw [hp, Finset.card_product, key, key, sq]

/-- The summand `z(v_j) w(f_j) G(F_{f_j})` of §69.4 [ss:limit:4] with the local weight on `X`. -/
def testMark {l : ℕ} [NeZero l] (sg h : ℝ) (X : Finset (Site l)) (z : ℝ → ℝ) (G : Curve → ℝ)
    (e : ℝ) (ψ : Site l → ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (z (branchCoord sg h e)) *
    (localWeight h X ψ * ENNReal.ofReal (G (torusCurve h ψ)))

/-- The local weight times the norm outside the ball of radius `r`: "multiply each weight by the
outside norm", §69.4 [ss:limit:4]. -/
def tailMark {l : ℕ} [NeZero l] (h : ℝ) (X : Finset (Site l)) (r : ℕ) (ψ : Site l → ℂ) : ℝ≥0∞ :=
  localWeight h X ψ * ENNReal.ofReal (vecOn ψ (tball 0 r)ᶜ)

/-- The coordinate of the energy with coordinate `v` is `v`, §69.1 [ss:limit:1]. -/
private theorem compare_coord_energy {sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h) (v : ℝ) :
    branchCoord sg h (branchEnergy sg h v) = v := by
  have hsq : sg ^ 2 = 1 := by rcases hsg with rfl | rfl <;> norm_num
  unfold branchCoord branchEnergy invDisorder
  rw [← mul_assoc sg sg, ← sq, hsq, one_mul, sub_sub_cancel, inv_mul_cancel_left₀ (by positivity)]

/-- The energy with the coordinate of `e` is `e`, §69.1 [ss:limit:1]. -/
private theorem compare_energy_coord {sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h) (e : ℝ) :
    branchEnergy sg h (branchCoord sg h e) = e := by
  have hsq : sg ^ 2 = 1 := by rcases hsg with rfl | rfl <;> norm_num
  unfold branchCoord branchEnergy invDisorder
  rw [mul_inv_cancel_left₀ (by positivity), sub_sub_cancel, ← mul_assoc, ← sq, hsq, one_mul]

/-- The radii of §69.4 in sites. -/
private theorem compare_radii {h R : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 20) (hR : 48 ≤ R) :
    ⌊R / (100 * h)⌋₊ + ⌈1 / h⌉₊ < ⌈R / (30 * h)⌉₊ ∧ ⌈R / (30 * h)⌉₊ < ⌊R / (10 * h)⌋₊ ∧
    ⌊R / (10 * h)⌋₊ + ⌈1 / h⌉₊ < ⌊R / (5 * h)⌋₊ ∧
    1 ≤ h * ((⌊R / (10 * h)⌋₊ : ℝ) - ⌈R / (30 * h)⌉₊) ∧
    (∀ l : ℕ, R / 2 ≤ l * h → 4 * ⌈1 / h⌉₊ + 2 ≤ l ∧ 4 * ⌈R / (30 * h)⌉₊ + 2 ≤ l ∧
      2 * ⌊R / (5 * h)⌋₊ + 1 ≤ l) ∧ (∀ d : ℕ, d < ⌊R / (5 * h)⌋₊ → 5 * (h * d) ≤ R) ∧
    ∀ m : ℕ, h * m ≤ 1 → m ≤ ⌈R / (30 * h)⌉₊ := by
  set x := 1 / h with hx
  have hx20 : 20 ≤ x := by rw [hx, le_div_iff₀ hh]; linarith
  set q := R * x with hq
  have hq48 : 48 * x ≤ q := by rw [hq]; gcongr
  have hxh : x * h = 1 := by rw [hx]; field_simp
  have e1 : R / (100 * h) = q / 100 := by rw [hq, hx]; field_simp
  have e2 : R / (30 * h) = q / 30 := by rw [hq, hx]; field_simp
  have e3 : R / (10 * h) = q / 10 := by rw [hq, hx]; field_simp
  have e4 : R / (5 * h) = q / 5 := by rw [hq, hx]; field_simp
  rw [e1, e2, e3, e4]
  have hq0 : 0 ≤ q := by nlinarith
  have a1 := Nat.floor_le (show 0 ≤ q / 100 by positivity)
  have a2 := Nat.le_ceil (q / 30)
  have a3 := Nat.ceil_lt_add_one (show 0 ≤ q / 30 by positivity)
  have a4 := Nat.floor_le (show 0 ≤ q / 10 by positivity)
  have a5 := Nat.lt_floor_add_one (q / 10)
  have a6 := Nat.floor_le (show 0 ≤ q / 5 by positivity)
  have a7 := Nat.lt_floor_add_one (q / 5)
  have a8 := Nat.ceil_lt_add_one (show 0 ≤ x by positivity)
  refine ⟨?_, ?_, ?_, ?_, fun l hl => ?_, fun d hd => ?_, fun m hm => ?_⟩
  · have : ((⌊q / 100⌋₊ + ⌈x⌉₊ : ℕ) : ℝ) < ⌈q / 30⌉₊ := by push_cast; linarith
    exact_mod_cast this
  · have : ((⌈q / 30⌉₊ : ℕ) : ℝ) < ⌊q / 10⌋₊ := by linarith
    exact_mod_cast this
  · have : ((⌊q / 10⌋₊ + ⌈x⌉₊ : ℕ) : ℝ) < ⌊q / 5⌋₊ := by push_cast; linarith
    exact_mod_cast this
  · have : x ≤ (⌊q / 10⌋₊ : ℝ) - ⌈q / 30⌉₊ := by linarith
    calc (1 : ℝ) = h * x := by rw [mul_comm]; exact hxh.symm
      _ ≤ _ := by gcongr
  · have hl' : q / 2 ≤ l := by
      have : R / 2 * x ≤ l * h * x := by gcongr
      rw [mul_assoc, mul_comm h x, hxh, mul_one] at this
      calc q / 2 = R / 2 * x := by rw [hq]; ring
        _ ≤ l := this
    refine ⟨?_, ?_, ?_⟩
    · have : ((4 * ⌈x⌉₊ + 2 : ℕ) : ℝ) ≤ l := by push_cast; linarith
      exact_mod_cast this
    · have : ((4 * ⌈q / 30⌉₊ + 2 : ℕ) : ℝ) ≤ l := by push_cast; linarith
      exact_mod_cast this
    · have : ((2 * ⌊q / 5⌋₊ + 1 : ℕ) : ℝ) ≤ l := by push_cast; linarith
      exact_mod_cast this
  · have h1 : (d : ℝ) ≤ q / 5 := by
      have : (d : ℝ) < ⌊q / 5⌋₊ := by exact_mod_cast hd
      linarith
    calc 5 * (h * d) ≤ 5 * (h * (q / 5)) := by gcongr
      _ = R * (x * h) := by rw [hq]; ring
      _ = R := by rw [hxh, mul_one]
  · have h1 : (m : ℝ) ≤ x := by rw [hx, le_div_iff₀ hh]; linarith
    have : (m : ℝ) ≤ ⌈q / 30⌉₊ := by linarith
    exact_mod_cast this

/-- The exponents of §69.4: `W = P²`, `δ = P^{-H}`, `τ = P^{-(2H+4)}`. -/
private theorem compare_match_rows {h P H C : ℝ} {r₁ r₂ : ℕ} (hr : 1 ≤ h * ((r₂ : ℝ) - r₁))
    (hP : 1 ≤ P) (hC : 0 < C) (hCP : 2 * C ≤ P) (hH : 0 ≤ H) :
    C * matchErr h 1 (P ^ 2) (P ^ (-H)) (P ^ (-(2 * H + 4))) r₁ r₂ ≤ P ^ (-H) := by
  have hP0 : 0 < P := by linarith
  have e0 : 0 < P ^ (-H) := Real.rpow_pos_of_pos hP0 _
  have eτ : 0 < P ^ (-(2 * H + 4)) := Real.rpow_pos_of_pos hP0 _
  have h1 : P ^ 2 / (h * (r₂ - r₁) * 1 * P ^ (-H)) ≤ P ^ 2 * P ^ H := by
    rw [mul_one, div_le_iff₀ (by positivity)]
    have : P ^ H * P ^ (-H) = 1 := by rw [← Real.rpow_add hP0]; simp
    calc P ^ 2 = P ^ 2 * (P ^ H * P ^ (-H)) * 1 := by rw [this]; ring
      _ ≤ P ^ 2 * (P ^ H * P ^ (-H)) * (h * (r₂ - r₁)) := by gcongr
      _ = _ := by ring
  have h2 : 1 ≤ P ^ 2 * P ^ H :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hP) (Real.one_le_rpow hP hH)
  have h3 : P ^ 2 * P ^ H * P ^ (-(2 * H + 4)) = P ^ (-H) * (P ^ 2)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hP0, ← Real.rpow_add hP0, ← Real.rpow_neg hP0.le,
      ← Real.rpow_add hP0]
    congr 1; push_cast; ring
  unfold matchErr
  calc C * ((P ^ 2 / (h * (r₂ - r₁) * 1 * P ^ (-H)) + 1) * P ^ (-(2 * H + 4)))
      ≤ C * ((P ^ 2 * P ^ H + P ^ 2 * P ^ H) * P ^ (-(2 * H + 4))) := by gcongr
    _ = 2 * C * (P ^ 2)⁻¹ * P ^ (-H) := by rw [← two_mul, mul_assoc 2, h3]; ring
    _ ≤ 1 * P ^ (-H) := by
        gcongr
        rw [mul_inv_le_iff₀ (by positivity)]
        nlinarith
    _ = _ := one_mul _

/-- The window of half width `P^{-H}` is shorter than the gap `P^{-a}`, §69.4 [ss:limit:4]. -/
private theorem compare_two_window {P a H : ℝ} (hP : 2 ≤ P) (ha : a + 2 ≤ H) :
    2 * P ^ (-H) ≤ P ^ (-a) := by
  have hP0 : 0 < P := by linarith
  calc 2 * P ^ (-H) ≤ P * P ^ (-H) := by gcongr
    _ = P ^ (1 + -H) := by rw [Real.rpow_add hP0, Real.rpow_one]
    _ ≤ P ^ (-a) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)

/-- **Every near state has a partner on the good event,** §69.4 [ss:limit:4]. The two fields agree
at scaled distance at most `R / 5`. A state of the first torus at `u ≤ R - 1` with norm at most
`P^{-(2H+4)}` outside scaled radius `R / 100` has a partner on the second torus with energy, curve
and masses on the balls of scaled radius at most one within `P^{-H}`. The gap exponent `a` is that
of the second torus, and `H ≥ a + 2`. -/
theorem good_pair : ∃ R₀ : ℝ, 48 ≤ R₀ ∧ ∀ (h R P a H : ℝ) (l₁ l₂ : ℕ) [NeZero l₁] [NeZero l₂],
    GapRange h R P l₁ → GapRange h R P l₂ → h ≤ 1 / 20 → R₀ ≤ R → 0 ≤ a → a + 2 ≤ H →
    ∀ sg₁ sg₂, IsEdgeSign sg₁ → IsEdgeSign sg₂ → ∀ (U₁ : Site l₁ → ℝ) (U₂ : Site l₂ → ℝ),
    (∀ y, 5 * (h * planeDist y 0) ≤ R → torusPull 0 U₁ y = torusPull 0 U₂ y) →
    TorusGood sg₂ h R P a U₂ → ∀ (u : ℝ) (f : Site l₁ → ℂ), u ≤ R - 1 →
    TorusState (invDisorder h) (sg₁ • U₁) (branchEnergy sg₁ h u) f →
    vecOn f (tball 0 ⌊R / (100 * h)⌋₊)ᶜ ≤ P ^ (-(2 * H + 4)) →
      ∃ (w : ℝ) (g : Site l₂ → ℂ), |u - w| ≤ P ^ (-H) ∧
        TorusState (invDisorder h) (sg₂ • U₂) (branchEnergy sg₂ h w) g ∧
        dist (torusCurve h f) (torusCurve h g) ≤ P ^ (-H) ∧ ∀ m : ℕ, h * m ≤ 1 →
          |(∑ x ∈ tball 0 m, ‖f x‖ ^ 2) - ∑ x ∈ tball 0 m, ‖g x‖ ^ 2| ≤ P ^ (-H) := by
  obtain ⟨C, hC, HM⟩ := pair_match
  refine ⟨max 48 (2 * C), le_max_left _ _, ?_⟩
  intro h R P a H l₁ l₂ _ _ hR₁ hR₂ hh20 hR0 ha haH sg₁ sg₂ hsg₁ hsg₂ U₁ U₂ hU hG u f hu hf ht
  have hh := hR₁.h_pos
  have hR48 : 48 ≤ R := (le_max_left _ _).trans hR0
  have hP : R ≤ P := hR₁.R_le
  have hP1 : 1 ≤ P := by linarith
  have hP0 : 0 < P := by linarith
  have hH0 : 0 ≤ H := by linarith
  have hCP : 2 * C ≤ P := (le_max_right _ _).trans (hR0.trans hP)
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := compare_radii hh hh20 hR48
  have hδ : 0 < P ^ (-H) := Real.rpow_pos_of_pos hP0 _
  have hδ1 : P ^ (-H) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP1 (by linarith)
  have hrow := compare_match_rows k4 hP1 hC hCP hH0
  obtain ⟨f1, f2⟩ := (torusState_iff hsg₁ hh U₁ u f).1 hf
  obtain ⟨i, g, g1, g2, g3, g4, g5⟩ := HM sg₁ sg₂ h 1 (P ^ 2) u (P ^ (-H)) (P ^ (-(2 * H + 4)))
    hsg₁ hsg₂ hh (by linarith) le_rfl (by nlinarith) (by nlinarith) hδ hδ1 _ _ _ _ k1 k2 k3 l₁ l₂
    (k5 l₂ hR₂.side_ge).1 (k5 l₁ hR₁.side_ge).2.1 (k5 l₂ hR₂.side_ge).2.1 (k5 l₁ hR₁.side_ge).2.2
    (k5 l₂ hR₂.side_ge).2.2 0 0 U₁ U₂ (fun y hy => hU y (k6 _ hy)) f f2 f1 ht
    (fun x _ _ => hG.form x) (scaledK_herm sg₂ h U₂)
    (window_unique hG.gap (compare_two_window (by linarith) haH) (by linarith)) (hrow.trans hδ1)
  exact ⟨_, g, by rw [abs_sub_comm]; exact g1, (torusState_iff hsg₂ hh U₂ _ g).2 ⟨g3, g2⟩,
    g4.trans hrow, fun m hm => (g5 m (k7 m hm)).trans hrow⟩

/-- A unit vector is nonzero. -/
private theorem compare_unit_ne {n : Type*} [Fintype n] {f : n → ℂ} (hf : ∑ x, ‖f x‖ ^ 2 = 1) :
    f ≠ 0 := by
  rintro rfl
  simp at hf

/-- A real number with a nonzero eigenvector is one of the eigenvalues. -/
private theorem compare_eigen {n : Type*} [Fintype n] [DecidableEq n] {K : Matrix n n ℂ}
    (hK : K.IsHermitian) {v : ℝ} {f : n → ℂ} (hf : f ≠ 0) (h : K.mulVec f = (v : ℂ) • f) :
    ∃ i, hK.eigenvalues i = v := by
  have h1 : v ∈ spectrum ℝ K := by
    rw [spectrum.mem_iff]
    intro hu
    apply hf
    have h2 : (algebraMap ℝ (Matrix n n ℂ) v - K).mulVec f = 0 := by
      rw [Matrix.sub_mulVec, h, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
        Matrix.one_mulVec]
      funext x; simp
    exact Matrix.mulVec_injective_of_isUnit hu (h2.trans (Matrix.mulVec_zero _).symm)
  rw [hK.spectrum_real_eq_range_eigenvalues] at h1
  exact h1

/-- Two unit eigenvectors at a simple eigenvalue are equal up to a phase. -/
private theorem compare_simple_phase {n : Type*} [Fintype n] [DecidableEq n] {K : Matrix n n ℂ}
    (hK : K.IsHermitian) {i : n} (hi : ∀ j, hK.eigenvalues j = hK.eigenvalues i → j = i)
    {f f' : n → ℂ} (hf : K *ᵥ f = (hK.eigenvalues i : ℂ) • f)
    (hf' : K *ᵥ f' = (hK.eigenvalues i : ℂ) • f') (h1 : ∑ x, ‖f x‖ ^ 2 = 1)
    (h2 : ∑ x, ‖f' x‖ ^ 2 = 1) : ∃ c : ℂ, ‖c‖ = 1 ∧ f' = c • f := by
  let b := hK.eigenvectorBasis
  have key : ∀ g : n → ℂ, K *ᵥ g = (hK.eigenvalues i : ℂ) • g →
      ∃ c : ℂ, g = c • (b i).ofLp := by
    intro g hg
    refine ⟨b.repr (WithLp.toLp 2 g) i, ?_⟩
    have hz : ∀ j, j ≠ i → b.repr (WithLp.toLp 2 g) j = 0 := by
      intro j hj
      rw [b.repr_apply_apply]
      have hjb : K *ᵥ (b j).ofLp = (hK.eigenvalues j : ℂ) • (b j).ofLp := by
        have := hK.mulVec_eigenvectorBasis j; simpa using this
      have e1 : star (b j).ofLp ⬝ᵥ (K *ᵥ g) = (hK.eigenvalues j : ℂ) * (star (b j).ofLp ⬝ᵥ g) := by
        have e2 : star (b j).ofLp ᵥ* K = star (K *ᵥ (b j).ofLp) := by
          rw [Matrix.star_mulVec, hK.eq]
        rw [Matrix.dotProduct_mulVec, e2, hjb, star_smul, smul_dotProduct]
        simp
      rw [hg, dotProduct_smul, smul_eq_mul] at e1
      have hne : (hK.eigenvalues i : ℂ) ≠ hK.eigenvalues j := by
        intro h; exact hj (hi j (by exact_mod_cast h.symm))
      have : star (b j).ofLp ⬝ᵥ g = 0 := by
        have := sub_eq_zero.2 e1
        rw [← sub_mul] at this
        exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; exact this
    have hs := b.sum_repr (WithLp.toLp 2 g)
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [hz j hj, zero_smul])
      (fun h => absurd (Finset.mem_univ i) h)] at hs
    have := congrArg WithLp.ofLp hs
    simpa using this.symm
  obtain ⟨c, hc⟩ := key f hf
  obtain ⟨c', hc'⟩ := key f' hf'
  have hb : ∑ x, ‖(b i).ofLp x‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, b.norm_eq_one, one_pow]
  have hn : ∀ (c : ℂ) (g : n → ℂ), g = c • (b i).ofLp → ∑ x, ‖g x‖ ^ 2 = 1 → ‖c‖ = 1 := by
    intro c g hg h
    simp only [hg, Pi.smul_apply, norm_smul, mul_pow] at h
    rw [← Finset.mul_sum, hb, mul_one] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg c) two_ne_zero).1 h
  have n1 := hn c f hc h1
  have n2 := hn c' f' hc' h2
  have hc0 : c ≠ 0 := by rintro rfl; simp at n1
  refine ⟨c' / c, by rw [norm_div, n1, n2, div_one], ?_⟩
  rw [hc, hc', smul_smul, div_mul_cancel₀ _ hc0]

/-- The partner is unique and different near states have different partners: "There are no
conflicting pairs by the gaps, even if a partner narrowly misses the energy interval or the
near-state threshold", §69.4 [ss:limit:4]. Two states of one torus on the good event whose energies
are within `δ` of one number below `R - δ`, `2δ ≤ P^{-a}`, are equal up to a phase. -/
theorem partner_unique {l : ℕ} [NeZero l] {sg h R P a δ w : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h)
    {U : Site l → ℝ} (hU : TorusGood sg h R P a U) (hδ : 2 * δ ≤ P ^ (-a)) (hw : w + δ ≤ R)
    {u u' : ℝ} {f f' : Site l → ℂ}
    (hf : TorusState (invDisorder h) (sg • U) (branchEnergy sg h u) f)
    (hf' : TorusState (invDisorder h) (sg • U) (branchEnergy sg h u') f') (hu : |u - w| ≤ δ)
    (hu' : |u' - w| ≤ δ) : u = u' ∧ ∃ c : ℂ, ‖c‖ = 1 ∧ f' = c • f := by
  obtain ⟨f1, f2⟩ := (torusState_iff hsg hh U u f).1 hf
  obtain ⟨f1', f2'⟩ := (torusState_iff hsg hh U u' f').1 hf'
  have hK := scaledK_herm sg h U
  obtain ⟨i, hi⟩ := compare_eigen hK (compare_unit_ne f2) f1
  obtain ⟨j, hj⟩ := compare_eigen hK (compare_unit_ne f2') f1'
  have huniq := window_unique hU.gap hδ hw
  have hij : i = j := huniq i j (by rw [hi]; exact hu) (by rw [hj]; exact hu')
  subst hij
  have huu : u = u' := hi.symm.trans hj
  subst huu
  refine ⟨rfl, compare_simple_phase hK (i := i) (fun j hj' => ?_) (by rw [hi]; exact f1)
    (by rw [hi]; exact f1') f2 f2'⟩
  exact huniq j i (by rw [hj', hi]; exact hu) (by rw [hi]; exact hu)

/-- The central ball does not wrap around the torus, end of §69.3 [ss:limit:3]. -/
private theorem compare_central_side {h R P : ℝ} {l m : ℕ} (hR : GapRange h R P l)
    (hm : IsCentral h m) : 2 * m + 1 ≤ l := by
  have h1 := hR.side_ge
  have h2 := hR.R_ge
  have h3 := hm.le
  have h4 := hR.h_le
  have h5 := hR.h_pos
  have : ((2 * m + 1 : ℕ) : ℝ) ≤ l := by
    push_cast
    refine le_of_mul_le_mul_right ?_ h5
    nlinarith
  exact_mod_cast this

/-- The local weight as a real number, end of §69.3 [ss:limit:3]. -/
private theorem compare_localWeight {l : ℕ} [NeZero l] {h : ℝ} {X : Finset (Site l)}
    (hX : 1 ≤ h ^ 2 * X.card) (ψ : Site l → ℂ) :
    localWeight h X ψ = ENNReal.ofReal ((∑ x ∈ X, ‖ψ x‖ ^ 2) / (h ^ 2 * X.card)) := by
  unfold localWeight
  rw [ENNReal.ofReal_div_of_pos (by linarith),
    ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The scaled area of the central ball is the same on all tori, end of §69.3 [ss:limit:3]. -/
private theorem compare_central_mass {h : ℝ} {l m : ℕ} [NeZero l] (hl : 2 * m + 1 ≤ l) :
    h ^ 2 * ((tball (0 : Site l) m).card : ℝ) = h ^ 2 * (2 * m + 1) ^ 2 := by
  rw [tball_card 0 hl]; push_cast; ring

/-- The difference of two products of three factors in `[0, 1]`, the sum of the errors of the tests
and the weights in §69.4 [ss:limit:4]. -/
private theorem compare_prod_diff {a b c a' b' c' κ : ℝ} (ha : a - a' ≤ κ) (hb : b - b' ≤ κ)
    (hc : c - c' ≤ κ) (a0 : 0 ≤ a) (b0' : 0 ≤ b') (c0' : 0 ≤ c') (b0 : 0 ≤ b) (hκ : 0 ≤ κ)
    (a1 : a ≤ 1) (b1 : b ≤ 1) (b1' : b' ≤ 1) (c1' : c' ≤ 1) :
    a * (b * c) ≤ a' * (b' * c') + 3 * κ := by
  have e : a * (b * c) - a' * (b' * c') = (a - a') * (b' * c') + a * ((b - b') * c') +
      a * (b * (c - c')) := by ring
  have h1 : (a - a') * (b' * c') ≤ κ := by
    have : 0 ≤ b' * c' := by positivity
    have : b' * c' ≤ 1 := by nlinarith
    nlinarith
  have h2 : a * ((b - b') * c') ≤ κ := by
    have : (b - b') * c' ≤ κ := by nlinarith
    nlinarith
  have h3 : a * (b * (c - c')) ≤ κ := by
    have : b * (c - c') ≤ κ := by nlinarith
    nlinarith
  linarith

/-- **The comparison of the sums for one sample,** §69.4 [ss:limit:4]: on the good events of both
tori the sum of the tests over the states of the first torus is at most the sum over the second
torus, plus `3 P^{-H}` for each state in the window, plus `P^{2H+4}` times the sum of the weights
with the outside norms. -/
theorem sum_compare : ∃ R₀ : ℝ, 48 ≤ R₀ ∧ ∀ (h R P a H v : ℝ) (l₁ l₂ : ℕ) [NeZero l₁] [NeZero l₂],
    GapRange h R P l₁ → GapRange h R P l₂ → h ≤ 1 / 20 → R₀ ≤ R → 0 ≤ a → a + 2 ≤ H → |v| + 2 ≤ R →
    ∀ sg₁ sg₂, IsEdgeSign sg₁ → IsEdgeSign sg₂ → ∀ (U₁ : Site l₁ → ℝ) (U₂ : Site l₂ → ℝ),
    (∀ y, 5 * (h * planeDist y 0) ≤ R → torusPull 0 U₁ y = torusPull 0 U₂ y) →
    TorusGood sg₁ h R P a U₁ → TorusGood sg₂ h R P a U₂ → ∀ m, IsCentral h m →
    ∀ (z : ℝ → ℝ) (G : Curve → ℝ), IsEnergyTest v z → IsBLTest G → (∀ u, 0 ≤ z u) → (∀ F, 0 ≤ G F) →
      torusSum (invDisorder h) Set.univ (testMark sg₁ h (tball 0 m) z G) (sg₁ • U₁) ≤
        torusSum (invDisorder h) Set.univ (testMark sg₂ h (tball 0 m) z G) (sg₂ • U₂) +
        ENNReal.ofReal (3 * P ^ (-H)) * torusSum (invDisorder h)
          (branchSet sg₁ h (Set.Icc (v - 1) (v + 1))) (fun _ _ => 1) (sg₁ • U₁) +
        ENNReal.ofReal (P ^ (2 * H + 4)) * torusSum (invDisorder h)
          (branchSet sg₁ h (Set.Icc (v - 1) (v + 1)))
          (fun _ => tailMark h (tball 0 m) ⌊R / (100 * h)⌋₊) (sg₁ • U₁) := by
  obtain ⟨R₀, hR₀, HP⟩ := good_pair
  refine ⟨R₀, hR₀, ?_⟩
  intro h R P a H v l₁ l₂ _ _ hR₁ hR₂ hh20 hR ha haH hv sg₁ sg₂ hsg₁ hsg₂ U₁ U₂ hU hG₁ hG₂ m hm z
    G hz hG hz0 hG0
  classical
  have hh := hR₁.h_pos
  have hP2 : 2 ≤ P := by linarith [hR₁.R_ge, hR₁.R_le]
  have hP0 : 0 < P := by linarith
  set κ := P ^ (-H) with hκ
  have hκ0 : 0 < κ := Real.rpow_pos_of_pos hP0 _
  have hκ1 : κ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have h2κ : 2 * κ ≤ P ^ (-a) := compare_two_window hP2 haH
  have ls₁ := compare_central_side hR₁ hm
  have ls₂ := compare_central_side hR₂ hm
  set c := h ^ 2 * (2 * (m : ℝ) + 1) ^ 2 with hc
  have hc1 : 1 ≤ c := hm.area
  have hX₁ := compare_central_mass (h := h) ls₁
  have hX₂ := compare_central_mass (h := h) ls₂
  set M := invDisorder h with hM
  set I := Set.Icc (v - 1) (v + 1) with hI
  set r := ⌊R / (100 * h)⌋₊ with hr
  -- the mark as a real number
  have mark : ∀ {l : ℕ} [NeZero l] (sg e : ℝ) (ψ : Site l → ℂ),
      h ^ 2 * ((tball (0 : Site l) m).card : ℝ) = c →
      testMark sg h (tball 0 m) z G e ψ = ENNReal.ofReal (z (branchCoord sg h e) *
        ((∑ x ∈ tball 0 m, ‖ψ x‖ ^ 2) / c * G (torusCurve h ψ))) := by
    intro l _ sg e ψ hX
    unfold testMark
    rw [compare_localWeight (by rw [hX]; exact hc1), hX, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (hz0 _)]
  have mass1 : ∀ {l : ℕ} [NeZero l] (ψ : Site l → ℂ), ∑ x, ‖ψ x‖ ^ 2 = 1 →
      0 ≤ (∑ x ∈ tball 0 m, ‖ψ x‖ ^ 2) / c ∧ (∑ x ∈ tball 0 m, ‖ψ x‖ ^ 2) / c ≤ 1 := by
    intro l _ ψ hψ
    refine ⟨by positivity, (div_le_one (by linarith)).2 (le_trans ?_ hc1)⟩
    rw [← hψ]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
  have hG1 : ∀ F, G F ≤ 1 := fun F => (le_abs_self _).trans (hG.bound F)
  have hz1 : ∀ u, z u ≤ 1 := fun u => (le_abs_self _).trans (hz.test.bound u)
  -- near energies and their partners
  let near : ℝ → Prop := fun e => ∃ f : Site l₁ → ℂ, TorusState M (sg₁ • U₁) e f ∧
    branchCoord sg₁ h e ∈ I ∧ vecOn f (tball 0 r)ᶜ ≤ P ^ (-(2 * H + 4))
  have hpart : ∀ e, near e → ∃ e' : ℝ, |branchCoord sg₁ h e - branchCoord sg₂ h e'| ≤ κ ∧
      (∀ f : Site l₁ → ℂ, TorusState M (sg₁ • U₁) e f → testMark sg₁ h (tball 0 m) z G e f ≤
        (⨆ (ψ : Site l₂ → ℂ) (_ : e' ∈ Set.univ ∧ TorusState M (sg₂ • U₂) e' ψ),
          testMark sg₂ h (tball 0 m) z G e' ψ) + ENNReal.ofReal (3 * κ)) := by
    rintro e ⟨f, hf, he, ht⟩
    have he1 : branchCoord sg₁ h e ≤ R - 1 := by
      have := he.2; have := le_abs_self v; linarith
    rw [← compare_energy_coord hsg₁ hh e] at hf
    obtain ⟨w, g, g1, g2, g3, g4⟩ := HP h R P a H l₁ l₂ hR₁ hR₂ hh20 hR ha haH sg₁ sg₂ hsg₁
      hsg₂ U₁ U₂ hU hG₂ _ f he1 hf ht
    refine ⟨branchEnergy sg₂ h w, by rw [compare_coord_energy hsg₂ hh]; exact g1,
      fun f' hf' => ?_⟩
    rw [← compare_energy_coord hsg₁ hh e] at hf'
    obtain ⟨-, d, hd, rfl⟩ := partner_unique (δ := κ) (w := branchCoord sg₁ h e) hsg₁ hh hG₁ h2κ
      (by linarith) hf hf' (by simpa using hκ0.le) (by simpa using hκ0.le)
    have hn : ∀ x, ‖(d • f) x‖ = ‖f x‖ := fun x => by simp [hd]
    have b1 := mass1 f hf.2
    have b2 := mass1 g g2.2
    refine le_trans ?_ (add_le_add_left (le_iSup₂_of_le g ⟨Set.mem_univ _, g2⟩ le_rfl) _)
    rw [mark sg₁ e (d • f) hX₁, mark sg₂ _ g hX₂, ← ENNReal.ofReal_add
      (mul_nonneg (hz0 _) (mul_nonneg b2.1 (hG0 _))) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [torusCurve_congr h hn, compare_coord_energy hsg₂ hh]
    simp only [hn]
    refine compare_prod_diff ?_ ?_ ?_ (hz0 _) b2.1 (hG0 _) b1.1 hκ0.le (hz1 _) b1.2
      b2.2 (hG1 _)
    · have := hz.test.lip.dist_le_mul (branchCoord sg₁ h e) w
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at this
      exact (le_abs_self _).trans (this.trans g1)
    · rw [← sub_div, div_le_iff₀ (by linarith)]
      have := (le_abs_self _).trans (g4 m hm.le)
      nlinarith
    · have := hG.lip.dist_le_mul (torusCurve h f) (torusCurve h g)
      rw [Real.dist_eq, NNReal.coe_one, one_mul] at this
      exact (le_abs_self _).trans (this.trans g3)
  choose! p hp1 hp2 using hpart
  have hinj : ∀ e e', near e → near e' → p e = p e' → e = e' := by
    rintro e e' ⟨f, hf, he, ht⟩ ⟨f', hf', he', ht'⟩ hpp
    have a1 := hp1 e ⟨f, hf, he, ht⟩
    have a2 := hp1 e' ⟨f', hf', he', ht'⟩
    rw [← hpp] at a2
    have hw : branchCoord sg₂ h (p e) + κ ≤ R := by
      have b0 := (abs_le.1 a1).1
      have b1 : branchCoord sg₁ h e ≤ v + 1 := he.2
      have b2 := le_abs_self v
      have b3 : κ ≤ 1 / 4 := by
        have : κ ≤ P ^ (-(2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        rw [Real.rpow_neg hP0.le, Real.rpow_two] at this
        exact this.trans (by rw [inv_le_comm₀ (by positivity) (by norm_num)]; nlinarith)
      linarith
    rw [← compare_energy_coord hsg₁ hh e] at hf
    rw [← compare_energy_coord hsg₁ hh e'] at hf'
    have := (partner_unique hsg₁ hh hG₁ h2κ hw hf hf' a1 a2).1
    rw [← compare_energy_coord hsg₁ hh e, this, compare_energy_coord hsg₁ hh e']
  -- the three sums
  set T₂ : ℝ → ℝ≥0∞ := fun e => ⨆ (ψ : Site l₂ → ℂ)
    (_ : e ∈ Set.univ ∧ TorusState M (sg₂ • U₂) e ψ), testMark sg₂ h (tball 0 m) z G e ψ with hT₂
  set N₁ : ℝ → ℝ≥0∞ := fun e => ⨆ (ψ : Site l₁ → ℂ)
    (_ : e ∈ branchSet sg₁ h I ∧ TorusState M (sg₁ • U₁) e ψ), (1 : ℝ≥0∞) with hN₁
  set F₁ : ℝ → ℝ≥0∞ := fun e => ⨆ (ψ : Site l₁ → ℂ)
    (_ : e ∈ branchSet sg₁ h I ∧ TorusState M (sg₁ • U₁) e ψ), tailMark h (tball 0 m) r ψ with hF₁
  have hterm : ∀ e, (⨆ (ψ : Site l₁ → ℂ) (_ : e ∈ Set.univ ∧ TorusState M (sg₁ • U₁) e ψ),
      testMark sg₁ h (tball 0 m) z G e ψ) ≤ ({e | near e}.indicator (fun e => T₂ (p e)) e +
        ENNReal.ofReal (3 * κ) * N₁ e) + ENNReal.ofReal (P ^ (2 * H + 4)) * F₁ e := by
    intro e
    refine iSup₂_le fun f hf => ?_
    by_cases hI' : branchCoord sg₁ h e ∈ I
    swap
    · have : z (branchCoord sg₁ h e) = 0 := by
        refine hz.supp _ (not_le.1 fun h1 => hI' ?_)
        rw [abs_le] at h1; exact ⟨by linarith, by linarith⟩
      simp [testMark, this]
    have hmem : e ∈ branchSet sg₁ h I := (mem_branchSet_iff hsg₁ hh I e).2 hI'
    by_cases hn : near e
    · refine le_trans (hp2 e hn f hf.2) (le_trans ?_ le_self_add)
      rw [Set.indicator_of_mem (by exact hn)]
      refine add_le_add_right ?_ _
      have : 1 ≤ N₁ e := le_iSup₂_of_le f ⟨hmem, hf.2⟩ le_rfl
      calc ENNReal.ofReal (3 * κ) = ENNReal.ofReal (3 * κ) * 1 := (mul_one _).symm
        _ ≤ _ := by gcongr
    · have ht : P ^ (-(2 * H + 4)) ≤ vecOn f (tball 0 r)ᶜ :=
        (not_le.1 fun h1 => hn ⟨f, hf.2, hI', h1⟩).le
      refine le_trans ?_ (le_add_self)
      have h1 : tailMark h (tball 0 m) r f ≤ F₁ e := le_iSup₂_of_le f ⟨hmem, hf.2⟩ le_rfl
      refine le_trans ?_ (mul_le_mul_right h1 _)
      have h2 : 1 ≤ ENNReal.ofReal (P ^ (2 * H + 4)) * ENNReal.ofReal (vecOn f (tball 0 r)ᶜ) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        calc (1 : ℝ) = P ^ (2 * H + 4) * P ^ (-(2 * H + 4)) := by
              rw [← Real.rpow_add hP0]; simp
          _ ≤ _ := by gcongr
      calc testMark sg₁ h (tball 0 m) z G e f ≤ 1 * (localWeight h (tball 0 m) f * 1) := by
            unfold testMark
            gcongr
            · exact ENNReal.ofReal_le_one.2 (hz1 _)
            · exact ENNReal.ofReal_le_one.2 (hG1 _)
        _ = localWeight h (tball 0 m) f * 1 := one_mul _
        _ ≤ localWeight h (tball 0 m) f * (ENNReal.ofReal (P ^ (2 * H + 4)) *
              ENNReal.ofReal (vecOn f (tball 0 r)ᶜ)) := by gcongr
        _ = _ := by unfold tailMark; ring
  have hsumT : ∑' e, {e | near e}.indicator (fun e => T₂ (p e)) e ≤ ∑' e, T₂ e := by
    rw [← tsum_subtype {e | near e} fun e => T₂ (p e)]
    refine tsum_comp_le_tsum_of_injective (f := fun e : {e | near e} => p e) ?_ T₂
    rintro ⟨e, he⟩ ⟨e', he'⟩ hee
    exact Subtype.ext (hinj e e' he he' hee)
  calc torusSum M Set.univ (testMark sg₁ h (tball 0 m) z G) (sg₁ • U₁)
      ≤ ∑' e, (({e | near e}.indicator (fun e => T₂ (p e)) e + ENNReal.ofReal (3 * κ) * N₁ e) +
          ENNReal.ofReal (P ^ (2 * H + 4)) * F₁ e) := tsum_le_tsum hterm
    _ = (∑' e, {e | near e}.indicator (fun e => T₂ (p e)) e) +
          ENNReal.ofReal (3 * κ) * (∑' e, N₁ e) +
          ENNReal.ofReal (P ^ (2 * H + 4)) * ∑' e, F₁ e := by
        rw [tsum_add, tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    _ ≤ _ := by
        unfold torusSum
        gcongr

end AndersonEdge
