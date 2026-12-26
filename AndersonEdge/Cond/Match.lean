module

public import AndersonEdge.Cond.Boxes
public import AndersonEdge.Curve.Field
public import AndersonEdge.Volume.Compare
public import AndersonEdge.Volume.Couple
public import AndersonEdge.Volume.Distance
public import AndersonEdge.Volume.Match

/-!
# The matching of states between a torus and independent squares

The relation of §70.2 [ss:conditional:2] between the states of two families of tori whose fields
agree near linked sites. A matched pair has close energies and curves and most of its mass in linked
balls. The statement is for two general families, so that it is used in both directions.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- The radius in sites of the ball about a center: scaled radius `b / 10`, `b = b_*`,
§70.2 [ss:conditional:2]. -/
def nearRadius (h b : ℝ) : ℕ := ⌊b / 10 / h⌋₊

/-- The depth in sites at which the fields agree: scaled radius `3 b`, §70.2 [ss:conditional:2]. -/
def linkDepth (h b : ℝ) : ℕ := ⌊3 * b / h⌋₊

variable {l₁ l₂ : ℕ} [NeZero l₁] [NeZero l₂] {A B : Type*}

/-- A link `Q` between the sites of two families of tori: the pairs of sites that are the same site
at depth `3 b_*` "inside one of the common squares", §70.2 [ss:conditional:2]. -/
structure SiteLink (h b : ℝ) (ω₁ : A → Site l₁ → ℝ) (ω₂ : B → Site l₂ → ℝ)
    (Q : A → Site l₁ → B → Site l₂ → Prop) : Prop where
  /-- The fields agree on the common ball of scaled radius `3 b` about linked sites. -/
  pull : ∀ a x c y, Q a x c y → ∀ z, planeDist z 0 < linkDepth h b →
    torusPull x (ω₁ a) z = torusPull y (ω₂ c) z
  /-- The central balls on one torus of the second family that are linked to different tori of the
  first family are disjoint. -/
  apart : ∀ a x a' x' c y y', Q a x c y → Q a' x' c y' → a ≠ a' →
    Disjoint (tball y (nearRadius h b)) (tball y' (nearRadius h b))

/-- The side conditions of the matching: scales `b`, gap exponent `a` and order `H ≥ a + 2`,
§70.2 [ss:conditional:2]. -/
structure MatchRange (h b a H : ℝ) (l₁ l₂ : ℕ) : Prop where
  /-- The mesh is positive. -/
  pos : 0 < h
  /-- The mesh is at most `1 / 20`. -/
  mesh : h ≤ 1 / 20
  /-- The buffer is at least five units. -/
  buffer : 5 ≤ b
  /-- The gap exponent is nonnegative. -/
  gap : 0 ≤ a
  /-- The order of the errors is above the gap exponent. -/
  order : a + 2 ≤ H
  /-- Six buffers and one site fit into the first torus. -/
  side₁ : 6 * b + h ≤ l₁ * h
  /-- Six buffers and one site fit into the second torus. -/
  side₂ : 6 * b + h ≤ l₂ * h

/-- A matched pair of §70.2 [ss:conditional:2]: the state `f` at `v` on the torus `a` of the first
family and the state `g` at `v'` on the torus `c` of the second family. -/
structure Matched (h b κ : ℝ) (Q : A → Site l₁ → B → Site l₂ → Prop) (a : A) (v : ℝ)
    (f : Site l₁ → ℂ) (c : B) (v' : ℝ) (g : Site l₂ → ℂ) : Prop where
  /-- The energies are within `κ`. -/
  energy : |v' - v| ≤ κ
  /-- The rescaled mass curves are within `κ`. -/
  curve : dist (torusCurve h f) (torusCurve h g) ≤ κ
  /-- More than half of the mass of each state lies in one of two linked central balls. -/
  place : ∃ x y, Q a x c y ∧ 1 / 2 < ∑ z ∈ tball x (nearRadius h b), ‖f z‖ ^ 2 ∧
    1 / 2 < ∑ z ∈ tball y (nearRadius h b), ‖g z‖ ^ 2

open Classical in
/-- The indicator of the states that may have no partner in `I`, §70.2 [ss:conditional:2]: no linked
site is a center, that is the norm outside its central ball is above `τ`, or the energy is within
`κ` of the complement of `I`. -/
def unmatchedMark (sg h b κ τ : ℝ) (I : Set ℝ) (Q : A → Site l₁ → B → Site l₂ → Prop) (a : A)
    (e : ℝ) (ψ : Site l₁ → ℂ) : ℝ≥0∞ :=
  if (∃ x c y, Q a x c y ∧ vecOn ψ (tball x (nearRadius h b))ᶜ ≤ τ) ∧
    ∀ t, |t - branchCoord sg h e| ≤ κ → t ∈ I then 0 else 1

/-! ### Coordinates, radii and exponents -/

/-- The coordinate of the energy with coordinate `v` is `v`, §69.1 [ss:limit:1]. -/
private theorem matched_coord_energy {sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h) (v : ℝ) :
    branchCoord sg h (branchEnergy sg h v) = v := by
  have hsq : sg * sg = 1 := by rcases hsg with rfl | rfl <;> norm_num
  unfold branchCoord branchEnergy invDisorder
  rw [← mul_assoc sg sg, hsq, one_mul, sub_sub_cancel, inv_mul_cancel_left₀ (by positivity)]

/-- The energy with the coordinate of `e` is `e`, §69.1 [ss:limit:1]. -/
private theorem matched_energy_coord {sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h) (e : ℝ) :
    branchEnergy sg h (branchCoord sg h e) = e := by
  have hsq : sg * sg = 1 := by rcases hsg with rfl | rfl <;> norm_num
  unfold branchCoord branchEnergy invDisorder
  rw [mul_inv_cancel_left₀ (by positivity), sub_sub_cancel, ← mul_assoc, hsq, one_mul]

/-- The sign of the bonds applied twice to a field is the identity. -/
private theorem matched_sign_two {sg : ℝ} (hsg : IsEdgeSign sg) {ι : Type*} (ω : ι → ℝ) :
    sg • sg • ω = ω := by
  rcases hsg with rfl | rfl <;> simp

/-- The radii `b / 10`, `b / 3`, `b` and `3 b` in sites, with patches of side one, and the sides of
the tori that they need, §70.2 [ss:conditional:2]. -/
private theorem matched_radii {h b : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 20) (hb : 5 ≤ b) :
    nearRadius h b + ⌈1 / h⌉₊ < ⌈b / 3 / h⌉₊ ∧ ⌈b / 3 / h⌉₊ < ⌈b / h⌉₊ ∧
    ⌈b / h⌉₊ + ⌈1 / h⌉₊ < linkDepth h b ∧ 1 ≤ h * ((⌈b / h⌉₊ : ℝ) - ⌈b / 3 / h⌉₊) ∧
    ∀ l : ℕ, 6 * b + h ≤ l * h → 4 * ⌈1 / h⌉₊ + 2 ≤ l ∧ 4 * ⌈b / 3 / h⌉₊ + 2 ≤ l ∧
      2 * linkDepth h b + 1 ≤ l := by
  unfold nearRadius linkDepth
  set x := 1 / h with hx
  have hx20 : 20 ≤ x := by rw [hx, le_div_iff₀ hh]; linarith
  set q := b * x with hq
  have hq5 : 5 * x ≤ q := by rw [hq]; gcongr
  have hxh : x * h = 1 := by rw [hx]; field_simp
  have e1 : b / 10 / h = q / 10 := by rw [hq, hx]; ring
  have e2 : b / 3 / h = q / 3 := by rw [hq, hx]; ring
  have e3 : b / h = q := by rw [hq, hx]; ring
  have e4 : 3 * b / h = 3 * q := by rw [hq, hx]; ring
  rw [e1, e2, e3, e4]
  have hq0 : 0 ≤ q := by linarith
  have a1 := Nat.floor_le (show 0 ≤ q / 10 by positivity)
  have a2 := Nat.le_ceil (q / 3)
  have a3 := Nat.ceil_lt_add_one (show 0 ≤ q / 3 by positivity)
  have a4 := Nat.le_ceil q
  have a5 := Nat.ceil_lt_add_one hq0
  have a6 := Nat.floor_le (show 0 ≤ 3 * q by positivity)
  have a7 := Nat.lt_floor_add_one (3 * q)
  have a8 := Nat.ceil_lt_add_one (show 0 ≤ x by positivity)
  refine ⟨?_, ?_, ?_, ?_, fun l hl => ?_⟩
  · have : ((⌊q / 10⌋₊ + ⌈x⌉₊ : ℕ) : ℝ) < ⌈q / 3⌉₊ := by push_cast; linarith
    exact_mod_cast this
  · have : ((⌈q / 3⌉₊ : ℕ) : ℝ) < ⌈q⌉₊ := by linarith
    exact_mod_cast this
  · have : ((⌈q⌉₊ + ⌈x⌉₊ : ℕ) : ℝ) < ⌊3 * q⌋₊ := by push_cast; linarith
    exact_mod_cast this
  · have : x ≤ (⌈q⌉₊ : ℝ) - ⌈q / 3⌉₊ := by linarith
    calc (1 : ℝ) = h * x := by rw [mul_comm]; exact hxh.symm
      _ ≤ _ := by gcongr
  · have hl' : 6 * q + 1 ≤ l := by
      have : (6 * b + h) * x ≤ l * h * x := by gcongr
      rw [mul_assoc (l : ℝ), mul_comm h x, hxh, mul_one] at this
      calc 6 * q + 1 = (6 * b + h) * x := by rw [hq, add_mul, mul_comm h x, hxh]; ring
        _ ≤ l := this
    refine ⟨?_, ?_, ?_⟩
    · have : ((4 * ⌈x⌉₊ + 2 : ℕ) : ℝ) ≤ l := by push_cast; linarith
      exact_mod_cast this
    · have : ((4 * ⌈q / 3⌉₊ + 2 : ℕ) : ℝ) ≤ l := by push_cast; linarith
      exact_mod_cast this
    · have : ((2 * ⌊3 * q⌋₊ + 1 : ℕ) : ℝ) ≤ l := by push_cast; linarith
      exact_mod_cast this

/-- The error of the matching with `W = P²`, `δ = P^{-H}` and `τ = P^{-(2H+4)}` is at most
`P^{-H}`, §69.4 [ss:limit:4]. -/
private theorem matched_rows {h P H C : ℝ} {r₁ r₂ : ℕ} (hr : 1 ≤ h * ((r₂ : ℝ) - r₁))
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
    exact congrArg (fun t : ℝ => P ^ t) (by push_cast; ring)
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
private theorem matched_two_window {P a H : ℝ} (hP : 2 ≤ P) (ha : a + 2 ≤ H) :
    2 * P ^ (-H) ≤ P ^ (-a) := by
  have hP0 : 0 < P := by linarith
  calc 2 * P ^ (-H) ≤ P * P ^ (-H) := by gcongr
    _ = P ^ (1 + -H) := by rw [Real.rpow_add hP0, Real.rpow_one]
    _ ≤ P ^ (-a) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)

/-- A power of order at most `-2` of a number at least `20` is at most `1 / 400`. -/
private theorem matched_small_pow {P H : ℝ} (hP : 20 ≤ P) (hH : 2 ≤ H) : P ^ (-H) ≤ 1 / 400 := by
  have hP0 : 0 < P := by linarith
  calc P ^ (-H) ≤ P ^ (-(2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ = (P ^ 2)⁻¹ := by rw [Real.rpow_neg hP0.le, Real.rpow_two]
    _ ≤ (20 ^ 2)⁻¹ := by gcongr
    _ = _ := by norm_num

/-- The mass of a unit vector on a set is one minus the square of the norm outside. -/
private theorem matched_mass {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ι → ℂ}
    (hf : ∑ x, ‖f x‖ ^ 2 = 1) (S : Finset ι) : ∑ x ∈ S, ‖f x‖ ^ 2 = 1 - vecOn f Sᶜ ^ 2 := by
  unfold vecOn
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity), ← hf,
    ← Finset.sum_add_sum_compl S fun x => ‖f x‖ ^ 2]
  ring

/-- A unit vector does not have mass above one half in each of two disjoint sets. -/
private theorem matched_two_halves {ι : Type*} [Fintype ι] {g : ι → ℂ} (hg : ∑ x, ‖g x‖ ^ 2 = 1)
    {S T : Finset ι} (h : Disjoint S T) (h1 : 1 / 2 < ∑ z ∈ S, ‖g z‖ ^ 2)
    (h2 : 1 / 2 < ∑ z ∈ T, ‖g z‖ ^ 2) : False := by
  classical
  have : ∑ z ∈ S ∪ T, ‖g z‖ ^ 2 ≤ 1 := by
    rw [← hg]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
  rw [Finset.sum_union h] at this
  linarith

/-- The depth of a site of a square passes to smaller depths. -/
private theorem matched_deep_mono {m ρ ρ' : ℕ} (h : ρ ≤ ρ') {i : Site m} (hi : DeepSite ρ' i) :
    DeepSite ρ i := by
  obtain ⟨⟨a, b⟩, c, d⟩ := hi
  exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩

/-! ### The link and the partner -/

/-- The squares of one torus are linked to it at the sites of depth `3 b` of the squares, in both
orders of the two families, §70.2 [ss:conditional:2]. -/
theorem siteLink_cell {h b : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 20) (hb : 5 ≤ b) {l m : ℕ} [NeZero l]
    [NeZero m] (ω : Site l → ℝ) :
    SiteLink h b (fun _ : Unit => ω) (cellNoise m ω)
        (fun _ x c i => DeepSite (linkDepth h b) i ∧ x = cellSite c i) ∧
      SiteLink h b (cellNoise m ω) (fun _ : Unit => ω)
        (fun c i _ x => DeepSite (linkDepth h b) i ∧ x = cellSite c i) := by
  have hdepth : 1 + nearRadius h b ≤ linkDepth h b := by
    obtain ⟨k1, k2, k3, -⟩ := matched_radii hh hh' hb
    omega
  refine ⟨⟨?_, fun a x a' x' c y y' _ _ hne => absurd (Subsingleton.elim a a') hne⟩, ⟨?_, ?_⟩⟩
  · rintro _ x c i ⟨hi, rfl⟩ z hz
    exact cellNoise_pull ω c hi hz
  · rintro c i _ x ⟨hi, rfl⟩ z hz
    exact (cellNoise_pull ω c hi hz).symm
  · rintro c i c' i' _ x x' ⟨hi, rfl⟩ ⟨hi', rfl⟩ hne
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨j, -, hj⟩ := (deep_ball c le_rfl (matched_deep_mono hdepth hi)).1 z
      (Finset.mem_filter.1 hz).2
    obtain ⟨j', -, hj'⟩ := (deep_ball c' le_rfl (matched_deep_mono hdepth hi')).1 z
      (Finset.mem_filter.1 hz').2
    exact hne (congrArg Prod.fst
      (cellSite_injective (a₁ := (c, j)) (a₂ := (c', j')) (hj.symm.trans hj')))

/-- **Every state with a linked center has a partner on the good event of the other torus,**
§70.2 [ss:conditional:2]: "take a cutoff equal to one to distance `b_* / 3` from its center, zero
beyond `b_*`, inside the common square", and use "the gap on the target torus". -/
theorem link_partner : ∃ P₀ : ℝ, 20 ≤ P₀ ∧ ∀ (h b P a H : ℝ) (l₁ l₂ : ℕ) [NeZero l₁] [NeZero l₂],
    MatchRange h b a H l₁ l₂ → P₀ ≤ P → ∀ sg, IsEdgeSign sg → ∀ (ω₁ : Site l₁ → ℝ)
    (ω₂ : Site l₂ → ℝ) (x : Site l₁) (y : Site l₂),
    (∀ z, planeDist z 0 < linkDepth h b → torusPull x ω₁ z = torusPull y ω₂ z) → ∀ Rg : ℝ,
    TorusGood sg h Rg P a (sg • ω₂) → ∀ (v : ℝ) (f : Site l₁ → ℂ), v ≤ P → v + 1 ≤ Rg →
    TorusState (invDisorder h) ω₁ (branchEnergy sg h v) f →
    vecOn f (tball x (nearRadius h b))ᶜ ≤ P ^ (-(2 * H + 4)) →
      ∃ (v' : ℝ) (g : Site l₂ → ℂ), TorusState (invDisorder h) ω₂ (branchEnergy sg h v') g ∧
        |v' - v| ≤ P ^ (-H) ∧ dist (torusCurve h f) (torusCurve h g) ≤ P ^ (-H) ∧
        1 / 2 < ∑ z ∈ tball x (nearRadius h b), ‖f z‖ ^ 2 ∧
        1 / 2 < ∑ z ∈ tball y (nearRadius h b), ‖g z‖ ^ 2 := by
  obtain ⟨C, hC, HM⟩ := pair_match
  refine ⟨max 20 (2 * C), le_max_left _ _, ?_⟩
  intro h b P a H l₁ l₂ _ _ hR hP sg hsg ω₁ ω₂ x y hV Rg hG v f hv hv' hf ht
  have hh := hR.pos
  have hP20 : 20 ≤ P := (le_max_left _ _).trans hP
  have hCP : 2 * C ≤ P := (le_max_right _ _).trans hP
  have hP1 : 1 ≤ P := by linarith
  have hP0 : 0 < P := by linarith
  have hH : 2 ≤ H := by linarith [hR.gap, hR.order]
  obtain ⟨k1, k2, k3, k4, k5⟩ := matched_radii hh hR.mesh hR.buffer
  have hδ : 0 < P ^ (-H) := Real.rpow_pos_of_pos hP0 _
  have hκ : P ^ (-H) ≤ 1 / 400 := matched_small_pow hP20 hH
  have hτ : P ^ (-(2 * H + 4)) ≤ 1 / 400 := matched_small_pow hP20 (by linarith)
  have hrow := matched_rows k4 hP1 hC hCP (show 0 ≤ H by linarith)
  rw [← matched_sign_two hsg ω₁] at hf
  obtain ⟨f1, f2⟩ := (torusState_iff hsg hh (sg • ω₁) v f).1 hf
  have hpull : ∀ z, planeDist z 0 < linkDepth h b →
      torusPull x (sg • ω₁) z = torusPull y (sg • ω₂) z := by
    intro z hz
    have := hV z hz
    simp only [torusPull, Pi.smul_apply] at this ⊢
    rw [this]
  obtain ⟨i, g, g1, g2, g3, g4, g5⟩ := HM sg sg h 1 (P ^ 2) v (P ^ (-H)) (P ^ (-(2 * H + 4)))
    hsg hsg hh (by linarith [hR.mesh]) le_rfl (by nlinarith) (by nlinarith) hδ (by linarith) _ _ _ _
    k1 k2 k3 l₁ l₂ (k5 l₂ hR.side₂).1 (k5 l₁ hR.side₁).2.1 (k5 l₂ hR.side₂).2.1
    (k5 l₁ hR.side₁).2.2 (k5 l₂ hR.side₂).2.2 x y (sg • ω₁) (sg • ω₂) hpull f f2 f1 ht
    (fun z _ _ => hG.form z) (scaledK_herm sg h (sg • ω₂))
    (window_unique hG.gap (matched_two_window (by linarith) hR.order) (by linarith))
    (hrow.trans (by linarith))
  have hstate := (torusState_iff hsg hh (sg • ω₂) _ g).2 ⟨g3, g2⟩
  rw [matched_sign_two hsg] at hstate
  have hm1 : 1 / 2 + 1 / 400 < ∑ z ∈ tball x (nearRadius h b), ‖f z‖ ^ 2 := by
    rw [matched_mass f2]
    have h0 : 0 ≤ vecOn f (tball x (nearRadius h b))ᶜ := Real.sqrt_nonneg _
    have h1 := ht.trans hτ
    nlinarith
  have hm2 := (abs_le.1 ((g5 (nearRadius h b) (by omega)).trans hrow)).2
  exact ⟨_, g, hstate, g1, g4.trans hrow, by linarith, by linarith⟩

/-! ### Uniqueness and the sums -/

/-- **No conflicting pairs, §70.2 [ss:conditional:2]**: two matched pairs with the same state of the
second family have the same state of the first family. The disjoint balls give the torus, the gaps
on both sides give the state. With the families exchanged this is the other injection. -/
theorem matched_unique {h b κ P a : ℝ} {sg : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h)
    (hκ : 2 * κ ≤ P ^ (-a)) {R₁ R₂ : ℝ} {ω₁ : A → Site l₁ → ℝ} {ω₂ : B → Site l₂ → ℝ}
    {Q : A → Site l₁ → B → Site l₂ → Prop} (hQ : SiteLink h b ω₁ ω₂ Q)
    (h₁ : ∀ a', TorusGood sg h R₁ P a (sg • ω₁ a'))
    (h₂ : ∀ c, TorusGood sg h R₂ P a (sg • ω₂ c)) {a₁ a₂ : A} {c : B} {v₁ v₂ v : ℝ}
    {f₁ f₂ : Site l₁ → ℂ} {g₁ g₂ : Site l₂ → ℂ} (hv₁ : v + κ ≤ R₁) (hv₂ : v + κ ≤ R₂)
    (hf₁ : TorusState (invDisorder h) (ω₁ a₁) (branchEnergy sg h v₁) f₁)
    (hf₂ : TorusState (invDisorder h) (ω₁ a₂) (branchEnergy sg h v₂) f₂)
    (hg₁ : TorusState (invDisorder h) (ω₂ c) (branchEnergy sg h v) g₁)
    (hg₂ : TorusState (invDisorder h) (ω₂ c) (branchEnergy sg h v) g₂)
    (m₁ : Matched h b κ Q a₁ v₁ f₁ c v g₁) (m₂ : Matched h b κ Q a₂ v₂ f₂ c v g₂) :
    a₁ = a₂ ∧ v₁ = v₂ ∧ ∃ z : ℂ, ‖z‖ = 1 ∧ f₂ = z • f₁ := by
  have κ0 : 0 ≤ κ := (abs_nonneg _).trans m₁.energy
  have h0 : |v - v| ≤ κ := by simpa using κ0
  rw [← matched_sign_two hsg (ω₂ c)] at hg₁ hg₂
  obtain ⟨-, z, hz, hg⟩ := partner_unique (w := v) hsg hh (h₂ c) hκ hv₂ hg₁ hg₂ h0 h0
  obtain ⟨x, y, q1, -, q2⟩ := m₁.place
  obtain ⟨x', y', q1', -, q2'⟩ := m₂.place
  have ha : a₁ = a₂ := by
    by_contra hne
    refine matched_two_halves hg₁.2 (hQ.apart _ _ _ _ _ _ _ q1 q1' hne) q2 ?_
    simpa [hg, hz] using q2'
  subst ha
  rw [← matched_sign_two hsg (ω₁ _)] at hf₁ hf₂
  exact ⟨rfl, partner_unique (w := v) hsg hh (h₁ _) hκ hv₁ hf₁ hf₂
    (by rw [abs_sub_comm]; exact m₁.energy) (by rw [abs_sub_comm]; exact m₂.energy)⟩

/-- The sum over a family of tori of the sums over the states is one sum over the pairs of a torus
and an energy, as in (2.4) [eq:intensity]. -/
private theorem matched_flat {l : ℕ} [NeZero l] {C : Type*} [Fintype C] (M : ℝ) (J : Set ℝ)
    (g : C → ℝ → (Site l → ℂ) → ℝ≥0∞) (ω : C → Site l → ℝ) :
    ∑ c, torusSum M J (g c) (ω c) =
      ∑' q : C × ℝ, ⨆ (ψ : Site l → ℂ) (_ : q.2 ∈ J ∧ TorusState M (ω q.1) q.2 ψ),
        g q.1 q.2 ψ := by
  rw [tsum_prod', tsum_fintype]
  simp only [torusSum]

/-- **The comparison for one sample, §70.2 [ss:conditional:2]**: on the good events the sum of a
test of the curves over the states in `I` of the first family is at most the sum over the second
family, plus `P^{-H}` for each state, plus the number of unmatched states. -/
theorem matched_sum : ∃ P₀ : ℝ, 20 ≤ P₀ ∧ ∀ (h b P a H : ℝ) (l₁ l₂ : ℕ) [NeZero l₁] [NeZero l₂],
    MatchRange h b a H l₁ l₂ → P₀ ≤ P → ∀ sg, IsEdgeSign sg → ∀ (A B : Type) [Fintype A] [Fintype B]
    (ω₁ : A → Site l₁ → ℝ) (ω₂ : B → Site l₂ → ℝ) (Q : A → Site l₁ → B → Site l₂ → Prop),
    SiteLink h b ω₁ ω₂ Q → ∀ R₁ R₂ : ℝ, (∀ a', TorusGood sg h R₁ P a (sg • ω₁ a')) →
    (∀ c, TorusGood sg h R₂ P a (sg • ω₂ c)) → ∀ I : Set ℝ,
    (∀ v ∈ I, v ≤ P ∧ v + 1 ≤ R₁ ∧ v + 1 ≤ R₂) → ∀ G : Curve → ℝ, IsBLTest G → (∀ F, 0 ≤ G F) →
      ∑ a', torusSum (invDisorder h) (branchSet sg h I)
          (fun _ ψ => ENNReal.ofReal (G (torusCurve h ψ))) (ω₁ a') ≤
        (∑ c, torusSum (invDisorder h) (branchSet sg h I)
          (fun _ ψ => ENNReal.ofReal (G (torusCurve h ψ))) (ω₂ c)) +
        ENNReal.ofReal (P ^ (-H)) *
          (∑ a', torusSum (invDisorder h) (branchSet sg h I) (fun _ _ => 1) (ω₁ a')) +
        ∑ a', torusSum (invDisorder h) (branchSet sg h I)
          (unmatchedMark sg h b (P ^ (-H)) (P ^ (-(2 * H + 4))) I Q a') (ω₁ a') := by
  obtain ⟨P₀, hP₀, HP⟩ := link_partner
  refine ⟨P₀, hP₀, ?_⟩
  intro h b P a H l₁ l₂ _ _ hR hP sg hsg A B _ _ ω₁ ω₂ Q hQ R₁ R₂ h₁ h₂ I hI G hG hG0
  classical
  have hh := hR.pos
  have hP20 : 20 ≤ P := hP₀.trans hP
  have hP0 : 0 < P := by linarith
  have hH : 2 ≤ H := by linarith [hR.gap, hR.order]
  have hκ0 : 0 < P ^ (-H) := Real.rpow_pos_of_pos hP0 _
  have hκ1 : P ^ (-H) ≤ 1 / 400 := matched_small_pow hP20 hH
  have h2κ : 2 * P ^ (-H) ≤ P ^ (-a) := matched_two_window (by linarith) hR.order
  set τ := P ^ (-(2 * H + 4)) with hτ
  set M := invDisorder h with hM
  set J := branchSet sg h I with hJ
  obtain ⟨T₂, hT₂⟩ : ∃ T : B × ℝ → ℝ≥0∞, T = fun q => ⨆ (ψ : Site l₂ → ℂ)
      (_ : q.2 ∈ J ∧ TorusState M (ω₂ q.1) q.2 ψ), ENNReal.ofReal (G (torusCurve h ψ)) :=
    ⟨_, rfl⟩
  -- the states with a partner
  let good : A × ℝ → Prop := fun p => ∃ f : Site l₁ → ℂ, TorusState M (ω₁ p.1) p.2 f ∧ p.2 ∈ J ∧
    unmatchedMark sg h b (P ^ (-H)) τ I Q p.1 p.2 f = 0
  have hpart : ∀ p, good p → ∃ q : B × ℝ, (∃ f g, TorusState M (ω₁ p.1) p.2 f ∧
      TorusState M (ω₂ q.1) q.2 g ∧ Matched h b (P ^ (-H)) Q p.1 (branchCoord sg h p.2) f q.1
        (branchCoord sg h q.2) g) ∧
      branchCoord sg h q.2 ∈ I ∧ ∀ f, TorusState M (ω₁ p.1) p.2 f →
        ENNReal.ofReal (G (torusCurve h f)) ≤ T₂ q + ENNReal.ofReal (P ^ (-H)) := by
    rintro ⟨a', e⟩ ⟨f, hf, he, hu⟩
    dsimp only at hf he hu ⊢
    have hvI : branchCoord sg h e ∈ I := (mem_branchSet_iff hsg hh I e).1 he
    obtain ⟨k1, k2, k3⟩ := hI _ hvI
    unfold unmatchedMark at hu
    split_ifs at hu with hc
    · obtain ⟨⟨x, c, y, hq, hx⟩, hin⟩ := hc
      have hfv : TorusState M (ω₁ a') (branchEnergy sg h (branchCoord sg h e)) f := by
        rwa [matched_energy_coord hsg hh]
      obtain ⟨v', g, g1, g2, g3, g4, g5⟩ := HP h b P a H l₁ l₂ hR hP sg hsg (ω₁ a') (ω₂ c) x y
        (hQ.pull _ _ _ _ hq) R₂ (h₂ c) _ f k1 k3 hfv hx
      have hv'I : v' ∈ I := hin v' g2
      refine ⟨(c, branchEnergy sg h v'), ⟨f, g, hf, g1, ?_⟩, ?_, fun f' hf' => ?_⟩
      · rw [matched_coord_energy hsg hh]
        exact ⟨g2, g3, x, y, hq, g4, g5⟩
      · rw [matched_coord_energy hsg hh]
        exact hv'I
      · have hfv' : TorusState M (ω₁ a') (branchEnergy sg h (branchCoord sg h e)) f' := by
          rwa [matched_energy_coord hsg hh]
        have h0 : |branchCoord sg h e - branchCoord sg h e| ≤ P ^ (-H) := by
          simpa using hκ0.le
        rw [← matched_sign_two hsg (ω₁ a')] at hfv hfv'
        obtain ⟨-, d, hd, hd'⟩ := partner_unique (w := branchCoord sg h e) hsg hh (h₁ a') h2κ
          (by linarith) hfv hfv' h0 h0
        have hn : ∀ z, ‖f' z‖ = ‖f z‖ := fun z => by simp [hd', hd]
        rw [torusCurve_congr h hn]
        have hmem : branchEnergy sg h v' ∈ J := Set.mem_image_of_mem _ hv'I
        have h1 : ENNReal.ofReal (G (torusCurve h g)) ≤ T₂ (c, branchEnergy sg h v') := by
          simp only [hT₂]
          exact le_iSup₂_of_le (f := fun (ψ : Site l₂ → ℂ) (_ : branchEnergy sg h v' ∈ J ∧
            TorusState M (ω₂ c) (branchEnergy sg h v') ψ) => ENNReal.ofReal (G (torusCurve h ψ)))
            g ⟨hmem, g1⟩ le_rfl
        refine le_trans ?_ (add_le_add_left h1 _)
        rw [← ENNReal.ofReal_add (hG0 _) hκ0.le]
        refine ENNReal.ofReal_le_ofReal ?_
        have := hG.lip.dist_le_mul (torusCurve h f) (torusCurve h g)
        rw [Real.dist_eq, NNReal.coe_one, one_mul] at this
        linarith [le_abs_self (G (torusCurve h f) - G (torusCurve h g))]
    · exact absurd hu one_ne_zero
  choose p hp1 hp2 hp3 using fun q : {q // good q} => hpart q.val q.property
  have hinj : Function.Injective p := by
    rintro ⟨⟨a₁, e₁⟩, k₁⟩ ⟨⟨a₂, e₂⟩, k₂⟩ hpp
    obtain ⟨f, g, f1, f2, f3⟩ := hp1 ⟨(a₁, e₁), k₁⟩
    obtain ⟨f', g', f1', f2', f3'⟩ := hp1 ⟨(a₂, e₂), k₂⟩
    have hv := hI _ (hp2 ⟨(a₁, e₁), k₁⟩)
    rw [← hpp] at f2' f3'
    generalize p ⟨(a₁, e₁), k₁⟩ = q at f2 f2' f3 f3' hv
    have s1 : TorusState M (ω₁ a₁) (branchEnergy sg h (branchCoord sg h e₁)) f := by
      rwa [matched_energy_coord hsg hh]
    have s1' : TorusState M (ω₁ a₂) (branchEnergy sg h (branchCoord sg h e₂)) f' := by
      rwa [matched_energy_coord hsg hh]
    have s2 : TorusState M (ω₂ q.1) (branchEnergy sg h (branchCoord sg h q.2)) g := by
      rwa [matched_energy_coord hsg hh]
    have s2' : TorusState M (ω₂ q.1) (branchEnergy sg h (branchCoord sg h q.2)) g' := by
      rwa [matched_energy_coord hsg hh]
    obtain ⟨h3, h4, -⟩ := matched_unique hsg hh h2κ hQ h₁ h₂
      (show branchCoord sg h q.2 + P ^ (-H) ≤ R₁ by linarith [hv.2.1])
      (show branchCoord sg h q.2 + P ^ (-H) ≤ R₂ by linarith [hv.2.2]) s1 s1' s2 s2' f3 f3'
    have h5 : e₁ = e₂ := by
      rw [← matched_energy_coord hsg hh e₁, h4, matched_energy_coord hsg hh e₂]
    exact Subtype.ext (Prod.ext h3 h5)
  -- the sums over the torus and the energy
  rw [matched_flat, matched_flat, matched_flat, matched_flat, ← hT₂]
  obtain ⟨N₁, hN₁⟩ : ∃ N : A × ℝ → ℝ≥0∞, N = fun q => ⨆ (ψ : Site l₁ → ℂ)
      (_ : q.2 ∈ J ∧ TorusState M (ω₁ q.1) q.2 ψ), (1 : ℝ≥0∞) := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F : A × ℝ → ℝ≥0∞, F = fun q => ⨆ (ψ : Site l₁ → ℂ)
      (_ : q.2 ∈ J ∧ TorusState M (ω₁ q.1) q.2 ψ),
      unmatchedMark sg h b (P ^ (-H)) τ I Q q.1 q.2 ψ := ⟨_, rfl⟩
  rw [← hN₁, ← hF₁]
  obtain ⟨W, hW⟩ : ∃ W : A × ℝ → ℝ≥0∞, W = fun q => if hq : good q then T₂ (p ⟨q, hq⟩) else 0 :=
    ⟨_, rfl⟩
  have hWp : ∀ q (hq : good q), W q = T₂ (p ⟨q, hq⟩) := fun q hq => by
    simp only [hW, dite_eq_left hq]
  have hterm : ∀ q : A × ℝ, (⨆ (ψ : Site l₁ → ℂ) (_ : q.2 ∈ J ∧ TorusState M (ω₁ q.1) q.2 ψ),
      ENNReal.ofReal (G (torusCurve h ψ))) ≤
        W q + ENNReal.ofReal (P ^ (-H)) * N₁ q + F₁ q := by
    intro q
    refine iSup₂_le fun f hf => ?_
    by_cases hn : good q
    · refine le_trans (hp3 ⟨q, hn⟩ f hf.2) (le_trans ?_ le_self_add)
      rw [hWp q hn]
      refine add_le_add_right ?_ _
      have : 1 ≤ N₁ q := by
        simp only [hN₁]
        exact le_iSup₂_of_le (f := fun (ψ : Site l₁ → ℂ)
          (_ : q.2 ∈ J ∧ TorusState M (ω₁ q.1) q.2 ψ) => (1 : ℝ≥0∞)) f hf le_rfl
      calc ENNReal.ofReal (P ^ (-H)) = ENNReal.ofReal (P ^ (-H)) * 1 := (mul_one _).symm
        _ ≤ _ := by gcongr
    · have hu : unmatchedMark sg h b (P ^ (-H)) τ I Q q.1 q.2 f = 1 := by
        by_contra hne
        refine hn ⟨f, hf.2, hf.1, ?_⟩
        unfold unmatchedMark at hne ⊢
        split_ifs at hne ⊢
        · rfl
        · exact absurd rfl hne
      have h1 : 1 ≤ F₁ q := by
        simp only [hF₁]
        rw [← hu]
        exact le_iSup₂_of_le (f := fun (ψ : Site l₁ → ℂ)
          (_ : q.2 ∈ J ∧ TorusState M (ω₁ q.1) q.2 ψ) =>
            unmatchedMark sg h b (P ^ (-H)) τ I Q q.1 q.2 ψ) f hf le_rfl
      refine le_trans ?_ (h1.trans le_add_self)
      exact ENNReal.ofReal_le_one.2 ((le_abs_self _).trans (hG.bound _))
  have hsumT : ∑' q, W q ≤ ∑' q, T₂ q := by
    have h1 : W = {q | good q}.indicator W := by
      funext q
      by_cases hq : good q
      · rw [Set.indicator_of_mem (show q ∈ {q | good q} from hq)]
      · rw [Set.indicator_of_notMem (show q ∉ {q | good q} from hq)]
        simp only [hW, dite_eq_right hq]
    rw [h1, ← tsum_subtype {q | good q} W]
    calc _ = ∑' q : {q // good q}, T₂ (p q) := tsum_congr fun q => hWp q.val q.property
      _ ≤ _ := tsum_comp_le_tsum_of_injective hinj T₂
  calc _ ≤ ∑' q, (W q + ENNReal.ofReal (P ^ (-H)) * N₁ q + F₁ q) := tsum_le_tsum hterm
    _ = (∑' q, W q) + ENNReal.ofReal (P ^ (-H)) * (∑' q, N₁ q) + (∑' q, F₁ q) := by
        rw [tsum_add, tsum_add, ENNReal.tsum_mul_left]
    _ ≤ _ := by gcongr

end AndersonEdge
