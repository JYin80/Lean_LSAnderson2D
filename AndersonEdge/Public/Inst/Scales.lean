module

public import AndersonEdge.Public.Scales
public import AndersonEdge.Assembly.Main
public import AndersonEdge.Assembly.MarkedDecay
public import AndersonEdge.Final.Grow
public import AndersonEdge.Final.Last

/-!
# Nondegenerate instances of Theorem 1

Instances of the clauses of Theorem 1 [th:scales], §72 [assembly]. Clause (i) is taken at the lower
edge at `u = c_λ`, on a window with the free edge `|E| = 4` inside, on a torus with an odd number of
sites on the side and on the plane. Clause (ii) is taken on the window `[-3/2, 3/2]` of length
three. The spectral statement is taken on a set of energies with `±4` in its interior.
-/

@[expose] public section

-- the file has examples only
set_option linter.privateModule false

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge.Inst

/-- An odd number of sites with scaled side at least `x`. -/
private theorem scales_odd_side {h : ℝ} (hh : 0 < h) (x : ℝ) : ∃ l : ℕ, Odd l ∧ x ≤ l * h := by
  refine ⟨2 * ⌈|x| / h⌉₊ + 1, ⟨_, rfl⟩, ?_⟩
  have h1 := Nat.le_ceil (|x| / h)
  rw [div_le_iff₀ hh] at h1
  push_cast
  nlinarith [le_abs_self x, abs_nonneg x, Nat.cast_nonneg (α := ℝ) ⌈|x| / h⌉₊]

/-- A strip across the free edge: `u = c_λ` is as large, and `λ` as small, as one asks, and
`I = [c_λ - 1/2, c_λ + e]` has the free edge `|E| = 4` inside. -/
private theorem scales_free_point (u₀ h₀ d : ℝ) (hh : 0 < h₀) (hd : 0 < d) :
    ∃ lam e : ℝ, 0 < lam ∧ lam ≤ h₀ ∧ u₀ ≤ edgeShift lam ∧ 0 < e ∧
      edgeShift lam ≤ edgeShift lam + invDisorder lam * d ∧
      Set.Icc (edgeShift lam - 1 / 2) (edgeShift lam + e) ⊆
        Set.Icc (edgeShift lam - 1) (edgeShift lam + 1) ∩
          Set.Iic (edgeShift lam + invDisorder lam * d) ∧
      0 < volume (Set.Icc (edgeShift lam - 1 / 2) (edgeShift lam + e)) := by
  obtain ⟨lam, ⟨h1, h2⟩, h3⟩ := ((edgeShift_tendsto.eventually_ge_atTop u₀).and
    (Ioo_mem_nhdsGT hh)).exists.imp fun lam h => (⟨h.2, h.1⟩ : lam ∈ Set.Ioo 0 h₀ ∧ _)
  have hM : 0 < invDisorder lam := by unfold invDisorder; positivity
  have p : 0 < invDisorder lam * d := by positivity
  refine ⟨lam, min 1 (invDisorder lam * d), h1, h2.le, h3, by positivity, by linarith,
    fun v hv => ⟨⟨by linarith [hv.1], ?_⟩, ?_⟩, ?_⟩
  · linarith [hv.2, min_le_left 1 (invDisorder lam * d)]
  · exact hv.2.trans (by gcongr; exact min_le_right _ _)
  · rw [Real.volume_Icc, ENNReal.ofReal_pos]
    have : 0 < min 1 (invDisorder lam * d) := by positivity
    linarith

/-- The window `J_-(I)` of an interval `I` of positive length at the lower edge is an interval of
positive length, hence Borel, so both ratios of (2.5) [eq:counts] are tested on it. -/
private theorem scales_window {lam : ℝ} (hl : 0 < lam) {I : Set ℝ} (hI : I.OrdConnected)
    (hv : 0 < volume I) : (branchSet (-1) lam I).OrdConnected ∧
      MeasurableSet (branchSet (-1) lam I) ∧ 0 < volume (branchSet (-1) lam I) := by
  have h := (ordConnected_branchSet_iff (.inr rfl) hl I).2 hI
  refine ⟨h, h.measurableSet, ?_⟩
  rw [volume_branchSet (.inr rfl) hl]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by positivity)).ne' hv.ne'

/-- `scales_edge` at the lower edge, `d₀ = d₁`, `u = c_λ`, `I = [u - 1/2, u + e]` across the free
edge: both tails in both ratios on a torus of odd side on which radii above `e^{C u}/λ` fit,
`2 e^{C u} < λ l`, and both tails in the first ratio on the plane. -/
example : ∃ (lam e c C : ℝ) (l : ℕ) (hl : 0 < l), 0 < lam ∧ 1 < edgeShift lam ∧ 0 < e ∧ 0 < c ∧
    c < C ∧ Odd l ∧ 2 * Real.exp (C * edgeShift lam) < lam * l ∧
    let u := edgeShift lam
    let J := branchSet (-1) lam (Set.Icc (u - 1 / 2) (u + e))
    let low : ℝ → ℕ → Prop := fun _ r => lam * r < Real.exp (c * u)
    let upp : ℝ → ℕ → Prop := fun _ r => Real.exp (C * u) < lam * r
    ((Space.torus l hl).IntensityTail (invDisorder lam) J low (Real.exp (-c * u)) ∧
      (Space.torus l hl).CondTail (invDisorder lam) J low (Real.exp (-c * u)) ∧
      (Space.torus l hl).IntensityTail (invDisorder lam) J upp (Real.exp (-Real.exp (c * u))) ∧
      (Space.torus l hl).CondTail (invDisorder lam) J upp (Real.exp (-Real.exp (c * u)))) ∧
    Space.plane.IntensityTail (invDisorder lam) J low (Real.exp (-c * u)) ∧
    Space.plane.IntensityTail (invDisorder lam) J upp (Real.exp (-Real.exp (c * u))) := by
  obtain ⟨d₁, u₀, c, C, B, l₀, hd, -, hu₀, hc, hC, -, hl₀, H⟩ :=
    scales_edge lower_holds upper_stmt lastTest growTest
  obtain ⟨lam, e, h1, h2, h3, h4, h5, h6, h7⟩ := scales_free_point u₀ l₀ d₁ hl₀ hd
  obtain ⟨l, ho, hs⟩ := scales_odd_side h1
    (max (Real.exp (B * (1 + edgeShift lam))) (4 * Real.exp (C * edgeShift lam)))
  obtain ⟨w1, w2, w3⟩ := scales_window h1 Set.ordConnected_Icc h7
  have big : 2 * Real.exp (C * edgeShift lam) < lam * l := by
    have := (le_max_right _ _).trans hs
    have := Real.exp_pos (C * edgeShift lam)
    linarith
  have K := H d₁ le_rfl lam h1 h2 (-1) (.inr rfl) _ h3 h5 _ h6
  have T := K (.torus l ho.pos)
  have T1 := T.1 ((div_le_iff₀ h1).2 ((le_max_left _ _).trans hs))
  have P := K .plane
  exact ⟨lam, e, c, C, l, ho.pos, h1, hu₀.trans_le h3, h4, hc, hC, ho, big,
    ⟨T1.1 w2 w3, T1.2 w1 w3, T.2.1 w2 w3, T.2.2 w1 w3⟩, (P.1 trivial).1 w2 w3, P.2.1 w2 w3⟩

/-- The upper tail of `scales_edge` on the torus of side one, where the side condition of the lower
tail fails: both ratios at the upper edge, on the same kind of window. -/
example : ∃ lam e c C : ℝ, 0 < lam ∧ 0 < e ∧ 0 < c ∧ c < C ∧
    (Space.torus 1 one_pos).BothTail (invDisorder lam)
      (branchSet 1 lam (Set.Icc (edgeShift lam - 1 / 2) (edgeShift lam + e)))
      (fun _ r => Real.exp (C * edgeShift lam) < lam * r)
      (Real.exp (-Real.exp (c * edgeShift lam))) := by
  obtain ⟨d₁, u₀, c, C, B, l₀, hd, -, -, hc, hC, -, hl₀, H⟩ :=
    scales_edge lower_holds upper_stmt lastTest growTest
  obtain ⟨lam, e, h1, h2, h3, h4, h5, h6, -⟩ := scales_free_point u₀ l₀ d₁ hl₀ hd
  exact ⟨lam, e, c, C, h1, h4, hc, hC, (H d₁ le_rfl lam h1 h2 1 (.inl rfl) _ h3 h5 _ h6 _).2⟩

/-- `scales_second` at `U = 3/2`, `ε = 1/2`, on the window `[-3/2, 3/2]` of length three at the
lower edge: both ratios on a torus of odd side, and the first ratio on the plane. -/
example : ∃ (b b' lam : ℝ) (l : ℕ) (hl : 0 < l), 0 < b ∧ b < b' ∧ 0 < lam ∧ Odd l ∧
    volume (Set.Icc (-(3 / 2) : ℝ) (3 / 2)) = 3 ∧
    let J := branchSet (-1) lam (Set.Icc (-(3 / 2)) (3 / 2))
    let F : ℝ → ℕ → Prop := fun _ r => ¬(b ≤ lam * r ∧ lam * r ≤ b')
    (Space.torus l hl).IntensityTail (invDisorder lam) J F (1 / 2) ∧
      (Space.torus l hl).CondTail (invDisorder lam) J F (1 / 2) ∧
      Space.plane.IntensityTail (invDisorder lam) J F (1 / 2) := by
  obtain ⟨b, b', hb, hb', lam, hl, S, H⟩ := scales_second lastTest growTest (3 / 2) (1 / 2)
    (by norm_num) (by norm_num)
  obtain ⟨l, ho, hs⟩ := scales_odd_side hl S
  have h3 : volume (Set.Icc (-(3 / 2) : ℝ) (3 / 2)) = 3 := by
    rw [Real.volume_Icc, ← ENNReal.ofReal_ofNat 3]; norm_num
  obtain ⟨w1, w2, w3⟩ := scales_window hl
    (Set.ordConnected_Icc (a := (-(3 / 2) : ℝ)) (b := 3 / 2)) (by rw [h3]; norm_num)
  have K := H lam hl le_rfl (-1) (.inr rfl) (Set.Icc (-(3 / 2)) (3 / 2)) subset_rfl
  have T := K (.torus l ho.pos) ((div_le_iff₀ hl).2 hs)
  exact ⟨b, b', lam, l, ho.pos, hb, hb', hl, ho, h3, T.1 w2 w3, T.2 w1 w3,
    (K .plane trivial).1 w2 w3⟩

/-- `scales_localized` with both free edges `±4` in the interior of the set of energies. -/
example : ∃ d lam : ℝ, 0 < lam ∧ {E : ℝ | 4 - d ≤ |E|} ∈ nhds 4 ∧
    {E : ℝ | 4 - d ≤ |E|} ∈ nhds (-4) ∧ PlaneLocalized (invDisorder lam) {E | 4 - d ≤ |E|} := by
  obtain ⟨d, lam, hd, -, hl, H⟩ := scales_localized upper_stmt lastTest growTest
  have near : ∀ x : ℝ, |x| = 4 → {E : ℝ | 4 - d ≤ |E|} ∈ nhds x := fun x hx =>
    (continuous_abs.tendsto x).eventually (Ici_mem_nhds (by rw [hx]; linarith))
  exact ⟨d, lam, hl, near 4 (by norm_num), near (-4) (by norm_num), H lam hl le_rfl⟩

/-- `scales_of`: the four premises hold together. -/
example : ScalesTarget := scales_of lower_holds upper_stmt lastTest growTest

end AndersonEdge.Inst
