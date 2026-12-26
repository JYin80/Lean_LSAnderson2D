module

public import AndersonEdge.Public.Fraction
public import AndersonEdge.Assembly.Main
public import AndersonEdge.Assembly.MarkedDecay
public import AndersonEdge.Final.Grow
public import AndersonEdge.Final.Last
public import AndersonEdge.Join.Main

/-!
# Nondegenerate instances of the second ratio of Theorem 1

Instances for the second ratio of (2.5) [eq:counts] in Theorem 1 [th:scales] (i) and (ii),
§70.5 [ss:conditional:5]. The empty upper event is taken on the torus of side two. The transition
window `[-3/2, 3/2]`, of length three, is taken at the lower edge on a torus with an odd number of
sites on the side. The inner window is taken at `u = c_λ`, so that the free edge `|E| = 4` lies
inside it, for the event `e^{C u} < λ r` of the upper tail, whose intensity tail holds on the same
torus.
-/

@[expose] public section

-- the file has examples only
set_option linter.privateModule false

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge.Inst

/-- An odd number of sites with scaled side at least `x`. -/
private theorem frac_odd_side {h : ℝ} (hh : 0 < h) (x : ℝ) : ∃ l : ℕ, Odd l ∧ x ≤ l * h := by
  refine ⟨2 * ⌈|x| / h⌉₊ + 1, ⟨_, rfl⟩, ?_⟩
  have h1 := Nat.le_ceil (|x| / h)
  rw [div_le_iff₀ hh] at h1
  push_cast
  nlinarith [le_abs_self x, abs_nonneg x, Nat.cast_nonneg (α := ℝ) ⌈|x| / h⌉₊]

/-- A strip across the free edge: `u = c_λ` is as large, and `λ` as small, as one asks, and
`I = [c_λ - 1/2, c_λ + e]` has the free edge `|E| = 4` inside. -/
private theorem frac_free_point (u₀ h₀ d : ℝ) (hh : 0 < h₀) (hd : 0 < d) :
    ∃ lam e : ℝ, 0 < lam ∧ lam ≤ h₀ ∧ u₀ ≤ edgeShift lam ∧ 0 < e ∧
      Set.Icc (edgeShift lam - 1 / 2) (edgeShift lam + e) ⊆
        Set.Icc (edgeShift lam - 1) (edgeShift lam + 1) ∩
          Set.Iic (edgeShift lam + invDisorder lam * d) ∧
      0 < volume (Set.Icc (edgeShift lam - 1 / 2) (edgeShift lam + e)) := by
  obtain ⟨lam, ⟨h1, h2⟩, h3⟩ := ((edgeShift_tendsto.eventually_ge_atTop u₀).and
    (Ioo_mem_nhdsGT hh)).exists.imp fun lam h => (⟨h.2, h.1⟩ : lam ∈ Set.Ioo 0 h₀ ∧ _)
  have hM : 0 < invDisorder lam := by unfold invDisorder; positivity
  have p : 0 < invDisorder lam * d := by positivity
  refine ⟨lam, min 1 (invDisorder lam * d), h1, h2.le, h3, by positivity,
    fun v hv => ⟨⟨by linarith [hv.1], ?_⟩, ?_⟩, ?_⟩
  · linarith [hv.2, min_le_left 1 (invDisorder lam * d)]
  · exact hv.2.trans (by gcongr; exact min_le_right _ _)
  · rw [Real.volume_Icc, ENNReal.ofReal_pos]
    have : 0 < min 1 (invDisorder lam * d) := by positivity
    linarith

/-- `condTail_short` on the torus of side two at `λ = 1/10`, `M = 100`, with energies below the free
edge: no state has a scaled radius above one, so the bound is `0`. -/
example : (Space.torus 2 (by norm_num)).CondTail 100 (Set.Icc 3.99 4)
    (fun _ r => 1 < 1 / 10 * (r : ℝ)) 0 :=
  condTail_short (by norm_num) (by norm_num) measurableSet_Icc
    (by rw [Real.volume_Icc]; norm_num) (by norm_num) (by norm_num) 0

/-- `cond_second` at `U = 3/2`, `ε = 1/2`, on the window `[-3/2, 3/2]` of length three at the lower
edge, on a torus of odd side. -/
example : ∃ (b b' lam : ℝ) (l : ℕ) (hl : 0 < l), 0 < b ∧ b < b' ∧ 0 < lam ∧ Odd l ∧
    volume (Set.Icc (-(3 / 2) : ℝ) (3 / 2)) = 3 ∧
    (Space.torus l hl).CondTail (invDisorder lam)
      (branchSet (-1) lam (Set.Icc (-(3 / 2)) (3 / 2))) (fun _ r => ¬(b ≤ lam * r ∧ lam * r ≤ b'))
        (1 / 2) := by
  obtain ⟨b, b', hb, hb', lam, hl, S, H⟩ := cond_second lastTest growTest (3 / 2) (1 / 2)
    (by norm_num) (by norm_num)
  obtain ⟨l, ho, hs⟩ := frac_odd_side hl S
  have l0 : 0 < l := ho.pos
  have h3 : volume (Set.Icc (-(3 / 2) : ℝ) (3 / 2)) = 3 := by
    rw [Real.volume_Icc, ← ENNReal.ofReal_ofNat 3]; norm_num
  have hv : 0 < volume (branchSet (-1) lam (Set.Icc (-(3 / 2)) (3 / 2))) := by
    rw [volume_branchSet (.inr rfl) hl, h3]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by positivity)).ne' (by norm_num)
  exact ⟨b, b', lam, l, l0, hb, hb', hl, ho, h3,
    H lam hl le_rfl (-1) (.inr rfl) (Set.Icc (-(3 / 2)) (3 / 2)) subset_rfl (.torus l l0)
      ((div_le_iff₀ hl).2 hs)
      ((ordConnected_branchSet_iff (.inr rfl) hl _).2 Set.ordConnected_Icc) hv⟩

/-- `cond_edge` at `u = c_λ ≥ 2`, `I = [u - 1/2, u + e]` across the free edge, `c = 1`, for the
event `e^{C u} < λ r` on a torus of odd side on which such radii fit, `2 e^{C u} < λ l`. The
intensity tail `e^{-e^u}` of Theorem 1 [th:scales] (i) holds there, hence also `e^{-u}`, so both
antecedents and both conditional tails hold at this point. -/
example : ∃ (lam e C c' : ℝ) (l : ℕ) (_ : NeZero l), 0 < lam ∧ 2 ≤ edgeShift lam ∧ 0 < e ∧
    Odd l ∧ 0 < c' ∧ 2 * Real.exp (C * edgeShift lam) < lam * l ∧
    (Space.torus l (NeZero.pos l)).IntensityTail (invDisorder lam)
      (branchSet 1 lam (Set.Icc (edgeShift lam - 1 / 2) (edgeShift lam + e)))
      (fun _ r => Real.exp (C * edgeShift lam) < lam * r) (Real.exp (-1 * edgeShift lam)) ∧
    (Space.torus l (NeZero.pos l)).CondTail (invDisorder lam)
      (branchSet 1 lam (Set.Icc (edgeShift lam - 1 / 2) (edgeShift lam + e)))
      (fun _ r => Real.exp (C * edgeShift lam) < lam * r) (Real.exp (-c' * edgeShift lam)) ∧
    (Space.torus l (NeZero.pos l)).IntensityTail (invDisorder lam)
      (branchSet 1 lam (Set.Icc (edgeShift lam - 1 / 2) (edgeShift lam + e)))
      (fun _ r => Real.exp (C * edgeShift lam) < lam * r)
        (Real.exp (-Real.exp (1 * edgeShift lam))) ∧
    (Space.torus l (NeZero.pos l)).CondTail (invDisorder lam)
      (branchSet 1 lam (Set.Icc (edgeShift lam - 1 / 2) (edgeShift lam + e)))
      (fun _ r => Real.exp (C * edgeShift lam) < lam * r)
        (Real.exp (-Real.exp (c' * edgeShift lam))) := by
  obtain ⟨h₀, d₀, hh, -, hd, HS⟩ := sample_full lower_holds upper_stmt lastTest growTest
  obtain ⟨B, u₀, c', -, hu₀, hc', H⟩ := cond_edge hd HS one_pos
  obtain ⟨d₁, u₁, C, hd₁, -, -, -, HU⟩ := scales_upper (commonUpper_of upper_stmt growTest)
  obtain ⟨lam, e, h1, h2, h3, h4, h5, h6⟩ := frac_free_point (max u₀ u₁) h₀ d₀ hh hd
  obtain ⟨l, ho, hs⟩ := frac_odd_side h1
    (max (Real.exp (B * (1 + edgeShift lam))) (4 * Real.exp (C * edgeShift lam)))
  have hN : NeZero l := ⟨ho.pos.ne'⟩
  have hM : 0 < invDisorder lam := by unfold invDisorder; positivity
  have hJ : MeasurableSet
      (branchSet 1 lam (Set.Icc (edgeShift lam - 1 / 2) (edgeShift lam + e))) :=
    (measurableSet_branchSet_iff (.inl rfl) h1 _).2 measurableSet_Icc
  have big : 2 * Real.exp (C * edgeShift lam) < lam * l := by
    have := (le_max_right _ _).trans hs
    have := Real.exp_pos (C * edgeShift lam)
    linarith
  -- the intensity tails of the event
  have t2 := HU C 1 lam 1 (edgeShift lam) le_rfl le_rfl h1 (.inl rfl) ((le_max_right _ _).trans h3)
    (le_add_of_nonneg_right (mul_nonneg hM.le hd₁.le)) _ measurableSet_Icc h6
    (h5.trans Set.inter_subset_left) (Space.torus l (NeZero.pos l))
  have t1 := t2.mono (q' := Real.exp (-1 * edgeShift lam)) hM hJ
    (F' := fun _ r => Real.exp (C * edgeShift lam) < lam * r)
    (fun _ => MeasurableSet.const _) (fun _ _ _ h => h)
    (Real.exp_le_exp.2 (by linarith [Real.add_one_le_exp (1 * edgeShift lam)]))
  have k := H lam h1 h2 1 (.inl rfl) (edgeShift lam) ((le_max_left _ _).trans h3) _ h5
    Set.ordConnected_Icc h6 l ((div_le_iff₀ h1).2 ((le_max_left _ _).trans hs))
    (fun _ r => Real.exp (C * edgeShift lam) < lam * r)
  exact ⟨lam, e, C, c', l, hN, h1, hu₀.trans ((le_max_left _ _).trans h3), h4, ho, hc', big, t1,
    k.1 t1, t2, k.2 t2⟩

end AndersonEdge.Inst
