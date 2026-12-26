module

public import AndersonEdge.Public.Sample
public import AndersonEdge.Assembly.MarkedDecay
public import AndersonEdge.Final.Grow
public import AndersonEdge.Final.Last

/-!
# Nondegenerate instances of the windows of the public statements

Instances for the windows of §70 [conditional] behind Theorem 1 [th:scales] (i), (ii) and
Theorem 2 [th:law]. The inputs for all centers are taken at `u = 0` and on the logarithmic strip
at `u = 0`, on a torus with an odd number of sites on the side. The interval `[-1/2, 1/2]` is used
at the lower edge for Theorem 2 [th:law] and for Theorem 1 [th:scales] (ii). For Theorem 1
[th:scales] (i) the interval is taken at `u = c_λ`, so that the free edge `|E| = 4` lies inside it.
Proposition 15 [pr:lower] stays a hypothesis.
-/

@[expose] public section

-- the file has examples only
set_option linter.privateModule false

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge.Inst

/-- An odd number of sites with scaled side at least `x`. -/
private theorem sample_odd_side {h : ℝ} (hh : 0 < h) (x : ℝ) :
    ∃ l : ℕ, Odd l ∧ x ≤ l * h := by
  refine ⟨2 * ⌈|x| / h⌉₊ + 1, ⟨_, rfl⟩, ?_⟩
  have h1 := Nat.le_ceil (|x| / h)
  rw [div_le_iff₀ hh] at h1
  push_cast
  nlinarith [le_abs_self x, abs_nonneg x, Nat.cast_nonneg (α := ℝ) ⌈|x| / h⌉₊]

/-! ### The inputs at the two periods -/

/-- All centers, at `u = 0`, `h = h₀`, the lower edge, an odd side, `β = 1/160`, `D = 10`:
Proposition 15 [pr:lower] is the only hypothesis. -/
example (hLo : LowerStmt) : ∃ (h₀ d₀ : ℝ) (l : ℕ) (_ : NeZero l), 0 < h₀ ∧ h₀ ≤ 1 / 20 ∧
    0 < d₀ ∧ SampleRange h₀ d₀ h₀ 0 ∧ Odd l ∧
    SampleInputs (1 / 160) 10 (1 / 160 / 100) (-1) h₀ 0 l := by
  obtain ⟨h₀, d₀, h1, h2, h3, H⟩ := sample_full hLo upper_stmt lastTest growTest
  obtain ⟨C₀, -, S⟩ := H (1 / 160) 10 (1 / 160 / 100) (by norm_num) (by norm_num) (by norm_num)
  have h4 : 0 ≤ edgeShift h₀ := by
    have hM : 1 ≤ invDisorder h₀ := by
      unfold invDisorder
      exact one_le_inv_iff₀.2 ⟨by positivity, by nlinarith⟩
    exact mul_nonneg (by positivity) (Real.log_nonneg hM)
  have hr : SampleRange h₀ d₀ h₀ 0 :=
    ⟨h1, le_rfl, by nlinarith [mul_nonneg (sq_nonneg h₀) h4], by simpa using h3.le⟩
  obtain ⟨l, ho, hs⟩ := sample_odd_side h1 (Real.exp (C₀ * (1 + |(0 : ℝ)|)))
  have : NeZero l := ⟨by rintro rfl; simp at ho⟩
  exact ⟨h₀, d₀, l, this, h1, h2, h3, hr, ho, S h₀ 0 hr (-1) (Or.inr rfl) l hs⟩

/-- The logarithmic strip, at `u = 0`, the lower edge, an odd side, `β = 1/160`, `D = 10`. -/
example : ∃ (b h : ℝ) (l : ℕ) (_ : NeZero l), 0 < b ∧ 0 < h ∧ h ≤ 1 / 20 ∧
    |(0 : ℝ)| + 3 ≤ b * Real.log (1 / h) ∧ Odd l ∧
    SampleInputs (1 / 160) 10 (1 / 160 / 100) (-1) h 0 l := by
  obtain ⟨b, hb, H⟩ := sample_strip lastTest growTest
  obtain ⟨C₀, -, S⟩ := H (1 / 160) 10 (1 / 160 / 100) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨h, hh⟩ : ∃ h, h = min (1 / 20) (Real.exp (-(3 / b))) := ⟨_, rfl⟩
  have h0 : 0 < h := by rw [hh]; exact lt_min (by norm_num) (Real.exp_pos _)
  have h20 : h ≤ 1 / 20 := hh ▸ min_le_left _ _
  have hm : |(0 : ℝ)| + 3 ≤ b * Real.log (1 / h) := by
    have h1 := Real.log_le_log h0 (hh.le.trans (min_le_right _ _))
    rw [Real.log_exp] at h1
    have h2 : 3 / b ≤ Real.log (1 / h) := by
      rw [one_div, Real.log_inv]
      linarith
    rw [abs_zero, zero_add]
    calc (3 : ℝ) = b * (3 / b) := by field_simp
      _ ≤ _ := by gcongr
  obtain ⟨l, ho, hs⟩ := sample_odd_side h0 (Real.exp (C₀ * (1 + |(0 : ℝ)|)))
  have : NeZero l := ⟨by rintro rfl; simp at ho⟩
  exact ⟨b, h, l, this, hb, h0, h20, hm, ho, S h 0 ⟨h0, h20, hm⟩ (-1) (Or.inr rfl) l hs⟩

/-! ### The windows -/

/-- `I = [-1/2, 1/2]` at the lower edge for Theorem 2 [th:law], on a torus of odd side. -/
example : ∃ (lam u w : ℝ) (l : ℕ) (_ : NeZero l), 0 < lam ∧ Odd l ∧
    SampleWindow (1 / 160) 10 (-1) lam u w (Set.Icc (-(1 / 2)) (1 / 2)) l := by
  obtain ⟨b, hb, HS⟩ := sample_strip lastTest growTest
  obtain ⟨b₀, L₀, hb₀, -, H⟩ := window_log hb HS (β := 1 / 160) (D := 10) (by norm_num)
    (by norm_num)
  obtain ⟨L, hL⟩ : ∃ L, L = max L₀ (Real.exp (1 / (2 * b₀))) := ⟨_, rfl⟩
  have L0 : 0 < L := by rw [hL]; positivity
  have hl : NeZero (2 * ⌈L ^ 2⌉₊ + 1) := ⟨by omega⟩
  have hm : L ≤ min (L⁻¹)⁻¹ ((2 * ⌈L ^ 2⌉₊ + 1 : ℕ) * L⁻¹) := by
    refine le_min (by rw [inv_inv]) ?_
    rw [← div_eq_mul_inv, le_div_iff₀ L0]
    have := Nat.le_ceil (L ^ 2)
    push_cast
    nlinarith [sq_nonneg L]
  have hlog : 1 / 2 ≤ b₀ * Real.log (min (L⁻¹)⁻¹ ((2 * ⌈L ^ 2⌉₊ + 1 : ℕ) * L⁻¹)) := by
    have h1 : 1 / (2 * b₀) ≤ Real.log (min (L⁻¹)⁻¹ ((2 * ⌈L ^ 2⌉₊ + 1 : ℕ) * L⁻¹)) := by
      rw [Real.le_log_iff_exp_le (L0.trans_le hm)]
      exact ((le_max_right _ _).trans hL.ge).trans hm
    calc (1 / 2 : ℝ) = b₀ * (1 / (2 * b₀)) := by field_simp
      _ ≤ _ := by gcongr
  obtain ⟨u, w, W⟩ := H L⁻¹ (by positivity) (-1) (.inr rfl) (2 * ⌈L ^ 2⌉₊ + 1)
    (((le_max_left _ _).trans hL.ge).trans hm) (Set.Icc (-(1 / 2)) (1 / 2)) Set.ordConnected_Icc
    (by rw [Real.volume_Icc]; norm_num) (by rw [Real.volume_Icc]; norm_num)
    (Set.Icc_subset_Icc (neg_le_neg hlog) hlog)
  exact ⟨L⁻¹, u, w, _, hl, by positivity, ⟨_, rfl⟩, W⟩

/-- `I = [-1/2, 1/2] ⊆ [-1, 1]` at the lower edge for Theorem 1 [th:scales] (ii), on a torus of
odd side. -/
example : ∃ (lam u w : ℝ) (l : ℕ) (_ : NeZero l), 0 < lam ∧ Odd l ∧
    SampleWindow (1 / 160) 10 (-1) lam u w (Set.Icc (-(1 / 2)) (1 / 2)) l := by
  obtain ⟨b, hb, HS⟩ := sample_strip lastTest growTest
  obtain ⟨lam, S, hl, H⟩ := window_bounded hb HS (β := 1 / 160) (D := 10) (by norm_num)
    (by norm_num) 1
  obtain ⟨l, ho, hs⟩ := sample_odd_side hl S
  have hN : NeZero l := ⟨by rintro rfl; simp at ho⟩
  obtain ⟨u, w, W⟩ := H lam hl le_rfl (-1) (.inr rfl) l ((div_le_iff₀ hl).2 hs)
    (Set.Icc (-(1 / 2)) (1 / 2)) (Set.Icc_subset_Icc (by norm_num) (by norm_num))
    Set.ordConnected_Icc (by rw [Real.volume_Icc]; norm_num) (by rw [Real.volume_Icc]; norm_num)
  exact ⟨lam, u, w, l, hN, hl, ho, W⟩

/-- A strip across the free edge: `u = c_λ` is as large, and `λ` as small, as one asks, and
`I = [c_λ - 1/2, c_λ + e]` has the free edge `|E| = 4` inside. -/
private theorem sample_free_point (u₀ h₀ d : ℝ) (hh : 0 < h₀) (hd : 0 < d) :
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

/-- Theorem 1 [th:scales] (i) across the free edge: `u = c_λ ≥ 2`, `I = [u - 1/2, u + e]`, a torus
of odd side. Proposition 15 [pr:lower] is the only hypothesis. -/
example (hLo : LowerStmt) : ∃ (lam v w e : ℝ) (l : ℕ) (_ : NeZero l), 0 < lam ∧
    2 ≤ edgeShift lam ∧ 0 < e ∧ Odd l ∧ SampleWindow (1 / 160) 10 1
      lam v w (Set.Icc (edgeShift lam - 1 / 2) (edgeShift lam + e)) l := by
  obtain ⟨h₀, d₀, hh, -, hd, HS⟩ := sample_full hLo upper_stmt lastTest growTest
  obtain ⟨B, -, H⟩ := window_edge hd HS (β := 1 / 160) (D := 10) (by norm_num) (by norm_num)
  obtain ⟨lam, e, h1, h2, h3, h4, h5, h6⟩ := sample_free_point 2 h₀ d₀ hh hd
  obtain ⟨l, ho, hs⟩ := sample_odd_side h1 (Real.exp (B * (1 + edgeShift lam)))
  have hN : NeZero l := ⟨by rintro rfl; simp at ho⟩
  obtain ⟨v, w, W⟩ := H lam h1 h2 1 (.inl rfl) (edgeShift lam) h3 _ h5 Set.ordConnected_Icc h6
    l ((div_le_iff₀ h1).2 hs)
  exact ⟨lam, v, w, e, l, hN, h1, h3, h4, ho, W⟩

/-! ### The premises of the conditional law -/

/-- The premises inside `CondLaw` hold together at `L₀ = 50`, `b₀ = 1/2`: `λ = 1/100`, the lower
edge, `l = 10001`, `I = [-1/2, 1/2]` and `φ(x) = max (-1) (min x 1)`. -/
example : ∃ (lam : ℝ) (l : ℕ) (_ : NeZero l) (φ : ℝ → ℝ), 0 < lam ∧ IsEdgeSign (-1) ∧ Odd l ∧
    (50 : ℝ) ≤ min lam⁻¹ (l * lam) ∧ (Set.Icc (-(1 / 2) : ℝ) (1 / 2)).OrdConnected ∧
    0 < volume (Set.Icc (-(1 / 2) : ℝ) (1 / 2)) ∧
    volume (Set.Icc (-(1 / 2) : ℝ) (1 / 2)) ≤ 2 ∧
    Set.Icc (-(1 / 2) : ℝ) (1 / 2) ⊆ Set.Icc (-(1 / 2 * Real.log (min lam⁻¹ (l * lam))))
      (1 / 2 * Real.log (min lam⁻¹ (l * lam))) ∧
    (∀ x, |φ x| ≤ 1) ∧ LipschitzWith 1 φ ∧ φ (1 / 2) = 1 / 2 := by
  have hL : min (1 / 100 : ℝ)⁻¹ ((10001 : ℕ) * (1 / 100)) = 100 := by norm_num
  have hlog : (1 : ℝ) ≤ Real.log 100 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  refine ⟨1 / 100, 10001, ⟨by norm_num⟩, fun x => max (-1) (min x 1), by norm_num, Or.inr rfl,
    ⟨5000, by norm_num⟩, by rw [hL]; norm_num, Set.ordConnected_Icc,
    by rw [Real.volume_Icc]; norm_num, by rw [Real.volume_Icc]; norm_num, ?_, fun x => ?_,
    (LipschitzWith.id.min_const 1).const_max (-1), by norm_num⟩
  · rw [hL]
    exact Set.Icc_subset_Icc (by linarith) (by linarith)
  · exact abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

end AndersonEdge.Inst
