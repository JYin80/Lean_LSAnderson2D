module

public import AndersonEdge.Radius.Main

/-!
# Instances of the small radii in Theorem 34 and Corollary 35

(74.3) [up:radius] and (74.4) [flow:radius], and the two main statements, at concrete points: the
lower edge, odd sides, a half-open window that crosses `-4`, `δ = λ²/2`, and `s` at or above the
thresholds that the statements provide. The first bound of (68.8) [disp:lower:7] is a premise
wherever it occurs.
-/

@[expose] public section

-- every declaration of this file is a private helper of the examples
set_option linter.privateModule false

open MeasureTheory Filter
open scoped ENNReal

noncomputable section

namespace AndersonEdge.Radius.Inst

/-- The lower edge is an edge sign. -/
private theorem main_lower : IsEdgeSign (-1) := Or.inr rfl

/-- An odd side above any bound. -/
private theorem main_odd_side (r : ℝ) : ∃ n : ℕ, 0 < n ∧ Odd n ∧ r ≤ n := by
  refine ⟨2 * ⌈r⌉₊ + 1, by omega, ⟨_, rfl⟩, ?_⟩
  have h1 := Nat.le_ceil r
  have h2 : (0 : ℝ) ≤ ⌈r⌉₊ := Nat.cast_nonneg _
  push_cast
  linarith

/-- The half-open window lies in `[-1, 1]`, is an interval of length two, and is Borel. -/
private theorem main_J_facts : Set.Ico (-1 : ℝ) 1 ⊆ Set.Icc (-1) 1 ∧
    (Set.Ico (-1 : ℝ) 1).OrdConnected ∧ 0 < volume (Set.Ico (-1 : ℝ) 1) ∧
    (volume (Set.Ico (-1 : ℝ) 1)).toReal = 2 ∧ MeasurableSet (Set.Ico (-1 : ℝ) 1) := by
  refine ⟨Set.Ico_subset_Icc_self, Set.ordConnected_Ico, ?_, ?_, measurableSet_Ico⟩ <;>
    rw [Real.volume_Ico] <;> norm_num

/-- A disorder with `c_λ = s + 1/2`. -/
private theorem main_exists_lam (s : ℝ) (hs : 0 < s) : ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧
    edgeShift lam = s + 1 / 2 := by
  have hπ := Real.pi_pos
  refine ⟨Real.exp (-(2 * Real.pi * (s + 1 / 2))), Real.exp_pos _, ?_, ?_⟩
  · rw [Real.exp_lt_one_iff]
    have : 0 < 2 * Real.pi * (s + 1 / 2) := by positivity
    linarith
  · rw [edgeShift, invDisorder, Real.log_inv, Real.log_pow, Real.log_exp]
    push_cast
    field_simp
    norm_num

/-- `δ = λ²/2`, so that `s = c_λ - 1/2` is the given number, and an odd torus with `l ≥ λ⁻³`. -/
private theorem main_exists_point (s : ℝ) (hs : 0 < s) : ∃ (lam δ : ℝ) (l : ℕ), 0 < lam ∧
    lam < 1 ∧ 0 < δ ∧ edgeShift lam - δ / lam ^ 2 = s ∧ 0 < l ∧ Odd l ∧
    lam ^ (-3 : ℤ) ≤ (l : ℝ) := by
  obtain ⟨lam, h1, h2, h3⟩ := main_exists_lam s hs
  obtain ⟨l, a1, a2, a3⟩ := main_odd_side (lam ^ (-3 : ℤ))
  refine ⟨lam, lam ^ 2 / 2, l, h1, h2, by positivity, ?_, a1, a2, a3⟩
  rw [h3]
  field_simp
  ring

/-- `C γ^{1/4}` tends to zero as `s → ∞`. -/
private theorem main_gamma (C : ℝ) :
    Tendsto (fun s : ℝ => C * widthGamma s ^ (1 / 4 : ℝ)) atTop (nhds 0) := by
  have h1 : Tendsto widthGamma atTop (nhds 0) := by
    have h3 := (tendsto_inv_atTop_zero (𝕜 := ℝ)).add
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    rw [add_zero] at h3
    refine h3.congr fun s => ?_
    rw [widthGamma, add_div, one_div, id]
  have h2 := (h1.rpow_const (Or.inr (show (0 : ℝ) ≤ 1 / 4 by norm_num))).const_mul C
  rwa [Real.zero_rpow (by norm_num), mul_zero] at h2

/-- `γ > 0` for `s > 1`. -/
private theorem main_gamma_pos {s : ℝ} (hs : 1 < s) : 0 < widthGamma s := by
  have := Real.log_pos hs
  unfold widthGamma
  positivity

/-- The bound (5.10) [pt:smallcores] on the window of Theorem 34 [up:thm] at `B = 1`, `R = 2`, on an
odd torus. -/
example : ∃ (C lam δ : ℝ) (l : ℕ) (hl : 0 < l), 0 < C ∧ 0 < lam ∧ 0 < δ ∧ Odd l ∧
    (Space.torus l hl).intensity (invDisorder lam) (freeWindow (-1) lam δ (Set.Ico (-1) 1))
        (Space.ind fun _ r => r ≤ (2 : ℝ)) ≤
      ENNReal.ofReal (lam ^ 2 * (C * (edgeShift lam - δ / lam ^ 2 + 1) ^ 2 * (lam * 2) ^ 2)) *
        volume (Set.Ico (-1 : ℝ) 1) := by
  obtain ⟨r₀, C, -, hC, H⟩ := window_small_cores
  obtain ⟨s₀, h0, H1⟩ := radius_scales (c := 0) (lam₀ := 1 / 4) (u₀ := 0) (d₀ := 1) (r₀ := r₀)
    (B := 1) (by norm_num) (by norm_num) one_pos
  obtain ⟨lam, δ, l, b1, -, b3, b4, b5, b6, b7⟩ := main_exists_point s₀ (by linarith)
  obtain ⟨h1, h2, -⟩ := H1 lam δ b1 b3.le b4.ge
  exact ⟨C, lam, δ, l, b5, hC, b1, b3, b6, H lam δ 1 b1 h1 one_pos (by linarith) (-1) main_lower _
    main_J_facts.1 main_J_facts.2.2.2.2 (Space.torus l b5) (h2.trans b7) 2 one_le_two⟩

/-- (74.3) [up:radius] at one window in its three ranges: `R = 1`, `R = 1/λ`, `R = √s/λ`; on an odd
torus and on the plane. The hypothesis is the first bound of (68.8) [disp:lower:7]. -/
example (h : SmallRadiusBound) : ∃ (CJ lam δ s : ℝ) (l : ℕ) (hl : 0 < l), 0 < lam ∧ 0 < δ ∧
    1 < s ∧ s = edgeShift lam - δ / lam ^ 2 ∧ Odd l ∧
    ∀ R ∈ ({1, 1 / lam, Real.sqrt s / lam} : Set ℝ),
      ∀ X ∈ ({Space.plane, Space.torus l hl} : Set Space),
        X.intensity (invDisorder lam) (freeWindow (-1) lam δ (Set.Ico (-1) 1))
            (Space.ind fun _ r => r ≤ R) ≤
          ENNReal.ofReal (CJ * lam ^ 2 * (lam * R / Real.sqrt s) ^ (2 / 3 : ℝ)) := by
  obtain ⟨CJ, s₀, -, h0, H⟩ := coreRadius_of_smallRadius h _ main_J_facts.2.1
    (Metric.isBounded_Ico (-1) 1) main_J_facts.2.2.1
  obtain ⟨lam, δ, l, b1, b2, b3, b4, b5, b6, b7⟩ := main_exists_point s₀ (by linarith)
  refine ⟨CJ, lam, δ, s₀, l, b5, b1, b3, h0, b4.symm, b6, fun R hR X hX => ?_⟩
  have hR1 : 1 ≤ R := by
    rcases hR with rfl | rfl | rfl
    · exact le_rfl
    · exact (one_le_div b1).2 b2.le
    · exact (one_le_div b1).2 (b2.le.trans (Real.one_le_sqrt.2 h0.le))
  have := H lam δ b1 b2 b3.le b4.ge (-1) main_lower R hR1 X (by
    rcases hX with rfl | rfl
    · exact trivial
    · exact b7)
  rwa [b4] at this

/-- (74.4) [flow:radius] at `J = [0, C_B γ^{1/4}]`, with equality in the condition on `w`, at
`R = 0` and at the largest `R`. The hypothesis is the first bound of (68.8) [disp:lower:7]. -/
example (h : SmallRadiusBound) : ∃ (CB κ lam δ s γ w : ℝ) (l : ℕ) (hl : 0 < l), 0 < κ ∧
    0 < lam ∧ 0 < δ ∧ 1 < s ∧ s = edgeShift lam - δ / lam ^ 2 ∧ γ = widthGamma s ∧
    w = CB * γ ^ (1 / 4 : ℝ) ∧ 0 < w ∧ Odd l ∧
    ∀ R ∈ ({0, κ * (Real.sqrt s / lam) * (w / γ) ^ (1 / 6 : ℝ)} : Set ℝ),
      (Space.torus l hl).intensity (invDisorder lam) (freeWindow (-1) lam δ (Set.Icc 0 w))
          (Space.ind fun _ r => r ≤ R) ≤
        ENNReal.ofReal (1 / 1000 * lam ^ 2) * volume (Set.Icc 0 w) := by
  obtain ⟨CB, hCB, H⟩ := widthRadius_of_smallRadius h 1 one_pos
  obtain ⟨κ, s₀, hκ, h0, H⟩ := H (1 / 1000) (by norm_num)
  obtain ⟨s₁, h1⟩ := eventually_atTop.1 ((main_gamma CB).eventually (ge_mem_nhds one_pos))
  obtain ⟨s, hs⟩ : ∃ s, s = max s₀ s₁ := ⟨_, rfl⟩
  have hs0 : s₀ ≤ s := hs ▸ le_max_left _ _
  have hs1 : 1 < s := h0.trans_le hs0
  have hw1 := h1 s (hs ▸ le_max_right _ _)
  obtain ⟨lam, δ, l, b1, b2, b3, b4, b5, b6, b7⟩ := main_exists_point s (by linarith)
  have hg0 := main_gamma_pos hs1
  obtain ⟨w, hwd⟩ : ∃ w, w = CB * widthGamma s ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  have hw0 : 0 < w := by
    rw [hwd]
    positivity
  have hv : (volume (Set.Icc 0 w)).toReal = w := by
    rw [Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hw0.le]
  refine ⟨CB, κ, lam, δ, s, widthGamma s, w, l, b5, hκ, b1, b3, hs1, b4.symm, rfl, hwd, hw0, b6,
    fun R hR => ?_⟩
  refine H lam δ b1 b2 b3.le (hs0.trans b4.ge) (-1) main_lower _
    (Set.Icc_subset_Icc (by norm_num) (hwd.trans_le hw1)) Set.ordConnected_Icc
    (by rw [Real.volume_Icc, sub_zero]; exact ENNReal.ofReal_pos.2 hw0)
    (by rw [b4, hv]; exact hwd.ge) (Space.torus l b5) b7 R ?_ ?_
  · rcases hR with rfl | rfl <;> positivity
  · rw [b4, hv]
    rcases hR with rfl | rfl
    · positivity
    · exact le_rfl

/-- Theorem 33 [pow:main] with Corollary 35 [flow:main] at `B = 1`, `ε = 1/1000` and `[-1, 1)`: the
limit of the count and the bound at the largest radius, on one odd torus. The hypothesis is the
first bound of (68.8) [disp:lower:7]. -/
example (h : SmallRadiusBound) : ∃ (κ lam δ s : ℝ) (l : ℕ) (hl : 0 < l), 0 < κ ∧ 0 < lam ∧ 0 < δ ∧
    1 < s ∧ s = edgeShift lam - δ / lam ^ 2 ∧ Odd l ∧
    |((Space.torus l hl).total (invDisorder lam) (freeWindow (-1) lam δ (Set.Ico (-1) 1))
      fun _ => 1).toReal / (lam ^ 2 * 2) - 1 / (4 * Real.pi)| ≤ 1 / 1000 ∧
    (Space.torus l hl).intensity (invDisorder lam) (freeWindow (-1) lam δ (Set.Ico (-1) 1))
        (Space.ind fun _ r => r ≤ κ * (Real.sqrt s / lam) * (2 / widthGamma s) ^ (1 / 6 : ℝ)) ≤
      ENNReal.ofReal (1 / 1000 * lam ^ 2) * volume (Set.Ico (-1 : ℝ) 1) := by
  obtain ⟨CB, -, -, H⟩ := widthTarget_holds h 1 one_pos
  obtain ⟨K, κ, s₀, hκ, h0, H⟩ := H (1 / 1000) (by norm_num)
  obtain ⟨s₁, h1⟩ := eventually_atTop.1 ((main_gamma CB).eventually (ge_mem_nhds two_pos))
  obtain ⟨s₂, h2⟩ := eventually_atTop.1 ((main_gamma K).eventually (ge_mem_nhds two_pos))
  obtain ⟨s, hs⟩ : ∃ s, s = max s₀ (max s₁ s₂) := ⟨_, rfl⟩
  have hs0 : s₀ ≤ s := hs ▸ le_max_left _ _
  have hs1 : 1 < s := h0.trans_le hs0
  have hw1 := h1 s (hs ▸ (le_max_left _ _).trans (le_max_right _ _))
  have hw2 := h2 s (hs ▸ (le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨lam, δ, l, b1, b2, b3, b4, b5, b6, b7⟩ := main_exists_point s (by linarith)
  have hg0 := main_gamma_pos hs1
  have key := (H lam δ b1 b2 b3.le (hs0.trans b4.ge) (-1) main_lower _ main_J_facts.1
    main_J_facts.2.1 main_J_facts.2.2.1 (by rwa [b4, main_J_facts.2.2.2.1])).1 (Space.torus l b5) b7
  rw [b4, main_J_facts.2.2.2.1] at key
  exact ⟨κ, lam, δ, s, l, b5, hκ, b1, b3, hs1, b4.symm, b6, key.1 hw2,
    key.2 _ (by positivity) le_rfl⟩

/-- Theorem 34 [up:thm] for `[-1, 1)` with `ε = 1/1000`: the limit of the count on an odd torus and
on the plane, and the bound at `R = 2` on both, at one coupling. The hypothesis is the first bound
of (68.8) [disp:lower:7]. -/
example (h : SmallRadiusBound) : ∃ (CJ lam δ s : ℝ) (l : ℕ) (hl : 0 < l) (_ : NeZero l), 0 < CJ ∧
    0 < lam ∧ 0 < δ ∧ 1 < s ∧ s = edgeShift lam - δ / lam ^ 2 ∧ Odd l ∧
    ∫⁻ ω, ENNReal.ofReal ((normCount l lam 1 (freeWindow (-1) lam δ (Set.Ico (-1) 1)) ω -
      2 / (4 * Real.pi)) ^ 2) ∂noiseLaw l ≤ ENNReal.ofReal (1 / 1000) ∧
    |(Space.plane.total (invDisorder lam) (freeWindow (-1) lam δ (Set.Ico (-1) 1))
      fun _ => 1).toReal / lam ^ 2 - 2 / (4 * Real.pi)| ≤ 1 / 1000 ∧
    ∀ X ∈ ({Space.plane, Space.torus l hl} : Set Space),
      X.intensity (invDisorder lam) (freeWindow (-1) lam δ (Set.Ico (-1) 1))
          (Space.ind fun _ r => r ≤ (2 : ℝ)) ≤
        ENNReal.ofReal (CJ * lam ^ 2 * (lam * 2 / Real.sqrt s) ^ (2 / 3 : ℝ)) := by
  obtain ⟨H1, CJ, s₁, hC, h1, H2⟩ := coreTarget_holds h _ main_J_facts.2.1
    (Metric.isBounded_Ico (-1) 1) main_J_facts.2.2.1
  obtain ⟨s₀, H1⟩ := H1 (1 / 1000) (by norm_num)
  obtain ⟨s, hs⟩ : ∃ s, s = max s₀ s₁ := ⟨_, rfl⟩
  have hs0 : s₀ ≤ s := hs ▸ le_max_left _ _
  have hs1 : s₁ ≤ s := hs ▸ le_max_right _ _
  obtain ⟨lam, δ, l, b1, b2, b3, b4, b5, b6, b7⟩ := main_exists_point s (by linarith)
  have i : NeZero l := ⟨b5.ne'⟩
  have key := H1 lam δ b1 b2 b3.le (hs0.trans b4.ge) (-1) main_lower
  rw [main_J_facts.2.2.2.1] at key
  refine ⟨CJ, lam, δ, s, l, b5, i, hC, b1, b3, h1.trans_le hs1, b4.symm, b6, key.1 l b7, key.2,
    fun X hX => ?_⟩
  have := H2 lam δ b1 b2 b3.le (hs1.trans b4.ge) (-1) main_lower 2 one_le_two X (by
    rcases hX with rfl | rfl
    · exact trivial
    · exact b7)
  rwa [b4] at this

end AndersonEdge.Radius.Inst
