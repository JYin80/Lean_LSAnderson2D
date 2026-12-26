module

public import AndersonEdge.Tube.Main

/-!
# Instances for the windows between the two edges

(73.3) [tube:relative] and Theorem 31 [tube:thm] at a window of positive length strictly between
the edges, at the lower edge, on a torus and on the plane.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge.TubeInst

/-! ### The points -/

/-- A disorder with a prescribed value of the edge shift, Theorem 31 [tube:thm]. -/
private theorem main_lam_exists {c : ℝ} (hc : 0 < c) :
    ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧ edgeShift lam = c ∧ lam = Real.exp (-(2 * Real.pi * c)) := by
  refine ⟨Real.exp (-(2 * Real.pi * c)), Real.exp_pos _, ?_, ?_, rfl⟩
  · rw [Real.exp_lt_one_iff]; have := Real.pi_pos; nlinarith [mul_pos this hc]
  · rw [edgeShift, invDisorder, Real.log_inv, Real.log_pow, Real.log_exp]
    push_cast
    field_simp
    norm_num

/-- The range `1 ≤ b ≤ d_* √u / log² u` of (73.2) [tube:tail] contains `[1, 2]` for large `u`. -/
private theorem main_b_window {ds : ℝ} (hds : 0 < ds) (v : ℝ) : ∃ U : ℝ, v < U ∧ 3 ≤ U ∧
    ∀ u ≥ U, 2 ≤ ds * Real.sqrt u / Real.log u ^ 2 := by
  have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).def
    (show (0 : ℝ) < Real.sqrt (ds / 2) by positivity)
  obtain ⟨u₁, hu₁⟩ := Filter.eventually_atTop.1 h
  refine ⟨max (max u₁ 3) (v + 1), lt_of_lt_of_le (by linarith) (le_max_right _ _),
    (le_max_right _ _).trans (le_max_left _ _), fun u hu => ?_⟩
  have hu3 : 3 ≤ u := ((le_max_right _ _).trans (le_max_left _ _)).trans hu
  have h1 := hu₁ u (((le_max_left _ _).trans (le_max_left _ _)).trans hu)
  have hu0 : 0 < u := by linarith
  have hl : 0 < Real.log u := Real.log_pos (by linarith)
  rw [Real.norm_of_nonneg hl.le, Real.norm_of_nonneg (by positivity)] at h1
  rw [le_div_iff₀ (by positivity)]
  have h2 : Real.log u ^ 2 ≤ ds / 2 * Real.sqrt u := by
    calc _ ≤ (Real.sqrt (ds / 2) * u ^ (1 / 4 : ℝ)) ^ 2 := by gcongr
      _ = _ := by
          rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast (u ^ (1 / 4 : ℝ)),
            ← Real.rpow_mul hu0.le, Real.sqrt_eq_rpow]; norm_num
  linarith

/-- A window of positive length strictly between the edges, the lower edge, a torus and the plane,
a side with `1 ≤ b ≤ 2` and a small disorder, for any constants `ds`, `u₀`, `lam₀` of Theorem 31
[tube:thm]. -/
theorem main_inst_window {ds lam₀ : ℝ} (hds : 0 < ds) (hlam : 0 < lam₀) (u₀ : ℝ) :
    ∃ (lam : ℝ) (I : Set ℝ) (l n : ℕ),
    ∃ hl : 0 < l, 0 < lam ∧ lam < 1 ∧ lam ≤ lam₀ ∧ IsEdgeSign (-1) ∧
      I ⊆ Set.Icc u₀ (edgeShift lam) ∧ MeasurableSet I ∧ 0 < volume I ∧
      (∀ u ∈ I, u < edgeShift lam) ∧
      (∀ u ∈ I, (Space.torus l hl).SideGE (4 * Real.sqrt u / lam)) ∧
      (∀ u ∈ I, Space.plane.SideGE (4 * Real.sqrt u / lam)) ∧ 1 < n ∧ 1 ≤ lam * n ∧ lam * n ≤ 2 ∧
      ∀ u ∈ I, lam * n ≤ ds * Real.sqrt u / Real.log u ^ 2 := by
  obtain ⟨U, hU, hU3, hb⟩ := main_b_window hds (max u₀ (1 / lam₀))
  have hU0 : u₀ < U := (le_max_left _ _).trans_lt hU
  have hUl : 1 / lam₀ < U := (le_max_right _ _).trans_lt hU
  obtain ⟨lam, h0, h1, hc, he⟩ := main_lam_exists (show 0 < 2 * U by linarith)
  have hle : lam ≤ lam₀ := by
    have hpi := Real.pi_gt_three
    have h2 : 1 / lam₀ ≤ 2 * Real.pi * (2 * U) := by nlinarith
    have h3 : (1 : ℝ) ≤ lam₀ * (2 * Real.pi * (2 * U)) := by
      rw [div_le_iff₀ hlam] at h2; linarith
    have h4 : 2 * Real.pi * (2 * U) ≤ Real.exp (2 * Real.pi * (2 * U)) := by
      linarith [Real.add_one_le_exp (2 * Real.pi * (2 * U))]
    rw [he, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    exact h3.trans (mul_le_mul_of_nonneg_left h4 hlam.le)
  have hn1 : 1 / lam ≤ ⌈1 / lam⌉₊ := Nat.le_ceil _
  have hn2 : (⌈1 / lam⌉₊ : ℝ) < 1 / lam + 1 := Nat.ceil_lt_add_one (by positivity)
  have hn3 : lam * (⌈1 / lam⌉₊ : ℝ) ≤ 2 := by
    calc lam * (⌈1 / lam⌉₊ : ℝ) ≤ lam * (1 / lam + 1) := by gcongr
      _ = 1 + lam := by field_simp
      _ ≤ 2 := by linarith
  have hl1 : 4 * Real.sqrt (3 / 2 * U) / lam ≤ ⌈4 * Real.sqrt (3 / 2 * U) / lam⌉₊ := Nat.le_ceil _
  have hl0 : 0 < 4 * Real.sqrt (3 / 2 * U) / lam := by
    have : 0 < Real.sqrt (3 / 2 * U) := Real.sqrt_pos.2 (by linarith)
    positivity
  refine ⟨lam, Set.Icc U (3 / 2 * U), ⌈4 * Real.sqrt (3 / 2 * U) / lam⌉₊, ⌈1 / lam⌉₊,
    Nat.ceil_pos.2 hl0, h0, h1, hle, Or.inr rfl, fun u hu => ⟨by linarith [hu.1], ?_⟩,
    measurableSet_Icc, ?_, fun u hu => ?_, fun u hu => ?_, fun _ _ => trivial, ?_, ?_, hn3,
    fun u hu => ?_⟩
  · rw [hc]; linarith [hu.2]
  · rw [Real.volume_Icc, ENNReal.ofReal_pos]; linarith
  · rw [hc]; linarith [hu.2]
  · have h2 : 4 * Real.sqrt u / lam ≤ ⌈4 * Real.sqrt (3 / 2 * U) / lam⌉₊ := by
      refine le_trans ?_ hl1
      have := Real.sqrt_le_sqrt hu.2
      gcongr
    exact h2
  · rw [Nat.lt_ceil]; push_cast; rw [lt_div_iff₀ h0]; linarith
  · calc (1 : ℝ) = lam * (1 / lam) := by field_simp
      _ ≤ _ := by gcongr
  · exact hn3.trans (hb u hu.1)

/-- The lower bound of (73.1) [tube:dos] is positive on a window of positive length. -/
private theorem main_lower_pos {lam C : ℝ} (h0 : 0 < lam) {I : Set ℝ} (hI : 0 < volume I) :
    0 < ENNReal.ofReal (lam ^ 2) *
      ∫⁻ u in I, ENNReal.ofReal (Real.exp (-C * u ^ (3 / 5 : ℝ))) := by
  refine ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by positivity)).ne' ?_
  have hm : Measurable fun u : ℝ => ENNReal.ofReal (Real.exp (-C * u ^ (3 / 5 : ℝ))) := by fun_prop
  have hs : Function.support (fun u : ℝ => ENNReal.ofReal (Real.exp (-C * u ^ (3 / 5 : ℝ)))) =
      Set.univ :=
    Set.eq_univ_of_forall fun u => (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  refine ((setLIntegral_pos_iff hm).2 ?_).ne'
  rwa [hs, Set.univ_inter]

/-! ### The statements at these points -/

/-- (73.3) [tube:relative] at `Q = 1`, on a window of positive length, on a torus and the plane. -/
example : ∃ (dQ lam : ℝ) (I : Set ℝ) (l : ℕ) (hl : 0 < l), 0 < dQ ∧ 0 < lam ∧ lam < 1 ∧
    0 < volume I ∧ ∀ X : Space, X = Space.torus l hl ∨ X = Space.plane →
      X.intensity (invDisorder lam) (branchSet (-1) lam I)
          (Space.ind fun e r => (r : ℝ) ≤ dQ / lam * scaledEnergy lam e ^ (3 / 10 : ℝ)) ≤
        X.total (invDisorder lam) (branchSet (-1) lam I) fun e =>
          ENNReal.ofReal (Real.exp (-1 * scaledEnergy lam e ^ (3 / 5 : ℝ))) := by
  obtain ⟨dQ, u₁, hd, -, h⟩ := tube_relative 1 one_pos
  obtain ⟨lam, I, l, -, hl, h0, h1, -, hs, hI, hIm, hIv, -, hS, hP, -⟩ :=
    main_inst_window (ds := 1) one_pos one_pos u₁
  refine ⟨dQ, lam, I, l, hl, hd, h0, h1, hIv, fun X hX => h lam h0 (-1) hs I hI hIm X ?_⟩
  rcases hX with rfl | rfl
  · exact hS
  · exact hP

/-- Theorem 31 [tube:thm]: all clauses, with `Q = 1`, at one disorder, window and side, on a torus
and the plane; the lower bound of (73.1) [tube:dos] is positive there. -/
example : ∃ (c C dQ lam : ℝ) (I : Set ℝ) (l n : ℕ) (hl : 0 < l), 0 < c ∧ 0 < C ∧ 0 < dQ ∧
    0 < lam ∧ lam < 1 ∧ 0 < volume I ∧ 1 ≤ lam * n ∧
    ∀ X : Space, X = Space.torus l hl ∨ X = Space.plane →
      0 < X.total (invDisorder lam) (branchSet (-1) lam I) (fun _ => 1) ∧
      X.total (invDisorder lam) (branchSet (-1) lam I) (fun _ => 1) ≤ ENNReal.ofReal (lam ^ 2) *
        ∫⁻ u in I, ENNReal.ofReal (C * u ^ (1 / 4 : ℝ) * Real.sqrt (Real.log u)) ∧
      X.intensity (invDisorder lam) (branchSet (-1) lam I) (Space.ind fun _ r => r ≤ c * n) ≤
        ENNReal.ofReal (lam ^ 2) * ∫⁻ u in I, ENNReal.ofReal
          (C * Real.exp (-c * u ^ (3 / 4 : ℝ) / Real.sqrt (lam * n))) ∧
      X.intensity (invDisorder lam) (branchSet (-1) lam I)
          (Space.ind fun e r => (r : ℝ) ≤ dQ / lam * scaledEnergy lam e ^ (3 / 10 : ℝ)) ≤
        X.total (invDisorder lam) (branchSet (-1) lam I) fun e =>
          ENNReal.ofReal (Real.exp (-1 * scaledEnergy lam e ^ (3 / 5 : ℝ))) := by
  obtain ⟨u₀, ds, c, C, lam₀, -, hds, hc, hC, hlam₀, h, hR⟩ := tube_holds
  obtain ⟨dQ, u₁, lam₁, hd, -, hlam₁, hR⟩ := hR 1 one_pos
  obtain ⟨lam, I, l, n, hl, h0, h1, hle, hs, hI, hIm, hIv, -, hS, hP, -, hb1, -, hb⟩ :=
    main_inst_window hds (lt_min hlam₀ hlam₁) (max u₀ u₁)
  have sub : ∀ v, v ≤ max u₀ u₁ → I ⊆ Set.Icc v (edgeShift lam) :=
    fun v hv u hu => ⟨hv.trans (hI hu).1, (hI hu).2⟩
  refine ⟨c, C, dQ, lam, I, l, n, hl, hc, hC, hd, h0, h1, hIv, hb1, fun X hX => ?_⟩
  have hside : ∀ u ∈ I, X.SideGE (4 * Real.sqrt u / lam) := by
    rcases hX with rfl | rfl
    · exact hS
    · exact hP
  obtain ⟨hlow, hup, htail⟩ := h lam h0 (hle.trans (min_le_left _ _)) (-1) hs I
    (sub _ (le_max_left _ _)) hIm X hside
  exact ⟨(main_lower_pos h0 hIv).trans_le hlow, hup, htail n hb1 hb,
    hR lam h0 (hle.trans (min_le_right _ _)) (-1) hs I (sub _ (le_max_right _ _)) hIm X hside⟩

end AndersonEdge.TubeInst
