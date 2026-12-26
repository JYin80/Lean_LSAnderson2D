module

public import AndersonEdge.Join.Scales
public import AndersonEdge.Period.Common

/-!
# The periodic tests outside the free band

The last periodic test of §66 [growing] and that of §65.5 [ss:last-scale:5] on the physical mesh, as
two closed propositions, and the windows that §67 [unified-test] takes from them.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-! ### The two premises -/

/-- **The last periodic test of §66.3 [ss:growing:3]** on the physical mesh: for large `v` with
`2πv ≤ log(1/λ)` some period `m` of scaled side `N = mλ` with `v - K ≤ log N ≤ C_N v + K` satisfies
(10.1) [disp:two-cuts:1] at `v` with `p = 1/16`, `B = 40`. The constants come before the energy and
the mesh. -/
def GrowTest : Prop :=
  ∃ CN K v₀ : ℝ, 0 < CN ∧ 0 ≤ K ∧ ∀ v lam : ℝ, v₀ ≤ v → 0 < lam →
    2 * Real.pi * v ≤ Real.log (1 / lam) → ∃ (m : ℕ) (_ : NeZero m),
      v - K ≤ Real.log (m * lam) ∧ Real.log (m * lam) ≤ CN * v + K ∧
        PeriodTest lam v (1 / 16) 40 m

/-- **The periodic test of §65.5 [ss:last-scale:5]** on the physical mesh, for bounded shifted
energies: for every `U` and every least side `N₀` there is a common bound `N` such that for small
`λ` and `|v| ≤ U` some period of scaled side between `N₀` and `N` satisfies (10.1)
[disp:two-cuts:1] with `p = 1/16`, `B = 40`. -/
def LastTest : Prop :=
  ∀ U N₀ : ℝ, 0 ≤ U → ∃ N lam₀ : ℝ, 0 < lam₀ ∧ ∀ lam v : ℝ, 0 < lam → lam ≤ lam₀ → |v| ≤ U →
    ∃ (m : ℕ) (_ : NeZero m), N₀ ≤ m * lam ∧ m * lam ≤ N ∧ PeriodTest lam v (1 / 16) 40 m

/-! ### The windows -/

/-- **The window outside the free band.** From the last periodic test of §66.3 [ss:growing:3], on
the part `v ≤ c_λ` of the strip of width two about `u`, with `T = 2 + u` and the common bound
`e^{C₃u}` for every `C₃` above a constant of §66. -/
theorem grow_window (h : GrowTest) : ∃ CN : ℝ, 0 < CN ∧ ∀ C₃ : ℝ, CN < C₃ → ∀ C : ℝ, 0 ≤ C →
    ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ (u lam : ℝ) (J : Set ℝ), u₀ ≤ u → 0 < lam → lam ≤ 1 / 4 →
      MeasurableSet J → (∀ v ∈ J, v ≤ edgeShift lam ∧ |v - u| ≤ 1) →
        CommonWindow C lam (1 / 16) (2 + u) (Real.exp (C₃ * u)) J := by
  obtain ⟨CN, K, v₀, hCN, hK, H⟩ := h
  refine ⟨CN, hCN, fun C₃ hC₃ C hC => ?_⟩
  obtain ⟨u₁, h1, H1⟩ := grow_scales hCN.le hC₃ C K hC
  refine ⟨max u₁ (max (v₀ + 1) (2048 / C₃)), h1.trans (le_max_left _ _),
    fun u lam J hu hlam hl hJ hv => ?_⟩
  have hu1 : u₁ ≤ u := (le_max_left _ _).trans hu
  have hu2 : v₀ + 1 ≤ u := ((le_max_left _ _).trans (le_max_right _ _)).trans hu
  have hu3 : 2048 / C₃ ≤ u := ((le_max_right _ _).trans (le_max_right _ _)).trans hu
  have hC0 : 0 < C₃ := hCN.trans hC₃
  refine ⟨hlam, hl, hJ, by linarith, fun v hv' => ?_, ?_, ?_⟩
  · have h2 := abs_le.1 (hv v hv').2
    have : |v| ≤ 1 + u := abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  · rw [div_le_iff₀ hC0] at hu3
    linarith [Real.add_one_le_exp (C₃ * u)]
  · refine (ae_restrict_mem hJ).mono fun v hv' => ?_
    obtain ⟨hv1, hv2⟩ := hv v hv'
    obtain ⟨m, i, h2, h3, h4⟩ := H v lam (by linarith [(abs_le.1 hv2).1]) hlam
      (le_edgeShift_iff.1 hv1)
    have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero i.ne
    obtain ⟨h5, h6, h7⟩ := H1 u v (m * lam) hu1 hv2 (by positivity) h2 h3
    exact ⟨m, i, 40, h5, h6, h4, h7⟩

/-- **The window of a bounded strip.** From the periodic test of §65.5 [ss:last-scale:5], on the
strip `[-U, U]` with `T = 2 + U`, a bounded common bound `N` of the sides and all small `λ`; `N` is
at least any given length. -/
theorem bounded_window (h : LastTest) {C U : ℝ} (hC : 0 ≤ C) (hU : 0 ≤ U) (r : ℝ) :
    ∃ N lam₀ : ℝ, r ≤ N ∧ 0 < lam₀ ∧ lam₀ ≤ 1 / 4 ∧ ∀ (lam : ℝ) (J : Set ℝ), 0 < lam →
      lam ≤ lam₀ → MeasurableSet J → J ⊆ Set.Icc (-U) U →
        CommonWindow C lam (1 / 16) (2 + U) N J := by
  set N₀ := max 2048 (2 * C * (2 + U) ^ 2) with hN₀
  obtain ⟨N, lam₀, h0, H⟩ := h U N₀ hU
  refine ⟨max N (max r 2048), min lam₀ (1 / 4), (le_max_left _ _).trans (le_max_right _ _),
    lt_min h0 (by norm_num), min_le_right _ _, fun lam J hlam hl hJ hJU => ?_⟩
  refine ⟨hlam, hl.trans (min_le_right _ _), hJ, by linarith, fun v hv => ?_,
    (le_max_right _ _).trans (le_max_right _ _), ?_⟩
  · have := abs_le.2 (hJU hv)
    linarith
  · refine (ae_restrict_mem hJ).mono fun v hv => ?_
    obtain ⟨m, i, h1, h2, h3⟩ := H lam v hlam (hl.trans (min_le_left _ _)) (abs_le.2 (hJU hv))
    have e1 : (2048 : ℝ) ≤ m * lam := (le_max_left _ _).trans h1
    have e2 : 2 * C * (2 + U) ^ 2 ≤ m * lam := (le_max_right _ _).trans h1
    have e0 : (0 : ℝ) < m * lam := by linarith
    refine ⟨m, i, 40, e1, h2.trans (le_max_left _ _), h3, ?_⟩
    have e3 : ((m : ℝ) * lam) ^ (2 - (40 : ℝ) / 4) ≤ (m * lam)⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    unfold periodRatio
    calc C * (2 + U) ^ 2 * ((m : ℝ) * lam) ^ (2 - (40 : ℝ) / 4)
        ≤ C * (2 + U) ^ 2 * (m * lam)⁻¹ := by gcongr
      _ ≤ 1 / 2 := by
          rw [← div_eq_mul_inv, div_le_iff₀ e0]
          linarith

end AndersonEdge
