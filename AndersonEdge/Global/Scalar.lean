module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Positivity

/-!
# The rate `e^{-CM}` of Corollary 9

The bounds of the regions of energies in the proof of Corollary 9 [cor:global] have the form
`e^{KM} exp(-e^{-KM} d)`. The interpolation with the trivial bound one removes the prefactor.
-/

@[expose] public section

noncomputable section

namespace AndersonEdge

/-- The bound `e^{KM} exp(-e^{-KM} d)` of one region of energies in the proof of
Corollary 9 [cor:global]; it is weaker than `M^{C₁} exp(-c d e^{-C₂M})` for `K` large. -/
def wideRate (K M : ℝ) (d : ℕ) : ℝ := Real.exp (K * M) * Real.exp (-(Real.exp (-(K * M)) * d))

/-- The bound of a region is positive. -/
theorem wideRate_pos (K M : ℝ) (d : ℕ) : 0 < wideRate K M d := by unfold wideRate; positivity

/-- A prefactor at most `e^{KM}` and a rate at least `e^{-KM}`. -/
theorem le_wideRate {K M A a : ℝ} (hA : A ≤ Real.exp (K * M)) (ha : Real.exp (-(K * M)) ≤ a)
    (d : ℕ) : A * Real.exp (-(a * d)) ≤ wideRate K M d := by
  unfold wideRate
  gcongr

/-- The bound is weaker for a larger `K`, and `K + 2` absorbs at most `(1 + M)²` equal terms. -/
theorem mul_wideRate_le {K K' M : ℝ} (hK : K + 2 ≤ K') (hM : 1 ≤ M) {n : ℝ} (hn : n ≤ (1 + M) ^ 2)
    (d : ℕ) : n * wideRate K M d ≤ wideRate K' M d := by
  have h0 : (1 + M) ^ 2 ≤ Real.exp (2 * M) := by
    rw [two_mul, Real.exp_add, ← sq]
    have := Real.add_one_le_exp M
    gcongr
    linarith
  have h1 : n * Real.exp (K * M) ≤ Real.exp (K' * M) := by
    calc n * Real.exp (K * M) ≤ Real.exp (2 * M) * Real.exp (K * M) := by
          gcongr; exact hn.trans h0
      _ ≤ _ := by rw [← Real.exp_add]; gcongr; nlinarith
  unfold wideRate
  rw [← mul_assoc]
  gcongr
  nlinarith

/-- At distances at most `e^{KM}` the bound is at least one, so a short period costs nothing in the
proof of Corollary 9 [cor:global]. -/
theorem one_le_wideRate {K M : ℝ} (hK : 1 ≤ K) (hM : 1 ≤ M) {d : ℕ}
    (hd : (d : ℝ) ≤ Real.exp (K * M)) : 1 ≤ wideRate K M d := by
  unfold wideRate
  rw [← Real.exp_add, Real.one_le_exp_iff]
  have h1 : Real.exp (-(K * M)) * d ≤ 1 := by
    calc _ ≤ Real.exp (-(K * M)) * Real.exp (K * M) := by gcongr
      _ = 1 := by rw [← Real.exp_add]; simp
  nlinarith

/-- **The interpolation of Corollary 9 [cor:global]** with the trivial bound, with the weight
`1/(1 + M)` on the bound of the regions: the prefactor becomes a constant and the rate stays of the
form `e^{-CM}`. -/
theorem min_wideRate_le {K M : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M) (d : ℕ) :
    min 1 (wideRate K M d) ≤
      Real.exp K * Real.exp (-1 * Real.exp (-Real.exp K * M) * d) := by
  obtain ⟨z, hz⟩ : ∃ z, z = Real.exp (-(K * M)) * (d : ℝ) := ⟨_, rfl⟩
  have hz0 : 0 ≤ z := by rw [hz]; positivity
  have hw : wideRate K M d = Real.exp (K * M - z) := by
    rw [wideRate, ← hz, ← Real.exp_add]; ring_nf
  have h1 : 0 < 1 + M := by linarith
  -- the weight `θ = 1/(1 + M)`
  have h2 : min 1 (wideRate K M d) ≤ Real.exp ((K * M - z) / (1 + M)) := by
    rw [hw]
    rcases le_total 0 (K * M - z) with h | h
    · exact (min_le_left _ _).trans (Real.one_le_exp (by positivity))
    · refine (min_le_right _ _).trans (Real.exp_le_exp.2 ?_)
      rw [le_div_iff₀ h1]
      nlinarith
  refine h2.trans ?_
  rw [← Real.exp_add, Real.exp_le_exp, div_le_iff₀ h1]
  have h3 : Real.exp (-Real.exp K * M) * d ≤ Real.exp (-M) * z := by
    rw [hz, ← mul_assoc, ← Real.exp_add]
    gcongr
    have := Real.add_one_le_exp K
    nlinarith
  have h4 : Real.exp (-M) * z * (1 + M) ≤ z := by
    have h5 : Real.exp (-M) * (1 + M) ≤ 1 := by
      have h6 : Real.exp (-M) * Real.exp M = 1 := by rw [← Real.exp_add]; simp
      have := Real.add_one_le_exp M
      nlinarith [Real.exp_pos (-M)]
    nlinarith
  have h7 := mul_le_mul_of_nonneg_right h3 h1.le
  nlinarith

/-- A constant is at most `e^{aM}`. -/
theorem le_exp_const {a M : ℝ} (ha : 0 ≤ a) (hM : 1 ≤ M) : a ≤ Real.exp (a * M) := by
  have := Real.add_one_le_exp (a * M)
  nlinarith

/-- A positive constant is at least `e^{-M/a}`. -/
theorem exp_const_le {a M : ℝ} (ha : 0 < a) (hM : 1 ≤ M) : Real.exp (-(a⁻¹ * M)) ≤ a := by
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) ha]
  exact le_exp_const (inv_nonneg.2 ha.le) hM

end AndersonEdge
