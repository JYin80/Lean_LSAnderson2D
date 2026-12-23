module

public import Anderson2D.Stage.UnitFrame
public import Anderson2D.Stage.RowNode

/-!
# The bridge to the common rate

The first two lines of (14.3) [wa:spatial] at the common rate `a_*` from the row and conjugation
lines of §§14.5–14.6 at one state (§14.7, end, of Proposition 8 [wa:prop]).
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-- The bound `a₀ = min(a_pζ₋^b/10, 2τ(δζ₋)^b)` of the common rate. -/
def bridgeRate (τ b δ ap ζm : ℝ) : ℝ := min (ap * ζm ^ b / 10) (2 * τ * (δ * ζm) ^ b)

/-- The constant `max(L₂, 2 + (B_* + 1)e^{2τ})` of the two lines. -/
def bridgeConst (Bs τ L₂ : ℝ) : ℝ := max L₂ (2 + (Bs + 1) * Real.exp (2 * τ))

/-- The exponential weight at the common rate is at most a power `k ≥ 2` of the row weight
`w(r) = (δζr)^{400}h(r)^τ` of §14.5 plus `e^{2τ}`: split at `δζr = 1`. -/
private theorem asmBridge_exp_le {τ b δ ζm ζ aS r : ℝ} (hτ : 0 < τ) (hb : 0 < b) (hδ : 0 < δ)
    (hζm : 0 < ζm) (hζ : ζm ≤ ζ) (hr : 0 ≤ r) (haS : aS ≤ 2 * τ * (δ * ζm) ^ b)
    {k : ℕ} (hk : 2 ≤ k) :
    Real.exp (aS * r ^ b) ≤ rowWt δ ζ b τ r ^ k + Real.exp (2 * τ) := by
  have hζ0 : 0 < ζ := hζm.trans_le hζ
  set u := δ * ζ * r with hu
  have hu0 : 0 ≤ u := mul_nonneg (mul_pos hδ hζ0).le hr
  have hδm : 0 ≤ δ * ζm := (mul_pos hδ hζm).le
  have hle : aS * r ^ b ≤ 2 * τ * u ^ b := by
    refine (mul_le_mul_of_nonneg_right haS (Real.rpow_nonneg hr b)).trans ?_
    rw [mul_assoc, ← Real.mul_rpow hδm hr]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine Real.rpow_le_rpow (mul_nonneg hδm hr) ?_ hb.le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hζ hδ.le) hr
  have hwt : rowWt δ ζ b τ r ^ k = (u ^ (400 : ℕ)) ^ k * Real.exp ((k : ℝ) * (u ^ b * τ)) := by
    rw [rowWt, rowH, ← hu, mul_pow, ← Real.exp_mul, ← Real.exp_natCast_mul]
  rcases lt_or_ge u 1 with h1 | h1
  · have h2 : u ^ b ≤ 1 := Real.rpow_le_one hu0 h1.le hb.le
    have h3 : Real.exp (aS * r ^ b) ≤ Real.exp (2 * τ) :=
      Real.exp_le_exp.2 (hle.trans (mul_le_of_le_one_right (by positivity) h2))
    have h4 : 0 ≤ rowWt δ ζ b τ r ^ k := by
      rw [hwt]
      positivity
    linarith
  · have h2 : Real.exp (aS * r ^ b) ≤ rowWt δ ζ b τ r ^ k := by
      rw [hwt]
      have h3 : (1 : ℝ) ≤ (u ^ (400 : ℕ)) ^ k := one_le_pow₀ (one_le_pow₀ h1)
      refine le_trans (Real.exp_le_exp.2 (hle.trans ?_))
        (le_mul_of_one_le_left (Real.exp_pos _).le h3)
      have h4 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have h5 : 0 ≤ u ^ b * τ := mul_nonneg (Real.rpow_nonneg hu0 b) hτ.le
      calc 2 * τ * u ^ b = 2 * (u ^ b * τ) := by ring
        _ ≤ (k : ℝ) * (u ^ b * τ) := mul_le_mul_of_nonneg_right h4 h5
    linarith [Real.exp_pos (2 * τ)]

/-- The bridge at one root state, for a cap `L₂ ≥ 0`: the row tests and the passive conjugation
line at a ramp value `ζ₋ ≤ ζ ≤ 1` give the first line of (14.3) [wa:spatial] at every rate `a_* ≤
a₀`, and, where the fourth row test holds with `B₄ ≤ 2` and `J₀ ≤ B_* + 1`, the second line. -/
theorem asm_spatial_bridge {d : RespData l} (hd : RootState d) {Fam : Set (Site l → ℝ)}
    {τ b δ ap ζm L₂ Bs aS C : ℝ} (hτ : 0 < τ) (hb : 0 < b) (hb1 : b < 1) (hδ : 0 < δ)
    (hap : 0 < ap) (hζm : 0 < ζm) (hBs : 0 < Bs) (haS : 0 < aS)
    (haS' : aS ≤ bridgeRate τ b δ ap ζm) (hC : bridgeConst Bs τ L₂ ≤ C)
    (hL₂ : 0 ≤ L₂)
    {𝔪 𝔟 side DS R ζ j₀ s Cp4 : ℝ} (hR : 0 < R) (hζ : ζm ≤ ζ) (hζ1 : ζ ≤ 1)
    (hrow : RowLine d 𝔪 side DS R δ ζ b τ j₀ s 1)
    (hp : PassConjLine d Fam 𝔪 𝔟 ap ζ b R Cp4 L₂) :
    SpatialFirst d Fam aS b R C ∧
      (j₀ ≤ s → rowB4 𝔪 j₀ s ≤ 2 → d.J 0 ≤ Bs + 1 → SpatialLate d aS b R C) := by
  obtain ⟨hP0, hP1, -, -, hc, -, -⟩ := field_markov d hd
  obtain ⟨-, hrow2, hrow4⟩ := hrow
  have hζ0 : 0 < ζ := hζm.trans_le hζ
  have hr : ∀ x z, 0 ≤ rDist d R x z := fun x z =>
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) hR.le
  have haS1 : aS ≤ ap * ζm ^ b / 10 := haS'.trans (min_le_left _ _)
  have haS2 : aS ≤ 2 * τ * (δ * ζm) ^ b := haS'.trans (min_le_right _ _)
  have hLC : L₂ ≤ C := (le_max_left _ _).trans hC
  have hBC : 2 + (Bs + 1) * Real.exp (2 * τ) ≤ C := (le_max_right _ _).trans hC
  refine ⟨⟨fun x => ?_, fun w hw F hF σ hσ => ?_⟩, fun hj hB hJ x => ?_⟩
  · have hsum : ∑ z, Real.exp (aS * rDist d R x z ^ b) * d.P x z ≤ 1 + Real.exp (2 * τ) := by
      calc ∑ z, Real.exp (aS * rDist d R x z ^ b) * d.P x z
          ≤ ∑ z, (rowWt δ ζ b τ (rDist d R x z) ^ 2 * d.P x z
              + Real.exp (2 * τ) * d.P x z) := by
            refine Finset.sum_le_sum fun z _ => ?_
            rw [← add_mul]
            exact mul_le_mul_of_nonneg_right
              (asmBridge_exp_le hτ hb hδ hζm hζ (hr x z) haS2 le_rfl) (hP0 x z)
        _ = (∑ z, rowWt δ ζ b τ (rDist d R x z) ^ 2 * d.P x z) + Real.exp (2 * τ) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, hP1 x, mul_one]
        _ ≤ 1 + Real.exp (2 * τ) := add_le_add (hrow2 x) le_rfl
    have h1 : 0 ≤ Bs * Real.exp (2 * τ) := mul_nonneg hBs.le (Real.exp_pos _).le
    linarith
  · have hζb : 0 < ζ ^ b := Real.rpow_pos_of_pos hζ0 b
    have ha0 : 0 ≤ aS / ζ ^ b := div_nonneg haS.le hζb.le
    have ha1 : aS / ζ ^ b ≤ ap / 10 := by
      rw [div_le_iff₀ hζb]
      have h1 : ζm ^ b ≤ ζ ^ b := Real.rpow_le_rpow hζm.le hζ hb.le
      have h2 := mul_le_mul_of_nonneg_left h1 hap.le
      linarith
    have ha : aS / ζ ^ b ≤ passRate 𝔪 ap w := by
      unfold passRate
      split_ifs
      · linarith
      · exact ha1
    obtain ⟨h, -, -⟩ := hp w hw (aS / ζ ^ b) ha0 ha F hF σ hσ
    simp only [conjW, div_mul_cancel₀ aS hζb.ne'] at h
    rw [Matrix.mul_smul, Matrix.smul_mul]
    intro v
    exact (h v).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hL₂ hLC 2)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  · have hJx : ∑ z, d.mass z * d.D x z ^ 2 ≤ d.J 0 := by
      refine le_trans (le_of_eq ?_) (le_ciSup (Finite.bddAbove_range _) x)
      simp
    have h4 := hrow4 hj x
    have hsum : ∑ z, d.mass z * Real.exp (aS * rDist d R x z ^ b) * d.D x z ^ 2
        ≤ 2 + (Bs + 1) * Real.exp (2 * τ) := by
      calc ∑ z, d.mass z * Real.exp (aS * rDist d R x z ^ b) * d.D x z ^ 2
          ≤ ∑ z, (d.mass z * rowWt δ ζ b τ (rDist d R x z) ^ 4 * d.D x z ^ 2
              + Real.exp (2 * τ) * (d.mass z * d.D x z ^ 2)) := by
            refine Finset.sum_le_sum fun z _ => ?_
            have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (asmBridge_exp_le hτ hb hδ hζm hζ (hr x z) haS2 (k := 4) (by norm_num))
              (hc z).le) (sq_nonneg (d.D x z))
            refine h.trans_eq ?_
            ring
        _ = (∑ z, d.mass z * rowWt δ ζ b τ (rDist d R x z) ^ 4 * d.D x z ^ 2)
              + Real.exp (2 * τ) * ∑ z, d.mass z * d.D x z ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ 2 + (Bs + 1) * Real.exp (2 * τ) := by
            refine add_le_add (h4.trans (by rw [one_mul]; exact hB)) ?_
            rw [mul_comm (Bs + 1)]
            exact mul_le_mul_of_nonneg_left (hJx.trans hJ) (Real.exp_pos _).le
    exact hsum.trans hBC

end Anderson2D.Stage
