module

public import AndersonEdge.Well.Column
public import AndersonEdge.Well.Incident

/-!
# The tile at bounded shifted energy with its incident average

The conclusion of §60: a tile with pins at every large `k` and bounded shifted energy, which is a
tile law and has the incident average of §60.4 [ss:well:4], in the order of the constants that §§61,
64 use.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge.Well

open Anderson2D.Transmission

/-- The incident average of §60.4 [ss:well:4] for every tile with pins of §60, every residual
fraction and every number of pieces. The exponent `D` of the error is prescribed; the exceptional
exponent `D'` and the accuracy `a'` of the pins follow it, the power `W` of the pins comes after all
other powers, the threshold last. -/
theorem near_incident {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (A U D : ℝ) (hA : 0 < A) (hD : 0 < D) :
    ∃ D₂ a₂ : ℝ, ∀ D' a' : ℝ, D₂ ≤ D' → a₂ ≤ a' → ∀ ξ a₀ Bch CΘ C₀ : ℝ, 0 < ξ → 0 < C₀ →
    ∃ W₀ : ℝ, ∀ W : ℝ, W₀ ≤ W → ∃ k₀ : ℝ, ∀ k u : ℝ, k₀ ≤ k → |u| ≤ U →
    ∀ p : PinTile 100 (meshInv A k),
      let s := nearTile A k u a₀ Bch CΘ C₀
      IsNearTile s k u D' a' 42 W p → ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∀ n : ℕ, 1 ≤ n →
        LocalIncident χ s (k ^ (-C₀)) τ ξ (k ^ (-600 : ℝ)) (k ^ (604 : ℝ)) (Real.exp (-(D * k)))
          p.toTile n := by
  obtain ⟨D₂, D₁, a₂, hD₂, hD₁, ha₂, hI⟩ :=
    incident_of_pins hχ (2 * A + 1) D 1 (by positivity) hD le_rfl
  obtain ⟨C', hC', hcol⟩ := near_column A U hA 42
  refine ⟨D₂, a₂, fun D' a' hD' ha' ξ a₀ Bch CΘ C₀ hξ hC₀ => ?_⟩
  obtain ⟨W₀, hI⟩ := hI 42 C' C₀ ξ hC₀ hξ
  refine ⟨W₀, fun W hW => ?_⟩
  obtain ⟨κ₀, hI⟩ := hI W hW
  obtain ⟨k₁, hcol⟩ := hcol D₁ W a₀ Bch CΘ C₀ D' a'
  refine ⟨max (max κ₀ k₁) 2, ?_⟩
  intro k u hk hu p s hp τ hτ hτ1 n hn
  have hk2 : 2 ≤ k := (le_max_right _ _).trans hk
  have hq1 : 1 ≤ meshInv A k := (well_meshInv_neZero A k).one_le
  have hq1' : (1 : ℝ) ≤ meshInv A k := by exact_mod_cast hq1
  have hM : s.M = (meshInv A k : ℝ) ^ 2 := rfl
  have hrc : s.rc = 8 * meshInv A k := rfl
  have hlog : Real.log (meshInv A k) ≤ A * k + 1 := by
    have h1 : (meshInv A k : ℝ) ≤ Real.exp (A * k) + 1 :=
      (Nat.ceil_lt_add_one (Real.exp_pos _).le).le
    have h2 : 1 ≤ Real.exp (A * k) := Real.one_le_exp (by positivity)
    have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [Real.log_le_iff_le_exp (by linarith), Real.exp_add]
    nlinarith
  refine hI k ((le_max_left _ _).trans ((le_max_left _ _).trans hk)) 100 (meshInv A k) s p ?_ ?_ ?_
    ?_ ?_ ?_ τ hτ hτ1 n hn
  · change Real.exp (-k ^ (9 / 10 : ℝ)) = _
    norm_num
  · rw [hM]; nlinarith
  · rw [hM, Real.log_pow]
    push_cast
    nlinarith
  · rw [hM, hrc, Real.sqrt_sq (by positivity)]
    push_cast
    linarith
  · refine hp.law.mono ?_ ?_
    · refine Real.exp_le_exp.2 (neg_le_neg ?_)
      nlinarith [mul_le_mul_of_nonneg_right ha' (by positivity : (0 : ℝ) ≤ k ^ 2),
        mul_le_mul_of_nonneg_left (by nlinarith : k ≤ k ^ 2) ha₂.le]
    · exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hD' (by linarith)))
  · rw [show p.base {w | ¬ PinColumn s.M s.E p.pos (tileCtr 100 (meshInv A k))
      (tileSquare 100 (meshInv A k) s.rc) (k ^ C') p.amp (Real.exp (-(D₁ * k))) w.2} = 0 from
      ae_iff.1 (hcol k u ((le_max_right _ _).trans ((le_max_left _ _).trans hk)) hu p hp)]
    exact zero_le

/-- The conclusion of §60 for §§61, 64: for every lower bound `D₁` of the exceptional exponent and
`a₁` of the accuracy of the pins there are `D'`, `a'`, and for all large `Bch`, then `CΘ` and `C₀`,
then `W`, then `k`, a tile with pins that is a tile law and has the incident average. -/
theorem near_pinned {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (A U D ξ a₀ : ℝ) (hA : 0 < A) (hD : 0 < D)
    (hξ : 0 < ξ) (ha₀ : 1 < a₀) (D₁ a₁ : ℝ) : ∃ D' a' : ℝ, D₁ ≤ D' ∧ a₁ ≤ a' ∧
    ∃ B₁ : ℝ, 0 < B₁ ∧ ∀ Bch : ℝ, B₁ ≤ Bch → ∃ Cm : ℝ, 13 ≤ Cm ∧ ∀ CΘ C₀ : ℝ, Cm ≤ CΘ → Cm ≤ C₀ →
    ∃ W₀ : ℝ, ∀ W : ℝ, W₀ ≤ W → ∃ k₀ : ℝ, ∀ k u : ℝ, k₀ ≤ k → |u| ≤ U →
      ∃ p : PinTile 100 (meshInv A k),
        let s := nearTile A k u a₀ Bch CΘ C₀
        IsNearTile s k u D' a' 42 W p ∧ p.toTile.IsTileLaw s ∧
          ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∀ n : ℕ, 1 ≤ n →
            LocalIncident χ s (k ^ (-C₀)) τ ξ (k ^ (-600 : ℝ)) (k ^ (604 : ℝ))
              (Real.exp (-(D * k))) p.toTile n := by
  obtain ⟨D₂, a₂, hI⟩ := near_incident hχ A U D hA hD
  have ha' : 1 < max (max a₁ a₂) 2 := lt_max_of_lt_right (by norm_num)
  obtain ⟨B₁, hB₁, hE⟩ := near_pins_exist a₀ (max (max a₁ a₂) 2) ha₀ ha'
  refine ⟨max D₁ D₂, max (max a₁ a₂) 2, le_max_left _ _,
    (le_max_left _ _).trans (le_max_left _ _), B₁, hB₁, fun Bch hBch => ?_⟩
  obtain ⟨Cm, hCm, hE⟩ := hE Bch hBch
  refine ⟨Cm, hCm, fun CΘ C₀ hΘ hC₀ => ?_⟩
  obtain ⟨W₀, hI⟩ := hI (max D₁ D₂) (max (max a₁ a₂) 2) (le_max_right _ _)
    ((le_max_right _ _).trans (le_max_left _ _)) ξ a₀ Bch CΘ C₀ hξ (by linarith)
  refine ⟨max Cm W₀, fun W hW => ?_⟩
  obtain ⟨k₁, hE⟩ := hE CΘ C₀ W hΘ hC₀ ((le_max_left _ _).trans hW) A U (max D₁ D₂) hA
  obtain ⟨k₂, hI⟩ := hI W ((le_max_right _ _).trans hW)
  refine ⟨max k₁ k₂, fun k u hk hu => ?_⟩
  obtain ⟨p, hp⟩ := hE k u ((le_max_left _ _).trans hk) hu
  exact ⟨p, hp, hp.law.tile, hI k u ((le_max_right _ _).trans hk) hu p hp⟩

end AndersonEdge.Well
