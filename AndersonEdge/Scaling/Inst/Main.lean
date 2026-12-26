module

public import AndersonEdge.Final.Grow
public import AndersonEdge.Final.Last
public import AndersonEdge.Scaling.Main

/-!
# Instances for the density at small disorder

(2.11) [eq:E] on the plane at the lower edge, for the energies of the whole strip and at `v = 0`,
and on a torus of finite side at the upper edge; Theorem 3 [th:density]. The premises are the
periodic tests of §65.5 [ss:last-scale:5] and §66.3 [ss:growing:3], which are theorems of the
library.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- (2.11) [eq:E] on the plane at the lower edge, at `λ = 1/L`: the strip `[-w, w]` has positive
length, the mean spectral mass of its physical set is the integral of the density, and the relative
error at `v = 0` is at most `C L^{-η}`. -/
example : ∃ (ρ ρlam : ℝ → ℝ) (lam w L η C : ℝ), IsEdgeDensity ρ ∧ 0 < lam ∧ 0 < w ∧ 1 < L ∧
    0 < η ∧ 0 < C ∧ L = lam⁻¹ ∧ ContinuousOn ρlam (Set.Icc (-w) w) ∧
    Space.plane.total (invDisorder lam) (branchSet (-1) lam (Set.Icc (-w) w)) (fun _ => 1) =
      ENNReal.ofReal (lam ^ 2) * ∫⁻ v in Set.Icc (-w) w, ENNReal.ofReal (ρlam v) ∧
    0 < ρ 0 ∧ |ρlam 0 - ρ 0| ≤ C * L ^ (-η) * ρ 0 := by
  obtain ⟨ρ, hρ, -⟩ := edgeDensity_unique
  obtain ⟨b₀, η, C, L₀, hb, hη, hC, hL₀, H⟩ := density_physical lastTest growTest hρ
  have hl : Space.plane.sizeL L₀⁻¹ = L₀ := by rw [Space.sizeL, inv_inv]
  obtain ⟨ρlam, h1, h2, h3⟩ := H L₀⁻¹ (by positivity) (-1) (Or.inr rfl) Space.plane hl.ge
  rw [hl] at h1 h2 h3
  have hw : 0 < b₀ * Real.log L₀ := mul_pos hb (Real.log_pos hL₀)
  exact ⟨ρ, ρlam, L₀⁻¹, b₀ * Real.log L₀, L₀, η, C, hρ, by positivity, hw, hL₀, hη, hC,
    (inv_inv L₀).symm, h1, h2 _ subset_rfl measurableSet_Icc, (edgeDensity_bounds hρ).1,
    h3 0 ⟨by linarith, hw.le⟩⟩

/-- (2.11) [eq:E] on a torus of scaled side at least `L` at the upper edge, at `λ = 1/L`: the half
`[0, w]` of the strip has positive length, and the relative error is at most `C L^{-η}` on it. -/
example : ∃ (ρ ρlam : ℝ → ℝ) (lam w L η C : ℝ) (l : ℕ) (hl : 0 < l), IsEdgeDensity ρ ∧
    0 < lam ∧ 0 < w ∧ 1 < L ∧ 0 < η ∧ 0 < C ∧ L = lam⁻¹ ∧ L ≤ l * lam ∧
    (Space.torus l hl).total (invDisorder lam) (branchSet 1 lam (Set.Icc 0 w)) (fun _ => 1) =
      ENNReal.ofReal (lam ^ 2) * ∫⁻ v in Set.Icc 0 w, ENNReal.ofReal (ρlam v) ∧
    ∀ v ∈ Set.Icc 0 w, 0 < ρ v ∧ |ρlam v - ρ v| ≤ C * L ^ (-η) * ρ v := by
  obtain ⟨ρ, hρ, -⟩ := edgeDensity_unique
  obtain ⟨b₀, η, C, L₀, hb, hη, hC, hL₀, H⟩ := density_physical lastTest growTest hρ
  have h0 : 0 < L₀ := by linarith
  obtain ⟨l, hl⟩ := exists_nat_ge (L₀ ^ 2)
  have hl0 : 0 < l := by
    have : (0 : ℝ) < l := lt_of_lt_of_le (by positivity) hl
    exact_mod_cast this
  have hside : L₀ ≤ l * L₀⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ h0, ← sq]
    exact hl
  have hs : (Space.torus l hl0).sizeL L₀⁻¹ = L₀ := by
    rw [Space.sizeL, inv_inv]
    exact min_eq_left hside
  obtain ⟨ρlam, -, h2, h3⟩ := H L₀⁻¹ (by positivity) 1 (Or.inl rfl) (Space.torus l hl0) hs.ge
  rw [hs] at h2 h3
  have hw : 0 < b₀ * Real.log L₀ := mul_pos hb (Real.log_pos hL₀)
  have hsub : Set.Icc 0 (b₀ * Real.log L₀) ⊆
      Set.Icc (-(b₀ * Real.log L₀)) (b₀ * Real.log L₀) :=
    Set.Icc_subset_Icc (by linarith) le_rfl
  exact ⟨ρ, ρlam, L₀⁻¹, b₀ * Real.log L₀, L₀, η, C, l, hl0, hρ, by positivity, hw, hL₀, hη, hC,
    (inv_inv L₀).symm, hside, h2 _ hsub measurableSet_Icc,
    fun v hv => ⟨((edgeDensity_bounds hρ).2.2 v).1, h3 v (hsub hv)⟩⟩

/-- Theorem 3 [th:density]. -/
example : DensityTarget := density_holds lastTest growTest

end AndersonEdge
