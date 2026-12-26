module

public import AndersonEdge.Public.Sample
public import AndersonEdge.Sides.Main
public import AndersonEdge.Support.Main

/-!
# Theorem 2: the limiting law of the radius

The clauses of Theorem 2 [th:law] from §§69-71: the continuity, the intensity, the two ends and the
full support. The clause of the conditional sample mean is a hypothesis.
-/

@[expose] public section

noncomputable section

namespace AndersonEdge

/-- **Theorem 2 [th:law]** from Proposition 15 [pr:lower], the two last periodic tests and (2.9)
[eq:C] for the conditional sample mean. Proposition 15 [pr:lower] enters only in the last clause. -/
theorem law_of (hLo : LowerStmt) (hL : LastTest) (hG : GrowTest)
    (hC : ∀ ρ, IsEdgeDensity ρ → CondLaw ρ radiusLaw) : LawTarget := by
  obtain ⟨ρ, hρ, -⟩ := edgeDensity_unique
  exact ⟨ρ, radiusLaw, hρ, radiusLaw_continuous hL hG, radius_full_support hL hG,
    law_intensity hL hG hρ, hC ρ hρ, ⟨rare_holds.1, fun Q hQ f => law_outer hL hG hQ f⟩,
    law_inner hL hG hLo⟩

end AndersonEdge
