module

public import AndersonEdge.Assembly.Main
public import AndersonEdge.Final.Grow
public import AndersonEdge.Final.Last
public import AndersonEdge.Public.Law
public import AndersonEdge.Public.Radius

/-!
# The premises of Theorem 2 hold together

The four premises of the statement of Theorem 2 [th:law] with premises, at once: Proposition 15
[pr:lower], the periodic tests of §65.5 [ss:last-scale:5] and §66.3 [ss:growing:3], and (2.9)
[eq:C] for the conditional sample mean at every density of (2.10) [eq:D].
-/

@[expose] public section

-- the file has an example only
set_option linter.privateModule false

namespace AndersonEdge.Inst

/-- All premises of `law_of` at once; the density of (2.10) [eq:D] exists, so the last premise is
used. -/
example : (∃ ρ, IsEdgeDensity ρ ∧ CondLaw ρ radiusLaw) ∧ LawTarget := by
  have hC : ∀ ρ, IsEdgeDensity ρ → CondLaw ρ radiusLaw := fun _ hρ =>
    condLaw_of lastTest growTest hρ
  obtain ⟨ρ, hρ, -⟩ := edgeDensity_unique
  exact ⟨⟨ρ, hρ, hC ρ hρ⟩, law_of lower_holds lastTest growTest hC⟩

end AndersonEdge.Inst
