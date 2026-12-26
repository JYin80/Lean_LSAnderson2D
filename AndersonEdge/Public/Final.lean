module

public import AndersonEdge.Assembly.Main
public import AndersonEdge.Final.Grow
public import AndersonEdge.Final.Last
public import AndersonEdge.Public.Law
public import AndersonEdge.Public.Radius

/-!
# Theorem 2 without premises
-/

@[expose] public section

noncomputable section

namespace AndersonEdge

/-- **Theorem 2 [th:law].** -/
theorem law_holds : LawTarget :=
  law_of lower_holds lastTest growTest fun _ hρ => condLaw_of lastTest growTest hρ

end AndersonEdge
