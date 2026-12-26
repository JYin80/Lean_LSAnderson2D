module

public import AndersonEdge.Assembly.SiteSupply

/-!
# The late tests at the selected sites

§41 [sec:witness] with the density comparison of §39 [sec:determinant]: the gate of the sections.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial Anderson2D.Forest
open Anderson2D.Return Anderson2D.TwoGauss AndersonEdge.Lower AndersonEdge.Chart

noncomputable section

namespace AndersonEdge

/-- §41 [sec:witness]: the claim of the site gate from the transfer gate and the demand on §39
[sec:determinant] at one lattice power. -/
theorem site_claim_join {B : ℝ} {C : ℝ → ℝ} {ε R₀ : ℝ} {k₀ : ℕ}
    (hT : GateStmt (TransferClaim B C ε R₀ k₀)) (hD : GateStmt (SecDemand B C)) :
    GateStmt (SiteClaim C ε R₀ k₀) := by
  refine (hT.and hD).imp fun A₀ a _ _ κ _ _ b _ =>
    ⟨0, fun K H η l kt n _ _ Ωs _ Q ε' N0 AF D _ _ _ _ h => ?_⟩
  obtain ⟨⟨Sa, hm, hSa, hk0, hkL, hR⟩, hD⟩ := h
  intro g hg
  obtain ⟨St, hSt, hD⟩ := hD g hg Sa hm
  refine ⟨St ∩ {ω | ∀ r, numOrd < r → r ≤ lastLevel → ω ∈ Sa r}, ?_, fun 𝒩 h𝒩 r hr hr' S => ?_⟩
  · rw [Set.compl_inter]
    exact (measure_union_le _ _).trans ((add_le_add hSt hSa).trans_eq (ENNReal.add_halves _))
  · obtain ⟨N, q, E, Z, hN, hcov, hE⟩ := hD 𝒩 h𝒩 r hr hr' S
    obtain ⟨hR0, hprod, hTr⟩ := hR r hr hr'
    refine ⟨N, E, Z, _, _, _, hN, hcov, hk0, hkL, hR0, hprod, fun i => ⟨?_, (hE i).2.1,
      hTr S (q i) (E i) (Z i) (fun ω hω => ((hE i).1 hω).1) (hE i).2.2 g hg⟩⟩
    intro ω hω
    obtain ⟨⟨⟨⟨⟨-, h1⟩, -⟩, -⟩, -⟩, h2⟩ := (hE i).1 hω
    exact ⟨h1, h2⟩

/-- **The gate of the late tests**, §41 [sec:witness], for every power `C` of the scalar, every
`ε > 0`, `R₀` and `k₀`: the charts are chosen with the lattice power of the transfer. -/
theorem site_gate (C : ℝ → ℝ) (ε R₀ : ℝ) (hε : 0 < ε) (k₀ : ℕ) :
    GateStmt (SiteClaim C ε R₀ k₀) := by
  obtain ⟨B₁, hT⟩ := transfer_gate
  obtain ⟨cc, -, hB, hcc⟩ := chartConst_exists 2 B₁ one_lt_two
  exact site_claim_join (hT cc.Bc hB C hε R₀ k₀) (demand_gate C cc hcc)

end AndersonEdge
