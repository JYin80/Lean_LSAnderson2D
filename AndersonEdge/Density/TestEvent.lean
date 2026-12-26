module

public import AndersonEdge.Assembly.Late
public import AndersonEdge.Density.PathRow
public import AndersonEdge.Density.PastRec

/-!
# The retained events of a failed late test

§39 [sec:determinant]: the output for the frame. A failed test of a component at a late level is
contained in the events of the type and of the site of the forcing; each of them is known at the
late node and satisfies the density comparison (39.3) [eq:D10].
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial Anderson2D.Forest
open AndersonEdge.Lower

noncomputable section

namespace AndersonEdge

/-- The retained event of the type and the site `q` of the forcing for the component `S` at the late
level `r`, §39 [sec:determinant]: the path has reached the level with its estimates, the component
is
tested and fails at `q`, (38.2) [eq:D11] holds, the sites are chosen on the static event `Sc` of §36
[sec:centers], the static tests of §39.1 [inw:33.1] hold, and so does one more condition `Sa`, the
static tests of §41 [sec:witness]. -/
def testEvent {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (Q : AsmPath l kt n Ωs) (cc : ChartConst) (K : StageConst)
    (H : HostPar) (g : ℝ) (Sc Sa : Set (GridSpace (Site l) n Ωs)) (r : ℕ)
    (S : Finset (TileIndex kt kt)) (q : Bool × Site l) : Set (GridSpace (Site l) n Ωs) :=
  Q.Reach K H r ∩ {ω | Q.LeftRec K H r ω} ∩ {ω | Q.Tested K H r S ω} ∩ Q.FailAt K H r S q ∩
    (growthFail Q K H g r)ᶜ ∩ (Q.Picked H S ∩ Sc) ∩ Q.lateTests cc H r ∩ Sa

/-- **The retained events have the density comparison (39.3) [eq:D10]** with the interval of radius
`σ(1 + √σ)` and the rate `R_s`, §39 [sec:determinant]. The rule of the tests of §36.1 [inw:30.1]
contains the tests of the charts. -/
theorem testEvent_density (cc : ChartConst) (hcc : cc.Ok) {κ θ J cs : ℝ} (hκ : 0 < κ) (hθ : 0 < θ)
    (hJ : 1 ≤ J) (hcs : 0 < cs) (hJcs : (11 + 2 * J) * cs ≤ 1 / 2) (𝒲 : ListRule) (h𝒲 : 𝒲.Ok)
    (hsub : (chartRule cc).Sub 𝒲) : ∃ u₀ : ℝ, 2 ≤ u₀ ∧
    ∀ (K : StageConst) (H : HostPar) (l kt n : ℕ) [NeZero l] [NeZero kt] (Ωs : Fin (n + 1) → Type)
    [∀ k, MeasurableSpace (Ωs k)] (Q : AsmPath l kt n Ωs) (𝒞 : SiteFam) (A₀ a ε N0 AF D g : ℝ)
    (Sc Sa : Set (GridSpace (Site l) n Ωs)), u₀ ≤ H.u →
    HostParams cs J (1 / 2) H.u H.T H.M H.d l → K.θ = θ → K.rule = 𝒲 →
    Q.Ok K H A₀ κ 𝒞 a ε N0 AF D → Q.Centers K H A₀ κ 𝒞 Sc → ∀ r, numOrd < r → r ≤ lastLevel →
    MeasurableSet[gridPast (Q.nd (r + 1))] Sa → ∀ S q,
      DensityRow (gridMeasure Q.P) (testEvent Q cc K H g Sc Sa r S q)
        (Q.sections cc K H r S q.2) (wideDev (varDev H.u)) (testRate H.u θ (r - numOrd)) := by
  obtain ⟨u₁, h₁, H₁⟩ := density_on_path cc hcc hκ hθ hJ hcs hJcs
  obtain ⟨u₂, -, H₂⟩ := lateTests_meas cc hcc κ
  obtain ⟨-, u₃, H₃⟩ := h𝒲
  refine ⟨max u₁ (max u₂ u₃), h₁.trans (le_max_left _ _), ?_⟩
  intro K H l kt n _ _ Ωs _ Q 𝒞 A₀ a ε N0 AF D g Sc Sa hu hH hKθ hKr hQ hSc r hr hr' hSa S q
  simp only [max_le_iff] at hu
  obtain ⟨u1, u2, u3⟩ := hu
  have hu0 : 0 < H.u := by linarith
  have hW : K.rule.At H l := by rw [hKr]; exact H₃ H l u3
  have hmono : ∀ m, m ≤ lastLevel + 1 → ∀ j ≤ m, Q.nd j ≤ Q.nd m := by
    intro m hm j hj
    induction m, hj using Nat.le_induction with
    | base => exact le_rfl
    | succ m hjm ih => exact (ih (by omega)).trans (hQ.nodes.2.1 m (by omega)).le
  have hup : ∀ m ≤ r + 1, ∀ G : Set (GridSpace (Site l) n Ωs), MeasurableSet[gridPast (Q.nd m)] G →
      MeasurableSet[gridPast (Q.nd (r + 1))] G := fun m hm G hG =>
    gridPast_mono (hmono (r + 1) (by omega) m hm) _ hG
  obtain ⟨m1, m2⟩ := AsmPath.fail_past hQ hu0 (by omega : 1 ≤ r) hr' S
  refine H₁ K H l kt n Ωs Q 𝒞 A₀ a ε N0 AF D u1 hH hKθ hQ r hr hr' S q.2 _ ?_ ?_
  · unfold testEvent
    exact (((((((hup r (by omega) _ (AsmPath.reach_past hQ hu0 hW (by omega))).inter
      (AsmPath.left_past hQ hu0 hW hr')).inter m1).inter (m2 q)).inter
      (AsmPath.growth_past hQ hu0 g (by omega : 1 ≤ r) hr').compl).inter
      ((hup 1 (by omega) _ (AsmPath.picked_past hQ S)).inter (hup 1 (by omega) _ hSc.event))).inter
      (H₂ K H l kt n Ωs Q 𝒞 A₀ a ε N0 AF D u2 hQ r hr hr')).inter hSa
  · rintro ω ⟨⟨⟨-, ⟨h1, h2, h3⟩, h4⟩, h5⟩, -⟩
    refine ⟨⟨hSc.good ω h4 S h1 h2 h3, fun hf j hj => ?_⟩, h5⟩
    refine hSc.tests hf ω h4 S h1 h2 h3 j ?_
    rw [hKr]
    exact hsub.2 _ _ _ _ hj

/-- **The cover of a failed test**, §39 [sec:determinant]: on a static event inside `Sc`, the static
tests and `Sa`, the event of a failed late test without the failure of (38.2) [eq:D11] is contained
in the retained events, and these lie in the event that the component is tested. -/
theorem testEvent_cover {a b κ : ℝ} {𝒞 : SiteFam} (A₀ : ℝ) (cc : ChartConst) :
    ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ (H : HostPar) (K : StageConst) (l kt n : ℕ) [NeZero l] [NeZero kt]
      (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (Q : AsmPath l kt n Ωs)
      (ε N0 AF D g : ℝ), u₀ ≤ H.u → 1 ≤ H.T → H.T ≤ H.u → Q.Ok K H A₀ κ 𝒞 a ε N0 AF D →
      ∀ (𝒩 : ℕ → Set (GridSpace (Site l) n Ωs)) (St Sc Sa : Set (GridSpace (Site l) n Ωs)) (r : ℕ),
        numOrd < r → r ≤ lastLevel → St ⊆ Sc ∩ Q.lateTests cc H r ∩ Sa →
        ∀ S : Finset (TileIndex kt kt),
          lateEvent A₀ a K H b Q 𝒩 St r S \ growthFail Q K H g r ⊆
              ⋃ q, testEvent Q cc K H g Sc Sa r S q ∧
            ∀ q, testEvent Q cc K H g Sc Sa r S q ⊆
              {ω | Q.Tested K H r S ω} \ growthFail Q K H g r := by
  obtain ⟨u₀, h₀, H₀⟩ := AsmPath.picked_of_late (a := a) (b := b) (κ := κ) (𝒞 := 𝒞) A₀
  refine ⟨u₀, h₀, fun H K l kt n _ _ Ωs _ Q ε N0 AF D g hu hT hTu hQ 𝒩 St Sc Sa r hr hr' hSt S =>
    ⟨?_, ?_⟩⟩
  · rintro ω ⟨hω, hg⟩
    have h1 := H₀ H K l kt n Ωs Q ε N0 AF D hu hT hTu hQ 𝒩 St r hr hr' S hω
    obtain ⟨⟨⟨⟨⟨h2, h3⟩, h4⟩, -⟩, -⟩, h5, h6⟩ := hω
    obtain ⟨⟨h7, h8⟩, h9⟩ := hSt h4
    rw [AsmPath.fail_cover] at h6
    obtain ⟨q, hq⟩ := Set.mem_iUnion.1 h6
    exact Set.mem_iUnion.2 ⟨q, ⟨⟨⟨⟨⟨⟨h2, h3⟩, h5⟩, hq⟩, hg⟩, h1, h7⟩, h8⟩, h9⟩
  · rintro q ω ⟨⟨⟨⟨⟨⟨-, h5⟩, -⟩, hg⟩, -⟩, -⟩, -⟩
    exact ⟨h5, hg⟩

end AndersonEdge
