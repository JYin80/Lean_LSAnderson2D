module

public import AndersonEdge.Assembly.UseUpper
public import AndersonEdge.Join.Premise
public import AndersonEdge.Join.Window

/-!
# One upper tail through the free edge

(67.1) [eq:commonblock], (67.2) [eq:commonupper], the spectral statement and the double exponential
relative tail on a strip of width two about `u → ∞` with `|E| ≥ 4 - d₀`, from (P) [eq:upper] for
`v ≥ c_λ` and the last periodic test of §66 [growing] for `v < c_λ`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- **The window of the whole strip**, which may lie across `v = c_λ`. The common bound of the sides
is `e^{C₃u}`; `C₃` and `d₀` do not depend on the constant `C` of the periodic criterion. -/
theorem strip_window (hP : UpperStmt) (hG : GrowTest) : ∃ C₃ d₀ : ℝ, 0 < C₃ ∧ 0 < d₀ ∧ d₀ < 1 ∧
    ∀ C : ℝ, 1 ≤ C → ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ (u lam : ℝ) (J : Set ℝ), u₀ ≤ u → 0 < lam →
      lam ^ 2 * (u - edgeShift lam) ≤ d₀ → MeasurableSet J → J ⊆ Set.Icc (u - 1) (u + 1) →
        CommonWindow C lam (1 / 16) (2 + u) (Real.exp (C₃ * u)) J := by
  obtain ⟨C₂, d₁, hC₂, hd₁, HP⟩ := upper_window hP
  obtain ⟨CN, hCN, HG⟩ := grow_window hG
  obtain ⟨d₀, u₁, hd₀, hd₀', h1, HR⟩ := strip_region hd₁
  have hC₃ : CN < max C₂ CN + 1 := by linarith [le_max_right C₂ CN]
  have hC₃' : C₂ + 1 ≤ max C₂ CN + 1 := by linarith [le_max_left C₂ CN]
  refine ⟨max C₂ CN + 1, d₀, by linarith, hd₀, hd₀', fun C hC => ?_⟩
  obtain ⟨u₂, H2⟩ := HP C hC
  obtain ⟨u₃, h3, H3⟩ := HG _ hC₃ C (by linarith)
  refine ⟨max u₁ (max u₂ u₃), h1.trans (le_max_left _ _), fun u lam J hu hlam hd hJ hJu => ?_⟩
  have hu1 : u₁ ≤ u := (le_max_left _ _).trans hu
  have hu2 : u₂ ≤ u := ((le_max_left _ _).trans (le_max_right _ _)).trans hu
  have hu3 : u₃ ≤ u := ((le_max_right _ _).trans (le_max_right _ _)).trans hu
  obtain ⟨hr1, hr2⟩ := HR u lam hu1 hlam hd
  have hvu : ∀ v ∈ J, |v - u| ≤ 1 := fun v hv => by
    have := hJu hv
    exact abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩
  have hin : MeasurableSet (J ∩ Set.Ici (edgeShift lam)) := hJ.inter measurableSet_Ici
  have hout : MeasurableSet (J ∩ Set.Iic (edgeShift lam)) := hJ.inter measurableSet_Iic
  have w1 := (H2 u lam _ hu2 hlam hr1 hin fun v hv => ⟨hv.2, hvu v hv.1⟩).mono (le_refl C)
    (N' := Real.exp ((max C₂ CN + 1) * u)) (by
      have hu0 : 1 ≤ u := h1.trans hu1
      calc 2 * Real.exp (C₂ * u) ≤ Real.exp u * Real.exp (C₂ * u) := by
            gcongr
            linarith [Real.add_one_le_exp u]
        _ = Real.exp ((C₂ + 1) * u) := by rw [← Real.exp_add]; ring_nf
        _ ≤ _ := by gcongr) subset_rfl hin
  have w2 := H3 u lam _ hu3 hlam hr2 hout fun v hv => ⟨hv.2, hvu v hv.1⟩
  refine (w1.union w2).mono le_rfl le_rfl (fun v hv => ?_) hJ
  rcases le_total (edgeShift lam) v with h | h
  · exact Or.inl ⟨hv, h⟩
  · exact Or.inr ⟨hv, h⟩

/-- **(67.1) [eq:commonblock] and (67.2) [eq:commonupper].** First `C`, the rate `c`, the exponent
`C₃` of the common side `N = e^{C₃u}` and the margin `d₀`; then `C₄ > C₃ + 1`; then the threshold in
`u`; then the center `u`, the mesh, the sign, the Borel set `J` in the strip of width two, and the
space. The relative tail has no condition on the side of the torus. -/
def CommonUpperStmt : Prop :=
  ∃ C c C₃ d₀ : ℝ, 1 ≤ C ∧ 0 < c ∧ 0 < C₃ ∧ 0 < d₀ ∧ d₀ < 1 ∧ ∀ C₄ : ℝ, C₃ + 1 < C₄ →
    ∃ u₀ : ℝ, 1 < u₀ ∧ ∀ u lam sg : ℝ, u₀ ≤ u → 0 < lam → lam ^ 2 * (u - edgeShift lam) ≤ d₀ →
      IsEdgeSign sg → ∀ J : Set ℝ, MeasurableSet J → J ⊆ Set.Icc (u - 1) (u + 1) →
        PlaneLocalized (invDisorder lam) (branchSet sg lam J) ∧
        (∀ X : Space, X.SideGE (10 * Real.exp (C₃ * u) / lam) →
          CommonBounds C c lam (2 + u) (Real.exp (C₃ * u)) sg J X) ∧
        (0 < volume J → ∀ X : Space, ∀ D : ℝ, Real.exp (C₄ * u) ≤ D →
          X.IntensityTail (invDisorder lam) (branchSet sg lam J) (fun _ r => D < lam * r)
            (Real.exp (-Real.exp u)))

/-- §67 [unified-test] on the growing strip, from (P) [eq:upper] and the last periodic test of
§66 [growing]. -/
theorem commonUpper_of (hP : UpperStmt) (hG : GrowTest) : CommonUpperStmt := by
  obtain ⟨C, c, r₀, hC, hc, hr₀, HO⟩ := window_outputs
  obtain ⟨C₃, d₀, hC₃, hd₀, hd₀', HW⟩ := strip_window hP hG
  obtain ⟨u₁, h1, H1⟩ := HW C hC
  refine ⟨C, c, C₃, d₀, hC, hc, hC₃, hd₀, hd₀', fun C₄ hC₄ => ?_⟩
  obtain ⟨u₂, h2, H2⟩ := tail_scales (C := C) (C₃ := C₃) (δ := C₄ - (C₃ + 1)) (by linarith)
    hC₃.le (by linarith)
  refine ⟨max (max u₁ u₂) (max 2 (r₀ / C₃)),
    (by norm_num : (1 : ℝ) < 2).trans_le ((le_max_left _ _).trans (le_max_right _ _)), ?_⟩
  intro u lam sg hu hlam hd hsg J hJ hJu
  have hu1 : u₁ ≤ u := ((le_max_left _ _).trans (le_max_left _ _)).trans hu
  have hu2 : u₂ ≤ u := ((le_max_right _ _).trans (le_max_left _ _)).trans hu
  have hu3 : r₀ / C₃ ≤ u := ((le_max_right _ _).trans (le_max_right _ _)).trans hu
  have hN : r₀ ≤ Real.exp (C₃ * u) := by
    rw [div_le_iff₀ hC₃] at hu3
    linarith [Real.add_one_le_exp (C₃ * u)]
  obtain ⟨o1, o2, o3⟩ := HO sg lam (2 + u) (Real.exp (C₃ * u)) hsg J
    (H1 u lam J hu1 hlam hd hJ hJu) hN
  refine ⟨o1, o2, fun hv X D hD => ?_⟩
  obtain ⟨t1, t2⟩ := H2 u D hu2 (by
    have : C₃ + 1 + (C₄ - (C₃ + 1)) = C₄ := by ring
    rwa [this])
  refine (o3 hv X D t1).mono ?_ ((measurableSet_branchSet_iff hsg hlam J).2 hJ)
    (fun r => MeasurableSet.const _) (fun _ _ _ h => h) t2
  unfold invDisorder
  positivity

end AndersonEdge
