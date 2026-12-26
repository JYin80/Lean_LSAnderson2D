module

public import AndersonEdge.Density.Static

/-!
# The density comparison on the path

§39 [sec:determinant]: the output (39.3) [eq:D10] for every event of a late level on which the
sites are
usable and the static tests hold, and what two points of one section have in common, §39.2
[inw:33.2].
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial Anderson2D.Forest
open AndersonEdge.Lower AndersonEdge.Chart

noncomputable section

namespace AndersonEdge

/-! ### Distances and realizations -/

/-- Sites at distance zero are equal. -/
private theorem pathRow_dist_zero {l : ℕ} [NeZero l] {x y : Site l}
    (h : AndersonEdge.torusDist x y = 0) : x = y := by
  have h1 : ∀ a b : ZMod l, AndersonEdge.cyclicDist a b = 0 → a = b := by
    intro a b hab
    unfold AndersonEdge.cyclicDist at hab
    rcases min_eq_iff.1 hab with ⟨h2, -⟩ | ⟨h2, -⟩
    · exact sub_eq_zero.1 ((ZMod.val_eq_zero _).1 h2)
    · exact (sub_eq_zero.1 ((ZMod.val_eq_zero _).1 h2)).symm
  unfold AndersonEdge.torusDist at h
  exact Prod.ext (h1 _ _ (by omega)) (h1 _ _ (by omega))

/-- An event of the past at `k` does not see the endpoint of an increment that starts at `k`. -/
private theorem pathRow_setEnd_past {l n : ℕ} [NeZero l] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] {g : GridNodes n} {k k' : ℕ}
    {E : Set (GridSpace (Site l) n Ωs)} (hE : MeasurableSet[gridPast k] E)
    (ω : GridSpace (Site l) n Ωs) (z : Site l → ℝ) : setEnd g k k' ω z ∈ E ↔ ω ∈ E := by
  refine gridPast_congr hE (fun _ _ => by simp only [setEnd]) fun j hj => funext fun x => ?_
  have h : endCoef g k k' j = 0 := by
    unfold endCoef
    exact ite_eq_right fun h => by omega
  simp only [setEnd, h, zero_mul, add_zero]

/-- An event of the past at a node does not see the final draw. -/
private theorem pathRow_setLast_past {l n : ℕ} [NeZero l] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] {k : ℕ} {E : Set (GridSpace (Site l) n Ωs)}
    (hE : MeasurableSet[gridPast k] E) (ω : GridSpace (Site l) n Ωs) (f : Site l → ℝ) :
    setLast ω f ∈ E ↔ ω ∈ E :=
  gridPast_congr hE (fun _ _ => by simp only [setLast]) fun _ _ => by simp only [setLast]

/-- In the literal case the native field at the site of the square changes by the shift, §39.1
[inw:33.1]. -/
private theorem pathRow_lit_change {l : ℕ} {D : FlowCell} {M u : ℝ} (hM : 0 < M)
    (hD : D = litCell M u) (c : Site l) (y y₀ : Site l → ℝ) (t : ℝ)
    (h : y ∘ sqPt c D.side = D.Φ t (y₀ ∘ sqPt c D.side)) :
    (√M)⁻¹ * y c = (√M)⁻¹ * y₀ c + D.x t (y₀ ∘ sqPt c D.side) := by
  subst hD
  have hc : sqPt c (litCell M u).side litPt = c := by
    change sqPt c 1 litPt = c
    unfold sqPt litPt
    simp
  have h1 := litCell_field (u := u) hM t (y₀ ∘ sqPt c (litCell M u).side)
  have h2 := (congrFun h litPt).symm.trans (congrArg y hc)
  have h3 : (y₀ ∘ sqPt c (litCell M u).side) litPt = y₀ c := congrArg y₀ hc
  calc (√M)⁻¹ * y c = (√M)⁻¹ * (litCell M u).Φ t (y₀ ∘ sqPt c (litCell M u).side) litPt :=
        congrArg _ h2.symm
    _ = _ := h1
    _ = _ := congrArg (fun z => (√M)⁻¹ * z + _) h3

/-! ### The data of the sections -/

/-- The data of the sections on the path are known at `i`, and the field of the sections is the
standardized native field at the late node, §39 [sec:determinant]. -/
theorem secData_known (cc : ChartConst) (hcc : cc.Ok) (κ : ℝ) : ∃ u₀ : ℝ, 2 ≤ u₀ ∧
    ∀ (K : StageConst) (H : HostPar) (l kt n : ℕ) [NeZero l] [NeZero kt] (Ωs : Fin (n + 1) → Type)
    [∀ k, MeasurableSpace (Ωs k)] (Q : AsmPath l kt n Ωs) (𝒞 : SiteFam) (A₀ a ε N0 AF D : ℝ),
    u₀ ≤ H.u → Q.Ok K H A₀ κ 𝒞 a ε N0 AF D → ∀ r, numOrd < r → r ≤ lastLevel → ∀ S x,
      (Q.secData cc K H r S x).Known ∧ Real.exp (-(insertTime H.u + 2)) ≤ Q.amp r ^ 2 ∧
        (Q.secData cc K H r S x).out = stdNative Q.g H.u H.h Q.n₀ (Q.nd (r + 1)) := by
  classical
  have _ := hcc
  obtain ⟨u₇, h₇, H₇⟩ := late_after
  refine ⟨u₇, h₇, ?_⟩
  intro K H l kt n _ _ Ωs _ Q 𝒞 A₀ a ε N0 AF D hu hQ r hr hr' S x
  have hu2 : 2 ≤ H.u := h₇.trans hu
  have hτ := H₇ _ hu _ hQ.times.2.2.1 r hr
  have hi : 0 < insertTime H.u := by unfold insertTime; positivity
  obtain ⟨Ng, xg, hg⟩ := hQ.grid
  have hh := hg.scale.base.mesh.1
  have hmono : ∀ j ≤ lastLevel + 1, ∀ i ≤ j, Q.nd i ≤ Q.nd j := by
    intro j hj i hi
    induction j, hi using Nat.le_induction with
    | base => exact le_rfl
    | succ j hij ih => exact (ih (by omega)).trans (hQ.nodes.2.1 j (by omega)).le
  have hn0 : Q.n₀ < Q.nd 1 := hQ.nodes.1.trans_le (hmono 1 (by omega) 0 (by omega))
  have hk : Q.nd 1 < Q.nd (r + 1) :=
    (hQ.nodes.2.1 1 (by unfold lastLevel numOrd; omega)).trans_le
      (hmono (r + 1) (by omega) 2 (by unfold numOrd at hr; omega))
  have hkn : Q.nd (r + 1) ≤ n := (hmono _ le_rfl _ (by omega)).trans hQ.nodes.2.2.1.le
  have hstart : gridTime Q.g Q.n₀ = -(2 * Real.log H.h) := by
    have h1 := hg.start.2
    unfold physTime at h1; linarith
  have htime : ∀ m, gridTime Q.g (Q.nd m) - gridTime Q.g Q.n₀ = Q.t H m := by
    intro m; rw [hstart]; unfold AsmPath.t physTime; ring
  have ht1 : Q.t H (r + 1) = Q.τ r := hQ.times.2.2.2 r (by omega) hr'
  have hamp : Q.amp r = newAmp (Q.t H 1) (Q.τ r) := by
    unfold AsmPath.amp; rw [htime, htime, ht1]
  obtain ⟨a1, a2, a3⟩ := amp_lower hi hQ.times.2.1.1 hQ.times.2.1.2
    (show Q.t H 1 + 1 ≤ Q.τ r by linarith [hQ.times.2.1.2])
  rw [← hamp] at a1 a2 a3
  have hsite : ∀ j, Measurable[gridPast (Q.nd 1)] fun ω => Q.Y.site S ω j := by
    obtain ⟨St, hSt⟩ := hQ.centers
    exact fun j => (hSt.meas S j).1
  refine ⟨⟨⟨hk, hkn⟩, ⟨?_, a1⟩, ?_, fun j v => ?_, fun Ks => ?_⟩, a3, ?_⟩
  · change √(1 - Q.amp r ^ 2) ^ 2 + Q.amp r ^ 2 = 1
    rw [Real.sq_sqrt (by linarith)]; ring
  · change Measurable[gridPast (Q.nd 1)] fun ω x => Q.std H ω x
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (Q.nd 1)
    refine Measurable.of_eval fun x => Measurable.const_mul ?_ _
    have h1 := (measurable_pi_apply x).comp
      (Anderson2D.Stage.stp_gridX_measurable (Ωs := Ωs) (l := l) Q.g (1 / H.u) (le_refl (Q.nd 1)))
    have h2 := (measurable_pi_apply x).comp
      (Anderson2D.Stage.stp_gridX_measurable (Ωs := Ωs) (l := l) Q.g (1 / H.u) hn0.le)
    exact h1.sub h2
  · have h1 : Measurable fun c : Site l => sqPt c (Q.lateCell cc H r).side v :=
      measurable_of_countable _
    exact h1.comp (hsite j)
  · let hms : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (Q.nd 1)
    have h1 : {ω | (Q.secData cc K H r S x).keep ω = Ks} = ⋂ j : Fin (Q.Y.num S),
        {ω | (Q.lateCell cc H r).rad < torusDist (Q.Y.site S ω j) x ↔ j ∈ (Ks : Finset _)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      rw [Finset.ext_iff]
      refine forall_congr' fun j => ?_
      exact iff_congr (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ j))) Iff.rfl
    rw [h1]
    refine MeasurableSet.iInter fun j => ?_
    have h2 : Measurable fun ω => Q.Y.site S ω j := hsite j
    exact h2 (Set.toFinite {c : Site l | (Q.lateCell cc H r).rad < torusDist c x ↔
      j ∈ (Ks : Finset _)}).measurableSet
  · funext ω
    have h7 := stdNative_end Q.g (u := H.u) (h := H.h) (by linarith) hh hn0 hk hkn hstart ω
    dsimp only at h7
    have hstd : Q.std H ω = stdNative Q.g H.u H.h Q.n₀ (Q.nd 1) ω := by
      funext x; unfold AsmPath.std stdNative lateM; ring
    rw [h7, ← hstd]
    simp only [SecData.out, AsmPath.secData, AsmPath.amp]

/-- On usable realizations with the static tests the outputs are good on all kept squares, and the
squares are disjoint, §39 [sec:determinant]. -/
theorem good_of_usable (cc : ChartConst) (hcc : cc.Ok) (κ : ℝ) : ∃ u₀ : ℝ, 2 ≤ u₀ ∧
    ∀ (K : StageConst) (H : HostPar) (l kt n : ℕ) [NeZero l] [NeZero kt] (Ωs : Fin (n + 1) → Type)
    [∀ k, MeasurableSpace (Ωs k)] (Q : AsmPath l kt n Ωs) (𝒞 : SiteFam) (A₀ a ε N0 AF D : ℝ),
    u₀ ≤ H.u → Q.Ok K H A₀ κ 𝒞 a ε N0 AF D → ∀ r, numOrd < r → r ≤ lastLevel → ∀ S x,
      Q.Usable cc H κ 𝒞 S ∩ Q.lateTests cc H r ⊆
        (Q.secData cc K H r S x).good (flowTime H.u) (curveBd H.u) := by
  classical
  obtain ⟨u₁, h₁, H₁⟩ := secData_known cc hcc κ
  obtain ⟨u₂, h₂, H₂⟩ := cell_side_le cc hcc
  obtain ⟨u₃, h₃, H₃⟩ := density_square_row cc.Bc hcc.2.1
  obtain ⟨u₄, h₄, H₄⟩ := late_after
  refine ⟨max (max u₁ u₂) (max u₃ u₄), h₁.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro K H l kt n _ _ Ωs _ Q 𝒞 A₀ a ε N0 AF D hu hQ r hr hr' S x ω ⟨⟨hG, hU⟩, hL⟩
  simp only [max_le_iff] at hu
  obtain ⟨⟨u1, u2⟩, u3, u4⟩ := hu
  have hτ := H₄ _ u4 _ hQ.times.2.2.1 r hr
  have hi : 0 ≤ insertTime H.u := Real.rpow_nonneg (by linarith) _
  obtain ⟨hh, -, -, hhl⟩ := AsmPath.mesh_of_ok hQ
  have hside := H₂ H.u H.h H.d (Q.τ r) l u2 hh hhl (by linarith)
  have hout := (H₁ K H l kt n Ωs Q 𝒞 A₀ a ε N0 AF D u1 hQ r hr hr' S x).2.2
  refine ⟨?_, fun j _ => ?_⟩
  · intro j _ j' _ v v' h
    have hj : j = j' := by
      by_contra hjj
      by_cases hf : H.h < Real.exp (-sizeCut H.u)
      · have h1 := (hG.sep hf j j' hjj).1
        have h2 := (sqPt_inj hside (Q.Y.site S ω j)).2 v
        have h3 := (sqPt_inj hside (Q.Y.site S ω j')).2 v'
        have h4 : sqPt (Q.Y.site S ω j) (cc.cell H.u H.h H.d (Q.τ r)).side v =
          sqPt (Q.Y.site S ω j') (cc.cell H.u H.h H.d (Q.τ r)).side v' := h
        rw [← h4] at h3
        have h5 := torusDist_tri (Q.Y.site S ω j)
          (sqPt (Q.Y.site S ω j) (cc.cell H.u H.h H.d (Q.τ r)).side v) (Q.Y.site S ω j')
        have h5' := PathPoint.dist_symm
          (sqPt (Q.Y.site S ω j) (cc.cell H.u H.h H.d (Q.τ r)).side v) (Q.Y.site S ω j')
        have h6 : (cc.cell H.u H.h H.d (Q.τ r)).side ≤ 32 * locN cc.Bc H.u H.h (Q.τ r) + 1 := by
          unfold ChartConst.cell
          split_ifs
          · exact le_rfl
          · exact Nat.le_add_left 1 _
        have h7 : AndersonEdge.torusDist (Q.Y.site S ω j) (Q.Y.site S ω j') ≤
            32 * locN cc.Bc H.u H.h (Q.τ r) + 1 := by omega
        have h8 : (AndersonEdge.torusDist (Q.Y.site S ω j) (Q.Y.site S ω j') : ℝ) ≤
            32 * (locN cc.Bc H.u H.h (Q.τ r) : ℝ) + 6 := by
          have : (AndersonEdge.torusDist (Q.Y.site S ω j) (Q.Y.site S ω j') : ℝ) ≤
            32 * (locN cc.Bc H.u H.h (Q.τ r) : ℝ) + 1 := by exact_mod_cast h7
          linarith
        have h9 := (H₃ H.u H.h (Q.τ r) u3 hh hf.le (by linarith)).1
        have h10 := mul_le_mul_of_nonneg_left h8 hh.le
        linarith
      · have hc : cc.cell H.u H.h H.d (Q.τ r) = litCell (lateM H.u H.h (Q.τ r)) H.u := by
          unfold ChartConst.cell; exact dite_eq_right fun h => hf h.1
        have hp : ∀ (c : Site l) (n : ℕ) (v : Sq n), n = 1 → sqPt c n v = c := by
          intro c n v hn
          subst hn
          have h1 : v.1.val = 0 := by omega
          have h2 : v.2.val = 0 := by omega
          unfold sqPt
          rw [h1, h2]
          simp
        have hs1 : (cc.cell H.u H.h H.d (Q.τ r)).side = 1 := by rw [hc]; rfl
        have h4 : sqPt (Q.Y.site S ω j) (cc.cell H.u H.h H.d (Q.τ r)).side v =
          sqPt (Q.Y.site S ω j') (cc.cell H.u H.h H.d (Q.τ r)).side v' := h
        exact hjj (hG.inj ((hp (Q.Y.site S ω j) _ v hs1).symm.trans
          (h4.trans (hp (Q.Y.site S ω j') _ v' hs1))))
    subst hj
    exact ⟨rfl, (sqPt_inj hside (Q.Y.site S ω j)).1 h⟩
  · rw [hout]
    refine hL (Q.Y.site S ω j) ?_
    by_cases hf : H.h < Real.exp (-sizeCut H.u)
    · by_contra h
      exact hU hf j ⟨hf, r, hr, hr', hside, h⟩
    · have hc : cc.cell H.u H.h H.d (Q.τ r) = litCell (lateM H.u H.h (Q.τ r)) H.u := by
        unfold ChartConst.cell; exact dite_eq_right fun h => hf h.1
      have h1 : (cc.cell H.u H.h H.d (Q.τ r)).Ret = Set.univ := by rw [hc]; rfl
      change _ ∈ (cc.cell H.u H.h H.d (Q.τ r)).Ret
      rw [h1]
      exact Set.mem_univ _

/-- **(39.3) [eq:D10] on the path**: for every component `S`, late level `r` and site `x` of the
forcing, every event of the past at the late node on which the sites are usable and the static tests
hold satisfies the density comparison with the interval of radius `σ(1 + √σ)` and the rate `R_s`.
-/
theorem density_on_path (cc : ChartConst) (hcc : cc.Ok) {κ θ J cs : ℝ} (hκ : 0 < κ) (hθ : 0 < θ)
    (hJ : 1 ≤ J) (hcs : 0 < cs) (hJcs : (11 + 2 * J) * cs ≤ 1 / 2) : ∃ u₀ : ℝ, 2 ≤ u₀ ∧
    ∀ (K : StageConst) (H : HostPar) (l kt n : ℕ) [NeZero l] [NeZero kt] (Ωs : Fin (n + 1) → Type)
    [∀ k, MeasurableSpace (Ωs k)] (Q : AsmPath l kt n Ωs) (𝒞 : SiteFam) (A₀ a ε N0 AF D : ℝ),
    u₀ ≤ H.u → HostParams cs J (1 / 2) H.u H.T H.M H.d l → K.θ = θ →
    Q.Ok K H A₀ κ 𝒞 a ε N0 AF D → ∀ r, numOrd < r → r ≤ lastLevel → ∀ S x,
    ∀ E : Set (GridSpace (Site l) n Ωs), MeasurableSet[gridPast (Q.nd (r + 1))] E →
      E ⊆ Q.Usable cc H κ 𝒞 S ∩ Q.lateTests cc H r →
        DensityRow (gridMeasure Q.P) E (Q.sections cc K H r S x) (wideDev (varDev H.u))
          (testRate H.u θ (r - numOrd)) := by
  classical
  obtain ⟨u₁, h₁, H₁⟩ := secData_known cc hcc κ
  obtain ⟨u₂, h₂, H₂⟩ := good_of_usable cc hcc κ
  obtain ⟨u₃, h₃, H₃⟩ := cell_ok cc hcc
  obtain ⟨u₄, h₄, H₄⟩ := loss_row hκ hθ
  obtain ⟨u₅, h₅, H₅⟩ := list_count_row (κ := κ) hJ hcs hJcs
  obtain ⟨u₇, h₇, H₇⟩ := late_after
  refine ⟨max (max (max u₁ u₂) (max u₃ u₄)) (max u₅ u₇),
    h₁.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))), ?_⟩
  intro K H l kt n _ _ Ωs _ Q 𝒞 A₀ a ε N0 AF D hu hH hKθ hQ r hr hr' S x E hE hEs
  simp only [max_le_iff] at hu
  obtain ⟨⟨⟨u1, u2⟩, u3, u4⟩, u5, u7⟩ := hu
  obtain ⟨m1, m2, m3, -⟩ := AsmPath.mesh_of_ok hQ
  obtain ⟨hK, hamp, -⟩ := H₁ K H l kt n Ωs Q 𝒞 A₀ a ε N0 AF D u1 hQ r hr hr' S x
  have hτ := H₇ _ u7 _ hQ.times.2.2.1 r hr
  have hi : 0 ≤ insertTime H.u := Real.rpow_nonneg (by linarith) _
  have hcount : ∀ ω ∈ E, (Q.Y.num S : ℝ) ≤ Real.exp (κ * (sizeCut H.u + Real.log H.u)) :=
    fun ω hω => (hEs hω).1.1.count
  have hrow := grid_row Q.P (Q.secData cc K H r S x) hK
    (H₃ H.u H.h H.d (Q.τ r) u3 m1 m2 m3 (by linarith)) hE
    (fun ω hω => H₂ K H l kt n Ωs Q 𝒞 A₀ a ε N0 AF D u2 hQ r hr hr' S x (hEs hω))
    (fun ⟨ω, hω⟩ => by
      have h1 := (H₅ _ _ _ _ _ u5 hH).1
      have h2 := hcount ω hω
      have h3 : (2 * (Q.Y.num S : ℝ)) ≤ (l : ℝ) ^ 2 := by linarith
      exact_mod_cast h3)
    (fun ω hω => by
      have h1 : (((Q.secData cc K H r S x).keep ω).card : ℝ) ≤ Q.Y.num S := by
        have h2 := Finset.card_le_univ ((Q.secData cc K H r S x).keep ω)
        rw [Fintype.card_fin] at h2
        exact_mod_cast h2
      have h2 := H₄ _ u4 _ (h1.trans (hcount ω hω)) (Q.amp r) hK.unit.2 hamp (r - numOrd) (by
        unfold lastLevel at hr'; omega)
      rw [← hKθ] at h2
      exact h2)
  rw [← hKθ]
  exact hrow

variable {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
  [∀ k, MeasurableSpace (Ωs k)]

/-- The point `ω` of the section through the anchor `ω₀`, §39.2 [inw:33.2]: the same past at `i`,
the same native field off the kept squares, the shift `x_j = ξ_j + X^{(1)}_j + X^{(2)}_j` of (39.3)
[eq:D10] with `|ξ_j| ≤ σ` and `|x_j| ≤ 3σ`, and on every kept square the point change `x_j` at the
site of the label, (39.2) [eq:D9]: up to `e^{−a₀U}` for the boundary matrix and the row in the fine
case, exactly in the literal case. -/
structure TwoPoints (Q : AsmPath l kt n Ωs) (cc : ChartConst) (K : StageConst) (H : HostPar) (r : ℕ)
    (S : Finset (TileIndex kt kt)) (x : Site l) (ω₀ ω : GridSpace (Site l) n Ωs) : Prop where
  /-- The past at `i` is the same. -/
  past : ∀ G : Set (GridSpace (Site l) n Ωs), MeasurableSet[gridPast (Q.nd 1)] G →
    (ω ∈ G ↔ ω₀ ∈ G)
  /-- The native field is the same off the kept squares. -/
  off : ∀ i, (∀ j ∈ (Q.secData cc K H r S x).keep ω₀, ∀ v,
      (Q.secData cc K H r S x).pt ω₀ j v ≠ i) →
    nativeX Q.g (1 / H.u) Q.n₀ (Q.nd (r + 1)) ω i = nativeX Q.g (1 / H.u) Q.n₀ (Q.nd (r + 1)) ω₀ i
  /-- (39.3) [eq:D10]: the parts of the effective shift. -/
  split : ∀ i, (Q.secData cc K H r S x).eff ω₀ ω ((Q.secData cc K H r S x).lab ω₀ i) =
    (Q.secData cc K H r S x).V ω₀ ((Q.secData cc K H r S x).lab ω₀ i) +
      ((Q.sections cc K H r S x).shift ω₀ ω).1 i + ((Q.sections cc K H r S x).shift ω₀ ω).2 i
  /-- The sizes. -/
  size : ∀ j ∈ (Q.secData cc K H r S x).keep ω₀, |(Q.secData cc K H r S x).V ω₀ j| ≤ varDev H.u ∧
    |(Q.secData cc K H r S x).eff ω₀ ω j| ≤ 3 * varDev H.u
  /-- The fine case: the boundary matrix and the row on every kept square. -/
  fine : H.h < Real.exp (-sizeCut H.u) → ∀ j ∈ (Q.secData cc K H r S x).keep ω₀, ∃ t : ℝ,
    |t| ≤ flowTime H.u ∧
    (Q.secData cc K H r S x).out ω ∘ (Q.secData cc K H r S x).pt ω₀ j =
      (Q.lateCell cc H r).Φ t
        ((Q.secData cc K H r S x).out ω₀ ∘ (Q.secData cc K H r S x).pt ω₀ j) ∧
    (Q.secData cc K H r S x).eff ω₀ ω j = (Q.lateCell cc H r).x t
        ((Q.secData cc K H r S x).out ω₀ ∘ (Q.secData cc K H r S x).pt ω₀ j) ∧
    PairOk (lateM H.u H.h (Q.τ r)) H.d (Real.exp (-(cc.a₀ * precU H.u)))
      (flowTime H.u * cellBd H.u) (Q.lateCell cc H r) t
        ((Q.secData cc K H r S x).out ω₀ ∘ (Q.secData cc K H r S x).pt ω₀ j)
  /-- The literal case: the native field at the site of a kept label changes by `x_j`. -/
  literal : Real.exp (-sizeCut H.u) ≤ H.h → ∀ j ∈ (Q.secData cc K H r S x).keep ω₀,
    nativeX Q.g (1 / H.u) Q.n₀ (Q.nd (r + 1)) ω (Q.Y.site S ω₀ j) =
      nativeX Q.g (1 / H.u) Q.n₀ (Q.nd (r + 1)) ω₀ (Q.Y.site S ω₀ j) +
        (Q.secData cc K H r S x).eff ω₀ ω j

/-- **Two points of a section**, §39.2 [inw:33.2]: every point of the section through a usable
anchor with the static tests has the relation `TwoPoints` to the anchor. -/
theorem two_points (cc : ChartConst) (hcc : cc.Ok) (κ : ℝ) : ∃ u₀ : ℝ, 2 ≤ u₀ ∧
    ∀ (K : StageConst) (H : HostPar)
    (l kt n : ℕ) [NeZero l] [NeZero kt] (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
    (Q : AsmPath l kt n Ωs) (𝒞 : SiteFam) (A₀ a ε N0 AF D : ℝ), u₀ ≤ H.u →
    Q.Ok K H A₀ κ 𝒞 a ε N0 AF D →
    ∀ r, numOrd < r → r ≤ lastLevel → ∀ S x,
    ∀ ω₀ ∈ Q.Usable cc H κ 𝒞 S ∩ Q.lateTests cc H r, ∀ ω ∈ (Q.sections cc K H r S x).sec ω₀,
      TwoPoints Q cc K H r S x ω₀ ω := by
  classical
  obtain ⟨u₁₁, -, HO⟩ := hcc.2.2
  obtain ⟨u₁, h₁, H₁⟩ := secData_known cc hcc κ
  obtain ⟨u₂, h₂, H₂⟩ := good_of_usable cc hcc κ
  obtain ⟨u₃, h₃, H₃⟩ := cell_ok cc hcc
  obtain ⟨u₇, h₇, H₇⟩ := late_after
  obtain ⟨Cg, hCg, HP⟩ := chart_pair
  obtain ⟨u₈, h₈, H₈⟩ := cell_row cc.Bc cc.C Cg
  obtain ⟨u₉, h₉, H₉⟩ := chart_angle cc.C cc.C₁
  refine ⟨max (max (max u₁ u₂) (max u₃ u₇)) (max (max u₈ u₉) u₁₁),
    h₁.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))), ?_⟩
  intro K H l kt n _ _ Ωs _ Q 𝒞 A₀ a ε N0 AF D hu hQ r hr hr' S x ω₀ hω₀ ω hω
  simp only [max_le_iff] at hu
  obtain ⟨⟨⟨u1, u2⟩, u3, u7⟩, ⟨u8, u9⟩, u11⟩ := hu
  obtain ⟨m1, m2, m3, -⟩ := AsmPath.mesh_of_ok hQ
  obtain ⟨hK, hamp, hout⟩ := H₁ K H l kt n Ωs Q 𝒞 A₀ a ε N0 AF D u1 hQ r hr hr' S x
  have hτ := H₇ _ u7 _ hQ.times.2.2.1 r hr
  have hi : 0 ≤ insertTime H.u := Real.rpow_nonneg (by linarith) _
  have hcell := H₃ H.u H.h H.d (Q.τ r) u3 m1 m2 m3 (by linarith)
  obtain ⟨hap, hgood⟩ := H₂ K H l kt n Ωs Q 𝒞 A₀ a ε N0 AF D u2 hQ r hr hr' S x hω₀
  obtain ⟨⟨z, f, hzf⟩, hmove, -⟩ := hω
  have hσ : 0 ≤ varDev H.u := (Real.exp_pos _).le
  have hσu : (Q.secData cc K H r S x).σ = varDev H.u := rfl
  have hV : ∀ ω j, |(Q.secData cc K H r S x).V ω j| ≤ varDev H.u := by
    intro ω j
    unfold SecData.V
    rw [hσu, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hdiff : ∀ j, |(Q.secData cc K H r S x).V ω j - (Q.secData cc K H r S x).V ω₀ j| ≤
      flowTime H.u := by
    intro j
    have h1 := abs_sub ((Q.secData cc K H r S x).V ω j) ((Q.secData cc K H r S x).V ω₀ j)
    have h2 := hV ω j
    have h3 := hV ω₀ j
    unfold flowTime
    linarith
  -- the field of a kept square
  have hsq : ∀ j ∈ (Q.secData cc K H r S x).keep ω₀,
      (Q.secData cc K H r S x).out ω ∘ (Q.secData cc K H r S x).pt ω₀ j =
        (Q.lateCell cc H r).Φ ((Q.secData cc K H r S x).V ω j - (Q.secData cc K H r S x).V ω₀ j)
          ((Q.secData cc K H r S x).out ω₀ ∘ (Q.secData cc K H r S x).pt ω₀ j) := by
    intro j hj
    rw [hmove]
    exact (patchMove_spec hap _ _).1 j hj
  have hdom : ∀ j ∈ (Q.secData cc K H r S x).keep ω₀,
      (Q.secData cc K H r S x).out ω₀ ∘ (Q.secData cc K H r S x).pt ω₀ j ∈
        (cc.cell H.u H.h H.d (Q.τ r)).Dom := fun j hj => (hgood j hj).1
  obtain ⟨Ng, xg, hg⟩ := hQ.grid
  have htime : gridTime Q.g (Q.nd (r + 1)) - gridTime Q.g Q.n₀ = Q.τ r := by
    have h1 := hg.start.2
    have h2 := hQ.times.2.2.2 r (by omega) hr'
    unfold AsmPath.t physTime at h2
    unfold physTime at h1
    linarith
  have hM : 0 < lateM H.u H.h (Q.τ r) := by
    have h1 : Real.exp (-(Q.τ r)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    unfold lateM
    have h2 : 0 < 1 - Real.exp (-(Q.τ r)) := by linarith
    have h3 : 0 < H.u := by linarith
    positivity
  have hnat : ∀ ω i, nativeX Q.g (1 / H.u) Q.n₀ (Q.nd (r + 1)) ω i =
      (√(lateM H.u H.h (Q.τ r)))⁻¹ * (Q.secData cc K H r S x).out ω i := by
    intro ω i
    rw [hout]
    unfold stdNative
    rw [htime, inv_mul_cancel_left₀ (Real.sqrt_pos.2 hM).ne']
  refine ⟨fun G hG => ?_, fun i hi' => ?_, fun i => ?_, fun j hj => ⟨hV ω₀ j, ?_⟩,
    fun hf j hj => ?_, fun hl j hj => ?_⟩
  · rw [hzf]
    exact (pathRow_setLast_past hG _ f).trans (pathRow_setEnd_past hG ω₀ z)
  · rw [hnat, hnat, hmove, (patchMove_spec hap _ _).2 i hi']
  · change (Q.secData cc K H r S x).eff ω₀ ω _ = (Q.secData cc K H r S x).V ω₀ _ +
      ((Q.secData cc K H r S x).eff ω₀ ω _ - (Q.secData cc K H r S x).V ω₀ _ -
        (Q.secData cc K H r S x).small ω _) + (Q.secData cc K H r S x).small ω _
    ring
  · have h1 := hcell.shift _ (hdom j hj)
    have h2 := h1.lip 0 _ (by simpa using (abs_nonneg _).trans (hdiff j)) (hdiff j)
    rw [h1.zero, add_zero, sub_zero, sub_zero] at h2
    replace h2 : |(cc.cell H.u H.h H.d (Q.τ r)).x
        ((Q.secData cc K H r S x).V ω j - (Q.secData cc K H r S x).V ω₀ j)
        ((Q.secData cc K H r S x).out ω₀ ∘ (Q.secData cc K H r S x).pt ω₀ j) +
      ((Q.secData cc K H r S x).V ω j - (Q.secData cc K H r S x).V ω₀ j)| ≤
        flowTime H.u * cellBd H.u *
          |(Q.secData cc K H r S x).V ω j - (Q.secData cc K H r S x).V ω₀ j| := h2
    have h3 := (H₈ H.u H.h (Q.τ r) u8 m1 (by linarith)).2.1
    have h4 : |(Q.secData cc K H r S x).V ω j - (Q.secData cc K H r S x).V ω₀ j| ≤
        2 * varDev H.u := by
      have h1 := abs_sub ((Q.secData cc K H r S x).V ω j) ((Q.secData cc K H r S x).V ω₀ j)
      linarith [hV ω j, hV ω₀ j]
    have h5 : flowTime H.u * cellBd H.u *
        |(Q.secData cc K H r S x).V ω j - (Q.secData cc K H r S x).V ω₀ j| ≤
          1 / 16 * (2 * varDev H.u) :=
      mul_le_mul (by linarith) h4 (abs_nonneg _) (by norm_num)
    have h6 := abs_sub_abs_le_abs_sub ((cc.cell H.u H.h H.d (Q.τ r)).x
      ((Q.secData cc K H r S x).V ω j - (Q.secData cc K H r S x).V ω₀ j)
        ((Q.secData cc K H r S x).out ω₀ ∘ (Q.secData cc K H r S x).pt ω₀ j))
      (-((Q.secData cc K H r S x).V ω j - (Q.secData cc K H r S x).V ω₀ j))
    rw [sub_neg_eq_add, abs_neg] at h6
    have h7 : |(cc.cell H.u H.h H.d (Q.τ r)).x
        ((Q.secData cc K H r S x).V ω j - (Q.secData cc K H r S x).V ω₀ j)
        ((Q.secData cc K H r S x).out ω₀ ∘ (Q.secData cc K H r S x).pt ω₀ j)| ≤ 3 * varDev H.u := by
      linarith
    exact h7
  · refine ⟨_, hdiff j, hsq j hj, rfl, ?_⟩
    have hne : Nonempty (cc.At H.u H.h H.d (Q.τ r)) :=
      HO H.u H.h H.d (Q.τ r) u11 m1 hf.le m2 m3 (by linarith)
    have hc : cc.cell H.u H.h H.d (Q.τ r) = hne.some.cell := by
      unfold ChartConst.cell; exact dite_eq_left ⟨hf, hne⟩
    have h1 := H₈ H.u H.h (Q.τ r) u8 m1 (by linarith)
    have h2 := HP hne.some (H₉ H.u u9).1 (h1.2.2.1 m2) h1.2.1
    rw [← hc] at h2
    exact h2 _ (hdom j hj) _ (hdiff j)
  · have hc : cc.cell H.u H.h H.d (Q.τ r) = litCell (lateM H.u H.h (Q.τ r)) H.u := by
      unfold ChartConst.cell; exact dite_eq_right fun h => absurd h.1 (not_lt.2 hl)
    rw [hnat, hnat]
    exact pathRow_lit_change hM hc _ _ _ _ (hsq j hj)

/-- Which labels a section keeps, §39 [sec:determinant]: the number of kept labels is that of the
component up to one, and no kept square contains the site of the forcing or a neighbour of it. -/
theorem keep_spec (cc : ChartConst) (hcc : cc.Ok) (κ : ℝ) : ∃ u₀ : ℝ, 2 ≤ u₀ ∧
    ∀ (K : StageConst) (H : HostPar) (l kt n : ℕ) [NeZero l] [NeZero kt] (Ωs : Fin (n + 1) → Type)
    [∀ k, MeasurableSpace (Ωs k)] (Q : AsmPath l kt n Ωs) (𝒞 : SiteFam) (A₀ a ε N0 AF D : ℝ),
    u₀ ≤ H.u → Q.Ok K H A₀ κ 𝒞 a ε N0 AF D → ∀ r, numOrd < r → r ≤ lastLevel → ∀ S x,
    ∀ ω ∈ Q.Usable cc H κ 𝒞 S,
      Q.Y.num S ≤ (Q.sections cc K H r S x).num ω + 1 ∧
      (Q.sections cc K H r S x).num ω ≤ Q.Y.num S ∧
      ∀ j ∈ (Q.secData cc K H r S x).keep ω, Q.Y.site S ω j ≠ x ∧
        (H.h < Real.exp (-sizeCut H.u) → ∀ v,
          2 ≤ torusDist ((Q.secData cc K H r S x).pt ω j v) x) := by
  classical
  obtain ⟨u₁₁, -, HO⟩ := hcc.2.2
  obtain ⟨u₂, h₂, H₂⟩ := cell_side_le cc hcc
  obtain ⟨u₃, h₃, H₃⟩ := density_square_row cc.Bc hcc.2.1
  obtain ⟨u₄, h₄, H₄⟩ := late_after
  refine ⟨max u₂ (max u₃ (max u₄ u₁₁)), h₂.trans (le_max_left _ _), ?_⟩
  intro K H l kt n _ _ Ωs _ Q 𝒞 A₀ a ε N0 AF D hu hQ r hr hr' S x ω ⟨hG, hU⟩
  simp only [max_le_iff] at hu
  obtain ⟨u2, u3, u4, u11⟩ := hu
  have hτ := H₄ _ u4 _ hQ.times.2.2.1 r hr
  have hi : 0 ≤ insertTime H.u := Real.rpow_nonneg (by linarith) _
  obtain ⟨hh, hlog, hd, hhl⟩ := AsmPath.mesh_of_ok hQ
  have hside := H₂ H.u H.h H.d (Q.τ r) l u2 hh hhl (by linarith)
  -- the reach and the side of the square
  have hrs : (cc.cell H.u H.h H.d (Q.τ r)).side / 2 ≤ (cc.cell H.u H.h H.d (Q.τ r)).rad ∧
      (H.h < Real.exp (-sizeCut H.u) → Nonempty (cc.At H.u H.h H.d (Q.τ r)) →
        (cc.cell H.u H.h H.d (Q.τ r)).rad = (cc.cell H.u H.h H.d (Q.τ r)).side / 2 + 2 ) ∧
      (cc.cell H.u H.h H.d (Q.τ r)).rad ≤ 16 * locN cc.Bc H.u H.h (Q.τ r) + 2 ∧
      (¬ H.h < Real.exp (-sizeCut H.u) → (cc.cell H.u H.h H.d (Q.τ r)).rad = 0) := by
    unfold ChartConst.cell
    split_ifs with hc
    · refine ⟨?_, fun _ _ => ?_, le_rfl, fun h => absurd hc.1 h⟩
      · change (32 * locN cc.Bc H.u H.h (Q.τ r) + 1) / 2 ≤ 16 * locN cc.Bc H.u H.h (Q.τ r) + 2
        omega
      · change 16 * locN cc.Bc H.u H.h (Q.τ r) + 2 = (32 * locN cc.Bc H.u H.h (Q.τ r) + 1) / 2 + 2
        omega
    · exact ⟨show 1 / 2 ≤ 0 by norm_num, fun h1 h2 => absurd ⟨h1, h2⟩ hc, Nat.zero_le _,
        fun _ => rfl⟩
  have hnum : (Q.sections cc K H r S x).num ω = (Finset.univ.filter fun j =>
      (Q.lateCell cc H r).rad < torusDist (Q.Y.site S ω j) x).card := rfl
  have hcard : (Finset.univ.filter fun j : Fin (Q.Y.num S) =>
      ¬ (Q.lateCell cc H r).rad < torusDist (Q.Y.site S ω j) x).card ≤ 1 := by
    refine Finset.card_le_one.2 fun i hi' j hj => ?_
    have h1 := not_lt.1 (Finset.mem_filter.1 hi').2
    have h2 := not_lt.1 (Finset.mem_filter.1 hj).2
    change _ ≤ (cc.cell H.u H.h H.d (Q.τ r)).rad at h1 h2
    have h3 := torusDist_tri (Q.Y.site S ω i) x (Q.Y.site S ω j)
    have h4 := PathPoint.dist_symm x (Q.Y.site S ω j)
    by_contra hij
    by_cases hf : H.h < Real.exp (-sizeCut H.u)
    · have h5 := (hG.sep hf i j hij).1
      have h6 := (H₃ H.u H.h (Q.τ r) u3 hh hf.le (by linarith)).1
      have h7 : AndersonEdge.torusDist (Q.Y.site S ω i) (Q.Y.site S ω j) ≤
          32 * locN cc.Bc H.u H.h (Q.τ r) + 6 := by have := hrs.2.2.1; omega
      have h8 : (AndersonEdge.torusDist (Q.Y.site S ω i) (Q.Y.site S ω j) : ℝ) ≤
          32 * (locN cc.Bc H.u H.h (Q.τ r) : ℝ) + 6 := by exact_mod_cast h7
      have h9 := mul_le_mul_of_nonneg_left h8 hh.le
      linarith
    · have h5 := hrs.2.2.2 hf
      have h6 : AndersonEdge.torusDist (Q.Y.site S ω i) (Q.Y.site S ω j) = 0 := by omega
      exact hij (hG.inj (pathRow_dist_zero h6))
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (Q.Y.num S))))
    (fun j => (Q.lateCell cc H r).rad < torusDist (Q.Y.site S ω j) x)
  rw [Finset.card_univ, Fintype.card_fin] at hsum
  refine ⟨by omega, by omega, fun j hj => ?_⟩
  have hj' : (cc.cell H.u H.h H.d (Q.τ r)).rad < torusDist (Q.Y.site S ω j) x :=
    (Finset.mem_filter.1 hj).2
  refine ⟨fun h => ?_, fun hf v => ?_⟩
  · rw [h, PathPoint.dist_self] at hj'
    exact absurd hj' (Nat.not_lt_zero _)
  · have hne : Nonempty (cc.At H.u H.h H.d (Q.τ r)) :=
      HO H.u H.h H.d (Q.τ r) u11 hh hf.le hlog hd (by linarith)
    have h1 := hrs.2.1 hf hne
    have h2 := (sqPt_inj hside (Q.Y.site S ω j)).2 v
    have h3 := torusDist_tri (Q.Y.site S ω j)
      (sqPt (Q.Y.site S ω j) (cc.cell H.u H.h H.d (Q.τ r)).side v) x
    change 2 ≤ AndersonEdge.torusDist
      (sqPt (Q.Y.site S ω j) (cc.cell H.u H.h H.d (Q.τ r)).side v) x
    omega

end AndersonEdge
