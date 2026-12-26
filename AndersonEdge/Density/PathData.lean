module

public import AndersonEdge.Assembly.Late
public import AndersonEdge.Centers.Native
public import AndersonEdge.Density.ChartCell
public import AndersonEdge.Density.GridRow
public import AndersonEdge.Density.Rows

/-!
# The anchored coordinates on the path

§39 [sec:determinant] on the path of the inward schedule: the square of a late time in the fine
and in
the literal case, the tests of the charts as a rule of §36.1 [inw:30.1], and the data of the
sections for a component `S`, a late round `r` and a site `x` of the forcing.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial Anderson2D.Forest
open AndersonEdge.Lower AndersonEdge.Chart

noncomputable section

namespace AndersonEdge

/-- The constants of the charts of all late times: the accuracy `a₀`, the lattice power, and the
constants of Proposition 23 [pr:chart], in the order of §36.1 [inw:30.1]. -/
structure ChartConst where
  /-- The accuracy. -/
  a₀ : ℝ
  /-- The lattice power. -/
  Bc : ℝ
  /-- The constant of the powers `U^C`. -/
  C : ℝ
  /-- The constant of the radius of the rotations. -/
  C₁ : ℝ
  /-- The constant of the rank of the sketch. -/
  Cr : ℝ
  /-- The constant of the test (29.3) [eq:P28]. -/
  Cp : ℝ

/-- The charts of the time `t` on a host. -/
abbrev ChartConst.At (cc : ChartConst) (u h d t : ℝ) : Type :=
  CenterChart cc.a₀ cc.C cc.C₁ cc.Cp 11 (precU u) (lateM u h t) d (locN cc.Bc u h t)
    (sketchRank cc.Cr (precU u) (locN cc.Bc u h t))

/-- The charts exist for all late times on every host with `u` large, §36.1 [inw:30.1]. -/
def ChartConst.Ok (cc : ChartConst) : Prop :=
  1 < cc.a₀ ∧ 3 ≤ cc.Bc ∧ ∃ u₀ : ℝ, 2 ≤ u₀ ∧ ∀ u h d t : ℝ, u₀ ≤ u → 0 < h →
    h ≤ Real.exp (-sizeCut u) → 1 + Real.log (1 / h) ≤ 8 * u → |d| ≤ h ^ 2 → 1 ≤ t →
      Nonempty (cc.At u h d t)

/-- The constants exist for every accuracy `a₀ > 1` and every lower bound `B₂` of the lattice power,
from the choice of the charts in §36.1 [inw:30.1] with `D₀ = 11`. -/
theorem chartConst_exists (a₀ B₂ : ℝ) (ha : 1 < a₀) :
    ∃ cc : ChartConst, cc.a₀ = a₀ ∧ B₂ ≤ cc.Bc ∧ cc.Ok := by
  obtain ⟨B, C, C₁, Cr, Cp, hB, hB₂, -, u₀, h2, h⟩ := center_charts a₀ 11 B₂ ha (by norm_num)
  exact ⟨⟨a₀, B, C, C₁, Cr, Cp⟩, rfl, hB₂, ha, hB, u₀, h2, h⟩

open Classical in
/-- The square of a late time `t`: that of the chart in the fine case, one site in the literal case
`log(1/h) ≤ H₀`, §39.1 [inw:33.1]. -/
def ChartConst.cell (cc : ChartConst) (u h d t : ℝ) : FlowCell :=
  if hc : h < Real.exp (-sizeCut u) ∧ Nonempty (cc.At u h d t) then hc.2.some.cell
  else litCell (lateM u h t) u

/-- The square of a late time is not longer than the torus, whose scaled side is at least two. -/
theorem cell_side_le (cc : ChartConst) (hcc : cc.Ok) : ∃ u₀ : ℝ, 2 ≤ u₀ ∧ ∀ (u h d t : ℝ) (l : ℕ),
    u₀ ≤ u → 0 < h → 2 ≤ h * l → 1 ≤ t → (cc.cell u h d t).side ≤ l := by
  obtain ⟨-, hB, -⟩ := hcc
  obtain ⟨u₁, h₁, H₁⟩ := density_square_row cc.Bc hB
  refine ⟨u₁, h₁, fun u h d t l hu hpos hl ht => ?_⟩
  have hl0 : 0 < l := by
    rcases Nat.eq_zero_or_pos l with h | h
    · subst h; norm_num at hl
    · exact h
  unfold ChartConst.cell
  split_ifs with hc
  · obtain ⟨h2, -⟩ := H₁ u h t hu hpos hc.1.le ht
    have h3 : Real.exp (-listCost u) ≤ 1 := by
      have : 0 ≤ listCost u := by have : 2 ≤ u := h₁.trans hu; unfold listCost; positivity
      exact Real.exp_le_one_iff.2 (by linarith)
    have h5 : h * (32 * (locN cc.Bc u h t : ℝ) + 6) < h * l := by linarith
    have h6 := lt_of_mul_lt_mul_left h5 hpos.le
    have h7 : (((32 * locN cc.Bc u h t + 1 : ℕ) : ℝ)) ≤ l := by push_cast; linarith
    exact_mod_cast h7
  · exact hl0

/-- The bounds of the square of a late time in both cases, for the times `|t| ≤ 3σ`. -/
theorem cell_ok (cc : ChartConst) (hcc : cc.Ok) : ∃ u₀ : ℝ, 2 ≤ u₀ ∧ ∀ u h d t : ℝ, u₀ ≤ u →
    0 < h → 1 + Real.log (1 / h) ≤ 8 * u → |d| ≤ h ^ 2 → 1 ≤ t →
      (cc.cell u h d t).Ok (flowTime u) (cellBd u) := by
  obtain ⟨-, -, u₁, -, H₁⟩ := hcc
  obtain ⟨Cg, -, H₂⟩ := chart_cell_ok
  obtain ⟨u₃, h₃, H₃⟩ := cell_row cc.Bc cc.C Cg
  obtain ⟨u₄, -, H₄⟩ := chart_angle cc.C cc.C₁
  refine ⟨max u₁ (max u₃ u₄), h₃.trans ((le_max_left _ _).trans (le_max_right _ _)), ?_⟩
  intro u h d t hu hh hlog hd ht
  simp only [max_le_iff] at hu
  obtain ⟨u1, u3, u4⟩ := hu
  obtain ⟨r1, r2, r3, r4⟩ := H₃ u h t u3 hh ht
  have hρ : 0 ≤ flowTime u := by unfold flowTime varDev; positivity
  unfold ChartConst.cell
  split_ifs with hc
  · exact H₂ hc.2.some hρ (H₄ u u4).1 r1 (r3 hlog) r2
  · have h5 : Real.exp (-sizeCut u) ≤ h := by
      by_contra h6
      exact hc ⟨not_le.1 h6, H₁ u h d t u1 hh (not_le.1 h6).le hlog hd ht⟩
    exact litCell_ok hρ (r4 h5).1 (r4 h5).2

/-- **The tests of the charts as a rule of §36.1 [inw:30.1]**: in the fine case the field at `i` on
the square about `c` is retained for every late time. The rule has no lists. -/
def chartRule (cc : ChartConst) : ListRule where
  κ := 1
  fam _ _ := ∅
  bad H τ l c := {X | H.h < Real.exp (-sizeCut H.u) ∧ ∃ r, numOrd < r ∧ r ≤ lastLevel ∧
    (cc.cell H.u H.h H.d (τ r)).side ≤ l ∧
      X ∘ sqPt c (cc.cell H.u H.h H.d (τ r)).side ∉ (cc.cell H.u H.h H.d (τ r)).Ret}

/-- The coordinates of the standard Gaussian field at some of the sites are a standard Gaussian
field. -/
private theorem pathData_restrict {ι κ : Type} [Fintype ι] [Fintype κ] {e : κ → ι}
    (he : Function.Injective e) :
    MeasurePreserving (fun x : ι → ℝ => x ∘ e) (stdGauss ι) (stdGauss κ) := by
  classical
  have hm : Measurable fun x : ι → ℝ => x ∘ e := Measurable.of_eval fun v => measurable_pi_apply _
  have hi := ProbabilityTheory.iIndepFun_pi (μ := fun _ : ι => ProbabilityTheory.gaussianReal 0 1)
    (X := fun _ x => x) fun _ => aemeasurable_id
  have h1 := (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
    (fun v : κ => (measurable_pi_apply (e v)).aemeasurable)).1 (hi.precomp he)
  have h2 : (fun v : κ => (Measure.pi fun _ : ι => ProbabilityTheory.gaussianReal 0 1).map
      fun x => x (e v)) = fun _ => ProbabilityTheory.gaussianReal 0 1 := funext fun v =>
    (measurePreserving_eval (fun _ : ι => ProbabilityTheory.gaussianReal 0 1) (e v)).map_eq
  exact ⟨hm, h1.trans (congrArg Measure.pi h2)⟩

/-- The rule of the tests is admissible, §36.1 [inw:30.1]. -/
theorem chartRule_ok (cc : ChartConst) (hcc : cc.Ok) : (chartRule cc).Ok := by
  classical
  obtain ⟨u₁, h₁, H₁⟩ := density_square_row cc.Bc hcc.2.1
  obtain ⟨u₂, h₂, H₂⟩ := late_after
  have hL : Filter.Tendsto listCost Filter.atTop Filter.atTop := by
    unfold listCost; exact tendsto_rpow_atTop (by unfold fineExp; norm_num)
  obtain ⟨u₃, H₃⟩ := Filter.eventually_atTop.1 (hL.eventually_ge_atTop 150)
  have hκ : (chartRule cc).κ = 1 := by simp only [chartRule]
  refine ⟨hκ.ge, max u₁ (max u₂ u₃), fun H l _ hu => ?_⟩
  simp only [max_le_iff] at hu
  obtain ⟨u1, u2, u3⟩ := hu
  refine ⟨fun s hs => absurd hs (Set.notMem_empty s), fun s hs => absurd hs (Set.notMem_empty s),
    fun ρ _ x₀ k => ?_, fun τ hτ hf c => ?_⟩
  · have h : {s ∈ (chartRule cc).fam H l | s.1 = k ∧ s.Near H.h (H.u ^ ρ) x₀} = ∅ :=
      Set.eq_empty_of_forall_notMem fun s hs => Set.notMem_empty s hs.1
    rw [h]
    exact ⟨Set.finite_empty, by rw [Set.ncard_empty, Nat.cast_zero]; exact (Real.exp_pos _).le⟩
  have hh : 0 < H.h := Real.exp_pos _
  have hret : ∀ t, MeasurableSet (cc.cell H.u H.h H.d t).Ret ∧
      stdGauss (Sq (cc.cell H.u H.h H.d t).side) (cc.cell H.u H.h H.d t).Retᶜ ≤
        ENNReal.ofReal (3 * precU H.u ^ (-(11 : ℝ))) ∧
      (cc.cell H.u H.h H.d t).side ≤ 32 * locN cc.Bc H.u H.h t + 1 := by
    intro t
    by_cases hc : H.h < Real.exp (-sizeCut H.u) ∧ Nonempty (cc.At H.u H.h H.d t)
    · have hD : cc.cell H.u H.h H.d t = hc.2.some.cell := by
        unfold ChartConst.cell; exact dite_eq_left hc
      rw [hD]
      have m1 : Measurable fun X : Sq (32 * locN cc.Bc H.u H.h t + 1) → ℝ => (X, hc.2.some.Y) := by
        fun_prop
      exact ⟨m1 hc.2.some.map.meas_ret, hc.2.some.ret_fail, le_rfl⟩
    · have hD : cc.cell H.u H.h H.d t = litCell (lateM H.u H.h t) H.u := by
        unfold ChartConst.cell; exact dite_eq_right hc
      rw [hD]
      refine ⟨MeasurableSet.univ, ?_, Nat.le_add_left 1 _⟩
      have h0 : (litCell (lateM H.u H.h t) H.u).Ret = Set.univ := by simp only [litCell]
      rw [h0, Set.compl_univ, measure_empty]
      exact zero_le
  have p1 : ∀ m, Measurable fun y : Site l → ℝ => y ∘ sqPt c m := fun m =>
    Measurable.of_eval fun v => measurable_pi_apply (sqPt c m v)
  have hone : ∀ t, (cc.cell H.u H.h H.d t).side ≤ l → stdGauss (Site l)
      {X | X ∘ sqPt c (cc.cell H.u H.h H.d t).side ∉ (cc.cell H.u H.h H.d t).Ret} ≤
        ENNReal.ofReal (3 * precU H.u ^ (-(11 : ℝ))) := by
    intro t ht
    exact ((pathData_restrict (sqPt_inj ht c).1).measure_preimage
      (hret t).1.compl.nullMeasurableSet).trans_le (hret t).2.1
  have hbad : (chartRule cc).bad H τ l c = ⋃ r ∈ (Finset.Ioc numOrd lastLevel).filter fun r =>
      (cc.cell H.u H.h H.d (τ r)).side ≤ l,
        {X | X ∘ sqPt c (cc.cell H.u H.h H.d (τ r)).side ∉ (cc.cell H.u H.h H.d (τ r)).Ret} := by
    ext X
    simp only [chartRule, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_Ioc,
      exists_prop]
    constructor
    · rintro ⟨-, r, h1, h2, h3, h4⟩; exact ⟨r, ⟨⟨h1, h2⟩, h3⟩, h4⟩
    · rintro ⟨r, ⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨hf, r, h1, h2, h3, h4⟩
  refine ⟨?_, ?_, fun X X' hX => ?_⟩
  · rw [hbad]
    exact Finset.measurableSet_biUnion _ fun r _ => ((p1 _) (hret (τ r)).1).compl
  · rw [hbad]
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun r hr =>
      hone (τ r) (Finset.mem_filter.1 hr).2).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.Ioc numOrd lastLevel).filter fun r =>
        (cc.cell H.u H.h H.d (τ r)).side ≤ l).card ≤ 500 := by
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Nat.card_Ioc, lastLevel, Nat.add_sub_cancel_left, numLate]
    calc _ ≤ ((500 : ℕ) : ENNReal) * ENNReal.ofReal (3 * precU H.u ^ (-(11 : ℝ))) := by
          gcongr
      _ = ENNReal.ofReal (500 * (3 * precU H.u ^ (-(11 : ℝ)))) := by
          rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hκ]
          have h1 : precU H.u ^ (-(11 : ℝ)) = Real.exp (-(110 * listCost H.u)) := by
            unfold precU; rw [← Real.exp_mul]; congr 1; ring
          have h2 := H₃ H.u u3
          have h3 : (1500 : ℝ) ≤ Real.exp (10 * listCost H.u) := by
            linarith [Real.add_one_le_exp (10 * listCost H.u)]
          rw [h1]
          calc 500 * (3 * Real.exp (-(110 * listCost H.u)))
              = 1500 * Real.exp (-(110 * listCost H.u)) := by ring
            _ ≤ Real.exp (10 * listCost H.u) * Real.exp (-(110 * listCost H.u)) := by gcongr
            _ = _ := by rw [← Real.exp_add, one_mul]; congr 1; ring
  · have h : ∀ r, numOrd < r → (cc.cell H.u H.h H.d (τ r)).side ≤ l →
        X ∘ sqPt c (cc.cell H.u H.h H.d (τ r)).side =
          X' ∘ sqPt c (cc.cell H.u H.h H.d (τ r)).side := by
      intro r hr hs
      funext v
      refine hX _ ?_
      have h1 := H₂ H.u u2 τ hτ r hr
      have h2 : 0 ≤ insertTime H.u := Real.rpow_nonneg (by linarith) _
      have h3 := (H₁ H.u H.h (τ r) u1 hh hf.le (by linarith)).2
      have h4 := (sqPt_inj hs c).2 v
      have h5 := (hret (τ r)).2.2
      have h6 : AndersonEdge.torusDist c (sqPt c (cc.cell H.u H.h H.d (τ r)).side v) ≤
          16 * locN cc.Bc H.u H.h (τ r) + 6 := by omega
      have h7 : (AndersonEdge.torusDist c (sqPt c (cc.cell H.u H.h H.d (τ r)).side v) : ℝ) ≤
          16 * (locN cc.Bc H.u H.h (τ r) : ℝ) + 6 := by exact_mod_cast h6
      exact (mul_le_mul_of_nonneg_left h7 hh.le).trans h3
    simp only [chartRule, Set.mem_ofPred_eq]
    refine and_congr_right fun _ => exists_congr fun r => ?_
    refine and_congr_right fun h1 => and_congr_right fun _ => and_congr_right fun h3 => ?_
    rw [h r h1 h3]

namespace AsmPath

variable {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
  [∀ k, MeasurableSpace (Ωs k)] (Q : AsmPath l kt n Ωs) (cc : ChartConst) (K : StageConst)
  (H : HostPar)

/-- The mesh, the distance to the edge and the side of the torus on the path, as the charts of §36.1
[inw:30.1] ask them. -/
theorem mesh_of_ok {Q : AsmPath l kt n Ωs} {K : StageConst} {H : HostPar} {A₀ κ a ε N0 AF D : ℝ}
    {𝒞 : SiteFam} (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) :
    0 < H.h ∧ 1 + Real.log (1 / H.h) ≤ 8 * H.u ∧ |H.d| ≤ H.h ^ 2 ∧ 2 ≤ H.h * l := by
  obtain ⟨Ng, x, hg⟩ := hQ.grid
  have h := hg.scale.base
  exact ⟨h.mesh.1, h.log_le, abs_le.2 ⟨by nlinarith [h.energy.2, sq_nonneg H.h],
    by linarith [h.energy.1]⟩, h.side⟩

/-- The size `s` of the new part between the node of `i` and the node of the level `r`, §39.1
[inw:33.1]. -/
def amp (r : ℕ) : ℝ :=
  newAmp (gridTime Q.g (Q.nd 1) - gridTime Q.g Q.n₀) (gridTime Q.g (Q.nd (r + 1)) - gridTime Q.g
    Q.n₀)

/-- The square of the level `r`. -/
def lateCell (r : ℕ) : FlowCell := cc.cell H.u H.h H.d (Q.τ r)

open Classical in
/-- The data of the anchored coordinates of §39 [sec:determinant] for the component `S` at the late
level `r`; the square whose collar contains the site `x` of the forcing is omitted. -/
def secData (r : ℕ) (S : Finset (TileIndex kt kt)) (x : Site l) : SecData l n Ωs where
  g := Q.g
  k := Q.nd 1
  k' := Q.nd (r + 1)
  a := √(1 - Q.amp r ^ 2)
  s := Q.amp r
  X := Q.std H
  m := Q.Y.num S
  cell := Q.lateCell cc H r
  pt ω j := sqPt (Q.Y.site S ω j) (Q.lateCell cc H r).side
  keep ω := Finset.univ.filter fun j => (Q.lateCell cc H r).rad < torusDist (Q.Y.site S ω j) x
  σ := varDev H.u
  R := testRate H.u K.θ (r - numOrd)

/-- The sections for the forcing at `x`, §39.2 [inw:33.2]. -/
def sections (r : ℕ) (S : Finset (TileIndex kt kt)) (x : Site l) :
    Sections (GridSpace (Site l) n Ωs) := (Q.secData cc K H r S x).sections

/-- **The static tests of §39.1 [inw:33.1] at the level `r`** for all sites, under the unrestricted
law: if the field at `i` about `c` is retained, then the output is in the inner domain, passes the
test (29.3) [eq:P28], and `|Z'·b_z|` is bounded along the curve. -/
def lateTests (r : ℕ) : Set (GridSpace (Site l) n Ωs) :=
  let D := Q.lateCell cc H r
  {ω | ∀ c : Site l, Q.std H ω ∘ sqPt c D.side ∈ D.Ret →
    stdNative Q.g H.u H.h Q.n₀ (Q.nd (r + 1)) ω ∘ sqPt c D.side ∈
      goodOut (√(1 - Q.amp r ^ 2)) (Q.amp r) (flowTime H.u) (curveBd H.u) D.Dom D.b D.Φ
        (Q.std H ω ∘ sqPt c D.side)}

/-- What §39 [sec:determinant] reads of the choice of the sites at one realization: the sites are
good,
and the tests of the charts hold at them. -/
def Usable (κ : ℝ) (𝒞 : SiteFam) (S : Finset (TileIndex kt kt)) : Set (GridSpace (Site l) n Ωs) :=
  {ω | Q.Good H κ 𝒞 S ω ∧ (H.h < Real.exp (-sizeCut H.u) → ∀ j,
    Q.std H ω ∉ (chartRule cc).bad H Q.τ l (Q.Y.site S ω j))}

end AsmPath

end AndersonEdge
