module

public import AndersonEdge.Glue.Out
public import AndersonEdge.Hybrid.Lifted

/-!
# The selection above the physical lattice

§33.1 [sub:hybrid-1]: the selection of §32 [sec:admission] on the lattice of the construction,
coupled to the native endpoint on the physical lattice by §23.1 [sub:warm-lift-1], for every mask on
one event of the past of `s_w`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Assign Anderson2D.Spatial
open Anderson2D.Stage

noncomputable section

namespace AndersonEdge

/-- The lattice of the construction is the primed grid with the comparison (23.4) [eq:G43] on the
event for every mask, or it is the physical lattice, §23.1 [sub:warm-lift-1] and §33.1
[sub:hybrid-1]. -/
def SelBranch {Ω : Type} {l l' : ℕ} [NeZero l] [NeZero l'] (c : LiftPar) (b B D : ℝ)
    (X : Ω → Site l → ℝ) (W : SelObj Ω l l') : Prop :=
  (∀ ω ∈ W.A, ∀ M, (W.pt X ω M).Ok c b B D) ∨ ∃ e : l' = l, ∀ ω ∈ W.A, ∀ M,
    LiftData.Direct (e ▸ W.pt X ω M : LiftData l l) c

/-- The point of a selection does not read the event. -/
private theorem couple_cut {Ω : Type} {l l' : ℕ} (W : SelObj Ω l l') (E : Set Ω)
    (X : Ω → Site l → ℝ) (ω : Ω) (M : Finset (Tl W.k)) :
    SelObj.pt { W with A := E } X ω M = W.pt X ω M := by
  have h1 : SelObj.lay { W with A := E } ω M = W.lay ω M := funext fun j => by
    simp only [SelObj.lay]
  have h2 : SelObj.dg { W with A := E } ω M = W.dg ω M := funext fun x => by
    simp only [SelObj.dg]
  simp only [SelObj.pt]
  rw [h1, h2]

/-- The point of a selection with other physical data has the residual, the root and the potential
of the construction of the first one. -/
private theorem couple_pt {Ω : Type} {l l' : ℕ} (W : SelObj Ω l' l') (X : Ω → Site l → ℝ)
    (d h δ η : ℝ) (a₀ : ZMod l → ZMod l') (ω : Ω) (M : Finset (Tl W.k)) :
    SelObj.pt ⟨⟨W.u, d, h, W.d', W.h', δ, η, a₀, W.nl, W.cg, W.q₀, W.m, W.e⟩, W.k, W.q, W.part,
        W.X', W.Bl, W.r, W.bp, W.BA, W.ν, W.A⟩ X ω M =
      GluePar.point ⟨W.u, d, h, W.d', W.h', δ, η, a₀, W.nl, W.cg, W.q₀, W.m, W.e⟩ (X ω) (W.X' ω)
        (W.lay ω M) (W.ν ω M) (W.dg ω M) := by
  have h1 : SelObj.lay ⟨⟨W.u, d, h, W.d', W.h', δ, η, a₀, W.nl, W.cg, W.q₀, W.m, W.e⟩, W.k, W.q,
      W.part, W.X', W.Bl, W.r, W.bp, W.BA, W.ν, W.A⟩ ω M = W.lay ω M := funext fun j => by
    simp only [SelObj.lay]
  have h2 : SelObj.dg ⟨⟨W.u, d, h, W.d', W.h', δ, η, a₀, W.nl, W.cg, W.q₀, W.m, W.e⟩, W.k, W.q,
      W.part, W.X', W.Bl, W.r, W.bp, W.BA, W.ν, W.A⟩ ω M = W.dg ω M := funext fun x => by
    simp only [SelObj.dg]
  simp only [SelObj.pt]
  rw [h1, h2]

/-- The point of the construction as a direct mesh, when its physical data are those of the direct
mesh. -/
private theorem couple_direct {l l' : ℕ} (G : GluePar l' l') (h1 : G.d = G.d') (h2 : G.h = G.h')
    (h3 : G.δ = 1) (h4 : G.η = 0) (h5 : G.a₀ = id) (d h δ η : ℝ) (a₀ : ZMod l → ZMod l')
    (X : Site l' → ℝ) (Bl : Fin G.nl → Matrix (Site l') (Site l') ℂ) (ν : Site l' → ℂ)
    (q : Site l' → ℝ) :
    (GluePar.direct ⟨G.u, d, h, G.d', G.h', δ, η, a₀, G.nl, G.cg, G.q₀, G.m, G.e⟩).point X X Bl ν
      q = G.point X X Bl ν q := by
  obtain ⟨u, d₁, h₁, d', h', δ₁, η₁, a₁, nl, cg, q₀, m, e⟩ := G
  simp only at h1 h2 h3 h4 h5 Bl
  subst h1 h2 h3 h4 h5
  simp only [GluePar.direct]

/-- The geometry of the tiles from the values of the physical data. -/
private theorem couple_geom {Ω : Type} {l l' : ℕ} [NeZero l] [NeZero l'] {W : SelObj Ω l l'}
    {w T h h' η : ℝ} {a₀ : ZMod l → ZMod l'} (e1 : W.h = h) (e2 : W.h' = h') (e3 : W.η = η)
    (e4 : W.a₀ = a₀) (hm : LiftMap h h' η a₀) (hη : η ≤ 1 / 2)
    (hG : (4 ≤ W.k ∧ W.k ≤ l' ∧ 1 ≤ W.q ∧ W.q ≤ W.k) ∧ 1 ≤ h' * Host.tileLen l' W.k ∧
      h' * ((Host.tileLen W.k W.q + 1) * (Host.tileLen l' W.k + 1)) ≤ w ∧
      (W.k : ℝ) ^ 2 ≤ Real.exp (12 * T)) : HybGeom w T W := by
  subst e1 e2 e3 e4
  exact ⟨hm, hη, hG.1, hG.2.1, hG.2.2.1, hG.2.2.2⟩

/-- The physical data of the two grids do not enter the bounds of the construction: the selection on
the lattice of the construction is the same record above the physical lattice, for every mask,
§33.1 [sub:hybrid-1]. -/
theorem select_transfer {Ω : Type} {mp : MeasurableSpace Ω} [MeasurableSpace Ω] {μ : Measure Ω}
    {l l' : ℕ} [NeZero l] [NeZero l'] {c : LiftPar} {b B e₀ CP acap aT T C : ℝ} {Mo : ℕ}
    {Ck : ℕ → ℝ} (W : SelObj Ω l' l') (h1 : W.d = W.d') (h2 : W.h = W.h') (h3 : W.δ = 1)
    (h4 : W.η = 0) (h5 : W.a₀ = id)
    (hW : SelOut mp μ c b B e₀ CP acap aT T C Mo Ck W.X' W) (X : Ω → Site l → ℝ) (d h δ η : ℝ)
    (a₀ : ZMod l → ZMod l') :
    let V : SelObj Ω l l' := ⟨⟨W.u, d, h, W.d', W.h', δ, η, a₀, W.nl, W.cg, W.q₀, W.m, W.e⟩, W.k,
      W.q, W.part, W.X', W.Bl, W.r, W.bp, W.BA, W.ν, W.A⟩
    SelOut mp μ c b B e₀ CP acap aT T C Mo Ck X V ∧
      ∀ ω M, (V.pt X ω M).dat' = (W.pt W.X' ω M).dat' := by
  intro V
  have e1 : ∀ ω M, V.pt X ω M = GluePar.point ⟨W.u, d, h, W.d', W.h', δ, η, a₀, W.nl, W.cg, W.q₀,
      W.m, W.e⟩ (X ω) (W.X' ω) (W.lay ω M) (W.ν ω M) (W.dg ω M) := couple_pt W X d h δ η a₀
  have key := fun ω M => hostGood_direct ⟨W.u, d, h, W.d', W.h', δ, η, a₀, W.nl, W.cg, W.q₀, W.m,
    W.e⟩ c b B e₀ CP Mo Ck (X ω) (W.X' ω) (W.lay ω M) (W.ν ω M) W.part (W.dg ω M)
  have e3 : ∀ ω M, (GluePar.direct ⟨W.u, d, h, W.d', W.h', δ, η, a₀, W.nl, W.cg, W.q₀, W.m,
      W.e⟩).point (W.X' ω) (W.X' ω) (W.lay ω M) (W.ν ω M) (W.dg ω M) = W.pt W.X' ω M :=
    fun ω M => (couple_direct W.toGluePar h1 h2 h3 h4 h5 d h δ η a₀ (W.X' ω) (W.lay ω M) (W.ν ω M)
      (W.dg ω M)).trans (by simp only [SelObj.pt])
  refine ⟨⟨hW.meas, hW.event, ?_, ?_, hW.tiles, hW.layers, hW.localDiag, fun ω hω M => ?_⟩,
    fun ω M => ?_⟩
  · exact ⟨hW.charge.super, hW.charge.sum, hW.charge.floor, hW.charge.moment, hW.charge.cap⟩
  · exact ⟨hW.resid.factor, hW.resid.zero, hW.resid.rank, hW.resid.abs⟩
  · rw [e1]
    refine (key ω M).2.2 ?_
    rw [e3]
    exact hW.good ω hω M
  · rw [e1, (key ω M).1, e3]

/-- One more event of the past of `s_w`, §33.1 [sub:hybrid-1]: every bound stays on the smaller
event and the failure rate decreases from `a` to `a'`. -/
theorem select_inter {Ω : Type} {mp : MeasurableSpace Ω} [MeasurableSpace Ω] {μ : Measure Ω}
    {l l' : ℕ} [NeZero l] [NeZero l'] {c : LiftPar} {b B e₀ CP acap a a' T C : ℝ} {Mo : ℕ}
    {Ck : ℕ → ℝ} {X : Ω → Site l → ℝ} {W : SelObj Ω l l'} (hT : 1 ≤ (a - a') * T)
    (hW : SelOut mp μ c b B e₀ CP acap a T C Mo Ck X W) {E : Set Ω} (hE : MeasurableSet[mp] E)
    (hμ : μ Eᶜ ≤ ENNReal.ofReal (Real.exp (-(a * T)))) :
    SelOut mp μ c b B e₀ CP acap a' T C Mo Ck X { W with A := W.A ∩ E } := by
  refine ⟨hW.meas, ⟨hW.event.1.inter hE, ?_⟩, ⟨hW.charge.super, hW.charge.sum, hW.charge.floor,
    hW.charge.moment, fun ω h => hW.charge.cap ω h.1⟩, ⟨fun ω h => hW.resid.factor ω h.1,
    hW.resid.zero, fun ω h => hW.resid.rank ω h.1, fun ω h => hW.resid.abs ω h.1⟩, hW.tiles,
    hW.layers, fun ω h => hW.localDiag ω h.1, fun ω h M => ?_⟩
  swap
  · rw [couple_cut]
    exact hW.good ω h.1 M
  rw [Set.compl_inter]
  refine (measure_union_le _ _).trans ((add_le_add hW.event.2 hμ).trans ?_)
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : Real.exp (-(a * T)) = Real.exp (-(a' * T)) * Real.exp (-((a - a') * T)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-((a - a') * T)) ≤ 1 / 2 := by
    have a1 : Real.exp (-((a - a') * T)) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
    have a2 := Real.exp_one_gt_d9
    rw [Real.exp_neg 1] at a1
    refine a1.trans ?_
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  rw [h1]
  nlinarith [Real.exp_pos (-(a' * T))]

/-- The mesh is at most one. -/
private theorem couple_mesh {u T M d h : ℝ} (hu : 1 ≤ u) (hT : 1 ≤ T) (hg : EdgeGrid u T M d h)
    (hd : d ≤ 1 / 4) : h ≤ 1 := by
  obtain ⟨m1, m2, m3, m4⟩ := hg
  have hM : 0 < M := by linarith
  have e1 : Real.exp (-T) ≤ 1 / 2 := by
    have a1 : Real.exp (-T) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
    have a2 := Real.exp_one_gt_d9
    rw [Real.exp_neg 1] at a1
    refine a1.trans ?_
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hq : 0 < 1 - Real.exp (-T) := by linarith
  have e2 : u ≤ M / 2 := by
    have b1 : Real.log M ≤ M := (Real.log_le_sub_one_of_pos hM).trans (by linarith)
    have b2 : Real.log M / (4 * Real.pi) ≤ M / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Real.pi_gt_three]
    have b3 : M * d ≤ M * (1 / 4) := mul_le_mul_of_nonneg_left hd hM.le
    linarith
  have e3 : u * edgeVar M T ≤ 1 := by
    unfold edgeVar
    rw [mul_one_div, div_le_one (mul_pos hM hq)]
    nlinarith
  have e4 : 0 < u * edgeVar M T := by
    unfold edgeVar
    have := mul_pos hM hq
    positivity
  rw [m4]
  refine Real.exp_le_one_iff.2 ?_
  have : 0 ≤ edgeLog u (edgeVar M T) := by
    unfold edgeLog
    exact neg_nonneg.2 (Real.log_nonpos e4.le e3)
  linarith

/-- The numbers of tiles and supertiles on the lattice of the construction and their scaled sides,
§33.1 [sub:hybrid-1]. -/
private theorem couple_sizes (B : ℝ) (hB : 1 ≤ B) : ∃ u₀ : ℝ, 9 ≤ u₀ ∧
    ∀ (u T h : ℝ) (L : ℕ), u₀ ≤ u → Real.sqrt u ≤ T → T ≤ 1 * u →
    u ^ (-(2 * B)) / 2 ≤ h → h ≤ 1 → Real.exp (4 * T) ≤ h * L →
    h * L ≤ Real.exp (6 * T) →
      let k := glueCount u B L
      let q := selCount u k
      (4 ≤ k ∧ k ≤ L ∧ 1 ≤ q ∧ q ≤ k) ∧ 1 ≤ h * Host.tileLen L k ∧
        h * ((Host.tileLen k q + 1) * (Host.tileLen L k + 1)) ≤ u ^ (gluePow B + 2) ∧
        (k : ℝ) ^ 2 ≤ Real.exp (12 * T) := by
  obtain ⟨u₁, hu₁, H⟩ := glue_tiles 1 B one_pos (by linarith)
  refine ⟨max 9 (max u₁ (Real.exp 0)), le_max_left _ _, ?_⟩
  intro u T h L hu h1 h2 h3 h4 h5 h6 k q
  have hu9 : 9 ≤ u := (le_max_left _ _).trans hu
  have hu1 : u₁ ≤ u := ((le_max_left _ _).trans (le_max_right _ _)).trans hu
  have hu0 : 0 < u := by linarith
  obtain ⟨t1, t2, t3, t4, t5⟩ := H u T h L hu1 h1 h2 h3 h4 h5 h6
  have hk9 : 9 ≤ k := by exact_mod_cast hu9.trans t1
  -- the side of a supertile
  have hl0 : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
  have hlu : Real.log u ^ 2 ≤ 2 * (u / 3) := by
    -- the series of the exponential
    have a5 : 2 ≤ Real.log u := by
      rw [Real.le_log_iff_exp_le hu0]
      have := Real.exp_one_lt_d9
      have e2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [e2]; nlinarith [Real.exp_pos 1]
    have a6 := Real.sum_le_exp_of_nonneg hl0 5
    rw [Real.exp_log hu0] at a6
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at a6
    norm_num [Nat.factorial] at a6
    nlinarith [sq_nonneg (Real.log u - 4), sq_nonneg (Real.log u ^ 2 - 12), pow_nonneg hl0 3]
  have hs1 : (selTile u : ℝ) < Real.log u ^ 2 + 1 := Nat.ceil_lt_add_one (sq_nonneg _)
  have hsu : (selTile u : ℝ) ≤ u := by linarith
  have hsk : selTile u ≤ k := by exact_mod_cast hsu.trans t1
  have hs0 : 0 < selTile u := by
    refine Nat.ceil_pos.2 ?_
    have : 0 < Real.log u := Real.log_pos (by linarith)
    positivity
  have hq : q = k / selTile u := rfl
  have hq1 : 1 ≤ q := by rw [hq]; exact (Nat.one_le_div_iff hs0).2 hsk
  have hqk : q ≤ k := by rw [hq]; exact Nat.div_le_self _ _
  have hkL : k ≤ L := by omega
  have ht : Host.tileLen k q = k / q := rfl
  have hkq : k / q ≤ 2 * selTile u := by
    refine Nat.div_le_of_le_mul ?_
    have b1 := Nat.div_add_mod k (selTile u)
    have b2 := Nat.mod_lt k hs0
    rw [← hq] at b1
    nlinarith
  have hkq' : (Host.tileLen k q : ℝ) ≤ 2 * u := by
    rw [ht]
    have : ((k / q : ℕ) : ℝ) ≤ 2 * selTile u := by exact_mod_cast hkq
    linarith
  have hp0 := Real.rpow_pos_of_pos hu0 (gluePow B)
  have hp1 : 1 ≤ u ^ gluePow B := Real.one_le_rpow (by linarith) (by unfold gluePow; linarith)
  refine ⟨⟨by omega, hkL, hq1, hqk⟩, ?_, ?_, t3⟩
  · have a1 : u ^ (-(2 * B)) / 2 * u ^ gluePow B ≤ h * Host.tileLen L k :=
      mul_le_mul h3 t4 hp0.le ((by positivity : (0 : ℝ) ≤ u ^ (-(2 * B)) / 2).trans h3)
    refine le_trans ?_ a1
    have a2 : u ^ (-(2 * B)) * u ^ gluePow B = u ^ (gluePow B - 2 * B) := by
      rw [← Real.rpow_add hu0]; ring_nf
    have a3 : u ^ (1 : ℝ) ≤ u ^ (gluePow B - 2 * B) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by unfold gluePow; linarith)
    rw [Real.rpow_one] at a3
    calc (1 : ℝ) ≤ u ^ (gluePow B - 2 * B) / 2 := by linarith
      _ = _ := by rw [← a2]; ring
  · have hh0 : 0 ≤ h := (by positivity : (0 : ℝ) ≤ u ^ (-(2 * B)) / 2).trans h3
    have a1 : (0 : ℝ) ≤ Host.tileLen k q := Nat.cast_nonneg _
    have a2 : (0 : ℝ) ≤ Host.tileLen L k := Nat.cast_nonneg _
    have a3 : ((Host.tileLen k q : ℝ) + 1) * (Host.tileLen L k + 1) ≤
        (3 * u) * (3 * u ^ gluePow B) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have a4 : u ^ (gluePow B + 2) = u ^ gluePow B * (u * u) := by
      rw [Real.rpow_add hu0, Real.rpow_two, pow_two]
    rw [a4]
    calc h * ((Host.tileLen k q + 1) * (Host.tileLen L k + 1)) ≤
        1 * ((3 * u) * (3 * u ^ gluePow B)) :=
          mul_le_mul h4 a3 (by positivity) zero_le_one
      _ = 9 * (u * u ^ gluePow B) := by ring
      _ ≤ u * (u * u ^ gluePow B) := mul_le_mul_of_nonneg_right hu9 (by positivity)
      _ = _ := by ring

/-- The selection of §32.1 [sub:admission-1] on the lattice of the construction for the pushed
lists, for every map of the grids of §23.1 [sub:warm-lift-1]. -/
private theorem couple_core (hE : EdgeListsStmt) (B : ℝ) (hB : 1 ≤ B) :
    ∃ d₀ CP : ℝ, 0 < d₀ ∧ 0 < CP ∧ ∀ M₀ : ℕ, 60 ≤ M₀ →
    ∃ (Ck₀ : ℕ → ℝ) (b' B' : ℝ), 0 < b' ∧ b' ≤ B' ∧ ∀ Mo : ℕ, M₀ ≤ Mo → ∃ Ck : ℕ → ℝ,
    (∀ i, 0 ≤ Ck i) ∧ (∀ j, 2 * j ≤ M₀ → Ck j = Ck₀ j) ∧
    ∀ e₀ A₀ acap cs Cs CL Cl : ℝ, 0 < e₀ → 0 < A₀ → 0 < acap → 0 < cs → 0 < Cs → 0 < CL →
    0 ≤ Cl → ∃ cw Cw C : ℝ, 0 < cw ∧ 0 < Cw ∧ 0 < C ∧ ∀ cst : ℝ, 0 < cst → cst ≤ 1 →
    cst < acap / (128 * (A₀ + 20)) → ∃ u₀ : ℝ, 9 ≤ u₀ ∧
    ∀ (u T M' d' h h' η : ℝ) (l l' : ℕ) [NeZero l] [NeZero l'] (a₀ : ZMod l → ZMod l'), u₀ ≤ u →
    T = cst * u → 0 < h → LiftMap h h' η a₀ → η ≤ 8 * u ^ (-B) → η ≤ 1 / 2 →
    PolyScale 1 B d₀ u T M' d' h' l' →
    ∀ (ι : Type) [Fintype ι] (kk : ι → ℕ) (S : ∀ i, Matrix (Site l) (Fin (kk i)) ℝ),
    ListFam h u B cs Cs CL Cl kk S →
    ∀ (Ω : Type) (mp : MeasurableSpace Ω) [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (X' : Ω → Site l' → ℝ) (S₁ : Ω → ℕ → ℝ),
    SeededPast mp μ (warmVar u h') X' S₁ → ∃ W : SelObj Ω l' l',
      (W.u = u ∧ W.d = d' ∧ W.h = h' ∧ W.d' = d' ∧ W.h' = h' ∧ W.a₀ = id ∧ W.δ = 1 ∧ W.η = 0 ∧
        W.X' = X' ∧ W.q = selCount u W.k) ∧
      ((4 ≤ W.k ∧ W.k ≤ l' ∧ 1 ≤ W.q ∧ W.q ≤ W.k) ∧ 1 ≤ h' * Host.tileLen l' W.k ∧
        h' * ((Host.tileLen W.k W.q + 1) * (Host.tileLen l' W.k + 1)) ≤ u ^ (gluePow B + 2) ∧
        (W.k : ℝ) ^ 2 ≤ Real.exp (12 * T)) ∧
      SelOut mp μ (gluePar 1 (4 * acap)) b' B' e₀ CP acap (A₀ + 2) T C Mo Ck X' W ∧
      ∀ ω ∈ W.A, ∀ M i, ListOut (W.pt X' ω M).dat' (pushList a₀ (S i)) cw Cw := by
  have hB0 : 0 < B := by linarith
  obtain ⟨d₀, CP, hd₀, hCP, Hp⟩ := select_host hE B hB
  refine ⟨d₀, CP, hd₀, hCP, fun M₀ hM₀ => ?_⟩
  obtain ⟨Ck₀, b', B', hb', hbB, Hp⟩ := Hp M₀ hM₀
  refine ⟨Ck₀, b', B', hb', hbB, fun Mo hMo => ?_⟩
  obtain ⟨Ck, hCk, hCk₀, Hp⟩ := Hp Mo hMo
  refine ⟨Ck, hCk, hCk₀, fun e₀ A₀ acap cs Cs CL Cl he hA ha0 hcs hCs hCL hCl => ?_⟩
  obtain ⟨cw, Cw, C, hcw, hCw, hC, Hp⟩ := Hp e₀ A₀ acap (cs / 2) (Cs + 1) CL Cl he hA ha0
    (by linarith) (by linarith) hCL hCl
  refine ⟨cw, Cw, C, hcw, hCw, hC, fun cst h0 h1 h2 => ?_⟩
  obtain ⟨u₁, Hp⟩ := Hp cst h0 h1 h2
  obtain ⟨u₂, -, H2⟩ := lists_push B cs Cs hB hcs hCs
  obtain ⟨u₃, -, H3⟩ := lists_near B (cs / 2) (Cs + 1) hB0 (by linarith)
  obtain ⟨u₄, -, H4⟩ := lists_primary B cs Cs CL Cl hB hcs hCs hCL hCl
  obtain ⟨u₅, hu₅, H5⟩ := couple_sizes B hB
  refine ⟨max u₅ (max u₂ (max u₃ (max u₄ u₁))), hu₅.trans (le_max_left _ _), ?_⟩
  intro u T M' d' h h' η l l' _ _ a₀ hu hT hh ha hη hη2 hs ι _ kk S hS Ω mp _ μ _ X' S₁ hX
  have g5 : u₅ ≤ u := (le_max_left _ _).trans hu
  have hu := (le_max_right _ _).trans hu
  have g2 : u₂ ≤ u := (le_max_left _ _).trans hu
  have hu := (le_max_right _ _).trans hu
  have g3 : u₃ ≤ u := (le_max_left _ _).trans hu
  have hu := (le_max_right _ _).trans hu
  have g4 : u₄ ≤ u := (le_max_left _ _).trans hu
  have g1 : u₁ ≤ u := (le_max_right _ _).trans hu
  have hh' : 0 < h' := hh.trans_le ha.mesh.2.1
  have G := H5 u T h' l' g5 hs.clock.1 hs.clock.2 hs.mesh.1 hs.mesh.2 hs.side.1 hs.side.2
  have hk : 4 ≤ glueCount u B l' := G.1.1
  have ht : 0 < Host.tileLen l' (glueCount u B l') := by
    rcases Nat.eq_zero_or_pos (Host.tileLen l' (glueCount u B l')) with h0 | h0
    · have := G.2.1; rw [h0] at this; norm_num at this
    · exact h0
  have hnp : NeZero (glueSide u B l') := ⟨by unfold glueSide; omega⟩
  have hP : ∀ i, PrimaryList h' u (cs / 2) (Cs + 1) (pushList a₀ (S i)) := fun i =>
    H2 l l' u h h' η a₀ g2 hh hh' ha hη _ (S i) (hS.cols i)
  choose tl htl using fun i => H3 u h' l' (glueCount u B l') g3 hs.mesh.1 rfl hk _
    (pushList a₀ (S i)) (hS.len i).1 (hP i)
  have hT' := H4 l l' (glueCount u B l') (glueSide u B l') u h h' η a₀ g4 hh ha ha.onto hη
    hs.mesh.1 hs.mesh.2 rfl hk rfl ι kk S hS tl htl
  obtain ⟨W, ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11⟩, hW, hL⟩ := Hp u T M' d' h' l' g1 hT hs
    (glueSide u B l') rfl ι kk (fun i => pushList a₀ (S i)) tl htl hP
    ⟨fun a i => (hT' a).1 i, fun a q => (hT' a).2 q⟩ Ω mp μ X' S₁ hX
  refine ⟨W, ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, by rw [w11, w10]⟩, ?_, hW, hL⟩
  rw [w11, w10]
  exact G

/-- **The selection above the physical lattice**, §33.1 [sub:hybrid-1]: for `b` large after the
accuracy `D` and the rate `A₀`, and `B` large after `b`, on any space with the native endpoint and
seeds in the past of `s_w`, for `T = c_*u`. The event fails with probability at most
`e^{−(A₀+3/2)T}`; on it the comparison of Lemma 21 [lem:warm-lift] and the lists of the construction
hold for every mask. The form constants and `C_j`, `2j ≤ M₀`, come before the order `M_o`. -/
theorem select_lift (hE : EdgeListsStmt) (A₀ acap D : ℝ) (hA : 0 < A₀) (ha : 0 < acap)
    (hD : 0 < D) : ∃ b₀ : ℝ, ∀ b : ℝ, b₀ ≤ b → ∃ B₀ : ℝ, 1 ≤ B₀ ∧ ∀ B : ℝ, B₀ ≤ B →
    ∃ d₀ CP Cd : ℝ, 0 < d₀ ∧ 0 < CP ∧ ∀ M₀ : ℕ, 60 ≤ M₀ →
    ∃ (Ck₀ : ℕ → ℝ) (b' B' : ℝ), 0 < b' ∧ b' ≤ B' ∧ ∀ Mo : ℕ, M₀ ≤ Mo → ∃ Ck : ℕ → ℝ,
    (∀ i, 0 ≤ Ck i) ∧ (∀ j, 2 * j ≤ M₀ → Ck j = Ck₀ j) ∧
    ∀ e₀ cs Cs CL Cl : ℝ, 0 < e₀ → 0 < cs → 0 < Cs → 0 < CL → 0 ≤ Cl →
    ∃ cw Cw C : ℝ, 0 < cw ∧ 0 < Cw ∧ 0 < C ∧ ∀ cst : ℝ, 0 < cst → cst ≤ 1 →
    cst < acap / (128 * (A₀ + 20)) → ∃ u₀ : ℝ, ∀ (u T M d h : ℝ) (l : ℕ) [NeZero l], u₀ ≤ u →
    T = cst * u → PhysScale 1 d₀ u T M d h l → ∀ (ι : Type) [Fintype ι] (kk : ι → ℕ)
      (S : ∀ i, Matrix (Site l) (Fin (kk i)) ℝ), ListFam h u B cs Cs CL Cl kk S →
    ∀ (Ω : Type) (mp : MeasurableSpace Ω) [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (X : Ω → Site l → ℝ) (S₁ : Ω → ℕ → ℝ),
    SeededPast mp μ (warmVar u h) X S₁ → ∃ (l' : ℕ) (_ : NeZero l') (W : SelObj Ω l l'),
      (W.u = u ∧ W.d = d ∧ W.h = h ∧ W.q = selCount u W.k) ∧ HybGeom (u ^ Cd) T W ∧
      SelOut mp μ (gluePar 1 (4 * acap)) b' B' e₀ CP acap (A₀ + 3 / 2) T C Mo Ck X W ∧
      SelBranch (gluePar 1 (4 * acap)) b B D X W ∧
      ∀ ω ∈ W.A, ∀ (M : Finset (Tl W.k)) (i : ι),
        ListOut (W.pt X ω M).dat' (pushList W.a₀ (S i)) cw Cw := by
  obtain ⟨b₁, Hw⟩ := warm_lift (gluePar 1 (4 * acap)) 1 (A₀ + 2) D one_pos
    (by simp only [gluePar]; exact le_rfl) (by linarith) hD
  refine ⟨max 1 b₁, fun b hb => ?_⟩
  have hb1 : 1 ≤ b := (le_max_left _ _).trans hb
  obtain ⟨B₁, Hw⟩ := Hw b ((le_max_right _ _).trans hb)
  refine ⟨max (b + 2) B₁, by linarith [le_max_left (b + 2) B₁], fun B hB => ?_⟩
  have hBb : b + 2 ≤ B := (le_max_left _ _).trans hB
  have hB1 : 1 ≤ B := by linarith
  obtain ⟨uw, Hw⟩ := Hw B ((le_max_right _ _).trans hB)
  obtain ⟨d₁, CP, hd₁, hCP, Hc⟩ := couple_core hE B hB1
  refine ⟨min d₁ (1 / 4), CP, gluePow B + 2, lt_min hd₁ (by norm_num), hCP, fun M₀ hM₀ => ?_⟩
  obtain ⟨Ck₀, b', B', hb', hbB, Hc⟩ := Hc M₀ hM₀
  refine ⟨Ck₀, b', B', hb', hbB, fun Mo hMo => ?_⟩
  obtain ⟨Ck, hCk, hCk₀, Hc⟩ := Hc Mo hMo
  refine ⟨Ck, hCk, hCk₀, fun e₀ cs Cs CL Cl he hcs hCs hCL hCl => ?_⟩
  obtain ⟨cw, Cw, C, hcw, hCw, hC, Hc⟩ := Hc e₀ A₀ acap cs Cs CL Cl he hA ha hcs hCs hCL hCl
  refine ⟨cw, Cw, C, hcw, hCw, hC, fun cst c0 c1 c2 => ?_⟩
  obtain ⟨uc, huc, Hc⟩ := Hc cst c0 c1 c2
  obtain ⟨us, Hs⟩ := lift_sizes
  obtain ⟨ul, Hl⟩ := lift_choice 1 b B one_pos hb1 hBb
  obtain ⟨ue, He⟩ := direct_event (gluePar 1 (4 * acap)) 1 (A₀ + 2) one_pos (by linarith)
  refine ⟨16 + 4 / d₁ + |uw| + |uc| + |us| + |ul| + |ue|, ?_⟩
  intro u T M d h l _ hu hTu hs ι _ kk S hS Ω mp _ μ _ X S₁ hX
  have p0 : 0 < 4 / d₁ := by positivity
  have p2 := abs_nonneg uw
  have p3 := abs_nonneg uc
  have p5 := abs_nonneg us
  have p6 := abs_nonneg ul
  have p7 := abs_nonneg ue
  have qw : uw ≤ u := by linarith [le_abs_self uw]
  have qc : uc ≤ u := by linarith [le_abs_self uc]
  have qs : us ≤ u := by linarith [le_abs_self us]
  have ql : ul ≤ u := by linarith [le_abs_self ul]
  have qe : ue ≤ u := by linarith [le_abs_self ue]
  have hu16 : 16 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hT4 : 4 ≤ T := le_trans (by rw [Real.le_sqrt' (by norm_num)]; linarith) hs.clock.1
  have hT1 : 1 ≤ T := by linarith
  have hTr : 1 ≤ (A₀ + 2 - (A₀ + 3 / 2)) * T := by nlinarith
  have hh1 : h ≤ 1 := couple_mesh hu1 hT1 hs.grid (hs.energy.trans (min_le_right _ _))
  obtain ⟨hh, z1, z2, -⟩ := Hs l u T M d h qs hs.clock.1 hs.grid hh1 hs.side.1 hs.side.2
  have hle : mp ≤ _ := hX.le
  by_cases hbr : h < u ^ (-(2 * B)) / 2
  · obtain ⟨M', d', h', l', p, hLS, hp1, -, hpd, hl1, -, -, hinv⟩ := Hl u T M d h l ql hs.clock.1
      hs.clock.2 hs.grid hs.side.1 hs.side.2 hbr
    have hl' : NeZero l' := ⟨by omega⟩
    have r1 : u ^ (-B) ≤ 1 / 16 := by
      have a1 : u ^ (-B) ≤ u ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
      rw [Real.rpow_neg_one, inv_eq_one_div] at a1
      exact a1.trans (one_div_le_one_div_of_le (by norm_num) hu16)
    have r0 := Real.rpow_pos_of_pos hu0 (-B)
    have hh' : 0 < h' := lt_of_lt_of_le (by positivity) hLS.mesh.1
    have h1' : h' ≤ 1 := by linarith [hLS.mesh.2]
    have hhh : h ≤ h' := hLS.ratio.2.trans (by nlinarith)
    obtain ⟨a₀, ham⟩ := liftMap_exists hh hhh h1' hLS.side.2.2
    obtain ⟨η, hη⟩ : ∃ η, η = 3 * h / h' + h' := ⟨_, rfl⟩
    rw [← hη] at ham
    have hη8 : η ≤ 8 * u ^ (-B) := by
      have a1 : 3 * h / h' ≤ 6 * u ^ (-B) := by
        rw [div_le_iff₀ hh']; nlinarith [hLS.ratio.2]
      rw [hη]; linarith [hLS.mesh.2]
    have hη2 : η ≤ 1 / 2 := by linarith
    obtain ⟨cg', o, o', hcp⟩ := cellPair_exists ham hp1 hpd
    obtain ⟨Y, S₂, hYm, hYi, hYl, hX'⟩ := couple_past hu1 hh hcp hX
    obtain ⟨-, A, hAm, hAμ, hAok⟩ := Hw l l' u T M d h M' d' h' (h' * p) η a₀ cg' o o' p qw hLS ham
      hη8 hcp Ω μ X Y (hX.meas.1.mono hle le_rfl) (hYm.mono hle le_rfl) hYi hX.law hYl
    have side1 : Real.exp (4 * T) ≤ h' * l' := hLS.side.2.2 ▸ hs.side.1
    have side2 : h' * l' ≤ Real.exp (6 * T) := hLS.side.2.2 ▸ hs.side.2
    obtain ⟨-, y1, y2, -⟩ := Hs l' u T M' d' h' qs hs.clock.1 hLS.coarse h1' side1 side2
    have hpoly : PolyScale 1 B d₁ u T M' d' h' l' := by
      refine ⟨hs.clock, hLS.coarse, ⟨y2.trans ?_, y2⟩, ⟨?_, h1'⟩, side1, side2⟩
      · have a1 : h' ^ 2 ≤ 4 * u⁻¹ := by
          have a2 : u ^ (-B) ≤ u⁻¹ := by
            rw [← Real.rpow_neg_one]
            exact Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
          nlinarith [hLS.mesh.2]
        refine a1.trans ?_
        rw [← div_eq_mul_inv, div_le_iff₀ hu0]
        have a3 : 4 / d₁ ≤ u := by linarith
        rw [div_le_iff₀ hd₁] at a3
        linarith
      · have a1 := Real.rpow_pos_of_pos hu0 (2 * B)
        rw [Real.rpow_neg hu0.le, div_eq_mul_inv, ← mul_inv]
        rw [inv_le_comm₀ (by positivity) hh']
        linarith
    obtain ⟨W, ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10⟩, hG, hW, hLi⟩ := Hc u T M' d' h h' η l l'
      a₀ qc hTu hh ham hη8 hη2 hpoly ι kk S hS Ω mp μ _ S₂ hX'
    rw [← w9] at hW
    obtain ⟨hVo, hVd⟩ := select_transfer W (w2.trans w4.symm) (w3.trans w5.symm) w7 w8 w6 hW X d h
      (h' * p) η a₀
    let V : SelObj Ω l l' := ⟨⟨W.u, d, h, W.d', W.h', h' * p, η, a₀, W.nl, W.cg, W.q₀, W.m, W.e⟩,
      W.k, W.q, W.part, W.X', W.Bl, W.r, W.bp, W.BA, W.ν, W.A⟩
    have hEm : MeasurableSet[mp] {ω | (X ω, Y ω) ∈ A} := (hX.meas.1.prodMk hYm) hAm
    have hO := select_inter hTr hVo hEm hAμ
    have hGe : HybGeom (u ^ (gluePow B + 2)) T { V with A := V.A ∩ {ω | (X ω, Y ω) ∈ A} } :=
      couple_geom rfl w5 rfl rfl ham hη2 hG
    refine ⟨l', hl', { V with A := V.A ∩ {ω | (X ω, Y ω) ∈ A} }, ⟨w1, rfl, rfl, w10⟩, hGe, hO,
      Or.inl fun ω h M => ?_, fun ω h M i => ?_⟩
    · rw [couple_cut]
      exact hAok ω h.2 (V.pt X ω M) w1 rfl rfl w4 w5 rfl rfl rfl rfl (congrFun w9 ω)
        (hVo.good ω h.1 M).host
    · have h0 := hLi ω h.1 M i
      have h1 : (V.pt X ω M).dat' = (W.pt W.X' ω M).dat' := hVd ω M
      rw [← w9, ← h1] at h0
      rw [couple_cut]
      exact h0
  · have hpoly : PolyScale 1 B d₁ u T M d h l := ⟨hs.clock, hs.grid,
      ⟨hs.energy.trans (min_le_left _ _), z2⟩, ⟨not_lt.1 hbr, hh1⟩, hs.side⟩
    have ham : LiftMap (l := l) (l' := l) h h 0 id := liftMap_refl hh hh1 le_rfl
    obtain ⟨W, ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10⟩, hG, hW, hLi⟩ := Hc u T M d h h 0 l l id qc
      hTu hh ham (by positivity) (by norm_num) hpoly ι kk S hS Ω mp μ X S₁ hX
    obtain ⟨e1, e2, e3⟩ := He l u T M d h qe hs.clock.1 hs.clock.2 hs.grid hh1 hs.side.1 hs.side.2
    have hEm : MeasurableSet[mp] {ω | PotForm (u ^ 6 * h ^ 2) (X ω)} := hX.meas.1 e1
    have hEμ : μ {ω | PotForm (u ^ 6 * h ^ 2) (X ω)}ᶜ ≤
        ENNReal.ofReal (Real.exp (-((A₀ + 2) * T))) := by
      refine le_trans (le_of_eq ?_) e2
      have := Measure.map_apply (μ := μ) (hX.meas.1.mono hle le_rfl) e1.compl
      rw [hX.law] at this
      exact this.symm
    have hO := select_inter hTr hW hEm hEμ
    have hGe : HybGeom (u ^ (gluePow B + 2)) T
        { W with A := W.A ∩ {ω | PotForm (u ^ 6 * h ^ 2) (X ω)} } :=
      couple_geom w3 w5 w8 w6 ham (by norm_num) hG
    refine ⟨l, inferInstance, { W with A := W.A ∩ {ω | PotForm (u ^ 6 * h ^ 2) (X ω)} },
      ⟨w1, w2, w3, w10⟩, hGe, hO, Or.inr ⟨rfl, fun ω h M => ?_⟩, fun ω h M i => ?_⟩
    · have h0 : (W.pt X ω M).Direct (gluePar 1 (4 * acap)) :=
        e3 (W.pt X ω M) w1 w2 w3 w4 w5 w6 (congrFun w9 ω) h.2 (hW.good ω h.1 M).host
      rwa [← couple_cut W _ X ω M] at h0
    · have h0 := hLi ω h.1 M i
      rw [couple_cut]
      rw [← w6] at h0
      exact h0

end AndersonEdge
