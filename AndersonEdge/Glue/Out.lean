module

public import AndersonEdge.Glue.Host
public import AndersonEdge.Glue.LiftLate
public import AndersonEdge.Glue.Lists
public import AndersonEdge.Lift.WarmLift

/-!
# The warm host on the physical lattice

§25.3 [sub:common-path-3], last paragraph: Lemma 21 [lem:warm-lift] gives the actual host with the
operator `H⁰_{s_w} − T_*`, the low data and the high data at the entrance of Proposition 17
[pr:continuation], and (17.3) [eq:W3] on all the original lists. The number and the side of the
tiles, the map of the two grids and the bounds of the field are in `GlueGeom`.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Assign Anderson2D.Spatial

noncomputable section

namespace AndersonEdge

/-- The physical grid of Proposition 22 [pr:common] at the size `u`: the clock, the edge family with
`d ≤ d₀`, and the scaled side between `e^{4T}` and `e^{6T}`. -/
structure PhysScale (cT d₀ u T M d h : ℝ) (l : ℕ) : Prop where
  /-- The clock. -/
  clock : Real.sqrt u ≤ T ∧ T ≤ cT * u
  /-- The grid. -/
  grid : EdgeGrid u T M d h
  /-- The distance to the edge. -/
  energy : d ≤ d₀
  /-- The scaled side. -/
  side : Real.exp (4 * T) ≤ h * l ∧ h * l ≤ Real.exp (6 * T)

/-- The lattice of the construction is the primed grid with the comparison (23.4) [eq:G43] on the
event, or it is the physical lattice, §23.1 [sub:warm-lift-1]. -/
def GlueBranch {Ω : Type} {l l' : ℕ} [NeZero l] [NeZero l'] (c : LiftPar) (b B D : ℝ)
    (X : Ω → Site l → ℝ) (W : GlueObj Ω l l') : Prop :=
  (∀ ω ∈ W.A, (W.pt X ω).Ok c b B D) ∨ ∃ e : l' = l, ∀ ω ∈ W.A,
    LiftData.Direct (e ▸ W.pt X ω : LiftData l l) c

/-- The geometry of the warm host of §25.3 [sub:common-path-3]: the number of tiles, the mesh of the
construction, the map of the grids of §23.1 [sub:warm-lift-1], and `1/32 ≤ y ≤ 1` for the physical
field on the event. -/
structure GlueGeom {Ω : Type} {l l' : ℕ} [NeZero l] [NeZero l'] (B T : ℝ) (X : Ω → Site l → ℝ)
    (W : GlueObj Ω l l') : Prop where
  /-- The number of tiles on an axis is the one of §25.2 [sub:common-path-2], and there are at most
  `e^{12T}` tiles. -/
  count : W.k = glueCount W.u B l' ∧ (W.k : ℝ) ^ 2 ≤ Real.exp (12 * T)
  /-- The mesh of the construction. -/
  mesh : W.u ^ (-(2 * B)) / 2 ≤ W.h' ∧ W.h' ≤ 1
  /-- The map of the grids, with its tolerance. -/
  map : LiftMap W.h W.h' W.η W.a₀ ∧ W.η ≤ 8 * W.u ^ (-B)
  /-- The physical field. -/
  field : ∀ ω ∈ W.A, ∀ x, 1 / 32 ≤ (W.pt X ω).dat.y x ∧ (W.pt X ω).dat.y x ≤ 1

/-- The mesh is at most one. -/
private theorem out_mesh {u T M d h : ℝ} (hu : 1 ≤ u) (hT : 1 ≤ T) (hg : EdgeGrid u T M d h)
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

/-- The point of an object does not read the event. -/
private theorem out_pt {Ω : Type} {l l' : ℕ} (W : GlueObj Ω l l') (E : Set Ω) (X : Ω → Site l → ℝ)
    (ω : Ω) : GlueObj.pt { W with A := E } X ω = W.pt X ω := by
  simp only [GlueObj.pt]

/-- Two exceptional events. -/
private theorem out_cut {Ω : Type} {mp : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {l l' : ℕ} [NeZero l] [NeZero l'] {c : LiftPar} {b B e₀ CP Ca aT D₁ T : ℝ} {Mo : ℕ}
    {Ck : ℕ → ℝ} {X : Ω → Site l → ℝ} {W : GlueObj Ω l l'} (hT : 1 ≤ T)
    (H : GlueOut mp μ c b B e₀ CP Ca (aT + 1) D₁ T Mo Ck X W) {E : Set Ω}
    (hE : MeasurableSet[mp] E) (hμ : μ Eᶜ ≤ ENNReal.ofReal (Real.exp (-((aT + 1) * T)))) :
    GlueOut mp μ c b B e₀ CP Ca aT D₁ T Mo Ck X { W with A := W.A ∩ E } := by
  refine ⟨H.meas, ⟨H.event.1.inter hE, ?_⟩, H.layers, ⟨H.charge.1, fun ω h => H.charge.2 ω h.1⟩,
    H.tiles, fun ω h => H.rank ω h.1, fun ω h => ?_⟩
  swap
  · rw [out_pt]
    exact H.good ω h.1
  rw [Set.compl_inter]
  refine (measure_union_le _ _).trans ((add_le_add H.event.2 hμ).trans ?_)
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : Real.exp (-((aT + 1) * T)) = Real.exp (-(aT * T)) * Real.exp (-T) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-T) ≤ 1 / 2 := by
    have a1 : Real.exp (-T) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
    have a2 := Real.exp_one_gt_d9
    rw [Real.exp_neg 1] at a1
    refine a1.trans ?_
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  rw [h1]
  nlinarith [Real.exp_pos (-(aT * T))]

/-- The count of eigenvalues from (20.5) [eq:L6]. -/
private theorem out_gram {l q : ℕ} [NeZero l] {d : RespData l} {S : Matrix (Site l) (Fin q) ℝ}
    {cw Cw : ℝ} (hC : 0 < Cw) (h : ListOut d S cw Cw) : GramCount d S (min cw (1 / Cw)) := by
  intro hS
  have h1 := listOut_count hC h hS
  have h0 : 0 ≤ (q : ℝ) / Real.log (2 + q) :=
    div_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) q]))
  refine (mul_le_mul_of_nonneg_right (min_le_left _ _) h0).trans (h1.trans ?_)
  exact_mod_cast Fintype.card_subtype_mono _ _ fun i hi => (min_le_right cw (1 / Cw)).trans hi

/-- The count of eigenvalues with half the constant. -/
private theorem out_half {l q : ℕ} [NeZero l] {d : RespData l} {S : Matrix (Site l) (Fin q) ℝ}
    {c : ℝ} (hc : 0 < c) (h : GramCount d S c) : GramCount d S (c / 2) := by
  intro hS
  refine le_trans ?_ ((h hS).trans ?_)
  · exact mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (Nat.cast_nonneg _)
      (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) q])))
  · exact_mod_cast Fintype.card_subtype_mono _ _ fun j hj => le_trans (by linarith) hj

/-- The lengths of the lists are at most `u`. -/
private theorem out_len {CL : ℝ} (hCL : 0 < CL) : ∃ uL : ℝ, ∀ u : ℝ, uL ≤ u →
    CL * u * glueBase u ^ (-(0.04 : ℝ)) ≤ u := by
  refine ⟨max 1 (CL ^ (250000 : ℝ)), fun u hu => ?_⟩
  have hu1 : 1 ≤ u := (le_max_left _ _).trans hu
  have hu0 : 0 < u := by linarith
  have a1 : glueBase u ^ (-(0.04 : ℝ)) = u ^ (-(1 / 250000 : ℝ)) := by
    unfold glueBase; rw [← Real.rpow_mul hu0.le]; norm_num
  have a2 : CL ≤ u ^ (1 / 250000 : ℝ) := by
    have := Real.rpow_le_rpow (Real.rpow_pos_of_pos hCL _).le ((le_max_right _ _).trans hu)
      (show (0 : ℝ) ≤ 1 / 250000 by norm_num)
    rwa [← Real.rpow_mul hCL.le, show (250000 : ℝ) * (1 / 250000) = 1 by norm_num,
      Real.rpow_one] at this
  rw [a1, Real.rpow_neg hu0.le]
  have a3 := Real.rpow_pos_of_pos hu0 (1 / 250000 : ℝ)
  calc CL * u * (u ^ (1 / 250000 : ℝ))⁻¹ ≤ u ^ (1 / 250000 : ℝ) * u * (u ^ (1 / 250000 : ℝ))⁻¹ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a2 hu0.le) (inv_pos.2 a3).le
    _ = u := by field_simp

/-- The kernel of a state of a real symmetric matrix is symmetric. -/
private theorem out_symm {l : ℕ} [NeZero l] {H : Matrix (Site l) (Site l) ℂ} (hH : RealSym H)
    (E γ : ℝ) (p : (Site l → ℝ) × ℝ) : (stateData' H E γ p).Gᵀ = (stateData' H E γ p).G := by
  have h1 : Hᵀ = H := by
    ext x z
    have a1 := congrFun (congrFun hH.1 x) z
    rw [conjTranspose_apply] at a1
    rw [transpose_apply, ← a1]
    exact (Complex.conj_eq_iff_im.2 (hH.2 z x)).symm
  unfold stateData' stateG' fieldPencil respHam'
  simp only
  rw [transpose_nonsing_inv]
  refine congrArg (fun M : Matrix (Site l) (Site l) ℂ => M⁻¹) ?_
  simp only [transpose_sub, transpose_add, transpose_smul, transpose_one, diagonal_transpose, h1]

/-- `A − ∑T_j − diag q` is real symmetric for signed layers. -/
private theorem out_resid {l : ℕ} [NeZero l] {h K : ℝ} {nl : ℕ} {cg : Fin nl → CellGrid l}
    {D : Fin nl → Matrix (Site l) (Site l) ℂ} (hD : SignedLayers h K cg D) (q : Site l → ℝ) :
    RealSym (Anderson2D.hopping l - residSum D q) := by
  have h0 : RealSym (Anderson2D.hopping l) := Probe.realSym_hopping
  have h1 : (∑ j, D j).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_sum]
    exact Finset.sum_congr rfl fun j _ => (hD.real j).1
  have h2 : (diagonal fun x => ((q x : ℝ) : ℂ)).IsHermitian :=
    isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal _)
  refine ⟨h0.1.sub (h1.add h2), fun x z => ?_⟩
  unfold residSum
  rw [Matrix.sub_apply, Matrix.add_apply, Complex.sub_im, Complex.add_im, h0.2, Matrix.sum_apply,
    Complex.im_sum, Finset.sum_eq_zero fun j _ => (hD.real j).2 x z]
  by_cases h : x = z
  · rw [h, diagonal_apply_eq, Complex.ofReal_im]; norm_num
  · rw [diagonal_apply_ne _ h, Complex.zero_im]; norm_num

/-- The root of the state on the lattice of the construction is the given one. -/
private theorem out_root {l l' : ℕ} [NeZero l] [NeZero l'] {P : LiftData l l'} {c : LiftPar}
    (hu : 1 ≤ P.u) (hh : 0 < P.h') (H : P.Host c) : P.dat'.ν = P.ν := by
  have hu0 : 0 < P.u := by linarith
  have h1 : warmBeta P.u P.h' = remVar (1 / P.u) (liftTime P.u P.h') :=
    (point_scale (l := l') hu hh).2.1
  have h2 : P.q₀ < 1 := by linarith [H.gap_lt.2, Real.rpow_pos_of_pos hu0 (-c.κ)]
  have h3 : IsGappedRoot (respHam' P.base' P.X') (4 - P.d')
      (remVar (1 / P.u) (liftTime P.u P.h')) P.q₀ P.ν := by
    rw [← h1]
    exact ⟨H.root, H.gap_lt.1, h2, H.gap⟩
  unfold LiftData.dat' stateData'
  exact (rootField_eq' (p := (P.X', liftTime P.u P.h')) (out_resid H.layers P.q) h3
    (by positivity)).2

/-- `1/16 ≤ Im ν' ≤ 9/16` for the root on the lattice of the construction. -/
private theorem out_im {l l' : ℕ} [NeZero l] [NeZero l'] {cT b B e₀ CP : ℝ} {Mo : ℕ} {Ck : ℕ → ℝ}
    {P : LiftData l l'} {part' : CellGrid l'} (H : HostGood (gluePar cT) b B e₀ CP Mo Ck P part')
    (x : Site l') : 1 / 16 ≤ (P.ν x).im ∧ (P.ν x).im ≤ 9 / 16 := by
  obtain ⟨-, h1, h2⟩ := H.host.near
  have h3 := (Complex.abs_im_le_norm (P.ν x - P.m)).trans ((h2 x).trans h1)
  rw [Complex.sub_im, abs_le] at h3
  have h4 : (gluePar cT).ym / 2 = 1 / 16 := by norm_num [gluePar]
  rw [h4] at h3
  have h5 := H.center
  constructor <;> linarith

/-- The physical field on the primed grid: it is within `u^{−2}` of `ν'(a₀x) + c`, `c` real. -/
private theorem out_field {l l' : ℕ} [NeZero l] [NeZero l'] {cT b B e₀ CP C₀ : ℝ} {Mo : ℕ}
    {Ck : ℕ → ℝ} {P : LiftData l l'} {part' : CellGrid l'} (hu : 8 ≤ P.u)
    (H : HostGood (gluePar cT) b B e₀ CP Mo Ck P part') (hP : LiftOut P C₀ 2) (x : Site l) :
    1 / 32 ≤ P.dat.y x ∧ P.dat.y x ≤ 1 := by
  have h1 := (Complex.abs_im_le_norm (P.dat.ν x - P.ν₀ x)).trans (hP.field x)
  have h2 : P.u ^ (-(2 : ℝ)) ≤ 1 / 64 := by
    rw [Real.rpow_neg (by linarith), Real.rpow_two, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have h3 : (P.ν₀ x).im = (P.ν (fibreSite P.a₀ x)).im := by
    unfold LiftData.ν₀
    rw [Complex.add_im, Complex.ofReal_im, add_zero]
  rw [Complex.sub_im, h3, abs_le] at h1
  have h4 := out_im H (fibreSite P.a₀ x)
  unfold RespData.y
  constructor <;> linarith

/-- The physical field on the direct mesh, where the two states are equal. -/
private theorem out_same {l : ℕ} [NeZero l] {cT b B e₀ CP : ℝ} {Mo : ℕ} {Ck : ℕ → ℝ}
    {P : LiftData l l} {part' : CellGrid l} (hu : 1 ≤ P.u) (hh : 0 < P.h')
    (H : HostGood (gluePar cT) b B e₀ CP Mo Ck P part') (hP : P.dat = P.dat') (x : Site l) :
    1 / 32 ≤ P.dat.y x ∧ P.dat.y x ≤ 1 := by
  unfold RespData.y
  rw [hP, out_root hu hh H.host]
  have h1 := out_im H x
  constructor <;> linarith

/-- The geometry of an object with a smaller event, from its data and the field on this event. -/
private theorem out_geom {Ω : Type} {l l' : ℕ} [NeZero l] [NeZero l'] {B T : ℝ}
    {X : Ω → Site l → ℝ} {W : GlueObj Ω l l'} (E : Set Ω)
    (h1 : W.k = glueCount W.u B l' ∧ (W.k : ℝ) ^ 2 ≤ Real.exp (12 * T))
    (h2 : W.u ^ (-(2 * B)) / 2 ≤ W.h' ∧ W.h' ≤ 1)
    (h3 : LiftMap W.h W.h' W.η W.a₀ ∧ W.η ≤ 8 * W.u ^ (-B))
    (h4 : ∀ ω ∈ W.A, ω ∈ E → ∀ x, 1 / 32 ≤ (W.pt X ω).dat.y x ∧ (W.pt X ω).dat.y x ≤ 1) :
    GlueGeom B T X { W with A := W.A ∩ E } := by
  refine ⟨h1, h2, h3, fun ω h x => ?_⟩
  rw [out_pt]
  exact h4 ω h.1 h.2 x

/-- The host with the pushed lists, for every map of §23.1 [sub:warm-lift-1], with the number of
tiles on an axis. -/
private theorem out_core' (hE : EdgeListsStmt) (cT aT B : ℝ) (hcT : 0 < cT) (haT : 0 < aT)
    (hB : 1 ≤ B) : ∃ d₀ CP : ℝ, 0 < d₀ ∧ 0 < CP ∧ ∀ M₀ : ℕ, 60 ≤ M₀ →
    ∃ (Ck₀ : ℕ → ℝ) (b' B' : ℝ), 0 < b' ∧ b' ≤ B' ∧ ∀ Mo : ℕ, M₀ ≤ Mo → ∃ Ck : ℕ → ℝ,
    (∀ i, 0 ≤ Ck i) ∧ (∀ j, 2 * j ≤ M₀ → Ck j = Ck₀ j) ∧
    ∀ e₀ D₁ cs Cs CL Cl : ℝ, 0 < e₀ → 0 < D₁ → 0 < cs → 0 < Cs → 0 < CL → 0 ≤ Cl →
    ∃ cw Cw u₀ : ℝ, 0 < cw ∧ 0 < Cw ∧
    ∀ (u T M' d' h h' η : ℝ) (l l' : ℕ) [NeZero l] [NeZero l'] (a₀ : ZMod l → ZMod l'), u₀ ≤ u →
    0 < h → LiftMap h h' η a₀ → η ≤ 8 * u ^ (-B) → PolyScale cT B d₀ u T M' d' h' l' →
    ∀ (ι : Type) [Fintype ι] (kk : ι → ℕ) (S : ∀ i, Matrix (Site l) (Fin (kk i)) ℝ),
    ListFam h u B cs Cs CL Cl kk S →
    ∀ (Ω : Type) (mp : MeasurableSpace Ω) [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (X' : Ω → Site l' → ℝ) (S₁ : Ω → ℕ → ℝ),
    SeededPast mp μ (warmVar u h') X' S₁ → ∃ W : GlueObj Ω l' l',
      (W.u = u ∧ W.d = d' ∧ W.h = h' ∧ W.d' = d' ∧ W.h' = h' ∧ W.a₀ = id ∧ W.δ = 1 ∧ W.η = 0 ∧
        W.X' = X' ∧ W.k = glueCount u B l' ∧ (W.k : ℝ) ^ 2 ≤ Real.exp (12 * T)) ∧
      GlueOut mp μ (gluePar cT) b' B' e₀ CP (chargeMax aT) (aT + 1) D₁ T Mo Ck X' W ∧
      ∀ ω ∈ W.A, ∀ i, ListOut (W.pt X' ω).dat' (pushList a₀ (S i)) cw Cw := by
  have hB0 : 0 < B := by linarith
  obtain ⟨d₀, CP, hd₀, hCP, Hp⟩ := poly_host hE cT B hcT hB
  refine ⟨d₀, CP, hd₀, hCP, fun M₀ hM₀ => ?_⟩
  obtain ⟨Ck₀, b', B', hb', hbB, Hp⟩ := Hp M₀ hM₀
  refine ⟨Ck₀, b', B', hb', hbB, fun Mo hMo => ?_⟩
  obtain ⟨Ck, hCk, hCk₀, Hp⟩ := Hp Mo hMo
  refine ⟨Ck, hCk, hCk₀, fun e₀ D₁ cs Cs CL Cl he hD₁ hcs hCs hCL hCl => ?_⟩
  obtain ⟨cw, Cw, u₁, hcw, hCw, Hp⟩ := Hp e₀ D₁ aT (cs / 2) (Cs + 1) CL Cl he hD₁ haT (by linarith)
    (by linarith) hCL hCl
  obtain ⟨u₂, -, H2⟩ := lists_push B cs Cs hB hcs hCs
  obtain ⟨u₃, -, H3⟩ := lists_near B (cs / 2) (Cs + 1) hB0 (by linarith)
  obtain ⟨u₄, -, H4⟩ := lists_primary B cs Cs CL Cl hB hcs hCs hCL hCl
  obtain ⟨u₅, hu₅, H5⟩ := glue_tiles cT B hcT hB0
  refine ⟨cw, Cw, max u₁ (max u₂ (max u₃ (max u₄ u₅))), hcw, hCw, ?_⟩
  intro u T M' d' h h' η l l' _ _ a₀ hu hh ha hη hs ι _ kk S hS Ω mp _ μ _ X' S₁ hX
  have g1 : u₁ ≤ u := (le_max_left _ _).trans hu
  have hu := (le_max_right _ _).trans hu
  have g2 : u₂ ≤ u := (le_max_left _ _).trans hu
  have hu := (le_max_right _ _).trans hu
  have g3 : u₃ ≤ u := (le_max_left _ _).trans hu
  have hu := (le_max_right _ _).trans hu
  have g4 : u₄ ≤ u := (le_max_left _ _).trans hu
  have g5 : u₅ ≤ u := (le_max_right _ _).trans hu
  have hu4 : 4 ≤ u := hu₅.trans g5
  have hu0 : 0 < u := by linarith
  have hh' : 0 < h' := hh.trans_le ha.mesh.2.1
  obtain ⟨t1, t2, t3, t4, -⟩ := H5 u T h' l' g5 hs.clock.1 hs.clock.2 hs.mesh.1 hs.mesh.2 hs.side.1
    hs.side.2
  have hk : 4 ≤ glueCount u B l' := by exact_mod_cast hu4.trans t1
  have ht : 0 < Host.tileLen l' (glueCount u B l') := by
    exact_mod_cast (Real.rpow_pos_of_pos hu0 _).trans_le t4
  have hnp : NeZero (glueSide u B l') := ⟨by unfold glueSide; omega⟩
  have hP : ∀ i, PrimaryList h' u (cs / 2) (Cs + 1) (pushList a₀ (S i)) := fun i =>
    H2 l l' u h h' η a₀ g2 hh hh' ha hη _ (S i) (hS.cols i)
  choose tl htl using fun i => H3 u h' l' (glueCount u B l') g3 hs.mesh.1 rfl hk _
    (pushList a₀ (S i)) (hS.len i).1 (hP i)
  have hT := H4 l l' (glueCount u B l') (glueSide u B l') u h h' η a₀ g4 hh ha ha.onto hη
    hs.mesh.1 hs.mesh.2 rfl hk rfl ι kk S hS tl htl
  obtain ⟨W, ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10⟩, hW, hL⟩ := Hp u T M' d' h' l' g1 hs
    (glueSide u B l') rfl ι kk (fun i => pushList a₀ (S i)) tl htl hP
    ⟨fun a i => (hT a).1 i, fun a q => (hT a).2 q⟩ Ω mp μ X' S₁ hX
  exact ⟨W, ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, by rw [w10]; exact t3⟩,
    hW, hL⟩

/-- The identity map of the grid does not change a list. -/
private theorem out_push {l q : ℕ} [NeZero l] (S : Matrix (Site l) (Fin q) ℝ) :
    pushList id S = S := by
  ext x j
  unfold pushList
  rw [of_apply, Finset.sum_filter, Finset.sum_eq_single x]
  · exact ite_eq_left (Prod.ext rfl rfl)
  · intro y _ hy
    exact ite_eq_right fun h => hy h
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The physical data of the two grids do not enter the bounds of the construction. -/
private theorem out_good {Ω : Type} {l l' : ℕ} [NeZero l] [NeZero l'] (W : GlueObj Ω l' l')
    (u d h δ η : ℝ) (a₀ : ZMod l → ZMod l') (h1 : W.u = u) (h2 : W.d = W.d') (h3 : W.h = W.h')
    (h4 : W.δ = 1) (h5 : W.η = 0) (h6 : W.a₀ = id) (c : LiftPar) (b B e₀ CP : ℝ) (Mo : ℕ)
    (Ck : ℕ → ℝ) (X : Ω → Site l → ℝ) (V : GlueObj Ω l l')
    (hV : V = ⟨⟨u, d, h, W.d', W.h', δ, η, a₀, W.nl, W.cg, W.q₀, W.m, W.e⟩, W.k, W.part, W.X',
      W.Bl, W.ν, W.BA, W.A⟩) (ω : Ω) :
    (V.pt X ω).dat' = (W.pt W.X' ω).dat' ∧ (HostGood c b B e₀ CP Mo Ck (V.pt X ω) V.part ↔
      HostGood c b B e₀ CP Mo Ck (W.pt W.X' ω) W.part) := by
  rcases W with ⟨⟨Wu, Wd, Wh, Wd', Wh', Wδ, Wη, Wa, nl, cg, q₀, m, e⟩, k, part, X', Bl, ν, BA, A⟩
  simp only at h1 h2 h3 h4 h5 h6 Bl
  subst h1 h2 h3 h4 h5 h6 hV
  exact hostGood_direct ⟨Wu, d, h, Wd, Wh, δ, η, a₀, nl, cg, q₀, m, e⟩ c b B e₀ CP Mo Ck (X ω)
    (X' ω) (Bl ω) (ν ω) part

/-- The warm host for both branches of §23.1 [sub:warm-lift-1], with the geometry of its tiles. -/
theorem warm_host' (hE : EdgeListsStmt) (cT aT D : ℝ) (hcT : 0 < cT) (haT : 0 < aT)
    (hD : 0 < D) : ∃ b₀ : ℝ,
    ∀ b : ℝ, b₀ ≤ b → ∃ B₀ : ℝ, 1 ≤ B₀ ∧ ∀ B : ℝ, B₀ ≤ B → ∃ d₀ CP : ℝ, 0 < d₀ ∧ 0 < CP ∧
    ∀ M₀ : ℕ, 60 ≤ M₀ →
    ∃ (Ck₀ : ℕ → ℝ) (b' B' : ℝ), 0 < b' ∧ b' ≤ B' ∧ ∀ Mo : ℕ, M₀ ≤ Mo → ∃ Ck : ℕ → ℝ,
    (∀ i, 0 ≤ Ck i) ∧ (∀ j, 2 * j ≤ M₀ → Ck j = Ck₀ j) ∧
    ∀ e₀ D₁ cs Cs CL Cl : ℝ, 0 < e₀ → 0 < D₁ → 0 < cs → 0 < Cs → 0 < CL → 0 ≤ Cl →
    ∃ cw Cw c' u₀ : ℝ, 0 < cw ∧ 0 < Cw ∧ 0 < c' ∧ ∀ (u T M d h : ℝ) (l : ℕ) [NeZero l], u₀ ≤ u →
    PhysScale cT d₀ u T M d h l → ∀ (ι : Type) [Fintype ι] (kk : ι → ℕ)
      (S : ∀ i, Matrix (Site l) (Fin (kk i)) ℝ), ListFam h u B cs Cs CL Cl kk S →
    ∀ (Ω : Type) (mp : MeasurableSpace Ω) [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (X : Ω → Site l → ℝ) (S₁ : Ω → ℕ → ℝ),
    SeededPast mp μ (warmVar u h) X S₁ → ∃ (l' : ℕ) (_ : NeZero l') (W : GlueObj Ω l l'),
      (W.u = u ∧ W.d = d ∧ W.h = h ∧ (W.k : ℝ) ^ 2 ≤ Real.exp (12 * T)) ∧
      GlueOut mp μ (gluePar cT) b' B' e₀ CP (chargeMax aT) aT D₁ T Mo Ck X W ∧
      GlueBranch (gluePar cT) b B D X W ∧
      GlueGeom B T X W ∧
      ∀ ω ∈ W.A, ∀ i, ListOut (W.pt X ω).dat' (pushList W.a₀ (S i)) cw Cw ∧
        GramCount (W.pt X ω).dat (S i) c' := by
  have hc : (gluePar cT).Ok := ⟨by norm_num [gluePar], by norm_num [gluePar],
    by simp only [gluePar]; linarith, by norm_num [gluePar]⟩
  obtain ⟨C₀, hC₀, Hex⟩ := lift_exact (gluePar cT) hc
  obtain ⟨Dx, bx, Hex⟩ := Hex 2 two_pos
  obtain ⟨D', hD'⟩ : ∃ D', D' = max D Dx := ⟨_, rfl⟩
  obtain ⟨b₁, Hw⟩ := warm_lift (gluePar cT) cT (aT + 1) D' hcT le_rfl (by linarith)
    (hD' ▸ lt_max_of_lt_left hD)
  refine ⟨max 1 (max bx b₁), fun b hb => ?_⟩
  have hb1 : 1 ≤ b := (le_max_left _ _).trans hb
  obtain ⟨Bx, Hex⟩ := Hex b (((le_max_left _ _).trans (le_max_right _ _)).trans hb)
  obtain ⟨B₁, Hw⟩ := Hw b (((le_max_right _ _).trans (le_max_right _ _)).trans hb)
  refine ⟨max (b + 2) (max Bx B₁), by linarith [le_max_left (b + 2) (max Bx B₁)], fun B hB => ?_⟩
  have hBb : b + 2 ≤ B := (le_max_left _ _).trans hB
  have hB1 : 1 ≤ B := by linarith
  obtain ⟨ux, Hex⟩ := Hex B (((le_max_left _ _).trans (le_max_right _ _)).trans hB) 0
  obtain ⟨uw, Hw⟩ := Hw B (((le_max_right _ _).trans (le_max_right _ _)).trans hB)
  obtain ⟨d₁, CP, hd₁, hCP, Hc⟩ := out_core' hE cT aT B hcT haT hB1
  refine ⟨min d₁ (1 / 4), CP, lt_min hd₁ (by norm_num), hCP, fun M₀ hM₀ => ?_⟩
  obtain ⟨Ck₀, b', B', hb', hbB, Hc⟩ := Hc M₀ hM₀
  refine ⟨Ck₀, b', B', hb', hbB, fun Mo hMo => ?_⟩
  obtain ⟨Ck, hCk, hCk₀, Hc⟩ := Hc Mo hMo
  refine ⟨Ck, hCk, hCk₀, fun e₀ D₁ cs Cs CL Cl he hD₁ hcs hCs hCL hCl => ?_⟩
  obtain ⟨cw, Cw, uc, hcw, hCw, Hc⟩ := Hc e₀ D₁ cs Cs CL Cl he hD₁ hcs hCs hCL hCl
  have hc' : 0 < min cw (1 / Cw) := lt_min hcw (by positivity)
  obtain ⟨ug, -, Hg⟩ := gramCount_lift _ hc'
  obtain ⟨us, Hs⟩ := lift_sizes
  obtain ⟨ul, Hl⟩ := lift_choice cT b B hcT hb1 hBb
  obtain ⟨ue, He⟩ := direct_event (gluePar cT) cT (aT + 1) hcT (by linarith)
  obtain ⟨uL, HL⟩ := out_len hCL
  refine ⟨cw, Cw, min cw (1 / Cw) / 2, 8 + 4 / d₁ + |ux| + |uw| + |uc| + |ug| + |us| + |ul| + |ue| +
    |uL|, hcw, hCw, half_pos hc', ?_⟩
  intro u T M d h l _ hu hs ι _ kk S hS Ω mp _ μ _ X S₁ hX
  have p0 : 0 < 4 / d₁ := by positivity
  have p1 := abs_nonneg ux
  have p2 := abs_nonneg uw
  have p3 := abs_nonneg uc
  have p4 := abs_nonneg ug
  have p5 := abs_nonneg us
  have p6 := abs_nonneg ul
  have p7 := abs_nonneg ue
  have p8 := abs_nonneg uL
  have qx : ux ≤ u := by linarith [le_abs_self ux]
  have qw : uw ≤ u := by linarith [le_abs_self uw]
  have qc : uc ≤ u := by linarith [le_abs_self uc]
  have qg : ug ≤ u := by linarith [le_abs_self ug]
  have qs : us ≤ u := by linarith [le_abs_self us]
  have ql : ul ≤ u := by linarith [le_abs_self ul]
  have qe : ue ≤ u := by linarith [le_abs_self ue]
  have qL : uL ≤ u := by linarith [le_abs_self uL]
  have hu8 : 8 ≤ u := by linarith
  have hu4 : 4 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hT1 : 1 ≤ T := le_trans (by rw [Real.one_le_sqrt]; exact hu1) hs.clock.1
  have hh1 : h ≤ 1 := out_mesh hu1 hT1 hs.grid (hs.energy.trans (min_le_right _ _))
  obtain ⟨hh, z1, z2, -⟩ := Hs l u T M d h qs hs.clock.1 hs.grid hh1 hs.side.1 hs.side.2
  have hle : mp ≤ _ := hX.le
  have hlen : ∀ i, (kk i : ℝ) ≤ u := fun i => (hS.len i).2.trans (HL u qL)
  by_cases hbr : h < u ^ (-(2 * B)) / 2
  · obtain ⟨M', d', h', l', p, hLS, hp1, -, hpd, hl1, -, -, hinv⟩ := Hl u T M d h l ql hs.clock.1
      hs.clock.2 hs.grid hs.side.1 hs.side.2 hbr
    have hl' : NeZero l' := ⟨by omega⟩
    have r1 : u ^ (-B) ≤ 1 / 4 := by
      have a1 : u ^ (-B) ≤ u ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
      rw [Real.rpow_neg_one, inv_eq_one_div] at a1
      exact a1.trans (one_div_le_one_div_of_le (by norm_num) hu4)
    have r0 := Real.rpow_pos_of_pos hu0 (-B)
    have hh' : 0 < h' := lt_of_lt_of_le (by positivity) hLS.mesh.1
    have h1' : h' ≤ 1 := by linarith [hLS.mesh.2]
    have hhh : h ≤ h' := hLS.ratio.2.trans (by nlinarith)
    obtain ⟨a₀, ha⟩ := liftMap_exists hh hhh h1' hLS.side.2.2
    obtain ⟨η, hη⟩ : ∃ η, η = 3 * h / h' + h' := ⟨_, rfl⟩
    rw [← hη] at ha
    have hη8 : η ≤ 8 * u ^ (-B) := by
      have a1 : 3 * h / h' ≤ 6 * u ^ (-B) := by
        rw [div_le_iff₀ hh']; nlinarith [hLS.ratio.2]
      rw [hη]; linarith [hLS.mesh.2]
    obtain ⟨cg', o, o', hcp⟩ := cellPair_exists ha hp1 hpd
    obtain ⟨Y, S₂, hYm, hYi, hYl, hX'⟩ := couple_past hu1 hh hcp hX
    obtain ⟨-, A, hAm, hAμ, hAok⟩ := Hw l l' u T M d h M' d' h' (h' * p) η a₀ cg' o o' p qw hLS ha
      hη8 hcp Ω μ X Y (hX.meas.1.mono hle le_rfl) (hYm.mono hle le_rfl) hYi hX.law hYl
    have side1 : Real.exp (4 * T) ≤ h' * l' := hLS.side.2.2 ▸ hs.side.1
    have side2 : h' * l' ≤ Real.exp (6 * T) := hLS.side.2.2 ▸ hs.side.2
    obtain ⟨-, y1, y2, -⟩ := Hs l' u T M' d' h' qs hs.clock.1 hLS.coarse h1' side1 side2
    have hpoly : PolyScale cT B d₁ u T M' d' h' l' := by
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
    obtain ⟨W, ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, wk, w10⟩, hW, hLi⟩ :=
      Hc u T M' d' h h' η l l' a₀ qc hh ha hη8 hpoly ι kk S hS Ω mp μ _ S₂ hX'
    let V : GlueObj Ω l l' := ⟨⟨u, d, h, W.d', W.h', h' * p, η, a₀, W.nl, W.cg, W.q₀, W.m, W.e⟩,
      W.k, W.part, W.X', W.Bl, W.ν, W.BA, W.A⟩
    have key : ∀ ω, (V.pt X ω).dat' = (W.pt W.X' ω).dat' ∧
        (HostGood (gluePar cT) b' B' e₀ CP Mo Ck (V.pt X ω) V.part ↔
          HostGood (gluePar cT) b' B' e₀ CP Mo Ck (W.pt W.X' ω) W.part) := fun ω =>
      out_good W u d h (h' * p) η a₀ w1 (w2.trans w4.symm) (w3.trans w5.symm) w7 w8 w6 _ _ _ _ _ _
        _ X V rfl ω
    have hVo : GlueOut mp μ (gluePar cT) b' B' e₀ CP (chargeMax aT) (aT + 1) D₁ T Mo Ck X V := by
      have hW' := hW
      rw [← w9] at hW'
      refine ⟨hW.meas, hW.event, ?_, ?_, hW.tiles, ?_, fun ω h => (key ω).2.2 (hW'.good ω h)⟩
      · intro ω
        have := hW.layers ω
        rwa [w1] at this
      · have := hW.charge
        rwa [w1] at this
      · have := hW.rank
        rwa [w1] at this
    have hEm : MeasurableSet[mp] {ω | (X ω, Y ω) ∈ A} := (hX.meas.1.prodMk hYm) hAm
    have hO := out_cut hT1 hVo hEm hAμ
    have hOk : ∀ ω, ω ∈ W.A → (X ω, Y ω) ∈ A → (V.pt X ω).Ok (gluePar cT) b B D' := fun ω h1 h2 =>
      hAok ω h2 (V.pt X ω) rfl rfl rfl w4 w5 rfl rfl rfl rfl (congrFun w9 ω) (hVo.good ω h1).host
    have hx : ∀ ω, ω ∈ W.A → (X ω, Y ω) ∈ A → LiftOut (V.pt X ω) C₀ 2 := fun ω h1 h2 =>
      Hex l l' (V.pt X ω) qx (liftOk_mono hu1 (hD' ▸ le_max_right _ _) (hOk ω h1 h2))
    have hm : u ^ (-(2 * B)) / 2 ≤ W.h' ∧ W.h' ≤ 1 := by rw [w5]; exact hpoly.mesh
    have ha' : LiftMap h W.h' η a₀ := by rw [w5]; exact ha
    have hGe : GlueGeom B T X { V with A := V.A ∩ {ω | (X ω, Y ω) ∈ A} } :=
      out_geom _ ⟨wk, w10⟩ hm ⟨ha', hη8⟩ fun ω h1 h2 => out_field hu8 (hVo.good ω h1) (hx ω h1 h2)
    refine ⟨l', hl', { V with A := V.A ∩ {ω | (X ω, Y ω) ∈ A} }, ⟨rfl, rfl, rfl, w10⟩, hO,
      Or.inl fun ω h => ?_, hGe, fun ω h i => ?_⟩
    · rw [out_pt]
      exact liftOk_mono hu1 (hD' ▸ le_max_left _ _) (hOk ω h.1 h.2)
    rw [out_pt]
    have hLO : ListOut (V.pt X ω).dat' (pushList a₀ (S i)) cw Cw := by
      rw [(key ω).1, w9]; exact hLi ω h.1 i
    refine ⟨hLO, ?_⟩
    exact Hg l l' u a₀ (V.pt X ω).dat (V.pt X ω).dat' qg (hx ω h.1 h.2).entries.im
      (out_symm (out_resid (hVo.good ω h.1).host.layers _) _ _ _) _ (S i) (hlen i)
      (hS.cols i).1 (hS.cols i).2.1 (out_gram hCw hLO)
  · have hpoly : PolyScale cT B d₁ u T M d h l := ⟨hs.clock, hs.grid,
      ⟨hs.energy.trans (min_le_left _ _), z2⟩, ⟨not_lt.1 hbr, hh1⟩, hs.side⟩
    have ha : LiftMap (l := l) (l' := l) h h 0 id := liftMap_refl hh hh1 le_rfl
    obtain ⟨W, ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, wk, w10⟩, hW, hLi⟩ :=
      Hc u T M d h h 0 l l id qc hh ha (by positivity) hpoly ι kk S hS Ω mp μ X S₁ hX
    obtain ⟨e1, e2, e3⟩ := He l u T M d h qe hs.clock.1 hs.clock.2 hs.grid hh1 hs.side.1 hs.side.2
    have hEm : MeasurableSet[mp] {ω | PotForm (u ^ 6 * h ^ 2) (X ω)} := hX.meas.1 e1
    have hEμ : μ {ω | PotForm (u ^ 6 * h ^ 2) (X ω)}ᶜ ≤
        ENNReal.ofReal (Real.exp (-((aT + 1) * T))) := by
      refine le_trans (le_of_eq ?_) e2
      have := Measure.map_apply (μ := μ) (hX.meas.1.mono hle le_rfl) e1.compl
      rw [hX.law] at this
      exact this.symm
    have hO := out_cut hT1 hW hEm hEμ
    have hD0 : ∀ ω, ω ∈ W.A → PotForm (u ^ 6 * h ^ 2) (X ω) →
        (W.pt X ω).Direct (gluePar cT) := fun ω h1 h2 =>
      e3 (W.pt X ω) w1 w2 w3 w4 w5 w6 (congrFun w9 ω) h2 (hW.good ω h1).host
    have hst : ∀ ω, ω ∈ W.A → PotForm (u ^ 6 * h ^ 2) (X ω) →
        (W.pt X ω).dat = (W.pt X ω).dat' := fun ω h1 h2 =>
      have hDi := hD0 ω h1 h2
      (warm_direct (W.pt X ω) hDi.scale.mesh.1 hDi.same.1 hDi.same.2.1 hDi.same.2.2.1
        hDi.same.2.2.2).2.2.1
    have hη0 : W.η ≤ 8 * W.u ^ (-B) := by rw [w1, w8]; positivity
    have hGe : GlueGeom B T X { W with A := W.A ∩ {ω | PotForm (u ^ 6 * h ^ 2) (X ω)} } :=
      out_geom _ ⟨by rw [w1]; exact wk, w10⟩ (by rw [w1, w5]; exact hpoly.mesh)
        ⟨by rw [w3, w5, w8, w6]; exact ha, hη0⟩ fun ω h1 h2 => out_same (hu1.trans_eq w1.symm)
          (hh.trans_eq w5.symm) (hW.good ω h1) (hst ω h1 h2)
    refine ⟨l, inferInstance, { W with A := W.A ∩ {ω | PotForm (u ^ 6 * h ^ 2) (X ω)} },
      ⟨w1, w2, w3, w10⟩, hO, Or.inr ⟨rfl, fun ω h => ?_⟩, hGe, fun ω h i => ?_⟩
    · have := hD0 ω h.1 h.2
      rwa [← out_pt W _ X ω] at this
    rw [out_pt]
    have hLO : ListOut (W.pt X ω).dat' (S i) cw Cw := by
      have := hLi ω h.1 i
      rwa [out_push] at this
    have hw := hst ω h.1 h.2
    refine ⟨?_, ?_⟩
    · have h0 : pushList W.a₀ (S i) = S i := by rw [w6]; exact out_push _
      have h1 : ListOut (W.pt X ω).dat' (pushList W.a₀ (S i)) cw Cw := by rw [h0]; exact hLO
      exact h1
    · have h2 : GramCount (W.pt X ω).dat (S i) (min cw (1 / Cw)) := hw ▸ out_gram hCw hLO
      exact out_half hc' h2

variable {l l' n : ℕ} [NeZero l] [NeZero l'] {Ωs : Fin (n + 1) → Type}
  [∀ i, MeasurableSpace (Ωs i)]

/-- The native interval of Proposition 17 [pr:continuation] starts at the warm endpoint of the
construction, §25.4 [sub:common-path-4]: size, time, energy, the physical endpoint `X`, the matrix
`A − T_*`, the event, the lifted partition, the center, and the scales `b_i`, `e_i`. -/
structure Leg.AtWarm (L : Leg l n Ωs) (X : GridSpace (Site l) n Ωs → Site l → ℝ)
    (W : GlueObj (GridSpace (Site l) n Ωs) l l') (C₀ e₀ : ℝ) : Prop where
  /-- The size, the time and the energy. -/
  size : 0 < L.γ ∧ L.uSize = W.u ∧ L.t 0 = liftTime W.u W.h ∧ L.E = 4 - W.d
  /-- The event. -/
  event : L.A = W.A ∧ W.A.Nonempty
  /-- The potential and the matrix `A − T_*`. -/
  start : ∀ ω ∈ W.A, L.z₀ ω = X ω ∧ L.H0 ω = (W.pt X ω).base
  /-- The partition. -/
  part : L.part = liftCells W.a₀ W.part
  /-- The center `m + c`. -/
  center : ‖L.m₀ - W.m - (liftShift W.h W.h' : ℂ)‖ ≤ 1 / W.u
  /-- The scales `b_i` and `e_i`. -/
  scales : C₀ * Real.log W.u ≤ L.bi ∧ e₀ + 3 / W.u ≤ L.ei

/-- The output of the construction fills the entrance record of Lemma 21 [lem:warm-lift]: every
field, with thresholds `K` above the constants `C_k` and moments up to the order `2k ≤ M_o`. -/
theorem glue_fromWarm (cT b' B' CP : ℝ) (Mo : ℕ) (Ck : ℕ → ℝ) : ∃ u₀ : ℝ, 1 ≤ u₀ ∧
    ∀ (l l' n : ℕ) [NeZero l] [NeZero l'] (Ωs : Fin (n + 1) → Type) [∀ i, MeasurableSpace (Ωs i)]
      (P : ∀ i, Measure (Ωs i)) [∀ i, IsProbabilityMeasure (P i)] (k₀ : ℕ)
      (X : GridSpace (Site l) n Ωs → Site l → ℝ) (W : GlueObj (GridSpace (Site l) n Ωs) l l')
      (L : Leg l n Ωs) (C₀ e₀ Ca aT D₁ T ρ₀ Clab aH : ℝ) (low : Finset ℕ) (K : ℕ → ℝ) (k : ℕ)
      (Good : LiftData l l' → Prop), u₀ ≤ W.u →
    GlueOut (gridPast k₀) (gridMeasure P) (gluePar cT) b' B' e₀ CP Ca aT D₁ T Mo Ck X W →
    L.AtWarm X W C₀ e₀ → (∀ j ∈ low, j ≤ Mo ∧ Ck j ≤ K j) → 2 * k ≤ Mo →
    (∀ ω ∈ W.A, Good (W.pt X ω)) →
      L.FromWarm (gluePar cT) (glueLow ρ₀ b' B' Clab aH low K) Good k (W.pt X) W.part W.h C₀
        e₀ := by
  have hS : 0 ≤ ∑ j ∈ Finset.range (Mo + 1), |Ck j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨1 + ∑ j ∈ Finset.range (Mo + 1), |Ck j|, by linarith, ?_⟩
  intro l l' n _ _ Ωs _ P _ k₀ X W L C₀ e₀ Ca aT D₁ T ρ₀ Clab aH low K k Good hu H hL hK hk hG
  obtain ⟨s1, s2, s3, s4⟩ := hL.size
  have hu1 : 1 ≤ W.u := by linarith
  have hC : ∀ j ≤ Mo, Ck j ≤ W.u ^ (64 : ℝ) := fun j hj => by
    have a1 := Finset.single_le_sum (f := fun j => |Ck j|) (fun i _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
    have a2 : W.u ^ (1 : ℝ) ≤ W.u ^ (64 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
    rw [Real.rpow_one] at a2
    have a3 := le_abs_self (Ck j)
    linarith
  have hA : ∀ ω ∈ L.A, ω ∈ W.A := fun ω h => hL.event.1 ▸ h
  refine ⟨s1, by rw [s3, s2], fun ω h => hG ω (hA ω h), fun ω _ => ⟨s2.symm, rfl, s4⟩,
    fun ω h => hL.start ω (hA ω h), fun ω _ => hL.part, fun ω h =>
      ⟨(H.good ω (hA ω h)).gap.1.trans (min_le_right _ _), (H.good ω (hA ω h)).gap.2⟩,
    fun ω h => ⟨(H.good ω (hA ω h)).center.1, (H.good ω (hA ω h)).center.2, ?_⟩,
    fun ω h => (H.good ω (hA ω h)).form, fun ω h => ⟨fun j hj => ?_, fun i hi => ⟨⟨?_, ?_⟩,
      (H.good ω (hA ω h)).range⟩⟩, ?_, ?_, ?_⟩
  · rw [s2]; exact hL.center
  · exact ((H.good ω (hA ω h)).moments j (hK j hj).1).trans (hK j hj).2
  · exact ((H.good ω (hA ω h)).moments 0 (Nat.zero_le _)).trans (hC 0 (Nat.zero_le _))
  · exact ((H.good ω (hA ω h)).moments (2 * i) (by omega)).trans (hC _ (by omega))
  · rw [s2]; exact hL.scales.1
  · rw [s2]; exact hL.scales.2
  · rw [hL.event.1]; exact hL.event.2

/-- The warm host at `s_w` on the physical lattice, §25.3 [sub:common-path-3], with the geometry of
its tiles. -/
theorem warm_entrance' (hE : EdgeListsStmt) (cT aT : ℝ) (hcT : 0 < cT) (haT : 0 < aT)
    (low : Finset ℕ) (hlow : 0 ∈ low ∧ 60 ∈ low ∧ ∀ j ∈ low, j = 0 ∨ 60 ≤ j) :
    ∃ C₀ B d₀ CP : ℝ, 0 < C₀ ∧ 1 ≤ B ∧ 0 < d₀ ∧ 0 < CP ∧
    ∃ (Ck₀ : ℕ → ℝ) (b' B' : ℝ), 0 < b' ∧ b' ≤ B' ∧ ∀ ρ₀ Clab η : ℝ, 0 < ρ₀ → ρ₀ ≤ 1 / 32 →
    0 < Clab → 0 < η → η < min (1 / 8) b' →
    let cl := glueLow ρ₀ b' B' Clab 1 low fun j => max 1 (Ck₀ j)
    (cl.lifted η).Ok ∧ ∀ hi : Finset ℕ, ∃ (Mo : ℕ) (Ck : ℕ → ℝ), (∀ i, 0 ≤ Ck i) ∧
    (∀ j ∈ low, j ≤ Mo ∧ Ck j = Ck₀ j) ∧ ∀ e₀ D₁ cs Cs CL Cl : ℝ, 0 < e₀ → 0 < D₁ → 0 < cs →
    0 < Cs → 0 < CL → 0 ≤ Cl → ∃ c' u₀ : ℝ, 0 < c' ∧ ∀ (u T M d h : ℝ) (l : ℕ) [NeZero l], u₀ ≤ u →
    PhysScale cT d₀ u T M d h l → ∀ (ι : Type) [Fintype ι] (kk : ι → ℕ)
      (S : ∀ i, Matrix (Site l) (Fin (kk i)) ℝ), ListFam h u B cs Cs CL Cl kk S →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ i, MeasurableSpace (Ωs i)] (P : ∀ i, Measure (Ωs i))
      [∀ i, IsProbabilityMeasure (P i)] (k₀ : ℕ) (X : GridSpace (Site l) n Ωs → Site l → ℝ)
      (S₁ : GridSpace (Site l) n Ωs → ℕ → ℝ),
    SeededPast (gridPast k₀) (gridMeasure P) (warmVar u h) X S₁ →
      ∃ (l' : ℕ) (_ : NeZero l') (W : GlueObj (GridSpace (Site l) n Ωs) l l'),
        (W.u = u ∧ W.d = d ∧ W.h = h) ∧
        GlueOut (gridPast k₀) (gridMeasure P) (gluePar cT) b' B' e₀ CP (chargeMax aT) aT D₁ T Mo Ck
          X W ∧
        GlueGeom B T X W ∧
        (∀ ω ∈ W.A, ∀ i, GramCount (W.pt X ω).dat (S i) c') ∧
        ∀ L : Leg l n Ωs, L.AtWarm X W C₀ e₀ →
          L.Low (cl.lifted η) ∧ ∀ k ∈ hi, L.High k (Ck k + 1) := by
  have hc : (gluePar cT).Ok := ⟨by norm_num [gluePar], by norm_num [gluePar],
    by simp only [gluePar]; linarith, by norm_num [gluePar]⟩
  obtain ⟨C₁, D₁, b₁, k₁, hC₁, H₁⟩ := lift_low_late (gluePar cT) hc low (1 / 3) 23 (by norm_num)
    (by norm_num)
  obtain ⟨D₂, b₂, H₂⟩ := lift_high_late (gluePar cT) hc (1 / 3) 23 (by norm_num) (by norm_num)
  obtain ⟨C₂, hC₂, H₃⟩ := direct_low_late (gluePar cT) hc
  obtain ⟨b₀, H₀⟩ := warm_host' hE cT aT (max (max D₁ D₂) 1) hcT haT (lt_max_of_lt_right one_pos)
  obtain ⟨b, hb⟩ : ∃ b, b = max b₀ (max b₁ b₂) := ⟨_, rfl⟩
  obtain ⟨B₀, hB₀, H₀⟩ := H₀ b (hb ▸ le_max_left _ _)
  obtain ⟨B₁, H₁⟩ := H₁ b (hb ▸ (le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨B₂, H₂⟩ := H₂ b (hb ▸ (le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨B, hB⟩ : ∃ B, B = max B₀ (max B₁ B₂) := ⟨_, rfl⟩
  have hB0 : B₀ ≤ B := hB ▸ le_max_left _ _
  obtain ⟨d₀, CP, hd₀, hCP, H₀⟩ := H₀ B hB0
  have H₁ := H₁ B (hB ▸ (le_max_left _ _).trans (le_max_right _ _))
  have H₂ := H₂ B (hB ▸ (le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨Ck₀, b', B', hb', hbB, H₀⟩ := H₀ (60 + 2 * low.sup id) (by omega)
  refine ⟨max C₁ C₂, B, d₀, CP, lt_max_of_lt_left hC₁, hB₀.trans hB0, hd₀, hCP, Ck₀, b', B', hb',
    hbB, ?_⟩
  intro ρ₀ Clab η hρ hρ' hlab hη hη' cl
  have hη1 : η < 1 / 8 := hη'.trans_le (min_le_left _ _)
  have hη2 : η < b' := hη'.trans_le (min_le_right _ _)
  have hcl : cl.Ok := ⟨by norm_num [cl, glueLow], ⟨hρ, hρ'⟩, ⟨hb', hbB⟩, by norm_num [cl, glueLow],
    by norm_num [cl, glueLow], hlab.le, hlow⟩
  have g1 : cl.qin + η < 1 := by simp only [cl, glueLow]; linarith
  have g2 : η < min 1 cl.b := lt_min (by linarith) hη2
  have g3 : η < cl.ym := hη1
  obtain ⟨hOk, u₁, U₁⟩ := H₁ cl hcl rfl rfl rfl η hη g1 g2 g3
  obtain ⟨-, u₃, U₃⟩ := H₃ cl hcl η hη g1 g2 g3
  refine ⟨hOk, fun hi => ?_⟩
  obtain ⟨Mo, hMo⟩ : ∃ Mo : ℕ, Mo = 60 + 2 * low.sup id + 2 * k₁ + 8 * hi.sup id + 80 := ⟨_, rfl⟩
  obtain ⟨Ck, hCk, hag, H₀⟩ := H₀ Mo (by omega)
  have hlo : ∀ j ∈ low, j ≤ Mo ∧ Ck j = Ck₀ j := fun j hj => by
    have := Finset.le_sup (f := id) hj
    simp only [id] at this
    exact ⟨by omega, hag j (by omega)⟩
  refine ⟨Mo, Ck, hCk, hlo, fun e₀ Dc cs Cs CL Cl he hDc hcs hCs hCL hCl => ?_⟩
  choose u₂ U₂ using fun k => H₂ cl hcl rfl rfl k (Ck k) (hCk k)
  obtain ⟨cw, Cw, c', u₀, -, -, hc', H₀⟩ := H₀ e₀ Dc cs Cs CL Cl he hDc hcs hCs hCL hCl
  obtain ⟨u₄, hu₄, U₄⟩ := glue_fromWarm cT b' B' CP Mo Ck
  refine ⟨c', max u₀ (max u₁ (max u₃ (max u₄ (∑ k ∈ hi, |u₂ k|)))), hc', ?_⟩
  intro u T M d h l _ hu hs ι _ kk S hS n Ωs _ P _ k₀ X S₁ hX
  have hu0 : u₀ ≤ u := (le_max_left _ _).trans hu
  have hu' := (le_max_right _ _).trans hu
  have hu1 : u₁ ≤ u := (le_max_left _ _).trans hu'
  have hu' := (le_max_right _ _).trans hu'
  have hu3 : u₃ ≤ u := (le_max_left _ _).trans hu'
  have hu' := (le_max_right _ _).trans hu'
  have hu4 : u₄ ≤ u := (le_max_left _ _).trans hu'
  have hu' := (le_max_right _ _).trans hu'
  have hu2 : ∀ k ∈ hi, u₂ k ≤ u := fun k hk =>
    ((le_abs_self _).trans (Finset.single_le_sum (f := fun k => |u₂ k|)
      (fun i _ => abs_nonneg _) hk)).trans hu'
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
    unfold gridMeasure; infer_instance
  obtain ⟨l', hl', W, ⟨w1, w2, w3, -⟩, hW, hBr, hGe, hLi⟩ := H₀ u T M d h l hu0 hs ι kk S hS _
    (gridPast k₀) (gridMeasure P) X S₁ hX
  refine ⟨l', hl', W, ⟨w1, w2, w3⟩, hW, hGe, fun ω hω i => (hLi ω hω i).2, fun L hL => ?_⟩
  have hu5 : 1 ≤ u := hu₄.trans hu4
  have hsz : L.uSize = u := hL.size.2.1.trans w1
  have hlog : 0 ≤ Real.log W.u := Real.log_nonneg (by rw [w1]; exact hu5)
  have hAt : ∀ C, C ≤ max C₁ C₂ → L.AtWarm X W C e₀ := fun C hC =>
    ⟨hL.size, hL.event, hL.start, hL.part, hL.center,
      (mul_le_mul_of_nonneg_right hC hlog).trans hL.scales.1, hL.scales.2⟩
  have hK : ∀ j ∈ low, j ≤ Mo ∧ Ck j ≤ max 1 (Ck₀ j) := fun j hj =>
    ⟨(hlo j hj).1, (hlo j hj).2 ▸ le_max_right _ _⟩
  have hh : ∀ k ∈ hi, 2 * (4 * k + 40) ≤ Mo := fun k hk => by
    have := Finset.le_sup (f := id) hk
    simp only [id] at this
    omega
  have hEn : ∀ k ∈ hi, ∀ ω ∈ L.A, EntranceHigh (W.pt X ω).dat' k (Ck k) W.part := fun k hk ω h =>
    (hW.good ω (hL.event.1 ▸ h)).high k (by have := hh k hk; omega)
  have hWu : u₄ ≤ W.u := by rw [w1]; exact hu4
  rcases hBr with hOkP | ⟨e, hD⟩
  · have hm : ∀ D' ≤ max (max D₁ D₂) 1, ∀ ω ∈ W.A, (W.pt X ω).Ok (gluePar cT) b B D' :=
      fun D' hD' ω h => liftOk_mono (by rw [show (W.pt X ω).u = W.u from rfl, w1]; exact hu5) hD'
        (hOkP ω h)
    have m1 := hm D₁ ((le_max_left _ _).trans (le_max_left _ _))
    have m2 := hm D₂ ((le_max_right _ _).trans (le_max_left _ _))
    refine ⟨U₁ l n Ωs L l' (W.pt X) W.part W.h e₀ (by rw [hsz]; exact hu1)
      (U₄ l l' n Ωs P k₀ X W L C₁ e₀ _ aT Dc T ρ₀ Clab 1 low _ k₁ _ hWu hW (hAt _ (le_max_left _ _))
        hK (by omega) m1), fun k hk => ?_⟩
    exact U₂ k l n Ωs L l' (W.pt X) W.part W.h C₁ e₀ (by rw [hsz]; exact hu2 k hk)
      (U₄ l l' n Ωs P k₀ X W L C₁ e₀ _ aT Dc T ρ₀ Clab 1 low _ _ _ hWu hW (hAt _ (le_max_left _ _))
        hK (hh k hk) m2) (hEn k hk)
  · subst e
    have F := fun k (hk : 2 * k ≤ Mo) => U₄ l' l' n Ωs P k₀ X W L C₂ e₀ _ aT Dc T ρ₀ Clab 1 low _ k
      (fun Q => Q.Direct (gluePar cT)) hWu hW (hAt _ (le_max_right _ _)) hK hk hD
    refine ⟨U₃ l' n Ωs L (W.pt X) W.part W.h e₀ 0 (by rw [hsz]; exact hu3) (F 0 (by omega)),
      fun k hk => ?_⟩
    exact direct_high (gluePar cT) cl k 0 (Ck k) L (W.pt X) W.part W.h C₂ e₀ (F 0 (by omega))
      (hEn k hk)

end AndersonEdge
