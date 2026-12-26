module

public import AndersonEdge.Hybrid.Abs
public import AndersonEdge.Hybrid.Entrance
public import AndersonEdge.Hybrid.Factor
public import AndersonEdge.Hybrid.InitialTrace
public import AndersonEdge.Hybrid.ListLift
public import AndersonEdge.Hybrid.PassiveAll
public import AndersonEdge.Hybrid.StaticMask

/-!
# The output at `s_w` on the physical lattice

§33 [sec:hybrid], the bounds before §33.6 [sub:hybrid-6]: one event of the past of `s_w`, for every
mask, with the root, the gap, the passive diagonal at every width, the lists in physical
coordinates and (33.4) [eq:L14].
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Assign Anderson2D.Spatial
open Anderson2D.Stage Anderson2D.Growth

noncomputable section

namespace AndersonEdge

/-- The physical state at `s_w` for one mask, §33 [sec:hybrid]: the premises of the high widths, the
field and the gap within `e₀`, the decay of the kernel, the comparison of the masses, the passive
diagonal at every width, and (33.4) [eq:L14] for every weighted family. -/
structure HybridAt (Cg Cq e₀ C₀ CP N₀ c₁ C₁ Ct : ℝ) {l l' : ℕ} [NeZero l] [NeZero l']
    (P : LiftData l l') : Prop where
  /-- The root, the center, the signed norm, the marked diagonal and the form test. -/
  point : HybridPt Cg Cq P
  /-- The field error. -/
  field : ∀ x, ‖P.dat.ν x - (P.m + (P.c : ℂ))‖ ≤ e₀ + 3 / P.u
  /-- The gap. -/
  gap : OpNormLe (analyticQ P.dat.G P.dat.β) (e₀ + P.u ^ (-N₀))
  /-- The decay of the kernel on the scale `C₀log u`. -/
  decay : ExpKernel P.h (C₀ * Real.log P.u) P.dat.G
  /-- The physical masses are the lifted ones up to `u^{−N₀}`. -/
  mass : ∀ x, 0 < P.chat x ∧ |P.dat.mass x - P.chat x| ≤ P.u ^ (-N₀) * P.chat x
  /-- The passive diagonal at every width. -/
  passive : PassiveDiagLine P.dat CP
  /-- (33.4) [eq:L14] for all families at once. -/
  trace : ∀ (N : ℕ) (w : Fin N → ℝ) (x : Fin N → Site l) (g : ℝ), TraceFam c₁ C₁ P w x g →
    smoothTrace (centM w x P.dat.G g) + ∑ j, ‖centM w x P.dat.G g j j‖ ≤
      Ct * (1 + Real.log P.u + Lower.sizeCut P.u) * P.u ^ (1.1 : ℝ)

/-! ### The parameters and the two sizes -/

/-- The parameters of the selection for a constant `C_* ≥ 0` of the marked diagonal, §33.1
[sub:hybrid-1]. -/
private lemma output_par {Cq : ℝ} (hq : 0 ≤ Cq) : (gluePar 1 Cq).Ok :=
  ⟨by norm_num [gluePar], by simp only [gluePar]; exact hq,
    by simp only [gluePar]; norm_num, by norm_num [gluePar]⟩

/-- The logarithms of the mesh and of the side of the physical lattice are at most `8u` and `13u`:
`h² = uγ` and `log M ≤ 4πu` on a grid of the edge family, and `hL ≤ e^{6T}`. -/
private lemma output_side {u T M d h : ℝ} {l : ℕ} [NeZero l] (hu : 1 ≤ u) (hT1 : 1 ≤ T)
    (hT : T ≤ 1 * u) (hg : EdgeGrid u T M d h) (hh : 0 < h) (hs : h * l ≤ Real.exp (6 * T)) :
    1 + Real.log (1 / h) ≤ 8 * u ∧ Real.log l ≤ 13 * u := by
  have hl : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
  have hM : 0 < M := by linarith [hg.one_le]
  have he : 0 < 1 - Real.exp (-T) := by
    have : Real.exp (-T) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    linarith
  have h1 : Real.log (1 / h) = edgeLog u (edgeVar M T) / 2 := by
    rw [one_div, Real.log_inv, hg.mesh, Real.log_exp]
    ring
  have hv : 0 < edgeVar M T := by
    unfold edgeVar
    positivity
  have h2 : edgeLog u (edgeVar M T) ≤ Real.log M := by
    unfold edgeLog
    rw [← Real.log_inv]
    refine Real.log_le_log (by positivity) ?_
    unfold edgeVar
    rw [mul_one_div, inv_div, div_le_iff₀ (by linarith)]
    have := Real.exp_pos (-T)
    nlinarith
  have h3 : Real.log M ≤ 4 * Real.pi * u := by
    have a1 := hg.size
    have a2 : 0 ≤ M * d := mul_nonneg hM.le hg.nonneg
    have a3 : Real.log M / (4 * Real.pi) ≤ u := by linarith
    rw [div_le_iff₀ (by positivity)] at a3
    linarith
  have hpi := Real.pi_lt_d2
  have h4 : Real.log (1 / h) ≤ 6.3 * u := by
    rw [h1]
    nlinarith
  refine ⟨by linarith, ?_⟩
  have h5 : Real.log h + Real.log l ≤ 6 * T := by
    rw [← Real.log_mul hh.ne' hl.ne']
    exact (Real.log_le_log (by positivity) hs).trans (Real.log_exp _).le
  rw [one_div, Real.log_inv] at h4
  linarith

/-- The lengths of the lists of §33.4 [sub:hybrid-4] are at most `u` for large `u`: the exponent
`.04` of the base `𝔟 = u^{1/10⁴}` absorbs the constant `C_L`. -/
private lemma output_len {CL : ℝ} (hCL : 0 < CL) : ∃ u₀ : ℝ, ∀ u : ℝ, u₀ ≤ u →
    CL * u * glueBase u ^ (-(0.04 : ℝ)) ≤ u := by
  refine ⟨max 1 (CL ^ (250000 : ℝ)), fun u hu => ?_⟩
  have hu1 : 1 ≤ u := (le_max_left _ _).trans hu
  have hu0 : 0 < u := by linarith
  have a1 : glueBase u ^ (-(0.04 : ℝ)) = u ^ (-(1 / 250000 : ℝ)) := by
    unfold glueBase
    rw [← Real.rpow_mul hu0.le]
    norm_num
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

/-! ### The point of a selection -/

/-- The scalars, the potential and the map of the grids at the point of a selection. -/
private lemma output_pt {Ω : Type} {l l' : ℕ} (W : SelObj Ω l l') (X : Ω → Site l → ℝ) (ω : Ω)
    (M : Finset (Tl W.k)) : (W.pt X ω M).u = W.u ∧ (W.pt X ω M).h = W.h ∧ (W.pt X ω M).X = X ω ∧
      (W.pt X ω M).a₀ = W.a₀ := by
  simp only [SelObj.pt, GluePar.point, and_self]

/-- The point of a selection does not read the event. -/
private lemma output_cut {Ω : Type} {l l' : ℕ} (W : SelObj Ω l l') (E : Set Ω)
    (X : Ω → Site l → ℝ) (ω : Ω) (M : Finset (Tl W.k)) :
    SelObj.pt { W with A := E } X ω M = W.pt X ω M := by
  have h1 : SelObj.lay { W with A := E } ω M = W.lay ω M := funext fun j => by
    simp only [SelObj.lay]
  have h2 : SelObj.dg { W with A := E } ω M = W.dg ω M := funext fun x => by
    simp only [SelObj.dg]
  simp only [SelObj.pt]
  rw [h1, h2]

/-- The identity map of the grid does not change a list. -/
private lemma output_push {l q : ℕ} [NeZero l] (S : Matrix (Site l) (Fin q) ℝ) :
    pushList id S = S := by
  ext x j
  unfold pushList
  rw [of_apply, Finset.sum_filter, Finset.sum_eq_single x]
  · exact ite_eq_left (Prod.ext rfl rfl)
  · intro y _ hy
    exact ite_eq_right fun h => hy h
  · exact fun h => absurd (Finset.mem_univ _) h

/-- A smaller event keeps the branch of §23.1 [sub:warm-lift-1], and the accuracy may decrease. -/
private lemma output_branch {Ω : Type} {l l' : ℕ} [NeZero l] [NeZero l'] {c : LiftPar}
    {b B D D' : ℝ} {X : Ω → Site l → ℝ} {W : SelObj Ω l l'} (hu : 1 ≤ W.u) (hD : D' ≤ D)
    (h : SelBranch c b B D X W) (E : Set Ω) :
    SelBranch c b B D' X { W with A := W.A ∩ E } := by
  rcases h with h | ⟨e, h⟩
  · refine Or.inl fun ω hω M => ?_
    rw [output_cut]
    exact liftOk_mono (by rw [(output_pt W X ω M).1]; exact hu) hD (h ω hω.1 M)
  · refine Or.inr ⟨e, fun ω hω M => ?_⟩
    rw [output_cut]
    exact h ω hω.1 M

/-- The physical state of one mask from the output of §23.3 [sub:warm-lift-3] at an accuracy
`D ≥ max(1, N₀)`: the field error of the construction and `u^{−D} ≤ 1/u`, and the gap
`q₀ + u^{−D}`. -/
private lemma output_at {Cg Cq e₀ C₀ C₀' CP N₀ D c₁ C₁ Ct : ℝ} {l l' : ℕ} [NeZero l] [NeZero l']
    {P : LiftData l l'} (hu : 1 ≤ P.u) (hPt : HybridPt Cg Cq P) (hO : LiftOut P C₀ D) (hD : 1 ≤ D)
    (hDN : N₀ ≤ D) (hC : C₀ ≤ C₀') (hq0 : 0 ≤ P.q₀) (hq : P.q₀ ≤ e₀) (he : P.e ≤ e₀)
    (hn : ∀ b, ‖P.ν b - P.m‖ ≤ P.e)
    (hm : ∀ x, 0 < P.chat x ∧ |P.dat.mass x - P.chat x| ≤ P.u ^ (-N₀) * P.chat x)
    (hp : PassiveDiagLine P.dat CP)
    (ht : ∀ (N : ℕ) (w : Fin N → ℝ) (x : Fin N → Site l) (g : ℝ), TraceFam c₁ C₁ P w x g →
      smoothTrace (centM w x P.dat.G g) + ∑ j, ‖centM w x P.dat.G g j j‖ ≤
        Ct * (1 + Real.log P.u + Lower.sizeCut P.u) * P.u ^ (1.1 : ℝ)) :
    HybridAt Cg Cq e₀ C₀' CP N₀ c₁ C₁ Ct P := by
  have hu0 : 0 < P.u := by linarith
  refine ⟨hPt, fun x => ?_, fun v => ?_, hO.decay.mono hPt.scale.mesh.1.le
    (mul_le_mul_of_nonneg_right hC (Real.log_nonneg hu)), hm, hp, ht⟩
  · have a1 := hO.field x
    have a2 := hn (fibreSite P.a₀ x)
    have a3 : P.u ^ (-D) ≤ 1 / P.u := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hu (by linarith)
    have a4 : P.dat.ν x - (P.m + (P.c : ℂ)) =
        (P.dat.ν x - P.ν₀ x) + (P.ν (fibreSite P.a₀ x) - P.m) := by
      unfold LiftData.ν₀
      ring
    rw [a4]
    have a5 : 1 / P.u ≤ 3 / P.u := by
      gcongr
      norm_num
    exact (norm_add_le _ _).trans (by linarith)
  · refine (hO.gap v).trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ =>
      sq_nonneg _))
    have b2 : P.u ^ (-D) ≤ P.u ^ (-N₀) := Real.rpow_le_rpow_of_exponent_le hu (by linarith)
    have b3 := Real.rpow_pos_of_pos hu0 (-D)
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2

/-! ### The output -/

/-- **The output of §33 [sec:hybrid] at `s_w`**: for `T = c_*u`, on the space of a native grid with
the endpoint and the seeds in the past of `s_w`, one selection above the physical lattice whose
event fails with probability at most `e^{−(A₀+1)T}`. On the event the bounds of the construction,
the physical state of `HybridAt` and all lists hold for every mask; and the native interval that
starts at `s_w` with any mask has the low and the high data of Proposition 17 [pr:continuation]. The
low data, with the bound `q₁` of the tolerance `e₀`, come before the high orders `hi`. The
rank rows, (33.2) [eq:L12] and the charges are those of `SelOut` and `HybGeom` for the same
selection. -/
theorem hybrid_out (hE : EdgeListsStmt) (A₀ acap N₀ : ℝ) (hA : 0 < A₀) (ha : 0 < acap)
    (hN : 0 < N₀) (low : Finset ℕ) (hlow : 0 ∈ low ∧ 60 ∈ low ∧ ∀ j ∈ low, j = 0 ∨ 60 ≤ j) :
    ∃ C₀ B d₀ CP CP' Cd Cg Ct : ℝ, 0 < C₀ ∧ 1 ≤ B ∧ 0 < d₀ ∧ 0 < CP ∧ 0 < CP' ∧ 1 ≤ Cg ∧ 0 < Ct ∧
    ∃ (Ck₀ : ℕ → ℝ) (b' B' : ℝ), 0 < b' ∧ b' ≤ B' ∧ ∀ q₁ ρ₀ Clab η : ℝ, 0 < q₁ → 0 < ρ₀ →
    ρ₀ ≤ 1 / 32 → 0 < Clab → 0 < η → η < min (1 / 8) b' →
    let cl := selLow q₁ ρ₀ b' B' Clab low fun j => max 1 (Ck₀ j)
    (cl.lifted η).Ok ∧ ∀ hi : Finset ℕ, ∃ (Mo : ℕ) (Ck : ℕ → ℝ), (∀ i, 0 ≤ Ck i) ∧
    (∀ j ∈ low, j ≤ Mo ∧ Ck j = Ck₀ j) ∧ ∀ e₀ cs Cs CL Cl c₁ C₁ : ℝ, 0 < e₀ → e₀ ≤ q₁ → 0 < cs →
    0 < Cs → 0 < CL → 0 ≤ Cl → 0 < c₁ → ∃ cw Cw C : ℝ, 0 < cw ∧ 0 < Cw ∧ 0 < C ∧ ∀ cst : ℝ,
    0 < cst → cst ≤ 1 → cst < acap / (128 * (A₀ + 20)) → ∃ u₀ : ℝ,
    ∀ (u T M d h : ℝ) (l : ℕ) [NeZero l], u₀ ≤ u → T = cst * u → PhysScale 1 d₀ u T M d h l →
    ∀ (ι : Type) [Fintype ι] (kk : ι → ℕ) (S : ∀ i, Matrix (Site l) (Fin (kk i)) ℝ),
      ListFam h u B cs Cs CL Cl kk S →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ i, MeasurableSpace (Ωs i)] (P : ∀ i, Measure (Ωs i))
      [∀ i, IsProbabilityMeasure (P i)] (k₀ : ℕ) (X : GridSpace (Site l) n Ωs → Site l → ℝ)
      (S₁ : GridSpace (Site l) n Ωs → ℕ → ℝ),
    SeededPast (gridPast k₀) (gridMeasure P) (warmVar u h) X S₁ →
      ∃ (l' : ℕ) (_ : NeZero l') (W : SelObj (GridSpace (Site l) n Ωs) l l'),
        (W.u = u ∧ W.d = d ∧ W.h = h ∧ W.q = selCount u W.k) ∧ HybGeom (u ^ Cd) T W ∧
        SelOut (gridPast k₀) (gridMeasure P) (gluePar 1 (4 * acap)) b' B' e₀ CP acap (A₀ + 1) T C
          Mo Ck X W ∧
        (∀ ω ∈ W.A, ∀ M, HybridAt Cg (128 * acap) e₀ C₀ CP' N₀ c₁ C₁ Ct (W.pt X ω M) ∧
          ∀ i, ListOut (W.pt X ω M).dat (S i) cw Cw) ∧
        ∀ (mk : GridSpace (Site l) n Ωs → Finset (Tl W.k)) (L : Leg l n Ωs),
          L.AtMask X W mk C₀ e₀ → L.Low (cl.lifted η) ∧ ∀ k ∈ hi, L.High k (Ck k + 1) := by
  have hq0 : 0 ≤ 4 * acap := by linarith
  have hc := output_par hq0
  obtain ⟨Ce, De, be, hCe, He⟩ := mask_entrance acap ha low hlow
  obtain ⟨Cl₀, hCl₀, Hex⟩ := lift_exact _ hc
  obtain ⟨Cd₀, ud, hCd₀, Hd⟩ := direct_out _ hc
  obtain ⟨up, -, Hpd⟩ := hybridPt_direct (4 * acap) hq0
  obtain ⟨Cg, hCg, Hev⟩ := hybrid_event
  obtain ⟨uv, huv, Hev⟩ := Hev (A₀ + 3 / 2) (by linarith)
  obtain ⟨C₇, hC₇, Hpa⟩ := passive_all_lift
  obtain ⟨Ct, hCt, Htr⟩ := hybrid_trace
  obtain ⟨Dn, hDn⟩ : ∃ Dn, Dn = max N₀ 1 := ⟨_, rfl⟩
  have hDn1 : 1 ≤ Dn := hDn ▸ le_max_right _ _
  have hDnN : N₀ ≤ Dn := hDn ▸ le_max_left _ _
  obtain ⟨Dl, bl, HL⟩ := liftFor_and (liftFor_and (hybridPt_lift (4 * acap) hq0)
    (Hex Dn (by linarith))) (liftFor_and (lift_mass _ hc N₀ hN)
      (liftFor_and (Hpa Cg (4 * acap) hCg hq0) (listOut_lift _ hc)))
  obtain ⟨D, hD⟩ : ∃ D, D = max 1 (max De Dl) := ⟨_, rfl⟩
  have hDe : De ≤ D := hD ▸ (le_max_left _ _).trans (le_max_right _ _)
  have hDl : Dl ≤ D := hD ▸ (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨bs, Hs⟩ := select_lift hE A₀ acap D hA ha (hD ▸ lt_max_of_lt_left one_pos)
  obtain ⟨b, hb⟩ : ∃ b, b = max be (max bl bs) := ⟨_, rfl⟩
  obtain ⟨Be, He⟩ := He b (hb ▸ le_max_left _ _)
  obtain ⟨Bl, HL⟩ := HL b (hb ▸ (le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨Bs, hBs, Hs⟩ := Hs b (hb ▸ (le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨B, hB⟩ : ∃ B, B = max Bs (max Be Bl) := ⟨_, rfl⟩
  have hBs' : Bs ≤ B := hB ▸ le_max_left _ _
  have He := He B (hB ▸ (le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨ul, HL⟩ := HL B (hB ▸ (le_max_right _ _).trans (le_max_right _ _)) 0
  obtain ⟨d₀, CP, Cd, hd₀, hCP, Hs⟩ := Hs B hBs'
  obtain ⟨CP', hCP'⟩ : ∃ C, C = max (max (4 * CP) C₇) 1 := ⟨_, rfl⟩
  have hCP1 : 1 ≤ CP' := hCP' ▸ le_max_right _ _
  have hCP2 : max (4 * CP) C₇ ≤ CP' := hCP' ▸ le_max_left _ _
  have hCP3 : CP ≤ CP' := le_trans (by linarith) ((le_max_left _ _).trans hCP2)
  refine ⟨max Ce (max Cl₀ Cd₀), B, d₀, CP, CP', Cd, Cg, Ct * CP', lt_max_of_lt_left hCe,
    hBs.trans hBs', hd₀, hCP, by linarith, hCg, by positivity, ?_⟩
  obtain ⟨Ck₀, b', B', hb', hbB, Hs⟩ := Hs (60 + 2 * low.sup id) (by omega)
  refine ⟨Ck₀, b', B', hb', hbB, ?_⟩
  intro q₁ ρ₀ Clab η hq₁ hρ hρ' hlab hη hη' cl
  obtain ⟨hOk, He⟩ := He (fun j => max 1 (Ck₀ j)) b' B' q₁ ρ₀ Clab η hb' hbB hq₁ hρ hρ' hlab hη hη'
  refine ⟨hOk, fun hi => ?_⟩
  obtain ⟨Mo₀, He⟩ := He hi
  obtain ⟨Mo, hMo⟩ : ∃ Mo, Mo = max (60 + 2 * low.sup id) Mo₀ := ⟨_, rfl⟩
  have hMo2 : 60 + 2 * low.sup id ≤ Mo := hMo ▸ le_max_left _ _
  have hMo1 : 60 ≤ Mo := by omega
  obtain ⟨Ck, hCk, hag, Hs⟩ := Hs Mo hMo2
  have hlo : ∀ j ∈ low, j ≤ Mo ∧ Ck j = Ck₀ j := fun j hj => by
    have := Finset.le_sup (f := id) hj
    simp only [id] at this
    exact ⟨by omega, hag j (by omega)⟩
  refine ⟨Mo, Ck, hCk, hlo, fun e₀ cs Cs CL Cl c₁ C₁ he heq hcs hCs hCL hCl hc₁ => ?_⟩
  obtain ⟨ue, He⟩ := He Mo (hMo ▸ le_max_right _ _) Ck CP e₀ hCk
    (fun j hj => (hlo j hj).2 ▸ le_max_right _ _) heq
  obtain ⟨cw, Cw, C, hcw, hCw, hC, Hs⟩ := Hs e₀ cs Cs CL Cl he hcs hCs hCL hCl
  obtain ⟨Cw', hCw'⟩ : ∃ C, C = max 1 Cw := ⟨_, rfl⟩
  have hCw1 : 1 ≤ Cw' := hCw' ▸ le_max_left _ _
  have hCw2 : Cw ≤ Cw' := hCw' ▸ le_max_right _ _
  refine ⟨cw, 2 * Cw', C, hcw, by linarith, hC, fun cst c0 c1 c2 => ?_⟩
  obtain ⟨us, Hs⟩ := Hs cst c0 c1 c2
  obtain ⟨ut, -, Htr⟩ := Htr Cg (128 * acap) CP' c₁ C₁ hCg (by linarith) hCP1 hc₁
  obtain ⟨uL, HLe⟩ := output_len hCL
  refine ⟨16 + |up| + |us| + |ue| + |ul| + |ud| + |uv| + |ut| + |uL| + Cw' + CP ^ 2 + Ck 0 +
    Ck 42, ?_⟩
  intro u T M d h l _ hu hTu hs ι _ kk S hS n Ωs _ P _ k₀ X S₁ hX
  have p0 := abs_nonneg up
  have p1 := abs_nonneg us
  have p2 := abs_nonneg ue
  have p3 := abs_nonneg ul
  have p4 := abs_nonneg ud
  have p5 := abs_nonneg uv
  have p6 := abs_nonneg ut
  have p7 := abs_nonneg uL
  have p8 := sq_nonneg CP
  have p9 := hCk 0
  have p10 := hCk 42
  have qp : up ≤ u := by linarith [le_abs_self up]
  have qs : us ≤ u := by linarith [le_abs_self us]
  have qe : ue ≤ u := by linarith [le_abs_self ue]
  have ql : ul ≤ u := by linarith [le_abs_self ul]
  have qd : ud ≤ u := by linarith [le_abs_self ud]
  have qv : uv ≤ u := by linarith [le_abs_self uv]
  have qt : ut ≤ u := by linarith [le_abs_self ut]
  have qL : uL ≤ u := by linarith [le_abs_self uL]
  have hu16 : 16 ≤ u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hT4 : 4 ≤ T := le_trans (by rw [Real.le_sqrt' (by norm_num)]; linarith) hs.clock.1
  have hT1 : 1 ≤ T := by linarith
  have hsq : CP ≤ Real.sqrt u := by
    rw [Real.le_sqrt' hCP]; linarith
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := Anderson2D.Assign.run_grid_prob P
  obtain ⟨l', hl', W, ⟨w1, w2, w3, w4⟩, hG, hW, hBr, hLi⟩ := Hs u T M d h l qs hTu hs ι kk S hS _
    (gridPast k₀) (gridMeasure P) X S₁ hX
  have hpow : ∀ i ≤ Mo, Ck i ≤ u → Ck i ≤ u ^ (64 : ℝ) := fun i _ h => by
    have a2 : u ^ (1 : ℝ) ≤ u ^ (64 : ℝ) := Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
    rw [Real.rpow_one] at a2
    exact h.trans a2
  -- the size of one of the points gives the ranges of the physical grid
  have hhl : 0 < h := by rw [← w3]; exact hG.map.mesh.1
  have hh1 : h ≤ 1 := by rw [← w3]; exact hG.map.mesh.2.1.trans hG.map.mesh.2.2
  obtain ⟨g1, g2⟩ := output_side hu1 hT1 hs.clock.2 hs.grid hhl hs.side.2
  have hRS : RestartScale l u h 4 := by
    refine ⟨hu1, ⟨hhl, hh1⟩, ?_, g1, ⟨by linarith [sq_nonneg h], le_rfl⟩⟩
    have := Real.add_one_le_exp (4 * T)
    linarith [hs.side.1]
  obtain ⟨e1, e2⟩ := Hev l u T h 4 qv (by linarith) (by linarith [hs.clock.2]) hRS g2
  have hle : gridPast k₀ ≤ _ := hX.le
  have hEm : MeasurableSet[gridPast k₀] {ω | HybridForm Cg u h (X ω)} := hX.meas.1 e1
  have hEμ : gridMeasure P {ω | HybridForm Cg u h (X ω)}ᶜ ≤
      ENNReal.ofReal (Real.exp (-((A₀ + 3 / 2) * T))) := by
    refine le_trans (le_of_eq ?_) e2
    have := Measure.map_apply (μ := gridMeasure P) (hX.meas.1.mono hle le_rfl) e1.compl
    rw [hX.law] at this
    exact this.symm
  have hTr : 1 ≤ (A₀ + 3 / 2 - (A₀ + 1)) * T := by nlinarith
  have hO := select_inter hTr hW hEm hEμ
  -- the state of every mask
  have key : ∀ ω ∈ W.A, HybridForm Cg u h (X ω) → ∀ M,
      HybridAt Cg (128 * acap) e₀ (max Ce (max Cl₀ Cd₀)) CP' N₀ c₁ C₁ (Ct * CP') (W.pt X ω M) ∧
        ∀ i, ListOut (W.pt X ω M).dat (S i) cw (2 * Cw') := by
    intro ω hω hF M
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = W.pt X ω M := ⟨_, rfl⟩
    have c1 : Q.u = u := by rw [hQ, (output_pt W X ω M).1, w1]
    have c2 : Q.h = h := by rw [hQ, (output_pt W X ω M).2.1, w3]
    have c3 : Q.X = X ω := by rw [hQ, (output_pt W X ω M).2.2.1]
    have c4 : Q.a₀ = W.a₀ := by rw [hQ, (output_pt W X ω M).2.2.2]
    have hgo := hW.good ω hω M
    have hLw := fun i => hLi ω hω M i
    rw [← hQ] at hgo hLw ⊢
    have hF' : HybridForm Cg Q.u Q.h Q.X := by rw [c1, c2, c3]; exact hF
    have e4 : 32 * (4 * acap) = 128 * acap := by ring
    have hho := hgo.host
    have hlen : ∀ i, (kk i : ℝ) ≤ Q.u := fun i => by rw [c1]; exact (hS.len i).2.trans (HLe u qL)
    have hut : ut ≤ Q.u := by rw [c1]; exact qt
    have hQ1 : 1 ≤ Q.u := by rw [c1]; exact hu1
    rcases hBr with hb1 | ⟨e, hb2⟩
    · have hok : Q.Ok (gluePar 1 (4 * acap)) b B Dl := by
        rw [hQ]; exact liftOk_mono (by rw [← hQ]; exact hQ1) hDl (hb1 ω hω M)
      obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := HL l l' Q (by rw [c1]; exact ql) hok
      obtain ⟨h1, -⟩ := h1 Cg hF'
      rw [e4] at h1
      have hM : Q.MomIn' (gluePar 1 (4 * acap)) 21 := by
        refine ⟨⟨(hgo.moments 0 (by omega)).trans ?_, (hgo.moments (2 * 21) (by omega)).trans ?_⟩,
          hgo.range⟩
        · rw [c1]; exact hpow 0 (by omega) (by linarith)
        · rw [c1]; exact hpow 42 (by omega) (by linarith)
      have hp : PassiveDiagLine Q.dat CP' := fun ω' hω' x =>
        (h4 hF' hM CP (by rw [c1]; exact hsq) hgo.passive ω' hω' x).trans hCP2
      refine ⟨output_at hQ1 h1 h2 hDn1 hDnN ((le_max_left _ _).trans (le_max_right _ _))
        hho.gap_lt.1 (hgo.gap.1.trans (min_le_left _ _)) hgo.gap.2 hho.near.2.2
        (fun x => ⟨(h3 x).1, (h3 x).2.1⟩) hp (Htr l l' Q hut h1 hp), fun i => ?_⟩
      refine h5 hM (kk i) (S i) cw Cw' (hS.cols i).1 (hS.cols i).2.1 (hlen i) hCw1
        (by rw [c1]; linarith) (listOut_mono le_rfl hCw2 ?_)
      rw [c4]; exact hLw i
    · subst e
      have hdi : Q.Direct (gluePar 1 (4 * acap)) := by rw [hQ]; exact hb2 ω hω M
      have h1 := Hpd l' Q (by rw [c1]; exact qp) hdi Cg hF'
      rw [e4] at h1
      obtain ⟨h2, h3, -, h4⟩ := Hd l' Q (by rw [c1]; exact qd) hdi
      have hma : ∀ x, 0 < Q.dat.mass x := fun x => by
        have b1 := (h1.range x).1
        have b2 : 0 < Q.u := by linarith
        have b3 : 0 < warmBeta Q.u Q.h := by
          unfold warmBeta; have := h1.scale.mesh.1; positivity
        unfold RespData.mass RespData.h
        rw [h1.state.1, h1.state.2.1]
        have : 0 < Q.dat.y x := by linarith
        positivity
      have hp : PassiveDiagLine Q.dat CP' := by
        rw [h3]; exact fun ω' hω' x => (hgo.passive ω' hω' x).trans hCP3
      refine ⟨output_at hQ1 h1 (h2 Dn) hDn1 hDnN ((le_max_right _ _).trans (le_max_right _ _))
        hho.gap_lt.1 (hgo.gap.1.trans (min_le_left _ _)) hgo.gap.2 hho.near.2.2 (fun x => ?_) hp
        (Htr l' l' Q hut h1 hp), fun i => ?_⟩
      · have b0 : 0 < Q.chat x := by rw [(h4 x).1]; exact hma x
        refine ⟨b0, ?_⟩
        rw [(h4 x).1, sub_self, abs_zero, ← (h4 x).1]
        have : 0 < Q.u ^ (-N₀) := Real.rpow_pos_of_pos (by linarith) _
        positivity
      · have b1 := hLw i
        rw [← c4, hdi.same.1, output_push, ← h3] at b1
        exact listOut_mono le_rfl (by linarith) b1
  have hWu : 1 ≤ W.u := by rw [w1]; exact hu1
  refine ⟨l', hl', { W with A := W.A ∩ {ω | HybridForm Cg u h (X ω)} }, ⟨w1, w2, w3, w4⟩,
    ⟨hG.map, hG.tol, hG.tiles, hG.side, hG.width, hG.count⟩, hO, fun ω hω M => ?_,
    fun mk L hL => ?_⟩
  · rw [output_cut]
    exact key ω hω.1 hω.2 M
  · refine He l l' n Ωs P k₀ X { W with A := W.A ∩ {ω | HybridForm Cg u h (X ω)} } (A₀ + 1) T C
      (qe.trans w1.ge) hO (output_branch hWu hDe hBr _) mk L ?_
    exact ⟨hL.size, hL.event, hL.start, hL.part, hL.center,
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.log_nonneg hWu)).trans hL.scales.1,
      hL.scales.2⟩

end AndersonEdge
