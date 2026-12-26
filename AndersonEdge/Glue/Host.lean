module

public import AndersonEdge.Glue.Gram
public import AndersonEdge.Glue.Layers
public import AndersonEdge.Glue.Passive
public import AndersonEdge.Glue.Run
public import AndersonEdge.Glue.Units

/-!
# The host at `s_w` on the lattice of the construction

§25.3 [sub:common-path-3]: one event of the past of `s_w` on which the host has the root, the gap,
the form, the moments, the high data and the lists, with the signed layers and the charges as
functions of the past.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Assign Anderson2D.Spatial

noncomputable section

namespace AndersonEdge

/-- The objects of §25.3 [sub:common-path-3] on a probability space: the deterministic data of the
two grids, the number `k` of tiles on an axis, the partition at `s_w`, the endpoint potential `X'`
of the construction, the signed blocks, the root, the charges `B_A` and the event. -/
structure GlueObj (Ω : Type) (l l' : ℕ) extends GluePar l l' where
  /-- The number of tiles on an axis. -/
  k : ℕ
  /-- The partition at `s_w`. -/
  part : CellGrid l'
  /-- The endpoint potential on the lattice of the construction. -/
  X' : Ω → Site l' → ℝ
  /-- The signed blocks. -/
  Bl : Ω → Fin nl → Matrix (Site l') (Site l') ℂ
  /-- The root. -/
  ν : Ω → Site l' → ℂ
  /-- The charges of the tiles. -/
  BA : Ω → Tl k → ℝ
  /-- The event. -/
  A : Set Ω

/-- The point of §23.3 [sub:warm-lift-3] at `ω`, with the physical endpoint `X`. -/
def GlueObj.pt {Ω : Type} {l l' : ℕ} (W : GlueObj Ω l l') (X : Ω → Site l → ℝ) (ω : Ω) :
    LiftData l l' :=
  W.toGluePar.point (X ω) (W.X' ω) (W.Bl ω) (W.ν ω)

/-- The output of §25.2 [sub:common-path-2] and §25.3 [sub:common-path-3] on the lattice of the
construction, for the past `mp` of `s_w`: the event fails with probability at most `e^{−aT}`, the
residual and the charges are functions of the past, and the operator is the native one minus the
signed sum, by the definition of the point. -/
structure GlueOut {Ω : Type} (mp : MeasurableSpace Ω) [MeasurableSpace Ω] (μ : Measure Ω) {l l' : ℕ}
    [NeZero l] [NeZero l'] (c : LiftPar) (b B e₀ CP Ca aT D₁ T : ℝ) (Mo : ℕ) (Ck : ℕ → ℝ)
    (X : Ω → Site l → ℝ) (W : GlueObj Ω l l') : Prop where
  /-- Functions of the past of `s_w`. -/
  meas : Measurable[mp] W.X' ∧ (∀ j, Measurable[mp] fun ω => W.Bl ω j) ∧ Measurable[mp] W.ν ∧
    ∀ a, Measurable[mp] fun ω => W.BA ω a
  /-- The event belongs to the past, and its failure. -/
  event : MeasurableSet[mp] W.A ∧ μ W.Aᶜ ≤ ENNReal.ofReal (Real.exp (-(aT * T)))
  /-- The signed layers, at every history; off the event there is no block. -/
  layers : ∀ ω, SignedLayers W.h' (W.u ^ c.κ) W.cg (W.Bl ω)
  /-- (25.2) [eq:G96] for every deterministic set of tiles, and the maximum of the charges. -/
  charge : TileMoment μ W.BA D₁ W.u ∧ ∀ ω ∈ W.A, ∀ a, W.BA ω a ≤ Ca * T
  /-- No block joins two tiles. -/
  tiles : ∀ ω j x z, W.Bl ω j x z ≠ 0 → ∃ a : Tl W.k, InTile l' W.k a x ∧ InTile l' W.k a z
  /-- The link of rank and charge for (25.3) [eq:G97]. -/
  rank : ∀ ω ∈ W.A, ∀ a, (W.BA ω a = 0 → ∀ j, tilePart W.k (W.Bl ω j) a = 0) ∧
    (W.BA ω a ≤ W.u ^ (0.99 : ℝ) → ∑ j, ((tilePart W.k (W.Bl ω j) a).rank : ℝ) ≤
      W.u ^ (-(0.00018 : ℝ)) * W.BA ω a)
  /-- The bounds on the lattice of the construction. -/
  good : ∀ ω ∈ W.A, HostGood c b B e₀ CP Mo Ck (W.pt X ω) W.part

/-- `A − ∑T_j − diag q` is real symmetric for signed layers. -/
private theorem host_resid_sym {l : ℕ} [NeZero l] {h K : ℝ} {nl : ℕ} {cg : Fin nl → CellGrid l}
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

/-- The base matrix of a point, by its data. -/
private theorem host_base {l l' : ℕ} [NeZero l] [NeZero l'] (G : GluePar l l') (X : Site l → ℝ)
    (X' : Site l' → ℝ) (Bl : Fin G.nl → Matrix (Site l') (Site l') ℂ) (ν : Site l' → ℂ)
    (q' : Site l' → ℝ) :
    (G.point X X' Bl ν q').base' = Anderson2D.hopping l' - residSum Bl q' := by
  simp only [LiftData.base', GluePar.point]

/-- The pencil of the root of a point, by its data. -/
private theorem host_pen {l l' : ℕ} [NeZero l] [NeZero l'] (G : GluePar l l') (X : Site l → ℝ)
    (X' : Site l' → ℝ) (Bl : Fin G.nl → Matrix (Site l') (Site l') ℂ) (ν : Site l' → ℂ)
    (q' : Site l' → ℝ) :
    (G.point X X' Bl ν q').pen' = fieldPencil (respHam' (Anderson2D.hopping l' - residSum Bl q') X')
      (4 - G.d') (warmBeta G.u G.h') ν := by
  simp only [LiftData.pen', LiftData.base', GluePar.point]

/-- The state of a point, by its data. -/
private theorem host_state {l l' : ℕ} [NeZero l] [NeZero l'] (G : GluePar l l') (X : Site l → ℝ)
    (X' : Site l' → ℝ) (Bl : Fin G.nl → Matrix (Site l') (Site l') ℂ) (ν : Site l' → ℂ)
    (q' : Site l' → ℝ) :
    (G.point X X' Bl ν q').dat' = stateData' (Anderson2D.hopping l' - residSum Bl q') (4 - G.d')
      (1 / G.u) (X', liftTime G.u G.h') := by
  simp only [LiftData.dat', LiftData.base', GluePar.point]

/-- The point of an object of §25.3 [sub:common-path-3], by its data. -/
private theorem host_pt {Ω : Type} {l l' : ℕ} (W : GlueObj Ω l l') (X : Ω → Site l → ℝ) (ω : Ω) :
    W.pt X ω = W.toGluePar.point (X ω) (W.X' ω) (W.Bl ω) (W.ν ω) := by
  unfold GlueObj.pt
  rfl

/-- `HostGood` does not depend on the physical lattice: two sets of parameters with the same data on
the lattice of the construction. -/
private theorem host_change {l l₁ l' : ℕ} [NeZero l] [NeZero l₁] [NeZero l'] {c : LiftPar}
    {b B e₀ CP : ℝ} {Mo : ℕ} {Ck : ℕ → ℝ} {u d' h' q₀ e : ℝ} {m : ℂ} {nl : ℕ}
    {cg : Fin nl → CellGrid l'} (d h δ η d₁ h₁ δ₁ η₁ : ℝ) (a₀ : ZMod l → ZMod l')
    (a₁ : ZMod l₁ → ZMod l') (X : Site l → ℝ) (X₁ : Site l₁ → ℝ) (X' : Site l' → ℝ)
    (Bl : Fin nl → Matrix (Site l') (Site l') ℂ) (ν : Site l' → ℂ) (q' : Site l' → ℝ)
    (part' : CellGrid l')
    (H : HostGood c b B e₀ CP Mo Ck
      ((⟨u, d, h, d', h', δ, η, a₀, nl, cg, q₀, m, e⟩ : GluePar l l').point X X' Bl ν q') part') :
    HostGood c b B e₀ CP Mo Ck
      ((⟨u, d₁, h₁, d', h', δ₁, η₁, a₁, nl, cg, q₀, m, e⟩ : GluePar l₁ l').point X₁ X' Bl ν q')
      part' := by
  obtain ⟨⟨r1, r2, r3, r4, r5, r6, r7⟩, g1, g2, g3, g4, g5, g6, g7⟩ := H
  rw [host_base] at r3
  rw [host_pen] at r4
  rw [host_state] at g3 g4 g5 g6
  refine ⟨⟨r1, r2, ?_, ?_, r5, r6, r7⟩, g1, g2, ?_, ?_, ?_, ?_, g7⟩
  · rw [host_base]; exact r3
  · rw [host_pen]; exact r4
  · rw [host_state]; exact g3
  · rw [host_state]; exact g4
  · rw [host_state]; exact g5
  · rw [host_state]; exact g6

/-- `HostGood` reads the lattice of the construction only, so it is the same statement for the lift
and for the direct mesh, §25.3 [sub:common-path-3], for every real diagonal `q'`. -/
theorem hostGood_direct {l l' : ℕ} [NeZero l] [NeZero l'] (G : GluePar l l') (c : LiftPar)
    (b B e₀ CP : ℝ) (Mo : ℕ) (Ck : ℕ → ℝ) (X : Site l → ℝ) (X' : Site l' → ℝ)
    (Bl : Fin G.nl → Matrix (Site l') (Site l') ℂ) (ν : Site l' → ℂ) (part' : CellGrid l')
    (q' : Site l' → ℝ := 0) :
    (G.point X X' Bl ν q').dat' = (G.direct.point X' X' Bl ν q').dat' ∧
      (HostGood c b B e₀ CP Mo Ck (G.point X X' Bl ν q') part' ↔
        HostGood c b B e₀ CP Mo Ck (G.direct.point X' X' Bl ν q') part') := by
  refine ⟨?_, ?_⟩
  · obtain ⟨u, d, h, d', h', δ, η, a₀, nl, cg, q₀, m, e⟩ := G
    exact (host_state ⟨u, d, h, d', h', δ, η, a₀, nl, cg, q₀, m, e⟩ X X' Bl ν q').trans
      (host_state ⟨u, d', h', d', h', 1, 0, id, nl, cg, q₀, m, e⟩ X' X' Bl ν q').symm
  · obtain ⟨u, d, h, d', h', δ, η, a₀, nl, cg, q₀, m, e⟩ := G
    exact ⟨host_change _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _,
      host_change _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩

/-- The tolerance of a root of the host is monotone. -/
private theorem host_root_mono {L k np : ℕ} [NeZero L] [NeZero np] {Z β ε ε' : ℝ} {w : ℂ}
    (hε : 0 ≤ ε) (h : ε ≤ ε') {H : Matrix (Site L) (Site L) ℂ} {νp : Tl k → Site np → ℂ}
    {ν : Site L → ℂ} (H1 : HostRoot L k np Z β w ε H νp ν) : HostRoot L k np Z β w ε' H νp ν :=
  ⟨H1.root, fun x => (H1.near x).trans h, fun v => (H1.gap v).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hε h 2)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)), H1.close⟩

/-- A partition compared with one length is comparable with a length of the same size. -/
private theorem host_comparable {l : ℕ} [NeZero l] {G : CellGrid l} {κ₁ κ₂ κ₃ κ₄ ℓ ℓ' : ℝ}
    (h1 : κ₃ * ℓ' ≤ κ₁ * ℓ) (h2 : κ₂ * ℓ ≤ κ₄ * ℓ') (hG : G.Comparable κ₁ κ₂ ℓ) :
    G.Comparable κ₃ κ₄ ℓ' := by
  have key : ∀ {k : ℕ} (cz : ZMod l → Fin k), ArcComparable cz κ₁ κ₂ ℓ →
      ArcComparable cz κ₃ κ₄ ℓ' := fun cz H i => by
    obtain ⟨a, len, a1, a2, a3, a4, a5⟩ := H i
    exact ⟨a, len, a1, a2, a3, a4.imp_left (h1.trans ·), a5.trans h2⟩
  exact ⟨key _ hG.1, key _ hG.2⟩

/-- The premises of the patching at the order `M_o` give those at a lower order `M₀` with the
constants of that order. -/
private theorem host_in_low {L k np : ℕ} [NeZero L] [NeZero np] {Z K β 𝔟 : ℝ} {w : ℂ} {c : PrimCst}
    {M₀ Mo : ℕ} (hM : M₀ ≤ Mo) {Cm₀ Cv₀ : ℕ → ℝ}
    (hc : ∀ j ≤ M₀, c.Cm j = Cm₀ j ∧ c.Cv j = Cv₀ j) {am ap : ℝ} {ι : Tl k → Type}
    {kk : ∀ a, ι a → ℕ} {S₀ : ∀ a i, Matrix (Site np) (Fin (kk a i)) ℝ}
    {H : Matrix (Site L) (Site L) ℂ} {Hp : Tl k → Matrix (Site np) (Site np) ℂ}
    {νp : Tl k → Site np → ℂ} (h : HostIn L k np Z K β w 𝔟 c Mo am ap S₀ H Hp νp) :
    HostIn L k np Z K β w 𝔟 { c with Cm := Cm₀, Cv := Cv₀ } M₀ am ap S₀ H Hp νp := by
  refine ⟨h.scale, h.center, h.host, h.range, fun a => ?_, h.agree⟩
  have p := h.prim a
  refine ⟨p.root, p.near, p.gap, fun 𝔅 𝔙 hB hV => ?_, p.form, p.passive, p.lists⟩
  have hr : Finset.range (M₀ + 1) ⊆ Finset.range (Mo + 1) := Finset.range_subset_range.2 (by omega)
  obtain ⟨s1, s2⟩ := p.spatial 𝔅 𝔙 (hB.trans hr) (hV.trans hr)
  have le : ∀ {S : Finset ℕ}, S ⊆ Finset.range (M₀ + 1) → ∀ j ∈ S, j ≤ M₀ := fun hS j hj => by
    have := Finset.mem_range.1 (hS hj); omega
  exact ⟨fun b hb => (s1 b hb).trans_eq (hc b (le hB b hb)).1, fun v hv => by
    have e : c.Cv v = Cv₀ v := (hc v (le hV v hv)).2
    have := s2 v hv
    rwa [e] at this⟩

/-- The range of the signed blocks from the partition of the stages, §25.3 [sub:common-path-3]:
`32 ≤ 1 + log u`. -/
private theorem host_cell_range {L k np n : ℕ} [NeZero L] [NeZero np] {u γ h Cc : ℝ} {F : Fr n}
    {cg : ℕ → CellGrid L} {cH : ℕ → Site L → Site L ⊕ Site np}
    {cP : ℕ → Tl k → Site np → Site L ⊕ Site np} (hu : Real.exp 31 ≤ u) (hh : 0 < h)
    (hc : GlueCells L k np Cc F.N (fun j => Real.sqrt (u / (F.bet j * F.m.im))) cg cH cP)
    {κ : Type} (H : Hist np n κ) (hl : ∀ j ≤ F.N,
      (edgePre u γ F H j).h = F.bet j * F.m.im / u ∧
        u / h ≤ ellOf (edgePre u γ F H j) ∧ ellOf (edgePre u γ F H j) ≤ 32 * u ^ 31 / h)
    {j : ℕ} (hj : j ≤ F.N) {x y : Site L} (hxy : (cg j).cell x = (cg j).cell y) :
    h * torusDist x y ≤ u ^ 31 * (1 + Real.log u) := by
  have hu0 : 0 < u := (Real.exp_pos _).trans_le hu
  have hlog : 31 ≤ Real.log u := (Real.le_log_iff_exp_le hu0).2 hu
  obtain ⟨l1, -, l3⟩ := hl j hj
  have e : ellOf (edgePre u γ F H j) = Real.sqrt (u / (F.bet j * F.m.im)) := by
    have a1 : ellOf (edgePre u γ F H j) = 1 / Real.sqrt (edgePre u γ F H j).h := by
      rw [ellOf]
    rw [a1, l1, one_div, ← Real.sqrt_inv, inv_div]
  rw [e] at l3
  have a2 : (torusDist x y : ℝ) + 1 ≤ 1 * Real.sqrt (u / (F.bet j * F.m.im)) :=
    compact_cell_dist (cg j) (hc.size j hj) hxy
  have a3 : (torusDist x y : ℝ) ≤ 32 * u ^ 31 / h := by linarith
  calc h * torusDist x y ≤ h * (32 * u ^ 31 / h) := mul_le_mul_of_nonneg_left a3 hh.le
    _ = u ^ 31 * 32 := by field_simp
    _ ≤ u ^ 31 * (1 + Real.log u) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- The numbers of a grid of the edge family: `0 < h`, `0 < γ` and `h² = uγ`. -/
private theorem host_var {cT B d₀ u T M d h : ℝ} {L : ℕ} (hu : 1 ≤ u)
    (hs : PolyScale cT B d₀ u T M d h L) :
    1 ≤ T ∧ 0 < h ∧ 0 < edgeVar M T ∧ h ^ 2 = u * edgeVar M T := by
  have hu0 : 0 < u := by linarith
  have hT : 1 ≤ T := le_trans (by rw [Real.one_le_sqrt]; exact hu) hs.clock.1
  have hh : 0 < h := lt_of_lt_of_le (by positivity) hs.mesh.1
  have hM : 0 < M := by linarith [hs.grid.one_le]
  have e1 : Real.exp (-T) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hq : 0 < 1 - Real.exp (-T) := by linarith
  have hγ : 0 < edgeVar M T := by unfold edgeVar; positivity
  refine ⟨hT, hh, hγ, ?_⟩
  have h0 : 0 < u * edgeVar M T := mul_pos hu0 hγ
  rw [hs.grid.mesh, ← Real.exp_natCast_mul]
  unfold edgeLog
  rw [show ((2 : ℕ) : ℝ) * -(-Real.log (u * edgeVar M T) / 2) = Real.log (u * edgeVar M T) by
    push_cast; ring]
  exact Real.exp_log h0

set_option maxHeartbeats 400000 in
-- The proof joins all lemmas of the patching and of the change of units at one point.
/-- The host at one point for one mask, §25.3 [sub:common-path-3] and §32.3 [sub:admission-4]: from
the premises of the patching with all lists, and (23.1) [eq:localdiag] for the real diagonal of the
marked tiles, the root, the gap, the spatial bounds, the form, the passive diagonal and the lists of
the host at the size `u`. The constants of the record do not depend on `C_*`. The form
constants and `C_j`, `2j ≤ M₀`, come from the constants of the orders at most `M₀`, before `M_o`. -/
theorem host_point (cT B : ℝ) (hcT : 0 < cT) (hB : 1 ≤ B) (M₀ : ℕ) (hM₀ : 60 ≤ M₀)
    (Cm₀ Cv₀ : ℕ → ℝ) (CP am ap : ℝ) (hCP : 0 < CP) (ha : 0 < am ∧ am ≤ ap) :
    ∃ (Ck₀ : ℕ → ℝ) (b' B' : ℝ), 0 < b' ∧ b' ≤ B' ∧ ∀ Mo : ℕ, M₀ ≤ Mo → ∀ Cm Cv : ℕ → ℝ,
    (∀ j ≤ M₀, Cm j = Cm₀ j ∧ Cv j = Cv₀ j) → ∃ Ck : ℕ → ℝ, (∀ i, 0 ≤ Ck i) ∧
    (∀ j, 2 * j ≤ M₀ → Ck j = Ck₀ j) ∧ ∀ (c : PrimCst) (L₀ Cc Cq e₀ : ℝ), c.Ok → c.Cm = Cm →
    c.Cv = Cv → c.CP = CP → 1 ≤ L₀ → 0 < e₀ → ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ (u T M d h d₀ : ℝ)
      (L k np n : ℕ) [NeZero L] [NeZero np], u₀ ≤ u → d₀ ≤ 1 → PolyScale cT B d₀ u T M d h L →
    k = glueCount u B L → np = 6 * Host.tileLen L k → ∀ (ι : Tl k → Type) (kk : ∀ a, ι a → ℕ)
      (S : ∀ a i, Matrix (Site L) (Fin (kk a i)) ℝ) (F : Fr n) (cg : ℕ → CellGrid L)
      (cH : ℕ → Site L → Site L ⊕ Site np) (cP : ℕ → Tl k → Site np → Site L ⊕ Site np)
      (A : Asg L k np n (GridSpace (Site L) n fun _ => ℕ → ℝ) (Site L ⊕ Site np) Empty)
      (mk : Finset (Tl k)) (σ : Type) [Fintype σ] (hs : Tl k → σ → Hist np n (Site L ⊕ Site np))
      (ω : GridSpace (Site L) n fun _ => ℕ → ℝ) (νp : Tl k → Site np → ℂ),
    PolyAt u (edgeVar M T) B L₀ Cc (4 - d) c Mo (fun a i => primList L k np a (S a i)) F cg cH cP A
      mk hs ω → LocalDiag h Cq (glueDiag F A mk ω) →
    HostIn L k np (glueM u B ^ 100) (u / F.m.im) (F.bet F.N) (F.m / (F.m.im : ℂ)) (glueBase u) c Mo
      am ap (fun a i => primList L k np a (S a i)) (A.host F.m.im F ω)
      (fun a => A.prim F.m.im F ω a) νp → ∃ ν : Site L → ℂ,
      let G : GluePar L L := ⟨u, d, h, d, h, 1, 0, id, F.N + 1, fun j => cg j, min e₀ (1 / 2),
        F.m, min e₀ (1 / 16)⟩
      let P := G.point (gridX F.g (edgeVar M T) (F.k F.N) ω) (gridX F.g (edgeVar M T) (F.k F.N) ω)
        (fun j => maskLayer F A mk ω j) ν (glueDiag F A mk ω)
      HostGood (gluePar cT Cq) b' B' e₀ (CP + 1) Mo Ck P (cg F.N) ∧ ∀ a i, (∀ x j, S a i x j ≠ 0 →
        Host.NearTile L k (ix a) (Host.tileLen L k / 4) x) → (kk a i : ℝ) ≤ u →
        (∀ x j, 0 ≤ S a i x j) → (∀ j, ∑ x, S a i x j = 1) →
          ListOut P.dat' (S a i) c.cw (16 * c.Cw) := by
  have hB0 : 0 < B := by linarith
  obtain ⟨Cb₀, Cv₁, am', ap', ham', hap', Hl1⟩ := patch_spatial M₀ hM₀ Cm₀ Cv₀ am ap ha
  obtain ⟨Ck₀, hCk₀, Hl2⟩ := unit_spatial M₀ Cb₀ Cv₁
  refine ⟨Ck₀, am', 8 * ap', ham', by linarith, fun Mo hMo Cm Cv hag => ?_⟩
  obtain ⟨Cb', Cv', _, _, -, -, H1⟩ := patch_spatial Mo (hM₀.trans hMo) Cm Cv am ap ha
  obtain ⟨Ck₁, hCk₁, H2⟩ := unit_spatial Mo Cb' Cv'
  obtain ⟨Ck, hCk⟩ : ∃ Ck : ℕ → ℝ, Ck = fun j => if 2 * j ≤ M₀ then Ck₀ j else Ck₁ j := ⟨_, rfl⟩
  have k1 : ∀ j, 2 * j ≤ M₀ → Ck j = Ck₀ j := fun j hj => by rw [hCk]; exact ite_eq_left hj
  have k2 : ∀ j, ¬ 2 * j ≤ M₀ → Ck j = Ck₁ j := fun j hj => by rw [hCk]; exact ite_eq_right hj
  refine ⟨Ck, fun i => ?_, k1, ?_⟩
  · by_cases hi : 2 * i ≤ M₀
    · rw [k1 i hi]; exact hCk₀ i
    · rw [k2 i hi]; exact hCk₁ i
  intro c L₀ Cc Cq e₀ hc hcm hcv hcP hL₀ he
  obtain ⟨v₁, -, H1⟩ := H1 B c hB0 hc hcm hcv
  obtain ⟨v₂, -, Hl1⟩ := Hl1 B { c with Cm := Cm₀, Cv := Cv₀ } hB0
    ⟨hc.first, hc.last, hc.weight⟩ rfl rfl
  obtain ⟨u₁, hu₁⟩ : ∃ u₁, u₁ = max v₁ v₂ := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min e₀ (1 / 16) := ⟨_, rfl⟩
  have hε0 : 0 < ε := hε ▸ lt_min he (by norm_num)
  have hε16 : ε ≤ 1 / 16 := hε ▸ min_le_right _ _
  obtain ⟨u₂, -, H3⟩ := patch_root B ε hB0 ⟨hε0, by linarith⟩ c hc
  obtain ⟨u₃, -, H4⟩ := passive_host B hB0 c hc
  obtain ⟨u₄, -, H5⟩ := listOut_host B hB0 c hc
  obtain ⟨u₅, -, H6⟩ := glue_layers c.CP c.C₁ L₀ (2 ^ 9) hc.first.2.1 hc.last.2.1 hL₀
  obtain ⟨u₆, hu₆, H7⟩ := glue_tiles cT B hcT hB0
  obtain ⟨v₇, -, H8⟩ := frame_ok L₀ hL₀
  obtain ⟨v₈, -, H9⟩ := frame_length L₀ hL₀
  obtain ⟨u₇, hu₇⟩ : ∃ u₇, u₇ = max v₇ (max v₈ (Real.exp 31)) := ⟨_, rfl⟩
  refine ⟨u₁ ⊔ (u₂ ⊔ (u₃ ⊔ (u₄ ⊔ (u₅ ⊔ (u₆ ⊔ (u₇ ⊔ 4)))))), ?_, ?_⟩
  · refine le_trans (by norm_num : (1 : ℝ) ≤ 4) ?_
    exact le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right
      (le_sup_of_le_right (le_sup_of_le_right le_sup_right)))))
  intro u T M d h d₀ L k np n _ _ hu hd₀ hs hkdef hnp ι kk S F cg cH cP A mk σ _ hs' ω νp R hdg hIn
  have g1 : u₁ ≤ u := le_sup_left.trans hu
  have hu := le_sup_right.trans hu
  have g2 : u₂ ≤ u := le_sup_left.trans hu
  have hu := le_sup_right.trans hu
  have g3 : u₃ ≤ u := le_sup_left.trans hu
  have hu := le_sup_right.trans hu
  have g4 : u₄ ≤ u := le_sup_left.trans hu
  have hu := le_sup_right.trans hu
  have g5 : u₅ ≤ u := le_sup_left.trans hu
  have hu := le_sup_right.trans hu
  have g6 : u₆ ≤ u := le_sup_left.trans hu
  have hu := le_sup_right.trans hu
  have g7 : u₇ ≤ u := le_sup_left.trans hu
  have hu4 : 4 ≤ u := le_sup_right.trans hu
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  obtain ⟨hT1, hh0, hγ, hsq⟩ := host_var hu1 hs
  obtain ⟨t1, t2, t3, t4, -⟩ := H7 u T h L g6 hs.clock.1 hs.clock.2 hs.mesh.1 hs.mesh.2 hs.side.1
    hs.side.2
  rw [← hkdef] at t1 t2 t3 t4
  have hk : 4 ≤ k := by exact_mod_cast hu4.trans t1
  obtain ⟨hF1, hF, hk0⟩ := R.frame
  obtain ⟨Y, hYd⟩ : ∃ Y, Y = F.m.im := ⟨_, rfl⟩
  have hY : 1 / 8 ≤ Y ∧ Y ≤ 1 / 2 := hYd ▸ hF.root
  have hYp : 0 < Y := by linarith [hY.1]
  have hE : F.E = 4 - d := by rw [hF1]; rfl
  obtain ⟨ν, hν⟩ := H3 u g2 L k np hkdef hk hnp _ _ _ Mo am ap ι kk _ _ _ νp hIn
  have hν4 := host_root_mono hε0.le (show ε ≤ 1 / 4 by linarith) hν
  obtain ⟨hSp, -⟩ := H1 u ((hu₁ ▸ le_max_left _ _).trans g1) L k np hkdef hk hnp _ _ _ ι kk _ _ _ νp
    ν hIn hν4
  obtain ⟨hSp₀, hFo⟩ := Hl1 u ((hu₁ ▸ le_max_right _ _).trans g1) L k np hkdef hk hnp _ _ _ ι kk
    _ _ _ νp ν (host_in_low hMo (by rw [hcm, hcv]; exact hag) hIn) hν4
  have hK1 : 1 ≤ u / F.m.im := by
    rw [← hYd, le_div_iff₀ hYp]; linarith [hY.2]
  have hPa := H4 u g3 L k np hkdef hk hnp _ _ _ Mo am ap ι kk _ _ _ νp ν hK1 hIn hν4
  have hLa := H6 u _ h g5 hh0 hsq n L k np _ σ F R.states.1 R.states.2.1 hk t2 hnp hF Cc cg cH cP
    R.cells.1 A mk hs' ω R.rule (fun j => (R.cells.2 j).1) R.states.2.2 R.cost
  have hN := glue_native (H8 u _ n F ((hu₇ ▸ le_max_left _ _).trans g7) hF).1 ⟨hγ, hF.var.2.2⟩
    R.rule.symm F.m.im
  rw [glue_split hk R.rule] at hN
  have hβ : F.bet F.N = Y ^ 2 * warmBeta u h := by
    unfold Fr.bet
    rw [hF.var.2.2, one_div, inv_inv, hF.stages.2.2.2.1, ← hYd]
    unfold warmBeta remVar
    rw [hsq]; field_simp
  have hβ0 : 0 < F.bet F.N := hIn.scale.1
  have hK0 : 0 < u / F.m.im := by linarith
  have hyν : ∀ x, 1 / 2 ≤ (ν x).im ∧ (ν x).im ≤ 2 := fun x => by
    have a1 := (Complex.abs_im_le_norm _).trans (hν.near x)
    rw [Complex.sub_im, hIn.center] at a1
    have a2 := abs_le.1 a1
    constructor <;> linarith [a2.1, a2.2]
  have hell : ∀ x : ℝ, x = u / (F.bet F.N * F.m.im) → x = u / F.m.im / F.bet F.N := fun x hx => by
    rw [hx, div_div, mul_comm]
  have hpart : (cg F.N).Comparable (1 / 3) 1 (Real.sqrt (u / F.m.im / F.bet F.N)) := by
    have := R.cells.1.size F.N le_rfl
    rwa [hell _ rfl] at this
  let G : GluePar L L := ⟨u, d, h, d, h, 1, 0, id, F.N + 1, fun j => cg j, min e₀ (1 / 2),
    F.m, min e₀ (1 / 16)⟩
  let X := gridX F.g (edgeVar M T) (F.k F.N) ω
  let P : LiftData L L := G.point X X (fun j => maskLayer F A mk ω j) (fun x => (Y : ℂ) * ν x)
    (glueDiag F A mk ω)
  have hPb : P.base' = Anderson2D.hopping L -
      residSum (fun j : Fin (F.N + 1) => maskLayer F A mk ω j) (glueDiag F A mk ω) :=
    host_base G X X _ _ _
  have hPu : P.u = u := rfl
  have hPh : P.h' = h := rfl
  have hPd : P.d' = d := rfl
  have hPx : P.X' = gridX F.g (edgeVar M T) (F.k F.N) ω := rfl
  have hbs : RealSym P.base' := hPb ▸ host_resid_sym hLa _
  obtain ⟨r1, r2, r3⟩ := unit_root P (Y := Y) (q := ε) hYp hu1 hh0 hbs (ν := ν) (fun x => rfl)
    (H := A.host F.m.im F ω) (by
      rw [hN, hE, ← hYd, hPb, hPd, hPx]) (by
      have := hν.root
      rwa [hβ] at this) ⟨hε0.le, by linarith⟩ (by
      have := hν.gap
      rwa [hβ] at this)
  have r3 : P.dat' = physData (Host.resp (u / F.m.im) (F.bet F.N) (A.host F.m.im F ω) ν) Y := by
    rw [r3, hβ, ← hYd, hPu, hPh]
  obtain ⟨f1, f2⟩ := glueUnit_form hK0 hβ0 ⟨hY.1, by linarith [hY.2]⟩ hIn.host.1 hν.root
    ⟨ham', hap'⟩ (hFo _ hpart)
  obtain ⟨s1, s2, s3⟩ := H2 L (u / F.m.im) (F.bet F.N) Y (c.CP + 1) (A.host F.m.im F ω) ν hK0 hβ0
    hY.1 (by linarith [hY.2]) hIn.host.1 hν.root hyν hSp hPa (cg F.N) hpart
  obtain ⟨q1, q2, -⟩ := Hl2 L (u / F.m.im) (F.bet F.N) Y (c.CP + 1) (A.host F.m.im F ω) ν hK0 hβ0
    hY.1 (by linarith [hY.2]) hIn.host.1 hν.root hyν hSp₀ hPa (cg F.N) hpart
  have hnear : ∀ x, ‖(Y : ℂ) * ν x - F.m‖ ≤ min e₀ (1 / 16) := fun x => by
    have a1 := hν.near x
    have a2 : (Y : ℂ) * ν x - F.m = (Y : ℂ) * (ν x - F.m / (F.m.im : ℂ)) := by
      rw [mul_sub, ← hYd, mul_div_cancel₀ _ (by exact_mod_cast hYp.ne')]
    rw [a2, norm_mul, Complex.norm_real, Real.norm_of_nonneg hYp.le, ← hε]
    have a3 := norm_nonneg (ν x - F.m / (F.m.im : ℂ))
    nlinarith [hY.2]
  have hroot8 : Real.sqrt (Y ^ 3 * (u / F.m.im / F.bet F.N)) ≤
      Real.sqrt (u / F.m.im / F.bet F.N) ∧ Real.sqrt (u / F.m.im / F.bet F.N) ≤
      23 * Real.sqrt (Y ^ 3 * (u / F.m.im / F.bet F.N)) := by
    have a0 : 0 ≤ u / F.m.im / F.bet F.N := by linarith [hIn.scale.2.2.1]
    have a1 : Y ^ 3 ≤ 1 := pow_le_one₀ hYp.le (by linarith [hY.2])
    have a2 : (1 / 8 : ℝ) ^ 3 ≤ Y ^ 3 := pow_le_pow_left₀ (by norm_num) hY.1 3
    refine ⟨Real.sqrt_le_sqrt (by nlinarith), ?_⟩
    rw [show (23 : ℝ) = Real.sqrt (23 ^ 2) by rw [Real.sqrt_sq (by norm_num)],
      ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  refine ⟨fun x => (Y : ℂ) * ν x,
    ⟨⟨hLa, hdg, r1, ?_, ⟨?_, ?_⟩, ⟨?_, ?_, R.base.2⟩, ⟨?_, ?_, hnear⟩⟩,
      ⟨le_rfl, min_le_left _ _⟩, hF.root, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
  · refine fun v => (r2 v).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hε0.le ?_ 2)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    exact hε.trans_le (min_le_min_left e₀ (by norm_num))
  · exact le_min he.le (by norm_num)
  · change u ^ (-(64 : ℝ)) ≤ 1 - min e₀ (1 / 2)
    refine le_trans ?_ (sub_le_sub_left (min_le_right e₀ (1 / 2)) 1)
    have a1 : u ^ (-(64 : ℝ)) ≤ u ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
    rw [Real.rpow_neg_one, inv_eq_one_div] at a1
    exact a1.trans ((one_div_le_one_div_of_le (by norm_num) hu4).trans (by norm_num))
  · exact hF.root.1
  · exact hF.root.2
  · exact (lt_min he (by norm_num)).le
  · change min e₀ (1 / 16) ≤ 1 / 8 / 2
    exact (min_le_right _ _).trans (by norm_num)
  · change (cg F.N).Comparable (1 / 3) 23 (ellOf P.dat')
    rw [r3, f2]
    exact host_comparable (by linarith [hroot8.1]) (by linarith [hroot8.2]) hpart
  · change FormBounds P.dat' (cg F.N) am' (8 * ap')
    rw [r3]; exact f1
  · change ∀ j ≤ Mo, P.dat'.J j ≤ Ck j
    rw [r3]; intro j hj
    by_cases h2 : 2 * j ≤ M₀
    · rw [k1 j h2]; exact q1 j (by omega)
    · rw [k2 j h2]; exact s1 j hj
  · change ∀ i, 2 * i ≤ Mo → EntranceHigh P.dat' i (Ck i) (cg F.N)
    rw [r3]; intro i hi
    by_cases h2 : 2 * i ≤ M₀
    · rw [k1 i h2]; exact q2 i h2
    · rw [k2 i h2]; exact s2 i hi
  · change Anderson2D.Stage.PassiveDiagLine P.dat' (CP + 1)
    rw [r3, ← hcP]; exact s3
  · intro i x y hxy
    have b1 : v₈ ≤ u := ((le_max_left _ _).trans (hu₇ ▸ le_max_right _ _)).trans g7
    have b2 : Real.exp 31 ≤ u := ((le_max_right _ _).trans (hu₇ ▸ le_max_right _ _)).trans g7
    exact host_cell_range b2 hh0 R.cells.1 _
      (H9 u _ h n F b1 hF hh0 hsq np _ (A.hp ω (⟨0, by omega⟩, ⟨0, by omega⟩)))
      (Nat.lt_succ_iff.1 i.isLt) hxy
  · intro a i l1 l2 l3 l4
    change ListOut P.dat' (S a i) c.cw (16 * c.Cw)
    rw [r3, show 16 * c.Cw = 8 * (2 * c.Cw) by ring]
    exact unit_lists hK0 hβ0 ⟨hY.1, by linarith [hY.2]⟩ (by linarith [hc.last.2.2.2]) hIn.host.1
      hν.root (H5 u g4 L k np hkdef hk hnp _ _ _ Mo am ap ι kk S _ _ νp ν hIn hν4 a i l2 l3 l4 l1)

/-- The zero blocks have the structure of the layers of the same partitions. -/
private theorem host_layers_zero {l : ℕ} [NeZero l] {h K : ℝ} {nl : ℕ} {cg : Fin nl → CellGrid l}
    {D : Fin nl → Matrix (Site l) (Site l) ℂ} (hD : SignedLayers h K cg D) :
    SignedLayers h K cg fun _ => 0 := by
  have h1 := layers_sub hD fun _ => ∅
  have h2 : (fun j => Matrix.of fun x y => if (cg j).cell x ∈ (∅ : Finset (Fin (cg j).k₁ ×
      Fin (cg j).k₂)) then D j x y else 0) = fun _ => (0 : Matrix (Site l) (Site l) ℂ) := by
    funext j
    ext x y
    rw [of_apply, Matrix.zero_apply]
    exact ite_eq_right (Finset.notMem_empty _)
  rwa [h2] at h1

/-- A function set to a constant off a measurable set. -/
private theorem host_meas_ite {Ω β : Type} [MeasurableSpace Ω] [MeasurableSpace β] {A : Set Ω}
    [DecidablePred (· ∈ A)] (hA : MeasurableSet A) {f : Ω → β} (hf : Measurable f) (c : β) :
    Measurable fun ω => if ω ∈ A then f ω else c :=
  Measurable.ite hA hf measurable_const

/-- The operator is a measurable function of the blocks and the potential. -/
private theorem host_ham_meas {Ω : Type} [MeasurableSpace Ω] {l nl : ℕ} [NeZero l]
    (Bl : Ω → Fin nl → Matrix (Site l) (Site l) ℂ) (hBl : ∀ j, Measurable fun ω => Bl ω j)
    (X : Ω → Site l → ℝ) (hX : Measurable X) :
    Measurable fun ω => respHam' (Anderson2D.hopping l - residSum (Bl ω) 0) (X ω) := by
  refine Measurable.of_eval fun x => Measurable.of_eval fun z => ?_
  have e1 : ∀ j, Measurable fun ω => Bl ω j x z := fun j =>
    (measurable_pi_apply z).comp ((measurable_pi_apply x).comp (hBl j))
  have e2 : Measurable fun ω => X ω x := (measurable_pi_apply x).comp hX
  have e3 : (fun ω => respHam' (Anderson2D.hopping l - residSum (Bl ω) 0) (X ω) x z) = fun ω =>
      (Anderson2D.hopping l x z - ((∑ j, Bl ω j x z) + (0 : ℂ))) +
        if x = z then ((X ω x : ℝ) : ℂ) else 0 := by
    funext ω
    simp only [respHam', residSum, Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply,
      diagonal_apply, Pi.zero_apply, Complex.ofReal_zero, ite_self]
  rw [e3]
  refine Measurable.add (measurable_const.sub ((Finset.measurable_sum _ fun j _ => e1 j).add
    measurable_const)) ?_
  split_ifs
  · exact Complex.measurable_ofReal.comp e2
  · exact measurable_const

/-- At the empty mask the layers are all layers. -/
private theorem host_layer_empty {L k np n : ℕ} [NeZero L] [NeZero np] {Ωs : Fin (n + 1) → Type}
    [∀ i, MeasurableSpace (Ωs i)] {κ : Type} (F : Fr n)
    (A : Asg L k np n (GridSpace (Site L) n Ωs) κ Empty) (ω : GridSpace (Site L) n Ωs) (j : ℕ) :
    maskLayer F A ∅ ω j = glueLayer F A ω j := by
  ext x z; simp [maskLayer]

/-- At the empty mask the real diagonal is zero. -/
private theorem host_diag_empty {L k np n : ℕ} [NeZero L] [NeZero np] {Ωs : Fin (n + 1) → Type}
    [∀ i, MeasurableSpace (Ωs i)] {κ : Type} (F : Fr n)
    (A : Asg L k np n (GridSpace (Site L) n Ωs) κ Empty) (ω : GridSpace (Site L) n Ωs) :
    glueDiag F A ∅ ω = 0 := by
  ext x; simp [glueDiag]

/-- The cost of a stage is at most the charge. -/
private theorem host_cost_le {L k np n : ℕ} [NeZero L] [NeZero np] {Ωs : Fin (n + 1) → Type}
    [∀ i, MeasurableSpace (Ωs i)] {κ : Type} (F : Fr n)
    (A : Asg L k np n (GridSpace (Site L) n Ωs) κ Empty) (ω : GridSpace (Site L) n Ωs) {j : ℕ}
    (hj : j ≤ F.N) (a : Tl k) : tcost L k (A.dv F natD ω j) a ≤ tileCharge F A ω a :=
  Finset.single_le_sum (f := fun j => tcost L k (A.dv F natD ω j) a)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_range.2 (by omega))

/-- The layers of a free assignment have the form of the residual of Lemma 21 [lem:warm-lift]. -/
private theorem host_layers_empty (CP C₁ L₀ : ℝ) (hCP : 0 < CP) (hC₁ : 0 < C₁) (hL : 1 ≤ L₀) :
    ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ (u γ h : ℝ), u₀ ≤ u → 0 < h → h ^ 2 = u * γ →
    ∀ (n L k np : ℕ) [NeZero L] [NeZero np] (Ωs : Fin (n + 1) → Type) [∀ i, MeasurableSpace (Ωs i)]
      (F : Fr n), 4 ≤ k → 2 * k ≤ L → np = 6 * Host.tileLen L k → GlueFrame u γ L₀ F →
    ∀ (Cc : ℝ) (cg : ℕ → CellGrid L) (cH : ℕ → Site L → Site L ⊕ Site np)
      (cP : ℕ → Tl k → Site np → Site L ⊕ Site np),
    GlueCells L k np Cc F.N (fun j => Real.sqrt (u / (F.bet j * F.m.im))) cg cH cP →
    ∀ (A : Asg L k np n (GridSpace (Site L) n Ωs) (Site L ⊕ Site np) Empty),
    IsAsg F 0 ∅ Empty.elim natD A → (∀ j, A.c.cell j = cH j) → ∀ ω, CopiesOk u γ CP C₁ F A ω →
    (∀ a, tileCharge F A ω a ≤ u ^ (1.9 : ℝ)) →
      SignedLayers h (u ^ (64 : ℝ)) (fun j : Fin (F.N + 1) => cg j)
        fun j : Fin (F.N + 1) => glueLayer F A ω j := by
  obtain ⟨u₀, h1, H⟩ := glue_layers CP C₁ L₀ 1 hCP hC₁ hL
  refine ⟨u₀, h1, fun u γ h hu hh hs n L k np _ _ Ωs _ F hk hkL hnp hF Cc cg cH cP hc A hA hcA ω hC
    hch => ?_⟩
  have R := H u γ h hu hh hs n L k np Ωs Unit F (by simp) (by simp) hk hkL hnp hF Cc cg cH cP hc A
    ∅ _ ω (maskRule_empty hA ω) hcA (fun a _ => hC a)
    fun j hj a _ => (host_cost_le F A ω hj a).trans (hch a)
  simpa only [host_layer_empty] using R

/-- The link of the blocks and the charges, (25.3) [eq:G97], for a free assignment. -/
private theorem host_rank_empty (CP C₁ L₀ : ℝ) (hCP : 0 < CP) (hC₁ : 0 < C₁) (hL : 1 ≤ L₀) :
    ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ (u γ : ℝ), u₀ ≤ u →
    ∀ (n L k np : ℕ) [NeZero L] [NeZero np] (Ωs : Fin (n + 1) → Type) [∀ i, MeasurableSpace (Ωs i)]
      (κ : Type) (F : Fr n), 4 ≤ k → 2 * k ≤ L → np = 6 * Host.tileLen L k →
    GlueFrame u γ L₀ F → ∀ (A : Asg L k np n (GridSpace (Site L) n Ωs) κ Empty),
    IsAsg F 0 ∅ Empty.elim natD A → ∀ ω, CopiesOk u γ CP C₁ F A ω → ∀ j ≤ F.N,
      (∀ x z, glueLayer F A ω j x z ≠ 0 → ∃ a : Tl k, InTile L k a x ∧ InTile L k a z) ∧
      ∀ a : Tl k, (tileCharge F A ω a = 0 → tilePart k (glueLayer F A ω j) a = 0) ∧
        (tileCharge F A ω a ≤ u ^ (0.99 : ℝ) → ((tilePart k (glueLayer F A ω j) a).rank : ℝ) ≤
          u ^ (-(0.00018 : ℝ)) * (tcost L k (A.dv F natD ω j) a)) := by
  obtain ⟨u₀, h1, H⟩ := glue_tiles_rank CP C₁ L₀ 1 hCP hC₁ hL
  refine ⟨u₀, h1, fun u γ hu n L k np _ _ Ωs _ κ F hk hkL hnp hF A hA ω hC j hj => ?_⟩
  obtain ⟨r1, r2⟩ := H u γ hu n L k np Ωs κ Unit F (by simp) (by simp) hk hkL hnp hF A ∅ _ ω
    (maskRule_empty hA ω) (fun a _ => hC a) j hj
  simp only [host_layer_empty] at r1 r2
  refine ⟨fun x z hxz => ?_, fun a => ?_⟩
  · obtain ⟨a, -, ha⟩ := r1 x z hxz
    exact ⟨a, ha⟩
  · obtain ⟨s1, s2, -⟩ := r2 a
    have c1 := host_cost_le F A ω hj a
    exact ⟨fun h => s1 (c1.trans (h.trans_le (Real.rpow_nonneg (by linarith) _))),
      fun h => s2 (c1.trans h)⟩

/-- The premises of the patching at a point of a run with charges at most `u^{1.9}`. -/
private theorem host_in_empty (cT B : ℝ) (hcT : 0 < cT) (hB : 1 ≤ B) :
    ∃ d₀ am ap : ℝ, 0 < d₀ ∧ 0 < am ∧ am ≤ ap ∧ ∀ (Mo : ℕ) (L₀ Cc D₁ : ℝ) (c : PrimCst),
    1 ≤ L₀ → c.Ok →
    ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ (u T M d h : ℝ) (L k np n : ℕ) [NeZero L] [NeZero np], u₀ ≤ u →
    PolyScale cT B d₀ u T M d h L → k = glueCount u B L → np = 6 * Host.tileLen L k →
    ∀ (ι : Tl k → Type) (kk : ∀ a, ι a → ℕ) (S₀ : ∀ a i, Matrix (Site np) (Fin (kk a i)) ℝ)
      (F : Fr n) (cg : ℕ → Spatial.CellGrid L) (cH : ℕ → Site L → Site L ⊕ Site np)
      (cP : ℕ → Tl k → Site np → Site L ⊕ Site np)
      (A : Asg L k np n (GridSpace (Site L) n fun _ => ℕ → ℝ) (Site L ⊕ Site np) Empty)
      (Aw : Set (GridSpace (Site L) n fun _ => ℕ → ℝ)),
    PolyRun u (edgeVar M T) B L₀ Cc D₁ (4 - d) c Mo S₀ F cg cH cP A Aw → ∀ ω ∈ Aw,
    (∀ a, tileCharge F A ω a ≤ u ^ (1.9 : ℝ)) → CopiesOk u (edgeVar M T) c.CP c.C₁ F A ω ∧
      ∃ νp : Tl k → Site np → ℂ, HostIn L k np (glueM u B ^ 100) (u / F.m.im) (F.bet F.N)
        (F.m / (F.m.im : ℂ)) (glueBase u) c Mo am ap S₀ (A.host F.m.im F ω)
        (fun a => A.prim F.m.im F ω a) νp := by
  obtain ⟨d₀, am, ap, hd, ha, hap, H⟩ := poly_in cT B hcT hB
  refine ⟨d₀, am, ap, hd, ha, hap, fun Mo L₀ Cc D₁ c hL hc => ?_⟩
  obtain ⟨u₁, g1, H⟩ := H Mo L₀ Cc c hL hc
  obtain ⟨u₂, -, G⟩ := polyRun_at L₀ Cc D₁ B Mo c hL hc
  refine ⟨max u₁ u₂, g1.trans (le_max_left _ _), ?_⟩
  intro u T M d h L k np n _ _ hu hs hk hnp ι kk S₀ F cg cH cP A Aw R ω hω hch
  obtain ⟨-, b1, -, b2⟩ := host_var (g1.trans ((le_max_left _ _).trans hu)) hs
  obtain ⟨p1, p2⟩ := G u _ _ h L k np n ((le_max_right _ _).trans hu) b1 b2 ι kk S₀ F cg cH cP A Aw
    R ω hω hch
  exact ⟨p1, H u T M d h L k np n ((le_max_left _ _).trans hu) hs hk hnp ι kk S₀ F cg cH cP A ∅ Unit
    _ ω p2⟩

/-- The host at one point of a run, at the empty mask. -/
private theorem host_point_empty (cT B : ℝ) (hcT : 0 < cT) (hB : 1 ≤ B) (M₀ : ℕ) (hM₀ : 60 ≤ M₀)
    (Cm₀ Cv₀ : ℕ → ℝ) (CP am ap : ℝ) (hCP : 0 < CP) (ha : 0 < am ∧ am ≤ ap) :
    ∃ (Ck₀ : ℕ → ℝ) (b' B' : ℝ), 0 < b' ∧ b' ≤ B' ∧ ∀ Mo : ℕ, M₀ ≤ Mo → ∀ Cm Cv : ℕ → ℝ,
    (∀ j ≤ M₀, Cm j = Cm₀ j ∧ Cv j = Cv₀ j) → ∃ Ck : ℕ → ℝ, (∀ i, 0 ≤ Ck i) ∧
    (∀ j, 2 * j ≤ M₀ → Ck j = Ck₀ j) ∧ ∀ (c : PrimCst) (L₀ Cc D₁ e₀ : ℝ), c.Ok → c.Cm = Cm →
    c.Cv = Cv → c.CP = CP → 1 ≤ L₀ → 0 < e₀ → ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ (u T M d h d₀ : ℝ)
      (L k np n : ℕ) [NeZero L] [NeZero np], u₀ ≤ u → d₀ ≤ 1 → PolyScale cT B d₀ u T M d h L →
    k = glueCount u B L → np = 6 * Host.tileLen L k → ∀ (ι : Tl k → Type) (kk : ∀ a, ι a → ℕ)
      (S : ∀ a i, Matrix (Site L) (Fin (kk a i)) ℝ) (F : Fr n) (cg : ℕ → CellGrid L)
      (cH : ℕ → Site L → Site L ⊕ Site np) (cP : ℕ → Tl k → Site np → Site L ⊕ Site np)
      (A : Asg L k np n (GridSpace (Site L) n fun _ => ℕ → ℝ) (Site L ⊕ Site np) Empty)
      (Aw : Set (GridSpace (Site L) n fun _ => ℕ → ℝ)) (νp : Tl k → Site np → ℂ),
    PolyRun u (edgeVar M T) B L₀ Cc D₁ (4 - d) c Mo (fun a i => primList L k np a (S a i)) F cg cH
      cP A Aw → ∀ ω ∈ Aw, (∀ a, tileCharge F A ω a ≤ u ^ (1.9 : ℝ)) →
    HostIn L k np (glueM u B ^ 100) (u / F.m.im) (F.bet F.N) (F.m / (F.m.im : ℂ)) (glueBase u) c Mo
      am ap (fun a i => primList L k np a (S a i)) (A.host F.m.im F ω)
      (fun a => A.prim F.m.im F ω a) νp → ∃ ν : Site L → ℂ,
      let G : GluePar L L := ⟨u, d, h, d, h, 1, 0, id, F.N + 1, fun j => cg j, min e₀ (1 / 2),
        F.m, min e₀ (1 / 16)⟩
      let P := G.point (gridX F.g (edgeVar M T) (F.k F.N) ω) (gridX F.g (edgeVar M T) (F.k F.N) ω)
        (fun j => glueLayer F A ω j) ν
      HostGood (gluePar cT) b' B' e₀ (CP + 1) Mo Ck P (cg F.N) ∧ ∀ a i, (∀ x j, S a i x j ≠ 0 →
        Host.NearTile L k (ix a) (Host.tileLen L k / 4) x) → (kk a i : ℝ) ≤ u →
        (∀ x j, 0 ≤ S a i x j) → (∀ j, ∑ x, S a i x j = 1) →
          ListOut P.dat' (S a i) c.cw (16 * c.Cw) := by
  obtain ⟨Ck₀, b', B', hb, hbB, H⟩ := host_point cT B hcT hB M₀ hM₀ Cm₀ Cv₀ CP am ap
    hCP ha
  refine ⟨Ck₀, b', B', hb, hbB, fun Mo hMo Cm Cv hag => ?_⟩
  obtain ⟨Ck, hCk, hCk₀, H⟩ := H Mo hMo Cm Cv hag
  refine ⟨Ck, hCk, hCk₀, fun c L₀ Cc D₁ e₀ hc hcm hcv hcP hL he => ?_⟩
  obtain ⟨u₁, g1, H⟩ := H c L₀ Cc 0 e₀ hc hcm hcv hcP hL he
  obtain ⟨u₂, -, G⟩ := polyRun_at L₀ Cc D₁ B Mo c hL hc
  refine ⟨max u₁ u₂, g1.trans (le_max_left _ _), ?_⟩
  intro u T M d h d₀ L k np n _ _ hu hd hs hk hnp ι kk S F cg cH cP A Aw νp R ω hω hch hIn
  obtain ⟨-, b1, -, b2⟩ := host_var (g1.trans ((le_max_left _ _).trans hu)) hs
  obtain ⟨-, p2⟩ := G u _ _ h L k np n ((le_max_right _ _).trans hu) b1 b2 ι kk _ F cg cH cP A Aw
    R ω hω hch
  have K := H u T M d h d₀ L k np n ((le_max_left _ _).trans hu) hd hs hk hnp ι kk S F cg cH cP A ∅
    Unit _ ω νp p2 (by
      rw [host_diag_empty]; intro x m _ _ _; simp) hIn
  simpa only [host_layer_empty, host_diag_empty] using K

/-- The host on the lattice of the construction, §25.3 [sub:common-path-3], on any space with the
native endpoint and seeds in the past of `s_w`. The form constants and `C_j`, `2j ≤ M₀`, come after
`B` and `M₀` and before `M_o`; the other constants of the record come after `M_o`, before the power
`D₁`, the rate `a`, the error `e₀` and the lists. The event fails with
probability at most `e^{−(a+1)T}`, for the maximum `C_aT` with `C_a = 16(a + 13)`. -/
theorem poly_host (hE : EdgeListsStmt) (cT B : ℝ) (hcT : 0 < cT) (hB : 1 ≤ B) : ∃ d₀ CP : ℝ,
    0 < d₀ ∧ 0 < CP ∧ ∀ M₀ : ℕ, 60 ≤ M₀ →
    ∃ (Ck₀ : ℕ → ℝ) (b' B' : ℝ), 0 < b' ∧ b' ≤ B' ∧ ∀ Mo : ℕ, M₀ ≤ Mo → ∃ Ck : ℕ → ℝ,
    (∀ i, 0 ≤ Ck i) ∧ (∀ j, 2 * j ≤ M₀ → Ck j = Ck₀ j) ∧
    ∀ e₀ D₁ aT cs Cs CL Cl : ℝ, 0 < e₀ → 0 < D₁ → 0 < aT → 0 < cs → 0 < Cs → 0 < CL → 0 ≤ Cl →
    ∃ cw Cw u₀ : ℝ, 0 < cw ∧ 0 < Cw ∧ ∀ (u T M d h : ℝ) (l : ℕ) [NeZero l], u₀ ≤ u →
    PolyScale cT B d₀ u T M d h l → ∀ (np : ℕ) [NeZero np], np = glueSide u B l →
    ∀ (ι : Type) [Fintype ι] (kk : ι → ℕ) (S : ∀ i, Matrix (Site l) (Fin (kk i)) ℝ)
      (tl : ι → Tl (glueCount u B l)),
    (∀ i x j, S i x j ≠ 0 → Host.NearTile l (glueCount u B l) (ix (tl i))
      (Host.tileLen l (glueCount u B l) / 4) x) → (∀ i, PrimaryList h u cs Cs (S i)) →
    TileLists h u cs Cs CL Cl (fun a (i : {i // tl i = a}) => kk i.1)
      (fun a i => primList l (glueCount u B l) np a (S i.1)) →
    ∀ (Ω : Type) (mp : MeasurableSpace Ω) [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (X : Ω → Site l → ℝ) (S₁ : Ω → ℕ → ℝ),
    SeededPast mp μ (warmVar u h) X S₁ → ∃ W : GlueObj Ω l l,
      (W.u = u ∧ W.d = d ∧ W.h = h ∧ W.d' = d ∧ W.h' = h ∧ W.a₀ = id ∧ W.δ = 1 ∧
        W.η = 0 ∧ W.X' = X ∧ W.k = glueCount u B l) ∧
      GlueOut mp μ (gluePar cT) b' B' e₀ CP (chargeMax aT) (aT + 1) D₁ T Mo Ck X W ∧
      ∀ ω ∈ W.A, ∀ i, ListOut (W.pt X ω).dat' (S i) cw Cw := by
  classical
  have hB0 : 0 < B := by linarith
  obtain ⟨d₁, CP, Cc, hd₁, hCP, H1⟩ := poly_run hE cT B hcT hB
  obtain ⟨d₂, am, ap, hd₂, ham, hap, H2⟩ := host_in_empty cT B hcT hB
  refine ⟨min (min d₁ d₂) 1, CP + 1, lt_min (lt_min hd₁ hd₂) one_pos, by linarith, fun M₀ hM₀ => ?_⟩
  obtain ⟨Cm₀, Cv₀, H1⟩ := H1 M₀
  obtain ⟨Ck₀, b', B', hb', hbB, H3⟩ := host_point_empty cT B hcT hB M₀ hM₀ Cm₀ Cv₀ CP am ap hCP
    ⟨ham, hap⟩
  refine ⟨Ck₀, b', B', hb', hbB, fun Mo hMo => ?_⟩
  obtain ⟨Cm, Cv, hag, H1⟩ := H1 Mo hMo
  obtain ⟨Ck, hCk, hCk₀, H3⟩ := H3 Mo hMo Cm Cv hag
  refine ⟨Ck, hCk, hCk₀, fun e₀ D₁ aT cs Cs CL Cl he hD₁ haT hcs hCs hCL hCl => ?_⟩
  obtain ⟨L₀, c, u₁, hL₀, hc, hcP, hcm, hcv, H1⟩ := H1 D₁ cs Cs CL Cl hD₁ hcs hCs hCL hCl
  obtain ⟨u₂, -, H2⟩ := H2 Mo L₀ Cc D₁ c hL₀ hc
  obtain ⟨u₃, -, H3⟩ := H3 c L₀ Cc D₁ e₀ hc hcm hcv hcP hL₀ he
  obtain ⟨u₄, -, H4⟩ := host_layers_empty c.CP c.C₁ L₀ hc.first.2.1 hc.last.2.1 hL₀
  obtain ⟨u₅, -, H5⟩ := host_rank_empty c.CP c.C₁ L₀ hc.first.2.1 hc.last.2.1 hL₀
  obtain ⟨u₆, hu₆, H6⟩ := glue_tiles cT B hcT hB0
  obtain ⟨uL, HL⟩ : ∃ uL : ℝ, ∀ u : ℝ, uL ≤ u → CL * u * glueBase u ^ (-(0.04 : ℝ)) ≤ u := by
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
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = chargeMax aT * cT := ⟨_, rfl⟩
  have hQ0 : 0 < Q := by rw [hQ]; unfold chargeMax; positivity
  refine ⟨c.cw, 16 * c.Cw, u₁ ⊔ (u₂ ⊔ (u₃ ⊔ (u₄ ⊔ (u₅ ⊔ (u₆ ⊔ (uL ⊔ Q ^ (10 / 9 : ℝ))))))),
    hc.last.2.2.1, by linarith [hc.last.2.2.2], ?_⟩
  intro u T M d h l _ hu hs np _ hnp ι _ kk S tl htl hSP hTL Ω mp _ μ _ X S₁ hX
  have g1 : u₁ ≤ u := le_sup_left.trans hu
  have hu := le_sup_right.trans hu
  have g2 : u₂ ≤ u := le_sup_left.trans hu
  have hu := le_sup_right.trans hu
  have g3 : u₃ ≤ u := le_sup_left.trans hu
  have hu := le_sup_right.trans hu
  have g4 : u₄ ≤ u := le_sup_left.trans hu
  have hu := le_sup_right.trans hu
  have g5 : u₅ ≤ u := le_sup_left.trans hu
  have hu := le_sup_right.trans hu
  have g6 : u₆ ≤ u := le_sup_left.trans hu
  have hu := le_sup_right.trans hu
  have g7 : uL ≤ u := le_sup_left.trans hu
  have g8 : Q ^ (10 / 9 : ℝ) ≤ u := le_sup_right.trans hu
  have hu4 : 4 ≤ u := hu₆.trans g6
  have hu0 : 0 < u := by linarith
  obtain ⟨hT1, hh0, hγ, hsq⟩ := host_var (by linarith) hs
  have hmono : ∀ d', min (min d₁ d₂) 1 ≤ d' → PolyScale cT B d' u T M d h l := fun d' h' =>
    ⟨hs.clock, hs.grid, ⟨hs.energy.1.trans h', hs.energy.2⟩, hs.mesh, hs.side⟩
  obtain ⟨t1, t2, t3, t4, -⟩ := H6 u T h l g6 hs.clock.1 hs.clock.2 hs.mesh.1 hs.mesh.2 hs.side.1
    hs.side.2
  have hk : 4 ≤ glueCount u B l := by exact_mod_cast hu4.trans t1
  have hnp' : np = 6 * Host.tileLen l (glueCount u B l) := hnp
  obtain ⟨n, F, cg, cH, cP, A, Aw, R⟩ := H1 u T M d h l (glueCount u B l) np g1
    (hmono d₁ ((min_le_left _ _).trans (min_le_left _ _))) rfl hnp' _ _ _ hTL
  obtain ⟨hF1, hF2, hF3⟩ := R.frame
  have hFk : StrictMono F.k := hF2.stages.1
  obtain ⟨Ψ, hΨ, hΨμ, hΨX⟩ := path_past F.g (by linarith) hγ hsq
    (hF3.trans (hFk.monotone (Nat.zero_le _))) hF2.stages.2.1 hF2.stages.2.2.2.1 hX
  have hle : mp ≤ _ := hX.le
  have hΨ' := hΨ.mono hle le_rfl
  -- the size of the maximal charge
  have hsize : chargeMax aT * T ≤ u ^ (1.9 : ℝ) := by
    have a1 : chargeMax aT * T ≤ Q * u := by
      rw [hQ, mul_assoc]
      exact mul_le_mul_of_nonneg_left hs.clock.2 (by unfold chargeMax; positivity)
    have a2 : Q ≤ u ^ (0.9 : ℝ) := by
      have := Real.rpow_le_rpow (Real.rpow_pos_of_pos hQ0 _).le g8
        (show (0 : ℝ) ≤ 0.9 by norm_num)
      rwa [← Real.rpow_mul hQ0.le, show (10 / 9 : ℝ) * 0.9 = 1 by norm_num, Real.rpow_one] at this
    calc _ ≤ u ^ (0.9 : ℝ) * u := a1.trans (mul_le_mul_of_nonneg_right a2 hu0.le)
      _ = _ := by
        nth_rewrite 2 [← Real.rpow_one u]
        rw [← Real.rpow_add hu0]; norm_num
  let A₀ : Set Ω := {ω | Ψ ω ∈ Aw ∧ ∀ a, tileCharge F A (Ψ ω) a ≤ chargeMax aT * T}
  have hpast : gridPast (F.k F.N) ≤ (inferInstance : MeasurableSpace (GridSpace (Site l) n
      fun _ => ℕ → ℝ)) := gridPast_le _
  have hBAm : ∀ a, Measurable[mp] fun ω => tileCharge F A (Ψ ω) a := fun a =>
    ((R.charge.2 a).mono hpast le_rfl).comp hΨ
  have hA₀ : MeasurableSet[mp] A₀ := by
    have h1 : A₀ = Ψ ⁻¹' Aw ∩ ⋂ a, {ω | tileCharge F A (Ψ ω) a ≤ chargeMax aT * T} := by
      ext ω; simp [A₀]
    rw [h1]
    exact (hΨ (hpast _ R.run.event.1)).inter
      (MeasurableSet.iInter fun a => measurableSet_le (hBAm a) measurable_const)
  have hprob : IsProbabilityMeasure (gridMeasure (ι := Site l) fun _ : Fin (n + 1) => seqLaw) := by
    have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
    unfold gridMeasure; infer_instance
  have hfail : μ A₀ᶜ ≤ ENNReal.ofReal (Real.exp (-((aT + 1) * T))) := by
    have b1 := charge_max hD₁ (by linarith) haT hT1 R.charge.1
      (T := T) (by
        rw [show Fintype.card (Tl (glueCount u B l)) = glueCount u B l * glueCount u B l by
          simp [Tl, Fintype.card_prod]]
        push_cast; rw [← _root_.sq]; exact t3)
    have b2 : A₀ᶜ ⊆ Ψ ⁻¹' Awᶜ ∪ Ψ ⁻¹' {ω | ∃ a, chargeMax aT * T < tileCharge F A ω a} := by
      intro ω h
      by_cases h1 : Ψ ω ∈ Aw
      · right
        by_contra h2
        exact h ⟨h1, fun a => not_lt.1 fun h3 => h2 ⟨a, h3⟩⟩
      · exact Or.inl h1
    have b3 : MeasurableSet {ω | ∃ a, chargeMax aT * T < tileCharge F A ω a} := by
      rw [show {ω | ∃ a, chargeMax aT * T < tileCharge F A ω a} =
        ⋃ a, {ω | chargeMax aT * T < tileCharge F A ω a} by ext; simp]
      exact MeasurableSet.iUnion fun a => measurableSet_lt measurable_const
        ((R.charge.2 a).mono hpast le_rfl)
    have b4 := hpast _ R.run.event.1
    refine (measure_mono b2).trans ((measure_union_le _ _).trans ?_)
    rw [← Measure.map_apply hΨ' b4.compl, ← Measure.map_apply hΨ' b3, hΨμ,
      (prob_compl_eq_zero_iff b4).2 R.run.event.2, zero_add]
    exact b1
  have hle19 : ∀ ω ∈ A₀, ∀ a, tileCharge F A (Ψ ω) a ≤ u ^ (1.9 : ℝ) := fun ω h a =>
    (h.2 a).trans hsize
  have hin := fun ω (h' : ω ∈ A₀) => H2 u T M d h l (glueCount u B l) np n g2
    (hmono d₂ ((min_le_left _ _).trans (min_le_right _ _))) rfl hnp' _ _ _ F cg cH cP A Aw R (Ψ ω)
    h'.1 (hle19 ω h')
  have hpt := fun ω (h' : ω ∈ A₀) => H3 u T M d h _ l (glueCount u B l) np n g3 (min_le_right _ _)
    hs rfl hnp' _ _ (fun a (i : {i // tl i = a}) => S i.1) F cg cH cP A Aw (hin ω h').2.choose R
    (Ψ ω) h'.1 (hle19 ω h') (hin ω h').2.choose_spec
  have hlay : ∀ ω ∈ A₀, _ := fun ω h' => H4 u _ h g4 hh0 hsq n l (glueCount u B l) np _ F hk t2 hnp'
    hF2 Cc cg cH cP R.cells A R.run.is (fun j => (R.run.cells j).1) (Ψ ω) (hin ω h').1 (hle19 ω h')
  have hrk : ∀ ω ∈ A₀, _ := fun ω h' => H5 u _ g5 n l (glueCount u B l) np _ _ F hk t2 hnp'
    hF2 A R.run.is (Ψ ω) (hin ω h').1
  obtain ⟨ω₀, hω₀⟩ : A₀.Nonempty := by
    by_contra h0
    rw [Set.not_nonempty_iff_eq_empty] at h0
    rw [h0, Set.compl_empty, measure_univ, ← ENNReal.ofReal_one] at hfail
    have := (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).1 hfail
    have h1 : Real.exp (-((aT + 1) * T)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
    linarith
  let Bl : Ω → Fin (F.N + 1) → Matrix (Site l) (Site l) ℂ := fun ω j =>
    if ω ∈ A₀ then glueLayer F A (Ψ ω) j else 0
  have hBl1 : ∀ ω ∈ A₀, Bl ω = fun j : Fin (F.N + 1) => glueLayer F A (Ψ ω) j := fun ω h' =>
    funext fun j => ite_eq_left h'
  have hBl0 : ∀ ω, ω ∉ A₀ → Bl ω = fun _ => 0 := fun ω h' => funext fun j => ite_eq_right h'
  have hBlm : ∀ j, Measurable[mp] fun ω => Bl ω j := fun j => by
    refine @host_meas_ite _ _ mp _ _ _ hA₀ _ ?_ 0
    exact (((glue_layer_measurable hFk R.run.adapted R.run.draws ∅).1 j
      (Nat.lt_succ_iff.1 j.isLt)).mono hpast le_rfl).comp hΨ
  have hLay : ∀ ω, SignedLayers h (u ^ (64 : ℝ)) (fun j : Fin (F.N + 1) => cg j) (Bl ω) := by
    intro ω
    by_cases h' : ω ∈ A₀
    · rw [hBl1 ω h']; exact hlay ω h'
    · rw [hBl0 ω h']; exact host_layers_zero (hlay ω₀ hω₀)
  -- the measurable root
  let H : Ω → Matrix (Site l) (Site l) ℂ := fun ω =>
    respHam' (Anderson2D.hopping l - residSum (Bl ω) 0) (X ω)
  have hHs : ∀ ω, RealSym (H ω) := fun ω => by
    have h1 := host_resid_sym (hLay ω) 0
    refine ⟨h1.1.add (isHermitian_diagonal_of_self_adjoint _
      (funext fun x => Complex.conj_ofReal _)), fun x z => ?_⟩
    simp only [H, respHam', Matrix.add_apply, Complex.add_im, h1.2 x z, zero_add]
    by_cases h : x = z
    · rw [h, diagonal_apply_eq, Complex.ofReal_im]
    · rw [diagonal_apply_ne _ h, Complex.zero_im]
  have hHm : Measurable[mp] H := by
    exact @host_ham_meas _ mp _ _ _ Bl hBlm X hX.meas.1
  have hβ : 0 < warmBeta u h := by unfold warmBeta; positivity
  have hge : ∀ ω (h' : ω ∈ A₀), IsPositiveRoot (H ω) (4 - d) (warmBeta u h) (hpt ω h').choose ∧
      ∀ x, ‖(hpt ω h').choose x - F.m‖ ≤ 1 / 16 := fun ω h' => by
    obtain ⟨q1, -⟩ := (hpt ω h').choose_spec
    refine ⟨?_, fun x => (q1.host.near.2.2 x).trans (min_le_right _ _)⟩
    have key : ∀ (Z : Site l → ℝ) (D : Fin (F.N + 1) → Matrix (Site l) (Site l) ℂ)
        (ν' : Site l → ℂ), Z = X ω → D = Bl ω →
        IsPositiveRoot (respHam' (Anderson2D.hopping l - residSum D 0) Z) (4 - d) (warmBeta u h)
          ν' → IsPositiveRoot (H ω) (4 - d) (warmBeta u h) ν' := by
      rintro _ _ _ rfl rfl h0
      exact h0
    have q2 := q1.host.root
    rw [host_base] at q2
    exact key _ _ _ (hΨX ω) (hBl1 ω h').symm q2
  obtain ⟨ν, hν, hνr⟩ := @patch_measurable Ω mp l _ H hHm hHs A₀ hA₀ (4 - d) (warmBeta u h) (1 / 16)
    hβ F.m (by linarith [hF2.root.1]) fun ω h' => ⟨_, hge ω h'⟩
  let W : GlueObj Ω l l := ⟨⟨u, d, h, d, h, 1, 0, id, F.N + 1, fun j => cg j,
    min e₀ (1 / 2), F.m, min e₀ (1 / 16)⟩, glueCount u B l, cg F.N, X, Bl, ν,
    fun ω => tileCharge F A (Ψ ω), A₀⟩
  have hW : ∀ ω (h' : ω ∈ A₀), W.pt X ω = W.toGluePar.point (gridX F.g (edgeVar M T) (F.k F.N)
      (Ψ ω)) (gridX F.g (edgeVar M T) (F.k F.N) (Ψ ω)) (fun j => glueLayer F A (Ψ ω) j)
      (hpt ω h').choose := fun ω h' => by
    have k1 := (hνr ω h').2 _ (hge ω h').1
    rw [k1, hΨX ω, ← hBl1 ω h']
    exact host_pt W X ω
  refine ⟨W, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨⟨hX.meas.1, hBlm, hν, hBAm⟩,
    ⟨hA₀, hfail⟩, hLay, ⟨tileMoment_map hΨ' (hΨμ ▸ R.charge.1), fun ω h' => h'.2⟩, ?_, ?_, ?_⟩, ?_⟩
  · intro ω j x z hne
    have h' : ω ∈ A₀ := by
      by_contra h0
      exact hne (by change Bl ω j x z = 0; rw [hBl0 ω h0]; rfl)
    refine ((hrk ω h') j (Nat.lt_succ_iff.1 j.isLt)).1 x z ?_
    have := hne
    change Bl ω j x z ≠ 0 at this
    rwa [hBl1 ω h'] at this
  · intro ω h' a
    have r := fun j : Fin (F.N + 1) => ((hrk ω h') j (Nat.lt_succ_iff.1 j.isLt)).2 a
    change (tileCharge F A (Ψ ω) a = 0 → ∀ j, tilePart (glueCount u B l) (Bl ω j) a = 0) ∧
      (tileCharge F A (Ψ ω) a ≤ u ^ (0.99 : ℝ) →
        ∑ j, ((tilePart (glueCount u B l) (Bl ω j) a).rank : ℝ) ≤
          u ^ (-(0.00018 : ℝ)) * tileCharge F A (Ψ ω) a)
    rw [hBl1 ω h']
    refine ⟨fun h0 j => (r j).1 h0, fun h0 => ?_⟩
    refine (Finset.sum_le_sum fun j _ => (r j).2 h0).trans ?_
    rw [← Finset.mul_sum]
    refine le_of_eq (congrArg _ ?_)
    unfold tileCharge
    exact (Finset.sum_range fun j => tcost l (glueCount u B l) (A.dv F natD (Ψ ω) j) a).symm
  · intro ω h'
    have := (hpt ω h').choose_spec.1
    rw [hW ω h']
    rw [hcP] at *
    exact this
  · intro ω h' i
    rw [hW ω h']
    exact (hpt ω h').choose_spec.2 (tl i) ⟨i, rfl⟩ (htl i)
      (((hTL.cols (tl i) ⟨i, rfl⟩).2.1).trans (HL u g7)) (hSP i).1 (hSP i).2.1

end AndersonEdge
