module

public import AndersonEdge.Glue.Orders
public import AndersonEdge.Glue.Patch
public import AndersonEdge.Glue.Space
public import AndersonEdge.Glue.ZBound

/-!
# The run on the lattice of the construction

§25.2 [sub:common-path-2] for all tiles and all their lists, and the premises of the patching of
§25.3 [sub:common-path-3] on the event of the maximal charge.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Free Anderson2D.Grid Anderson2D.Assign Anderson2D.Stage

noncomputable section

namespace AndersonEdge

/-- The ranges of the lattice of the construction, §25.2 [sub:common-path-2]: `√u ≤ T ≤ c_Tu`, one
grid of the edge family with `h⁻¹ ≤ 2u^{2B}` and `d ≤ d₀`, and `e^{4T} ≤ hL ≤ e^{6T}`. -/
structure PolyScale (cT B d₀ u T M d h : ℝ) (L : ℕ) : Prop where
  /-- The clock. -/
  clock : Real.sqrt u ≤ T ∧ T ≤ cT * u
  /-- The grid. -/
  grid : EdgeGrid u T M d h
  /-- The distance to the edge. -/
  energy : d ≤ d₀ ∧ d ≤ h ^ 2
  /-- The mesh is polynomial. -/
  mesh : u ^ (-(2 * B)) / 2 ≤ h ∧ h ≤ 1
  /-- The scaled side. -/
  side : Real.exp (4 * T) ≤ h * L ∧ h * L ≤ Real.exp (6 * T)

/-- The lists of the primary squares: for every tile `a` a finite family with the lengths, supports
and numbers of §19 [sec:primary]. -/
structure TileLists {k np : ℕ} [NeZero np] (h u cs Cs CL Cl : ℝ) {ι : Tl k → Type}
    [∀ a, Fintype (ι a)] (kk : ∀ a, ι a → ℕ) (S₀ : ∀ a i, Matrix (Site np) (Fin (kk a i)) ℝ) :
    Prop where
  /-- The lengths and the columns. -/
  cols : ∀ a i, 1 ≤ kk a i ∧ (kk a i : ℝ) ≤ CL * u * glueBase u ^ (-(0.04 : ℝ)) ∧
    PrimaryList h u cs Cs (S₀ a i)
  /-- The number of lists of each length. -/
  count : ∀ a, ∀ q : ℕ, (Nat.card {i // kk a i = q} : ℝ) ≤ Real.exp (Cl * q * Real.log u)

/-- One run of the assignment: the frame `F`, the cells, the assignment `A` with the property of
Proposition 19 [pr:warm] and all lists on the primary square of every tile, on the event `Aw`. -/
structure PolyRun {L k np n : ℕ} [NeZero L] [NeZero np] (u γ B L₀ Cc D₁ E : ℝ) (c : PrimCst)
    (Mo : ℕ) {ι : Tl k → Type} {kk : ∀ a, ι a → ℕ} (S₀ : ∀ a i, Matrix (Site np) (Fin (kk a i)) ℝ)
    (F : Fr n) (cg : ℕ → Spatial.CellGrid L) (cH : ℕ → Site L → Site L ⊕ Site np)
    (cP : ℕ → Tl k → Site np → Site L ⊕ Site np)
    (A : Asg L k np n (GridSpace (Site L) n fun _ => ℕ → ℝ) (Site L ⊕ Site np) Empty)
    (Aw : Set (GridSpace (Site L) n fun _ => ℕ → ℝ)) : Prop where
  /-- The frame is the one of Proposition 19 [pr:warm] at the energy `E`, with `a_ρ = 19`. -/
  frame : F = glueFr E γ (glueBase u) 19 F.m F.g F.N F.k ∧ GlueFrame u γ L₀ F ∧ 1 ≤ F.k 0
  /-- The free root at the side of a primary square. -/
  base : BasePt 10000 (gluePow B) u γ (glueBase u) np E F.m ∧ ‖F.m‖ ≤ u
  /-- The cells. -/
  cells : GlueCells L k np Cc F.N (fun j => Real.sqrt (u / (F.bet j * F.m.im))) cg cH cP
  /-- The assignment. -/
  run : GlueRun F (fun a _ h j => EdgeGeom Cc u γ F _ h j → PrimLines u γ F c Mo (S₀ a) _ h j)
    (fun _ => seqLaw) cH cP A Aw
  /-- (25.2) [eq:G96], and the charges are functions of the past. -/
  charge : TileMoment (gridMeasure (ι := Site L) fun _ : Fin (n + 1) => seqLaw) (tileCharge F A)
    D₁ u ∧ ∀ a, Measurable[gridPast (F.k F.N)] fun ω => tileCharge F A ω a

/-- A list in the units of the mesh `√(u/M)`. -/
private theorem poly_list_mesh {np q : ℕ} [NeZero np] {h ρ u cs Cs : ℝ} (hρ : 1 / 2 ≤ ρ ∧ ρ ≤ 1)
    (hh : 0 ≤ h) (hcs : 0 ≤ cs) (hCs : 0 ≤ Cs) {S : Matrix (Site np) (Fin q) ℝ}
    (hS : PrimaryList h u cs Cs S) :
    PrimaryList (ρ * h) u (cs / 2) Cs S := by
  obtain ⟨h1, h2, z, h3, h4⟩ := hS
  refine ⟨h1, h2, z, fun x j hx => ?_, fun i j => ⟨?_, ?_⟩⟩
  · have a1 := h3 x j hx
    have a2 : 0 ≤ h * (torusDist x (z j) : ℝ) := mul_nonneg hh (Nat.cast_nonneg _)
    rw [mul_assoc]
    nlinarith
  · have a1 := (h4 i j).1
    have a2 : 0 ≤ h * (torusDist (z i) (z j) : ℝ) := mul_nonneg hh (Nat.cast_nonneg _)
    have a3 : 0 ≤ cs * |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| := mul_nonneg hcs (abs_nonneg _)
    rw [mul_assoc]
    nlinarith
  · have a2 : 0 ≤ h * (torusDist (z i) (z j) : ℝ) := mul_nonneg hh (Nat.cast_nonneg _)
    rw [mul_assoc]
    exact (mul_le_of_le_one_left a2 hρ.2).trans (h4 i j).2

/-- `e^{−T} ≤ 1/2` for `T ≥ 1`. -/
private theorem poly_exp_half {T : ℝ} (hT : 1 ≤ T) : Real.exp (-T) ≤ 1 / 2 := by
  have a1 : Real.exp (-T) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
  have a2 := Real.exp_one_gt_d9
  rw [Real.exp_neg 1] at a1
  refine a1.trans ?_
  rw [inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

/-- `h² = uγ` on a grid of the edge family. -/
private theorem poly_mesh_sq {u T M d h : ℝ} (hu : 1 ≤ u) (hγ : 0 < edgeVar M T)
    (hg : EdgeGrid u T M d h) :
    h ^ 2 = u * edgeVar M T := by
  have h0 : 0 < u * edgeVar M T := mul_pos (by linarith) hγ
  rw [hg.mesh, ← Real.exp_natCast_mul]
  unfold edgeLog
  rw [show ((2 : ℕ) : ℝ) * -(-Real.log (u * edgeVar M T) / 2) = Real.log (u * edgeVar M T) by
    push_cast; ring]
  exact Real.exp_log h0

/-- The numbers of a grid: `0 < γ ≤ 1`, `h² = uγ` and `√(u/M) = ρh` with `1/2 ≤ ρ ≤ 1`. -/
private theorem poly_var_facts {u T M d h : ℝ} (hu : 1 ≤ u) (hT : 1 ≤ T)
    (hg : EdgeGrid u T M d h) (h1 : h ≤ 1) (hh : 0 < h) :
    0 < edgeVar M T ∧ edgeVar M T ≤ 1 ∧ h ^ 2 = u * edgeVar M T ∧
      ∃ ρ : ℝ, (1 / 2 ≤ ρ ∧ ρ ≤ 1) ∧ Real.sqrt (u / M) = ρ * h := by
  have hM : 0 < M := by linarith [hg.one_le]
  have e1 := poly_exp_half hT
  have e0 := Real.exp_pos (-T)
  have hq : 0 < 1 - Real.exp (-T) := by linarith
  have hγ : 0 < edgeVar M T := by unfold edgeVar; positivity
  have h2 := poly_mesh_sq hu hγ hg
  refine ⟨hγ, ?_, h2, Real.sqrt (1 - Real.exp (-T)), ⟨?_, ?_⟩, ?_⟩
  · have : u * edgeVar M T ≤ 1 := by rw [← h2]; nlinarith
    nlinarith
  · rw [Real.le_sqrt (by norm_num) hq.le]; linarith
  · exact Real.sqrt_le_iff.2 ⟨zero_le_one, by linarith⟩
  · rw [← Real.sqrt_sq hh.le, h2, ← Real.sqrt_mul hq.le]
    refine congrArg Real.sqrt ?_
    unfold edgeVar
    field_simp

/-- `𝔟^{−ϑ}` is small for large `u`. -/
private theorem poly_small_base {ϑ ε : ℝ} (hϑ : 0 < ϑ) (hε : 0 < ε) :
    ∃ u₀ : ℝ, ∀ u : ℝ, u₀ ≤ u → glueBase u ^ (-ϑ) ≤ ε := by
  have h1 : Filter.Tendsto (fun u : ℝ => u ^ (-(ϑ / 10000))) Filter.atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by positivity)
  obtain ⟨u₀, h⟩ := Filter.eventually_atTop.1
    ((h1.eventually_lt_const hε).and (Filter.eventually_ge_atTop 1))
  refine ⟨u₀, fun u hu => ?_⟩
  obtain ⟨a1, a2⟩ := h u hu
  refine le_trans (le_of_eq ?_) a1.le
  unfold glueBase
  rw [← Real.rpow_mul (by linarith)]
  congr 1; ring

/-- The scales `β_jY` are positive. -/
private theorem poly_scale_pos {n : ℕ} {F : Fr n} {u γ L₀ : ℝ} (hF : GlueFrame u γ L₀ F)
    (j : ℕ) : 0 < F.bet j * F.m.im := by
  have h1 : 0 < F.m.im := by linarith [hF.root.1]
  have h2 := hF.var.1
  unfold Fr.bet remVar
  rw [hF.var.2.2, one_div, inv_inv]
  positivity

/-- The lengths `ℓ_j = √(u/(β_jY))` of the cells are between `100` and the side of a tile, §25.2
[sub:common-path-2]. -/
private theorem poly_lengths {u h B γ β Y t : ℝ} (hu : 5000 ≤ u) (hB : 1 ≤ B)
    (hm : u ^ (-(2 * B)) / 2 ≤ h) (hsq : h ^ 2 = u * γ) (hγ1 : γ ≤ 1)
    (hY : 1 / 8 ≤ Y ∧ Y ≤ 1 / 2) (b1 : 0 < β) (b2 : β ≤ Y ^ 2 * γ)
    (b3 : Y ^ 2 * γ * u ^ (-(60 : ℝ)) ≤ β) (t4 : u ^ gluePow B ≤ t) :
    100 ≤ Real.sqrt (u / (β * Y)) ∧ Real.sqrt (u / (β * Y)) ≤ t := by
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hYp : 0 < Y := by linarith [hY.1]
  have hd : 0 < β * Y := mul_pos b1 hYp
  constructor
  · refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ hd]
    have c1 : β ≤ 1 / 4 := b2.trans (by nlinarith [hY.2])
    nlinarith [hY.2]
  · refine le_trans ?_ t4
    have q0 := Real.rpow_pos_of_pos hu0 (-(60 : ℝ))
    have e1 : u ^ (-(4 * B)) / 4 ≤ h ^ 2 := by
      have a1 := hm
      have a2 := Real.rpow_pos_of_pos hu0 (-(2 * B))
      have a3 : u ^ (-(4 * B)) = (u ^ (-(2 * B))) ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]; congr 1; push_cast; ring
      rw [a3]
      have a4 := pow_le_pow_left₀ (by positivity) a1 2
      refine le_trans (le_of_eq ?_) a4
      ring
    have e2 : u ^ (-(4 * B + 61)) / 2048 ≤ β * Y := by
      have a1 : u ^ (-(4 * B)) / 4 * u⁻¹ ≤ γ := by
        rw [hsq] at e1
        rw [← div_eq_mul_inv, div_le_iff₀ hu0]; linarith
      have a2 : u ^ (-(4 * B + 61)) = u ^ (-(4 * B)) * u⁻¹ * u ^ (-(60 : ℝ)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hu0, ← Real.rpow_add hu0]; congr 1; ring
      have a3 : (1 / 64 : ℝ) ≤ Y ^ 2 := by nlinarith [hY.1]
      have a4 : 0 < u ^ (-(4 * B)) := Real.rpow_pos_of_pos hu0 _
      have a5 : 1 / 64 * (u ^ (-(4 * B)) / 4 * u⁻¹) ≤ Y ^ 2 * γ :=
        mul_le_mul a3 a1 (by positivity) (by positivity)
      have a6 := (mul_le_mul_of_nonneg_right a5 q0.le).trans b3
      have a7 := mul_le_mul a6 hY.1 (by norm_num) b1.le
      rw [a2]
      refine le_trans (le_of_eq ?_) a7
      ring
    have e3 : u / (β * Y) ≤ (u ^ gluePow B) ^ 2 := by
      rw [div_le_iff₀ hd]
      have a1 : (u ^ gluePow B) ^ 2 * (u ^ (-(4 * B + 61)) / 2048) ≤
        (u ^ gluePow B) ^ 2 * (β * Y) := mul_le_mul_of_nonneg_left e2 (sq_nonneg _)
      refine le_trans ?_ a1
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le, ← mul_div_assoc, ← Real.rpow_add hu0,
        le_div_iff₀ (by norm_num)]
      have a2 : u ^ (2 : ℝ) ≤ u ^ (gluePow B * ((2 : ℕ) : ℝ) + -(4 * B + 61)) :=
        Real.rpow_le_rpow_of_exponent_le hu1 (by unfold gluePow; push_cast; linarith)
      rw [Real.rpow_two] at a2
      nlinarith
    exact Real.sqrt_le_iff.2 ⟨(Real.rpow_pos_of_pos hu0 _).le, e3⟩

/-- `K(2 + log u) + 1 < u` for large `u`. -/
private theorem poly_log (K : ℝ) (hK : 0 < K) :
    ∃ u₀ : ℝ, ∀ u : ℝ, u₀ ≤ u → K * (2 + Real.log u) + 1 < u := by
  have h1 : Filter.Tendsto (fun u : ℝ => Real.log u / u) Filter.atTop (nhds 0) := by
    have := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    exact this
  have h2 := (h1.eventually_lt_const (show (0 : ℝ) < 1 / (4 * K) by positivity)).and
    (Filter.eventually_gt_atTop (4 * (2 * K + 1)))
  obtain ⟨u₇, h7⟩ := Filter.eventually_atTop.1 h2
  refine ⟨u₇, fun u hu => ?_⟩
  obtain ⟨a1, a2⟩ := h7 u hu
  have a3 : 0 < u := by linarith
  rw [div_lt_div_iff₀ a3 (by positivity)] at a1
  nlinarith

/-- The cost of a stage is one of the nonnegative summands of the charge. -/
private theorem poly_cost_le {L k np n : ℕ} [NeZero L] [NeZero np] {Ωs : Fin (n + 1) → Type}
    [∀ i, MeasurableSpace (Ωs i)] {κ : Type} (F : Fr n)
    (A : Asg L k np n (GridSpace (Site L) n Ωs) κ Empty) (ω : GridSpace (Site L) n Ωs) {j : ℕ}
    (hj : j ≤ F.N) (a : Tl k) : tcost L k (A.dv F natD ω j) a ≤ tileCharge F A ω a := by
  refine Finset.single_le_sum (f := fun j => tcost L k (A.dv F natD ω j) a) (fun j _ => ?_)
    (Finset.mem_range.2 (by omega))
  unfold tcost
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The primed grid carries the seeds of the assignment, §25.2 [sub:common-path-2]. -/
theorem seed_rich {n : ℕ} (F : Fr n) (hk : StrictMono F.k) (hN : F.k F.N ≤ n) :
    SeedRich F (fun _ : Fin (n + 1) => ℕ → ℝ) (fun _ => seqLaw) := by
  intro j hj
  have h : F.k j < n + 1 := Nat.lt_succ_of_le ((hk.monotone hj).trans hN)
  exact ⟨h, id, measurable_id, Measure.map_id⟩

/-- §25.2 [sub:common-path-2]: from Proposition 19 [pr:warm] with all lists, a run exists for every
lattice, every power `D₁` and every deterministic family of lists. The constants of the bounds come
before `D₁` and the lists, and those of the orders at most `M₀` before `M_o`. -/
theorem poly_run (hE : EdgeListsStmt) (cT B : ℝ) (hcT : 0 < cT) (hB : 1 ≤ B) :
    ∃ d₀ CP Cc : ℝ, 0 < d₀ ∧ 0 < CP ∧ ∀ M₀ : ℕ, ∃ Cm₀ Cv₀ : ℕ → ℝ,
    ∀ Mo : ℕ, M₀ ≤ Mo → ∃ Cm Cv : ℕ → ℝ, (∀ j ≤ M₀, Cm j = Cm₀ j ∧ Cv j = Cv₀ j) ∧
    ∀ D₁ cs Cs CL Cl : ℝ, 0 < D₁ →
    0 < cs → 0 < Cs → 0 < CL → 0 ≤ Cl → ∃ (L₀ : ℝ) (c : PrimCst) (u₀ : ℝ), 1 ≤ L₀ ∧ c.Ok ∧
    c.CP = CP ∧ c.Cm = Cm ∧ c.Cv = Cv ∧ ∀ (u T M d h : ℝ) (L k np : ℕ) [NeZero L] [NeZero np],
    u₀ ≤ u → PolyScale cT B d₀ u T M d h L → k = glueCount u B L → np = 6 * Host.tileLen L k →
    ∀ (ι : Tl k → Type) [∀ a, Fintype (ι a)] (kk : ∀ a, ι a → ℕ)
      (S₀ : ∀ a i, Matrix (Site np) (Fin (kk a i)) ℝ), TileLists h u cs Cs CL Cl kk S₀ →
      ∃ (n : ℕ) (F : Fr n) (cg : ℕ → Spatial.CellGrid L) (cH : ℕ → Site L → Site L ⊕ Site np)
        (cP : ℕ → Tl k → Site np → Site L ⊕ Site np)
        (A : Asg L k np n (GridSpace (Site L) n fun _ => ℕ → ℝ) (Site L ⊕ Site np) Empty)
        (Aw : Set (GridSpace (Site L) n fun _ => ℕ → ℝ)),
        PolyRun u (edgeVar M T) B L₀ Cc D₁ (4 - d) c Mo S₀ F cg cH cP A Aw := by
  have hB0 : 0 < B := by linarith
  obtain ⟨Cc, -, HC⟩ := glueCells_exist
  obtain ⟨d₁, Bs, CP, hd₁, H1⟩ := prim_geomRun_orders hE B Cc hB0
  obtain ⟨d₂, C, hd₂, hC, H2⟩ := glue_primary cT B hcT hB0
  have hCP : 0 < CP := by
    obtain ⟨_, _, H⟩ := H1 0
    obtain ⟨Cx, Cm, Cv, -, H⟩ := H 0 le_rfl
    obtain ⟨L, hL, H⟩ := H 1 1 1 1 0 one_pos one_pos one_pos one_pos le_rfl
    obtain ⟨c, _, _, hc, ⟨-, h2, -⟩, -⟩ := H L le_rfl
    exact h2 ▸ hc.first.2.1
  refine ⟨min d₁ d₂, CP, Cc, lt_min hd₁ hd₂, hCP, fun M₀ => ?_⟩
  obtain ⟨Cm₀, Cv₀, H1⟩ := H1 M₀
  refine ⟨Cm₀, Cv₀, fun Mo hMo => ?_⟩
  obtain ⟨Cx, Cm, Cv, hag, H1⟩ := H1 Mo hMo
  refine ⟨Cm, Cv, hag, fun D₁ cs Cs CL Cl hD₁ hcs hCs hCL hCl => ?_⟩
  obtain ⟨L₀, hL₀, H1⟩ := H1 D₁ (cs / 2) Cs CL Cl hD₁ (by linarith) hCs hCL hCl
  obtain ⟨c, Ag, u₁, hc, ⟨-, hcP, -, hcm, hcv⟩, H1⟩ := H1 L₀ le_rfl
  obtain ⟨u₂, H2⟩ := H2 (min d₁ d₂) (lt_min hd₁ hd₂) (min_le_right _ _)
  obtain ⟨u₃, -, H3⟩ := stageGrid_exists L₀ hL₀
  obtain ⟨u₄, -, H4⟩ := frame_ok L₀ hL₀
  obtain ⟨u₅, -, H5⟩ := glue_rejection D₁ hD₁
  obtain ⟨u₆, hu₆, H6⟩ := glue_tiles cT B hcT hB0
  obtain ⟨u₇, H7⟩ := poly_log (12200 + C) (by positivity)
  refine ⟨L₀, c, u₁ ⊔ (u₂ ⊔ (u₃ ⊔ (u₄ ⊔ (u₅ ⊔ (u₆ ⊔ (u₇ ⊔ 5000)))))), hL₀, hc, hcP, hcm, hcv, ?_⟩
  intro u T M d h L k np _ _ hu hs hkdef hnp ι _ kk S₀ hTL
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
  have g8 : 5000 ≤ u := le_sup_right.trans hu
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hT1 : 1 ≤ T := le_trans (by rw [Real.one_le_sqrt]; exact hu1) hs.clock.1
  have hh0 : 0 < h := lt_of_lt_of_le (by positivity) hs.mesh.1
  obtain ⟨hγ, hγ1, hsq, ρ, hρ, hρh⟩ := poly_var_facts hu1 hT1 hs.grid hs.mesh.2 hh0
  obtain ⟨t1, t2, t3, t4, -⟩ := H6 u T h L g6 hs.clock.1 hs.clock.2 hs.mesh.1 hs.mesh.2 hs.side.1
    hs.side.2
  rw [← hkdef] at t1 t2 t3 t4
  have hk : 4 ≤ k := by exact_mod_cast (show (4 : ℝ) ≤ u by linarith).trans t1
  have hside : np = glueSide u B L := by rw [hnp, hkdef]; rfl
  subst hside
  obtain ⟨p1, -, m, p2, p3, p4, p5⟩ := H2 u T M d h L g2 hs.clock.1 hs.clock.2 hs.grid hs.energy.1
    hs.mesh.1 hs.mesh.2 hs.side.1 hs.side.2
  have hnp1 : 1 < ((glueSide u B L : ℕ) : ℝ) ^ 2 := by
    have h1 : 0 < Host.tileLen L k := by
      exact_mod_cast (Real.rpow_pos_of_pos hu0 (gluePow B)).trans_le t4
    have h2 : 2 ≤ glueSide u B L := by omega
    have h3 : (2 : ℝ) ≤ (glueSide u B L : ℕ) := by exact_mod_cast h2
    nlinarith
  obtain ⟨n, g, N, kn, hAg, hdiv, hk0⟩ := H3 u g3 _ Ag hnp1
  obtain ⟨F, hFe⟩ : ∃ F, F = glueFr (4 - d) (edgeVar M T) (glueBase u) 19 m g N kn := ⟨_, rfl⟩
  have hF : GlueFrame u (edgeVar M T) L₀ F := by
    rw [hFe]
    exact ⟨⟨hγ, hγ1, rfl⟩, rfl, ⟨p3, p4⟩, hdiv⟩
  obtain ⟨hOk, hNs, hbet⟩ := H4 u _ n F g4 hF
  have hFk : StrictMono F.k := hF.stages.1
  have hY : 1 / 8 ≤ F.m.im ∧ F.m.im ≤ 1 / 2 := hF.root
  have hYp : 0 < F.m.im := by linarith [hY.1]
  -- the lengths of the cells
  have hell : ∀ j ≤ F.N, 100 ≤ Real.sqrt (u / (F.bet j * F.m.im)) ∧
      Real.sqrt (u / (F.bet j * F.m.im)) ≤ Host.tileLen L k := fun j hj => by
    obtain ⟨-, -, b1, b2, b3⟩ := hbet j hj
    exact poly_lengths g8 hB hs.mesh.1 hsq hγ1 hY b1 b2 b3 t4
  obtain ⟨cg, cH, cP, hcells⟩ := HC L k (glueSide u B L) hk t2 hnp F.N
    (fun j => Real.sqrt (u / (F.bet j * F.m.im))) hell
  have hgood : ∀ j ≤ F.N, ∀ (a : Tl k) (dd : RespData (glueSide u B L)),
      dd.h = F.bet j * F.m.im / u → CellGeom dd (cP j a) Cc := fun j hj a dd hdd => by
    refine hcells.prim j hj a dd ?_
    have b1 := (hbet j hj).2.2.1
    rw [Real.sq_sqrt (by positivity), hdd, inv_div]
  have hrun : ∀ a : Tl k, GeomRun (glueSide u B L) Cc u (edgeVar M T)
      (Real.exp (-glueRej D₁ u) / 2) F (PrimLines u (edgeVar M T) F c Mo (S₀ a)) := fun a => by
    have := H1 u M T d g1 (by
      obtain ⟨q1, q2, q3, q4⟩ := p1
      exact ⟨q1, q2, q3.trans (min_le_left _ _), q4⟩) (glueSide u B L) m p2 (ι a) (kk a)
      (S₀ a) (fun i => ⟨(hTL.cols a i).1, (hTL.cols a i).2.1, by
        rw [hρh]; exact poly_list_mesh hρ hh0.le hcs.le hCs.le (hTL.cols a i).2.2⟩) (hTL.count a)
        n g N kn hAg (hFe ▸ hF)
    rwa [← hFe] at this
  have hHr := H5 u g5
  have hF08 : F.OK (1 / 8) := hOk
  have hS : SeedRich F (fun _ : Fin (n + 1) => ℕ → ℝ) (fun _ => seqLaw) :=
    seed_rich F hFk hF.stages.2.1
  have a₁ : Tl k := (⟨0, by omega⟩, ⟨0, by omega⟩)
  obtain ⟨A, Aw, hrunA, e, hpos⟩ := glue_run hk t2 hnp F hF08 (fun _ => seqLaw) hS cH cP
    hcells.cells
    (fun a _ hh j => EdgeGeom Cc u (edgeVar M T) F _ hh j →
      PrimLines u (edgeVar M T) F c Mo (S₀ a) _ hh j)
    (fun a => geom_past hFk (primLines_path _ _ F hFk c Mo (S₀ a))) (glueRej D₁ u) hHr.2.1
    (fun a Cc' => geomRun_local hu0 (by positivity) hF08 ⟨hγ, hF.var.2.2⟩
      (fun j hj => ⟨_, cP j a₁, hgood j hj a₁⟩) (primLines_path _ _ F hFk c Mo (S₀ a)) (hrun a) Cc')
    (by
      have a1 := H7 u g7
      have a2 : 0 ≤ Real.log u := Real.log_nonneg hu1
      have a3 : (200 * ((F.N : ℝ) + 1)) < k := by nlinarith
      exact_mod_cast a3)
  refine ⟨n, F, cg, cH, cP, A, Aw, ⟨?_, hF, ?_⟩, ⟨?_, ?_⟩, hcells, hrunA, ?_⟩
  · rw [hFe]; rfl
  · rw [hFe]; exact hk0
  · rw [hFe]; exact p2
  · have e1 : F.m = m := by rw [hFe]; rfl
    rw [e1]
    have a1 := H7 u g7
    have a2 : 0 ≤ Real.log u := Real.log_nonneg hu1
    have a3 := Complex.norm_le_abs_re_add_abs_im m
    rw [abs_of_pos (show 0 < m.im by linarith)] at a3
    nlinarith
  · exact glue_charge (fun _ => seqLaw) hrunA.draws hFk (hHr.2.2.2 (F.N + 1) (by
      push_cast; exact hNs)) e hpos

/-- One mask of one run read at the point `ω`: the frame, the free root, the cells, the rule of the
mask with at most `2⁹` states for each square, Proposition 19 [pr:warm] with all lists on the square
of every tile, and the size of the costs of the unmarked tiles. §25 has the empty mask. -/
structure PolyAt {L k np n : ℕ} [NeZero L] [NeZero np] (u γ B L₀ Cc E : ℝ) (c : PrimCst) (Mo : ℕ)
    {ι : Tl k → Type} {kk : ∀ a, ι a → ℕ} (S₀ : ∀ a i, Matrix (Site np) (Fin (kk a i)) ℝ)
    (F : Fr n) (cg : ℕ → Spatial.CellGrid L) (cH : ℕ → Site L → Site L ⊕ Site np)
    (cP : ℕ → Tl k → Site np → Site L ⊕ Site np)
    (A : Asg L k np n (GridSpace (Site L) n fun _ => ℕ → ℝ) (Site L ⊕ Site np) Empty)
    (mk : Finset (Tl k)) {σ : Type} [Fintype σ] (hs : Tl k → σ → Hist np n (Site L ⊕ Site np))
    (ω : GridSpace (Site L) n fun _ => ℕ → ℝ) : Prop where
  /-- The frame is the one of Proposition 19 [pr:warm] at the energy `E`, with `a_ρ = 19`. -/
  frame : F = glueFr E γ (glueBase u) 19 F.m F.g F.N F.k ∧ GlueFrame u γ L₀ F ∧ 1 ≤ F.k 0
  /-- The free root at the side of a primary square. -/
  base : BasePt 10000 (gluePow B) u γ (glueBase u) np E F.m ∧ ‖F.m‖ ≤ u
  /-- The cells. -/
  cells : GlueCells L k np Cc F.N (fun j => Real.sqrt (u / (F.bet j * F.m.im))) cg cH cP ∧
    ∀ j, A.c.cell j = cH j ∧ ∀ a, (A.cp a).cell j = cP j a
  /-- The rule of the mask. -/
  rule : MaskRule F A mk hs ω
  /-- The states of the squares. -/
  states : 1 ≤ Fintype.card σ ∧ Fintype.card σ ≤ 2 ^ 9 ∧ StatesOk u γ u c.CP c.C₁ F hs
  /-- The bounds on the square of every tile. -/
  lines : ∀ a, PrimLines u γ F c Mo (S₀ a) _ (A.hp ω a) F.N
  /-- The costs of the unmarked tiles. -/
  cost : ∀ j ≤ F.N, ∀ a ∉ mk, tcost L k (A.dv F natD ω j) a ≤ u ^ (1.9 : ℝ)

/-- The run of §25.2 [sub:common-path-2] gives the empty mask on the event of a completed assignment
with all charges at most `u^{1.9}`, which contains the bound `C_aT`. -/
theorem polyRun_at (L₀ Cc D₁ B : ℝ) (Mo : ℕ) (c : PrimCst) (hL : 1 ≤ L₀) (hc : c.Ok) : ∃ u₀ : ℝ,
    1 ≤ u₀ ∧ ∀ (u γ E h : ℝ) (L k np n : ℕ) [NeZero L] [NeZero np], u₀ ≤ u → 0 < h →
    h ^ 2 = u * γ → ∀ (ι : Tl k → Type) (kk : ∀ a, ι a → ℕ)
      (S₀ : ∀ a i, Matrix (Site np) (Fin (kk a i)) ℝ) (F : Fr n) (cg : ℕ → Spatial.CellGrid L)
      (cH : ℕ → Site L → Site L ⊕ Site np) (cP : ℕ → Tl k → Site np → Site L ⊕ Site np)
      (A : Asg L k np n (GridSpace (Site L) n fun _ => ℕ → ℝ) (Site L ⊕ Site np) Empty)
      (Aw : Set (GridSpace (Site L) n fun _ => ℕ → ℝ)),
    PolyRun u γ B L₀ Cc D₁ E c Mo S₀ F cg cH cP A Aw → ∀ ω ∈ Aw,
    (∀ a, tileCharge F A ω a ≤ u ^ (1.9 : ℝ)) → CopiesOk u γ c.CP c.C₁ F A ω ∧
      PolyAt u γ B L₀ Cc E c Mo S₀ F cg cH cP A ∅ (fun a (_ : Unit) => A.hp ω a) ω := by
  obtain ⟨u₃, H3⟩ := prim_copies c hc Mo L₀ hL
  obtain ⟨u₈, -, H8⟩ := frame_length L₀ hL
  refine ⟨u₃ ⊔ (u₈ ⊔ 1), le_sup_of_le_right le_sup_right, ?_⟩
  intro u γ E h L k np n _ _ hu hh0 hsq ι kk S₀ F cg cH cP A Aw R ω hω hch
  have g3 : u₃ ≤ u := le_sup_left.trans hu
  have hu := le_sup_right.trans hu
  have g8 : u₈ ≤ u := le_sup_left.trans hu
  have hu0 : 0 < u := by linarith [(le_sup_right (a := u₈) (b := (1 : ℝ))).trans hu]
  have hF := R.frame.2.1
  have hgeo : ∀ a, EdgeGeom Cc u γ F _ (A.hp ω a) F.N := fun a j hj => by
    have e1 : (A.hp ω a).c.cell j = cP j a := (R.run.cells j).2 a
    rw [e1]
    refine R.cells.prim j hj a _ ?_
    have b1 := (H8 u _ h n F g8 hF hh0 hsq _ _ (A.hp ω a) j hj).1
    have b2 : 0 < u / (F.bet j * F.m.im) := by
      have := poly_scale_pos hF j
      positivity
    rw [b1, Real.sq_sqrt b2.le, inv_div]
  have hPL : ∀ a, PrimLines u γ F c Mo (S₀ a) _ (A.hp ω a) F.N := fun a =>
    R.run.pass ω hω a (hgeo a)
  have hCo : CopiesOk u γ c.CP c.C₁ F A ω := fun a j hj =>
    H3 u _ n F g3 hF _ _ _ (S₀ a) _ (A.hp ω a) (hPL a) j hj
  exact ⟨hCo, R.frame, R.base, ⟨R.cells, R.run.cells⟩, maskRule_empty R.run.is ω,
    ⟨by simp, by simp, fun a _ => hCo a⟩, hPL,
    fun j hj a _ => (poly_cost_le F A ω hj a).trans (hch a)⟩

/-- §25.3 [sub:common-path-3] before the patching, for one mask at one point: the host matrix and
the primary matrices meet the premises of the patching with `Z = u^{4B+200}`. -/
theorem poly_in (cT B : ℝ) (hcT : 0 < cT) (hB : 1 ≤ B) : ∃ d₀ am ap : ℝ, 0 < d₀ ∧ 0 < am ∧
    am ≤ ap ∧ ∀ (Mo : ℕ) (L₀ Cc : ℝ) (c : PrimCst), 1 ≤ L₀ → c.Ok → ∃ u₀ : ℝ, 1 ≤ u₀ ∧
    ∀ (u T M d h : ℝ) (L k np n : ℕ) [NeZero L] [NeZero np], u₀ ≤ u →
    PolyScale cT B d₀ u T M d h L → k = glueCount u B L → np = 6 * Host.tileLen L k →
    ∀ (ι : Tl k → Type) (kk : ∀ a, ι a → ℕ) (S₀ : ∀ a i, Matrix (Site np) (Fin (kk a i)) ℝ)
      (F : Fr n) (cg : ℕ → Spatial.CellGrid L) (cH : ℕ → Site L → Site L ⊕ Site np)
      (cP : ℕ → Tl k → Site np → Site L ⊕ Site np)
      (A : Asg L k np n (GridSpace (Site L) n fun _ => ℕ → ℝ) (Site L ⊕ Site np) Empty)
      (mk : Finset (Tl k)) (σ : Type) [Fintype σ] (hs : Tl k → σ → Hist np n (Site L ⊕ Site np))
      (ω : GridSpace (Site L) n fun _ => ℕ → ℝ),
    PolyAt u (edgeVar M T) B L₀ Cc (4 - d) c Mo S₀ F cg cH cP A mk hs ω →
      ∃ νp : Tl k → Site np → ℂ, HostIn L k np (glueM u B ^ 100) (u / F.m.im) (F.bet F.N)
        (F.m / (F.m.im : ℂ)) (glueBase u) c Mo am ap S₀ (A.host F.m.im F ω)
        (fun a => A.prim F.m.im F ω a) νp := by
  have hB0 : 0 < B := by linarith
  obtain ⟨d₁, am, ap, hd₁, ham, hap, H1⟩ := prim_end B hB0
  obtain ⟨d₂, C, hd₂, hC, H2⟩ := glue_primary cT B hcT hB0
  refine ⟨min (min d₁ d₂) 4, am, ap, lt_min (lt_min hd₁ hd₂) (by norm_num), ham, hap, ?_⟩
  intro Mo L₀ Cc c hL₀ hc
  obtain ⟨u₁, H1⟩ := H1 c Mo L₀ hc hL₀
  obtain ⟨u₂, H2⟩ := H2 (min (min d₁ d₂) 4) (lt_min (lt_min hd₁ hd₂) (by norm_num))
    ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨u₄, -, H4⟩ := prim_z B L₀ c.CP c.C₁ Cc (2 ^ 9) hB0 hL₀ hc.first.2.1 hc.last.2.1
  obtain ⟨u₅, -, H5⟩ := scale_z B L₀ hB0 hL₀
  obtain ⟨u₆, hu₆, H6⟩ := glue_tiles cT B hcT hB0
  obtain ⟨u₇, H7⟩ := poly_small_base hc.last.1 (show (0 : ℝ) < 1 / 16 by norm_num)
  refine ⟨u₁ ⊔ (u₂ ⊔ (u₄ ⊔ (u₅ ⊔ (u₆ ⊔ (u₇ ⊔ 4))))), ?_, ?_⟩
  · refine le_trans (by norm_num : (1 : ℝ) ≤ 4) ?_
    exact le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right
      (le_sup_of_le_right le_sup_right))))
  intro u T M d h L k np n _ _ hu hs hkdef hnp ι kk S₀ F cg cH cP A mk σ _ hs' ω R
  have g1 : u₁ ≤ u := le_sup_left.trans hu
  have hu := le_sup_right.trans hu
  have g2 : u₂ ≤ u := le_sup_left.trans hu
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
  have hT1 : 1 ≤ T := le_trans (by rw [Real.one_le_sqrt]; exact hu1) hs.clock.1
  have hh0 : 0 < h := lt_of_lt_of_le (by positivity) hs.mesh.1
  obtain ⟨hγ, hγ1, hsq, -⟩ := poly_var_facts hu1 hT1 hs.grid hs.mesh.2 hh0
  obtain ⟨t1, t2, t3, t4, -⟩ := H6 u T h L g6 hs.clock.1 hs.clock.2 hs.mesh.1 hs.mesh.2 hs.side.1
    hs.side.2
  rw [← hkdef] at t1 t2 t3 t4
  have hk : 4 ≤ k := by exact_mod_cast hu4.trans t1
  have hside : np = glueSide u B L := by rw [hnp, hkdef]; rfl
  subst hside
  obtain ⟨p1, -, -⟩ := H2 u T M d h L g2 hs.clock.1 hs.clock.2 hs.grid hs.energy.1
    hs.mesh.1 hs.mesh.2 hs.side.1 hs.side.2
  obtain ⟨hF1, hF, hk0⟩ := R.frame
  have hY : 1 / 8 ≤ F.m.im ∧ F.m.im ≤ 1 / 2 := hF.root
  have hYp : 0 < F.m.im := by linarith [hY.1]
  have hPL := R.lines
  have hPE : ∀ a, ∃ ν : Site (glueSide u B L) → ℂ, PrimEnd (u / F.m.im) (F.bet F.N)
      (F.m / (F.m.im : ℂ)) (glueBase u) c Mo am ap (S₀ a) (A.prim F.m.im F ω a) ν := fun a => by
    have := H1 u M T d g1 (by
      obtain ⟨q1, q2, q3, q4⟩ := p1
      exact ⟨q1, q2, q3.trans ((min_le_left _ _).trans (min_le_left _ _)), q4⟩) (glueSide u B L)
      F.m R.base.1 n F.g F.N F.k (hF1 ▸ hF) (ι a) (kk a) (S₀ a) _ (A.hp ω a) (hF1 ▸ hPL a)
    rw [← hF1] at this
    exact this
  choose νp hνp using hPE
  have hd4 : d ≤ 4 := hs.energy.1.trans (min_le_right _ _)
  have hE : F.E = 4 - d := by rw [hF1]; rfl
  have hPZ := fun a => H4 u _ h g4 hh0 hsq hs.mesh.1 n L k (glueSide u B L) _ σ F R.states.1
    R.states.2.1 hk t2 hnp hF
    (by rw [hE]; linarith) (by rw [hE]; linarith [hs.grid.nonneg]) cg cH cP R.cells.1 A mk hs' ω
    R.rule (fun j => (R.cells.2 j).1) R.states.2.2 R.cost a (νp a) (hνp a).root.2
    (fun x => ((hνp a).near x).trans (H7 u g7)) R.base.2
  have hZ1 : 1 ≤ glueM u B ^ 100 := one_le_pow₀ (Real.one_le_rpow hu1 (by positivity))
  have hZt : glueM u B ^ 100 < Host.tileLen L k := by
    refine lt_of_lt_of_le ?_ t4
    rw [(glue_pow hu1 hB0.le).1]
    exact Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by unfold gluePow; linarith)
  obtain ⟨s1, s2, s3, s4⟩ := H5 u _ h n F g5 hF hh0 hsq hs.mesh.1
  refine ⟨νp, ⟨⟨s1, s2, s3, s4⟩, ?_, patch_range hk t2 hnp hZ1 hZt R.rule.sum.win ω R.rule.symm
    (fun a => (hPZ a).2), fun a => (hPZ a).2, hνp, fun a x z hx hz =>
      glue_agree hk t2 hnp R.rule.sum.win F.m.im ω a x z hx hz⟩⟩
  rw [Complex.div_ofReal_im, div_self hYp.ne']

end AndersonEdge
