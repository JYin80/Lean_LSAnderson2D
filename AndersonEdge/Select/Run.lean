module

public import AndersonEdge.Select.Assign
public import AndersonEdge.Select.Clip
public import AndersonEdge.Glue.Run

/-!
# The register on the lattice of the construction

§32.2 [sub:admission-2] and §32.3 [sub:admission-4]: Proposition 19 [pr:warm] with all lists is
opened once for every primary square, and one register passes the tests of all states.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Free Anderson2D.Grid Anderson2D.Assign Anderson2D.Stage

noncomputable section

namespace AndersonEdge

/-- One run of §32.3 [sub:admission-4]: the frame, the cells, the register with the threshold
`u^{.00014}`, the clip `u^{−.02}β_j` and `H_rej = 2^{19} log 36`, with the property of Proposition
19 [pr:warm] and all lists for every state of every primary square, on the event `Aw`, and the
moments of the charges of all positions. -/
structure SelPoly {L k np n : ℕ} [NeZero L] [NeZero np] [NeZero k] (u γ B L₀ Cc E : ℝ)
    (c : PrimCst) (Mo : ℕ) {ι : Tl k → Type} {kk : ∀ a, ι a → ℕ}
    (S₀ : ∀ a i, Matrix (Site np) (Fin (kk a i)) ℝ) (F : Fr n) (cg : ℕ → Spatial.CellGrid L)
    (cH : ℕ → Site L → Site L ⊕ Site np) (cP : ℕ → Tl k → Site np → Site L ⊕ Site np)
    (R : Reg L k np n (GridSpace (Site L) n fun _ => ℕ → ℝ) (Site L ⊕ Site np))
    (Aw : Set (GridSpace (Site L) n fun _ => ℕ → ℝ)) : Prop where
  /-- The frame is the one of Proposition 19 [pr:warm] at the energy `E`, with `a_ρ = 19`. -/
  frame : F = glueFr E γ (glueBase u) 19 F.m F.g F.N F.k ∧ GlueFrame u γ L₀ F ∧ 1 ≤ F.k 0
  /-- The free root at the side of a primary square. -/
  base : BasePt 10000 (gluePow B) u γ (glueBase u) np E F.m ∧ ‖F.m‖ ≤ u
  /-- The cells. -/
  cells : GlueCells L k np Cc F.N (fun j => Real.sqrt (u / (F.bet j * F.m.im))) cg cH cP
  /-- The register. -/
  run : RegRun F (selAct u) (selClip u F)
    (fun a _ h j => EdgeGeom Cc u γ F _ h j → PrimLines u γ F c Mo (S₀ a) _ h j)
    (fun _ => seqLaw) cH cP R Aw
  /-- The conditional moments of §32.4 [sub:admission-5]. -/
  moment : ∃ e : Fin ((F.N + 1) * (k * k)) ≃ Fin (F.N + 1) × Tl k,
    PosMoment (gridMeasure (ι := Site L) fun _ : Fin (n + 1) => seqLaw)
      (fun i ω => posPart (selAct u) (tcost L k (R.dv F natD ω (e i).1) (e i).2))
      (epsM selRej (selAct u))

/-! ### The numbers of a lattice -/

/-- A list in the units of the mesh `√(u/M)`. -/
private theorem sel_run_list_mesh {np q : ℕ} [NeZero np] {h ρ u cs Cs : ℝ} (hρ : 1 / 2 ≤ ρ ∧ ρ ≤ 1)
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
private theorem sel_run_exp_half {T : ℝ} (hT : 1 ≤ T) : Real.exp (-T) ≤ 1 / 2 := by
  have a1 : Real.exp (-T) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
  have a2 := Real.exp_one_gt_d9
  rw [Real.exp_neg 1] at a1
  refine a1.trans ?_
  rw [inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

/-- `h² = uγ` on a grid of the edge family. -/
private theorem sel_run_mesh_sq {u T M d h : ℝ} (hu : 1 ≤ u) (hγ : 0 < edgeVar M T)
    (hg : EdgeGrid u T M d h) :
    h ^ 2 = u * edgeVar M T := by
  have h0 : 0 < u * edgeVar M T := mul_pos (by linarith) hγ
  rw [hg.mesh, ← Real.exp_natCast_mul]
  unfold edgeLog
  rw [show ((2 : ℕ) : ℝ) * -(-Real.log (u * edgeVar M T) / 2) = Real.log (u * edgeVar M T) by
    push_cast; ring]
  exact Real.exp_log h0

/-- The numbers of a grid: `0 < γ ≤ 1`, `h² = uγ` and `√(u/M) = ρh` with `1/2 ≤ ρ ≤ 1`. -/
private theorem sel_run_var_facts {u T M d h : ℝ} (hu : 1 ≤ u) (hT : 1 ≤ T)
    (hg : EdgeGrid u T M d h) (h1 : h ≤ 1) (hh : 0 < h) :
    0 < edgeVar M T ∧ edgeVar M T ≤ 1 ∧ h ^ 2 = u * edgeVar M T ∧
      ∃ ρ : ℝ, (1 / 2 ≤ ρ ∧ ρ ≤ 1) ∧ Real.sqrt (u / M) = ρ * h := by
  have hM : 0 < M := by linarith [hg.one_le]
  have e1 := sel_run_exp_half hT
  have e0 := Real.exp_pos (-T)
  have hq : 0 < 1 - Real.exp (-T) := by linarith
  have hγ : 0 < edgeVar M T := by unfold edgeVar; positivity
  have h2 := sel_run_mesh_sq hu hγ hg
  refine ⟨hγ, ?_, h2, Real.sqrt (1 - Real.exp (-T)), ⟨?_, ?_⟩, ?_⟩
  · have : u * edgeVar M T ≤ 1 := by rw [← h2]; nlinarith
    nlinarith
  · rw [Real.le_sqrt (by norm_num) hq.le]; linarith
  · exact Real.sqrt_le_iff.2 ⟨zero_le_one, by linarith⟩
  · rw [← Real.sqrt_sq hh.le, h2, ← Real.sqrt_mul hq.le]
    refine congrArg Real.sqrt ?_
    unfold edgeVar
    field_simp

/-- The scales `β_jY` are positive. -/
private theorem sel_run_scale_pos {n : ℕ} {F : Fr n} {u γ L₀ : ℝ} (hF : GlueFrame u γ L₀ F)
    (j : ℕ) : 0 < F.bet j * F.m.im := by
  have h1 : 0 < F.m.im := by linarith [hF.root.1]
  have h2 := hF.var.1
  unfold Fr.bet remVar
  rw [hF.var.2.2, one_div, inv_inv]
  positivity

/-- The lengths `ℓ_j = √(u/(β_jY))` of the cells are between `100` and the side of a tile, §25.2
[sub:common-path-2]. -/
private theorem sel_run_lengths {u h B γ β Y t : ℝ} (hu : 5000 ≤ u) (hB : 1 ≤ B)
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
private theorem sel_run_log (K : ℝ) (hK : 0 < K) :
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

/-! ### The local runs -/

/-- §25.2 [sub:common-path-2] and §32.2 [sub:admission-2]: the frame, the cells and the local runs
of all primary squares on every lattice of the construction, at the power `D₁ = 1` of the tests. The
constant `C_c'` of the cells in a local run is arbitrary, and the failure of the `2⁹` states of a
square is at most `e^{−H_rej}/2`. The constants stand in the order of §32.3 [sub:admission-4]: none
of them depends on `c_*`, and those of the orders at most `M₀` come before `M_o`. -/
theorem run_squares (hE : EdgeListsStmt) (cT B : ℝ) (hcT : 0 < cT) (hB : 1 ≤ B) :
    ∃ d₀ CP Cc : ℝ, 0 < d₀ ∧ 0 < CP ∧ ∀ M₀ : ℕ, ∃ Cm₀ Cv₀ : ℕ → ℝ,
    ∀ Mo : ℕ, M₀ ≤ Mo → ∃ Cm Cv : ℕ → ℝ, (∀ j ≤ M₀, Cm j = Cm₀ j ∧ Cv j = Cv₀ j) ∧
    ∀ cs Cs CL Cl : ℝ,
    0 < cs → 0 < Cs → 0 < CL → 0 ≤ Cl → ∃ (L₀ : ℝ) (c : PrimCst) (u₀ : ℝ), 1 ≤ L₀ ∧ c.Ok ∧
    c.CP = CP ∧ c.Cm = Cm ∧ c.Cv = Cv ∧ ∀ (u T M d h : ℝ) (L k np : ℕ) [NeZero L] [NeZero np],
    u₀ ≤ u → PolyScale cT B d₀ u T M d h L → k = glueCount u B L → np = 6 * Host.tileLen L k →
    ∀ (ι : Tl k → Type) [∀ a, Fintype (ι a)] (kk : ∀ a, ι a → ℕ)
      (S₀ : ∀ a i, Matrix (Site np) (Fin (kk a i)) ℝ), TileLists h u cs Cs CL Cl kk S₀ →
      ∃ (n : ℕ) (F : Fr n) (cg : ℕ → Spatial.CellGrid L) (cH : ℕ → Site L → Site L ⊕ Site np)
        (cP : ℕ → Tl k → Site np → Site L ⊕ Site np),
        (F = glueFr (4 - d) (edgeVar M T) (glueBase u) 19 F.m F.g F.N F.k ∧
          GlueFrame u (edgeVar M T) L₀ F ∧ 1 ≤ F.k 0) ∧
        (BasePt 10000 (gluePow B) u (edgeVar M T) (glueBase u) np (4 - d) F.m ∧ ‖F.m‖ ≤ u) ∧
        GlueCells L k np Cc F.N (fun j => Real.sqrt (u / (F.bet j * F.m.im))) cg cH cP ∧
        (4 ≤ k ∧ 2 * k ≤ L) ∧ F.OK (1 / 8) ∧
        2 ^ 9 * (Real.exp (-glueRej 1 u) / 2) ≤ Real.exp (-selRej) / 2 ∧
        ∀ (a : Tl k) (Cc' : ℝ), LocalRun np F Cc' (Real.exp (-glueRej 1 u) / 2) fun _ h j =>
          EdgeGeom Cc u (edgeVar M T) F _ h j → PrimLines u (edgeVar M T) F c Mo (S₀ a) _ h j := by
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
  refine ⟨Cm, Cv, hag, fun cs Cs CL Cl hcs hCs hCL hCl => ?_⟩
  obtain ⟨L₀, hL₀, H1⟩ := H1 1 (cs / 2) Cs CL Cl one_pos (by linarith) hCs hCL hCl
  obtain ⟨c, Ag, u₁, hc, ⟨-, hcP, -, hcm, hcv⟩, H1⟩ := H1 L₀ le_rfl
  obtain ⟨u₂, H2⟩ := H2 (min d₁ d₂) (lt_min hd₁ hd₂) (min_le_right _ _)
  obtain ⟨u₃, -, H3⟩ := stageGrid_exists L₀ hL₀
  obtain ⟨u₄, -, H4⟩ := frame_ok L₀ hL₀
  obtain ⟨u₅, -, H5⟩ := sel_reject.2
  obtain ⟨u₆, hu₆, H6⟩ := glue_tiles cT B hcT hB0
  obtain ⟨u₇, H7⟩ := sel_run_log (12200 + C) (by positivity)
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
  obtain ⟨hγ, hγ1, hsq, ρ, hρ, hρh⟩ := sel_run_var_facts hu1 hT1 hs.grid hs.mesh.2 hh0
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
    exact sel_run_lengths g8 hB hs.mesh.1 hsq hγ1 hY b1 b2 b3 t4
  obtain ⟨cg, cH, cP, hcells⟩ := HC L k (glueSide u B L) hk t2 hnp F.N
    (fun j => Real.sqrt (u / (F.bet j * F.m.im))) hell
  have hgood : ∀ j ≤ F.N, ∀ (a : Tl k) (dd : RespData (glueSide u B L)),
      dd.h = F.bet j * F.m.im / u → CellGeom dd (cP j a) Cc := fun j hj a dd hdd => by
    refine hcells.prim j hj a dd ?_
    have b1 := (hbet j hj).2.2.1
    rw [Real.sq_sqrt (by positivity), hdd, inv_div]
  have hrun : ∀ a : Tl k, GeomRun (glueSide u B L) Cc u (edgeVar M T)
      (Real.exp (-glueRej 1 u) / 2) F (PrimLines u (edgeVar M T) F c Mo (S₀ a)) := fun a => by
    have := H1 u M T d g1 (by
      obtain ⟨q1, q2, q3, q4⟩ := p1
      exact ⟨q1, q2, q3.trans (min_le_left _ _), q4⟩) (glueSide u B L) m p2 (ι a) (kk a)
      (S₀ a) (fun i => ⟨(hTL.cols a i).1, (hTL.cols a i).2.1, by
        rw [hρh]; exact sel_run_list_mesh hρ hh0.le hcs.le hCs.le (hTL.cols a i).2.2⟩) (hTL.count a)
        n g N kn hAg (hFe ▸ hF)
    rwa [← hFe] at this
  have a₁ : Tl k := (⟨0, by omega⟩, ⟨0, by omega⟩)
  refine ⟨n, F, cg, cH, cP, ⟨?_, hF, ?_⟩, ⟨?_, ?_⟩, hcells, ⟨hk, t2⟩, hOk, H5 u g5, fun a Cc' =>
    geomRun_local hu0 (by positivity) hOk ⟨hγ, hF.var.2.2⟩
      (fun j hj => ⟨_, cP j a₁, hgood j hj a₁⟩) (primLines_path _ _ F hFk c Mo (S₀ a)) (hrun a) Cc'⟩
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

/-! ### The statements -/

/-- §32.3 [sub:admission-4] on every lattice of the construction, for every deterministic family of
lists: the tests of Proposition 19 [pr:warm] at the power `D₁ = 1`, one state for each of the `2⁹`
sets of marked tiles in a window. No constant depends on `c_*`, and those of the orders at most
`M₀` come before `M_o`. -/
theorem sel_poly (hE : EdgeListsStmt) (cT B : ℝ) (hcT : 0 < cT) (hB : 1 ≤ B) :
    ∃ d₀ CP Cc : ℝ, 0 < d₀ ∧ 0 < CP ∧ ∀ M₀ : ℕ, ∃ Cm₀ Cv₀ : ℕ → ℝ,
    ∀ Mo : ℕ, M₀ ≤ Mo → ∃ Cm Cv : ℕ → ℝ, (∀ j ≤ M₀, Cm j = Cm₀ j ∧ Cv j = Cv₀ j) ∧
    ∀ cs Cs CL Cl : ℝ,
    0 < cs → 0 < Cs → 0 < CL → 0 ≤ Cl → ∃ (L₀ : ℝ) (c : PrimCst) (u₀ : ℝ), 1 ≤ L₀ ∧ c.Ok ∧
    c.CP = CP ∧ c.Cm = Cm ∧ c.Cv = Cv ∧ ∀ (u T M d h : ℝ) (L k np : ℕ) [NeZero L] [NeZero np]
      [NeZero k],
    u₀ ≤ u → PolyScale cT B d₀ u T M d h L → k = glueCount u B L → np = 6 * Host.tileLen L k →
    ∀ (ι : Tl k → Type) [∀ a, Fintype (ι a)] (kk : ∀ a, ι a → ℕ)
      (S₀ : ∀ a i, Matrix (Site np) (Fin (kk a i)) ℝ), TileLists h u cs Cs CL Cl kk S₀ →
      ∃ (n : ℕ) (F : Fr n) (cg : ℕ → Spatial.CellGrid L) (cH : ℕ → Site L → Site L ⊕ Site np)
        (cP : ℕ → Tl k → Site np → Site L ⊕ Site np)
        (R : Reg L k np n (GridSpace (Site L) n fun _ => ℕ → ℝ) (Site L ⊕ Site np))
        (Aw : Set (GridSpace (Site L) n fun _ => ℕ → ℝ)),
        SelPoly u (edgeVar M T) B L₀ Cc (4 - d) c Mo S₀ F cg cH cP R Aw := by
  obtain ⟨d₀, CP, Cc, hd₀, hCP, H⟩ := run_squares hE cT B hcT hB
  refine ⟨d₀, CP, Cc, hd₀, hCP, fun M₀ => ?_⟩
  obtain ⟨Cm₀, Cv₀, H⟩ := H M₀
  refine ⟨Cm₀, Cv₀, fun Mo hMo => ?_⟩
  obtain ⟨Cm, Cv, hag, H⟩ := H Mo hMo
  refine ⟨Cm, Cv, hag, fun cs Cs CL Cl hcs hCs hCL hCl => ?_⟩
  obtain ⟨L₀, c, u₀, hL₀, hc, hcP, hcm, hcv, H⟩ := H cs Cs CL Cl hcs hCs hCL hCl
  refine ⟨L₀, c, max u₀ 0, hL₀, hc, hcP, hcm, hcv, ?_⟩
  intro u T M d h L k np _ _ _ hu hs hkdef hnp ι _ kk S₀ hTL
  have hu0 : 0 ≤ u := (le_max_right _ _).trans hu
  obtain ⟨n, F, cg, cH, cP, h1, h2, h3, ⟨hk, hkL⟩, hOk, hr, hrun⟩ :=
    H u T M d h L k np ((le_max_left _ _).trans hu) hs hkdef hnp ι kk S₀ hTL
  have hFk : StrictMono F.k := h1.2.1.stages.1
  obtain ⟨R, Aw, hR, hpos⟩ := select_run hk hkL hnp F hOk (fun _ => seqLaw)
    (seed_rich F hFk h1.2.1.stages.2.1) cH cP h3.cells
    (fun a _ h j => EdgeGeom Cc u (edgeVar M T) F _ h j →
      PrimLines u (edgeVar M T) F c Mo (S₀ a) _ h j)
    (fun a => geom_past hFk (primLines_path _ _ F hFk c Mo (S₀ a))) (selAct u)
    (Real.rpow_nonneg hu0 _) (selClip u F) selRej (Real.exp (-glueRej 1 u) / 2)
    (by rw [sel_reject.1]; norm_num) (by positivity)
    (hr.trans (by linarith [Real.exp_pos (-selRej)])) hrun
  exact ⟨n, F, cg, cH, cP, R, Aw, h1, h2, h3, hR, hpos⟩

/-- The bounds of the restricted squares and of the passive diagonal on every state that passes, for
the bases `u` and `𝔟`, §32.3 [sub:admission-4]. -/
theorem sel_states (c : PrimCst) (hc : c.Ok) (Mo : ℕ) (L₀ : ℝ) (hL : 1 ≤ L₀) : ∃ u₀ : ℝ,
    1 ≤ u₀ ∧ ∀ (u γ : ℝ), u₀ ≤ u → ∀ (n k np : ℕ) [NeZero np] (κ σ : Type) (F : Fr n),
    GlueFrame u γ L₀ F → ∀ (ι : Tl k → Type) (kk : ∀ a, ι a → ℕ)
      (S₀ : ∀ a i, Matrix (Site np) (Fin (kk a i)) ℝ) (hs : Tl k → σ → Hist np n κ),
    (∀ a s, PrimLines u γ F c Mo (S₀ a) κ (hs a s) F.N) →
      StatesOk u γ u c.CP c.C₁ F hs ∧ StatesOk u γ F.𝔟 c.CP c.C₁ F hs := by
  obtain ⟨u₀, H⟩ := prim_copies c hc Mo L₀ hL
  refine ⟨max 1 u₀, le_max_left _ _, fun u γ hu n k np _ κ σ F hF ι kk S₀ hs h => ?_⟩
  have h1 := fun a s => H u γ n F ((le_max_right _ _).trans hu) hF np _ _ (S₀ a) κ (hs a s) (h a s)
  refine ⟨fun a s j hj => h1 a s j hj, fun a s j hj => ⟨(h1 a s j hj).1, ?_⟩⟩
  exact (h a s).1.2.2 j hj F.𝔟 (Or.inr rfl)

/-- Every mask of the register on its event, §32.3 [sub:admission-4]: the premises of the patching
hold for all masks at once when the cost of every tile at every stage is at most `u^{1.9}`. -/
theorem sel_at (L₀ Cc B : ℝ) (Mo : ℕ) (c : PrimCst) (hL : 1 ≤ L₀) (hc : c.Ok) : ∃ u₀ : ℝ,
    1 ≤ u₀ ∧ ∀ (u γ E h : ℝ) (L k np n : ℕ) [NeZero L] [NeZero np] [NeZero k], u₀ ≤ u → 0 < h →
    h ^ 2 = u * γ → 4 ≤ k → 2 * k ≤ L → np = 6 * Host.tileLen L k →
    ∀ (ι : Tl k → Type) (kk : ∀ a, ι a → ℕ)
      (S₀ : ∀ a i, Matrix (Site np) (Fin (kk a i)) ℝ) (F : Fr n) (cg : ℕ → Spatial.CellGrid L)
      (cH : ℕ → Site L → Site L ⊕ Site np) (cP : ℕ → Tl k → Site np → Site L ⊕ Site np)
      (R : Reg L k np n (GridSpace (Site L) n fun _ => ℕ → ℝ) (Site L ⊕ Site np))
      (Aw : Set (GridSpace (Site L) n fun _ => ℕ → ℝ)),
    SelPoly u γ B L₀ Cc E c Mo S₀ F cg cH cP R Aw → ∀ ω ∈ Aw,
    (∀ j ≤ F.N, ∀ a, tcost L k (R.dv F natD ω j) a ≤ u ^ (1.9 : ℝ)) →
      RegPt u γ c.CP c.C₁ L₀ F R ω ∧ ∀ M : Finset (Tl k),
        PolyAt u γ B L₀ Cc E c Mo S₀ F cg cH cP (R.read M) M (R.hs ω) ω := by
  obtain ⟨u₁, -, H1⟩ := sel_states c hc Mo L₀ hL
  obtain ⟨u₂, -, H2⟩ := reg_mask c.CP c.C₁ L₀ hc.first.2.1 hc.last.2.1 hL
  obtain ⟨u₈, -, H8⟩ := frame_length L₀ hL
  refine ⟨u₁ ⊔ (u₂ ⊔ (u₈ ⊔ 1)), le_sup_of_le_right (le_sup_of_le_right le_sup_right), ?_⟩
  intro u γ E h L k np n _ _ _ hu hh0 hsq hk hkL hnp ι kk S₀ F cg cH cP R Aw P ω hω hch
  have g1 : u₁ ≤ u := le_sup_left.trans hu
  have hu := le_sup_right.trans hu
  have g2 : u₂ ≤ u := le_sup_left.trans hu
  have hu := le_sup_right.trans hu
  have g8 : u₈ ≤ u := le_sup_left.trans hu
  have hu0 : 0 < u := by linarith [(le_sup_right (a := u₈) (b := (1 : ℝ))).trans hu]
  have hF := P.frame.2.1
  have hgeo : ∀ a s, EdgeGeom Cc u γ F _ (R.hs ω a s) F.N := fun a s j hj => by
    have e1 : (R.hs ω a s).c.cell j = cP j a := (P.run.cells j).2 a s
    rw [e1]
    refine P.cells.prim j hj a _ ?_
    have b1 := (H8 u _ h n F g8 hF hh0 hsq _ _ (R.hs ω a s) j hj).1
    have b2 : 0 < u / (F.bet j * F.m.im) := by
      have := sel_run_scale_pos hF j
      positivity
    rw [b1, Real.sq_sqrt b2.le, inv_div]
  have hPL : ∀ a s, PrimLines u γ F c Mo (S₀ a) _ (R.hs ω a s) F.N := fun a s =>
    P.run.pass ω hω a s (hgeo a s)
  have hSt := H1 u γ g1 n k np _ _ F hF ι kk S₀ (R.hs ω) hPL
  have hPt : RegPt u γ c.CP c.C₁ L₀ F R ω := ⟨⟨hk, hkL, hnp⟩, hF, P.run.rule, hSt⟩
  have hcard := (window_tiles hk (by omega : k ≤ L) (⟨0, by omega⟩, ⟨0, by omega⟩)).1
  refine ⟨hPt, fun M => ⟨P.frame, P.base, ⟨P.cells, fun j => ⟨(P.run.cells j).1, fun a =>
    (P.run.cells j).2 a _⟩⟩, (H2 u γ g2 n L k np _ _ F R ω hPt M).1,
    ⟨by rw [hcard]; norm_num, by rw [hcard], hSt.1⟩, fun a => ?_, fun j hj a _ => ?_⟩⟩
  · rw [(reg_read R F natD M).2 ω a]; exact hPL a _
  · rw [(reg_read R F natD M).1 ω j]; exact hch j hj a

end AndersonEdge
