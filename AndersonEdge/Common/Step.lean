module

public import AndersonEdge.Common.FailJoint
public import AndersonEdge.Common.FarColumns
public import AndersonEdge.Common.ForestRun
public import AndersonEdge.Common.NextRecord
public import AndersonEdge.Common.Orders
public import AndersonEdge.Common.WarmStart
public import AndersonEdge.Native.Entrance

/-!
# One interval and one return

§25.4 [sub:common-path-4] to §25.7 [sub:common-path-7]: from the entrance data at the start of an
interval to the guards of (25.5) [eq:G99] at its end and the entrance data after the return.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial Anderson2D.Forest
open Anderson2D.Inner Anderson2D.Return

noncomputable section

namespace AndersonEdge

/-- The entrance data at the node `k₀`, §25.4 [sub:common-path-4]: the start of an interval with the
residual of the surviving tiles `X`, and the retained span with `B_a ≤ HD_a/2` for every list of the
family that is near a surviving tile. -/
structure Entry {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] {ι : Type} (κ ε CG : ℝ) (c : LegLow) (k : ℕ) (Ck e : ℝ) (m₀ : ℂ)
    (G : CellGrid l) (u h E : ℝ) (g : GridNodes n) (n₀ k₀ : ℕ)
    (Fa : TileIndex kt kt → Finset (Site l)) {kk : ι → ℕ}
    (S : ∀ i, Matrix (Site l) (Fin (kk i)) ℝ) (c₂ lo H : ℝ)
    (R : GridSpace (Site l) n Ωs → TileIndex kt kt → Matrix (Site l) (Site l) ℂ)
    (X : GridSpace (Site l) n Ωs → Finset (TileIndex kt kt))
    (A : Set (GridSpace (Site l) n Ωs)) : Prop where
  /-- The start of the interval. -/
  leg : LegStart κ ε CG c k Ck e m₀ G u h E (upT u) g n₀ k₀ (fun ω => tileOp (R ω) (X ω)) A
  /-- The surviving tiles are known. -/
  tiles : ∀ X₀, MeasurableSet[gridPast k₀] {ω | X ω = X₀}
  /-- The retained span. -/
  lists : ∀ ω ∈ A, ∀ i, NearList h (upT u) Fa (X ω) (S i) →
    SpanOK (nodeSt g u E n₀ (tileOp (R ω) (X ω)) k₀ ω) (S i) c₂ lo (H / 2)

/-- The lists at the end `k₁` of an interval on a set `B` of histories, §25.4 [sub:common-path-4]:
if the conclusions of §24 hold at all nodes with a logarithm of at most `T` of the entries, then
every list near a surviving tile has the retained span with `B_a ≤ .41HD_a`. -/
def ListsOK {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] {ι : Type} (κ CD e u h E : ℝ) (g : GridNodes n) (n₀ k₀ k₁ : ℕ)
    (Fa : TileIndex kt kt → Finset (Site l)) {kk : ι → ℕ}
    (S : ∀ i, Matrix (Site l) (Fin (kk i)) ℝ) (c₂ lo H : ℝ) (p : GoodPar) (m₀ : ℂ)
    (R : GridSpace (Site l) n Ωs → TileIndex kt kt → Matrix (Site l) (Site l) ℂ)
    (X : GridSpace (Site l) n Ωs → Finset (TileIndex kt kt))
    (B : Set (GridSpace (Site l) n Ωs)) : Prop :=
  ∀ ω ∈ B, ∀ b, b + CD * legDev u (upT u) (physTime g h k₁ - physTime g h k₀) ≤ upT u →
    (∀ j, k₀ ≤ j → j ≤ k₁ →
      LegTest p m₀ κ CD e b u h E (upT u) g n₀ k₀ (fun ω => tileOp (R ω) (X ω)) j ω) →
    ∀ i, NearList h (upT u) Fa (X ω) (S i) →
      SpanOK (nodeSt g u E n₀ (tileOp (R ω) (X ω)) k₁ ω) (S i) c₂ lo (0.41 * H)

/-- The success of the component `P` at the node `k₁`, §25.5 [sub:common-path-5]. -/
def okAt {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type} (u h E θ t : ℝ)
    (g : GridNodes n) (n₀ k₁ : ℕ) (Fa : TileIndex kt kt → Finset (Site l))
    (R : GridSpace (Site l) n Ωs → TileIndex kt kt → Matrix (Site l) (Site l) ℂ)
    (ω : GridSpace (Site l) n Ωs) (X P : Finset (TileIndex kt kt)) : Prop :=
  Success (nodeSt g u E n₀ (tileOp (R ω) X) k₁ ω) (tilePt (R ω) P) (tileReg Fa P) θ t
    (-(2 * Real.log h))

/-- The deterministic data of one return, §25.5 [sub:common-path-5]: the chart side, the cells, the
families of sets, and every list of them belongs to the family `S`. -/
structure ChartSys {l : ℕ} [NeZero l] (N : ℕ) {ι : Type} (u M h t θ Cf cρ cs Cs cl : ℝ)
    (cell : Site l → ℕ) (net : Finset (Site l)) (𝒬 : Site l → Finset (Finset (Site l)))
    {kk : ι → ℕ} (S : ∀ i, Matrix (Site l) (Fin (kk i)) ℝ) : Prop where
  /-- The side of the charts. -/
  side : 5 * t ≤ annH u M * N ∧ annH u M * N ≤ 8 * t ∧ N ≤ l
  /-- The families. -/
  fam : ChartFam Cf cρ h t cell net 𝒬
  /-- The number of charts. -/
  card : (net.card : ℝ) ≤ Real.exp (14 * upT u)
  /-- The cells. -/
  cells : (∀ x y, cell x = cell y → h * torusDist x y ≤ Real.exp (-(θ * t / 32))) ∧
    ∀ x, Real.exp (-(θ * t / 32)) ^ 2 / 100 ≤ h ^ 2 * (Nat.card {y // cell y = cell x} : ℝ)
  /-- The lists. -/
  lists : ∀ c ∈ net, ∀ L : Fin ⌊cl * t⌋₊ → Finset (Site l), IsList h u cs Cs 𝒬 c L →
    ∃ i, (⟨kk i, S i⟩ : Σ q, Matrix (Site l) (Fin q) ℝ) = ⟨_, listMat L⟩

/-! ### Sizes for large `u` -/

/-- Powers of `u` are above every multiple of `1 + log u`, §25.1 [sub:common-path-1]. -/
private theorem step_large (M a : ℝ) (ha : 0 < a) : ∃ u₀ : ℝ, 1 < u₀ ∧ ∀ u : ℝ, u₀ ≤ u →
    M * (1 + Real.log u) ≤ u ^ a := by
  have hc : 0 < 1 / (2 * (|M| + 1)) := by positivity
  obtain ⟨u₁, H⟩ := Filter.eventually_atTop.1
    (((isLittleO_log_rpow_atTop ha).bound hc).and
      (Real.tendsto_log_atTop.eventually_ge_atTop 1))
  refine ⟨max u₁ 2, lt_of_lt_of_le one_lt_two (le_max_right _ _), fun u hu => ?_⟩
  obtain ⟨h1, h2⟩ := H u ((le_max_left _ _).trans hu)
  have hu0 : 0 < u := by linarith [(le_max_right u₁ 2).trans hu]
  rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _),
    one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at h1
  have h3 : M * (1 + Real.log u) ≤ (|M| + 1) * (2 * Real.log u) :=
    mul_le_mul (by linarith [le_abs_self M]) (by linarith) (by linarith) (by positivity)
  linarith

/-- The clock is at least `32`. -/
private theorem step_clock {u : ℝ} (hu : 1 ≤ u) : 32 ≤ upT u := by
  have := Real.one_le_rpow hu (show (0 : ℝ) ≤ 0.9 by norm_num)
  unfold upT
  linarith

/-- A lower bound of `u` from the range `1/ε ≤ u`. -/
private theorem step_ge {ε U u : ℝ} (hε : 0 < ε) (h : ε ≤ 1 / U) (hu : 1 / ε ≤ u) :
    U ≤ u := by
  have h1 := (one_div_le_one_div_of_le hε h).trans hu
  rwa [one_div_one_div] at h1

/-- The node times do not decrease. -/
private theorem step_time {n : ℕ} (g : GridNodes n) (h : ℝ) : Monotone (physTime g h) :=
  fun _ _ hab => add_le_add_left
    (g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n hab))) _

/-! ### The charts and the lists of all returns -/

/-- The mesh `√(u/M)` against the mesh `h` of the physical path, (15.4) [eq:dictionary]. -/
private theorem step_mesh {u T M dd h : ℝ} (hu : 0 < u) (hT : 1 ≤ T) (hg : EdgeGrid u T M dd h) :
    0 < annH u M ∧ annH u M ≤ h ∧ h ≤ 2 * annH u M := by
  have hM0 : 0 < M := by linarith [hg.one_le]
  have hq : 0 < 1 - Real.exp (-T) := by
    have := Real.exp_lt_one_iff.2 (by linarith : -T < 0)
    linarith
  have huγ : 0 < u * edgeVar M T := mul_pos hu (one_div_pos.2 (mul_pos hM0 hq))
  have hh0 : 0 < h := hg.mesh ▸ Real.exp_pos _
  have hsq : h ^ 2 = u / (M * (1 - Real.exp (-T))) := by
    rw [hg.mesh, ← Real.exp_natCast_mul, edgeLog,
      show ((2 : ℕ) : ℝ) * -(-Real.log (u * edgeVar M T) / 2) = Real.log (u * edgeVar M T) by
        push_cast; ring, Real.exp_log huγ, edgeVar, mul_one_div]
  have hw : annH u M ^ 2 = u / M := Real.sq_sqrt (by positivity)
  have hw0 : 0 < annH u M := Real.sqrt_pos.2 (by positivity)
  have e : h ^ 2 * (1 - Real.exp (-T)) = annH u M ^ 2 := by
    rw [hsq, hw]
    field_simp
  refine ⟨hw0, ?_, ?_⟩
  · refine (pow_le_pow_iff_left₀ hw0.le hh0.le two_ne_zero).1 ?_
    rw [← e]
    have := Real.exp_pos (-T)
    nlinarith [sq_nonneg h]
  · refine (pow_le_pow_iff_left₀ hh0.le (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, ← e]
    have h1 : Real.exp (-T) ≤ 1 / 2 := by
      have h2 : Real.exp (-T) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
      linarith [Real.exp_neg_one_lt_d9]
    nlinarith [sq_nonneg h]

/-- The times of a schedule lie between the first and the last one, §25.1 [sub:common-path-1]. -/
private theorem step_sched {u : ℝ} (hu : 1 ≤ u) {Nr : ℕ} {t : ℕ → ℝ} (ht : IsSched u Nr t) :
    ∀ m ≤ Nr, u ^ (0.00016 : ℝ) ≤ t m ∧ t m ≤ t Nr := by
  have h0 : ∀ m ≤ Nr, 0 ≤ t m := fun m hm => by
    obtain ⟨a, ha⟩ := ht.unit m hm
    rw [ha]
    have := Real.log_nonneg hu
    positivity
  have hstep : ∀ m < Nr, t m ≤ t (m + 1) := fun m hm =>
    (le_mul_of_one_le_left (h0 m hm.le) (Real.one_le_rpow hu (by norm_num))).trans (ht.ratio m hm).1
  have key : ∀ a b : ℕ, a ≤ b → b ≤ Nr → t a ≤ t b := fun a b hab => by
    induction b, hab using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ b _ ih => exact fun h => (ih (by omega)).trans (hstep b (by omega))
  exact fun m hm => ⟨ht.first.1.trans (key 0 m (Nat.zero_le m) hm), key m Nr hm le_rfl⟩

/-- The charts of one return, §25.5 [sub:common-path-5]: the side, the number of centers, the cells
and the families of sets. -/
private theorem step_charts (cρ θ : ℝ) (hρ : 0 < cρ ∧ cρ ≤ 1 / 400) (hθ : 0 < θ ∧ θ ≤ 1 / 1000) :
    ∃ Cf ε : ℝ, 1 ≤ Cf ∧ 0 < ε ∧ ε ≤ 1 ∧ ∀ (l : ℕ) [NeZero l] (u M dd h t : ℝ),
      NatScale ε l u h (4 - dd) (upT u) → EdgeGrid u (upT u) M dd h → h ≤ 1 / 4 →
      u ^ (0.00016 : ℝ) ≤ t → t ≤ upT u →
      ∃ (N : ℕ) (cell : Site l → ℕ) (net : Finset (Site l)) (𝒬 : Site l → Finset (Finset (Site l))),
        0 < N ∧ (5 * t ≤ annH u M * N ∧ annH u M * N ≤ 8 * t ∧ N ≤ l) ∧
        ChartFam Cf cρ h t cell net 𝒬 ∧ (net.card : ℝ) ≤ Real.exp (14 * upT u) ∧
        (∀ x y, cell x = cell y → h * torusDist x y ≤ Real.exp (-(θ * t / 32))) ∧
        ∀ x, Real.exp (-(θ * t / 32)) ^ 2 / 100 ≤
          h ^ 2 * (Nat.card {y // cell y = cell x} : ℝ) := by
  obtain ⟨Cf, hCf, HF⟩ := chartFam_exists cρ hρ
  obtain ⟨u₁, hu₁, HL⟩ := step_large (max 1 (16384 / (cρ * θ ^ 2))) 0.00016 (by norm_num)
  obtain ⟨U, hU⟩ : ∃ U, U = max u₁ Cf := ⟨_, rfl⟩
  have hU0 : 0 < U := by linarith [hU ▸ le_max_right u₁ Cf]
  refine ⟨Cf, min 1 (1 / U), hCf, lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
  intro l _ u M dd h t hs hg hh4 ht0 htT
  have hu := step_ge (lt_min one_pos (by positivity)) (min_le_right _ _) hs.large
  have hu1 : u₁ ≤ u := (hU ▸ le_max_left u₁ Cf).trans hu
  have huC : Cf ≤ u := (hU ▸ le_max_right u₁ Cf).trans hu
  have hone : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have hh0 := hs.base.mesh.1
  have hT32 := step_clock hone
  obtain ⟨hw0, hw1, hw2⟩ := step_mesh hu0 (by linarith) hg
  have hlarge : max 1 (16384 / (cρ * θ ^ 2)) ≤ t := by
    refine le_trans ?_ ((HL u hu1).trans ht0)
    refine le_mul_of_one_le_right (le_trans zero_le_one (le_max_left _ _)) ?_
    linarith [Real.log_nonneg hone]
  have ht1 : 1 ≤ t := (le_max_left _ _).trans hlarge
  have ht2 : 16384 / (cρ * θ ^ 2) ≤ t := (le_max_right _ _).trans hlarge
  have hside : 16 * upT u ≤ h * l := by
    refine le_trans ?_ hs.side.1
    have h1 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 4 * upT u by linarith)
    nlinarith
  obtain ⟨cell, hc1, hc2⟩ := cells_exist l (ρ := Real.exp (-(θ * t / 32))) hh0
    ⟨Real.exp_pos _, by
      have h1 : Real.exp (-(θ * t / 32)) ≤ 1 := Real.exp_le_one_iff.2 (by
        have := mul_pos hθ.1 (by linarith : 0 < t)
        linarith)
      linarith⟩
  have hcell : Real.exp (-(θ * t / 32)) ≤ cρ / (8 * t) := by
    have hy : 0 < θ * t / 32 := by have := hθ.1; positivity
    have h1 := Real.quadratic_le_exp_of_nonneg hy.le
    have h2 : 16384 ≤ t * (cρ * θ ^ 2) := by
      rwa [div_le_iff₀ (mul_pos hρ.1 (pow_pos hθ.1 2))] at ht2
    have h3 : 8 * t ≤ cρ * Real.exp (θ * t / 32) := by
      have h4 : 8 * t ≤ cρ * ((θ * t / 32) ^ 2 / 2) := by nlinarith
      refine h4.trans (mul_le_mul_of_nonneg_left (by linarith) hρ.1.le)
    rw [Real.exp_neg, le_div_iff₀ (by linarith), inv_mul_le_iff₀ (Real.exp_pos _)]
    linarith
  obtain ⟨net, 𝒬, hfam⟩ := HF l h t cell hh0 hh4 ht1 (by linarith)
    fun x y hxy => (hc1 x y hxy).trans hcell
  have hle := Nat.le_ceil (5 * t / annH u M)
  have hlt := Nat.ceil_lt_add_one (show 0 ≤ 5 * t / annH u M by positivity)
  have hN8 : annH u M * (⌈5 * t / annH u M⌉₊ : ℝ) ≤ 8 * t := by
    have h1 := mul_le_mul_of_nonneg_left hlt.le hw0.le
    rw [mul_add, mul_div_cancel₀ _ hw0.ne'] at h1
    linarith
  refine ⟨⌈5 * t / annH u M⌉₊, cell, net, 𝒬, Nat.ceil_pos.2 (by positivity), ⟨?_, hN8, ?_⟩, hfam,
    ?_, hc1, hc2⟩
  · rw [div_le_iff₀ hw0] at hle
    rwa [mul_comm (annH u M)]
  · have h1 : annH u M * (⌈5 * t / annH u M⌉₊ : ℝ) ≤ annH u M * l := by
      refine hN8.trans ?_
      have h2 : h * l ≤ 2 * annH u M * l := mul_le_mul_of_nonneg_right hw2 (Nat.cast_nonneg _)
      linarith
    exact_mod_cast le_of_mul_le_mul_left h1 hw0
  · obtain ⟨x⟩ : Nonempty (Site l) := inferInstance
    have h1 := hfam.count x (h * l) (by linarith)
    have h2 : (net.card : ℝ) ≤ (Nat.card {c // c ∈ net ∧ h * torusDist x c ≤ h * l} : ℝ) := by
      have e : (Finset.card net) = Nat.card {c // c ∈ net} := (Nat.card_eq_finsetCard net).symm
      rw [e]
      refine Nat.cast_le.2 (Nat.card_le_card_of_injective
        (fun c => ⟨c.val, c.property, mul_le_mul_of_nonneg_left (Nat.cast_le.2 ?_) hh0.le⟩) ?_)
      · exact max_le ((min_le_left _ _).trans (ZMod.val_lt _).le)
          ((min_le_left _ _).trans (ZMod.val_lt _).le)
      · intro a b hab
        have h3 := congrArg (fun z => z.val) hab
        exact Subtype.ext h3
    have h3 : (h * (l : ℝ)) ^ 2 ≤ Real.exp (12 * upT u) := by
      refine (pow_le_pow_left₀ (by linarith) hs.side.2 2).trans (le_of_eq ?_)
      rw [← Real.exp_natCast_mul]
      push_cast
      ring_nf
    have h4 : Cf ≤ Real.exp (2 * upT u) := by
      have h5 : Real.log u ≤ upT u :=
        hs.log_small.trans (mul_le_of_le_one_left (by linarith) (min_le_left _ _))
      refine huC.trans ((Real.log_le_iff_le_exp hu0).1 (by linarith))
    calc (net.card : ℝ) ≤ Cf * (h * l) ^ 2 := h2.trans h1
      _ ≤ Real.exp (2 * upT u) * Real.exp (12 * upT u) :=
        mul_le_mul h4 h3 (sq_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (14 * upT u) := by rw [← Real.exp_add]; ring_nf

/-- The chart data of all returns of a schedule and one family of lists for them, known before the
evolution, §25.4 [sub:common-path-4] and §25.5 [sub:common-path-5]. The number of returns is at most
`50000`. -/
theorem chartSys_exists (B cs Cs cl cρ θ : ℝ) (hB : 1 ≤ B) (hc : 0 < cs ∧ 0 < Cs)
    (hl : 0 < cl ∧ cl ≤ 1) (hρ : 0 < cρ ∧ cρ ≤ 1 / 400) (hθ : 0 < θ ∧ θ ≤ 1 / 1000) :
    ∃ Cf CL Cl CU ε : ℝ, 1 ≤ Cf ∧ 0 < CL ∧ 0 ≤ Cl ∧ 0 < ε ∧
    ∀ (l Nr : ℕ) [NeZero l] (u M dd h : ℝ) (t : ℕ → ℝ), NatScale ε l u h (4 - dd) (upT u) →
      EdgeGrid u (upT u) M dd h → h ≤ 1 / 4 → IsSched u Nr t →
      ∃ (ι : Type) (_ : Fintype ι) (kk : ι → ℕ) (S : ∀ i, Matrix (Site l) (Fin (kk i)) ℝ)
        (N : ℕ → ℕ) (cell : ℕ → Site l → ℕ) (net : ℕ → Finset (Site l))
        (𝒬 : ℕ → Site l → Finset (Finset (Site l))),
        ListFam h u B cs Cs CL Cl kk S ∧ (∀ i, ProbList u (S i)) ∧
        (Fintype.card ι : ℝ) ≤ Real.exp (CU * upT u * Real.log u) ∧
        ∀ m ≤ Nr, 0 < N m ∧
          ChartSys (N m) u M h (t m) θ Cf cρ cs Cs cl (cell m) (net m) (𝒬 m) S := by
  classical
  obtain ⟨Cf, ε₁, hCf, hε₁, hε₁', HC⟩ := step_charts cρ θ hρ hθ
  obtain ⟨CL, Cl, CU, u₁, hCL, hCl, HL⟩ := lists_family B cs Cs cl Cf hB hc hl hCf
  obtain ⟨u₂, hu₂, HS⟩ := sched_small 1 one_pos
  obtain ⟨U, hU⟩ : ∃ U, U = max u₁ u₂ := ⟨_, rfl⟩
  have hU0 : 0 < U := by linarith [hU ▸ le_max_right u₁ u₂]
  refine ⟨Cf, CL, Cl, CU, min ε₁ (1 / U), hCf, hCL, hCl, lt_min hε₁ (by positivity), ?_⟩
  intro l Nr _ u M dd h t hs hg hh4 ht
  have hε : 0 < min ε₁ (1 / U) := lt_min hε₁ (by positivity)
  have hu := step_ge hε (min_le_right _ _) hs.large
  have hu1 : u₁ ≤ u := (hU ▸ le_max_left u₁ u₂).trans hu
  have hu2 : u₂ ≤ u := (hU ▸ le_max_right u₁ u₂).trans hu
  have hone : 1 ≤ u := by linarith
  have hT32 := step_clock hone
  obtain ⟨-, -, -, -, hs5, hs6, -⟩ := HS u hu2 Nr t ht
  have hex : ∀ m, ∃ (N : ℕ) (cell : Site l → ℕ) (net : Finset (Site l))
      (𝒬 : Site l → Finset (Finset (Site l))), m ≤ Nr → 0 < N ∧
        (5 * t m ≤ annH u M * N ∧ annH u M * N ≤ 8 * t m ∧ N ≤ l) ∧
        ChartFam Cf cρ h (t m) cell net 𝒬 ∧ (net.card : ℝ) ≤ Real.exp (14 * upT u) ∧
        (∀ x y, cell x = cell y → h * torusDist x y ≤ Real.exp (-(θ * t m / 32))) ∧
        ∀ x, Real.exp (-(θ * t m / 32)) ^ 2 / 100 ≤
          h ^ 2 * (Nat.card {y // cell y = cell x} : ℝ) := by
    intro m
    by_cases hm : m ≤ Nr
    · obtain ⟨h1, h2⟩ := step_sched hone ht m hm
      obtain ⟨N, cell, net, 𝒬, H⟩ := HC l u M dd h (t m) (hs.mono hε (min_le_left _ _)
        (by linarith)) hg hh4 h1 (by linarith)
      exact ⟨N, cell, net, 𝒬, fun _ => H⟩
    · exact ⟨0, fun _ => 0, ∅, fun _ => ∅, fun h => absurd h hm⟩
  choose N cell net 𝒬 H using hex
  obtain ⟨ι, hι, kk, S, h1, h2, h3, h4⟩ := HL l Nr u h cρ t cell net 𝒬 hu1 ht hs.base.mesh.1
    hs.base.mesh.2 hs.side.2 fun m hm => (H m hm).2.2.1
  refine ⟨ι, hι, kk, S, N, cell, net, 𝒬, h1, h2, h3, fun m hm => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := H m hm
  exact ⟨a1, a2, a3, a4, ⟨a5, a6⟩, h4 m hm⟩

/-! ### The operator of an interval off the event of the start -/

section Leg

variable {l n : ℕ} [NeZero l] {Ωs : Fin (n + 1) → Type}

/-- The node of a state is given by the native potential and the physical time, (15.4)
[eq:dictionary]. -/
private theorem step_node (g : GridNodes n) (u E h : ℝ) (n₀ k : ℕ)
    (H : Matrix (Site l) (Site l) ℂ) (ω : GridSpace (Site l) n Ωs) :
    nodePt g u n₀ k ω = (nativeX g (1 / u) n₀ k ω, physTime g h k - 2 * Real.log h) ∧
      nodeSt g u E n₀ H k ω =
        stateData' H E (1 / u) (nativeX g (1 / u) n₀ k ω, physTime g h k - 2 * Real.log h) := by
  have e : nodePt g u n₀ k ω = (nativeX g (1 / u) n₀ k ω, physTime g h k - 2 * Real.log h) := by
    unfold nodePt physTime
    rw [add_sub_cancel_right]
  exact ⟨e, by rw [← e]; unfold nodeSt; exact Eq.refl _⟩

/-- The root of a state of the domain is positive, and `G` is its resolvent,
§25.5 [sub:common-path-5]. -/
private theorem step_root {g : GridNodes n} {u E : ℝ} {n₀ k : ℕ}
    {H : Matrix (Site l) (Site l) ℂ} {ω : GridSpace (Site l) n Ωs}
    (h : nodePt g u n₀ k ω ∈ rootDomain' H E (1 / u)) :
    IsPositiveRoot (respHam' H (nativeX g (1 / u) n₀ k ω)) E (nodeSt g u E n₀ H k ω).β
        (nodeSt g u E n₀ H k ω).ν ∧
      (nodeSt g u E n₀ H k ω).G = (fieldPencil (respHam' H (nativeX g (1 / u) n₀ k ω)) E
        (nodeSt g u E n₀ H k ω).β (nodeSt g u E n₀ H k ω).ν)⁻¹ := by
  obtain ⟨q, hq⟩ := h.choose_spec
  have e : (nodeSt g u E n₀ H k ω).ν = h.choose := by
    unfold nodeSt stateData' rootField'
    exact dite_eq_left_of_eq_true (eq_true h)
  refine ⟨?_, by unfold nodeSt stateData' stateG' nodePt; exact Eq.refl _⟩
  rw [e]
  exact hq.1

/-- The response time of a state of the domain is positive. -/
private theorem step_y {g : GridNodes n} {u E : ℝ} {n₀ k : ℕ}
    {H : Matrix (Site l) (Site l) ℂ} {ω : GridSpace (Site l) n Ωs}
    (h : nodePt g u n₀ k ω ∈ rootDomain' H E (1 / u)) (x : Site l) :
    0 < (nodeSt g u E n₀ H k ω).y x := (step_root h).1.2.2 x

omit [NeZero l] in
/-- The rate `√((1+s)T/u) + (1+s)/√u` does not decrease in `s`. -/
private theorem step_dev_mono {u T s s' : ℝ} (hu : 0 ≤ u) (hT : 0 ≤ T) (h : s ≤ s') :
    legDev u T s ≤ legDev u T s' := by
  unfold legDev
  gcongr

/-- A matrix is bounded by the sum of its entries. -/
private theorem step_mass (U : Matrix (Site l) (Site l) ℂ) (v : Site l → ℂ) :
    ∑ a, ‖(U *ᵥ v) a‖ ^ 2 ≤ (∑ x, ∑ y, ‖U x y‖) ^ 2 * ∑ a, ‖v a‖ ^ 2 := by
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt (∑ a, ‖v a‖ ^ 2) := ⟨_, rfl⟩
  have hv : 0 ≤ ∑ a, ‖v a‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg _
  have hs2 : s ^ 2 = ∑ a, ‖v a‖ ^ 2 := by rw [hs, Real.sq_sqrt hv]
  have h1 : ∀ y, ‖v y‖ ≤ s := fun y => by
    rw [hs]
    exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun a => ‖v a‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ y))
  have h2 : ∀ x, ‖(U *ᵥ v) x‖ ≤ (∑ y, ‖U x y‖) * s := fun x => by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun y _ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (h1 y) (norm_nonneg _)
  calc ∑ a, ‖(U *ᵥ v) a‖ ^ 2 ≤ (∑ a, ‖(U *ᵥ v) a‖) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _
    _ ≤ ((∑ x, ∑ y, ‖U x y‖) * s) ^ 2 := by
        refine pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) ?_ 2
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun x _ => h2 x
    _ = _ := by rw [mul_pow, hs2]

/-- The hopping with a perturbation of §24.1 [sub:native-legs-1] is at most `(l²)²`. -/
private theorem step_base {ε κ u h E T σ : ℝ} {D : Site l → ℝ} (hs : NatScale ε l u h E T)
    (hT : 32 ≤ T) {H : Matrix (Site l) (Site l) ℂ} (hH : RealSym H)
    (hP : RowPert κ u h T σ (H - Anderson2D.hopping l) D) :
    BaseMat H 2 ((l : ℝ) ^ 2) := by
  refine ⟨hH, fun v => ?_⟩
  have hl : Real.exp (4 * T) ≤ (l : ℝ) :=
    hs.side.1.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hs.base.mesh.2)
  have hv : 0 ≤ ∑ a, ‖v a‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 := Stage.BorelJoinStep_hopping (l := l) v
  have h2 : ∑ a, ‖((H - Anderson2D.hopping l) *ᵥ v) a‖ ^ 2 ≤
      Real.exp (13 * T) ^ 2 * ∑ a, ‖v a‖ ^ 2 := by
    refine (step_mass _ v).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ?_ hP.total 2) hv)
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have key : ∑ a, ‖(H *ᵥ v) a‖ ^ 2 ≤ 2 * (∑ a, ‖(Anderson2D.hopping l *ᵥ v) a‖ ^ 2) +
      2 * ∑ a, ‖((H - Anderson2D.hopping l) *ᵥ v) a‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have e : (H *ᵥ v) x = (Anderson2D.hopping l *ᵥ v) x + ((H - Anderson2D.hopping l) *ᵥ v) x := by
      rw [Matrix.sub_mulVec, Pi.sub_apply, add_sub_cancel]
    rw [e]
    have h3 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ((Anderson2D.hopping l *ᵥ v) x)
      (((H - Anderson2D.hopping l) *ᵥ v) x)) 2
    nlinarith [sq_nonneg (‖(Anderson2D.hopping l *ᵥ v) x‖ -
      ‖((H - Anderson2D.hopping l) *ᵥ v) x‖)]
  have hsmall : 2 * 4 ^ 2 + 2 * Real.exp (13 * T) ^ 2 ≤ (((l : ℝ) ^ 2) ^ (2 : ℝ)) ^ 2 := by
    rw [Real.rpow_two, ← pow_mul, ← pow_mul]
    have e1 := pow_le_pow_left₀ (Real.exp_pos _).le hl 8
    have e2 : Real.exp (4 * T) ^ 8 = Real.exp (13 * T) ^ 2 * Real.exp (6 * T) := by
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
      push_cast
      ring_nf
    have e3 : 34 ≤ Real.exp (6 * T) := by linarith [Real.add_one_le_exp (6 * T)]
    have e4 : 1 ≤ Real.exp (13 * T) ^ 2 := one_le_pow₀ (Real.one_le_exp (by linarith))
    rw [e2] at e1
    norm_num
    nlinarith
  have h5 := mul_le_mul_of_nonneg_right hsmall hv
  linarith

variable [∀ k, MeasurableSpace (Ωs k)]

/-- A joint failure bound given the past bounds the probability of the event. -/
private theorem step_joint (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    {k₀ : ℕ} {B : Set (GridSpace (Site l) n Ωs)} {r : ℝ}
    (h : JointFailureBound (gridMeasure P) (gridPast k₀) B r) :
    gridMeasure P B ≤ ENNReal.ofReal r := by
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  have h1 := h Set.univ MeasurableSet.univ
  rwa [Set.univ_inter, measure_univ, mul_one] at h1

open Classical in
/-- The operator of the start on its event, and the hopping off the event, is known at the start,
with a crude bound whose power is a number. -/
private theorem step_startOp {κ ε εl CG Ck e u h E : ℝ} {c : LegLow} {k : ℕ} {m₀ : ℂ}
    {G : CellGrid l} {g : GridNodes n} {n₀ k₀ : ℕ}
    {H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ}
    {A : Set (GridSpace (Site l) n Ωs)} (hs : NatScale ε l u h E (upT u))
    (hA : LegStart κ εl CG c k Ck e m₀ G u h E (upT u) g n₀ k₀ H0 A) :
    StartOp 2 k₀ (fun ω => if ω ∈ A then H0 ω else Anderson2D.hopping l) := by
  have hu := hs.base.size
  have hT := step_clock hu
  refine ⟨Measurable.ite hA.meas.1 hA.meas.2 measurable_const, fun ω => ?_⟩
  dsimp only
  split_ifs with h
  · exact step_base hs hT (hA.base ω).1 (hA.pert ω h)
  · refine step_base hs hT Probe.realSym_hopping (κ := κ) (σ := 0) (D := 0) ?_
    rw [sub_self]
    refine ⟨⟨isHermitian_zero, fun _ _ => by simp⟩, ?_, fun x m _ _ _ => ?_, fun _ _ _ => rfl,
      fun _ => by simp, fun x y h => absurd rfl h⟩
    · simp only [Matrix.zero_apply, norm_zero, Finset.sum_const_zero]
      exact (Real.exp_pos _).le
    · simp only [Matrix.zero_apply, norm_zero, Finset.sum_const_zero]
      have := hs.base.mesh.1
      positivity

omit [NeZero l] [∀ k, MeasurableSpace (Ωs k)] in
/-- The mesh of the grid against a power of `l²`. -/
private theorem step_meshCond {γ Ng x N0 AF Dt Ag : ℝ} [NeZero l] {g : GridNodes n}
    (h : GridSizes l γ g Ng x N0 AF Dt) (hAF : max Ag 0 ≤ AF) : g.MeshCond ((l : ℝ) ^ 2) Ag := by
  obtain ⟨-, -, -, -, h2, h3, -⟩ := h
  have hl : 1 ≤ (l : ℝ) ^ 2 := one_le_pow₀ (Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne l)))
  have hAF0 : 0 ≤ AF := (le_max_right _ _).trans hAF
  have hAg : Ag ≤ AF := (le_max_left _ _).trans hAF
  unfold GridNodes.MeshCond at h3 ⊢
  calc g.mesh ≤ Ng ^ (-(2 * AF + 36)) := h3
    _ ≤ Ng ^ (-AF) := Real.rpow_le_rpow_of_exponent_le (hl.trans h2) (by linarith)
    _ ≤ ((l : ℝ) ^ 2) ^ (-AF) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) h2 (by linarith)
    _ ≤ ((l : ℝ) ^ 2) ^ (-Ag) := Real.rpow_le_rpow_of_exponent_le hl (by linarith)

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The conclusions at the nodes of an interval with the cap `b` at the start give the guards with
the cap `T`. -/
private theorem step_goodOn {p : GoodPar} {m₀ : ℂ} {κ CD e b u h E T : ℝ} {g : GridNodes n}
    {n₀ k₀ k₁ : ℕ} {H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ}
    {ω : GridSpace (Site l) n Ωs} (hu : 0 ≤ u) (hT : 0 ≤ T) (hCD : 0 ≤ CD)
    (hb : b + CD * legDev u T (physTime g h k₁ - physTime g h k₀) ≤ T)
    (H : ∀ j, k₀ ≤ j → j ≤ k₁ → LegTest p m₀ κ CD e b u h E T g n₀ k₀ H0 j ω) :
    GoodOn p m₀ (e + CD * Real.sqrt (T / u)) T g u E n₀ (H0 ω) k₀ k₁ ω := fun j h1 h2 => by
  obtain ⟨a1, a2, -⟩ := H j h1 h2
  refine ⟨a1, { a2 with cap := fun x z => (a2.cap x z).trans (le_trans ?_ hb) }⟩
  have h3 := step_dev_mono hu hT (sub_le_sub_right (step_time g h h2) (physTime g h k₀))
  linarith [mul_le_mul_of_nonneg_left h3 hCD]

end Leg

/-- The lists on an interval between two returns, §25.4 [sub:common-path-4]: from the entrance data
to the bound `.41H` at the end, off a set of probability `e^{−aT}`, for every list near a surviving
tile. -/
theorem entry_lists (κ C₁ α₁ CU CD a : ℝ) (p : GoodPar) (hp : 0 ∈ p.low) (hq : 0 ≤ p.q ∧ p.q < 1)
    (hk : 5 ≤ p.k) (hC₁ : 0 < C₁)
    (hα : 0 < α₁ ∧ α₁ ≤ 1 / 100) (hCD : 0 ≤ CD) : ∃ ε H₀ AF0 : ℝ, 0 < ε ∧ 1 ≤ H₀ ∧
    ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
      ∀ (l kt n Nu : ℕ) [NeZero l] [NeZero kt] (Ωs : Fin (n + 1) → Type)
        [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
        (u h E Ng x Ck e c₂ lo H CG Dt εl : ℝ) (c : LegLow) (k : ℕ) (m₀ : ℂ) (G : CellGrid l)
        (g : GridNodes n) (n₀ k₀ k₁ : ℕ) (kn : ℕ → ℕ) (Fa : TileIndex kt kt → Finset (Site l))
        (R : GridSpace (Site l) n Ωs → TileIndex kt kt → Matrix (Site l) (Site l) ℂ)
        (X : GridSpace (Site l) n Ωs → Finset (TileIndex kt kt)) (A : Set (GridSpace (Site l) n Ωs))
        (ι : Type) [Fintype ι] (kk : ι → ℕ) (S : ∀ i, Matrix (Site l) (Fin (kk i)) ℝ),
      NodeGrid ε l u h E (upT u) Ng x N0 AF Dt g n₀ → k₁ ≤ n → 1 ≤ Nu → kn 0 = k₀ → kn Nu = k₁ →
      (∀ i ≤ Nu, physTime g h (kn i) = physTime g h k₀ + i) → (∀ i, ProbList u (S i)) →
      (Fintype.card ι : ℝ) ≤ Real.exp (CU * upT u * Real.log u) → 0 < lo →
      Real.exp (-(upT u / 2)) ≤ lo → H₀ ≤ H →
      H ≤ (1 + Real.log u) ^ C₁ → Entry κ εl CG c k Ck e m₀ G u h E g n₀ k₀ Fa S c₂ lo H R X A →
      ∃ Bl : Set (GridSpace (Site l) n Ωs),
        gridMeasure P Bl ≤ ENNReal.ofReal (Real.exp (-(a * upT u))) ∧
        ListsOK κ CD e u h E g n₀ k₀ k₁ Fa S c₂ ((1 - α₁) ^ (2 * Nu) * lo) H p m₀ R X (A \ Bl) := by
  classical
  obtain ⟨Ag, ε, H₀, hε, hH₀, HL⟩ := lists_leg p hp hq hk 2 C₁ α₁ CU a hC₁ hα
  refine ⟨min ε 1, H₀, max Ag 0, lt_min hε one_pos, hH₀, fun AF hAF => ⟨0, ?_⟩⟩
  intro l kt n Nu _ _ Ωs _ P _ u h E Ng x Ck e c₂ lo H CG Dt εl c k m₀ G g n₀ k₀ k₁ kn Fa R X A ι _
    kk S hg h1n hNu hk0 hk1 hkn hS hcard hlo hloT hH hHu hA
  have hu := hg.scale.base.size
  have hT := step_clock hu
  have hs : NatScale ε l u h E (upT u) :=
    hg.scale.mono (lt_min hε one_pos) (min_le_left _ _) (by linarith)
  obtain ⟨hn0, -, hr, -⟩ := hA.leg.node
  have hr0 : 0 ≤ physTime g h k₀ := le_trans (by have := Real.log_nonneg hu; positivity) hr
  have hend : physTime g h k₁ ≤ upT u := (step_time g h h1n).trans_eq hg.last
  have hJ := HL l n Ωs P u h E (e + CD * Real.sqrt (upT u / u)) (upT u) lo c₂ H m₀ g n₀ k₀ k₁ Nu
    (fun ω => if ω ∈ A then tileOp (R ω) (X ω) else Anderson2D.hopping l) ι kk S kn hs
    (step_meshCond hg.sizes hAF) hn0 h1n hend hr0 hNu hk0 hk1 hkn (step_startOp hs hA.leg) hS hcard
    le_rfl hlo hloT hH hHu
  have h1 := step_joint P hJ
  refine ⟨_, h1, ?_⟩
  · rintro ω ⟨hω, hB⟩ b hb hL i hnear
    by_contra hno
    have e : (if ω ∈ A then tileOp (R ω) (X ω) else Anderson2D.hopping l) = tileOp (R ω) (X ω) :=
      ite_eq_left_of_eq_true _ _ (eq_true hω)
    refine hB ?_
    simp only [Set.mem_ofPred_eq, e]
    exact ⟨step_goodOn (H0 := fun ω => tileOp (R ω) (X ω)) (by linarith) (by linarith) hCD hb hL,
      i, hA.lists ω hω i hnear, hno⟩

/-- The rate `√((1+s)T/u) + (1+s)/√u` is small when `1 + s` is a multiple of `1 + log u`,
§25.4 [sub:common-path-4]. -/
private theorem step_dev_small (K η : ℝ) (hη : 0 < η) : ∃ u₀ : ℝ, 1 < u₀ ∧ ∀ u : ℝ, u₀ ≤ u →
    ∀ s : ℝ, 0 ≤ 1 + s → 1 + s ≤ K * (1 + Real.log u) → legDev u (upT u) s ≤ η := by
  obtain ⟨K', hK'⟩ : ∃ K', K' = |K| + 1 := ⟨_, rfl⟩
  have hK0 : 0 < K' := by rw [hK']; positivity
  obtain ⟨M, hM⟩ : ∃ M, M = max (128 * K' / η ^ 2) (2 * K' / η) := ⟨_, rfl⟩
  have hM0 : 0 < M := hM ▸ lt_max_of_lt_left (by positivity)
  obtain ⟨u₀, hu₀, H⟩ := step_large M 0.1 (by norm_num)
  refine ⟨u₀, hu₀, fun u hu s hs0 hs => ?_⟩
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have h1 := H u hu
  have hΛ : 0 ≤ 1 + Real.log u := by linarith [Real.log_nonneg hu1]
  have h2 : 1 + s ≤ K' / M * u ^ (0.1 : ℝ) := by
    calc 1 + s ≤ K' * (1 + Real.log u) :=
          hs.trans (mul_le_mul_of_nonneg_right (by rw [hK']; linarith [le_abs_self K]) hΛ)
      _ = K' / M * (M * (1 + Real.log u)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hM1 : 128 * K' / η ^ 2 ≤ M := hM ▸ le_max_left _ _
  have hM2 : 2 * K' / η ≤ M := hM ▸ le_max_right _ _
  have h9 : u ^ (0.1 : ℝ) * u ^ (0.9 : ℝ) = u := by
    rw [← Real.rpow_add hu0]; norm_num
  have p1 : Real.sqrt ((1 + s) * upT u / u) ≤ η / 2 := by
    rw [Real.sqrt_le_left (by positivity), div_le_iff₀ hu0]
    have h3 : 32 * (K' / M) ≤ (η / 2) ^ 2 := by
      rw [div_le_iff₀ (by positivity)] at hM1
      rw [mul_div_assoc', div_le_iff₀ hM0]
      linarith
    calc (1 + s) * upT u ≤ K' / M * u ^ (0.1 : ℝ) * (32 * u ^ (0.9 : ℝ)) :=
          mul_le_mul_of_nonneg_right h2
            (mul_nonneg (by norm_num) (Real.rpow_nonneg hu0.le _))
      _ = 32 * (K' / M) * (u ^ (0.1 : ℝ) * u ^ (0.9 : ℝ)) := by ring
      _ ≤ (η / 2) ^ 2 * u := by rw [h9]; exact mul_le_mul_of_nonneg_right h3 hu0.le
  have p2 : (1 + s) / Real.sqrt u ≤ η / 2 := by
    rw [div_le_iff₀ (Real.sqrt_pos.2 hu0)]
    have h3 : K' / M ≤ η / 2 := by
      rw [div_le_iff₀ hη] at hM2
      rw [div_le_iff₀ hM0]
      linarith
    have h4 : u ^ (0.1 : ℝ) ≤ Real.sqrt u := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
    exact h2.trans (mul_le_mul h3 h4 (by positivity) (by positivity))
  unfold legDev
  linarith

/-- The lists on the first interval, §25.4 [sub:common-path-4]: from the warm host at `s_w` through
`s₁ = 80 log u` to the first return. The constants `C₁, c₂, lo` are chosen after the count `c'` of
(17.3) [eq:W3] and the bound `Y` of `y`. -/
theorem first_lists (κ Y c' α₁ CU CD a : ℝ) (p : GoodPar) (hp : 0 ∈ p.low) (hq : 0 ≤ p.q ∧ p.q < 1)
    (hk : 5 ≤ p.k) (hY : 1 ≤ Y)
    (hc : 0 < c') (hα : 0 < α₁ ∧ α₁ ≤ 1 / 100) (hCD : 0 ≤ CD) :
    ∃ C₁ c₂ lo ε AF0 : ℝ, 0 < C₁ ∧ 0 < c₂ ∧ 0 < lo ∧ 0 < ε ∧ ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
      ∀ (l kt n Nu : ℕ) [NeZero l] [NeZero kt] (Ωs : Fin (n + 1) → Type)
        [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
        (u h E Ng x Ck e CG Dt εl : ℝ) (c : LegLow) (k : ℕ) (m₀ : ℂ) (G : CellGrid l)
        (g : GridNodes n) (n₀ kw k₁ : ℕ) (kn : ℕ → ℕ) (Fa : TileIndex kt kt → Finset (Site l))
        (R : GridSpace (Site l) n Ωs → TileIndex kt kt → Matrix (Site l) (Site l) ℂ)
        (A : Set (GridSpace (Site l) n Ωs)) (ι : Type) [Fintype ι] (kk : ι → ℕ)
        (S : ∀ i, Matrix (Site l) (Fin (kk i)) ℝ),
      let st := fun ω => nodeSt g u E n₀ (tileOp (R ω) Finset.univ) kw ω
      NodeGrid ε l u h E (upT u) Ng x N0 AF Dt g n₀ → k₁ ≤ n → 1 ≤ Nu → kn Nu = k₁ →
      physTime g h kw = 60 * Real.log u → (∀ i ≤ Nu, physTime g h (kn i) = 80 * Real.log u + i) →
      (∀ i, ProbList u (S i)) → (Fintype.card ι : ℝ) ≤ Real.exp (CU * upT u * Real.log u) →
      LegStart κ εl CG c k Ck e m₀ G u h E (upT u) g n₀ kw (fun ω => tileOp (R ω) Finset.univ) A →
      (∀ ω ∈ A, (∀ x, Y⁻¹ ≤ (st ω).y x ∧ (st ω).y x ≤ Y) ∧ ∀ i, GramCount (st ω) (S i) c') →
      ∃ Bl : Set (GridSpace (Site l) n Ωs),
        gridMeasure P Bl ≤ ENNReal.ofReal (Real.exp (-(a * upT u))) ∧
        ListsOK κ CD e u h E g n₀ kw k₁ Fa S c₂ ((1 - α₁) ^ (2 * Nu) * lo)
          ((1 + Real.log u) ^ C₁) p m₀ R (fun _ => Finset.univ) (A \ Bl) := by
  classical
  obtain ⟨C₁, c₂, lo, Ag, ε, hC₁, hc₂, hlo, hε, HL⟩ := lists_first p hp hq hk 2 (2 * Y) c' α₁ CU a
    (by linarith) hc hα
  obtain ⟨u₁, hu₁, HD⟩ := step_dev_small 21 (Real.log 2 / (CD + 1))
    (div_pos (Real.log_pos one_lt_two) (by linarith))
  have hu₁0 : 0 < u₁ := by linarith
  have hε' : 0 < min ε (1 / u₁) := lt_min hε (by positivity)
  refine ⟨C₁, c₂, lo, min ε (1 / u₁), max Ag 0, hC₁, hc₂, hlo, hε', fun AF hAF => ⟨0, ?_⟩⟩
  intro l kt n Nu _ _ Ωs _ P _ u h E Ng x Ck e CG Dt εl c k m₀ G g n₀ kw k₁ kn Fa R A ι _
    kk S st hg h1n hNu hk1 hkw hkn hS hcard hA hyG
  have hu := hg.scale.base.size
  have hT := step_clock hu
  have hΛ := Real.log_nonneg hu
  have hs : NatScale ε l u h E (upT u) :=
    hg.scale.mono hε' (min_le_left _ _) (by linarith)
  have hu1 := step_ge hε' (min_le_right _ _) hg.scale.large
  have hn0 := hA.node.1
  have hend : physTime g h k₁ ≤ upT u := (step_time g h h1n).trans_eq hg.last
  have h01 : kn 0 ≤ k₁ := by
    by_contra hno
    have h1 := step_time g h (not_le.1 hno).le
    have h2 := hkn 0 (Nat.zero_le _)
    have h3 := hkn Nu le_rfl
    rw [hk1] at h3
    have h4 : (1 : ℝ) ≤ Nu := Nat.one_le_cast.2 hNu
    rw [h3, h2] at h1
    push_cast at h1
    linarith
  have hJ := HL l n Ωs P u h E (e + CD * Real.sqrt (upT u / u)) (upT u) m₀ g n₀ kw k₁ Nu
    (fun ω => if ω ∈ A then tileOp (R ω) Finset.univ else Anderson2D.hopping l) ι kk S kn hs
    (step_meshCond hg.sizes hAF) hn0 h1n hend hkw hNu hk1 hkn (step_startOp hs hA) hS hcard
    le_rfl
  have h1 := step_joint P hJ
  refine ⟨_, h1, ?_⟩
  rintro ω ⟨hω, hB⟩ b hb hL i hnear
  by_contra hno
  have e : (if ω ∈ A then tileOp (R ω) Finset.univ else Anderson2D.hopping l) =
      tileOp (R ω) Finset.univ := ite_eq_left_of_eq_true _ _ (eq_true hω)
  refine hB ?_
  simp only [Set.mem_ofPred_eq, e]
  obtain ⟨hy, hG⟩ := hyG ω hω
  refine ⟨hG, step_goodOn (H0 := fun ω => tileOp (R ω) Finset.univ) (by linarith) (by linarith) hCD
    hb hL, fun j hj1 hj2 z => ?_, i, hno⟩
  -- the change of the response time on the short prefix
  obtain ⟨a1, -, -, a4⟩ := hL j hj1 (hj2.trans h01)
  have b1 : 0 < (nodeSt g u E n₀ (tileOp (R ω) Finset.univ) kw ω).y z :=
    (inv_pos.2 (by linarith)).trans_le (hy z).1
  have b2 := step_y a1 z
  have b3 : CD * legDev u (upT u) (physTime g h j - physTime g h kw) ≤ Real.log 2 := by
    have h2 := step_time g h hj2
    rw [hkn 0 (Nat.zero_le _)] at h2
    push_cast at h2
    have h3 := HD u hu1 (20 * Real.log u) (by linarith) (by linarith)
    have h4 := step_dev_mono (u := u) (T := upT u) (by linarith) (by linarith)
      (show physTime g h j - physTime g h kw ≤ 20 * Real.log u by rw [hkw]; linarith)
    have h5 : CD * legDev u (upT u) (physTime g h j - physTime g h kw) ≤
        CD * (Real.log 2 / (CD + 1)) := mul_le_mul_of_nonneg_left (h4.trans h3) hCD
    refine h5.trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    linarith [Real.log_pos one_lt_two]
  obtain ⟨b4, b5⟩ := abs_le.1 ((a4 z).trans b3)
  constructor
  · have h2 : (nodeSt g u E n₀ (tileOp (R ω) Finset.univ) kw ω).y z ≤
        2 * (nodeSt g u E n₀ (tileOp (R ω) Finset.univ) j ω).y z := by
      rw [← Real.log_le_log_iff b1 (by positivity), Real.log_mul two_ne_zero b2.ne']
      linarith
    have h3 := (hy z).1
    rw [mul_inv]
    linarith
  · have h2 : (nodeSt g u E n₀ (tileOp (R ω) Finset.univ) j ω).y z ≤
        2 * (nodeSt g u E n₀ (tileOp (R ω) Finset.univ) kw ω).y z := by
      rw [← Real.log_le_log_iff b2 (by positivity), Real.log_mul two_ne_zero b1.ne']
      linarith
    have h3 := (hy z).2
    linarith

/-! ### The tests at the end of an interval -/

/-- The tests at the end `t` of an interval for the surviving tiles `X`, §25.4 [sub:common-path-4]
and §25.5 [sub:common-path-5]: the state with the logarithm `αt/2` of the entries, the native
potential, the sources on two sites and on the eligible components, the chart event, the values of
the increment from `θt` on the cells, and the retained span of the lists near a surviving tile. -/
structure step_Tests {l kt n N : ℕ} [NeZero l] [NeZero kt] [NeZero N] {Ωs : Fin (n + 1) → Type}
    {ι : Type} (p : GoodPar) (m₀ : ℂ) (e κ α θ : ℝ) (m : ℕ) (C : ℕ → ℝ)
    (u M dd h t Cc c₂ lo H : ℝ) (g : GridNodes n) (n₀ ka k₁ : ℕ)
    (Fa : TileIndex kt kt → Finset (Site l)) (cell : Site l → ℕ) (net : Finset (Site l))
    {kk : ι → ℕ} (S : ∀ i, Matrix (Site l) (Fin (kk i)) ℝ)
    (R : TileIndex kt kt → Matrix (Site l) (Site l) ℂ) (B : TileIndex kt kt → ℝ)
    (X : Finset (TileIndex kt kt)) (ω : GridSpace (Site l) n Ωs) : Prop where
  /-- The point lies in the domain of the positive root. -/
  dom : nodePt g u n₀ k₁ ω ∈ rootDomain' (tileOp R X) (4 - dd) (1 / u)
  /-- The guards of the state. -/
  good : StateGood p m₀ e (α * t / 2) (nodeSt g u (4 - dd) n₀ (tileOp R X) k₁ ω)
  /-- The native potential. -/
  native : LocalGood h (u ^ κ) 0 (u ^ κ) (nativeX g (1 / u) n₀ k₁ ω)
  /-- The sources on two sites. -/
  sites : ∀ z y, SourceFirst (nodeSt g u (4 - dd) n₀ (tileOp R X) k₁ ω) (Real.exp (-(t / 150))) m C
    (siteCol z) y
  /-- The chart event. -/
  charts : ChartsGood N Cc u M dd net (nativeX g (1 / u) n₀ k₁ ω)
  /-- The guard on the cells. -/
  cells : ∀ x, |∑ y, if cell y = cell x then
      nativeX g (1 / u) n₀ k₁ ω y - nativeX g (1 / u) n₀ ka ω y else 0| ≤
    h ^ 2 * Real.exp (-(7 * θ * t / 16)) * (Nat.card {y // cell y = cell x} : ℝ)
  /-- The sources in the range of the residual of an eligible component. -/
  comps : ∀ P, EligComp u h t Fa B X P → ∀ (N : ℕ) (M : Matrix (Site l) (Fin N) ℝ) (y : Site l),
    SourceFirst (nodeSt g u (4 - dd) n₀ (tileOp R X) k₁ ω) (Real.exp (-(t / 150))) m C
      ((tilePt R P).map Complex.re * M) y
  /-- The lists near a surviving tile. -/
  lists : ∀ i, NearList h (upT u) Fa X (S i) →
    SpanOK (nodeSt g u (4 - dd) n₀ (tileOp R X) k₁ ω) (S i) c₂ lo (0.41 * H)

/-- The bounds (24.6) [eq:G62] see a coefficient matrix only through its range: they pass from `W`
to `WM`. -/
private theorem step_source_mul {l : ℕ} [NeZero l] {d : RespData l} {ϖ : ℝ} {m : ℕ} {S : ℕ → ℝ}
    {N N' : ℕ} {W : Matrix (Site l) (Fin N) ℝ} {x : Site l} (h : SourceFirst d ϖ m S W x)
    (M : Matrix (Fin N) (Fin N') ℝ) : SourceFirst d ϖ m S (W * M) x := by
  have e₀ : toC (W * M) = toC W * toC M := Matrix.map_mul (f := Complex.ofRealHom)
  have e : ∀ z, toC (W * M) *ᵥ z = toC W *ᵥ (toC M *ᵥ z) := fun z => by
    rw [mulVec_mulVec, e₀]
  have e' : ∀ z a, srcVec (W * M) x z a = srcVec W x (toC M *ᵥ z) a := fun z a => by
    unfold srcVec
    rw [e]
  unfold SourceFirst at h ⊢
  intro F i z a
  obtain ⟨h1, h2⟩ := h i (toC M *ᵥ z) a
  refine ⟨fun j hj A hA => ?_, fun j hj hjm z' a' => ?_⟩
  · have := h1 j hj A hA
    simpa only [F, e, e'] using this
  · have := h2 j hj hjm (toC M *ᵥ z') a'
    simpa only [F, e, e'] using this

section Meas

variable {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}

/-- A set that depends on a random finite set is measurable when it is so for each value. -/
private theorem step_meas_set {Ω α : Type*} [Finite α] {mΩ : MeasurableSpace Ω}
    {X : Ω → Finset α} (hX : ∀ S, MeasurableSet {ω | X ω = S})
    {Q : Finset α → Ω → Prop} (hQ : ∀ S, MeasurableSet {ω | Q S ω}) :
    MeasurableSet {ω | Q (X ω) ω} := by
  have e : {ω | Q (X ω) ω} = ⋃ S, {ω | X ω = S} ∩ {ω | Q S ω} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨X ω, rfl, h⟩, by rintro ⟨S, rfl, h⟩; exact h⟩
  rw [e]
  exact MeasurableSet.iUnion fun S => (hX S).inter (hQ S)

omit [NeZero kt] in
/-- The operator with the residual of a fixed set of tiles is known at the start,
§25.5 [sub:common-path-5]. -/
private theorem step_pt {mp : MeasurableSpace (GridSpace (Site l) n Ωs)}
    {R : GridSpace (Site l) n Ωs → TileIndex kt kt → Matrix (Site l) (Site l) ℂ}
    (hR : ∀ a, Measurable[mp] fun ω => R ω a) (S : Finset (TileIndex kt kt)) :
    (Measurable[mp] fun ω => tilePt (R ω) S) ∧ Measurable[mp] fun ω => tileOp (R ω) S := by
  have h1 : ∀ x z, Measurable[mp] fun ω => tilePt (R ω) S x z := fun x z => by
    have e : (fun ω => tilePt (R ω) S x z) = fun ω => ∑ a ∈ S, R ω a x z := by
      funext ω
      rw [tilePt, Matrix.sum_apply]
    rw [e]
    exact Finset.measurable_sum S fun a _ =>
      (measurable_pi_apply z).comp ((measurable_pi_apply x).comp (hR a))
  refine ⟨Measurable.of_eval fun x => Measurable.of_eval fun z => h1 x z,
    Measurable.of_eval fun x => Measurable.of_eval fun z => ?_⟩
  have e : (fun ω => tileOp (R ω) S x z) =
      fun ω => Anderson2D.hopping l x z - tilePt (R ω) S x z := by
    funext ω
    rw [show tileOp (R ω) S = Anderson2D.hopping l - tilePt (R ω) S from rfl, Matrix.sub_apply]
  rw [e]
  exact (h1 x z).const_sub _

variable [∀ k, MeasurableSpace (Ωs k)]

omit [NeZero l] in
/-- The native potential at a node is known in the past of the node, §25.5 [sub:common-path-5]. -/
private theorem step_native (g : GridNodes n) (γ : ℝ) {n₀ k : ℕ} (hk : n₀ ≤ k) :
    Measurable[gridPast k] (nativeX g γ n₀ k : GridSpace (Site l) n Ωs → Site l → ℝ) := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k
  refine Measurable.of_eval fun x => ?_
  exact ((measurable_pi_apply x).comp
      (Stage.stp_gridX_measurable (Ωs := Ωs) (l := l) g γ (le_refl k))).sub
    ((measurable_pi_apply x).comp (Stage.stp_gridX_measurable (Ωs := Ωs) (l := l) g γ hk))

variable {κ Ca u h T : ℝ} {μ : Measure (GridSpace (Site l) n Ωs)}
  {Aw : Set (GridSpace (Site l) n Ωs)} {Fa : TileIndex kt kt → Finset (Site l)}
  {R : GridSpace (Site l) n Ωs → TileIndex kt kt → Matrix (Site l) (Site l) ℂ}
  {BA : GridSpace (Site l) n Ωs → TileIndex kt kt → ℝ} {kw : ℕ}

/-- The eligible components of a fixed set of tiles are known at the start. -/
private theorem step_elig (hR : TileSum (gridPast kw) μ κ Ca u h T Aw Fa R BA) (t : ℝ)
    (X S : Finset (TileIndex kt kt)) :
    MeasurableSet[gridPast kw] {ω | EligComp u h t Fa (actCh Aw R BA ω) X S} := by
  classical
  have hm := hR.meas
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast kw
  have hact : ∀ a, Measurable[gridPast kw] fun ω => actCh Aw R BA ω a := fun a => by
    unfold actCh
    have h1 := (hm.2 a).1
    have e : {ω | R ω a ≠ 0} = ⋃ x, ⋃ z, {ω | R ω a x z ≠ 0} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro hne
        by_contra hc
        push Not at hc
        exact hne (Matrix.ext hc)
      · rintro ⟨x, z, hxz⟩ h0
        exact hxz (by rw [h0, Matrix.zero_apply])
    have h3 : MeasurableSet[gridPast kw] {ω | R ω a ≠ 0} := by
      rw [e]
      exact MeasurableSet.iUnion fun x => MeasurableSet.iUnion fun z =>
        (((measurable_pi_apply z).comp ((measurable_pi_apply x).comp h1))
          (measurableSet_singleton 0)).compl
    exact Measurable.ite (hm.1.inter h3) (hm.2 a).2 measurable_const
  exact (MeasurableSet.const _).inter
    (measurableSet_le (Finset.measurable_sum S fun a _ => hact a) measurable_const)

/-- The operator with the residual of the surviving tiles is real symmetric,
§25.4 [sub:common-path-4]. -/
private theorem step_real (hR : TileSum (gridPast kw) μ κ Ca u h T Aw Fa R BA) (hu : 1 ≤ u)
    (hκ : 0 ≤ κ) (X : Finset (TileIndex kt kt)) (ω : GridSpace (Site l) n Ωs) :
    RealSym (tileOp (R ω) X) := by
  have h1 := (tilePt_size hR hu hκ ω X).1
  have h3 : RealSym (Anderson2D.hopping l) := Probe.realSym_hopping
  refine ⟨h3.1.sub h1.1, fun x z => ?_⟩
  rw [show tileOp (R ω) X = Anderson2D.hopping l - tilePt (R ω) X from rfl, Matrix.sub_apply,
    Complex.sub_im, h1.2 x z, h3.2 x z, sub_zero]

/-- The success of a fixed component is known at the node, also off the domain of the root,
§25.5 [sub:common-path-5]. -/
private theorem step_ok (hR : TileSum (gridPast kw) μ κ Ca u h T Aw Fa R BA) (hu : 1 ≤ u)
    (hκ : 0 ≤ κ) (E θ t : ℝ) (g : GridNodes n) {n₀ k₁ : ℕ} (hn : n₀ ≤ k₁) (hk : kw ≤ k₁)
    (X P : Finset (TileIndex kt kt)) :
    MeasurableSet[gridPast k₁] {ω | okAt u h E θ t g n₀ k₁ Fa R ω X P} := by
  have hpt := fun S => step_pt (fun a => (hR.meas.2 a).1) S
  have h1 := (stateDat_node g (by linarith : 0 < u) E hn hk (hpt X).2
    (step_real hR hu hκ X)).2.2.2.1
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k₁
  exact stateDat_success (d := fun ω => nodeSt g u E n₀ (tileOp (R ω) X) k₁ ω) h1
    ((hpt P).1.mono (gridPast_mono hk) le_rfl) (tileReg Fa P) θ t (-(2 * Real.log h))

/-- The tests at the end of an interval for a fixed set of tiles are known at the node. -/
private theorem step_event {N : ℕ} [NeZero N] {ι : Type} [Finite ι]
    (hR : TileSum (gridPast kw) μ κ Ca u h T Aw Fa R BA) (hu : 1 ≤ u) (hκ : 0 ≤ κ) (p : GoodPar)
    (m₀ : ℂ) (e α θ : ℝ) (m : ℕ) (C : ℕ → ℝ) {M dd t Cc c₂ lo H : ℝ} (hCc : 0 < Cc) (hM : 0 < M)
    (g : GridNodes n) {n₀ ka k₁ : ℕ} (hn : n₀ ≤ ka) (hka : ka ≤ k₁) (hkw : kw ≤ k₁)
    (cell : Site l → ℕ) (net : Finset (Site l)) {kk : ι → ℕ}
    (S : ∀ i, Matrix (Site l) (Fin (kk i)) ℝ) (X : Finset (TileIndex kt kt)) :
    MeasurableSet[gridPast k₁] {ω | step_Tests (N := N) p m₀ e κ α θ m C u M dd h t Cc c₂ lo H g n₀
      ka k₁ Fa cell net S (R ω) (actCh Aw R BA ω) X ω} := by
  classical
  have hu0 : 0 < u := by linarith
  have hn1 : n₀ ≤ k₁ := hn.trans hka
  have hpt := fun S => step_pt (fun a => (hR.meas.2 a).1) S
  have hH := (hpt X).2
  have hr := step_real hR hu hκ X
  have hX₁ := step_native (l := l) (Ωs := Ωs) g (1 / u) hn1
  have hXa := (step_native (l := l) (Ωs := Ωs) g (1 / u) hn).mono (gridPast_mono hka) le_rfl
  have hgood := stateGood_meas g hu0 (4 - dd) e (α * t / 2) p m₀ hn1 hkw hH hr
  have hsrc := fun z => sourceFirst_meas g hu0 (4 - dd) (Real.exp (-(t / 150))) m C hn1 hkw
    hH hr (measurable_const (a := siteCol (l := l) z))
  have hspan := fun i => spanMeas_ok g hu0 (4 - dd) c₂ lo (0.41 * H) hn1 hkw hH hr (S i)
  -- the coefficient matrix of a component, with its columns numbered
  let ix : Fin (Fintype.card (Site l)) ≃ Site l := (Fintype.equivFin _).symm
  let I₀ : Matrix (Site l) (Fin (Fintype.card (Site l))) ℝ := fun x j => if x = ix j then 1 else 0
  have hI : I₀ * I₀ᵀ = 1 := by
    ext x y
    refine (Matrix.mul_apply).trans ((ix.sum_comp fun z => (if x = z then (1 : ℝ) else 0) *
      (if y = z then 1 else 0)).trans ?_)
    simp [Matrix.one_apply]
  have hWm : ∀ P : Finset (TileIndex kt kt),
      Measurable[gridPast kw] fun ω => (tilePt (R ω) P).map Complex.re * I₀ := fun P => by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast kw
    have hP : Measurable fun ω => tilePt (R ω) P := (hpt P).1
    refine Measurable.of_eval_matrix _ fun x j => ?_
    simp only [Matrix.mul_apply, Matrix.map_apply]
    exact Finset.measurable_sum _ fun z _ =>
      (Complex.measurable_re.comp hP.eval_matrix).mul_const _
  have hcomp := fun P => sourceFirst_meas g hu0 (4 - dd) (Real.exp (-(t / 150))) m C hn1 hkw hH hr
    (hWm P)
  have helig := fun P => gridPast_mono hkw _ (step_elig hR t X P)
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k₁
  have hloc : MeasurableSet {ω : GridSpace (Site l) n Ωs |
      LocalGood h (u ^ κ) 0 (u ^ κ) (nativeX g (1 / u) n₀ k₁ ω)} :=
    hX₁ (localGood_closed h (u ^ κ) 0 (u ^ κ)).measurableSet
  have hcharts : MeasurableSet {ω : GridSpace (Site l) n Ωs |
      ChartsGood N Cc u M dd net (nativeX g (1 / u) n₀ k₁ ω)} :=
    hX₁ (chartsGood_closed hCc hu0 hM net).measurableSet
  have hcells : MeasurableSet {ω : GridSpace (Site l) n Ωs | ∀ x, |∑ y, if cell y = cell x then
      nativeX g (1 / u) n₀ k₁ ω y - nativeX g (1 / u) n₀ ka ω y else 0| ≤
      h ^ 2 * Real.exp (-(7 * θ * t / 16)) * (Nat.card {y // cell y = cell x} : ℝ)} := by
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun x => measurableSet_le ?_ measurable_const
    refine continuous_abs.measurable.comp (Finset.measurable_sum _ fun y _ => ?_)
    split_ifs
    · exact ((measurable_pi_apply y).comp hX₁).sub ((measurable_pi_apply y).comp hXa)
    · exact measurable_const
  have e : {ω | step_Tests (N := N) p m₀ e κ α θ m C u M dd h t Cc c₂ lo H g n₀ ka k₁ Fa cell net S
      (R ω) (actCh Aw R BA ω) X ω} =
      {ω | nodePt g u n₀ k₁ ω ∈ rootDomain' (tileOp (R ω) X) (4 - dd) (1 / u) ∧
          StateGood p m₀ e (α * t / 2) (nodeSt g u (4 - dd) n₀ (tileOp (R ω) X) k₁ ω)} ∩
        {ω | LocalGood h (u ^ κ) 0 (u ^ κ) (nativeX g (1 / u) n₀ k₁ ω)} ∩
        (⋂ z, {ω | nodePt g u n₀ k₁ ω ∈ rootDomain' (tileOp (R ω) X) (4 - dd) (1 / u) ∧
          ∀ x, SourceFirst (nodeSt g u (4 - dd) n₀ (tileOp (R ω) X) k₁ ω)
            (Real.exp (-(t / 150))) m C (siteCol z) x}) ∩
        {ω | ChartsGood N Cc u M dd net (nativeX g (1 / u) n₀ k₁ ω)} ∩
        {ω | ∀ x, |∑ y, if cell y = cell x then
          nativeX g (1 / u) n₀ k₁ ω y - nativeX g (1 / u) n₀ ka ω y else 0| ≤
          h ^ 2 * Real.exp (-(7 * θ * t / 16)) * (Nat.card {y // cell y = cell x} : ℝ)} ∩
        (⋂ P, ({ω | EligComp u h t Fa (actCh Aw R BA ω) X P}ᶜ ∪
          {ω | nodePt g u n₀ k₁ ω ∈ rootDomain' (tileOp (R ω) X) (4 - dd) (1 / u) ∧
          ∀ x, SourceFirst (nodeSt g u (4 - dd) n₀ (tileOp (R ω) X) k₁ ω)
            (Real.exp (-(t / 150))) m C ((tilePt (R ω) P).map Complex.re * I₀) x})) ∩
        (⋂ (i : ι) (_ : NearList h (upT u) Fa X (S i)),
          {ω | nodePt g u n₀ k₁ ω ∈ rootDomain' (tileOp (R ω) X) (4 - dd) (1 / u) ∧
            SpanOK (nodeSt g u (4 - dd) n₀ (tileOp (R ω) X) k₁ ω) (S i) c₂ lo (0.41 * H)}) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff,
      Set.mem_ofPred_eq]
    constructor
    · intro hT
      refine ⟨⟨⟨⟨⟨⟨⟨hT.dom, hT.good⟩, hT.native⟩, fun z => ⟨hT.dom, hT.sites z⟩⟩, hT.charts⟩,
        hT.cells⟩, fun P => ?_⟩, fun i hi => ⟨hT.dom, hT.lists i hi⟩⟩
      by_cases hP : EligComp u h t Fa (actCh Aw R BA ω) X P
      · exact Or.inr ⟨hT.dom, hT.comps P hP _ I₀⟩
      · exact Or.inl hP
    · rintro ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
      refine ⟨h1, h2, h3, fun z => (h4 z).2, h5, h6, fun P hP N' M' y => ?_,
        fun i hi => (h8 i hi).2⟩
      have h9 := ((h7 P).resolve_left fun h => h hP).2 y
      have h10 := step_source_mul h9 (I₀ᵀ * M')
      rwa [Matrix.mul_assoc, ← Matrix.mul_assoc I₀, hI, Matrix.one_mul] at h10
  rw [e]
  exact (((((hgood.inter hloc).inter (MeasurableSet.iInter hsrc)).inter hcharts).inter hcells).inter
    (MeasurableSet.iInter fun P => (helig P).compl.union (hcomp P))).inter
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => hspan i)

end Meas

/-! ### Sizes on one interval -/

/-- The logarithm of the entries on one interval, (24.2) [eq:G60]: it is at most `αt/2` at the end
`t`, when `r ≤ εt`, `log u = o(t)` and `T ≤ εu`. -/
private theorem step_cap (K₁ K₂ K₃ CD α : ℝ) (hK₂ : 0 ≤ K₂) (hCD : 0 ≤ CD) (hα : 0 < α) :
    ∃ ε U : ℝ, 0 < ε ∧ 1 < U ∧ ∀ u r t : ℝ, U ≤ u → upT u ≤ ε * u → u ^ (0.00016 : ℝ) ≤ t →
      0 ≤ r → r ≤ ε * t →
      K₁ + K₂ * r + K₃ * Real.log u + CD * legDev u (upT u) (t - r) ≤ α * t / 2 := by
  obtain ⟨U, hU, H⟩ := step_large (8 * (|K₁| + |K₃|) / α) 0.00016 (by norm_num)
  obtain ⟨η, hη⟩ : ∃ η, η = min 1 (α / (32 * (CD + 1))) := ⟨_, rfl⟩
  have hη0 : 0 < η := hη ▸ lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := hη ▸ min_le_left _ _
  have hη2 : CD * (4 * η) ≤ α / 8 := by
    have h1 : η ≤ α / (32 * (CD + 1)) := hη ▸ min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  obtain ⟨ε, h0, e1, e2, e3⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ η ^ 2 / 32 ∧ K₂ * ε ≤ α / 8 ∧ ε ≤ 1 := by
    refine ⟨min (η ^ 2 / 32) (min (α / (8 * (K₂ + 1))) 1), by positivity, min_le_left _ _, ?_, ?_⟩
    · have h1 : min (η ^ 2 / 32) (min (α / (8 * (K₂ + 1))) 1) ≤ α / (8 * (K₂ + 1)) :=
        (min_le_right _ _).trans (min_le_left _ _)
      rw [le_div_iff₀ (by positivity)] at h1
      have h2 : 0 ≤ min (η ^ 2 / 32) (min (α / (8 * (K₂ + 1))) 1) := by positivity
      nlinarith
    · exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε, max U (4 / η ^ 2), h0, lt_max_of_lt_left hU, fun u r t hu hT ht hr0 hr => ?_⟩
  have huU : U ≤ u := (le_max_left _ _).trans hu
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have ht1 : 1 ≤ t := (Real.one_le_rpow hu1 (by norm_num)).trans ht
  have hΛ := Real.log_nonneg hu1
  have hT32 := step_clock hu1
  have p1 : K₁ + K₃ * Real.log u ≤ α / 8 * t := by
    have h1 := (H u huU).trans ht
    have h2 : K₁ + K₃ * Real.log u ≤ (|K₁| + |K₃|) * (1 + Real.log u) := by
      nlinarith [le_abs_self K₁, mul_le_mul_of_nonneg_right (le_abs_self K₃) hΛ, abs_nonneg K₃,
        mul_nonneg (abs_nonneg K₁) hΛ]
    have h3 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ α / 8 by positivity)
    have e : α / 8 * (8 * (|K₁| + |K₃|) / α * (1 + Real.log u)) =
        (|K₁| + |K₃|) * (1 + Real.log u) := by field_simp
    linarith
  have p2 : K₂ * r ≤ α / 8 * t := by
    calc K₂ * r ≤ K₂ * (ε * t) := mul_le_mul_of_nonneg_left hr hK₂
      _ = K₂ * ε * t := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right e2 (by linarith)
  have p3 : legDev u (upT u) (t - r) ≤ 4 * η * t := by
    have h1 : Real.sqrt ((1 + (t - r)) * upT u / u) ≤ η * t := by
      rw [Real.sqrt_le_left (by positivity), div_le_iff₀ hu0]
      have h2 : (1 + (t - r)) * upT u ≤ 2 * t * (η ^ 2 / 32 * u) :=
        mul_le_mul (by linarith) (hT.trans (mul_le_mul_of_nonneg_right e1 hu0.le)) (by linarith)
          (by linarith)
      have h3 : t * (η ^ 2 * u) ≤ t * t * (η ^ 2 * u) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      nlinarith [mul_nonneg (sq_nonneg η) hu0.le]
    have h2 : (1 + (t - r)) / Real.sqrt u ≤ 2 * η * t := by
      rw [div_le_iff₀ (Real.sqrt_pos.2 hu0)]
      have h3 : 2 / η ≤ Real.sqrt u := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [div_pow]
        norm_num
        exact (le_max_right _ _).trans hu
      rw [div_le_iff₀ hη0] at h3
      have h4 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 2 * t by linarith)
      nlinarith
    unfold legDev
    nlinarith
  have p4 : CD * legDev u (upT u) (t - r) ≤ α / 8 * t := by
    calc CD * legDev u (upT u) (t - r) ≤ CD * (4 * η * t) := mul_le_mul_of_nonneg_left p3 hCD
      _ = CD * (4 * η) * t := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hη2 (by linarith)
  have : 0 ≤ α * t := by positivity
  linarith

/-- The change of the empirical error on one interval is below `u^{−1/40}/2`,
§25.4 [sub:common-path-4]. -/
private theorem step_emp (CD : ℝ) (hCD : 0 ≤ CD) : ∃ U : ℝ, 1 < U ∧ ∀ u : ℝ, U ≤ u →
    CD * Real.sqrt (upT u / u) ≤ u ^ (-(1 / 40) : ℝ) / 2 := by
  obtain ⟨U, hU, H⟩ := step_large (12 * CD) (1 / 40) (by norm_num)
  refine ⟨U, hU, fun u hu => ?_⟩
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  obtain ⟨w, hw⟩ : ∃ w, w = u ^ (1 / 40 : ℝ) := ⟨_, rfl⟩
  have hw0 : 0 < w := hw ▸ Real.rpow_pos_of_pos hu0 _
  have h1 : 12 * CD ≤ w := by
    rw [hw]
    refine le_trans ?_ (H u hu)
    exact le_mul_of_one_le_right (by positivity) (by linarith [Real.log_nonneg hu1])
  have h2 : upT u / u = 32 / w ^ 4 := by
    have h3 : w ^ 4 * u ^ (0.9 : ℝ) = u := by
      rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hu0.le, ← Real.rpow_add hu0]
      norm_num
    unfold upT
    rw [div_eq_div_iff hu0.ne' (by positivity)]
    calc 32 * u ^ (0.9 : ℝ) * w ^ 4 = 32 * (w ^ 4 * u ^ (0.9 : ℝ)) := by ring
      _ = 32 * u := by rw [h3]
  have h3 : Real.sqrt (upT u / u) ≤ 6 / w ^ 2 := by
    rw [h2, Real.sqrt_le_left (by positivity), div_pow, ← pow_mul]
    norm_num
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have h4 : u ^ (-(1 / 40) : ℝ) = 1 / w := by rw [hw, Real.rpow_neg hu0.le, inv_eq_one_div]
  rw [h4]
  calc CD * Real.sqrt (upT u / u) ≤ CD * (6 / w ^ 2) := mul_le_mul_of_nonneg_left h3 hCD
    _ = 12 * CD / w ^ 2 / 2 := by ring
    _ ≤ w / w ^ 2 / 2 := by gcongr
    _ = 1 / w / 2 := by field_simp

/-! ### The state and the guards before the return -/

section Guard

variable {l kt n N : ℕ} [NeZero l] [NeZero kt] [NeZero N] {Ωs : Fin (n + 1) → Type} {ι : Type}
  {p : GoodPar} {m₀ : ℂ} {e κ α θ : ℝ} {m : ℕ} {C : ℕ → ℝ} {u M dd h t Cc c₂ lo H : ℝ}
  {g : GridNodes n} {n₀ ka k₁ : ℕ} {Fa : TileIndex kt kt → Finset (Site l)} {cell : Site l → ℕ}
  {net : Finset (Site l)} {kk : ι → ℕ} {S : ∀ i, Matrix (Site l) (Fin (kk i)) ℝ}
  {R : TileIndex kt kt → Matrix (Site l) (Site l) ℂ} {B : TileIndex kt kt → ℝ}
  {X : Finset (TileIndex kt kt)} {ω : GridSpace (Site l) n Ωs}

/-- The size and the width of a state at the physical time `t`, (15.4) [eq:dictionary]. -/
private theorem step_size (hu : 0 < u) (hh : 0 < h) (ht : physTime g h k₁ = t) (E : ℝ)
    (H₁ : Matrix (Site l) (Site l) ℂ) (ω : GridSpace (Site l) n Ωs) :
    (nodeSt g u E n₀ H₁ k₁ ω).m = u ∧
      (nodeSt g u E n₀ H₁ k₁ ω).β = h ^ 2 * Real.exp (-t) / u := by
  have e1 : (nodeSt g u E n₀ H₁ k₁ ω).m = 1 / (1 / u) := by
    unfold nodeSt stateData'; exact Eq.refl _
  have e2 : (nodeSt g u E n₀ H₁ k₁ ω).β = remVar (1 / u) (gridTime g k₁) := by
    unfold nodeSt stateData' nodePt; exact Eq.refl _
  have e3 : gridTime g k₁ = t - 2 * Real.log h := by
    unfold physTime at ht
    linarith
  refine ⟨e1.trans (one_div_one_div u), ?_⟩
  rw [e2, e3, remVar, show -(t - 2 * Real.log h) = Real.log h + Real.log h + -t by ring,
    Real.exp_add, Real.exp_add, Real.exp_log hh]
  field_simp

/-- The length `ℓ = ue^{t/2}/h` of a state at the physical time `t`, (15.4) [eq:dictionary]. -/
private theorem step_ell (hu : 0 < u) (hh : 0 < h) (ht : physTime g h k₁ = t) (E : ℝ)
    (H₁ : Matrix (Site l) (Site l) ℂ) (ω : GridSpace (Site l) n Ωs) :
    ellOf (nodeSt g u E n₀ H₁ k₁ ω) = u * Real.exp (t / 2) / h := by
  obtain ⟨hm, hβ⟩ := step_size (n₀ := n₀) hu hh ht E H₁ ω
  have hm0 : 0 < (nodeSt g u E n₀ H₁ k₁ ω).m := by rw [hm]; exact hu
  have e1 : Real.exp (-(t + -(2 * Real.log h))) = h ^ 2 * Real.exp (-t) := by
    rw [show -(t + -(2 * Real.log h)) = Real.log h + Real.log h + -t by ring, Real.exp_add,
      Real.exp_add, Real.exp_log hh]
    ring
  have e2 : Real.exp ((t + -(2 * Real.log h)) / 2) = Real.exp (t / 2) / h := by
    rw [show (t + -(2 * Real.log h)) / 2 = t / 2 - Real.log h by ring, Real.exp_sub,
      Real.exp_log hh]
  rw [ellOf_elapsed _ hm0 (by rw [e1, hm, hβ] : _ = Real.exp (-(t + -(2 * Real.log h))) / _), hm,
    e2]
  ring

/-- The state of the tests is the state before a return, §25.5 [sub:common-path-5]. -/
private theorem step_retState {ε : ℝ} (hs : NatScale ε l u h (4 - dd) (upT u))
    (ht : physTime g h k₁ = t) (h1 : u ^ (0.00016 : ℝ) ≤ t ∧ t ≤ upT u)
    (hT : step_Tests (N := N) p m₀ e κ α θ m C u M dd h t Cc c₂ lo H g n₀ ka k₁ Fa cell net S R B X
      ω) :
    RetState p m₀ e κ ε α m C u h (4 - dd) t (tileOp R X) (nativeX g (1 / u) n₀ k₁ ω)
      (nodeSt g u (4 - dd) n₀ (tileOp R X) k₁ ω) := by
  obtain ⟨hr1, hr2⟩ := step_root hT.dom
  exact ⟨hs, h1, hT.good, hT.native, hr1, hr2,
    step_size (by linarith [hs.base.size]) hs.base.mesh.1 ht _ _ _, fun y z => hT.sites z y⟩

/-- The span weakens when its lower constant decreases. -/
private theorem step_span_mono {q : ℕ} {d : RespData l} {S₀ : Matrix (Site l) (Fin q) ℝ}
    {lo' : ℝ} (hlo : lo' ≤ lo) (hS : SpanOK d S₀ c₂ lo H) : SpanOK d S₀ c₂ lo' H := by
  obtain ⟨r, D, h1, h2, h3⟩ := hS
  exact ⟨r, D, h1, h2, fun v => ⟨(mul_le_mul_of_nonneg_right hlo
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (h3 v).1, (h3 v).2⟩⟩

omit [NeZero kt] in
/-- A permitted list at a chart that meets the surviving tiles is near them, §25.5
[sub:common-path-5]. -/
private theorem step_near {k : ℕ} {Cf cρ cs Cs : ℝ} {𝒬 : Site l → Finset (Finset (Site l))}
    (hh : 0 < h) (h4 : 3 * t + 3 / 2 ≤ 4 * upT u) (hf : ChartFam Cf cρ h t cell net 𝒬) {c : Site l}
    (hcs : ∃ s ∈ tileReg Fa X, h * torusDist c s ≤ 1 / 2) {L : Fin k → Finset (Site l)}
    (hL : IsList h u cs Cs 𝒬 c L) : NearList h (upT u) Fa X (listMat L) := by
  intro x j hx
  obtain ⟨s, hs, hcs⟩ := hcs
  have hxL : x ∈ L j := by
    by_contra hno
    exact hx (by unfold listMat; exact ite_eq_right hno)
  refine ⟨s, hs, ?_⟩
  have h1 := hf.near c (L j) (hL.1 j) x hxL
  have h2 : (torusDist x s : ℝ) ≤ torusDist c x + torusDist c s := by
    have h3 := Anderson2D.Return.transferSquares_torusDist_triangle x c s
    rw [Anderson2D.Return.transferSquares_torusDist_comm x c] at h3
    exact_mod_cast h3
  have h3 := mul_le_mul_of_nonneg_left h2 hh.le
  rw [mul_add] at h3
  linarith

/-- The tests at the end of the interval give the guards of (25.5) [eq:G99]. -/
private theorem step_guard {ε Cf cρ cs Cs cl : ℝ} {𝒬 : Site l → Finset (Finset (Site l))}
    (hs : NatScale ε l u h (4 - dd) (upT u)) (ht : physTime g h k₁ = t)
    (h1 : u ^ (0.00016 : ℝ) ≤ t ∧ t ≤ upT u) (hC : ChartSys N u M h t θ Cf cρ cs Cs cl cell net 𝒬 S)
    (hlo : Real.exp (-(θ * t / 50000)) ≤ lo)
    (hT : step_Tests (N := N) p m₀ e κ α θ m C u M dd h t Cc c₂ lo H g n₀ ka k₁ Fa cell net S R B X
      ω) :
    FailGuard (N := N) p m₀ e κ ε α θ m C u M dd h t Cc cs Cs cl c₂ (0.41 * H) g n₀ ka k₁ Fa cell
      net 𝒬 R X ω := by
  refine ⟨hT.dom, step_retState hs ht h1 hT, hT.charts, hT.cells, fun c hc hcs L hL => ?_⟩
  obtain ⟨i, hi⟩ := hC.lists c hc L hL
  have hT32 := step_clock hs.base.size
  have hn := step_near (u := u) hs.base.mesh.1 (by linarith [h1.2]) hC.fam hcs hL
  have key : ∀ Y : (Σ q, Matrix (Site l) (Fin q) ℝ),
      (⟨kk i, S i⟩ : Σ q, Matrix (Site l) (Fin q) ℝ) = Y →
      NearList h (upT u) Fa X Y.2 →
      SpanOK (nodeSt g u (4 - dd) n₀ (tileOp R X) k₁ ω) Y.2 c₂ lo (0.41 * H) := by
    rintro _ rfl hY
    exact hT.lists i hY
  exact step_span_mono hlo (key _ hi hn)

end Guard

/-! ### The record after the return -/

/-- The state after the return, §25.6 [sub:common-path-6], from the tests at the end of the
interval: the positive root, the record (A) [eq:gap] and (B) [eq:regular] with `ℓ = ue^{t/2}/h`, the
kernel bound (24.3) [eq:G61] and the retained span of the lists near the tiles that survive. The low
data depend on `O`, `q`, `δ`, the low data before the return and `C_low`. -/
private theorem step_after (κ Ca : ℝ) (hκ : 3 ≤ κ) (Rn : ℕ) (c : LegLow) (hc : c.Ok) (O : LegOut)
    (hO : O.Holds) (q δ : ℝ) (hq : 0 ≤ q ∧ 0 < δ ∧ q + δ < 1) (Clow : ℕ → ℝ) :
    ∃ (c' : LegLow) (CG' : ℝ), c'.Ok ∧ (c'.qin = q + δ ∧ c'.ρ₀ = c.ρ₀ ∧ c'.Clab = c.Clab ∧
      c'.aH = 1 ∧ c'.ym = c.ym ∧ c'.Yp = c.Yp ∧ c'.low = lowOrd Rn) ∧ 1 ≤ CG' ∧
    ∀ (k' kl : ℕ) (Ch : ℝ) (C : ℕ → ℝ), 120 ≤ k' → 60 + 2 * Rn ≤ k' → 4 * k' ≤ kl → Monotone C →
      (∀ j, 1 ≤ C j) → (∀ j ≤ 60 + 2 * Rn, C j = Clow j) → ∃ Ck' : ℝ, ∀ θ α α₁ : ℝ,
      TestExp k' (1 / 200) θ α → 0 < α₁ → α₁ ≤ 1 / 100 → ∃ ε : ℝ, 0 < ε ∧
    ∀ (l kt n N : ℕ) [NeZero l] [NeZero kt] [NeZero N] (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (μ : Measure (GridSpace (Site l) n Ωs))
      (u M dd h t e Cc c₂ lo H : ℝ) (m₀ : ℂ) (g : GridNodes n) (n₀ kw ka k₁ : ℕ)
      (Fa : TileIndex kt kt → Finset (Site l))
      (R : GridSpace (Site l) n Ωs → TileIndex kt kt → Matrix (Site l) (Site l) ℂ)
      (BA : GridSpace (Site l) n Ωs → TileIndex kt kt → ℝ) (Aw : Set (GridSpace (Site l) n Ωs))
      (ι : Type) (kk : ι → ℕ) (S : ∀ i, Matrix (Site l) (Fin (kk i)) ℝ) (cell : Site l → ℕ)
      (net : Finset (Site l)) (X : Finset (TileIndex kt kt)) (ω : GridSpace (Site l) n Ωs),
      NatScale ε l u h (4 - dd) (upT u) → TileSum (gridPast kw) μ κ Ca u h (upT u) Aw Fa R BA →
      ω ∈ Aw → physTime g h k₁ = t → u ^ (0.00016 : ℝ) ≤ t → t ≤ upT u → (∀ i, ProbList u (S i)) →
      Real.exp (-t) ≤ lo → 1 ≤ H →
      step_Tests (N := N) ⟨O, q, c.ρ₀, c.low, kl, Ch⟩ m₀ e κ α θ (k' + 10) C u M dd h t Cc c₂ lo H g
        n₀ ka k₁ Fa cell net S (R ω) (actCh Aw R BA ω) X ω →
      let X' := afterRet u h t Fa (actCh Aw R BA ω) (okAt u h (4 - dd) θ t g n₀ k₁ Fa R ω X) X
      let d' := nodeSt g u (4 - dd) n₀ (tileOp (R ω) X') k₁ ω
      nodePt g u n₀ k₁ ω ∈ rootDomain' (tileOp (R ω) X') (4 - dd) (1 / u) ∧
        (∀ G : CellGrid l, G.Comparable (1 / 2) 2 (u * Real.exp (t / 2) / h) → CyclicGrid G →
          StateRec c' k' Ck' (CG' * (1 + t)) (e + u ^ (-(1 / 40) : ℝ) / 2) m₀ G d') ∧
        KernelStart d' CG' t (-(2 * Real.log h)) ∧
        ∀ i, NearList h (upT u) Fa X' (S i) → SpanOK d' (S i) c₂ ((1 - α₁) * lo) (H / 2) := by
  obtain ⟨CG', hCG', HK⟩ := entranceCap_blocks κ 1 (by linarith) zero_le_one
  obtain ⟨c', hc', hcf, HR⟩ := return_record O hO q δ c.ρ₀ c.Clab 1 c.ym c.Yp hq hc.side hc.lab
    hc.center c.low (lowOrd Rn) hc.orders.1 (lowOrd_ok Rn).1 (60 + 2 * Rn) (fun j hj => by
      simp only [lowOrd, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc] at hj
      rcases hj with rfl | ⟨⟨-, h2⟩, i, rfl⟩
      · exact ⟨0, Nat.zero_le _, rfl⟩
      · exact ⟨i, by omega, by omega⟩) Clow
  refine ⟨c', CG', hc', hcf, hCG', fun k' kl Ch C hk hkR hkl hC hC1 hClow => ?_⟩
  obtain ⟨Ck', HR⟩ := HR k' kl Ch κ Ca C hk hkR hkl hκ hC hC1 hClow
  refine ⟨Ck', fun θ α α₁ hθ hα₁ hα₁' => ?_⟩
  obtain ⟨ε₁, hε₁, HR⟩ := HR θ α hθ
  obtain ⟨ε₂, hε₂, HS⟩ := return_span ⟨O, q, c.ρ₀, c.low, kl, Ch⟩ hO hc.orders.1
    ⟨hq.1, by linarith [hq.2.1, hq.2.2]⟩ k' ⟨hk, hkl⟩ κ Ca hκ C hC hC1 θ α α₁ hθ ⟨hα₁, hα₁'⟩
  obtain ⟨U, hU, HU⟩ := step_large 60 0.00016 (by norm_num)
  have hU0 : 0 < U := by linarith
  have hε : 0 < min (min ε₁ ε₂) (min 1 (1 / U)) := by positivity
  refine ⟨_, hε, ?_⟩
  intro l kt n N _ _ _ Ωs _ μ u M dd h t e Cc c₂ lo H m₀ g n₀ kw ka k₁ Fa R BA Aw ι kk S cell net X
    ω hs hR hω ht ht0 htT hS hlo hH hT X' d'
  have hu1 : 1 ≤ u := hs.base.size
  have hu0 : 0 < u := by linarith
  have hT32 := step_clock hu1
  have hT0 : 0 ≤ upT u := by linarith
  have hh := hs.base.mesh.1
  have hs1 : NatScale ε₁ l u h (4 - dd) (upT u) :=
    hs.mono hε ((min_le_left _ _).trans (min_le_left _ _)) hT0
  have hs2 : NatScale ε₂ l u h (4 - dd) (upT u) :=
    hs.mono hε ((min_le_left _ _).trans (min_le_right _ _)) hT0
  have huU : U ≤ u := step_ge hε ((min_le_right _ _).trans (min_le_right _ _)) hs.large
  have hΛ := Real.log_nonneg hu1
  have ht1 : 1 ≤ t := (Real.one_le_rpow hu1 (by norm_num)).trans ht0
  have ht60 : 60 * Real.log u ≤ t := by linarith [HU u huU]
  -- the state at the time `t`
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = nativeX g (1 / u) n₀ k₁ ω := ⟨_, rfl⟩
  have hpt : nodePt g u n₀ k₁ ω = (Z, t - 2 * Real.log h) := by
    rw [(step_node g u (4 - dd) h n₀ k₁ (tileOp (R ω) X) ω).1, ht, hZ]
  have hst : ∀ X₀, nodeSt g u (4 - dd) n₀ (tileOp (R ω) X₀) k₁ ω =
      stateData' (tileOp (R ω) X₀) (4 - dd) (1 / u) (Z, t - 2 * Real.log h) := fun X₀ => by
    rw [(step_node g u (4 - dd) h n₀ k₁ (tileOp (R ω) X₀) ω).2, ht, hZ]
  -- the components that passed
  obtain ⟨Q, hQ, hX'⟩ := afterRet_eq u h t Fa (actCh Aw R BA ω)
    (okAt u h (4 - dd) θ t g n₀ k₁ Fa R ω X) X
  have hX : X' = X \ Q.biUnion id := hX'
  have hXs : X' ⊆ X := hX ▸ Finset.sdiff_subset
  have hQ' : ∀ P ∈ Q, EligComp u h t Fa (actCh Aw R BA ω) X P ∧
      (∀ (N : ℕ) (M : Matrix (Site l) (Fin N) ℝ) (y : Site l),
        SourceFirst (stateData' (tileOp (R ω) X) (4 - dd) (1 / u) (Z, t - 2 * Real.log h))
          (Real.exp (-(t / 150))) (k' + 10) C ((tilePt (R ω) P).map Complex.re * M) y) ∧
      Success (stateData' (tileOp (R ω) X) (4 - dd) (1 / u) (Z, t - 2 * Real.log h))
        (tilePt (R ω) P) (tileReg Fa P) θ t (-(2 * Real.log h)) := fun P hP => by
    obtain ⟨h1, h2⟩ := (hQ P).1 hP
    unfold okAt at h2
    rw [← hst]
    exact ⟨h1, hT.comps P h1, h2⟩
  have hRS1 := step_retState hs1 ht ⟨ht0, htT⟩ hT
  have hRS2 := step_retState hs2 ht ⟨ht0, htT⟩ hT
  rw [hst, ← hZ] at hRS1 hRS2
  obtain ⟨hdom, hrec⟩ := HR l kt _ (gridPast kw) μ u h (4 - dd) t e m₀ Aw Fa R BA ω X Q Z hR hω hRS1
    hQ'
  rw [← hX] at hdom hrec
  have hd' : d' = stateData' (tileOp (R ω) X') (4 - dd) (1 / u) (Z, t - 2 * Real.log h) := hst X'
  have hellX : ellOf (stateData' (tileOp (R ω) X) (4 - dd) (1 / u) (Z, t - 2 * Real.log h)) =
      u * Real.exp (t / 2) / h := by
    rw [← hst]
    exact step_ell hu0 hh ht _ _ _
  have hθ0 := hθ.test.1
  have hθ18 : 18 * θ ≤ 1 := by
    have h1 := hθ.test.2.trans (min_le_left _ _)
    norm_num at h1
    linarith
  have hcapt : 18 * θ * t ≤ t := mul_le_of_le_one_left (by linarith) hθ18
  have hrec' : ∀ G : CellGrid l, G.Comparable (1 / 2) 2 (u * Real.exp (t / 2) / h) → CyclicGrid G →
      StateRec c' k' Ck' (18 * θ * t + 1) (e + u ^ (-(1 / 40) : ℝ) / 2) m₀ G d' :=
      fun G hG hGc => by
    rw [hd']
    exact hrec G (by rw [hellX]; exact hG) hGc
  -- a partition at the length `ℓ`
  have hsize := step_size (n₀ := n₀) hu0 hh ht (4 - dd) (tileOp (R ω) X') ω
  have hell1 : 1 ≤ u * Real.exp (t / 2) / h := by
    rw [le_div_iff₀ hh, one_mul]
    exact hs.base.mesh.2.trans (one_le_mul_of_one_le_of_one_le hu1 (Real.one_le_exp (by linarith)))
  have hell2 : u * Real.exp (t / 2) / h ≤ l := by
    have h1 : u ≤ Real.exp (upT u) := (Real.log_le_iff_le_exp hu0).1 (hs.log_small.trans
      (mul_le_of_le_one_left hT0 ((min_le_right _ _).trans (min_le_left _ _))))
    rw [div_le_iff₀ hh, mul_comm (l : ℝ)]
    refine le_trans ?_ hs.side.1
    calc u * Real.exp (t / 2) ≤ Real.exp (upT u) * Real.exp (t / 2) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (upT u + t / 2) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  obtain ⟨G₀, hG₀, hG₀c⟩ := cyclicGrid_exists l hell1 hell2
  have hcap := (hrec' G₀ hG₀ hG₀c).cap
  have hdom' : nodePt g u n₀ k₁ ω ∈ rootDomain' (tileOp (R ω) X') (4 - dd) (1 / u) := by
    rw [hpt]
    exact hdom
  have hroot := step_root (E := 4 - dd) hdom'
  -- the kernel
  have hkernel : KernelStart d' CG' t (-(2 * Real.log h)) := by
    obtain ⟨nl, cg, Bl, hB, hsum⟩ := hR.layers ω X'
    have hop : tileOp (R ω) X' = Anderson2D.hopping l - blockSum cg Bl fun _ => Finset.univ := by
      have hblock : blockSum cg Bl (fun _ => Finset.univ) = ∑ a ∈ X', R ω a := by
        rw [hsum]
        unfold blockSum
        refine Finset.sum_congr rfl fun j _ => ?_
        ext x y
        simp
      unfold tileOp
      rw [hblock]
    have hdomB := hdom
    have hdB := hd'
    rw [hop] at hdomB hdB
    refine (HK l u h (4 - dd) t Z nl cg Bl (fun _ => Finset.univ) d' ?_ hs.base ht60 ?_ hB hdomB
      hdB fun x => ?_).1
    · have h1 := HU u huU
      have h2 : u ^ (0.00016 : ℝ) ≤ u ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
      rw [Real.rpow_one] at h2
      linarith
    · rw [hZ]
      exact hT.native.full
    · have hy : 0 < d'.y x := step_y hdom' x
      have hν : d'.ν x = d'.G x x := by
        have h1 := hroot.1.2.1 x
        rw [← hroot.2] at h1
        exact h1
      have h1 := hcap x x
      have h2 : 0 < 1 / d'.y x := one_div_pos.2 hy
      rw [Real.log_le_iff_le_exp (by positivity)] at h1
      rw [hν, one_mul]
      have h3 : Real.exp (18 * θ * t + 1) ≤ Real.exp (1 + t) := Real.exp_le_exp.2 (by linarith)
      linarith
  refine ⟨hdom', fun G hG hGc => ?_, hkernel, fun i hi => ?_⟩
  · have h1 := hrec' G hG hGc
    refine { h1 with cap := fun x z => (h1.cap x z).trans ?_ }
    nlinarith
  · obtain ⟨-, hS2, hS3, hS4⟩ := hS i
    have h1 := HS l kt (kk i) _ (gridPast kw) μ u h (4 - dd) t e c₂ lo H m₀ Aw Fa R BA ω X Q Z (S i)
      hR hω hRS2 hQ'
    rw [← hX] at h1
    rw [hd']
    refine h1 hi (hS2.trans ?_) hS3 hS4 hlo hH ?_
    · calc u ^ (0.98 : ℝ) ≤ u ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
        _ = u := Real.rpow_one u
    · rw [← hst]
      refine hT.lists i fun x j hx => ?_
      obtain ⟨s, hs, h2⟩ := hi x j hx
      exact ⟨s, Finset.biUnion_subset_biUnion_of_subset_left _ hXs hs, h2⟩

/-- The bounds of the native potential weaken with the power of `u`, §24.1 [sub:native-legs-1]. -/
private theorem step_local {l : ℕ} [NeZero l] {h u κ κ' : ℝ} {Z : Site l → ℝ} (hu : 1 ≤ u)
    (hh : 0 ≤ h) (hκ : κ ≤ κ') (hZ : LocalGood h (u ^ κ) 0 (u ^ κ) Z) :
    LocalGood h (u ^ κ') 0 (u ^ κ') Z := by
  have h1 : u ^ κ ≤ u ^ κ' := Real.rpow_le_rpow_of_exponent_le hu hκ
  refine ⟨fun x m₁ m₂ a1 a2 a3 a4 f g => (hZ.box x m₁ m₂ a1 a2 a3 a4 f g).trans ?_,
    fun f => (hZ.full f).trans ?_⟩
  · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 ?_) (by positivity)
    positivity
  · have h2 : u ^ κ * h ^ 2 * ∑ x, ‖f x‖ ^ 2 ≤ u ^ κ' * h ^ 2 * ∑ x, ‖f x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (sq_nonneg h))
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    linarith

/-- One interval and the return at its end, §25.4 [sub:common-path-4] to §25.6
[sub:common-path-6]. The low data `c', C_G'` after the return depend on the low data before it. For
every order `k' ≥ 60 + 2Rn` requested after the return there is an order `k ≥ 62 + 2Rn` before it.
Except for a failure
`e^{−aT}` the guards of (25.5) [eq:G99] hold at the end `t`, and the operator without the
components that passed has the entrance data of the next interval. The premise on the lists is the
conclusion of `entry_lists` or of `first_lists`. -/
theorem leg_step (κ Ca : ℝ) (hκ : 3 ≤ κ) (Rn : ℕ) (c : LegLow) (hc : c.Ok) (hlab : 652 ≤ c.Clab)
    (hlow : c.low = lowOrd (Rn + 1)) (CG δ : ℝ) (hCG : 0 ≤ CG) (hδ : 0 < δ ∧ c.qin + 2 * δ < 1) :
    ∃ (c' : LegLow) (CG' : ℝ), c'.Ok ∧ c'.low = lowOrd Rn ∧ c'.qin = c.qin + 2 * δ ∧
      c'.ρ₀ = c.ρ₀ ∧ c'.Clab = c.Clab ∧ c'.ym = c.ym ∧ c'.Yp = c.Yp ∧ 0 ≤ CG' ∧
    ∀ k' : ℕ, 120 ≤ k' → 60 + 2 * Rn ≤ k' → ∃ k : ℕ, 120 ≤ k ∧ 62 + 2 * Rn ≤ k ∧ ∀ Ck : ℝ,
      ∃ (p : GoodPar) (C : ℕ → ℝ) (Ck' : ℝ),
      p.O.Holds ∧ p.low = c.low ∧ p.q = c.qin + δ ∧ 4 * k' ≤ p.k ∧ Monotone C ∧ (∀ j, 1 ≤ C j) ∧
    ∀ a : ℝ, 0 < a → ∃ CD : ℝ, 0 < CD ∧
    ∀ θ α : ℝ, TestExp k' (1 / 200) θ α → α ≤ θ / 10 ^ 9 →
    ∀ Cc α₁ Cf cρ cs Cs cl : ℝ, 0 < Cc → 0 < α₁ → α₁ ≤ 1 / 100 →
    ∃ ε : ℝ, 0 < ε ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
      ∀ (l kt n N : ℕ) [NeZero l] [NeZero kt] [NeZero N] (Ωs : Fin (n + 1) → Type)
        [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
        (u M dd h Ng x e ε' c₂ lo H : ℝ) (m₀ : ℂ) (G : CellGrid l) (g : GridNodes n)
        (n₀ kw k₀ ka k₁ : ℕ) (Fa : TileIndex kt kt → Finset (Site l))
        (R : GridSpace (Site l) n Ωs → TileIndex kt kt → Matrix (Site l) (Site l) ℂ)
        (BA : GridSpace (Site l) n Ωs → TileIndex kt kt → ℝ)
        (X : GridSpace (Site l) n Ωs → Finset (TileIndex kt kt))
        (Aw A Bl : Set (GridSpace (Site l) n Ωs)) (ι : Type) [Fintype ι] (kk : ι → ℕ)
        (S : ∀ i, Matrix (Site l) (Fin (kk i)) ℝ) (cell : Site l → ℕ) (net : Finset (Site l))
        (𝒬 : Site l → Finset (Finset (Site l))),
      let r := physTime g h k₀
      let t := physTime g h k₁
      let ok := okAt u h (4 - dd) θ t g n₀ k₁ Fa R
      let X' := fun ω => afterRet u h t Fa (actCh Aw R BA ω) (ok ω (X ω)) (X ω)
      NodeGrid ε l u h (4 - dd) (upT u) Ng x N0 AF (a + 2) g n₀ → EdgeGrid u (upT u) M dd h →
      n₀ ≤ kw → kw ≤ k₀ → k₀ ≤ ka → ka < k₁ → k₁ ≤ n → physTime g h ka = θ * t →
      u ^ (0.00016 : ℝ) ≤ t → r ≤ ε * t →
      TileSum (gridPast kw) (gridMeasure P) κ Ca u h (upT u) Aw Fa R BA → A ⊆ Aw →
      (∀ i, ProbList u (S i)) → ChartSys N u M h t θ Cf cρ cs Cs cl cell net 𝒬 S →
      1 ≤ H → Real.exp (-(θ * t / 50000)) ≤ lo →
      gridMeasure P {ω | ¬ ChartsGood N Cc u M dd net (nativeX g (1 / u) n₀ k₁ ω)} ≤
        ENNReal.ofReal (Real.exp (-((a + 1) * upT u))) →
      gridMeasure P Bl ≤ ENNReal.ofReal (Real.exp (-((a + 1) * upT u))) →
      (∀ X₀, MeasurableSet[gridPast k₀] {ω | X ω = X₀}) →
      LegStart (2 * κ + 1) ε CG c k Ck e m₀ G u h (4 - dd) (upT u) g n₀ k₀
        (fun ω => tileOp (R ω) (X ω)) A →
      ListsOK (2 * κ + 1) CD e u h (4 - dd) g n₀ k₀ k₁ Fa S c₂ lo H p m₀ R X (A \ Bl) →
      ∃ (A' : Set (GridSpace (Site l) n Ωs)) (G' : CellGrid l), A' ⊆ A ∧
        MeasurableSet[gridPast k₁] A' ∧
        gridMeasure P (A \ A') ≤ ENNReal.ofReal (Real.exp (-(a * upT u))) ∧
        (∀ X₀ P₀, MeasurableSet[gridPast k₁] (A' ∩ {ω | ok ω X₀ P₀})) ∧
        (∀ ε₂, NatScale ε₂ l u h (4 - dd) (upT u) → ∀ ω ∈ A',
          FailGuard (N := N) p m₀ (e + CD * Real.sqrt (upT u / u)) κ ε₂ α θ (k' + 10) C u M dd h t
            Cc cs Cs cl c₂ (0.41 * H) g n₀ ka k₁ Fa cell net 𝒬 (R ω) (X ω) ω) ∧
        (t ≤ ε' * upT u → e + u ^ (-(1 / 40) : ℝ) ≤ ε' →
          Entry (2 * κ + 1) ε' CG' c' k' Ck' (e + u ^ (-(1 / 40) : ℝ)) m₀ G' u h (4 - dd) g n₀ k₁ Fa
            S c₂ ((1 - α₁) * lo) H R X' A') := by
  classical
  obtain ⟨hδ0, hδ1⟩ := hδ
  have hq0 : 0 ≤ c.qin := hc.gap.1
  obtain ⟨O, hO, HL⟩ := leg_tiles κ Ca hκ c hc hlab (c.qin + δ) ⟨by linarith, by linarith⟩
  obtain ⟨Clow, -, HL⟩ := HL CG (60 + 2 * Rn) hCG (by
    rw [hlow]
    simp only [lowOrd, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
    exact Or.inr ⟨by omega, ⟨61 + 2 * Rn, by omega⟩⟩)
  obtain ⟨c', CG', hc', ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩, hCG', HA⟩ :=
    step_after κ Ca hκ Rn c hc O hO (c.qin + δ) δ ⟨by linarith, hδ0, by linarith⟩ Clow
  refine ⟨c', CG', hc', hc7, by rw [hc1]; ring, hc2, hc3, hc5, hc6, by linarith,
    fun k' hk hkR => ?_⟩
  obtain ⟨k, hk1, -, -, HL⟩ := HL (k' + 10) (max (4 * k') (62 + 2 * Rn)) (by omega)
  have hk4 : 4 * k' ≤ k := (le_max_left _ _).trans hk1
  refine ⟨k, by omega, (le_max_right _ _).trans hk1, fun Ck => ?_⟩
  obtain ⟨Ch, Cb, C, hCb, hC1, hCm, hCC, HL⟩ := HL Ck
  obtain ⟨Ck', HA⟩ := HA k' k Ch C hk hkR hk4 hCm hC1 hCC
  refine ⟨⟨O, c.qin + δ, c.ρ₀, c.low, k, Ch⟩, C, Ck', hO, rfl, rfl, hk4, hCm, hC1, fun a ha => ?_⟩
  obtain ⟨CD, ε₁, hCD, hε₁, A₁, HL⟩ := HL (a + 1) (by linarith)
  refine ⟨CD, hCD, fun θ α hθ _ Cc α₁ Cf cρ cs Cs cl hCc hα₁ hα₁' => ?_⟩
  have hθ0 : 0 < θ := hθ.test.1
  have hθ1 : θ ≤ 1 / 40000 := by
    have h1 := hθ.test.2.trans (min_le_left _ _)
    norm_num at h1 ⊢
    exact h1
  have hα0 : 0 < α := hθ.cap.1
  have hα1 : α ≤ 1 := by linarith [hθ.cap.2]
  obtain ⟨ε₂, hε₂, HA⟩ := HA θ α α₁ hθ hα₁ hα₁'
  obtain ⟨ε₃, hε₃, HC⟩ := cell_guard θ (a + 1) 0.00016 ⟨hθ0, by linarith⟩ (by norm_num)
  have hOC : 0 ≤ O.C := hO.entry.le
  obtain ⟨ε₄, U₁, hε₄, hU₁, HK⟩ := step_cap (O.C * (1 + CG)) (O.C * CG) (O.C * Cb) CD α
    (mul_nonneg hOC hCG) hCD.le hα0
  obtain ⟨U₂, hU₂, HE⟩ := step_emp CD hCD.le
  obtain ⟨ε₅, hε₅, HP⟩ := tileOp_pert κ Ca (by linarith)
  obtain ⟨U₃, hU₃, HU⟩ := step_large 60 0.00016 (by norm_num)
  obtain ⟨U, hU⟩ : ∃ U, U = max U₁ (max U₂ U₃) := ⟨_, rfl⟩
  have hU0 : 0 < U := by linarith [hU ▸ le_max_left U₁ (max U₂ U₃)]
  obtain ⟨ε, h0, e1, e2, e3, e4, e5, e6⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₁ ∧ ε ≤ ε₂ ∧ ε ≤ ε₃ ∧ ε ≤ ε₄ ∧
      ε ≤ ε₅ ∧ ε ≤ 1 / U := by
    refine ⟨min (min ε₁ ε₂) (min (min ε₃ ε₄) (min ε₅ (1 / U))), by positivity,
      ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp
  refine ⟨ε, h0, A₁, fun AF hAF => ?_⟩
  obtain ⟨N₀, HL⟩ := HL AF hAF
  refine ⟨N₀, ?_⟩
  intro l kt n N _ _ _ Ωs _ P _ u M dd h Ng x e ε' c₂ lo H m₀ G g n₀ kw k₀ ka k₁ Fa R BA X Aw A Bl ι
    _ kk S cell net 𝒬 r t ok X' hg hgrid hn1 hn2 hn3 hn4 hn5 hta ht0 hrt hR hAA hS hC hH hlo hchart
    hBl hX hA hlists
  -- the sizes
  have hs := hg.scale
  have hu1 : 1 ≤ u := hs.base.size
  have hu0 : 0 < u := by linarith
  have hT32 := step_clock hu1
  have hT0 : 0 ≤ upT u := by linarith
  have hh := hs.base.mesh.1
  have hκ0 : 0 ≤ κ := by linarith
  have huU := step_ge h0 e6 hs.large
  rw [hU] at huU
  obtain ⟨hu2, hu3, hu4⟩ : U₁ ≤ u ∧ U₂ ≤ u ∧ U₃ ≤ u := by simpa only [max_le_iff] using huU
  have hΛ := Real.log_nonneg hu1
  have hM : 0 < M := by linarith [hgrid.one_le]
  have hn1' : n₀ ≤ k₁ := by omega
  have hkw1 : kw ≤ k₁ := by omega
  have hk01 : k₀ ≤ k₁ := by omega
  have ht1 : 1 ≤ t := (Real.one_le_rpow hu1 (by norm_num)).trans ht0
  have htT : t ≤ upT u := (step_time g h hn5).trans_eq hg.last
  have ht60 : 60 * Real.log u ≤ t := by linarith [HU u hu4]
  obtain ⟨-, hk0n, hr1, hr2⟩ := hA.node
  have hr0 : 0 ≤ r := le_trans (by positivity) hr1
  have hθt : 0 ≤ θ * t := by positivity
  -- the logarithm of the entries
  have hcap : O.C * (1 + CG * (1 + r) + Cb * Real.log u) + CD * legDev u (upT u) (t - r) ≤
      α * t / 2 := by
    have h1 := HK u r t hu2 (hs.clock.trans (mul_le_mul_of_nonneg_right e4 hu0.le)) ht0 hr0
      (hrt.trans (mul_le_mul_of_nonneg_right e4 (by linarith)))
    linarith
  have hαt : α * t / 2 ≤ upT u := by
    have := mul_le_of_le_one_left (by linarith : 0 ≤ t) hα1
    linarith
  -- the event
  obtain ⟨Tst, hTst⟩ : ∃ Tst : Finset (TileIndex kt kt) → GridSpace (Site l) n Ωs → Prop,
      Tst = fun X₀ ω => step_Tests (N := N) ⟨O, c.qin + δ, c.ρ₀, c.low, k, Ch⟩ m₀
        (e + CD * Real.sqrt (upT u / u)) κ α θ (k' + 10) C u M dd h t Cc c₂ lo H g n₀ ka k₁ Fa cell
        net S (R ω) (actCh Aw R BA ω) X₀ ω := ⟨_, rfl⟩
  have hX1 : ∀ X₀, MeasurableSet[gridPast k₁] {ω | X ω = X₀} := fun X₀ =>
    gridPast_mono hk01 _ (hX X₀)
  have hA'm : MeasurableSet[gridPast k₁] (A ∩ {ω | Tst (X ω) ω}) := by
    refine (gridPast_mono hk01 _ hA.meas.1).inter (step_meas_set hX1 fun X₀ => ?_)
    rw [hTst]
    exact step_event hR hu1 hκ0 _ m₀ _ α θ (k' + 10) C hCc hM g (by omega) hn4.le hkw1 cell net S X₀
  have hokm : ∀ X₀ P₀, MeasurableSet[gridPast k₁] {ω | ok ω X₀ P₀} := fun X₀ P₀ =>
    step_ok hR hu1 hκ0 (4 - dd) θ t g hn1' hkw1 X₀ P₀
  have hTω : ∀ ω ∈ A ∩ {ω | Tst (X ω) ω}, step_Tests (N := N) ⟨O, c.qin + δ, c.ρ₀, c.low, k, Ch⟩ m₀
      (e + CD * Real.sqrt (upT u / u)) κ α θ (k' + 10) C u M dd h t Cc c₂ lo H g n₀ ka k₁ Fa cell
      net S (R ω) (actCh Aw R BA ω) (X ω) ω := fun ω hω => by
    have h1 : Tst (X ω) ω := hω.2
    rw [hTst] at h1
    exact h1
  -- the four failures
  have hprob : gridMeasure P (A \ (A ∩ {ω | Tst (X ω) ω})) ≤
      ENNReal.ofReal (Real.exp (-(a * upT u))) := by
    have hg1 : NodeGrid ε₁ l u h (4 - dd) (upT u) Ng x N₀ AF (a + 1 + 1) g n₀ :=
      ⟨hs.mono h0 e1 hT0, by rw [show a + 1 + 1 = a + 2 by ring]; exact hg.sizes, hg.start, hg.last⟩
    have hA1 : LegStart (2 * κ + 1) ε₁ CG c k Ck e m₀ G u h (4 - dd) (upT u) g n₀ k₀
        (fun ω => tileOp (R ω) (X ω)) A :=
      { hA with
        node := ⟨hA.node.1, hk0n, hr1, hr2.trans (mul_le_mul_of_nonneg_right e1 hT0)⟩
        center := ⟨hA.center.1, hA.center.2.1, hA.center.2.2.trans e1⟩ }
    have f1 := HL l kt n Ωs P u h (4 - dd) Ng x e m₀ G g n₀ kw k₀ k₁ Fa R BA X Aw A hg1 hn2 hk01 hn5
      hR hAA hX hA1 (hrt.trans (mul_le_mul_of_nonneg_right e1 (by linarith)))
    have f2 := HC l n Ωs P u h (4 - dd) (upT u) t g n₀ ka k₁ cell (hs.mono h0 e3 hT0) (by omega) hn4
      hn5 hta rfl ht0 htT hC.cells.2
    refine (measure_mono (t := _ ∪ _ ∪ (_ ∪ _)) ?_).trans
      ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add f1 f2))
        ((measure_union_le _ _).trans (add_le_add hchart hBl)))) |>.trans ?_
    · rintro ω ⟨hω, hno⟩
      by_contra hout
      simp only [Set.mem_union, not_or] at hout
      obtain ⟨⟨g1, g2⟩, g3, g4⟩ := hout
      refine hno ⟨hω, ?_⟩
      have h1 := Classical.not_not.1 fun h => g1 ⟨hω, h⟩
      obtain ⟨hleg, hcomp, hsite⟩ := h1
      obtain ⟨hdom, hgood, hnat, -⟩ := hleg k₁ hk01 le_rfl
      have hleg' : ∀ j, k₀ ≤ j → j ≤ k₁ → LegTest ⟨O, c.qin + δ, c.ρ₀, c.low, k, Ch⟩ m₀ (2 * κ + 1)
          CD e (O.C * (1 + CG * (1 + r) + Cb * Real.log u)) u h (4 - dd) (upT u) g n₀ k₀
          (fun ω => tileOp (R ω) (X ω)) j ω := fun j hj1 hj2 => by
        obtain ⟨b1, b2, b3, b4⟩ := hleg j hj1 hj2
        exact ⟨b1, b2, step_local hu1 hh.le (by linarith) b3, b4⟩
      have hl := hlists ω ⟨hω, g4⟩ _ (hcap.trans hαt) hleg'
      simp only [Set.mem_ofPred_eq, hTst]
      refine ⟨hdom, { hgood with cap := fun x z => (hgood.cap x z).trans hcap }, hnat,
        fun z y => hsite y z, Classical.not_not.1 g3, fun x => ?_, hcomp, hl⟩
      by_contra hx
      exact g2 ⟨x, not_le.1 hx⟩
    · have hE := (Real.exp_pos (-((a + 1) * upT u))).le
      rw [← ENNReal.ofReal_add hE hE, ← ENNReal.ofReal_add (by linarith) (by linarith)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h4 : 4 ≤ Real.exp (upT u) := by linarith [Real.add_one_le_exp (upT u)]
      calc _ = 4 * Real.exp (-((a + 1) * upT u)) := by ring
        _ ≤ Real.exp (upT u) * Real.exp (-((a + 1) * upT u)) := mul_le_mul_of_nonneg_right h4 hE
        _ = _ := by rw [← Real.exp_add]; ring_nf
  -- one partition for the state after the return
  have hell1 : 1 ≤ u * Real.exp (t / 2) / h := by
    rw [le_div_iff₀ hh, one_mul]
    exact hs.base.mesh.2.trans (one_le_mul_of_one_le_of_one_le hu1 (Real.one_le_exp (by linarith)))
  have hell2 : u * Real.exp (t / 2) / h ≤ l := by
    have h1 : u ≤ Real.exp (upT u) := (Real.log_le_iff_le_exp hu0).1 (by
      have := HU u hu4
      linarith)
    rw [div_le_iff₀ hh, mul_comm (l : ℝ)]
    refine le_trans ?_ hs.side.1
    calc u * Real.exp (t / 2) ≤ Real.exp (upT u) * Real.exp (t / 2) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (upT u + t / 2) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  obtain ⟨G', hG', hG'c⟩ := cyclicGrid_exists l hell1 hell2
  have hlot : Real.exp (-t) ≤ lo :=
    (Real.exp_le_exp.2 (by nlinarith)).trans hlo
  have hafter := fun ω (hω : ω ∈ A ∩ {ω | Tst (X ω) ω}) =>
    HA l kt n N Ωs (gridMeasure P) u M dd h t (e + CD * Real.sqrt (upT u / u)) Cc c₂ lo H m₀ g n₀ kw
      ka k₁ Fa R BA Aw ι kk S cell net (X ω) ω (hs.mono h0 e2 hT0) hR (hAA hω.1) rfl ht0 htT hS hlot
      hH (hTω ω hω)
  refine ⟨A ∩ {ω | Tst (X ω) ω}, G', Set.inter_subset_left, hA'm, hprob,
    fun X₀ P₀ => hA'm.inter (hokm X₀ P₀), fun ε₂' hs2 ω hω =>
      step_guard hs2 rfl ⟨ht0, htT⟩ hC hlo (hTω ω hω), fun htε heε => ?_⟩
  -- the surviving tiles are known at the node
  have hX'm : ∀ X₀, MeasurableSet[gridPast k₁] {ω | X' ω = X₀} := fun X₀ => by
    refine step_meas_set (Q := fun X₁ ω =>
      afterRet u h t Fa (actCh Aw R BA ω) (ok ω X₁) X₁ = X₀) hX1 fun X₁ => ?_
    have e : {ω | afterRet u h t Fa (actCh Aw R BA ω) (ok ω X₁) X₁ = X₀} =
        ⋂ b, {ω | (b ∈ X₁ ∧ ¬ (EligComp u h t Fa (actCh Aw R BA ω) X₁
          (compOf (joinG h Fa t) X₁ b) ∧ ok ω X₁ (compOf (joinG h Fa t) X₁ b))) ↔ b ∈ X₀} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.ext_iff, afterRet, Finset.mem_filter]
    rw [e]
    have hel := fun P => gridPast_mono hkw1 _ (step_elig hR t X₁ P)
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k₁
    refine MeasurableSet.iInter fun b => ?_
    have hW := (hel (compOf (joinG h Fa t) X₁ b)).inter (hokm X₁ (compOf (joinG h Fa t) X₁ b))
    by_cases b1 : b ∈ X₁ <;> by_cases b0 : b ∈ X₀ <;>
      simp only [b1, b0, true_and, false_and, iff_true, iff_false, not_not]
    · exact hW.compl
    · exact hW
    · exact MeasurableSet.const _
    · exact MeasurableSet.const _
  have hopm : Measurable[gridPast k₁] fun ω => tileOp (R ω) (X' ω) := by
    have h1 := fun X₀ => (step_pt (fun b => (hR.meas.2 b).1) X₀).2.mono
      (gridPast_mono hkw1) le_rfl
    intro B hB
    exact step_meas_set (Q := fun X₀ ω => tileOp (R ω) X₀ ∈ B) hX'm fun X₀ => h1 X₀ hB
  have hpert := HP l kt _ (gridPast kw) (gridMeasure P) u h (4 - dd) Aw Fa R BA
    (hs.mono h0 e5 hT0) hR
  refine ⟨⟨⟨hn1', hn5, ht60, htε⟩, ⟨hA'm, hopm⟩, fun ω => ?_, fun ω _ => (hpert ω _).2,
    fun ω hω => (hafter ω hω).1, fun ω hω => ?_, fun ω hω => (hafter ω hω).2.2.1, ?_⟩, hX'm,
    fun ω hω i hi => (hafter ω hω).2.2.2 i hi⟩
  · rw [hc4]
    exact (hpert ω _).1
  · have h1 := (hafter ω hω).2.1 G' hG' hG'c
    exact { h1 with emp := i9_empErr_mono h1.emp (by linarith [HE u hu3]) }
  · rw [hc5, hc6]
    exact ⟨hA.center.1, add_nonneg hA.center.2.1 (Real.rpow_nonneg hu0.le _), heε⟩

end AndersonEdge
