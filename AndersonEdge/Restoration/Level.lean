module

public import AndersonEdge.Assembly.Gates
public import AndersonEdge.Restoration.NextRecord
public import AndersonEdge.Returns.Remote
public import AndersonEdge.Common.NextRecord

/-!
# The return at a level of the path

§42.3 [sub:restoration-3] with §43.4 [sub:joint-4]: the parts that are restored at a level, their
geometry, and the hypotheses of the return with the exponents of the level.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Spatial
open Anderson2D.Forest AndersonEdge.Lower

noncomputable section

namespace AndersonEdge

/-- The exponent of the regularizer at a level: `1/200` at an ordinary level and `b₀a_s` at the late
round `s`, (42.3) [eq:L37]. -/
def retB (b₀ u : ℝ) (m : ℕ) : ℝ := if m ≤ numOrd then 1 / 200 else b₀ * lateSlope u (m - numOrd)

/-- The exponent `θa_n` of the tests at a level, (42.4) [eq:L38]. -/
def retT (θ u : ℝ) (m : ℕ) : ℝ := θ * levelSlope u m

/-! ### Parts of a graph -/

/-- A part of `A` is the part of each of its elements. -/
private lemma level_part_eq {α : Type*} [Finite α] {G : SimpleGraph α} {A P : Finset α}
    (hP : P ∈ partsIn G A) {a : α} (ha : a ∈ P) : partOf G A a = P := by
  classical
  have := Fintype.ofFinite α
  have haA : a ∈ A := ((partsIn_partition G A).1 a).2 ⟨P, hP, ha⟩
  have hself : a ∈ partOf G A a := by
    unfold partOf
    exact Finset.mem_filter.2 ⟨haA, haA, haA, SimpleGraph.Reachable.refl _⟩
  have hQ : partOf G A a ∈ partsIn G A := by
    unfold partsIn
    exact Finset.mem_image_of_mem _ haA
  by_contra h
  exact Finset.disjoint_left.1 ((partsIn_partition G A).2.1 hQ hP h) hself ha

/-- A part of `A` holds the neighbours in `A` of its elements. -/
private lemma level_part_adj {α : Type*} [Finite α] {G : SimpleGraph α} {A P : Finset α}
    (hP : P ∈ partsIn G A) {a b : α} (ha : a ∈ P) (hb : b ∈ A) (h : G.Adj a b) : b ∈ P := by
  classical
  have := Fintype.ofFinite α
  have haA : a ∈ A := ((partsIn_partition G A).1 a).2 ⟨P, hP, ha⟩
  rw [← level_part_eq hP ha]
  unfold partOf
  have hind : (G.induce (A : Set α)).Adj ⟨a, haA⟩ ⟨b, hb⟩ := h
  exact Finset.mem_filter.2 ⟨hb, haA, hb, hind.reachable⟩

/-- An element of `A` outside a part of the graph of the level `m` is at distance more than
`e^{10T_m}` from the part, §25.4 [sub:common-path-4]. -/
private lemma level_far {α : Type*} [Fintype α] {Λ : LevelData} {ds : α → α → ℝ} {B : α → ℝ}
    {m : ℕ} {A P : Finset α} (hP : P ∈ partsIn (actGraph Λ ds B m) A) {a b : α} (ha : a ∈ P)
    (hb : b ∈ A) (hbP : b ∉ P) : Real.exp (10 * Λ.time m) < ds a b := by
  by_contra h
  have hab : a ≠ b := fun e => hbP (e ▸ ha)
  have hadj : (actGraph Λ ds B m).Adj a b := by
    unfold actGraph distGraph
    rw [SimpleGraph.sup_adj, SimpleGraph.fromRel_adj]
    exact Or.inl ⟨hab, Or.inl (not_lt.1 h)⟩
  exact hbP (level_part_adj hP ha hb hadj)

/-! ### Real symmetric matrices -/

private lemma level_realSym_diag {l : ℕ} [NeZero l] (f : Site l → ℝ) :
    RealSym (diagonal fun x => ((f x : ℝ) : ℂ)) := by
  refine ⟨Matrix.IsHermitian.ext fun x z => ?_, fun x z => ?_⟩
  · by_cases h : x = z
    · subst h
      rw [Matrix.diagonal_apply_eq]
      exact Complex.conj_ofReal _
    · rw [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ (Ne.symm h), star_zero]
  · by_cases h : x = z
    · subst h
      rw [Matrix.diagonal_apply_eq, Complex.ofReal_im]
    · rw [Matrix.diagonal_apply_ne _ h, Complex.zero_im]

private lemma level_realSym_sum {l : ℕ} [NeZero l] {ι : Type*} (s : Finset ι)
    (M : ι → Matrix (Site l) (Site l) ℂ) (h : ∀ i ∈ s, RealSym (M i)) :
    RealSym (∑ i ∈ s, M i) := by
  have h0 : RealSym (0 : Matrix (Site l) (Site l) ℂ) := ⟨Matrix.isHermitian_zero, fun _ _ => by
    rw [Matrix.zero_apply, Complex.zero_im]⟩
  exact Finset.sum_induction M RealSym (fun _ _ => transferSquares_rs_add) h0 h

private lemma level_realSym_sub {l : ℕ} [NeZero l] {A B : Matrix (Site l) (Site l) ℂ}
    (hA : RealSym A) (hB : RealSym B) : RealSym (A - B) :=
  ⟨hA.1.sub hB.1, fun x z => by rw [Matrix.sub_apply, Complex.sub_im, hA.2, hB.2, sub_zero]⟩

/-! ### Distances and scales -/

private lemma level_torusDist {l : ℕ} [NeZero l] (x z : Site l) :
    AndersonEdge.torusDist x z = Anderson2D.torusDist x z := by
  simp only [AndersonEdge.torusDist, Anderson2D.torusDist, AndersonEdge.cyclicDist,
    Anderson2D.cyclicDist]

/-- Two points of a cyclic arc of length `len` are at distance at most `len`. -/
private lemma level_arc {l : ℕ} [NeZero l] {a x y : ZMod l} {len : ℕ} (hx : (x - a).val < len)
    (hy : (y - a).val < len) : Anderson2D.cyclicDist x y ≤ len := by
  unfold Anderson2D.cyclicDist
  rcases le_total (y - a).val (x - a).val with h | h
  · have e : (x - y).val = (x - a).val - (y - a).val := by
      rw [← ZMod.val_sub h, sub_sub_sub_cancel_right]
    exact (min_le_left _ _).trans (by omega)
  · have e : (y - x).val = (y - a).val - (x - a).val := by
      rw [← ZMod.val_sub h, sub_sub_sub_cancel_right]
    exact (min_le_right _ _).trans (by omega)

/-- Two sites of one cell of a comparable partition are at distance at most `κ₊ℓ`. -/
private lemma level_cell_dist {l : ℕ} [NeZero l] {G : CellGrid l} {κm κp ℓ : ℝ}
    (hG : G.Comparable κm κp ℓ) {I : Fin G.k₁ × Fin G.k₂} {v w : Site l}
    (hv : v ∈ Probe.cellSet G I) (hw : w ∈ Probe.cellSet G I) :
    (Anderson2D.torusDist v w : ℝ) ≤ κp * ℓ := by
  have hv' : G.cell v = I := (Finset.mem_filter.1 hv).2
  have hw' : G.cell w = I := (Finset.mem_filter.1 hw).2
  have h1 : (Anderson2D.cyclicDist v.1 w.1 : ℝ) ≤ κp * ℓ := by
    obtain ⟨a, len, -, -, hiff, -, hlen⟩ := hG.1 I.1
    have := level_arc ((hiff v.1).1 (congrArg Prod.fst hv'))
      ((hiff w.1).1 (congrArg Prod.fst hw'))
    exact le_trans (by exact_mod_cast this) hlen
  have h2 : (Anderson2D.cyclicDist v.2 w.2 : ℝ) ≤ κp * ℓ := by
    obtain ⟨a, len, -, -, hiff, -, hlen⟩ := hG.2 I.2
    have := level_arc ((hiff v.2).1 (congrArg Prod.snd hv'))
      ((hiff w.2).1 (congrArg Prod.snd hw'))
    exact le_trans (by exact_mod_cast this) hlen
  rw [Anderson2D.torusDist, Nat.cast_max]
  exact max_le h1 h2

/-- Every scale of (31.3) [eq:R3] is at least `D^{1.3}`. -/
private lemma level_scale_ge {u : ℝ} (hu : 1 ≤ u) {n : ℕ} (hn : 1 ≤ n) :
    u ^ (13 / 100000 : ℝ) ≤ levelScale u n := by
  have hD : 1 ≤ scaleD u := by
    unfold scaleD
    exact Real.one_le_rpow hu (by norm_num)
  have e : u ^ (13 / 100000 : ℝ) = scaleD u ^ (13 / 10 : ℝ) := by
    unfold scaleD
    rw [← Real.rpow_mul (zero_le_one.trans hu)]
    norm_num
  have hord : ∀ k : ℕ, 1 ≤ k → scaleD u ^ (13 / 10 : ℝ) ≤ ordScale u k := by
    intro k hk
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hr : 0 ≤ ordRate := by
      unfold ordRate
      norm_num
    unfold ordScale
    exact Real.rpow_le_rpow_of_exponent_le hD
      (le_add_of_nonneg_right (mul_nonneg hr (by linarith)))
  rw [e]
  unfold levelScale
  split_ifs with h
  · exact hord n hn
  · unfold lateScale
    have h1 : 1 ≤ numOrd := by
      unfold numOrd
      omega
    refine (hord numOrd h1).trans (le_mul_of_one_le_right ?_ (Real.one_le_rpow hD (by positivity)))
    exact Real.rpow_nonneg (zero_le_one.trans hD) _

/-- For `u` large every scale of (31.3) [eq:R3] is at least one and at least `2 log u`. -/
private lemma level_scale_large : ∃ u₀ : ℝ, ∀ u : ℝ, u₀ ≤ u → 1 ≤ u ∧
    ∀ n, 1 ≤ n → 1 ≤ levelScale u n ∧ 2 * Real.log u ≤ levelScale u n := by
  have h := (isLittleO_log_rpow_atTop (r := (13 / 100000 : ℝ)) (by norm_num)).bound
    (c := 1 / 2) (by norm_num)
  obtain ⟨u₁, h₁⟩ := Filter.eventually_atTop.1 h
  refine ⟨max u₁ 1, fun u hu => ?_⟩
  obtain ⟨g1, g2⟩ := max_le_iff.1 hu
  refine ⟨g2, fun n hn => ?_⟩
  have h2 := h₁ u g1
  rw [Real.norm_of_nonneg (Real.log_nonneg g2),
    Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans g2) _)] at h2
  have h3 := level_scale_ge g2 hn
  exact ⟨(Real.one_le_rpow g2 (by norm_num)).trans h3, by linarith⟩

/-! ### The rows after the legs -/

/-- The rule of the lists with no list and no test is admissible. -/
private lemma level_no_rule : (⟨1, fun _ _ => ∅, fun _ _ _ _ => ∅⟩ : ListRule).Ok := by
  refine ⟨le_rfl, 1, fun H l _ _ => ⟨fun s hs => absurd hs (Set.notMem_empty _),
    fun s hs => absurd hs (Set.notMem_empty _), fun ρ _ x₀ k => ?_, fun τ _ _ c => ?_⟩⟩
  · have e : {s ∈ (∅ : Set (ListIx l)) | s.1 = k ∧ s.Near H.h (H.u ^ ρ) x₀} = ∅ :=
      Set.eq_empty_of_forall_notMem fun s hs => hs.1
    dsimp only
    rw [e]
    exact ⟨Set.finite_empty, by simp [Real.exp_nonneg]⟩
  · exact ⟨MeasurableSet.empty, by simp, fun _ _ _ => Iff.rfl⟩

/-- **Rows that read the constants of the legs**: a statement on the paths holds after the legs if
it holds on every host with `c_* ≤ 1` and `u` large, where the bound of `θ` comes first and the
threshold of `u` may read `θ`, the constant of the entries, the legs and the rate `b`. -/
theorem AfterLegs.of_rows {A₀ J κ a D CG : ℝ} {𝒞 : SiteFam} {w : WarmConst} {up : ℕ → ℕ}
    {R : LegRule} {y : ℕ → LegCore}
    {S : ∀ (_x : ℕ → LegPar) (_K : StageConst) (_H : HostPar) (_b _η : ℝ) {l kt n : ℕ} [NeZero l]
      [NeZero kt] {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)], AsmPath l kt n Ωs → Prop}
    (h : ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ → ∃ Cb₀ : ℝ, ∀ Cb : ℝ, Cb₀ ≤ Cb →
      ∀ x : ℕ → LegPar, LegsFit up R J D y 1 x → ∀ b : ℝ, 0 < b → ∃ u₁ : ℝ,
      ∀ (𝒲 : ListRule) (cV CL : ℝ) (C4 : ℕ → ℝ) (H : HostPar) (η cs : ℝ) (l kt n : ℕ) [NeZero l]
        [NeZero kt] (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (Q : AsmPath l kt n Ωs)
        (ε N0 AF : ℝ), u₁ ≤ H.u → 1 ≤ H.T → H.T ≤ H.u → 0 < cs →
        HostParams cs J 1 H.u H.T H.M H.d l →
        Q.Ok (stageOf w x CG θ Cb 𝒲 cV CL C4) H A₀ κ 𝒞 a ε N0 AF D →
        S x (stageOf w x CG θ Cb 𝒲 cV CL C4) H b η Q) :
    AfterLegs A₀ J κ 𝒞 w a D up R CG y S := by
  obtain ⟨θ₀, hθ₀, h⟩ := h
  refine ⟨θ₀, hθ₀, fun θ hθ hθ' => ?_⟩
  obtain ⟨Cb₀, h⟩ := h θ hθ hθ'
  refine ⟨Cb₀, fun Cb hCb => ⟨1, one_pos, fun x hx => ⟨_, level_no_rule, fun 𝒲 _ _ cV _ =>
    ⟨0, 0, id, fun CL C4 _ _ _ => ⟨1, one_pos, fun b hb _ => ?_⟩⟩⟩⟩⟩
  obtain ⟨u₁, h⟩ := h Cb hCb x hx b hb
  refine ⟨1, one_pos, fun ε _ _ => ⟨1, one_pos, fun cs hcs hcs' => ⟨0, fun AF _ => ⟨0,
    fun N0 _ η _ => ⟨1, max u₁ (1 / cs), one_pos, fun H l kt n _ _ Ωs _ Q hu hH hQ => ?_⟩⟩⟩⟩⟩
  obtain ⟨hu1, hu2⟩ := max_le_iff.1 hu
  have h0 : 0 < H.u := (one_div_pos.2 hcs).trans_le hu2
  have hT1 : 1 ≤ H.T := by
    rw [hH.time]
    rwa [div_le_iff₀ hcs, mul_comm] at hu2
  have hT2 : H.T ≤ H.u := by
    rw [hH.time]
    exact mul_le_of_le_one_left h0.le hcs'
  exact h 𝒲 cV CL C4 H η cs l kt n Ωs Q ε N0 AF hu1 hT1 hT2 hcs hH hQ

namespace AsmPath

variable {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
  [∀ k, MeasurableSpace (Ωs k)] (Q : AsmPath l kt n Ωs) (K : StageConst) (H : HostPar)

/-- The tiles that are restored at the level `m`: outstanding at the stage `m` and not at the stage
`m + 1`, §31.2. -/
def gone (m : ℕ) (ω : GridSpace (Site l) n Ωs) : Finset (TileIndex kt kt) :=
  Q.left K H ω m \ Q.left K H ω (m + 1)

open Classical in
/-- The parts that are restored at the level `m`. -/
def goneParts (m : ℕ) (ω : GridSpace (Site l) n Ωs) : Finset (Finset (TileIndex kt kt)) :=
  (partsIn (actGraph (schedLevels H.u Q.τ) Q.ds (Q.B ω) m) (Q.out K H ω (m - 1))).filter
    fun S => S ⊆ Q.gone K H m ω

/-- The state at the end of the leg from the stage `m`, before the change there. -/
def endSt (m : ℕ) (ω : GridSpace (Site l) n Ωs) : RespData l :=
  nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H m ω) (Q.nd (m + 1)) ω

/-- The state at the start of the leg from the stage `m + 1`, after the change there. -/
def newSt (m : ℕ) (ω : GridSpace (Site l) n Ωs) : RespData l :=
  nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H (m + 1) ω) (Q.nd (m + 1)) ω

/-- The operator with the native potential at the end of the leg from the stage `m`. -/
def endOp (m : ℕ) (ω : GridSpace (Site l) n Ωs) : Matrix (Site l) (Site l) ℂ :=
  respHam' (Q.op K H m ω) (nodePt Q.g H.u Q.n₀ (Q.nd (m + 1)) ω).1

/-- **The hypotheses of the return at the level `m` hold on the path**, §42.3 [sub:restoration-3]:
with the constants `r`, the regularizer `e^{−b₀a_st}` and the tests `θa_s`; the charge is at most
`s₀u`, and `u` and `αt/log(eu)` are at least `M`. If nothing is restored, the charge is zero. -/
def RetAt (r : RetConst) (b₀ s₀ M : ℝ) (m : ℕ) (ω : GridSpace (Site l) n Ωs) : Prop :=
  let b := retB b₀ H.u m
  let τ := retT K.θ H.u m
  TestExp r.k b τ (τ / 100) ∧ M ≤ H.u ∧
    M * Real.log (Real.exp 1 * H.u) ≤ τ / 100 * Q.t H (m + 1) ∧
    ∃ (Δc : Fin (Q.G (m + 1)).k₁ × Fin (Q.G (m + 1)).k₂ → Matrix (Site l) (Site l) ℂ)
      (Sc : Fin (Q.G (m + 1)).k₁ × Fin (Q.G (m + 1)).k₂ → Finset (Site l)) (κc : ℝ),
      (1 ≤ κc ∨ (κc = 0 ∧ tilePt (Q.R 1 ω) (Q.gone K H m ω) = 0)) ∧ κc / H.u ≤ s₀ ∧
      ReturnHyp (Q.endOp K H m ω) (4 - H.d) (Q.endSt K H m ω) (Q.G (m + 1))
        (tilePt (Q.R 1 ω) (Q.gone K H m ω)) Δc Sc (1 / 4) 4 r.clo r.chi r.k r.S r.q r.Hn r.An b
        τ (τ / 100) (Q.t H (m + 1)) (-(2 * Real.log H.h)) (H.u ^ r.Cpol) κc

/-- The joint bound of the return at the level `m`, inside the event of the selection of the sites
of §36 [sec:centers]: with the estimates through the left limit and, at a late round, the tests of
all parts, the hypotheses of the return fail with probability at most `3e^{−(A₀+8)T}`. -/
def RetBound (A₀ κ a b : ℝ) (𝒞 : SiteFam) (r : RetConst) (b₀ s₀ M : ℝ) (m : ℕ) : Prop :=
  ∀ St, Q.Centers K H A₀ κ 𝒞 St → ∀ 𝒩, Q.NatEvents H A₀ 𝒩 →
    gridMeasure Q.P (Q.Reach K H m ∩ {ω | Q.LeftRec K H m ω ∧ (numOrd < m → Q.LateRec K H m ω) ∧
      ¬ Q.RetAt K H r b₀ s₀ M m ω} ∩ St ∩ (⋂ r, 𝒩 r) ∩ Q.Forest K H 𝒩 a b (forestRate A₀)) ≤
      3 * ENNReal.ofReal (Real.exp (-((A₀ + 8) * H.T)))

/-- A smaller bound of the relative charge and a larger constant `M ≥ 1` ask for more. -/
theorem RetAt.mono {r : RetConst} {b₀ s₀ s₀' M M' : ℝ} (hs : s₀ ≤ s₀') (hM : M' ≤ M) (h1 : 1 ≤ M)
    {m : ℕ} {ω : GridSpace (Site l) n Ωs} (h : Q.RetAt K H r b₀ s₀ M m ω) :
    Q.RetAt K H r b₀ s₀' M' m ω := by
  obtain ⟨g1, g2, g3, Δc, Sc, κc, g4, g5, g6⟩ := h
  have h0 : 0 ≤ Real.log (Real.exp 1 * H.u) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le (Real.one_le_exp zero_le_one) (h1.trans g2))
  exact ⟨g1, hM.trans g2, (mul_le_mul_of_nonneg_right hM h0).trans g3, Δc, Sc, κc, g4,
    g5.trans hs, g6⟩

/-- The operator of a stage is real symmetric, with and without the native potential. -/
theorem op_real {A₀ κ a ε N0 AF D : ℝ} {𝒞 : SiteFam} (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (m : ℕ)
    (ω : GridSpace (Site l) n Ωs) : RealSym (Q.op K H m ω) ∧ RealSym (Q.endOp K H m ω) := by
  have h : RealSym (Q.op K H m ω) := by
    unfold op tileOp
    refine level_realSym_sub Probe.realSym_hopping (level_realSym_sum _ _ fun x _ => ?_)
    unfold R
    exact transferSquares_rs_add (hQ.resid.real ω x).1 (level_realSym_diag _)
  refine ⟨h, ?_⟩
  unfold endOp respHam'
  exact transferSquares_rs_add h (level_realSym_diag _)

/-- Up to the last level the outstanding set at the stage `m` is the set after the level `m − 1`. -/
private lemma level_left {m : ℕ} (hm : m ≤ lastLevel) (ω : GridSpace (Site l) n Ωs) :
    Q.left K H ω m = Q.out K H ω (m - 1) := by
  unfold left
  exact ite_eq_left hm

/-- The outstanding set does not grow at a level. -/
private lemma level_left_sub {m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ lastLevel)
    (ω : GridSpace (Site l) n Ωs) : Q.left K H ω (m + 1) ⊆ Q.left K H ω m := by
  classical
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  by_cases h : r + 1 + 1 ≤ lastLevel
  · rw [Q.level_left K H h, Q.level_left K H h2, Nat.add_sub_cancel, Nat.add_sub_cancel, out]
    exact Finset.filter_subset _ _
  · have e : Q.left K H ω (r + 1 + 1) = ∅ := by
      unfold left
      exact ite_eq_right h
    rw [e]
    exact Finset.empty_subset _

/-- Whether a tile stays outstanding after a level depends on its part only, §31.2. -/
private lemma level_left_part {m : ℕ} (h1 : 1 ≤ m) {ω : GridSpace (Site l) n Ωs}
    {S : Finset (TileIndex kt kt)}
    (hS : S ∈ partsIn (actGraph (schedLevels H.u Q.τ) Q.ds (Q.B ω) m) (Q.out K H ω (m - 1)))
    {x z : TileIndex kt kt} (hx : x ∈ S) (hz : z ∈ S) (h : x ∈ Q.left K H ω (m + 1)) :
    z ∈ Q.left K H ω (m + 1) := by
  classical
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  by_cases hm : r + 1 + 1 ≤ lastLevel
  · rw [Q.level_left K H hm, Nat.add_sub_cancel, out, Finset.mem_filter] at h ⊢
    rw [Nat.add_sub_cancel] at hS
    have hzA : z ∈ Q.out K H ω r := ((partsIn_partition _ _).1 z).2 ⟨S, hS, hz⟩
    refine ⟨hzA, ?_⟩
    have h2 := h.2
    simp only [level_part_eq hS hx] at h2
    simp only [level_part_eq hS hz]
    exact h2
  · have e : Q.left K H ω (r + 1 + 1) = ∅ := by
      unfold left
      exact ite_eq_right hm
    rw [e] at h
    exact absurd h (Finset.notMem_empty _)

/-- **The parts of a return**, §§31.2 and 42.3 [sub:restoration-3]: at a level `m ≥ 1` the operator
after the change is the one before it with the restored parts; they are whole components of the
graph of the level, disjoint, and every one of them is tested and has passed. -/
theorem gone_parts {A₀ κ a ε N0 AF D : ℝ} {𝒞 : SiteFam} (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) {m : ℕ}
    (h1 : 1 ≤ m) (h2 : m ≤ lastLevel) (ω : GridSpace (Site l) n Ωs) :
    Q.op K H (m + 1) ω = Q.op K H m ω + tilePt (Q.R 1 ω) (Q.gone K H m ω) ∧
      tilePt (Q.R 1 ω) (Q.gone K H m ω) = ∑ S ∈ Q.goneParts K H m ω, tilePt (Q.R 1 ω) S ∧
      ∀ S ∈ Q.goneParts K H m ω, S.Nonempty ∧
        (m ≤ numOrd → Eligible (schedLevels H.u Q.τ) Q.ds (Q.B ω) m S ∧ ω ∉ Q.Fail K H m S) ∧
        (numOrd < m → Q.Tested K H m S ω ∧ (Q.LateRec K H m ω → ω ∉ Q.Fail K H m S)) := by
  classical
  have hleft := Q.level_left K H h2 ω
  have hsub := Q.level_left_sub K H h1 h2 ω
  have hop : Q.op K H (m + 1) ω = Q.op K H m ω + tilePt (Q.R 1 ω) (Q.gone K H m ω) := by
    unfold op gone
    rw [min_eq_right h1, min_eq_right (by omega : 1 ≤ m + 1),
      tileOp_restore _ Finset.sdiff_subset, Finset.sdiff_sdiff_eq_self hsub]
  have hU : Q.gone K H m ω = (Q.goneParts K H m ω).biUnion id := by
    ext x
    rw [Finset.mem_biUnion]
    constructor
    · intro hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.1 hx
      rw [hleft] at hx1
      obtain ⟨S, hS, hxS⟩ := ((partsIn_partition
        (actGraph (schedLevels H.u Q.τ) Q.ds (Q.B ω) m) _).1 x).1 hx1
      refine ⟨S, Finset.mem_filter.2 ⟨hS, fun z hz => Finset.mem_sdiff.2 ⟨?_, ?_⟩⟩, hxS⟩
      · rw [hleft]
        exact ((partsIn_partition _ _).1 z).2 ⟨S, hS, hz⟩
      · exact fun h => hx2 (Q.level_left_part K H h1 hS hz hxS h)
    · rintro ⟨S, hS, hxS⟩
      exact (Finset.mem_filter.1 hS).2 hxS
  have hd : (Q.goneParts K H m ω : Set (Finset (TileIndex kt kt))).PairwiseDisjoint id :=
    (partsIn_partition _ _).2.1.subset (Finset.coe_subset.2 (Finset.filter_subset _ _))
  refine ⟨hop, ?_, fun S hS => ?_⟩
  · unfold tilePt
    rw [hU, Finset.sum_biUnion hd]
    simp only [id]
  obtain ⟨hSp, hSg⟩ := Finset.mem_filter.1 hS
  obtain ⟨x, hx⟩ : S.Nonempty := (partsIn_partition _ _).2.2.1 S hSp
  obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.1 (hSg hx)
  rw [hleft] at hx1
  have hpart := level_part_eq hSp hx
  have hstay : m + 1 ≤ lastLevel → x ∉ Q.out K H ω m := fun hm h =>
    hx2 (by rwa [Q.level_left K H hm, Nat.add_sub_cancel])
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hx1 hpart
  refine ⟨⟨x, hx⟩, fun hm => ?_, fun hm => ?_⟩
  · have hlast : r + 1 + 1 ≤ lastLevel := by
      unfold lastLevel numLate
      omega
    have h3 : ¬ (Eligible (schedLevels H.u Q.τ) Q.ds (Q.B ω) (r + 1) S →
        ¬ Q.passes K H (r + 1) (Q.out K H ω r) S ω) := by
      intro h
      refine hstay hlast ?_
      rw [out, Finset.mem_filter]
      refine ⟨hx1, ?_⟩
      simp only [hpart, ite_eq_left hm]
      exact h
    obtain ⟨h4, h5⟩ := Classical.not_imp.1 h3
    have h6 := not_not.1 h5
    exact ⟨h4, fun h => h h6⟩
  · have hT : Q.Tested K H (r + 1) S ω := by
      refine ⟨hSp, ?_⟩
      rcases h2.eq_or_lt with h | h
      · exact Or.inl h
      refine Or.inr (not_lt.1 fun hc => hstay h ?_)
      rw [out, Finset.mem_filter]
      refine ⟨hx1, ?_⟩
      simp only [hpart, ite_eq_right (not_le.2 hm)]
      exact hc
    exact ⟨hT, fun h => h S hT⟩

/-- A nonzero entry of the residual of a set of tiles has both its sites in the region of one tile
of the set. -/
private lemma level_entry {κ : ℝ} (hr : Q.Resid H κ) {ω : GridSpace (Site l) n Ωs}
    {S : Finset (TileIndex kt kt)} {x z : Site l} (h : tilePt (Q.R 1 ω) S x z ≠ 0) :
    ∃ b ∈ S, x ∈ Q.Fa b ∧ z ∈ Q.Fa b := by
  rw [tilePt, Matrix.sum_apply] at h
  obtain ⟨b, hb, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨b, hb, ?_⟩
  by_cases h0 : Q.Rs ω b x z = 0
  · unfold R at hne
    rw [Matrix.add_apply, h0, zero_add] at hne
    by_cases hxz : x = z
    · subst hxz
      rw [Matrix.diagonal_apply_eq, ite_eq_right one_ne_zero] at hne
      have := (hr.supp ω b).2.1 x (Or.inr (Complex.ofReal_ne_zero.1 hne))
      exact ⟨this, this⟩
    · exact absurd (Matrix.diagonal_apply_ne _ hxz) hne
  · exact (hr.supp ω b).1 x z h0

/-- **The restored parts are far from the surviving tiles**, §§25.4, 42.3 [sub:restoration-3]: the
distance is at least `e^{10t}` at the time `t` of the level. -/
theorem gone_separated {A₀ κ a ε N0 AF D : ℝ} {𝒞 : SiteFam} (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D)
    {m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ lastLevel) (ω : GridSpace (Site l) n Ωs) :
    Separated (tilePt (Q.R 1 ω) (Q.gone K H m ω)) (tileReg Q.Fa (Q.left K H ω (m + 1)))
      (Q.t H (m + 1)) (-(2 * Real.log H.h)) := by
  intro x z v hΔ hv
  obtain ⟨b, hb, hxb⟩ : ∃ b ∈ Q.gone K H m ω, x ∈ Q.Fa b := by
    rcases hΔ with h | h
    · obtain ⟨b, hb, h'⟩ := Q.level_entry H hQ.resid h
      exact ⟨b, hb, h'.1⟩
    · obtain ⟨b, hb, h'⟩ := Q.level_entry H hQ.resid h
      exact ⟨b, hb, h'.2⟩
  obtain ⟨c, hc, hvc⟩ := Finset.mem_biUnion.1 hv
  obtain ⟨hb1, hb2⟩ := Finset.mem_sdiff.1 hb
  have hcm := Q.level_left_sub K H h1 h2 ω hc
  rw [Q.level_left K H h2] at hb1 hcm
  obtain ⟨S, hS, hbS⟩ := ((partsIn_partition
    (actGraph (schedLevels H.u Q.τ) Q.ds (Q.B ω) m) _).1 b).1 hb1
  have hcS : c ∉ S := fun h => hb2 (Q.level_left_part K H h1 hS h hbS hc)
  have hfar : Real.exp (10 * Q.τ m) < Q.ds b c := level_far hS hbS hcm hcS
  have ht : Q.t H (m + 1) = Q.τ m := hQ.times.2.2.2 m h1 h2
  have h3 := (hQ.tiles.2.2.2.2 b c x hxb v hvc).1
  rw [level_torusDist] at h3
  have hh : 0 < H.h := Real.exp_pos _
  have hX : Real.exp (-(2 * Real.log H.h) / 2) = H.h⁻¹ := by
    rw [show -(2 * Real.log H.h) / 2 = -Real.log H.h by ring, Real.exp_neg, Real.exp_log hh]
  rw [hX, ht, ← div_eq_mul_inv, div_le_iff₀ hh, mul_comm (Anderson2D.torusDist x v : ℝ)]
  exact hfar.le.trans h3

/-- **One restored part for each cell**, §§25.4, 42.3 [sub:restoration-3]: on the rows within
`e^{4t}` scaled units of a cell the restored matrix is that of one part, or zero. -/
theorem gone_cell (κ : ℝ) : ∃ u₀ : ℝ, ∀ (H : HostPar) (K : StageConst) (l kt n : ℕ) [NeZero l]
    [NeZero kt] (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (Q : AsmPath l kt n Ωs)
    (A₀ a ε N0 AF D : ℝ) (𝒞 : SiteFam), u₀ ≤ H.u → Q.Ok K H A₀ κ 𝒞 a ε N0 AF D → ∀ m, 1 ≤ m →
    m ≤ lastLevel → ∀ (ω : GridSpace (Site l) n Ωs) (I : Fin (Q.G (m + 1)).k₁ ×
      Fin (Q.G (m + 1)).k₂), ∃ S : Finset (TileIndex kt kt),
      (S = ∅ ∨ S ∈ Q.goneParts K H m ω) ∧
      ∀ x z, (∃ v ∈ Probe.cellSet (Q.G (m + 1)) I, (torusDist x v : ℝ) ≤
        Real.exp (4 * Q.t H (m + 1)) * Real.exp (-(2 * Real.log H.h) / 2)) →
        tilePt (Q.R 1 ω) (Q.gone K H m ω) x z = tilePt (Q.R 1 ω) S x z := by
  obtain ⟨u₀, hu₀⟩ := level_scale_large
  refine ⟨u₀, fun H K l kt n _ _ Ωs _ Q A₀ a ε N0 AF D 𝒞 hu hQ m h1 h2 ω I => ?_⟩
  obtain ⟨hu1, hscale⟩ := hu₀ H.u hu
  have hsum := (Q.gone_parts K H hQ h1 h2 ω).2.1
  have ht : Q.t H (m + 1) = Q.τ m := hQ.times.2.2.2 m h1 h2
  have hτ : levelScale H.u m ≤ Q.τ m := (hQ.times.2.2.1 m).1
  have ht1 : 1 ≤ Q.t H (m + 1) := ht ▸ (hscale m h1).1.trans hτ
  have ht2 : 2 * Real.log H.u ≤ Q.t H (m + 1) := ht ▸ (hscale m h1).2.trans hτ
  have hh : 0 < H.h := Real.exp_pos _
  have hX : Real.exp (-(2 * Real.log H.h) / 2) = H.h⁻¹ := by
    rw [show -(2 * Real.log H.h) / 2 = -Real.log H.h by ring, Real.exp_neg, Real.exp_log hh]
  have hG := (hQ.cells.2 (m + 1) (by omega) (by omega)).1.1
  have hℓ : ellAt H.u (gridTime Q.g (Q.nd (m + 1))) =
      H.u * Real.exp (Q.t H (m + 1) / 2) * H.h⁻¹ := by
    have e : gridTime Q.g (Q.nd (m + 1)) / 2 = Q.t H (m + 1) / 2 + -Real.log H.h := by
      unfold t physTime
      ring
    rw [ellAt, e, Real.exp_add, Real.exp_neg, Real.exp_log hh, mul_assoc]
  rw [hℓ] at hG
  -- two parts with a nonzero row within reach of the cell are equal
  have key : ∀ S ∈ Q.goneParts K H m ω, ∀ S' ∈ Q.goneParts K H m ω, ∀ x z x' z' : Site l,
      (∃ v ∈ Probe.cellSet (Q.G (m + 1)) I, (torusDist x v : ℝ) ≤
        Real.exp (4 * Q.t H (m + 1)) * Real.exp (-(2 * Real.log H.h) / 2)) →
      (∃ v ∈ Probe.cellSet (Q.G (m + 1)) I, (torusDist x' v : ℝ) ≤
        Real.exp (4 * Q.t H (m + 1)) * Real.exp (-(2 * Real.log H.h) / 2)) →
      tilePt (Q.R 1 ω) S x z ≠ 0 → tilePt (Q.R 1 ω) S' x' z' ≠ 0 → S' = S := by
    rintro S hS S' hS' x z x' z' ⟨v, hv, hxv⟩ ⟨v', hv', hxv'⟩ hne hne'
    by_contra hSS
    obtain ⟨b, hb, hxb, -⟩ := Q.level_entry H hQ.resid hne
    obtain ⟨c, hc, hxc, -⟩ := Q.level_entry H hQ.resid hne'
    have hSp := (Finset.mem_filter.1 hS).1
    have hSp' := (Finset.mem_filter.1 hS').1
    have hcS : c ∉ S := fun h => hSS ((level_part_eq hSp' hc).symm.trans (level_part_eq hSp h))
    have hcm := ((partsIn_partition _ _).1 c).2 ⟨S', hSp', hc⟩
    have hfar : Real.exp (10 * Q.τ m) < Q.ds b c := level_far hSp hb hcm hcS
    have h3 := (hQ.tiles.2.2.2.2 b c x hxb x' hxc).1
    rw [level_torusDist] at h3
    rw [level_torusDist, hX, ← div_eq_mul_inv, le_div_iff₀ hh] at hxv hxv'
    have hvv := level_cell_dist hG hv hv'
    rw [← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ hh] at hvv
    have htri : (Anderson2D.torusDist x x' : ℝ) ≤ Anderson2D.torusDist x v +
        Anderson2D.torusDist v v' + Anderson2D.torusDist x' v' := by
      have g1 := transferSquares_torusDist_triangle x v x'
      have g2 := transferSquares_torusDist_triangle v v' x'
      rw [transferSquares_torusDist_comm v' x'] at g2
      exact_mod_cast (by omega : Anderson2D.torusDist x x' ≤ Anderson2D.torusDist x v +
        Anderson2D.torusDist v v' + Anderson2D.torusDist x' v')
    have h4 := mul_le_mul_of_nonneg_left htri hh.le
    have hue : H.u ≤ Real.exp (Q.t H (m + 1) / 2) := by
      have g := Real.exp_le_exp.2 (show Real.log H.u ≤ Q.t H (m + 1) / 2 by linarith)
      rwa [Real.exp_log (zero_lt_one.trans_le hu1)] at g
    have h5 : H.u * Real.exp (Q.t H (m + 1) / 2) ≤ Real.exp (4 * Q.t H (m + 1)) := by
      refine (mul_le_mul_of_nonneg_right hue (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have h6 : 4 * Real.exp (4 * Q.t H (m + 1)) ≤ Real.exp (10 * Q.t H (m + 1)) := by
      have g1 : (4 : ℝ) ≤ Real.exp (6 * Q.t H (m + 1)) := by
        have := Real.add_one_le_exp (6 * Q.t H (m + 1))
        linarith
      refine (mul_le_mul_of_nonneg_right g1 (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add]
      ring_nf
    rw [← ht] at hfar
    exact absurd (hfar.trans_le h3) (not_lt.2 (by nlinarith))
  by_cases hex : ∃ S ∈ Q.goneParts K H m ω, ∃ x z : Site l,
      (∃ v ∈ Probe.cellSet (Q.G (m + 1)) I, (torusDist x v : ℝ) ≤
        Real.exp (4 * Q.t H (m + 1)) * Real.exp (-(2 * Real.log H.h) / 2)) ∧
      tilePt (Q.R 1 ω) S x z ≠ 0
  · obtain ⟨S, hS, x₁, z₁, hv₁, hne₁⟩ := hex
    refine ⟨S, Or.inr hS, fun x z hv => ?_⟩
    rw [hsum, Matrix.sum_apply]
    refine Finset.sum_eq_single_of_mem S hS fun S' hS' hSS => ?_
    by_contra h0
    exact hSS (key S hS S' hS' x₁ z₁ x z hv₁ hv hne₁ h0)
  · refine ⟨∅, Or.inl rfl, fun x z hv => ?_⟩
    have e : tilePt (Q.R 1 ω) (∅ : Finset (TileIndex kt kt)) x z = 0 := by
      rw [tilePt, Finset.sum_empty, Matrix.zero_apply]
    rw [hsum, Matrix.sum_apply, e]
    refine Finset.sum_eq_zero fun S hS => ?_
    by_contra h0
    exact hex ⟨S, hS, x, z, hv, h0⟩

/-- The state after the change is the state at the restored root: if the hypotheses of the return
hold and `ν'` is a positive root with a gap for the restored operator, then the point is in the
domain of the root after the change, §42.3 [sub:restoration-3]. -/
theorem newSt_restored {A₀ κ a ε N0 AF D : ℝ} {𝒞 : SiteFam} (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D)
    (hu : 1 ≤ H.u) {m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ lastLevel) {ω : GridSpace (Site l) n Ωs}
    {q : ℝ} (hq : q < 1) {ν' : Site l → ℂ}
    (h : IsGappedRoot (Q.endOp K H m ω + tilePt (Q.R 1 ω) (Q.gone K H m ω)) (4 - H.d)
      (Q.endSt K H m ω).β q ν') :
    nodePt Q.g H.u Q.n₀ (Q.nd (m + 1)) ω ∈ rootDomain' (Q.op K H (m + 1) ω) (4 - H.d) (1 / H.u) ∧
      Q.newSt K H m ω = restored (Q.endOp K H m ω) (tilePt (Q.R 1 ω) (Q.gone K H m ω)) (4 - H.d)
        (Q.endSt K H m ω) ν' := by
  have hop := (Q.gone_parts K H hQ h1 h2 ω).1
  have hsym := (Q.op_real K H hQ m ω).1
  have hΔ : RealSym (tilePt (Q.R 1 ω) (Q.gone K H m ω)) := by
    unfold tilePt
    refine level_realSym_sum _ _ fun x _ => ?_
    unfold R
    exact transferSquares_rs_add (hQ.resid.real ω x).1 (level_realSym_diag _)
  have hγ : 0 < 1 / H.u := one_div_pos.2 (zero_lt_one.trans_le hu)
  have hd : (Q.endSt K H m ω).m = 1 / (1 / H.u) ∧ (Q.endSt K H m ω).β =
      remVar (1 / H.u) (nodePt Q.g H.u Q.n₀ (Q.nd (m + 1)) ω).2 := by
    simp only [endSt, nodeSt, stateData', and_self]
  have eop : Q.endOp K H m ω =
      respHam' (Q.op K H m ω) (nodePt Q.g H.u Q.n₀ (Q.nd (m + 1)) ω).1 := by
    simp only [endOp]
  have enew : Q.newSt K H m ω = stateData' (Q.op K H (m + 1) ω) (4 - H.d) (1 / H.u)
      (nodePt Q.g H.u Q.n₀ (Q.nd (m + 1)) ω) := by
    simp only [newSt, nodeSt]
  rw [eop] at h ⊢
  have h' := state_restored hsym hΔ hγ (Z := (nodePt Q.g H.u Q.n₀ (Q.nd (m + 1)) ω).1)
    (s := (nodePt Q.g H.u Q.n₀ (Q.nd (m + 1)) ω).2) hd h hq
  rw [Prod.mk.eta, ← hop] at h'
  rw [enew]
  exact h'

end AsmPath

end AndersonEdge
