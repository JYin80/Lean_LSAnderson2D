module

public import AndersonEdge.Assembly.Gates
public import AndersonEdge.Native.Event
public import Anderson2D.Assign.RunTools

/-!
# The legs on the path

§43.4 [sub:joint-4]: the interval between two stages, with the event that the first one is reached,
is a leg in the sense of §34.1 [sub:response-1]; so the estimate of the leg holds on the path, up to
the left limit at the next stage.
-/

@[expose] public section

open MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial Anderson2D.Forest
open AndersonEdge.Lower

noncomputable section

namespace AndersonEdge

section End

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- A larger bound of an operator norm. -/
theorem opNormLe_mono {M : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (h : OpNormLe M s) (hs : 0 ≤ s)
    (hst : s ≤ t) : OpNormLe M t := fun x => (h x).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hs hst 2) (Finset.sum_nonneg fun _ _ => by positivity))

/-- At the end of a leg of elapsed time at least four the gap is `1/32`, §34.1 [sub:response-1]:
`e^{−4}/16 + 1/64 + 1/200 ≤ 1/32`. -/
theorem gap_at_end {c : LegLow} {O : LegOut} {k : ℕ} {Ch CD : ℝ} {L : Leg l n Ωs}
    {ω : GridSpace (Site l) n Ωs} {j : ℕ} (hc : c.Ok) (hq : c.qin ≤ 1 / 16)
    (h : LegGood c O (1 / 8) k Ch CD L ω j) (hj : 4 ≤ L.el j)
    (he : 0 ≤ CD * √(L.p / L.uSize)) (he' : CD * √(L.p / L.uSize) ≤ 1 / 200) :
    OpNormLe (analyticQ (L.dat ω j).G (L.dat ω j).β) (1 / 32) := by
  have h1 : Real.exp (-L.el j) ≤ 1 / 16 := by
    have h2 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h3 : (16 : ℝ) ≤ Real.exp 4 := by
      calc (16 : ℝ) ≤ 2.7 ^ 4 := by norm_num
        _ ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) h2 4
        _ = _ := by rw [← Real.exp_natCast_mul]; norm_num
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (h3.trans (Real.exp_le_exp.2 hj))
  have h0 := Real.exp_pos (-L.el j)
  have h4 := hc.gap.1
  have h5 : Real.exp (-L.el j) * c.qin ≤ 1 / 16 * (1 / 16) := by gcongr
  refine opNormLe_mono h.gap_short ?_ (by nlinarith)
  have h6 : 0 ≤ Real.exp (-L.el j) * c.qin := by positivity
  nlinarith

/-- The output of a leg as the record before the change at its last node. -/
theorem record_at_end {c : LegLow} {O : LegOut} {S : LegStop} {Ch CD eM ε N0 AF D : ℝ}
    (L : Leg l n Ωs) (hL : L.Adm c ε N0 AF D) (hc : c.Ok) (hq : c.qin ≤ 1 / 16)
    (hm : c.ym ≤ L.m₀.im ∧ L.m₀.im ≤ c.Yp) {ω : GridSpace (Site l) n Ωs}
    (h : RespGood c O S (1 / 8) Ch CD eM L ω L.nT) (hj : 4 ≤ L.el L.nT)
    (he : 0 ≤ CD * √(L.p / L.uSize)) (he' : CD * √(L.p / L.uSize) ≤ 1 / 200) :
    StartState (nextLow c O (1 / 32)) S.k Ch (O.C * (1 + L.bi + L.bs) + CD * L.dev L.nT)
      (L.ei + CD * √(L.p / L.uSize)) L.m₀ (L.Gs L.nT) (L.H0 ω) L.E L.γ (L.t L.nT)
        (L.st ω L.nT).2 :=
  next_start L hL hm le_rfl h.good (gap_at_end hc hq h.good hj he he')

end End

variable {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
  [∀ k, MeasurableSpace (Ωs k)]

/-- The node at the end of the leg that starts at the stage `m`; the last leg ends at the time `T`.
-/
def AsmPath.stop (Q : AsmPath l kt n Ωs) (m : ℕ) : ℕ := if m ≤ lastLevel then Q.nd (m + 1) else n

/-- The leg `L` is the interval of the path from the stage `m` on the event that this stage is
reached. -/
structure AsmPath.IsLeg (Q : AsmPath l kt n Ωs) (K : StageConst) (H : HostPar) (m : ℕ)
    (L : Leg l n Ωs) : Prop where
  /-- The grid and the nodes. -/
  nodes : L.g = Q.g ∧ L.k₀ = Q.nd m ∧ L.k₀ + L.nT = Q.stop m
  /-- The size, the energy and the matrix. -/
  data : L.γ = 1 / H.u ∧ L.E = 4 - H.d ∧ L.H0 = Q.op K H m
  /-- The state is the state of the path. -/
  state : ∀ ω, L.z₀ ω = (nodePt Q.g H.u Q.n₀ (Q.nd m) ω).1
  /-- The entrance scales and the center. -/
  scales : L.bi = K.b H.u Q.τ m ∧ L.ei = K.e m ∧ L.m₀ = Q.m₀ ∧ L.part = Q.G m
  /-- The event. -/
  event : L.A = Q.Reach K H m

/-- The statement for one leg with the constants `y` on a grid with the exponent `AF`: if the stage
is reached with positive probability, the interval is a leg with all premises of the estimate for
`y`, and it also has the sizes for a second smallness `ε'` above the empirical error at its start
and a second parameter `N'`; the deviation at its end is small, and before the last leg it lasts at
least the time four and ends with the partition of the next stage. -/
def LegOn (y : LegPar) (ε' N' AF D : ℝ) (Q : AsmPath l kt n Ωs) (K : StageConst) (H : HostPar)
    (m : ℕ) : Prop :=
  H.T ≤ y.c₁ * H.u ∧ ((Q.Reach K H m).Nonempty → ∃ L : Leg l n Ωs, Q.IsLeg K H m L ∧
    y.AF0 ≤ AF ∧ L.gp = y.S.gp ∧ L.Adm y.c y.ε (y.N0 AF) AF D ∧
    (y.e ≤ ε' → L.Adm y.c ε' N' AF D) ∧
    L.FromRest (physTime Q.g H.h (Q.nd m)) (-(2 * Real.log H.h)) ∧ L.Starts y.c y.k y.Ck ∧
    y.CD * √(L.p / L.uSize) ≤ 1 / 200 ∧ L.p ≤ L.uSize ∧
    (m ≤ lastLevel → 4 ≤ L.el L.nT ∧ L.Gs L.nT = Q.G (m + 1)))

/-- With `C_lab ≥ 1` a leg with `p = 1 + log l²` admits all sites as labels, all lattice lines as
cut points, and any scale `ℓ ≥ 1` in the ranges of `Leg.Adm`, §15.2 after (15.5) [eq:F37]. -/
theorem room_sizes (l : ℕ) [NeZero l] (hl : 2 ≤ l) {C ℓ : ℝ} (hC : 1 ≤ C) (hℓ : 1 ≤ ℓ) :
    Real.log (2 + l / ℓ) ≤ C * pVol l ∧
      ((Finset.univ.image fun x : Site l => x).card : ℝ) ≤ Real.exp (C * pVol l) ∧
      ((Finset.range (l + 1)).card : ℝ) ≤ Real.exp (C * pVol l) := by
  have h2 : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have h0 : (0 : ℝ) < (l : ℝ) ^ 2 := by positivity
  have hlog : 0 ≤ Real.log ((l : ℝ) ^ 2) := Real.log_nonneg (by nlinarith)
  have hp : pVol l = 1 + Real.log ((l : ℝ) ^ 2) := rfl
  have h1 : pVol l ≤ C * pVol l := le_mul_of_one_le_left (by rw [hp]; linarith) hC
  have he : Real.exp (pVol l) = Real.exp 1 * (l : ℝ) ^ 2 := by
    rw [hp, Real.exp_add, Real.exp_log h0]
  have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have h4 : 2 * (l : ℝ) ^ 2 ≤ Real.exp (C * pVol l) :=
    (mul_le_mul_of_nonneg_right h3 h0.le).trans (he.symm.le.trans (Real.exp_le_exp.2 h1))
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.log_le_iff_le_exp (by positivity)]
    have : (l : ℝ) / ℓ ≤ l := div_le_self (by linarith) hℓ
    nlinarith
  · have h5 : ((Finset.univ.image fun x : Site l => x).card : ℝ) ≤ (l : ℝ) ^ 2 := by
      have := (Finset.card_image_le (s := Finset.univ) (f := fun x : Site l => x))
      rw [Finset.card_univ, Fintype.card_prod, ZMod.card] at this
      rw [pow_two]; exact_mod_cast this
    linarith
  · rw [Finset.card_range]; push_cast; nlinarith

section Helpers

open Matrix Filter

/-! ### Events with a choice among countably many values -/

/-- A choice among measurable functions by a choice with countably many measurable values. -/
private lemma legs_bind {α β γ : Type*} [MeasurableSpace α] [Countable β] [MeasurableSpace γ]
    {f : α → β} (hf : ∀ b, MeasurableSet {a | f a = b}) {g : β → α → γ}
    (hg : ∀ b, Measurable (g b)) : Measurable fun a => g (f a) a := by
  intro s hs
  have e : (fun a => g (f a) a) ⁻¹' s = ⋃ b, {a | f a = b} ∩ g b ⁻¹' s := by
    ext a
    simp
  rw [e]
  exact MeasurableSet.iUnion fun b => (hf b).inter (hg b hs)

/-- A choice among events by a choice with countably many measurable values. -/
private lemma legs_bind_set {α β : Type*} [MeasurableSpace α] [Countable β] {f : α → β}
    (hf : ∀ b, MeasurableSet {a | f a = b}) {p : β → α → Prop}
    (hp : ∀ b, MeasurableSet {a | p b a}) : MeasurableSet {a | p (f a) a} := by
  have e : {a | p (f a) a} = ⋃ b, {a | f a = b} ∩ {a | p b a} := by
    ext a
    simp
  rw [e]
  exact MeasurableSet.iUnion fun b => (hf b).inter (hp b)

/-- A filtered finite set takes a given value on an event if every condition is an event. -/
private lemma legs_filter {α β : Type*} [MeasurableSpace α] [Finite β] (X : Finset β)
    (p : α → β → Prop) [∀ a, DecidablePred (p a)] (hp : ∀ y, MeasurableSet {a | p a y})
    (T : Finset β) : MeasurableSet {a | X.filter (p a) = T} := by
  have e : {a | X.filter (p a) = T} = ⋂ y, {a | (y ∈ X ∧ p a y) ↔ y ∈ T} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.ext_iff, Finset.mem_filter]
  rw [e]
  refine MeasurableSet.iInter fun y => ?_
  by_cases h1 : y ∈ X <;> by_cases h2 : y ∈ T <;>
    simp only [h1, h2, true_and, false_and, iff_true, iff_false]
  · exact hp y
  · exact (hp y).compl
  · exact MeasurableSet.const _
  · exact MeasurableSet.const _

/-! ### The process of §31.2 as a function of the charges -/

/-- The static sets of §31.2 take a given value on an event of the charges. -/
private lemma legs_static {α β : Type*} [MeasurableSpace α] [Fintype β] {B : α → β → ℝ}
    (hB : ∀ x, Measurable fun a => B a x) (Λ : LevelData) (ds : β → β → ℝ) (j : ℕ)
    (T : Finset β) : MeasurableSet {a | staticSet Λ ds (B a) j = T} := by
  classical
  unfold staticSet
  induction j generalizing T with
  | zero =>
    simp only [staticSel]
    exact legs_filter _ _ (fun x => measurableSet_lt measurable_const (hB x)) T
  | succ j ih =>
    simp only [staticSel]
    refine legs_bind_set ih (p := fun X a => X.filter (fun x => Λ.drop * Λ.cut (j + 1) <
      compWeight (distGraph ds (Real.exp (11 * Λ.time (j + 1)))) X (B a) x) = T) fun X => ?_
    refine legs_filter _ _ (fun x => ?_) T
    refine measurableSet_lt measurable_const ?_
    unfold compWeight
    exact Finset.measurable_sum _ fun y _ => hB y

/-- The graph of the actual process of §31.2 takes a given value on an event of the charges. -/
private lemma legs_graph {α β : Type*} [MeasurableSpace α] [Fintype β] {B : α → β → ℝ}
    (hB : ∀ x, Measurable fun a => B a x) (Λ : LevelData) (ds : β → β → ℝ) (j : ℕ)
    (G : SimpleGraph β) : MeasurableSet {a | actGraph Λ ds (B a) j = G} := by
  unfold actGraph markedTiles
  exact legs_bind_set (legs_static hB Λ ds Λ.ord) (p := fun C _ =>
    distGraph ds (Real.exp (10 * Λ.time j)) ⊔ SimpleGraph.fromRel (fun x y =>
      j ≤ Λ.ord ∧ x ∈ C ∧ y ∈ C ∧ ds x y ≤ Real.exp (11 * Λ.time j)) = G)
    fun _ => MeasurableSet.const _

/-- Eligibility of a part, §31.2, is an event of the charges. -/
private lemma legs_eligible {α β : Type*} [MeasurableSpace α] [Fintype β] {B : α → β → ℝ}
    (hB : ∀ x, Measurable fun a => B a x) (Λ : LevelData) (ds : β → β → ℝ) (j : ℕ)
    (P : Finset β) : MeasurableSet {a | Eligible Λ ds (B a) j P} := by
  unfold Eligible markedTiles
  have h1 : MeasurableSet {a | Disjoint P (staticSet Λ ds (B a) Λ.ord)} :=
    legs_bind_set (legs_static hB Λ ds Λ.ord) (p := fun C _ => Disjoint P C)
      fun _ => MeasurableSet.const _
  have h2 : MeasurableSet {a | ∑ x ∈ P, B a x ≤ Λ.cut j} :=
    measurableSet_le (Finset.measurable_sum _ fun x _ => hB x) measurable_const
  exact h1.inter h2

/-! ### The residuals and the operators on the path -/

/-- The nodes of the stages increase, §43.4 [sub:joint-4]. -/
private lemma legs_mono {A₀ κ a ε N0 AF D : ℝ} {𝒞 : SiteFam} (Q : AsmPath l kt n Ωs)
    (K : StageConst) (H : HostPar) (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) : Monotone Q.nd := by
  refine monotone_nat_of_le_succ fun m => ?_
  rcases le_or_gt m lastLevel with h | h
  · exact (hQ.nodes.2.1 m h).le
  · rw [hQ.nodes.2.2.2 m h, hQ.nodes.2.2.2 (m + 1) (by omega)]

omit [NeZero l] in
/-- A diagonal of real numbers is real symmetric. -/
private lemma legs_sym_diag (d : Site l → ℝ) :
    RealSym (Matrix.diagonal fun x => ((d x : ℝ) : ℂ)) := by
  refine ⟨Matrix.IsHermitian.ext fun x y => ?_, fun x y => ?_⟩
  · by_cases h : x = y
    · subst h
      simp
    · rw [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ (Ne.symm h), star_zero]
  · by_cases h : x = y
    · subst h
      simp
    · rw [Matrix.diagonal_apply_ne _ h, Complex.zero_im]

/-- The operator `A − ∑ R_a` of any set of tiles is real symmetric. -/
private lemma legs_sym_op (Q : AsmPath l kt n Ωs) (H : HostPar) {κ : ℝ} (hres : Q.Resid H κ)
    (r : ℕ) (ω : GridSpace (Site l) n Ωs) (A : Finset (TileIndex kt kt)) :
    RealSym (tileOp (Q.R r ω) A) := by
  have hR : ∀ a, RealSym (Q.R r ω a) := fun a => by
    have h1 := (hres.real ω a).1
    have h2 := legs_sym_diag (l := l) fun x => if r = 0 then Q.e ω a x else Q.Pe ω a x
    unfold AsmPath.R
    exact ⟨h1.1.add h2.1, fun x z => by
      rw [Matrix.add_apply, Complex.add_im, h1.2, h2.2, add_zero]⟩
  have hS : RealSym (∑ a ∈ A, Q.R r ω a) :=
    Finset.sum_induction _ (RealSym (l := l)) (fun _ _ hA hB => ⟨hA.1.add hB.1, fun x z => by
      rw [Matrix.add_apply, Complex.add_im, hA.2, hB.2, add_zero]⟩)
      ⟨Matrix.isHermitian_zero, fun _ _ => by simp⟩ fun a _ => hR a
  have h0 : RealSym (Anderson2D.hopping l) := Anderson2D.Probe.realSym_hopping
  exact ⟨h0.1.sub hS.1, fun x z => by
    unfold tileOp
    rw [Matrix.sub_apply, Complex.sub_im, h0.2, hS.2, sub_zero]⟩

/-- The residual of a tile is known at `s_w` before the change and at `i` after it. -/
private lemma legs_meas_R (Q : AsmPath l kt n Ωs) (H : HostPar) {κ : ℝ} (hres : Q.Resid H κ)
    (hmono : Monotone Q.nd) (m : ℕ) (a : TileIndex kt kt) :
    Measurable[gridPast (Q.nd (min m 1))] fun ω => Q.R (min m 1) ω a := by
  have hle : gridPast (ι := Site l) (Ωs := Ωs) (Q.nd 0) ≤ gridPast (Q.nd (min m 1)) :=
    gridPast_mono (hmono (Nat.zero_le _))
  have h1 := (hres.meas.1 a).mono hle le_rfl
  have h2 := (hres.meas.2.1 a).mono hle le_rfl
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (Q.nd (min m 1))
  refine Measurable.of_eval_matrix _ fun x z => ?_
  simp only [AsmPath.R, Matrix.add_apply, Matrix.diagonal_apply]
  refine h1.eval_matrix.add ?_
  split_ifs with hxz h0
  · exact Complex.measurable_ofReal.comp ((measurable_pi_apply x).comp h2)
  · have h3 : gridPast (ι := Site l) (Ωs := Ωs) (Q.nd 1) ≤ gridPast (Q.nd (min m 1)) :=
      gridPast_mono (hmono (by omega))
    have h4 : Measurable fun ω => Q.Pe ω a := (hres.meas.2.2 a).mono h3 le_rfl
    exact Complex.measurable_ofReal.comp ((measurable_pi_apply x).comp h4)
  · exact measurable_const

omit [NeZero kt] in
/-- The operator of a set of measurable residuals is measurable. -/
private lemma legs_meas_tileOp {α : Type*} [MeasurableSpace α]
    {R : α → TileIndex kt kt → Matrix (Site l) (Site l) ℂ} (h : ∀ a, Measurable fun ω => R ω a)
    (S : Finset (TileIndex kt kt)) : Measurable fun ω => tileOp (R ω) S := by
  unfold tileOp
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  simp only [Matrix.sub_apply, Matrix.sum_apply]
  exact measurable_const.sub (Finset.measurable_sum _ fun b _ =>
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (h b)))

/-- The test before (42.4) [eq:L38] of the level `r` for fixed sets is known at its node. -/
private lemma legs_meas_passes (Q : AsmPath l kt n Ωs) (K : StageConst) (H : HostPar) {κ : ℝ}
    (hres : Q.Resid H κ) (hmono : Monotone Q.nd) (hn0 : Q.n₀ ≤ Q.nd 0) (hu : 0 < H.u) (r : ℕ)
    (A S : Finset (TileIndex kt kt)) :
    MeasurableSet[gridPast (Q.nd (r + 1))] {ω | Q.passes K H r A S ω} := by
  have hR : ∀ a, Measurable[gridPast (Q.nd 1)] fun ω => Q.R 1 ω a := fun a => by
    have h := legs_meas_R Q H hres hmono 1 a
    rwa [min_self] at h
  have hH : Measurable[gridPast (Q.nd 1)] fun ω => tileOp (Q.R 1 ω) A := by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (Q.nd 1)
    exact legs_meas_tileOp hR A
  have hk : Q.nd 1 ≤ Q.nd (r + 1) := hmono (by omega)
  obtain ⟨-, -, -, hG, -⟩ := stateDat_node (Ωs := Ωs) Q.g hu (4 - H.d)
    (hn0.trans (hmono (Nat.zero_le (r + 1)))) hk hH (fun ω => legs_sym_op Q H hres 1 ω A)
  have hR' : ∀ a, Measurable[gridPast (Q.nd (r + 1))] fun ω => Q.R 1 ω a :=
    fun a => (hR a).mono (gridPast_mono hk) le_rfl
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (Q.nd (r + 1))
  have hΔ : Measurable fun ω => tilePt (Q.R 1 ω) S := by
    unfold tilePt
    refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
    simp only [Matrix.sum_apply]
    exact Finset.measurable_sum _ fun b _ =>
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (hR' b))
  exact stateDat_success hG hΔ _ _ _ _

/-- The outstanding set after the level `r`, §31.2, is known at its node. -/
private lemma legs_meas_out (Q : AsmPath l kt n Ωs) (K : StageConst) (H : HostPar)
    (hmono : Monotone Q.nd) (hB : ∀ a, Measurable[gridPast (Q.nd 0)] fun ω => Q.B ω a)
    (hpass : ∀ r (A S : Finset (TileIndex kt kt)),
      MeasurableSet[gridPast (Q.nd (r + 1))] {ω | Q.passes K H r A S ω}) (r : ℕ) :
    ∀ T, MeasurableSet[gridPast (Q.nd (r + 1))] {ω | Q.out K H ω r = T} := by
  classical
  have hB' : ∀ k a, Measurable[gridPast (Q.nd k)] fun ω => Q.B ω a := fun k a =>
    (hB a).mono (gridPast_mono (hmono (Nat.zero_le k))) le_rfl
  induction r with
  | zero =>
    intro T
    have h := hB' 1
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (Q.nd 1)
    simp only [AsmPath.out]
    exact legs_filter _ _ (fun x => measurableSet_lt measurable_const (h x)) T
  | succ r ih =>
    intro T
    have ih' : ∀ T, MeasurableSet[gridPast (Q.nd (r + 2))] {ω | Q.out K H ω r = T} := fun T =>
      gridPast_mono (hmono (by omega)) _ (ih T)
    have h := hB' (r + 2)
    have : Finite (SimpleGraph (TileIndex kt kt)) :=
      Finite.of_injective _ SimpleGraph.adj_injective
    have hp := hpass (r + 1)
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (Q.nd (r + 2))
    simp only [AsmPath.out]
    refine legs_bind_set ih' (p := fun A ω => A.filter (fun x =>
      if r + 1 ≤ numOrd then
        Eligible (schedLevels H.u Q.τ) Q.ds (Q.B ω) (r + 1)
            (partOf (actGraph (schedLevels H.u Q.τ) Q.ds (Q.B ω) (r + 1)) A x) →
          ¬ Q.passes K H (r + 1) A
            (partOf (actGraph (schedLevels H.u Q.τ) Q.ds (Q.B ω) (r + 1)) A x) ω
      else levelCut H.u (r + 1) <
        ∑ y ∈ partOf (actGraph (schedLevels H.u Q.τ) Q.ds (Q.B ω) (r + 1)) A x, Q.B ω y) = T)
      fun A => ?_
    refine legs_bind_set (legs_graph h (schedLevels H.u Q.τ) Q.ds (r + 1))
      (p := fun G ω => A.filter (fun x =>
        if r + 1 ≤ numOrd then
          Eligible (schedLevels H.u Q.τ) Q.ds (Q.B ω) (r + 1) (partOf G A x) →
            ¬ Q.passes K H (r + 1) A (partOf G A x) ω
        else levelCut H.u (r + 1) < ∑ y ∈ partOf G A x, Q.B ω y) = T) fun G => ?_
    refine legs_filter _ _ (fun x => ?_) T
    by_cases hn : r + 1 ≤ numOrd
    · simp only [hn, ite_true]
      exact MeasurableSet.imp (legs_eligible h _ _ _ _) (hp A _).compl
    · simp only [hn, ite_false]
      exact measurableSet_lt measurable_const (Finset.measurable_sum _ fun y _ => h y)

/-- The outstanding set at a stage is known at its node. -/
private lemma legs_meas_left (Q : AsmPath l kt n Ωs) (K : StageConst) (H : HostPar)
    (hB : ∀ a, Measurable[gridPast (Q.nd 0)] fun ω => Q.B ω a)
    (hout : ∀ r T, MeasurableSet[gridPast (Q.nd (r + 1))] {ω | Q.out K H ω r = T}) (m : ℕ)
    (T : Finset (TileIndex kt kt)) :
    MeasurableSet[gridPast (Q.nd m)] {ω | Q.left K H ω m = T} := by
  classical
  unfold AsmPath.left
  by_cases hm : m ≤ lastLevel
  · simp only [hm, ite_true]
    rcases m with _ | m
    · let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (Q.nd 0)
      simp only [Nat.zero_sub, AsmPath.out]
      exact legs_filter _ _ (fun x => measurableSet_lt measurable_const (hB x)) T
    · simpa only [Nat.add_sub_cancel] using hout m T
  · simp only [hm, ite_false]
    exact @MeasurableSet.const _ (gridPast (Q.nd m)) _

/-- The operator of a stage is known at its node. -/
private lemma legs_meas_op (Q : AsmPath l kt n Ωs) (K : StageConst) (H : HostPar) {κ : ℝ}
    (hres : Q.Resid H κ) (hmono : Monotone Q.nd)
    (hleft : ∀ m T, MeasurableSet[gridPast (Q.nd m)] {ω | Q.left K H ω m = T}) (m : ℕ) :
    Measurable[gridPast (Q.nd m)] (Q.op K H m) := by
  have hR : ∀ a, Measurable[gridPast (Q.nd m)] fun ω => Q.R (min m 1) ω a := fun a =>
    (legs_meas_R Q H hres hmono m a).mono (gridPast_mono (hmono (min_le_left m 1))) le_rfl
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (Q.nd m)
  have e : Q.op K H m = fun ω => tileOp (Q.R (min m 1) ω) (Q.left K H ω m) := by
    funext ω
    unfold AsmPath.op
    rfl
  rw [e]
  exact legs_bind (hleft m) fun A => legs_meas_tileOp hR A

/-! ### The records as events -/

/-- The conditions of a start other than the root form an event on the data of a state with fixed
mass scale and width, (A) [eq:gap] and (B) [eq:regular]. -/
private lemma legs_meas_data {α : Type*} [MeasurableSpace α] (m β : ℝ)
    {G : α → Matrix (Site l) (Site l) ℂ} {ν : α → Site l → ℂ} (hG : Measurable G)
    (hν : Measurable ν) (c : LegLow) (k : ℕ) (Ck b e : ℝ) (m₀ : ℂ) (Gr : CellGrid l) :
    MeasurableSet {a | OpNormLe (analyticQ (G a) β) c.qin ∧
      (∀ x z, Real.log (2 + (‖G a x z‖ + 1 / (ν a x).im)) ≤ b) ∧
      (c.ym ≤ m₀.im ∧ m₀.im ≤ c.Yp) ∧
      EmpErr (Anderson2D.Unif.uniform_dat m β G ν a) m₀ c.ρ₀ e ∧
      Gr.Comparable c.κm c.κp (ellOf (Anderson2D.Unif.uniform_dat m β G ν a)) ∧
      FormBounds (Anderson2D.Unif.uniform_dat m β G ν a) Gr c.b c.B ∧
      (∀ j ∈ c.low, (Anderson2D.Unif.uniform_dat m β G ν a).J j ≤ c.K j) ∧
      EntranceHigh (Anderson2D.Unif.uniform_dat m β G ν a) k Ck Gr} := by
  have hform : ∀ {d : α → Site l → ℝ}, (∀ x, Measurable fun a => d a x) → ∀ f : Site l → ℝ,
      Measurable fun a => Gr.form (d a) f := by
    intro d hd f
    have h0 : ∀ I, Measurable fun a => Gr.cellMass (d a) I := fun I => by
      unfold CellGrid.cellMass
      refine Finset.measurable_sum _ fun x _ => ?_
      split_ifs
      exacts [hd x, measurable_const]
    have h1 : ∀ I, Measurable fun a => Gr.cellMean (d a) f I := fun I => by
      unfold CellGrid.cellMean
      refine (Finset.measurable_sum _ fun x _ => ?_).div (h0 I)
      split_ifs
      exacts [(hd x).mul_const _, measurable_const]
    unfold CellGrid.form
    refine (Finset.measurable_sum _ fun x _ => ?_).add
      (Finset.measurable_sum _ fun I _ => Finset.measurable_sum _ fun J _ => ?_)
    · exact (hd x).mul ((measurable_const.sub (h1 _)).pow_const 2)
    · split_ifs
      exacts [((h1 I).sub (h1 J)).pow_const 2, measurable_const]
  have hcont : ∀ d : Site l → ℝ, Continuous fun f : Site l → ℝ => Gr.form d f := by
    intro d
    have h1 : ∀ I, Continuous fun f : Site l → ℝ => Gr.cellMean d f I := fun I => by
      unfold CellGrid.cellMean
      refine (continuous_finsetSum _ fun x _ => ?_).div_const _
      split_ifs
      exacts [continuous_const.mul (continuous_apply x), continuous_const]
    unfold CellGrid.form
    refine (continuous_finsetSum _ fun x _ => ?_).add
      (continuous_finsetSum _ fun I _ => continuous_finsetSum _ fun J _ => ?_)
    · exact continuous_const.mul (((continuous_apply x).sub (h1 _)).pow 2)
    · split_ifs
      exacts [((h1 I).sub (h1 J)).pow 2, continuous_const]
  have h1 : MeasurableSet {a | OpNormLe (analyticQ (G a) β) c.qin} := by
    have hQ : Measurable fun a => analyticQ (G a) β :=
      Measurable.of_eval_matrix _ fun x z => by
        simp only [analyticQ, Matrix.of_apply]
        exact measurable_const.mul (hG.eval_matrix.pow_const 2)
    refine Anderson2D.Unif.uniform_meas_forall _ _ (fun v => ?_) (fun _ => measurable_const)
      (fun a => ?_) (fun a => by fun_prop)
    · exact Finset.measurable_sum _ fun i _ =>
        ((Finset.measurable_sum _ fun j _ => hQ.eval_matrix.mul_const _).norm).pow_const 2
    · exact continuous_finsetSum _ fun i _ =>
        (((continuous_apply i).comp (continuous_const.matrix_mulVec continuous_id)).norm).pow 2
  have h2 : MeasurableSet {a | ∀ x z, Real.log (2 + (‖G a x z‖ + 1 / (ν a x).im)) ≤ b} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun x => MeasurableSet.iInter fun z => measurableSet_le
      (Real.measurable_log.comp (measurable_const.add (hG.eval_matrix.norm.add
        (measurable_const.div (Complex.measurable_im.comp ((measurable_pi_apply x).comp hν))))))
      measurable_const
  have h3 : MeasurableSet {_a : α | c.ym ≤ m₀.im ∧ m₀.im ≤ c.Yp} := MeasurableSet.const _
  have h4 := Anderson2D.Unif.uniform_empErr_meas (G := G) m β hν m₀ c.ρ₀ e
  have h5 : MeasurableSet
      {a | Gr.Comparable c.κm c.κp (ellOf (Anderson2D.Unif.uniform_dat m β G ν a))} := by
    have e1 : ∀ a, ellOf (Anderson2D.Unif.uniform_dat m β G ν a) = 1 / Real.sqrt (β / m) :=
      fun a => by simp only [ellOf, RespData.h]
    simp only [e1]
    exact MeasurableSet.const _
  have hmass : ∀ x, Measurable fun a => (Anderson2D.Unif.uniform_dat m β G ν a).mass x := fun x =>
    (measurable_pi_apply x).comp (Anderson2D.Unif.uniform_mass_meas (G := G) m β hν)
  have hC := Anderson2D.Unif.uniform_C_meas m β hG hν
  have h6 : MeasurableSet {a | FormBounds (Anderson2D.Unif.uniform_dat m β G ν a) Gr c.b c.B} := by
    have hlm : ∀ f : Site l → ℝ,
        Measurable fun a => lapForm (Anderson2D.Unif.uniform_dat m β G ν a) f := by
      intro f
      unfold lapForm dotProduct mulVec dotProduct RespData.Lap
      refine Finset.measurable_sum _ fun x _ => measurable_const.mul
        (Finset.measurable_sum _ fun z _ => Measurable.mul_const ?_ _)
      simp only [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.of_apply, RespData.T0]
      refine Measurable.sub ?_ ((hC.eval_matrix.norm.pow_const 2).div measurable_const)
      split_ifs
      exacts [hmass x, measurable_const]
    have hlc : ∀ a, Continuous fun f : Site l → ℝ =>
        lapForm (Anderson2D.Unif.uniform_dat m β G ν a) f :=
      fun a => continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
    have e1 : {a | FormBounds (Anderson2D.Unif.uniform_dat m β G ν a) Gr c.b c.B} =
        {a | ∀ f, c.b * Gr.form (Anderson2D.Unif.uniform_dat m β G ν a).mass f ≤
          lapForm (Anderson2D.Unif.uniform_dat m β G ν a) f} ∩
        {a | ∀ f, lapForm (Anderson2D.Unif.uniform_dat m β G ν a) f ≤
          c.B * Gr.form (Anderson2D.Unif.uniform_dat m β G ν a).mass f} := by
      ext a
      exact ⟨fun h => ⟨fun f => (h f).1, fun f => (h f).2⟩, fun h f => ⟨h.1 f, h.2 f⟩⟩
    rw [e1]
    refine (Anderson2D.Unif.uniform_meas_forall _ _
      (fun f => measurable_const.mul (hform hmass f)) hlm
      (fun a => continuous_const.mul (hcont _)) hlc).inter
      (Anderson2D.Unif.uniform_meas_forall _ _ hlm
        (fun f => measurable_const.mul (hform hmass f)) hlc
        (fun a => continuous_const.mul (hcont _)))
  have h7 : MeasurableSet
      {a | ∀ j ∈ c.low, (Anderson2D.Unif.uniform_dat m β G ν a).J j ≤ c.K j} := by
    simp only [Set.ofPred_forall]
    exact Finset.measurableSet_biInter c.low fun j _ =>
      measurableSet_le (Anderson2D.Unif.uniform_J_meas m β hG hν j) measurable_const
  have h9 : MeasurableSet {a | (Anderson2D.Unif.uniform_dat m β G ν a).J (2 * k) ≤ Ck} :=
    measurableSet_le (Anderson2D.Unif.uniform_J_meas m β hG hν (2 * k)) measurable_const
  have h10 : MeasurableSet {a | CellWeighted (Anderson2D.Unif.uniform_dat m β G ν a) k Ck Gr} := by
    unfold CellWeighted
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
    exact (Anderson2D.Unif.uniform_cellWeighted_one_meas m β hν hC k Ck Gr).inter
      (Anderson2D.Unif.uniform_cellWeighted_one_meas m β hν
        (Anderson2D.Unif.uniform_conjT_meas hC) k Ck Gr)
  have h8 : MeasurableSet {a | EntranceHigh (Anderson2D.Unif.uniform_dat m β G ν a) k Ck Gr} :=
    h9.inter h10
  exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter (h6.inter (h7.inter h8))))))

/-- The record of a start is an event of the root, the resolvent and the field. -/
private lemma legs_meas_start {α : Type*} [MeasurableSpace α] (c : LegLow) (k : ℕ) (Ck b e : ℝ)
    (m₀ : ℂ) (Gr : CellGrid l) (E γ s : ℝ) {H0 : α → Matrix (Site l) (Site l) ℂ}
    {Z : α → Site l → ℝ} (hroot : MeasurableSet {a | (Z a, s) ∈ rootDomain' (H0 a) E γ})
    (hG : Measurable fun a => (stateData' (H0 a) E γ (Z a, s)).G)
    (hν : Measurable fun a => (stateData' (H0 a) E γ (Z a, s)).ν) :
    MeasurableSet {a | StartState c k Ck b e m₀ Gr (H0 a) E γ s (Z a)} := by
  have h := legs_meas_data (1 / γ) (remVar γ s) hG hν c k Ck b e m₀ Gr
  refine (congrArg MeasurableSet ?_).mpr (hroot.inter h)
  ext a
  exact ⟨fun s => ⟨s.root, s.gap, s.cap, s.center, s.emp, s.part_cmp, s.form, s.moments, s.high⟩,
    fun ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ => ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

/-- The initial estimate (34.4) [eq:L17] of the sources is an event of the resolvent and the
field. -/
private lemma legs_meas_kernel {α : Type*} [MeasurableSpace α] {d : α → RespData l}
    (hG : Measurable fun a => (d a).G) (hν : Measurable fun a => (d a).ν) (CG r X : ℝ) :
    MeasurableSet {a | KernelStart (d a) CG r X} := by
  have hy : ∀ x, Measurable fun a => (d a).y x := fun x =>
    Complex.measurable_im.comp ((measurable_pi_apply x).comp hν)
  unfold KernelStart
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact (MeasurableSet.iInter fun x => MeasurableSet.iInter fun z =>
    measurableSet_le hG.eval_matrix.norm measurable_const).inter
    (MeasurableSet.iInter fun x => (measurableSet_lt measurable_const (hy x)).inter
      (measurableSet_le (hy x) measurable_const))

/-- The smooth trace `Φ` of (33.4) [eq:L14] is continuous. -/
private lemma legs_cont_phi (N : ℕ) : Continuous (Anderson2D.Growth.smoothTrace (N := N)) := by
  obtain ⟨B, -, -, hstep⟩ := Anderson2D.Growth.smoothTrace_step N
  refine continuous_iff_continuousAt.2 fun Z => ?_
  obtain ⟨L, hL⟩ : ∃ L : Matrix (Fin N) (Fin N) ℂ → ℝ,
      L = fun Z' => ((B Z)ᴴ * (Z' - Z)).trace.re := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Matrix (Fin N) (Fin N) ℂ → ℝ,
      Q = fun Z' => 1 / 2 * ∑ i, ∑ j, ‖(Z' - Z) i j‖ ^ 2 := ⟨_, rfl⟩
  have hLc : Continuous L := by
    rw [hL]
    exact Complex.continuous_re.comp
      ((continuous_const.matrix_mul (continuous_id.sub continuous_const)).matrix_trace)
  have hQc : Continuous Q := by
    rw [hQ]
    refine continuous_const.mul (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ => ?_)
    exact (((continuous_id.sub continuous_const).matrix_elem i j).norm).pow 2
  have hL0 : L Z = 0 := by simp [hL]
  have hQ0 : Q Z = 0 := by simp [hQ]
  have h1 : Tendsto (fun Z' => Anderson2D.Growth.smoothTrace Z + L Z') (nhds Z)
      (nhds (Anderson2D.Growth.smoothTrace Z)) := by
    have hc : Continuous fun Z' => Anderson2D.Growth.smoothTrace Z + L Z' :=
      continuous_const.add hLc
    have h := hc.tendsto Z
    rwa [hL0, add_zero] at h
  have h2 : Tendsto (fun Z' => Anderson2D.Growth.smoothTrace Z + L Z' + Q Z') (nhds Z)
      (nhds (Anderson2D.Growth.smoothTrace Z)) := by
    have hc : Continuous fun Z' => Anderson2D.Growth.smoothTrace Z + L Z' + Q Z' :=
      (continuous_const.add hLc).add hQc
    have h := hc.tendsto Z
    rwa [hL0, hQ0, add_zero, add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2 (fun Z' => ?_) fun Z' => ?_
  · have := (hstep Z Z').1
    simp only [hL]
    linarith
  · have := (hstep Z Z').2
    simp only [hL, hQ]
    linarith

/-- The estimates at `s_w` are an event of the resolvent and the field: the families of (33.4)
[eq:L14] are a subset of a separable space, and the left side is continuous in them. -/
private lemma legs_meas_warm {α : Type*} [MeasurableSpace α] {d : α → RespData l}
    (hG : Measurable fun a => (d a).G) (hν : Measurable fun a => (d a).ν) (w : WarmConst)
    (u h : ℝ) (m₀ : ℂ) : MeasurableSet {a | WarmState w u h m₀ (d a)} := by
  have hy : ∀ x, Measurable fun a => (d a).y x := fun x =>
    Complex.measurable_im.comp ((measurable_pi_apply x).comp hν)
  have e : {a | WarmState w u h m₀ (d a)} =
      (⋂ x, {a | |Real.log ((d a).y x)| ≤ w.B₀}) ∩ {_a | |m₀.re| ≤ 2 * u} ∩
        ⋂ N : ℕ, ⋂ x : Fin N → Site l,
          {a | ∀ p : {p : (Fin N → ℝ) × ℝ // WarmFam w.c₁ w.C₁ u h m₀.re p.1 x p.2},
            Anderson2D.Growth.smoothTrace (centM p.val.1 x (d a).G p.val.2) +
              ∑ j, ‖centM p.val.1 x (d a).G p.val.2 j j‖ ≤
                w.Ct * (1 + Real.log u + sizeCut u) * u ^ (1.1 : ℝ)} := by
    ext a
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro hw
      exact ⟨⟨hw.logy, hw.scalar⟩, fun N x p => hw.trace N p.val.1 x p.val.2 p.property⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, h2, fun N v x g hf => h3 N x ⟨(v, g), hf⟩⟩
  rw [e]
  have hlog : ∀ x, Measurable fun a => |Real.log ((d a).y x)| := fun x =>
    continuous_abs.measurable.comp (Real.measurable_log.comp (hy x))
  refine ((MeasurableSet.iInter fun x => measurableSet_le (hlog x) measurable_const).inter
    (MeasurableSet.const _)).inter
    (MeasurableSet.iInter fun N => MeasurableSet.iInter fun x => ?_)
  have hc : ∀ G : Matrix (Site l) (Site l) ℂ,
      Continuous fun p : {p : (Fin N → ℝ) × ℝ // WarmFam w.c₁ w.C₁ u h m₀.re p.1 x p.2} =>
        centM p.val.1 x G p.val.2 := fun G => by
    unfold centM compr
    refine Continuous.sub ?_ ?_
    · exact continuous_matrix fun i j => by
        simp only [Matrix.of_apply]
        fun_prop
    · exact Continuous.matrix_diagonal (continuous_pi fun j => by fun_prop)
  have hm : ∀ p : {p : (Fin N → ℝ) × ℝ // WarmFam w.c₁ w.C₁ u h m₀.re p.1 x p.2},
      Measurable fun a => centM p.val.1 x (d a).G p.val.2 := fun p => by
    refine Measurable.of_eval_matrix _ fun i j => ?_
    simp only [centM, compr, Matrix.sub_apply, Matrix.of_apply]
    exact (measurable_const.mul hG.eval_matrix).sub measurable_const
  refine Anderson2D.Unif.uniform_meas_forall _ _ (fun p => ?_) (fun _ => measurable_const)
    (fun a => ?_) fun _ => continuous_const
  · exact ((legs_cont_phi N).measurable.comp (hm p)).add
      (Finset.measurable_sum _ fun j _ => ((hm p).eval_matrix).norm)
  · exact ((legs_cont_phi N).comp (hc _)).add
      (continuous_finsetSum _ fun j _ => ((hc _).matrix_elem j j).norm)

/-- The bounds of (43.1) [eq:L43] at a node are an event: the protected lists lie in a countable set
by the counting bound of §43.2 [sub:joint-2], and the bounds are closed in the vector. -/
private lemma legs_meas_lists (Q : AsmPath l kt n Ωs) (K : StageConst) (H : HostPar)
    (hat : K.rule.At H l) (cg c4 : ℝ) (m k : ℕ)
    (hleft : ∀ T, MeasurableSet[gridPast k] {ω | Q.left K H ω m = T})
    (hV : ∀ s, Measurable[gridPast k] (Q.V s))
    (hm : Measurable[gridPast k]
      fun ω => (nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H m ω) k ω).m)
    (hβ : Measurable[gridPast k]
      fun ω => (nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H m ω) k ω).β)
    (hG : Measurable[gridPast k]
      fun ω => (nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H m ω) k ω).G)
    (hν : Measurable[gridPast k]
      fun ω => (nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H m ω) k ω).ν) :
    MeasurableSet[gridPast k] {ω | Q.ListAt K H cg c4 m k ω} := by
  obtain ⟨d, hd⟩ : ∃ d : GridSpace (Site l) n Ωs → RespData l,
      d = fun ω => nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H m ω) k ω := ⟨_, rfl⟩
  have hdm : Measurable[gridPast k] fun ω => (d ω).m := by rw [hd]; exact hm
  have hdβ : Measurable[gridPast k] fun ω => (d ω).β := by rw [hd]; exact hβ
  have hdG : Measurable[gridPast k] fun ω => (d ω).G := by rw [hd]; exact hG
  have hdν : Measurable[gridPast k] fun ω => (d ω).ν := by rw [hd]; exact hν
  have hL : ∀ ω, Q.ListAt K H cg c4 m k ω ↔ ∀ s : ListIx l, Q.Prot K H m ω s →
      ∀ f : Fin (Q.dm s.1) → ℝ,
      Real.exp (-(cg * (1 + Real.log H.u + √(physTime Q.g H.h k) + physTime Q.g H.h k / √H.u +
          physTime Q.g H.h k * s.1 / H.u))) * ∑ j, f j ^ 2 ≤
        f ⬝ᵥ (Anderson2D.Stage.srcGram (d ω) (s.2 * Q.V s ω) *ᵥ f) ∧
        √(Anderson2D.Return.Fq (d ω) (Anderson2D.Return.colVec (s.2 * Q.V s ω) f)) ≤
          c4 * Anderson2D.Return.Rq (d ω) (Anderson2D.Return.colVec (s.2 * Q.V s ω) f) := by
    intro ω
    rw [hd]
    rfl
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k
  have hC : Set.Countable {s : ListIx l | s ∈ K.rule.fam H l ∧
      ∃ x₀, s.Near H.h (H.u ^ (2 : ℝ)) x₀} := by
    have e : {s : ListIx l | s ∈ K.rule.fam H l ∧ ∃ x₀, s.Near H.h (H.u ^ (2 : ℝ)) x₀} =
        ⋃ j : ℕ, ⋃ x₀ : Site l,
          {s ∈ K.rule.fam H l | s.1 = j ∧ s.Near H.h (H.u ^ (2 : ℝ)) x₀} := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      exact ⟨fun ⟨h1, x₀, h2⟩ => ⟨s.1, x₀, h1, rfl, h2⟩,
        fun ⟨_, x₀, h1, _, h2⟩ => ⟨h1, x₀, h2⟩⟩
    rw [e]
    exact Set.countable_iUnion fun j => Set.countable_iUnion fun x₀ =>
      (hat.count 2 (by norm_num) x₀ j).1.countable
  have e : {ω | Q.ListAt K H cg c4 m k ω} =
      ⋂ s ∈ {s : ListIx l | s ∈ K.rule.fam H l ∧ ∃ x₀, s.Near H.h (H.u ^ (2 : ℝ)) x₀},
        {ω | Q.Prot K H m ω s → ∀ f : Fin (Q.dm s.1) → ℝ,
          Real.exp (-(cg * (1 + Real.log H.u + √(physTime Q.g H.h k) +
              physTime Q.g H.h k / √H.u + physTime Q.g H.h k * s.1 / H.u))) * ∑ j, f j ^ 2 ≤
            f ⬝ᵥ (Anderson2D.Stage.srcGram (d ω) (s.2 * Q.V s ω) *ᵥ f) ∧
          √(Anderson2D.Return.Fq (d ω) (Anderson2D.Return.colVec (s.2 * Q.V s ω) f)) ≤
            c4 * Anderson2D.Return.Rq (d ω) (Anderson2D.Return.colVec (s.2 * Q.V s ω) f)} := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    rw [hL ω]
    refine ⟨fun h s _ hp f => h s hp f, fun h s hp f => h s ⟨hp.1, ?_⟩ hp f⟩
    obtain ⟨-, a, -, z, -, hz⟩ := hp
    exact ⟨z, hz⟩
  rw [e]
  refine MeasurableSet.biInter hC fun s _ => MeasurableSet.imp ?_ ?_
  · unfold AsmPath.Prot
    exact legs_bind_set hleft (p := fun A _ => s ∈ K.rule.fam H l ∧
      ∃ a ∈ A, ∃ z ∈ Q.Fa a, s.Near H.h (H.u ^ (2 : ℝ)) z) fun _ => MeasurableSet.const _
  have hVs : ∀ i j, Measurable fun ω => (s.2 * Q.V s ω) i j := fun i j => by
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun x _ => measurable_const.mul ((hV s).eval_matrix)
  have hy : ∀ x, Measurable fun ω => (d ω).y x := fun x =>
    Complex.measurable_im.comp ((measurable_pi_apply x).comp hdν)
  have hh : Measurable fun ω => (d ω).h := hdβ.div hdm
  have hcol : ∀ f : Fin (Q.dm s.1) → ℝ, ∀ z,
      Measurable fun ω => Anderson2D.Return.colVec (s.2 * Q.V s ω) f z := fun f z => by
    unfold Anderson2D.Return.colVec
    simp only [Matrix.mulVec, dotProduct]
    exact Complex.measurable_ofReal.comp (Finset.measurable_sum _ fun j _ => (hVs z j).mul_const _)
  have hX : ∀ f : Fin (Q.dm s.1) → ℝ, ∀ x, Measurable fun ω =>
      ((Anderson2D.Return.Rmat (d ω) * (d ω).G) *ᵥ
        Anderson2D.Return.colVec (s.2 * Q.V s ω) f) x := fun f x => by
    unfold Anderson2D.Return.Rmat
    simp only [Matrix.mulVec, dotProduct, Matrix.diagonal_mul]
    exact Finset.measurable_sum _ fun z _ => ((Complex.measurable_ofReal.comp
      (hdβ.mul (hy x)).sqrt).mul hdG.eval_matrix).mul (hcol f z)
  have hRq : ∀ f : Fin (Q.dm s.1) → ℝ, Measurable fun ω =>
      Anderson2D.Return.Rq (d ω) (Anderson2D.Return.colVec (s.2 * Q.V s ω) f) := fun f => by
    unfold Anderson2D.Return.Rq Anderson2D.Return.l2sq
    exact Finset.measurable_sum _ fun x _ => ((hX f x).norm).pow_const 2
  have hFq : ∀ f : Fin (Q.dm s.1) → ℝ, Measurable fun ω =>
      Anderson2D.Return.Fq (d ω) (Anderson2D.Return.colVec (s.2 * Q.V s ω) f) := fun f => by
    unfold Anderson2D.Return.Fq Anderson2D.Return.fourthC RespData.mass
    exact Finset.measurable_sum _ fun x _ => (((hX f x).norm).pow_const 4).div
      (hh.mul ((hy x).pow_const 2))
  have hgram : ∀ f : Fin (Q.dm s.1) → ℝ, Measurable fun ω =>
      f ⬝ᵥ (Anderson2D.Stage.srcGram (d ω) (s.2 * Q.V s ω) *ᵥ f) := fun f => by
    have hW : ∀ x z, Measurable fun ω => ((d ω).G.map Complex.im) x z := fun x z => by
      simp only [Matrix.map_apply]
      exact Complex.measurable_im.comp hdG.eval_matrix
    have hM : ∀ i j, Measurable fun ω =>
        Anderson2D.Stage.srcGram (d ω) (s.2 * Q.V s ω) i j := fun i j => by
      unfold Anderson2D.Stage.srcGram
      simp only [Matrix.mul_apply (M := _ * _)]
      refine Finset.measurable_sum _ fun x _ => Measurable.mul ?_ (hVs x j)
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.measurable_sum _ fun z _ => (hVs z i).mul (hW z x)
    simp only [dotProduct, Matrix.mulVec]
    exact Finset.measurable_sum _ fun i _ => measurable_const.mul
      (Finset.measurable_sum _ fun j _ => (hM i j).mul_const _)
  have hcc : ∀ ω, Continuous fun f : Fin (Q.dm s.1) → ℝ =>
      Anderson2D.Return.colVec (s.2 * Q.V s ω) f := fun ω => by
    unfold Anderson2D.Return.colVec
    refine continuous_pi fun z => Complex.continuous_ofReal.comp ?_
    exact (continuous_apply z).comp (continuous_const.matrix_mulVec continuous_id)
  have hXc : ∀ ω x, Continuous fun f : Fin (Q.dm s.1) → ℝ =>
      ((Anderson2D.Return.Rmat (d ω) * (d ω).G) *ᵥ
        Anderson2D.Return.colVec (s.2 * Q.V s ω) f) x := fun ω x =>
    (continuous_apply x).comp (continuous_const.matrix_mulVec (hcc ω))
  have hRqc : ∀ ω, Continuous fun f : Fin (Q.dm s.1) → ℝ =>
      Anderson2D.Return.Rq (d ω) (Anderson2D.Return.colVec (s.2 * Q.V s ω) f) := fun ω => by
    unfold Anderson2D.Return.Rq Anderson2D.Return.l2sq
    exact continuous_finsetSum _ fun x _ => ((hXc ω x).norm).pow 2
  have hFqc : ∀ ω, Continuous fun f : Fin (Q.dm s.1) → ℝ =>
      Anderson2D.Return.Fq (d ω) (Anderson2D.Return.colVec (s.2 * Q.V s ω) f) := fun ω => by
    unfold Anderson2D.Return.Fq Anderson2D.Return.fourthC
    exact continuous_finsetSum _ fun x _ => (((hXc ω x).norm).pow 4).div_const _
  simp only [forall_and, Set.ofPred_and]
  refine (Anderson2D.Unif.uniform_meas_forall
    (fun (_ : GridSpace (Site l) n Ωs) (f : Fin (Q.dm s.1) → ℝ) =>
      Real.exp (-(cg * (1 + Real.log H.u + √(physTime Q.g H.h k) + physTime Q.g H.h k / √H.u +
        physTime Q.g H.h k * s.1 / H.u))) * ∑ j, f j ^ 2)
    _ (fun f => measurable_const) hgram
    (fun _ => continuous_const.mul (continuous_finsetSum _ fun j _ => (continuous_apply j).pow 2))
    (fun ω => ?_)).inter
    (Anderson2D.Unif.uniform_meas_forall _ _ (fun f => (hFq f).sqrt)
      (fun f => measurable_const.mul (hRq f)) (fun ω => (hFqc ω).sqrt)
      (fun ω => continuous_const.mul (hRqc ω)))
  exact continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)

/-- The late tests of §31.2 at a level are an event of its node. -/
private lemma legs_meas_late (Q : AsmPath l kt n Ωs) (K : StageConst) (H : HostPar)
    (hmono : Monotone Q.nd) (hB : ∀ a, Measurable[gridPast (Q.nd 0)] fun ω => Q.B ω a)
    (hpass : ∀ r (A S : Finset (TileIndex kt kt)),
      MeasurableSet[gridPast (Q.nd (r + 1))] {ω | Q.passes K H r A S ω})
    (hout : ∀ r T, MeasurableSet[gridPast (Q.nd (r + 1))] {ω | Q.out K H ω r = T}) (r : ℕ) :
    MeasurableSet[gridPast (Q.nd (r + 1))] {ω | Q.LateRec K H r ω} := by
  have hB' : ∀ a, Measurable[gridPast (Q.nd (r + 1))] fun ω => Q.B ω a := fun a =>
    (hB a).mono (gridPast_mono (hmono (Nat.zero_le _))) le_rfl
  have hout' : ∀ T, MeasurableSet[gridPast (Q.nd (r + 1))] {ω | Q.out K H ω (r - 1) = T} :=
    fun T => gridPast_mono (hmono (by omega : r - 1 + 1 ≤ r + 1)) _ (hout (r - 1) T)
  have : Finite (SimpleGraph (TileIndex kt kt)) := Finite.of_injective _ SimpleGraph.adj_injective
  have hp := hpass r
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (Q.nd (r + 1))
  have e : {ω | Q.LateRec K H r ω} = ⋂ S, {ω | Q.Tested K H r S ω → ω ∉ Q.Fail K H r S} := by
    ext ω
    simp only [AsmPath.LateRec, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [e]
  refine MeasurableSet.iInter fun S => MeasurableSet.imp ?_ ?_
  · unfold AsmPath.Tested
    have h1 : MeasurableSet {ω | S ∈ partsIn (actGraph (schedLevels H.u Q.τ) Q.ds (Q.B ω) r)
        (Q.out K H ω (r - 1))} := by
      refine legs_bind_set (legs_graph hB' (schedLevels H.u Q.τ) Q.ds r)
        (p := fun G ω => S ∈ partsIn G (Q.out K H ω (r - 1))) fun G => ?_
      exact legs_bind_set hout' (p := fun A _ => S ∈ partsIn G A) fun _ => MeasurableSet.const _
    have h2 : MeasurableSet {ω | r = lastLevel ∨ ∑ y ∈ S, Q.B ω y ≤ levelCut H.u r} :=
      (MeasurableSet.const _).union
        (measurableSet_le (Finset.measurable_sum _ fun y _ => hB' y) measurable_const)
    exact h1.inter h2
  · have e1 : {ω | ω ∉ Q.Fail K H r S} = {ω | Q.passes K H r (Q.out K H ω (r - 1)) S ω} := by
      ext ω
      simp only [AsmPath.Fail, Set.mem_ofPred_eq, not_not]
    rw [e1]
    exact legs_bind_set hout' (p := fun A ω => Q.passes K H r A S ω) fun A => hp A S

/-- **The path up to a stage is measurable**: the event that the stage is reached belongs to the
past of its node, and the operator of the stage is known there and is real symmetric. -/
private lemma legs_meas {A₀ κ a ε N0 AF D : ℝ} {𝒞 : SiteFam} (Q : AsmPath l kt n Ωs)
    (K : StageConst) (H : HostPar) (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (hu : 0 < H.u)
    (hat : K.rule.At H l) :
    (∀ m, MeasurableSet[gridPast (Q.nd m)] (Q.Reach K H m)) ∧
      (∀ m, Measurable[gridPast (Q.nd m)] (Q.op K H m)) ∧ ∀ m ω, RealSym (Q.op K H m ω) := by
  have hmono := legs_mono Q K H hQ
  have hn0 : Q.n₀ ≤ Q.nd 0 := hQ.nodes.1.le
  have hres := hQ.resid
  have hB := hQ.charge.1
  have hpass := legs_meas_passes Q K H hres hmono hn0 hu
  have hout := legs_meas_out Q K H hmono hB hpass
  have hleft := legs_meas_left Q K H hB hout
  have hop := legs_meas_op Q K H hres hmono hleft
  have hreal : ∀ m ω, RealSym (Q.op K H m ω) := fun m ω => legs_sym_op Q H hres _ ω _
  refine ⟨fun M => ?_, hop, hreal⟩
  have hnode : ∀ m k, Q.nd m ≤ k → Q.nd 0 ≤ k →
      MeasurableSet[gridPast k]
        {ω | nodePt Q.g H.u Q.n₀ k ω ∈ rootDomain' (Q.op K H m ω) (4 - H.d) (1 / H.u)} ∧
      Measurable[gridPast k] (fun ω => (nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H m ω) k ω).m) ∧
      Measurable[gridPast k] (fun ω => (nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H m ω) k ω).β) ∧
      Measurable[gridPast k] (fun ω => (nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H m ω) k ω).G) ∧
      Measurable[gridPast k] (fun ω => (nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H m ω) k ω).ν) :=
    fun m k hk hk0 => stateDat_node (Ωs := Ωs) Q.g hu (4 - H.d) (hn0.trans hk0) hk (hop m)
      (hreal m)
  have hstart : ∀ (c : LegLow) (kk : ℕ) (Ck b e : ℝ) (Gr : CellGrid l) (m j : ℕ), m ≤ j →
      MeasurableSet[gridPast (Q.nd j)] {ω | StartState c kk Ck b e Q.m₀ Gr (Q.op K H m ω)
        (4 - H.d) (1 / H.u) (gridTime Q.g (Q.nd j)) (nodePt Q.g H.u Q.n₀ (Q.nd j) ω).1} := by
    intro c kk Ck b e Gr m j hmj
    obtain ⟨h1, -, -, h4, h5⟩ := hnode m (Q.nd j) (hmono hmj) (hmono (Nat.zero_le j))
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (Q.nd j)
    exact legs_meas_start c kk Ck b e Q.m₀ Gr (4 - H.d) (1 / H.u) (gridTime Q.g (Q.nd j))
      h1 h4 h5
  have hlist : ∀ (cg c4 : ℝ) (m j : ℕ), m ≤ j →
      MeasurableSet[gridPast (Q.nd j)] {ω | Q.ListAt K H cg c4 m (Q.nd j) ω} := by
    intro cg c4 m j hmj
    obtain ⟨-, h2, h3, h4, h5⟩ := hnode m (Q.nd j) (hmono hmj) (hmono (Nat.zero_le j))
    exact legs_meas_lists Q K H hat cg c4 m (Q.nd j)
      (fun T => gridPast_mono (hmono hmj) _ (hleft m T))
      (fun s => (hQ.frames.1 s).mono (gridPast_mono (hmono (Nat.zero_le j))) le_rfl) h2 h3 h4 h5
  have hrec : ∀ j, MeasurableSet[gridPast (Q.nd j)] {ω | Q.Rec K H j ω} := by
    intro j
    have e : {ω | Q.Rec K H j ω} =
        (⋂ r, {ω | j = r + 1 → Q.LeftRec K H r ω}) ∩ {ω | Q.StartRec K H j ω} ∩
          {ω | Q.ListRec K H j ω} ∩ (⋂ r, {ω | j = r + 1 → numOrd < r → Q.LateRec K H r ω}) ∩
          {ω | j = 0 → Q.WarmRec K H ω} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      exact ⟨fun h => ⟨⟨⟨⟨h.left, h.start⟩, h.lists⟩, h.late⟩, h.warm⟩,
        fun h => ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩⟩
    rw [e]
    have h1 : MeasurableSet[gridPast (Q.nd j)]
        (⋂ r, {ω | j = r + 1 → Q.LeftRec K H r ω}) := by
      refine @MeasurableSet.iInter _ _ (gridPast (Q.nd j)) _ _ fun r => ?_
      by_cases hr : j = r + 1
      · subst hr
        simp only [true_implies]
        have h3 := hstart (K.cl r) (K.k r) (K.Chl r) (K.bl H.u Q.τ r (Q.t H (r + 1))) (K.el r)
          (Q.G (r + 1)) r (r + 1) (Nat.le_succ r)
        have h4 := hlist (K.CL * (r + 3 / 2)) (K.C4 (r + 1) / 2) r (r + 1) (Nat.le_succ r)
        have e1 : {ω | Q.LeftRec K H r ω} =
            {ω | Q.LeftState K H r ω} ∩ {ω | Q.LeftLists K H r ω} := by
          ext ω
          exact ⟨fun h => ⟨h.state, h.lists⟩, fun h => ⟨h.1, h.2⟩⟩
        rw [e1]
        exact MeasurableSet.inter h3 h4
      · simp only [hr, false_implies]
        exact @MeasurableSet.const _ (gridPast (Q.nd j)) _
    have h2 : MeasurableSet[gridPast (Q.nd j)] {ω | Q.StartRec K H j ω} := by
      have h3 := hstart (K.c j) (K.k j) (K.Ck j) (K.b H.u Q.τ j) (K.e j) (Q.G j) j j le_rfl
      obtain ⟨-, -, -, h4, h5⟩ := hnode j (Q.nd j) le_rfl (hmono (Nat.zero_le j))
      have h6 : MeasurableSet[gridPast (Q.nd j)]
          {ω | KernelStart (nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H j ω) (Q.nd j) ω) K.CG
            (Q.t H j) (-(2 * Real.log H.h))} := by
        let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (Q.nd j)
        exact legs_meas_kernel h4 h5 _ _ _
      have e1 : {ω | Q.StartRec K H j ω} =
          {ω | StartState (K.c j) (K.k j) (K.Ck j) (K.b H.u Q.τ j) (K.e j) Q.m₀ (Q.G j)
            (Q.op K H j ω) (4 - H.d) (1 / H.u) (gridTime Q.g (Q.nd j))
            (nodePt Q.g H.u Q.n₀ (Q.nd j) ω).1} ∩
          {ω | KernelStart (nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H j ω) (Q.nd j) ω) K.CG
            (Q.t H j) (-(2 * Real.log H.h))} := by
        ext ω
        exact ⟨fun h => ⟨h.state, h.kernel⟩, fun h => ⟨h.1, h.2⟩⟩
      rw [e1]
      exact MeasurableSet.inter h3 h6
    have h3 : MeasurableSet[gridPast (Q.nd j)] {ω | Q.ListRec K H j ω} :=
      hlist (K.CL * (j + 1)) (K.C4 j) j j le_rfl
    have h4 : MeasurableSet[gridPast (Q.nd j)]
        (⋂ r, {ω | j = r + 1 → numOrd < r → Q.LateRec K H r ω}) := by
      refine @MeasurableSet.iInter _ _ (gridPast (Q.nd j)) _ _ fun r => ?_
      by_cases hr : j = r + 1 ∧ numOrd < r
      · obtain ⟨rfl, hr⟩ := hr
        simp only [hr, true_implies]
        exact legs_meas_late Q K H hmono hB hpass hout r
      · have e1 : {ω | j = r + 1 → numOrd < r → Q.LateRec K H r ω} = Set.univ :=
          Set.eq_univ_of_forall fun ω h7 h8 => absurd ⟨h7, h8⟩ hr
        rw [e1]
        exact @MeasurableSet.univ _ (gridPast (Q.nd j))
    have h5 : MeasurableSet[gridPast (Q.nd j)] {ω | j = 0 → Q.WarmRec K H ω} := by
      by_cases hj : j = 0
      · subst hj
        simp only [true_implies]
        obtain ⟨-, -, -, h6, h7⟩ := hnode 0 (Q.nd 0) le_rfl le_rfl
        let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (Q.nd 0)
        exact legs_meas_warm h6 h7 K.w H.u H.h Q.m₀
      · simp only [hj, false_implies]
        exact @MeasurableSet.const _ (gridPast (Q.nd j)) _
    exact (((h1.inter h2).inter h3).inter h4).inter h5
  have e : Q.Reach K H M = ⋂ j ∈ Finset.range (M + 1), {ω | Q.Rec K H j ω} := by
    ext ω
    simp only [AsmPath.Reach, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range,
      Nat.lt_succ_iff]
  rw [e]
  refine @Finset.measurableSet_biInter _ _ (gridPast (Q.nd M)) _ _ fun j hj => ?_
  exact gridPast_mono (hmono (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))) _ (hrec j)

/-! ### The norm of the operators of the path -/

/-- The Schur test for a matrix whose moduli are symmetric. -/
private lemma legs_schur (M : Matrix (Site l) (Site l) ℂ) (hsym : ∀ x z, ‖M x z‖ = ‖M z x‖)
    {c : ℝ} (hc : 0 ≤ c) (hrow : ∀ x, ∑ z, ‖M x z‖ ≤ c) : OpNormLe M c := by
  intro v
  have h1 : ∀ a, ‖(M *ᵥ v) a‖ ^ 2 ≤ c * ∑ z, ‖M a z‖ * ‖v z‖ ^ 2 := fun a => by
    have h2 : ‖(M *ᵥ v) a‖ ≤ ∑ z, ‖M a z‖ * ‖v z‖ := by
      simp only [Matrix.mulVec, dotProduct]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => norm_mul_le _ _)
    have h3 : (∑ z, ‖M a z‖ * ‖v z‖) ^ 2 ≤ (∑ z, ‖M a z‖) * ∑ z, ‖M a z‖ * ‖v z‖ ^ 2 :=
      Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun z _ => norm_nonneg _)
        (fun z _ => mul_nonneg (norm_nonneg _) (sq_nonneg _)) fun z _ => le_of_eq (by ring)
    exact (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans (h3.trans
      (mul_le_mul_of_nonneg_right (hrow a)
        (Finset.sum_nonneg fun z _ => mul_nonneg (norm_nonneg _) (sq_nonneg _))))
  refine (Finset.sum_le_sum fun a _ => h1 a).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  have h4 : ∑ z, ∑ a, ‖M a z‖ * ‖v z‖ ^ 2 ≤ c * ∑ z, ‖v z‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    simp only [fun a => hsym a z]
    exact hrow z
  refine (mul_le_mul_of_nonneg_left h4 hc).trans (le_of_eq (by ring))

/-- At most eight residues are within cyclic distance three of a residue. -/
private lemma legs_near {m : ℕ} [NeZero m] (i : ZMod m) :
    (Finset.univ.filter fun j => Anderson2D.cyclicDist i j ≤ 3).card ≤ 8 := by
  have h : (Finset.univ.filter fun j => Anderson2D.cyclicDist i j ≤ 3) ⊆
      (Finset.range 4).image (fun k : ℕ => i - (k : ZMod m)) ∪
        (Finset.range 4).image (fun k : ℕ => i + (k : ZMod m)) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Anderson2D.cyclicDist,
      min_le_iff] at hj
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range]
    rcases hj with h | h
    · refine Or.inl ⟨(i - j).val, by omega, ?_⟩
      rw [ZMod.natCast_zmod_val]
      abel
    · refine Or.inr ⟨(j - i).val, by omega, ?_⟩
      rw [ZMod.natCast_zmod_val]
      abel
  refine (Finset.card_le_card h).trans ((Finset.card_union_le _ _).trans ?_)
  have h1 := Finset.card_image_le (s := Finset.range 4) (f := fun k : ℕ => i - (k : ZMod m))
  have h2 := Finset.card_image_le (s := Finset.range 4) (f := fun k : ℕ => i + (k : ZMod m))
  rw [Finset.card_range] at h1 h2
  omega

omit [NeZero l] in
/-- A site lies in at most `64` tiles: two tiles with a common site are at index distance at most
three. -/
private lemma legs_tiles (Fa : TileIndex kt kt → Finset (Site l))
    (ds : TileIndex kt kt → TileIndex kt kt → ℝ) (h : ℝ)
    (h1 : ∀ a b, (indexDist a b : ℝ) ≤ 3 + ds a b)
    (h2 : ∀ a b, ∀ x ∈ Fa a, ∀ z ∈ Fa b, ds a b ≤ h * torusDist x z) (x : Site l) :
    (Finset.univ.filter fun a => x ∈ Fa a).card ≤ 64 := by
  rcases (Finset.univ.filter fun a => x ∈ Fa a).eq_empty_or_nonempty with h0 | ⟨a, ha⟩
  · rw [h0]
    simp
  have hxa := (Finset.mem_filter.1 ha).2
  have hsub : (Finset.univ.filter fun a => x ∈ Fa a) ⊆
      (Finset.univ.filter fun j => Anderson2D.cyclicDist a.1 j ≤ 3) ×ˢ
        (Finset.univ.filter fun j => Anderson2D.cyclicDist a.2 j ≤ 3) := by
    intro b hb
    have hxb := (Finset.mem_filter.1 hb).2
    have h3 := h2 a b x hxa x hxb
    have h4 : torusDist x x = 0 := by simp [torusDist, cyclicDist]
    rw [h4, Nat.cast_zero, mul_zero] at h3
    have h5 : indexDist a b ≤ 3 := by
      have := (h1 a b).trans (by linarith : (3 : ℝ) + ds a b ≤ 3)
      exact_mod_cast this
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
    unfold indexDist at h5
    exact max_le_iff.1 h5
  refine (Finset.card_le_card hsub).trans ?_
  rw [Finset.card_product]
  exact Nat.mul_le_mul (legs_near _) (legs_near _)

/-- The rows of the hopping matrix have absolute sum at most four. -/
private lemma legs_hop (x : Site l) : ∑ z, ‖Anderson2D.hopping l x z‖ ≤ 4 := by
  have h : ∀ (p : Prop) [Decidable p], ‖(if p then (1 : ℂ) else 0)‖ = if p then 1 else 0 := by
    intro p _
    split_ifs <;> simp
  have h1 : ∀ z, ‖Anderson2D.hopping l x z‖ ≤ (if z = x + (1, 0) then (1 : ℝ) else 0) +
      (if z = x - (1, 0) then 1 else 0) + (if z = x + (0, 1) then 1 else 0) +
      (if z = x - (0, 1) then 1 else 0) := fun z => by
    simp only [Anderson2D.hopping, Matrix.of_apply]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (h _).le (h _).le)) (h _).le)) (h _).le)
  refine (Finset.sum_le_sum fun z _ => h1 z).trans ?_
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  norm_num

/-- The diagonal of a set of tiles at one site is at most `u^κ`, before the change by the mass
near a site, (35.3) [eq:I3], and after it by the rule (35.4) [eq:I4]. -/
private lemma legs_diag (Q : AsmPath l kt n Ωs) (H : HostPar) {κ : ℝ} (hres : Q.Resid H κ)
    (hu : 1 ≤ H.u) (hh : 0 < H.h) (r : ℕ) (ω : GridSpace (Site l) n Ωs)
    (A : Finset (TileIndex kt kt)) (x : Site l) :
    |∑ a ∈ A, (if r = 0 then Q.e ω a x else Q.Pe ω a x)| ≤ H.u ^ κ := by
  have hi : 1 ≤ insertTime H.u := Real.one_le_rpow hu (by norm_num [fineExp])
  have hbig : (2 : ℝ) ≤ Real.exp (100 * insertTime H.u) := by
    linarith [Real.add_one_le_exp (100 * insertTime H.u)]
  have hnear := hres.near ω A x
  by_cases h0 : r = 0
  · simp only [h0, ite_true]
    refine le_trans ?_ hnear
    refine Finset.single_le_sum (f := fun z => |∑ a ∈ A, Q.e ω a z|) (fun z _ => abs_nonneg _) ?_
    have h1 : torusDist x x = 0 := by simp [torusDist, cyclicDist]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, h1, Nat.cast_zero, mul_zero]
    positivity
  · simp only [h0, ite_false]
    have hL : listCost H.u ≤ sizeCut H.u :=
      Real.rpow_le_rpow_of_exponent_le hu (by norm_num [fineExp])
    have h2 := jumpRule_moved hh hL (hres.jump ω A)
    obtain ⟨π, hπ, hPd⟩ := h2.map
    have h3 := hPd x
    rw [h3]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ hnear)
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_le_sum fun z _ => ?_
    split_ifs with h4 h5
    · exact le_rfl
    · have h6 : ∑ a ∈ A, Q.e ω a z = 0 := by
        by_contra hc
        have h7 := hπ z hc
        rw [h4] at h7
        have h8 : torusDist z x = torusDist x z := by
          unfold torusDist cyclicDist
          rw [min_comm (z.1 - x.1).val, min_comm (z.2 - x.2).val]
        rw [h8] at h7
        have h9 : Real.exp (-listCost H.u) ≤ 1 := by
          rw [Real.exp_le_one_iff, neg_nonpos]
          exact Real.rpow_nonneg (by linarith) _
        exact h5 (by linarith)
      rw [h6, abs_zero]
    · exact abs_nonneg _
    · exact le_rfl

/-- The absolute row sums of the operator of a set of tiles. -/
private lemma legs_row (Q : AsmPath l kt n Ωs) (H : HostPar) {κ : ℝ} (hres : Q.Resid H κ)
    (hu : 1 ≤ H.u) (hh : 0 < H.h) (h1 : ∀ a b, (indexDist a b : ℝ) ≤ 3 + Q.ds a b)
    (h2 : ∀ a b, ∀ x ∈ Q.Fa a, ∀ z ∈ Q.Fa b, Q.ds a b ≤ H.h * torusDist x z) (r : ℕ)
    (ω : GridSpace (Site l) n Ωs) (A : Finset (TileIndex kt kt)) (x : Site l) :
    ∑ z, ‖tileOp (Q.R r ω) A x z‖ ≤ 4 + 65 * H.u ^ κ := by
  have hk : 0 ≤ H.u ^ κ := Real.rpow_nonneg (by linarith) _
  have h3 : ∀ z, ‖tileOp (Q.R r ω) A x z‖ ≤ ‖Anderson2D.hopping l x z‖ +
      ((∑ a ∈ A, ‖Q.Rs ω a x z‖) +
        ‖if x = z then ((∑ a ∈ A, (if r = 0 then Q.e ω a x else Q.Pe ω a x) : ℝ) : ℂ)
          else 0‖) := fun z => by
    have e : tileOp (Q.R r ω) A x z = Anderson2D.hopping l x z - ((∑ a ∈ A, Q.Rs ω a x z) +
        if x = z then ((∑ a ∈ A, (if r = 0 then Q.e ω a x else Q.Pe ω a x) : ℝ) : ℂ)
          else 0) := by
      unfold tileOp AsmPath.R
      simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.add_apply, Matrix.diagonal_apply,
        Finset.sum_add_distrib]
      congr 2
      split_ifs <;> simp
    rw [e]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl
      ((norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) le_rfl)))
  have h4 : ∑ z, ∑ a ∈ A, ‖Q.Rs ω a x z‖ ≤ 64 * H.u ^ κ := by
    rw [Finset.sum_comm]
    have h5 : ∀ a ∈ A, ∑ z, ‖Q.Rs ω a x z‖ ≤ if x ∈ Q.Fa a then H.u ^ κ else 0 := by
      intro a _
      split_ifs with hx
      · exact (hres.real ω a).2 x
      · refine (Finset.sum_eq_zero fun z _ => ?_).le
        rw [norm_eq_zero]
        by_contra hc
        exact hx ((hres.supp ω a).1 x z hc).1
    refine (Finset.sum_le_sum h5).trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hk
    have h6 : (A.filter fun a => x ∈ Q.Fa a).card ≤ 64 :=
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans
        (legs_tiles Q.Fa Q.ds H.h h1 h2 x)
    exact_mod_cast h6
  have h7 : ∑ z, ‖if x = z then ((∑ a ∈ A, (if r = 0 then Q.e ω a x else Q.Pe ω a x) : ℝ) : ℂ)
      else 0‖ ≤ H.u ^ κ := by
    have e : ∀ z, ‖if x = z then
        ((∑ a ∈ A, (if r = 0 then Q.e ω a x else Q.Pe ω a x) : ℝ) : ℂ) else 0‖ =
        if x = z then |∑ a ∈ A, (if r = 0 then Q.e ω a x else Q.Pe ω a x)| else 0 := fun z => by
      split_ifs <;> simp [Complex.norm_real, -Complex.ofReal_sum]
    simp only [e, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact legs_diag Q H hres hu hh r ω A x
  refine (Finset.sum_le_sum fun z _ => h3 z).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h8 := legs_hop (l := l) x
  linarith

/-! ### The times -/

/-- Every level scale is at least the first one, (31.3) [eq:R3]. -/
private lemma legs_scale_ge {u : ℝ} (hu : 1 ≤ u) {n : ℕ} (hn : 1 ≤ n) :
    scaleD u ^ (13 / 10 : ℝ) ≤ levelScale u n := by
  have hD : 1 ≤ scaleD u := Real.one_le_rpow hu (by norm_num)
  have hr : 0 ≤ ordRate := by norm_num [ordRate]
  have h1 : ∀ j : ℕ, 1 ≤ j → scaleD u ^ (13 / 10 : ℝ) ≤ ordScale u j := fun j hj => by
    have h2 : (1 : ℝ) ≤ j := by exact_mod_cast hj
    refine Real.rpow_le_rpow_of_exponent_le hD ?_
    nlinarith
  unfold levelScale
  split_ifs
  · exact h1 n hn
  · unfold lateScale
    refine (h1 numOrd (by unfold numOrd; omega)).trans
      (le_mul_of_one_le_right ?_ (Real.one_le_rpow hD (by positivity)))
    exact Real.rpow_nonneg (by linarith) _

/-- Consecutive level scales differ by at least five when `u` is large, (31.3) [eq:R3]. -/
private lemma legs_scale_step {u : ℝ} (hu : Real.exp 1 ≤ u)
    (h9 : (10 ^ 9 : ℝ) ≤ scaleD u ^ (13 / 10 : ℝ)) {n : ℕ} (hn : 1 ≤ n) :
    levelScale u n + 5 ≤ levelScale u (n + 1) := by
  have hu1 : 1 ≤ u := (Real.one_le_exp zero_le_one).trans hu
  have hu0 : 0 < u := by linarith
  have hD : 1 ≤ scaleD u := Real.one_le_rpow hu1 (by norm_num)
  have hD0 : 0 < scaleD u := by linarith
  obtain ⟨δ, hδ, hstep⟩ : ∃ δ : ℝ, 6 / 100000 ≤ δ ∧
      levelScale u (n + 1) = levelScale u n * scaleD u ^ δ := by
    by_cases h1 : n + 1 ≤ numOrd
    · refine ⟨ordRate, by norm_num [ordRate], ?_⟩
      have h2 : n ≤ numOrd := by omega
      simp only [levelScale, h1, h2, ite_true, ordScale]
      rw [← Real.rpow_add hD0]
      push_cast
      ring_nf
    · refine ⟨6 / 100000, le_rfl, ?_⟩
      by_cases h2 : n ≤ numOrd
      · have h3 : n = numOrd := by omega
        have h4 : n + 1 - numOrd = 1 := by omega
        have e1 : levelScale u (n + 1) = lateScale u 1 := by rw [levelScale, ite_eq_right h1, h4]
        have e2 : levelScale u n = ordScale u numOrd := by rw [levelScale, ite_eq_left h2, h3]
        rw [e1, e2, lateScale]
        norm_num
      · have h4 : n + 1 - numOrd = (n - numOrd) + 1 := by omega
        simp only [levelScale, h1, h2, ite_false, h4, lateScale]
        rw [mul_assoc, ← Real.rpow_add hD0]
        push_cast
        ring_nf
  have h5 := legs_scale_ge hu1 hn
  have h6 : (1 : ℝ) ≤ Real.log u := (Real.le_log_iff_exp_le hu0).2 hu
  have h7 : (6 : ℝ) / 10 ^ 9 ≤ scaleD u ^ δ - 1 := by
    have h8 : Real.log (scaleD u) = 1 / 10000 * Real.log u := by
      unfold scaleD
      rw [Real.log_rpow hu0]
    have h10 := Real.add_one_le_exp (Real.log (scaleD u) * δ)
    rw [← Real.rpow_def_of_pos hD0] at h10
    have h11 : (6 : ℝ) / 10 ^ 9 ≤ Real.log (scaleD u) * δ := by
      rw [h8]
      nlinarith
    linarith
  rw [hstep]
  have h12 : (10 ^ 9 : ℝ) * (6 / 10 ^ 9) ≤ levelScale u n * (scaleD u ^ δ - 1) :=
    mul_le_mul (h9.trans h5) h7 (by norm_num) (le_trans (by positivity) (h9.trans h5))
  linarith

/-- Before the last leg two consecutive stages are at least the time four apart, §43.4
[sub:joint-4]. -/
private lemma legs_len {u : ℝ} (hu : Real.exp 1 ≤ u) (h64 : 64 * Real.log u ≤ insertTime u)
    (h2i : 2 * insertTime u ≤ scaleD u ^ (13 / 10 : ℝ))
    (h9 : (10 ^ 9 : ℝ) ≤ scaleD u ^ (13 / 10 : ℝ)) (t τ : ℕ → ℝ) (h0 : t 0 = 60 * Real.log u)
    (h1 : insertTime u ≤ t 1 ∧ t 1 ≤ insertTime u + 1) (hτ : RoundedTimes u τ)
    (h2 : ∀ r, 1 ≤ r → r ≤ lastLevel → t (r + 1) = τ r) (m : ℕ) (hm : m ≤ lastLevel) :
    4 ≤ t (m + 1) - t m := by
  have hu1 : 1 ≤ u := (Real.one_le_exp zero_le_one).trans hu
  have hlog : (1 : ℝ) ≤ Real.log u := (Real.le_log_iff_exp_le (by linarith)).2 hu
  rcases m with _ | _ | m
  · rw [h0]
    linarith [h1.1]
  · have h3 := h2 1 le_rfl (by unfold lastLevel numOrd numLate; omega)
    have h4 := (hτ 1).1
    have h5 := legs_scale_ge hu1 (le_refl 1)
    rw [h3]
    linarith [h1.2]
  · have h3 := h2 (m + 2) (by omega) (by omega)
    have h4 := h2 (m + 1) (by omega) (by omega)
    have h5 := legs_scale_step hu h9 (n := m + 1) (by omega)
    rw [h3, h4]
    linarith [(hτ (m + 2)).1, (hτ (m + 1)).2]

/-- The slope of the test times the level scale is at most `u^{1 − 3·10^{−6}}`, (30.3) [eq:D4] and
(31.3) [eq:R3]. -/
private lemma legs_slope {u : ℝ} (hu : 1 ≤ u) {n : ℕ} (hn : n ≤ lastLevel) :
    0 ≤ levelSlope u n ∧ levelSlope u n ≤ 1 ∧
      levelSlope u n * levelScale u n ≤ u ^ (999997 / 1000000 : ℝ) := by
  have hu0 : 0 < u := by linarith
  have hD : 1 ≤ scaleD u := Real.one_le_rpow hu (by norm_num)
  have hD0 : 0 < scaleD u := by linarith
  have hr : 0 ≤ ordRate := by norm_num [ordRate]
  have hrate : ordRate * 10 ^ 8 = 10000 - 4 / 100 - 13 / 10 := by norm_num [ordRate]
  have hpow : ∀ e : ℝ, e ≤ 9999.97 → scaleD u ^ e ≤ u ^ (999997 / 1000000 : ℝ) := fun e he => by
    unfold scaleD
    rw [← Real.rpow_mul hu0.le]
    refine Real.rpow_le_rpow_of_exponent_le hu ?_
    norm_num at he ⊢
    linarith
  unfold levelSlope levelScale
  split_ifs with h
  · refine ⟨zero_le_one, le_rfl, ?_⟩
    rw [one_mul]
    refine hpow _ ?_
    have h1 : (n : ℝ) ≤ 10 ^ 8 + 1 := by
      have : n ≤ 10 ^ 8 + 1 := h
      exact_mod_cast this
    have h2 := mul_le_mul_of_nonneg_left (show (n : ℝ) - 1 ≤ 10 ^ 8 by linarith) hr
    norm_num at h2 hrate ⊢
    linarith
  · have h1 : n - numOrd ≤ 500 := by
      unfold lastLevel numLate at hn
      omega
    have h2 : ((n - numOrd : ℕ) : ℝ) ≤ 500 := by exact_mod_cast h1
    refine ⟨Real.rpow_nonneg hD0.le _, ?_, ?_⟩
    · exact Real.rpow_le_one_of_one_le_of_nonpos hD (neg_nonpos.2 (by positivity))
    · unfold lateSlope lateScale ordScale
      rw [← Real.rpow_add hD0, ← Real.rpow_add hD0]
      refine hpow _ ?_
      have h3 : ((numOrd : ℝ) - 1) = 10 ^ 8 := by norm_num [numOrd]
      rw [h3]
      have h4 : (9999.97 : ℝ) = 999997 / 100 := by norm_num
      generalize ((n - numOrd : ℕ) : ℝ) = s at h2 ⊢
      rw [h4]
      linarith

/-- The logarithm of the entries after the change at a stage is at most a small power of `u`, after
(42.4) [eq:L38]. -/
private lemma legs_entry (K : StageConst) {u : ℝ} (τ : ℕ → ℝ) (hθ : 0 ≤ K.θ) (hθ1 : K.θ ≤ 1)
    (hCb : 0 ≤ K.Cb) (hu : 1 ≤ u) (hτ : RoundedTimes u τ) {m : ℕ} (hm : m ≤ lastLevel + 1) :
    0 ≤ K.b u τ m ∧ K.b u τ m ≤
      K.Cb * (2 + u ^ (999997 / 1000000 : ℝ) + √(insertTime u) + Real.log u) := by
  have hlog : 0 ≤ Real.log u := Real.log_nonneg hu
  have hp : 0 ≤ u ^ (999997 / 1000000 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hs := Real.sqrt_nonneg (insertTime u)
  rcases m with _ | _ | k
  · refine ⟨mul_nonneg hCb (by linarith), mul_le_mul_of_nonneg_left (by linarith) hCb⟩
  · refine ⟨mul_nonneg hCb (by linarith), mul_le_mul_of_nonneg_left (by linarith) hCb⟩
  · obtain ⟨a0, a1, a2⟩ := legs_slope hu (n := k + 1) (by omega)
    have h1 := hτ (k + 1)
    have h2 : 0 ≤ levelScale u (k + 1) :=
      (Real.rpow_nonneg (Real.rpow_nonneg (by linarith) _) _).trans (legs_scale_ge hu (by omega))
    have h3 : 0 ≤ τ (k + 1) := h2.trans h1.1
    have h4 : 0 ≤ K.θ * levelSlope u (k + 1) * τ (k + 1) := mul_nonneg (mul_nonneg hθ a0) h3
    have h5 : K.θ * levelSlope u (k + 1) * τ (k + 1) ≤
        u ^ (999997 / 1000000 : ℝ) + 1 := by
      have h6 : K.θ * levelSlope u (k + 1) ≤ levelSlope u (k + 1) := mul_le_of_le_one_left a0 hθ1
      refine (mul_le_mul_of_nonneg_right h6 h3).trans ?_
      refine (mul_le_mul_of_nonneg_left h1.2 a0).trans ?_
      rw [mul_add, mul_one]
      exact add_le_add a2 a1
    exact ⟨mul_nonneg hCb (by linarith), mul_le_mul_of_nonneg_left (by linarith) hCb⟩

/-! ### The thresholds -/

/-- Finitely many positive numbers have a positive lower bound. -/
private lemma legs_min (N : ℕ) (f : ℕ → ℝ) (hf : ∀ m ≤ N, 0 < f m) :
    ∃ c : ℝ, 0 < c ∧ ∀ m ≤ N, c ≤ f m := by
  induction N with
  | zero => exact ⟨f 0, hf 0 le_rfl, fun m hm => by rw [Nat.le_zero.1 hm]⟩
  | succ N ih =>
    obtain ⟨c, hc, h⟩ := ih fun m hm => hf m (by omega)
    refine ⟨min c (f (N + 1)), lt_min hc (hf _ le_rfl), fun m hm => ?_⟩
    rcases Nat.lt_or_ge m (N + 1) with h1 | h1
    · exact (min_le_left _ _).trans (h m (by omega))
    · rw [show m = N + 1 by omega]
      exact min_le_right _ _

/-- Finitely many numbers have an upper bound. -/
private lemma legs_max (N : ℕ) (f : ℕ → ℝ) : ∃ c : ℝ, ∀ m ≤ N, f m ≤ c := by
  induction N with
  | zero => exact ⟨f 0, fun m hm => by rw [Nat.le_zero.1 hm]⟩
  | succ N ih =>
    obtain ⟨c, h⟩ := ih
    refine ⟨max c (f (N + 1)), fun m hm => ?_⟩
    rcases Nat.lt_or_ge m (N + 1) with h1 | h1
    · exact (h m (by omega)).trans (le_max_left _ _)
    · rw [show m = N + 1 by omega]
      exact le_max_right _ _

/-- The conditions on `u` that the legs ask for hold when `u` is large. -/
private lemma legs_large (Cb κ : ℝ) {cs δ : ℝ} (hcs : 0 < cs) (hδ : 0 < δ) :
    ∀ᶠ u : ℝ in atTop, Real.exp 1 ≤ u ∧ Real.log u ≤ δ * (cs * u) ∧
      Cb * (2 + u ^ (999997 / 1000000 : ℝ) + √(insertTime u) + Real.log u) ≤ δ * (cs * u) ∧
      κ * Real.log u ≤ cs * u ∧ 5 ≤ 3 * (cs * u) ∧ 64 * Real.log u ≤ insertTime u ∧
      2 * insertTime u ≤ scaleD u ^ (13 / 10 : ℝ) ∧
      (10 ^ 9 : ℝ) ≤ scaleD u ^ (13 / 10 : ℝ) := by
  have habs : ∀ (C η : ℝ) (q : ℕ) (a b : ℝ), 0 < η → a < b →
      ∀ᶠ u : ℝ in atTop, C * Real.log u ^ q * u ^ a ≤ η * u ^ b := by
    intro C η q a b hη hab
    obtain ⟨u₀, h⟩ := log_pow_absorb (C := C) (η := η) (g := b - a) q hη (sub_pos.2 hab)
    filter_upwards [eventually_ge_atTop u₀] with u hu
    exact h u hu a b le_rfl
  have hq : 0 < δ * cs / 4 := by positivity
  filter_upwards [eventually_ge_atTop (Real.exp 1), habs 1 (δ * cs) 1 0 1 (by positivity) one_pos,
    habs (Cb * 2) (δ * cs / 4) 0 0 1 hq one_pos,
    habs Cb (δ * cs / 4) 0 (999997 / 1000000) 1 hq (by norm_num),
    habs Cb (δ * cs / 4) 0 (3 / (2 * 10 ^ 10)) 1 hq (by norm_num),
    habs Cb (δ * cs / 4) 1 0 1 hq one_pos, habs κ cs 1 0 1 hcs one_pos,
    habs 5 (3 * cs) 0 0 1 (by positivity) one_pos,
    habs 64 1 1 0 (3 / 10 ^ 10) one_pos (by norm_num),
    habs 2 1 0 (3 / 10 ^ 10) (13 / 100000) one_pos (by norm_num),
    habs (10 ^ 9) 1 0 0 (13 / 100000) one_pos (by norm_num)]
    with u a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
  have hu0 : 0 ≤ u := (Real.exp_pos 1).le.trans a1
  have hi : insertTime u = u ^ (3 / 10 ^ 10 : ℝ) := by
    unfold insertTime fineExp
    rw [mul_one_div]
  have hD : scaleD u ^ (13 / 10 : ℝ) = u ^ (13 / 100000 : ℝ) := by
    unfold scaleD
    rw [← Real.rpow_mul hu0]
    norm_num
  have hs : √(insertTime u) = u ^ (3 / (2 * 10 ^ 10) : ℝ) := by
    rw [hi, Real.sqrt_eq_rpow, ← Real.rpow_mul hu0]
    norm_num
  simp only [pow_zero, pow_one, mul_one, Real.rpow_zero, Real.rpow_one] at a2 a3 a4 a5 a6 a7 a8
  simp only [pow_zero, pow_one, mul_one, Real.rpow_zero] at a9 a10 a11
  refine ⟨a1, by linarith, ?_, a7, by linarith, by rw [hi]; linarith, by rw [hi, hD]; linarith,
    by rw [hD]; linarith⟩
  rw [hs]
  have e : Cb * (2 + u ^ (999997 / 1000000 : ℝ) + u ^ (3 / (2 * 10 ^ 10) : ℝ) + Real.log u) =
      Cb * 2 + Cb * u ^ (999997 / 1000000 : ℝ) + Cb * u ^ (3 / (2 * 10 ^ 10) : ℝ) +
        Cb * Real.log u := by ring
  rw [e]
  linarith

/-- The rule without lists and without tests is admissible. -/
private lemma legs_rule :
    (⟨1, fun _ _ => ∅, fun _ _ _ _ => ∅⟩ : ListRule).Ok := by
  refine ⟨le_rfl, 0, fun H l _ _ => ⟨fun s hs => absurd hs (Set.notMem_empty s),
    fun s hs => absurd hs (Set.notMem_empty s), fun ρ _ x₀ k => ?_, fun τ _ _ c => ?_⟩⟩
  · have e : {s : ListIx l | s ∈ (∅ : Set (ListIx l)) ∧ s.1 = k ∧ s.Near H.h (H.u ^ ρ) x₀} = ∅ :=
      Set.eq_empty_of_forall_notMem fun s hs => hs.1
    refine ⟨e ▸ Set.finite_empty, ?_⟩
    change ((Set.ncard {s : ListIx l | s ∈ (∅ : Set (ListIx l)) ∧ s.1 = k ∧
      s.Near H.h (H.u ^ ρ) x₀} : ℕ) : ℝ) ≤ _
    rw [e, Set.ncard_empty, Nat.cast_zero]
    exact (Real.exp_pos _).le
  · exact ⟨MeasurableSet.empty, by simp, fun _ _ _ => Iff.rfl⟩

/-! ### The leg from a stage -/

/-- **The interval from a stage is a leg**, §43.4 [sub:joint-4]: it has the sizes of Proposition 17
[pr:continuation] at every smallness `δ` that bounds its scales, the clock of §34.1
[sub:response-1], and the record of the stage on its event. -/
private lemma legs_leg {A₀ κ a ε N0 AF D : ℝ} {𝒞 : SiteFam} (Q : AsmPath l kt n Ωs)
    (K : StageConst) (H : HostPar) (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (y : LegPar) (m : ℕ)
    (hm : m ≤ lastLevel + 1) (hreach : (Q.Reach K H m).Nonempty) (hKc : K.c m = y.c)
    (hKk : K.k m = y.k) (hKCk : K.Ck m = y.Ck) (hKe : K.e m = y.e)
    (hreachm : MeasurableSet[gridPast (Q.nd m)] (Q.Reach K H m))
    (hop : Measurable[gridPast (Q.nd m)] (Q.op K H m)) (hreal : ∀ ω, RealSym (Q.op K H m ω))
    (hnorm : ∀ ω, OpNormLe (Q.op K H m ω) ((l : ℝ) ^ 2))
    (hroom : 1 ≤ y.c.Clab ∧ 1 ≤ y.c.aH) (he : 0 < y.e) (hu : Real.exp 1 ≤ H.u)
    (hd : 0 ≤ H.d ∧ H.d ≤ 1 / 2)
    (hcut : ∃ cut : Finset ℕ, (cut.card : ℝ) ≤ Real.exp (8 * H.T) ∧ ∀ s, 0 ≤ s → s ≤ H.T →
      ∃ G : CellGrid l, G.Comparable (1 / 2) 2 (ellAt H.u (s - 2 * Real.log H.h)) ∧
        ∀ I, Anderson2D.Probe.cellSet G I ∈ cutRects cut)
    (hsize : H.T - 2 * Real.log H.h ≤ pVol l ∧ ellAt H.u (H.T - 2 * Real.log H.h) ≤ l)
    (hT : H.T ≤ pVol l) (hl : 2 ≤ l) (hlT : Real.exp (8 * H.T) ≤ (l : ℝ) ^ 2)
    (hb0 : 0 ≤ K.b H.u Q.τ m) :
    ∃ L : Leg l n Ωs, Q.IsLeg K H m L ∧ L.gp = y.S.gp ∧ L.p = pVol l ∧ L.uSize = H.u ∧
      (∀ δ N2 : ℝ, N2 ≤ N0 → pVol l ≤ δ * H.u → Real.log H.u ≤ δ * pVol l →
        K.b H.u Q.τ m ≤ δ * pVol l → y.e ≤ δ → L.Adm y.c δ N2 AF D) ∧
      L.FromRest (physTime Q.g H.h (Q.nd m)) (-(2 * Real.log H.h)) ∧ L.Starts y.c y.k y.Ck ∧
      (m ≤ lastLevel → L.el L.nT = Q.t H (m + 1) - Q.t H m ∧ L.Gs L.nT = Q.G (m + 1)) := by
  classical
  obtain ⟨Ng, xg, hg⟩ := hQ.grid
  obtain ⟨cut, hcard, hcuts⟩ := hcut
  have hmono := legs_mono Q K H hQ
  have hu1 : 1 ≤ H.u := (Real.one_le_exp zero_le_one).trans hu
  have hu0 : 0 < H.u := one_pos.trans_le hu1
  have hh : 0 < H.h := hg.scale.base.mesh.1
  have hlogh : Real.log H.h ≤ 0 := Real.log_nonpos hh.le hg.scale.base.mesh.2
  have hn0 : Q.n₀ ≤ Q.nd m := hQ.nodes.1.le.trans (hmono (Nat.zero_le m))
  have hstop : Q.nd m ≤ Q.stop m := by
    unfold AsmPath.stop
    split_ifs with h
    · exact hmono (Nat.le_succ m)
    · rw [show m = lastLevel + 1 by omega]
      exact hQ.nodes.2.2.1.le
  have hstopn : Q.stop m ≤ n := by
    unfold AsmPath.stop
    split_ifs with h
    · exact (hmono (by omega : m + 1 ≤ lastLevel + 1)).trans hQ.nodes.2.2.1.le
    · exact le_rfl
  have hgt : Monotone (gridTime Q.g) := fun i j h =>
    Q.g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n h))
  have hg0 : gridTime Q.g Q.n₀ = -(2 * Real.log H.h) := by
    have := hg.start.2
    unfold physTime at this
    linarith
  have hgn : gridTime Q.g n = H.T - 2 * Real.log H.h := by
    have := hg.last
    unfold physTime at this
    linarith
  obtain ⟨nT, hnT⟩ : ∃ nT, nT = Q.stop m - Q.nd m := ⟨_, rfl⟩
  have hk : Q.nd m + nT = Q.stop m := by omega
  have hG : ∀ j, j ≤ nT → ∃ G : CellGrid l,
      G.Comparable (1 / 2) 2 (ellAt H.u (gridTime Q.g (Q.nd m + j))) ∧
        ∀ I, Anderson2D.Probe.cellSet G I ∈ cutRects cut := by
    intro j hj
    have h0 : 0 ≤ physTime Q.g H.h (Q.nd m + j) := by
      have := hgt (hn0.trans (Nat.le_add_right _ j))
      unfold physTime
      linarith
    have h1 : physTime Q.g H.h (Q.nd m + j) ≤ H.T := by
      have := hgt (show Q.nd m + j ≤ n by omega)
      unfold physTime
      linarith
    have h2 := hcuts _ h0 h1
    unfold physTime at h2
    rwa [add_sub_cancel_right] at h2
  choose Gc hGc using hG
  obtain ⟨Gs, hGs⟩ : ∃ Gs : ℕ → CellGrid l, Gs = fun j =>
      if m ≤ lastLevel ∧ j = nT then Q.G (m + 1)
      else if hj : j ≤ nT then Gc j hj else Q.G m := ⟨_, rfl⟩
  have hsub : ∀ c1 c2 : Finset ℕ, c1 ⊆ c2 → cutRects (l := l) c1 ⊆ cutRects c2 :=
    fun c1 c2 h => Finset.image_subset_image (Finset.product_subset_product
      (Finset.product_subset_product h h) (Finset.product_subset_product h h))
  let L : Leg l n Ωs :=
    { E := 4 - H.d, γ := 1 / H.u, gp := y.S.gp, g := Q.g, x := xg, k₀ := Q.nd m
      z₀ := fun ω => (nodePt Q.g H.u Q.n₀ (Q.nd m) ω).1
      H0 := Q.op K H m, nT := nT, Ng := Ng, p := pVol l, bi := K.b H.u Q.τ m, bs := 0
      ei := K.e m, m₀ := Q.m₀, part := Q.G m, Gs := Gs, cut := cut ∪ Finset.range (l + 1)
      lab := id, Hev := Set.univ, A := Q.Reach K H m }
  have hus : L.uSize = H.u := one_div_one_div H.u
  have ht : ∀ j, L.t j = gridTime Q.g (Q.nd m + j) := fun j => by
    unfold Run.t
    rfl
  have ht0 : L.t 0 = gridTime Q.g (Q.nd m) := by rw [ht, Nat.add_zero]
  have htT : L.t L.nT = gridTime Q.g (Q.stop m) := by
    rw [ht, ← hk]
  have hp1 : 1 ≤ pVol l := by
    have : 0 ≤ Real.log ((l : ℝ) ^ 2) :=
      Real.log_nonneg (one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ l)))
    change 1 ≤ 1 + Real.log ((l : ℝ) ^ 2)
    linarith
  have hℓ : 1 ≤ ellAt H.u (gridTime Q.g (Q.nd m)) := by
    have h0 : 0 ≤ gridTime Q.g (Q.nd m) := by
      have := hgt hn0
      linarith
    unfold ellAt
    exact one_le_mul_of_one_le_of_one_le hu1 (Real.one_le_exp (by linarith))
  obtain ⟨r1, r2, r3⟩ := room_sizes l hl hroom.1 hℓ
  refine ⟨L, ?_, rfl, rfl, hus, ?_, ?_, ?_, ?_⟩
  · exact ⟨⟨rfl, rfl, hk⟩, ⟨rfl, rfl, rfl⟩, fun _ => rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
  · intro δ N2 hN hp hlg hb hed
    have hδ : 0 ≤ δ := he.le.trans hed
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := hg.sizes
    have hnorm' : ∀ ω, BaseMat (Q.op K H m ω) y.c.aH ((l : ℝ) ^ 2) := fun ω =>
      ⟨hreal ω, opNormLe_mono (hnorm ω) (sq_nonneg _) (Real.self_le_rpow_of_one_le
        (one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ l))) hroom.2)⟩
    have hen : |4 - H.d| ≤ 4 := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    have hlen : L.el L.nT ≤ pVol l := by
      unfold Leg.el
      rw [htT, ht0]
      have h1 := hgt hstopn
      have h2 := hgt hn0
      linarith
    have hrange : ellAt L.uSize (L.t L.nT) ≤ l := by
      rw [hus, htT]
      refine le_trans ?_ hsize.2
      have := hgt hstopn
      unfold ellAt
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hu0.le
    have htime : gridTime Q.g n ≤ pVol l := by
      rw [hgn]
      exact hsize.1
    have hside : Real.log (2 + l / ellAt L.uSize (L.t 0)) ≤ y.c.Clab * pVol l := by
      rw [hus, ht0]
      exact r1
    have hcuts' : (((cut ∪ Finset.range (l + 1)).card : ℕ) : ℝ) ≤
        Real.exp (y.c.Clab * pVol l) := by
      have h1 : (cut.card : ℝ) ≤ (l : ℝ) ^ 2 := hcard.trans hlT
      have h2 : ((cut ∪ Finset.range (l + 1)).card : ℝ) ≤ cut.card + (l + 1) := by
        have := Finset.card_union_le cut (Finset.range (l + 1))
        rw [Finset.card_range] at this
        exact_mod_cast this
      have h3 : (2 : ℝ) ≤ l := by exact_mod_cast hl
      have h4 : Real.exp (pVol l) = Real.exp 1 * (l : ℝ) ^ 2 := by
        change Real.exp (1 + Real.log ((l : ℝ) ^ 2)) = _
        rw [Real.exp_add, Real.exp_log (by positivity)]
      have h5 : Real.exp (pVol l) ≤ Real.exp (y.c.Clab * pVol l) :=
        Real.exp_le_exp.2 (le_mul_of_one_le_left (by linarith) hroom.1)
      have h6 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h7 := mul_le_mul_of_nonneg_right h6 (sq_nonneg (l : ℝ))
      nlinarith
    have hcells : ∀ j ≤ L.nT, (L.Gs j).Comparable (1 / 2) 2 (ellAt L.uSize (L.t j)) := by
      intro j hj
      rw [hus, ht]
      change (Gs j).Comparable (1 / 2) 2 _
      simp only [hGs]
      by_cases h1 : m ≤ lastLevel ∧ j = nT
      · rw [ite_eq_left h1]
        have h3 := (hQ.cells.2 (m + 1) (by omega) (by omega)).1.1
        have h4 : Q.nd m + j = Q.nd (m + 1) := by
          rw [h1.2, hk]
          simp only [AsmPath.stop, h1.1, ite_true]
        rw [h4]
        exact h3
      · have h2 : j ≤ nT := hj
        rw [ite_eq_right h1, dite_eq_left h2]
        exact (hGc j h2).1
    have hrects : ∀ j ≤ L.nT, ∀ I,
        Anderson2D.Probe.cellSet (L.Gs j) I ∈ cutRects (l := l) L.cut := by
      intro j hj
      have key : ∀ G : CellGrid l, G = Gs j →
          ∀ I, Anderson2D.Probe.cellSet G I ∈ cutRects (l := l) (cut ∪ Finset.range (l + 1)) := by
        intro G hGj
        simp only [hGs] at hGj
        intro I
        by_cases h1 : m ≤ lastLevel ∧ j = nT
        · rw [ite_eq_left h1] at hGj
          subst hGj
          exact hsub _ _ Finset.subset_union_right
            ((hQ.cells.2 (m + 1) (by omega) (by omega)).2 I)
        · have h2 : j ≤ nT := hj
          rw [ite_eq_right h1, dite_eq_left h2] at hGj
          subst hGj
          exact hsub _ _ Finset.subset_union_left ((hGc j h2).2 I)
      exact key _ rfl
    have hz : Measurable[gridPast (Q.nd m)]
        fun ω : GridSpace (Site l) n Ωs => (nodePt Q.g H.u Q.n₀ (Q.nd m) ω).1 := by
      let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (Q.nd m)
      exact Measurable.of_eval fun x =>
        ((measurable_pi_apply x).comp (Anderson2D.Stage.stp_gridX_measurable Q.g (1 / H.u)
          (le_refl (Q.nd m)))).sub ((measurable_pi_apply x).comp
          (Anderson2D.Stage.stp_gridX_measurable Q.g (1 / H.u) hn0))
    exact
      { grid := ⟨g1, g2, g3, hN.trans g4, g5, g6, g7, g8, g9⟩
        energy := hen
        base := ⟨hop, hreal⟩
        norm := hnorm'
        one_le_p := hp1
        p_le := le_rfl
        p_small := by rw [hus]; exact hp
        log_small := by rw [hus]; exact hlg
        nodes := by change Q.nd m + nT ≤ n; omega
        len := hlen
        range := hrange
        time := htime
        side := hside
        labels := r2
        cuts := hcuts'
        bi_small := ⟨hb0, hb⟩
        bs_small := ⟨le_rfl, mul_nonneg hδ (by change 0 ≤ pVol l; linarith)⟩
        ei_small := ⟨by change 0 ≤ K.e m; rw [hKe]; exact he.le,
          by change K.e m ≤ δ; rw [hKe]; exact hed⟩
        cells := hcells
        rects := hrects
        meas_z := hz
        meas_A := hreachm
        meas_H := MeasurableSet.univ }
  · refine ⟨rfl, rfl, rfl, rfl, ⟨by linarith, ?_⟩, ?_⟩
    · rw [ht0]
      unfold physTime
      ring
    · rw [hus, ← hQ.times.1]
      have := hgt (hmono (Nat.zero_le m))
      unfold AsmPath.t physTime
      linarith
  · refine ⟨hreach, fun ω hω => ?_⟩
    have h := (hω m le_rfl).start.state
    rw [hKc, hKk, hKCk] at h
    rw [ht0]
    exact h
  · intro hm'
    have hs : Q.stop m = Q.nd (m + 1) := by simp only [AsmPath.stop, hm', ite_true]
    refine ⟨?_, ?_⟩
    · unfold Leg.el
      rw [htT, ht0, hs]
      unfold AsmPath.t physTime
      ring
    · change Gs nT = Q.G (m + 1)
      simp only [hGs, hm', and_self, ite_true]

end Helpers

/-- **All intervals of the path are legs**, with the constants of the schedule; the choice of
`c_*` is below the bounds of all legs. The volume is that of (30.1) [eq:realvolume]. The second
smallness `E`, the second threshold of the exponent of the grid and the second parameter are any
functions of the constants of the records, of the rate `b`, of `c_* = T/u` and of the exponent: the
estimates of §§37, 38 ask for sizes of their own on the same legs. -/
theorem legs_on_path (A₀ J κ : ℝ) (𝒞 : SiteFam) (w : WarmConst) (a D : ℝ) (up : ℕ → ℕ)
    (R : LegRule) (CG : ℝ) (hJ : 1 ≤ J) (hD : 0 < D) (ha : 0 < a) (hκ : 0 < κ) (hw : w.Ok κ)
    (y : ℕ → LegCore) (hy : CoresOk up R J D y) (E : StageConst → ℝ) (hE : ∀ K, 0 < E K)
    (AF' : StageConst → ℝ → ℝ → ℝ)
    (N' : StageConst → ℝ → ℝ → ℝ → ℝ) :
    AfterLegs A₀ J κ 𝒞 w a D up R CG y (@fun x K H b _ l _ _ _ _ _ _ Q =>
      (H.T ≤ pVol l ∧ pVol l ≤ (11 + 2 * J) * H.T) ∧ ∃ AF : ℝ, AF' K b (H.T / H.u) ≤ AF ∧
        ∀ m ≤ lastLevel + 1, LegOn (x m) (E K) (N' K b (H.T / H.u) AF) AF D Q K H m) := by
  refine ⟨1, one_pos, fun θ hθ hθ1 => ⟨0, fun Cb hCb => ⟨1, one_pos, fun x hx => ?_⟩⟩⟩
  refine ⟨⟨1, fun _ _ => ∅, fun _ _ _ _ => ∅⟩, legs_rule,
    fun 𝒲 h𝒲 _ cV _ => ⟨0, 0, id, fun CL C4 _ _ _ => ⟨1, one_pos, fun b _ _ => ?_⟩⟩⟩
  obtain ⟨εc, hεc, hcut⟩ := natCuts_exist
  obtain ⟨εs, hεs, hsc⟩ := natScale_sizes
  refine ⟨min εc εs, lt_min hεc hεs, fun ε hε hε' => ?_⟩
  let K := stageOf w x CG θ Cb 𝒲 cV CL C4
  have hK : K = stageOf w x CG θ Cb 𝒲 cV CL C4 := rfl
  have hJ0 : (0 : ℝ) < 11 + 2 * J := by linarith
  have hok : ∀ m ≤ lastLevel + 1, (x m).Ok (11 + 2 * J) D := hx.1.2.1
  have hroom := hx.1.room
  have hfin : ∀ m ≤ lastLevel + 1, 0 < min (x m).c₁ (min ((x m).ε / (11 + 2 * J))
      (1 / (40000 * (x m).CD ^ 2 * (11 + 2 * J)))) := fun m hm => by
    obtain ⟨p1, p2, p3, -⟩ := (hok m hm).pos
    exact lt_min p3 (lt_min (div_pos p2 hJ0) (by positivity))
  obtain ⟨c₁, hc₁, hc₁le⟩ := legs_min (lastLevel + 1) _ hfin
  refine ⟨min c₁ (min (E K / (11 + 2 * J)) (min (1 / (11 + 2 * J)) (Real.pi / J))), ?_,
    fun cs hcs hcs' => ?_⟩
  · exact lt_min hc₁ (lt_min (div_pos (hE K) hJ0)
      (lt_min (by positivity) (div_pos Real.pi_pos (by linarith))))
  obtain ⟨A1, hA1⟩ := legs_max (lastLevel + 1) fun m => (x m).AF0
  refine ⟨max (AF' K b cs) A1, fun AF hAF => ?_⟩
  obtain ⟨B1, hB1⟩ := legs_max (lastLevel + 1) fun m => (x m).N0 AF
  refine ⟨max (N' K b cs AF) B1, fun N0 hN0 η _ => ?_⟩
  obtain ⟨δ, hδ, hδ'⟩ := legs_min (lastLevel + 1) (fun m => min (E K) (x m).ε)
    fun m hm => lt_min (hE K) (hok m hm).pos.2.1
  have hcsJ : cs * J ≤ Real.pi := by
    have h := hcs'.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    rwa [le_div_iff₀ (by linarith)] at h
  obtain ⟨uv, hv⟩ := volumeRows_eventually (c := cs) (J := J) (η := 1 / 2) hcs hJ
    (by rwa [mul_comm]) (by norm_num) le_rfl
  obtain ⟨-, uW, hW⟩ := h𝒲
  obtain ⟨u1, h1⟩ := Filter.eventually_atTop.1 (legs_large Cb κ hcs hδ)
  refine ⟨1 / 2, max u1 (max uv uW), by norm_num, fun H l kt n _ _ Ωs _ Q hu hH hQ => ?_⟩
  simp only [max_le_iff] at hu
  obtain ⟨hu1, huv, huW⟩ := hu
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := h1 H.u hu1
  have hu_one : 1 ≤ H.u := (Real.one_le_exp zero_le_one).trans b1
  have hu0 : 0 < H.u := one_pos.trans_le hu_one
  have hT : H.T = cs * H.u := hH.time
  have hT0 : 0 < H.T := by rw [hT]; exact mul_pos hcs hu0
  have hcsu : H.T / H.u = cs := by rw [hT]; field_simp
  have vol := hv H.u H.T H.M H.d l huv hH
  have hpJ : pVol l ≤ (11 + 2 * J) * H.T := vol.volume_le
  have hTp : H.T ≤ pVol l := vol.volume_ge
  obtain ⟨Ng, xg, hg⟩ := hQ.grid
  have hNc := hg.scale.mono hε (hε'.trans (min_le_left _ _)) hT0.le
  have hNs := hg.scale.mono hε (hε'.trans (min_le_right _ _)) hT0.le
  have hcutH := hcut l H.u H.h (4 - H.d) H.T 0 hNc le_rfl hT0.le
  have hsizes := hsc l H.u H.h (4 - H.d) H.T 0 hNs le_rfl hT0.le
  have hcutH' : ∃ cut : Finset ℕ, (cut.card : ℝ) ≤ Real.exp (8 * H.T) ∧ ∀ s, 0 ≤ s → s ≤ H.T →
      ∃ G : CellGrid l, G.Comparable (1 / 2) 2 (ellAt H.u (s - 2 * Real.log H.h)) ∧
        ∀ I, Anderson2D.Probe.cellSet G I ∈ cutRects cut := hcutH
  have hh : 0 < H.h := hg.scale.base.mesh.1
  have hhl : H.h * l ≤ l := mul_le_of_le_one_left (Nat.cast_nonneg _) hg.scale.base.mesh.2
  have hl4 : Real.exp (4 * H.T) ≤ (l : ℝ) := hg.scale.side.1.trans hhl
  have hl2 : 2 ≤ l := by
    have : (2 : ℝ) ≤ l := hg.scale.base.side.trans hhl
    exact_mod_cast this
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast (by omega : 1 ≤ l)
  have hlT : Real.exp (8 * H.T) ≤ (l : ℝ) ^ 2 := by
    have e : Real.exp (8 * H.T) = Real.exp (4 * H.T) ^ 2 := by
      rw [← Real.exp_natCast_mul]
      ring_nf
    rw [e]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hl4 2
  have huκ : H.u ^ κ ≤ Real.exp H.T := by
    rw [Real.rpow_def_of_pos hu0]
    refine Real.exp_le_exp.2 ?_
    rw [hT, mul_comm]
    exact b4
  have hnormsize : 4 + 65 * H.u ^ κ ≤ (l : ℝ) ^ 2 := by
    have h3 : (69 : ℝ) ≤ Real.exp (3 * H.T) := by
      have h5 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h6 : (69 : ℝ) ≤ Real.exp 5 := by
        calc (69 : ℝ) ≤ 2.7 ^ 5 := by norm_num
          _ ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) h5 5
          _ = _ := by rw [← Real.exp_natCast_mul]; norm_num
      exact h6.trans (Real.exp_le_exp.2 (by rw [hT]; exact b5))
    have h4 : Real.exp (4 * H.T) = Real.exp H.T * Real.exp (3 * H.T) := by
      rw [← Real.exp_add]
      ring_nf
    have h7 : 1 ≤ Real.exp H.T := Real.one_le_exp hT0.le
    have h8 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos H.T).le
    have h9 : (l : ℝ) ≤ (l : ℝ) ^ 2 := le_self_pow₀ hl1 two_ne_zero
    linarith only [huκ, h7, h8, h4, hl4, h9]
  have hKrule : K.rule = 𝒲 := by rw [hK]; rfl
  have hat : K.rule.At H l := by
    rw [hKrule]
    exact hW H l huW
  have hQ' : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D := by rw [hK]; exact hQ
  obtain ⟨hreachm, hopm, hreal⟩ := legs_meas Q K H hQ' hu0 hat
  refine ⟨⟨hTp, hpJ⟩, AF, ?_, fun m hm => ⟨?_, fun hne => ?_⟩⟩
  · rw [hcsu]
    exact (le_max_left _ _).trans hAF
  all_goals
    have hxm := hok m hm
    have hcs1 : cs ≤ c₁ := hcs'.trans (min_le_left _ _)
    have hcm := hcs1.trans (hc₁le m hm)
  · rw [hT]
    exact mul_le_mul_of_nonneg_right (hcm.trans (min_le_left _ _)) hu0.le
  have hcsε : cs * (11 + 2 * J) ≤ (x m).ε := by
    have h := hcm.trans ((min_le_right _ _).trans (min_le_left _ _))
    rwa [le_div_iff₀ hJ0] at h
  have hcsE : cs * (11 + 2 * J) ≤ E K := by
    have h := hcs'.trans ((min_le_right _ _).trans (min_le_left _ _))
    rwa [le_div_iff₀ hJ0] at h
  have hcs1' : cs * (11 + 2 * J) ≤ 1 := by
    have h := hcs'.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    rwa [le_div_iff₀ hJ0] at h
  have hpu : ∀ δ' : ℝ, cs * (11 + 2 * J) ≤ δ' → pVol l ≤ δ' * H.u := fun δ' h => by
    refine hpJ.trans ?_
    have := mul_le_mul_of_nonneg_right h hu0.le
    rw [hT]
    linarith
  have hKc : K.c m = (x m).c := by rw [hK]; rfl
  have hKk : K.k m = (x m).k := by rw [hK]; rfl
  have hKCk : K.Ck m = (x m).Ck := by rw [hK]; rfl
  have hKe : K.e m = (x m).e := by rw [hK]; rfl
  have hKθ : K.θ = θ := by rw [hK]; rfl
  have hKCb : K.Cb = Cb := by rw [hK]; rfl
  have hent := legs_entry K Q.τ (by rw [hKθ]; exact hθ.le) (by rw [hKθ]; exact hθ1)
    (by rw [hKCb]; exact hCb) hu_one hQ'.times.2.2.1 hm
  have hnorm : ∀ ω, OpNormLe (Q.op K H m ω) ((l : ℝ) ^ 2) := fun ω => by
    refine legs_schur _ (fun x' z' => ?_) (sq_nonneg _) fun x' => ?_
    · rw [← (hreal m ω).1.apply x' z', norm_star]
    · refine le_trans ?_ hnormsize
      exact legs_row Q H hQ'.resid hu_one hh hQ'.tiles.2.2.1
        (fun a b x'' hx z'' hz => (hQ'.tiles.2.2.2.2 a b x'' hx z'' hz).1) _ ω _ x'
  obtain ⟨L, hL, hgp, hp, hus, hadm, hrest, hst, hlen⟩ := legs_leg Q K H hQ' (x m) m hm hne hKc
    hKk hKCk hKe (hreachm m) (hopm m) (hreal m) hnorm (hroom m hm) hxm.emp.1 b1
    ⟨hH.gap_nonneg, hH.gap_le⟩ hcutH' ⟨hsizes.2.2.1, hsizes.2.2.2.1⟩ hTp hl2 hlT hent.1
  have hδp : ∀ δ' : ℝ, δ ≤ δ' → δ * (cs * H.u) ≤ δ' * pVol l := fun δ' h => by
    rw [← hT]
    exact mul_le_mul h hTp hT0.le (hδ.le.trans h)
  have hlg : ∀ δ' : ℝ, δ ≤ δ' → Real.log H.u ≤ δ' * pVol l := fun δ' h => b2.trans (hδp δ' h)
  have hbi : ∀ δ' : ℝ, δ ≤ δ' → K.b H.u Q.τ m ≤ δ' * pVol l := fun δ' h => by
    refine (hent.2.trans ?_).trans (hδp δ' h)
    rw [hKCb]
    exact b3
  have hδE : δ ≤ E K := (hδ' m hm).trans (min_le_left _ _)
  have hδε : δ ≤ (x m).ε := (hδ' m hm).trans (min_le_right _ _)
  have heε : (x m).e ≤ (x m).ε := hxm.emp.2.trans (by linarith [hxm.pos.2.1])
  refine ⟨L, hL, ?_, hgp, ?_, ?_, hrest, hst, ?_, ?_, fun hm' => ?_⟩
  · exact (hA1 m hm).trans ((le_max_right _ _).trans hAF)
  · exact hadm _ _ ((hB1 m hm).trans ((le_max_right _ _).trans hN0)) (hpu _ hcsε) (hlg _ hδε)
      (hbi _ hδε) heε
  · intro heE
    rw [hcsu]
    exact hadm _ _ ((le_max_left _ _).trans hN0) (hpu _ hcsE) (hlg _ hδE) (hbi _ hδE) heE
  · have hCD := hxm.pos.1
    rw [hp, hus]
    have h2 : pVol l / H.u ≤ cs * (11 + 2 * J) := by
      rw [div_le_iff₀ hu0]
      exact hpu _ le_rfl
    have h3 : cs ≤ 1 / (40000 * (x m).CD ^ 2 * (11 + 2 * J)) :=
      hcm.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h3
    have h4 : √(pVol l / H.u) ≤ 1 / (200 * (x m).CD) := by
      have h5 : pVol l / H.u ≤ (1 / (200 * (x m).CD)) ^ 2 := by
        rw [div_pow, one_pow, le_div_iff₀ (by positivity)]
        refine le_trans (mul_le_mul_of_nonneg_right h2 (by positivity)) (le_trans ?_ h3)
        exact le_of_eq (by ring)
      refine (Real.sqrt_le_sqrt h5).trans (le_of_eq (Real.sqrt_sq (by positivity)))
    refine (mul_le_mul_of_nonneg_left h4 hCD.le).trans (le_of_eq ?_)
    field_simp
  · rw [hp, hus]
    have := hpu 1 hcs1'
    rwa [one_mul] at this
  · obtain ⟨h5, h6⟩ := hlen hm'
    refine ⟨?_, h6⟩
    rw [h5]
    exact legs_len b1 b6 b7 b8 (fun j => Q.t H j) Q.τ hQ'.times.1 hQ'.times.2.1 hQ'.times.2.2.1
      hQ'.times.2.2.2 m hm'

/-- The estimate of §34.1 [sub:response-1] on the path: every leg of the schedule has all
conclusions at all its nodes, except with the joint probability `e^{−DT}`. -/
theorem leg_bound_on_path {J D : ℝ} {y : LegPar} {K : StageConst} {H : HostPar} {m : ℕ}
    (Q : AsmPath l kt n Ωs) (hy : y.Ok (11 + 2 * J) D) (hu : 0 < H.u) (hT : 0 < H.T)
    (hp : H.T ≤ pVol l ∧ pVol l ≤ (11 + 2 * J) * H.T) (hc : H.T ≤ y.c₁ * H.u) {L : Leg l n Ωs}
    {AF' : ℝ} (hL : Q.IsLeg K H m L) (hAF : y.AF0 ≤ AF') (hgp : L.gp = y.S.gp)
    (hadm : L.Adm y.c y.ε (y.N0 AF') AF' D)
    (hrest : L.FromRest (physTime Q.g H.h (Q.nd m)) (-(2 * Real.log H.h)))
    (hst : L.Starts y.c y.k y.Ck) :
    gridMeasure Q.P (Q.Reach K H m ∩ {ω | ∃ j ≤ L.nT,
        ¬ RespGood y.c y.O y.S (1 / 8) y.Ch y.CD y.eM L ω j}) ≤
      ENNReal.ofReal (Real.exp (-(D * H.T))) * gridMeasure Q.P (Q.Reach K H m) := by
  have hsize : H.T / H.u * L.uSize = H.T := by
    rw [Leg.uSize, hL.data.1]; field_simp
  have h1 := hy.law AF' hAF (H.T / H.u) (by positivity) ((div_le_iff₀ hu).2 hc) l n Ωs Q.P L _ _
    hgp hadm hrest hst (by rw [hsize]; exact hp.1) (by rw [hsize]; exact hp.2)
  rwa [hsize, hL.event] at h1

/-- The root of the deviation has a coefficient of size one: `C_D√((1 + s)r) ≤ √(1 + t)` for `s ≤ t`
if `C_D√r ≤ 1/200`. -/
theorem root_coeff {CD s t r : ℝ} (hCD : 0 ≤ CD) (hr : 0 ≤ r) (hs : -1 ≤ s) (hst : s ≤ t)
    (h : CD * √r ≤ 1 / 200) : CD * √((1 + s) * r) ≤ √(1 + t) := by
  have h1 : √((1 + s) * r) = √(1 + s) * √r := Real.sqrt_mul (by linarith) _
  have h2 : √(1 + s) ≤ √(1 + t) := Real.sqrt_le_sqrt (by linarith)
  have h3 := Real.sqrt_nonneg (1 + s)
  have h4 := mul_nonneg hCD (Real.sqrt_nonneg r)
  rw [h1]
  nlinarith

/-- **The left limit from the leg**: if the conclusions of the leg from the stage `m` hold at its
last node, the record `LeftState` of the stage holds, with the constants of the schedule. -/
theorem left_of_leg {J D : ℝ} {x : ℕ → LegPar} {CG θ Cb cV CL : ℝ} {𝒲 : ListRule} {C4 : ℕ → ℝ}
    {w : WarmConst} {H : HostPar} {m : ℕ} (hm : m ≤ lastLevel) (Q : AsmPath l kt n Ωs)
    (hy : (x m).Ok (11 + 2 * J) D) (hu : 1 ≤ H.u) {L : Leg l n Ωs} {AF' : ℝ}
    (hL : Q.IsLeg (stageOf w x CG θ Cb 𝒲 cV CL C4) H m L)
    (hadm : L.Adm (x m).c (x m).ε ((x m).N0 AF') AF' D)
    (hrest : L.FromRest (physTime Q.g H.h (Q.nd m)) (-(2 * Real.log H.h)))
    (h2 : (x m).CD * √(L.p / L.uSize) ≤ 1 / 200) (h3 : L.p ≤ L.uSize) (h4 : 4 ≤ L.el L.nT)
    (h5 : L.Gs L.nT = Q.G (m + 1)) {ω : GridSpace (Site l) n Ωs}
    (hω : ω ∈ Q.Reach (stageOf w x CG θ Cb 𝒲 cV CL C4) H m)
    (h : RespGood (x m).c (x m).O (x m).S (1 / 8) (x m).Ch (x m).CD (x m).eM L ω L.nT) :
    Q.LeftState (stageOf w x CG θ Cb 𝒲 cV CL C4) H m ω := by
  set K := stageOf w x CG θ Cb 𝒲 cV CL C4 with hK
  have hu0 : 0 < H.u := one_pos.trans_le hu
  have hsize : L.uSize = H.u := by rw [Leg.uSize, hL.data.1, one_div_one_div]
  have hend : L.k₀ + L.nT = Q.nd (m + 1) := by
    rw [hL.nodes.2.2, AsmPath.stop, ite_eq_left hm]
  have hcen := (hω m le_rfl).start.state.center
  have hrec := record_at_end L hadm hy.low hy.gap (c := (x m).c) (by rw [hL.scales.2.2.1]; exact
    hcen)
    h h4 (mul_nonneg hy.pos.1.le (Real.sqrt_nonneg _)) h2
  have ht : L.t L.nT = gridTime Q.g (Q.nd (m + 1)) := by
    rw [Run.t, hend, hL.nodes.1]
  have ht0 : L.t 0 = gridTime Q.g (Q.nd m) := by
    rw [Run.t, hL.nodes.1, hL.nodes.2.1, Nat.add_zero]
  have hz : (L.st ω L.nT).2 = (nodePt Q.g H.u Q.n₀ (Q.nd (m + 1)) ω).1 := by
    rw [nativeX_state L (n₀ := Q.n₀) hadm.nodes ?_ h.good.alive, hend, hL.nodes.1, hL.data.1]
    · rfl
    · rw [hL.state, hL.nodes.1, hL.nodes.2.1, hL.data.1]; rfl
  have hk : (x m).S.k = K.k m := hy.stop.2.1
  -- the state before the change with the weaker constants
  have h6 := { hrec with
    cap := h.entry
    emp := h.emp }
  rw [ht, hz, h5, hL.data.2.1, hL.data.1, hL.data.2.2, hL.scales.2.1, hL.scales.2.2.1, hk] at h6
  refine { h6 with cap := fun x' z' => (h6.cap x' z').trans ?_ }
  -- the entries
  have h7 : 0 ≤ physTime Q.g H.h (Q.nd m) := by
    have := hrest.late
    rw [hsize] at this
    linarith [Real.log_nonneg hu]
  have hel : L.el L.nT = Q.t H (m + 1) - physTime Q.g H.h (Q.nd m) := by
    rw [Leg.el, ht, ht0]
    unfold AsmPath.t physTime; ring
  have h8 : L.el L.nT ≤ Q.t H (m + 1) := by linarith
  have h9 : 0 ≤ L.p / L.uSize ∧ L.p / L.uSize ≤ 1 := by
    rw [hsize] at h3 ⊢
    exact ⟨div_nonneg (by linarith [hadm.one_le_p]) hu0.le, (div_le_one hu0).2 h3⟩
  have h11 : (1 + L.el L.nT) / √L.uSize ≤ (1 + Q.t H (m + 1)) / √H.u := by
    rw [hsize]; gcongr
  have h12 : K.bl H.u Q.τ m (Q.t H (m + 1)) = (x m).O.C * (1 + L.bi) +
      √(1 + Q.t H (m + 1)) + (x m).CD * ((1 + Q.t H (m + 1)) / √H.u) := by
    rw [hL.scales.1]; rfl
  rw [h12]
  have h13 := mul_le_mul_of_nonneg_left h11 hy.pos.1.le
  have h14 := root_coeff hy.pos.1.le h9.1 (by linarith [h9.1]) h8 h2
  rw [← mul_div_assoc] at h14
  rw [mul_add]
  linarith

/-- **The gate of the legs**: on the path every leg of the schedule keeps its estimates up to the
left limit at the next stage. The failure power of the legs is at least `A₀ + 5`. -/
theorem leg_gate : GateStmt LegClaim := by
  intro A₀ J hA hJ
  refine ⟨A₀ + 5, id, fun D up hD _ a κ 𝒞 w ha hκ _ hw _ _ _ _ => ⟨0, fun CG _ =>
    ⟨⟨fun _ _ _ _ => 0, fun _ _ _ _ _ _ _ => 0⟩, fun R _ y _ _ hy =>
    (legs_on_path A₀ J κ 𝒞 w a D up R CG hJ (by linarith) ha hκ hw y hy (fun _ => 1)
      (fun _ => one_pos) (fun _ _ _ => 0) fun _ _ _ _ => 0).imp fun x hx b _ => ⟨1, ?_⟩⟩⟩⟩
  intro θ Cb 𝒲 cV CL C4 H η cs l kt n _ _ Ωs _ Q ε N0 AF hu hT _ _ _ _ h m hm
  set K := stageOf w x CG θ Cb 𝒲 cV CL C4 with hK
  rcases (Q.Reach K H m).eq_empty_or_nonempty with h0 | h0
  · rw [h0, Set.empty_inter, measure_empty]; exact zero_le
  have hy := hx.1.2.1 m (by omega)
  obtain ⟨AF', -, h1⟩ := h.2
  obtain ⟨hc, h1⟩ := h1 m (by omega)
  obtain ⟨L, hL, hAF, hgp, hadm, -, hrest, hst, h2, h3, h4⟩ := h1 h0
  obtain ⟨h4, h5⟩ := h4 hm
  have hprob : IsProbabilityMeasure (gridMeasure (ι := Site l) Q.P) :=
    Anderson2D.Assign.run_grid_prob Q.P
  have h6 := leg_bound_on_path Q hy (one_pos.trans_le hu) (one_pos.trans_le hT) h.1 hc hL hAF hgp
    hadm hrest hst
  refine (measure_mono fun ω hω => ?_).trans (h6.trans ?_)
  · refine ⟨hω.1, L.nT, le_rfl, fun h7 => hω.2 ?_⟩
    exact left_of_leg hm Q hy hu hL hadm hrest h2 h3 h4 h5 hω.1 h7
  · calc _ ≤ ENNReal.ofReal (Real.exp (-(D * H.T))) * 1 := mul_le_mul' le_rfl prob_le_one
      _ ≤ failUnit A₀ H := by
          rw [mul_one, failUnit]
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith))

end AndersonEdge
