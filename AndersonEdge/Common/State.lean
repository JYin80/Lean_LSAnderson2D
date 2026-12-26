module

public import AndersonEdge.Leg.Theorem
public import AndersonEdge.Native.Event
public import AndersonEdge.Returns.PatchBlocks

/-!
# The state of the physical path at one node

§25.4 [sub:common-path-4] and §25.7 [sub:common-path-7]: the state of the operator `H₀ + diag(X)` at
the native potential of a node, the entrance record and the conclusions (A) [eq:gap],
(B) [eq:regular] at one state, and the measurability of these tests in the past of the node.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial

noncomputable section

namespace AndersonEdge

variable {l n : ℕ} [NeZero l] {Ωs : Fin (n + 1) → Type}

/-- The physical time `s` of the node `k`: the clock of the grid is `s + X` with `X = −2 log h`,
(15.4) [eq:dictionary]. -/
def physTime (g : GridNodes n) (h : ℝ) (k : ℕ) : ℝ := gridTime g k + 2 * Real.log h

/-- The native potential and the time at the node `k`, §25.1 [sub:common-path-1]. -/
def nodePt (g : GridNodes n) (u : ℝ) (n₀ k : ℕ) (ω : GridSpace (Site l) n Ωs) :
    (Site l → ℝ) × ℝ :=
  (nativeX g (1 / u) n₀ k ω, gridTime g k)

/-- The state at the node `k` of the operator `H + diag(X)`, with `H = A − T` for the residual `T`
that is still present, §25.4 [sub:common-path-4]. -/
def nodeSt (g : GridNodes n) (u E : ℝ) (n₀ : ℕ) (H : Matrix (Site l) (Site l) ℂ) (k : ℕ)
    (ω : GridSpace (Site l) n Ωs) : RespData l :=
  stateData' H E (1 / u) (nodePt g u n₀ k ω)

/-- The entrance record of an interval at one state, (A) [eq:gap] and (B) [eq:regular]: the low data
with the constants `c`, the high order `k` with `C_k`, the entrance scales `b` and `e`, the center
`m₀` and the partition `G`. -/
structure StateRec (c : LegLow) (k : ℕ) (Ck b e : ℝ) (m₀ : ℂ) (G : CellGrid l) (d : RespData l) :
    Prop where
  /-- `‖Q‖ ≤ q_i`. -/
  gap : OpNormLe (analyticQ d.G d.β) c.qin
  /-- `log(2 + |G(x, z)| + 1/y_x) ≤ b`. -/
  cap : ∀ x z, Real.log (2 + (‖d.G x z‖ + 1 / d.y x)) ≤ b
  /-- The empirical error is at most `e`. -/
  emp : EmpErr d m₀ c.ρ₀ e
  /-- The sides of the partition. -/
  part : G.Comparable c.κm c.κp (ellOf d)
  /-- The two-sided form comparison. -/
  form : FormBounds d G c.b c.B
  /-- The low moments. -/
  moments : ∀ j ∈ c.low, d.J j ≤ c.K j
  /-- The high data. -/
  high : EntranceHigh d k Ck G

/-- The constants of the conclusions (A) [eq:gap] and (B) [eq:regular] on an interval. -/
structure GoodPar where
  /-- The constants that depend on the low data only. -/
  O : LegOut
  /-- The bound of `‖Q‖`. -/
  q : ℝ
  /-- The smallest scaled side of the squares of the empirical error. -/
  ρ₀ : ℝ
  /-- The list of low orders. -/
  low : Finset ℕ
  /-- The high order. -/
  k : ℕ
  /-- The high constant. -/
  Ch : ℝ

/-- (A) [eq:gap] and (B) [eq:regular] at one state, with the center `m₀`, the empirical error `e`
and the logarithm `b` of the entries and of `1/y`; the form, the masses and the weighted cells on
every partition with sides in `[ℓ/4, 4ℓ]`. -/
structure StateGood (p : GoodPar) (m₀ : ℂ) (e b : ℝ) (d : RespData l) : Prop where
  /-- `‖Q‖ ≤ q`. -/
  gap : OpNormLe (analyticQ d.G d.β) p.q
  /-- The empirical error. -/
  emp : EmpErr d m₀ p.ρ₀ e
  /-- The two-sided form comparison. -/
  form : ∀ G : CellGrid l, G.Comparable (1 / 4) 4 (ellOf d) → FormBounds d G p.O.bf p.O.Bf
  /-- The masses of the cells. -/
  cells : ∀ G : CellGrid l, G.Comparable (1 / 4) 4 (ellOf d) → ∀ I,
    p.O.mlo ≤ G.cellMass d.mass I ∧ G.cellMass d.mass I ≤ p.O.mhi
  /-- The low moments. -/
  moments : ∀ j ∈ p.low, d.J j ≤ p.O.K j
  /-- The high order. -/
  high : ∀ G : CellGrid l, G.Comparable (1 / 4) 4 (ellOf d) → EntranceHigh d p.k p.Ch G
  /-- The norm from `4/3` to `4`. -/
  global : GlobalNorm d p.Ch
  /-- `log(2 + |G(x, z)| + 1/y_x) ≤ b`. -/
  cap : ∀ x z, Real.log (2 + (‖d.G x z‖ + 1 / d.y x)) ≤ b

/-- The tests (A) [eq:gap] and (B) [eq:regular] hold at all nodes from `k₀` to `k₁`, on the positive
root. -/
def GoodOn (p : GoodPar) (m₀ : ℂ) (e b : ℝ) (g : GridNodes n) (u E : ℝ) (n₀ : ℕ)
    (H : Matrix (Site l) (Site l) ℂ) (k₀ k₁ : ℕ) (ω : GridSpace (Site l) n Ωs) : Prop :=
  ∀ j, k₀ ≤ j → j ≤ k₁ → nodePt g u n₀ j ω ∈ rootDomain' H E (1 / u) ∧
    StateGood p m₀ e b (nodeSt g u E n₀ H j ω)

variable [∀ k, MeasurableSpace (Ωs k)]

/-- The operator of an interval that starts at the node `k₀`, §25.4 [sub:common-path-4]: known at
the start, real symmetric, and of norm at most a power of the volume. -/
def StartOp (κ : ℝ) (k₀ : ℕ) (H : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ) : Prop :=
  Measurable[gridPast k₀] H ∧ ∀ ω, BaseMat (H ω) κ ((l : ℝ) ^ 2)

/-- The conclusions of Proposition 17 [pr:continuation] at a node are (A) [eq:gap] and
(B) [eq:regular] for its state. -/
theorem stateGood_leg {c : LegLow} {O : LegOut} {q Ch CD : ℝ} {k j : ℕ} {L : Leg l n Ωs}
    {ω : GridSpace (Site l) n Ωs} (h : LegGood c O q k Ch CD L ω j) :
    StateGood ⟨O, q, c.ρ₀, c.low, k, Ch⟩ L.m₀ (L.ei + CD * Real.sqrt (L.p / L.uSize))
      (O.C * (1 + L.bi + L.bs) + CD * L.dev j) (L.dat ω j) := by
  exact ⟨h.gap, h.emp, h.form, h.cells, h.moments, h.high, h.global, h.entry⟩

/-! ### Borel measurability of the tests in the data of the state -/

section Meas

variable {α : Type*} [MeasurableSpace α]

/-- A comparison of two measurable functions is a measurable condition. -/
private theorem state_meas_le {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a => f a ≤ g a :=
  measurableSet_setOfPred.1 (measurableSet_le hf hg)

/-- A family of closed inequalities on a separable space is a measurable condition. -/
private theorem state_meas_forall_le {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.SeparableSpace X] {f g : α → X → ℝ} (hfc : ∀ a, Continuous (f a))
    (hgc : ∀ a, Continuous (g a)) (hfm : ∀ x, Measurable fun a => f a x)
    (hgm : ∀ x, Measurable fun a => g a x) : Measurable fun a => ∀ x, f a x ≤ g a x := by
  obtain ⟨D, hD, hd⟩ := TopologicalSpace.exists_countable_dense X
  have e : {a | ∀ x, f a x ≤ g a x} = ⋂ x ∈ D, {a | f a x ≤ g a x} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h x _ => h x, fun h x =>
      le_on_closure h (hfc a).continuousOn (hgc a).continuousOn (hd x)⟩
  rw [← measurableSet_setOfPred, e]
  exact MeasurableSet.biInter hD fun x _ => measurableSet_le (hfm x) (hgm x)

/-- A product of measurable matrix fields is measurable. -/
private theorem state_meas_mul {M N : α → Matrix (Site l) (Site l) ℂ} (hM : Measurable M)
    (hN : Measurable N) : Measurable fun a => M a * N a :=
  Measurable.of_eval_matrix _ fun i j => by
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun k _ => hM.eval_matrix.mul hN.eval_matrix

omit [NeZero l] in
/-- A measurable matrix field applied to a measurable vector field is measurable. -/
private theorem state_meas_mulVec {κ : Type*} [Fintype κ] {M : α → Matrix (Site l) κ ℂ}
    {v : α → κ → ℂ} (hM : Measurable M) (hv : Measurable v) : Measurable fun a => M a *ᵥ v a :=
  Measurable.of_eval fun _ =>
    Finset.measurable_sum _ fun k _ => hM.eval_matrix.mul ((measurable_pi_apply k).comp hv)

omit [NeZero l] in
/-- The adjoint of a measurable matrix field is measurable. -/
private theorem state_meas_adjoint {M : α → Matrix (Site l) (Site l) ℂ} (hM : Measurable M) :
    Measurable fun a => (M a)ᴴ :=
  Measurable.of_eval_matrix _ fun i j => by
    simp only [Matrix.conjTranspose_apply]
    exact continuous_star.measurable.comp hM.eval_matrix

/-- The inverse of a measurable matrix field is measurable. -/
private theorem state_meas_inv {M : α → Matrix (Site l) (Site l) ℂ} (hM : Measurable M) :
    Measurable fun a => (M a)⁻¹ := by
  refine Measurable.of_eval_matrix _ fun i j => ?_
  have h1 : Measurable fun a => (M a).det :=
    (continuous_id.matrix_det).measurable.comp hM
  have h2 : Measurable fun a => (M a).adjugate :=
    (continuous_id.matrix_adjugate).measurable.comp hM
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  exact h1.inv.mul h2.eval_matrix

/-- The weighted norm is measurable in the weights and the vector. -/
private theorem state_meas_wNorm (p : ℝ) {c : α → Site l → ℝ} {v : α → Site l → ℂ}
    (hc : ∀ x, Measurable fun a => c a x) (hv : Measurable v) :
    Measurable fun a => wNorm p (c a) (v a) := by
  unfold wNorm
  refine (Finset.measurable_sum _ fun x _ => ?_).pow_const _
  exact ((hc x).pow_const _).mul (((measurable_pi_apply x).comp hv).norm.pow_const _)

/-- The weighted norm is continuous in the vector. -/
private theorem state_cont_wNorm {p : ℝ} (hp : 0 ≤ p) (c : Site l → ℝ) :
    Continuous fun v : Site l → ℂ => wNorm p c v := by
  unfold wNorm
  refine Continuous.rpow_const (continuous_finsetSum _ fun x _ => continuous_const.mul
    ((continuous_apply x).norm.rpow_const fun _ => Or.inr hp))
    fun _ => Or.inr (one_div_nonneg.2 hp)

/-- A bound of the operator norm of a measurable matrix field is a measurable condition. -/
private theorem state_meas_opNorm {M : α → Matrix (Site l) (Site l) ℂ} (hM : Measurable M)
    (t : ℝ) : Measurable fun a => OpNormLe (M a) t := by
  unfold OpNormLe
  refine state_meas_forall_le (fun a => ?_) (fun _ => by fun_prop) (fun x => ?_)
    fun _ => measurable_const
  · exact continuous_finsetSum _ fun i _ =>
      (((continuous_apply i).comp (continuous_const.matrix_mulVec continuous_id)).norm).pow 2
  · exact Finset.measurable_sum _ fun i _ =>
      (((measurable_pi_apply i).comp (state_meas_mulVec hM measurable_const)).norm).pow_const 2

/-- The partitions of the torus form a countable set. -/
private theorem state_grid_countable : Countable (CellGrid l) := by
  refine Function.Injective.countable (f := fun G : CellGrid l =>
    (⟨(G.k₁, G.k₂), (G.cx, G.cy)⟩ : Σ p : ℕ × ℕ, (ZMod l → Fin p.1) × (ZMod l → Fin p.2)))
    fun G G' h => ?_
  obtain ⟨k₁, k₂, cx, cy⟩ := G
  obtain ⟨k₁', k₂', cx', cy'⟩ := G'
  simp only [Sigma.mk.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, rfl⟩, h⟩ := h
  simp only [heq_eq_eq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

/-- Comparability of the arcs with a measurable length is a measurable condition. -/
private theorem state_meas_arc {k : ℕ} (cz : ZMod l → Fin k) (κm κp : ℝ) {ℓ : α → ℝ}
    (hℓ : Measurable ℓ) : Measurable fun a => ArcComparable cz κm κp (ℓ a) := by
  unfold ArcComparable
  refine Measurable.forall fun i => Measurable.exists fun b => Measurable.exists fun len => ?_
  exact measurable_const.and (measurable_const.and (measurable_const.and
    (((state_meas_le (hℓ.const_mul κm) measurable_const).or measurable_const).and
      (state_meas_le measurable_const (hℓ.const_mul κp)))))

/-- A condition on every partition comparable to a measurable length is measurable. -/
private theorem state_meas_grids (κm κp : ℝ) {ℓ : α → ℝ} (hℓ : Measurable ℓ)
    {P : CellGrid l → α → Prop} (hP : ∀ G, Measurable (P G)) :
    Measurable fun a => ∀ G : CellGrid l, G.Comparable κm κp (ℓ a) → P G a := by
  have := state_grid_countable (l := l)
  exact Measurable.forall fun G =>
    ((state_meas_arc G.cx κm κp hℓ).and (state_meas_arc G.cy κm κp hℓ)).imp (hP G)

/-- The cell masses of measurable weights are measurable. -/
private theorem state_meas_cellMass (G : CellGrid l) {c : α → Site l → ℝ}
    (hc : ∀ x, Measurable fun a => c a x) (I : Fin G.k₁ × Fin G.k₂) :
    Measurable fun a => G.cellMass (c a) I := by
  unfold CellGrid.cellMass
  refine Finset.measurable_sum _ fun x _ => ?_
  split_ifs
  exacts [hc x, measurable_const]

/-- The cell form of measurable weights is measurable. -/
private theorem state_meas_form (G : CellGrid l) {c : α → Site l → ℝ}
    (hc : ∀ x, Measurable fun a => c a x) (f : Site l → ℝ) :
    Measurable fun a => G.form (c a) f := by
  have h1 : ∀ I, Measurable fun a => G.cellMean (c a) f I := fun I => by
    unfold CellGrid.cellMean
    refine (Finset.measurable_sum _ fun x _ => ?_).div (state_meas_cellMass G hc I)
    split_ifs
    exacts [(hc x).mul_const _, measurable_const]
  unfold CellGrid.form
  refine (Finset.measurable_sum _ fun x _ => ?_).add
    (Finset.measurable_sum _ fun I _ => Finset.measurable_sum _ fun J _ => ?_)
  · exact (hc x).mul ((measurable_const.sub (h1 _)).pow_const 2)
  · split_ifs
    exacts [((h1 I).sub (h1 J)).pow_const 2, measurable_const]

/-- The cell form is continuous in the field. -/
private theorem state_cont_form (G : CellGrid l) (c : Site l → ℝ) :
    Continuous fun f : Site l → ℝ => G.form c f := by
  have h1 : ∀ I, Continuous fun f : Site l → ℝ => G.cellMean c f I := fun I => by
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

variable {d : α → RespData l}

/-- The imaginary part of the field of a measurable state is measurable. -/
private theorem state_meas_y (hν : Measurable fun a => (d a).ν) (x : Site l) :
    Measurable fun a => (d a).y x :=
  Complex.measurable_im.comp ((measurable_pi_apply x).comp hν)

/-- The width per mass scale of a measurable state is measurable. -/
private theorem state_meas_h (hm : Measurable fun a => (d a).m)
    (hβ : Measurable fun a => (d a).β) : Measurable fun a => (d a).h :=
  hβ.div hm

/-- The masses of a measurable state are measurable. -/
private theorem state_meas_mass (hm : Measurable fun a => (d a).m)
    (hβ : Measurable fun a => (d a).β) (hν : Measurable fun a => (d a).ν) (x : Site l) :
    Measurable fun a => (d a).mass x :=
  (state_meas_h hm hβ).mul ((state_meas_y hν x).pow_const 2)

/-- The matrix `C` of a measurable state is measurable. -/
private theorem state_meas_C (hβ : Measurable fun a => (d a).β)
    (hG : Measurable fun a => (d a).G) (hν : Measurable fun a => (d a).ν) :
    Measurable fun a => (d a).C :=
  Measurable.of_eval_matrix _ fun x z => by
    simp only [RespData.C, Matrix.of_apply]
    exact (((Complex.measurable_ofReal.comp hβ).mul (Complex.measurable_ofReal.comp
      (state_meas_y hν x).sqrt)).mul hG.eval_matrix).mul
      (Complex.measurable_ofReal.comp (state_meas_y hν z).sqrt)

/-- The moments of a measurable state are measurable. -/
private theorem state_meas_J (hm : Measurable fun a => (d a).m)
    (hβ : Measurable fun a => (d a).β) (hG : Measurable fun a => (d a).G)
    (hν : Measurable fun a => (d a).ν) (k : ℕ) : Measurable fun a => (d a).J k := by
  unfold RespData.J RespData.rho RespData.D
  refine Measurable.iSup fun x => Finset.measurable_sum _ fun z _ => ?_
  refine ((state_meas_mass hm hβ hν z).mul
    ((measurable_const.mul (state_meas_h hm hβ).sqrt).pow_const _)).mul ?_
  refine (((state_meas_C hβ hG hν).eval_matrix.norm.pow_const 2).div ?_).pow_const 2
  exact (hm.mul (state_meas_mass hm hβ hν x)).mul (state_meas_mass hm hβ hν z)

/-- The empirical error bound (A) [eq:gap] is a measurable condition. -/
private theorem state_meas_emp (hm : Measurable fun a => (d a).m)
    (hβ : Measurable fun a => (d a).β) (hν : Measurable fun a => (d a).ν) (m₀ : ℂ) (ρ₀ e : ℝ) :
    Measurable fun a => EmpErr (d a) m₀ ρ₀ e := by
  unfold EmpErr ellOf
  refine Measurable.forall fun x₀ => Measurable.forall fun y₀ => Measurable.forall fun R => ?_
  refine (state_meas_le (measurable_const.mul
    (measurable_const.div (state_meas_h hm hβ).sqrt)) measurable_const).imp
    (state_meas_le (Finset.measurable_sum _ fun x _ => ?_).sqrt measurable_const)
  exact (((measurable_pi_apply x).comp hν).sub_const m₀).norm.pow_const 2

/-- The form comparison on a partition is a measurable condition. -/
private theorem state_meas_formBounds (hm : Measurable fun a => (d a).m)
    (hβ : Measurable fun a => (d a).β) (hG : Measurable fun a => (d a).G)
    (hν : Measurable fun a => (d a).ν) (Gr : CellGrid l) (b B : ℝ) :
    Measurable fun a => FormBounds (d a) Gr b B := by
  have hc := state_meas_mass hm hβ hν
  have hlm : ∀ f : Site l → ℝ, Measurable fun a => lapForm (d a) f := fun f => by
    unfold lapForm dotProduct mulVec dotProduct RespData.Lap
    refine Finset.measurable_sum _ fun x _ => measurable_const.mul
      (Finset.measurable_sum _ fun z _ => Measurable.mul_const ?_ _)
    simp only [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.of_apply, RespData.T0]
    refine Measurable.sub ?_ (((state_meas_C hβ hG hν).eval_matrix.norm.pow_const 2).div hm)
    split_ifs
    exacts [hc x, measurable_const]
  have hlc : ∀ a, Continuous fun f : Site l → ℝ => lapForm (d a) f := fun a =>
    continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  unfold FormBounds
  simp only [forall_and]
  refine (state_meas_forall_le (fun a => ?_) hlc (fun f => ?_) hlm).and
    (state_meas_forall_le hlc (fun a => ?_) hlm fun f => ?_)
  · exact continuous_const.mul (state_cont_form Gr _)
  · exact measurable_const.mul (state_meas_form Gr hc f)
  · exact continuous_const.mul (state_cont_form Gr _)
  · exact measurable_const.mul (state_meas_form Gr hc f)

/-- The weighted cell bounds of one orientation are a measurable condition. -/
private theorem state_meas_weighted (hm : Measurable fun a => (d a).m)
    (hβ : Measurable fun a => (d a).β) (hν : Measurable fun a => (d a).ν)
    {S : α → Matrix (Site l) (Site l) ℂ} (hS : Measurable S) (k : ℕ) (U : Finset (Site l))
    (C : ℝ) : Measurable fun a => ∀ v : Site l → ℂ,
      wNorm 4 (d a).mass (fun y => ((1 + Probe.rhoSet (d a) U y) ^ k : ℝ) *
        (S a *ᵥ Probe.restrictTo U v) y) ≤
        C * wNorm (4 / 3) (d a).mass (Probe.restrictTo U v) := by
  have hc := state_meas_mass hm hβ hν
  have hrho : ∀ y, Measurable fun a => Probe.rhoSet (d a) U y := fun y => by
    have h1 : ∀ z, Measurable fun a => (d a).rho y z := fun z =>
      measurable_const.mul (state_meas_h hm hβ).sqrt
    unfold Probe.rhoSet
    by_cases h : U.Nonempty
    · simp only [dite_eq_left h]
      refine measurable_of_Ici fun t => ?_
      have e : (fun a => U.inf' h ((d a).rho y)) ⁻¹' Set.Ici t =
          ⋂ z ∈ U, {a | t ≤ (d a).rho y z} := by
        ext a
        simp [Finset.le_inf'_iff]
      rw [e]
      exact U.measurableSet_biInter fun z _ => measurableSet_le measurable_const (h1 z)
    · simp only [dite_eq_right h]
      exact measurable_const
  have hr : Continuous fun v : Site l → ℂ => Probe.restrictTo U v :=
    continuous_pi fun x => by
      unfold Probe.restrictTo
      split_ifs
      exacts [continuous_apply x, continuous_const]
  refine state_meas_forall_le (fun a => ?_) (fun a => ?_) (fun v => ?_) fun v => ?_
  · refine (state_cont_wNorm (by norm_num) _).comp (continuous_pi fun y => ?_)
    exact continuous_const.mul ((continuous_apply y).comp (continuous_const.matrix_mulVec hr))
  · exact continuous_const.mul ((state_cont_wNorm (by norm_num) _).comp hr)
  · refine state_meas_wNorm 4 hc (Measurable.of_eval fun y => ?_)
    exact (Complex.measurable_ofReal.comp (((hrho y).const_add 1).pow_const k)).mul
      ((measurable_pi_apply y).comp (state_meas_mulVec hS measurable_const))
  · exact measurable_const.mul (state_meas_wNorm _ hc measurable_const)

/-- The high bounds of (B) [eq:regular] on a partition are a measurable condition. -/
private theorem state_meas_high (hm : Measurable fun a => (d a).m)
    (hβ : Measurable fun a => (d a).β) (hG : Measurable fun a => (d a).G)
    (hν : Measurable fun a => (d a).ν) (Gr : CellGrid l) (k : ℕ) (C : ℝ) :
    Measurable fun a => EntranceHigh (d a) k C Gr := by
  have hC := state_meas_C hβ hG hν
  unfold EntranceHigh CellWeighted
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
  refine (state_meas_le (state_meas_J hm hβ hG hν _) measurable_const).and
    ((Measurable.forall fun I => ?_).and (Measurable.forall fun I => ?_))
  · exact state_meas_weighted hm hβ hν hC k _ C
  · exact state_meas_weighted hm hβ hν (state_meas_adjoint hC) k _ C

/-- The global norm bound of (B) [eq:regular] is a measurable condition. -/
private theorem state_meas_global (hm : Measurable fun a => (d a).m)
    (hβ : Measurable fun a => (d a).β) (hG : Measurable fun a => (d a).G)
    (hν : Measurable fun a => (d a).ν) (C : ℝ) : Measurable fun a => GlobalNorm (d a) C := by
  have hC := state_meas_C hβ hG hν
  have hc := state_meas_mass hm hβ hν
  have h1 : ∀ S : α → Matrix (Site l) (Site l) ℂ, Measurable S → Measurable fun a =>
      ∀ v : Site l → ℂ, wNorm 4 (d a).mass (S a *ᵥ v) ≤ C * wNorm (4 / 3) (d a).mass v := by
    intro S hS
    refine state_meas_forall_le (fun a => ?_) (fun a => ?_) (fun v => ?_) fun v => ?_
    · exact (state_cont_wNorm (by norm_num) _).comp
        (continuous_const.matrix_mulVec continuous_id)
    · exact continuous_const.mul (state_cont_wNorm (by norm_num) _)
    · exact state_meas_wNorm 4 hc (state_meas_mulVec hS measurable_const)
    · exact measurable_const.mul (state_meas_wNorm _ hc measurable_const)
  unfold GlobalNorm
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
  exact (h1 _ hC).and (h1 _ (state_meas_adjoint hC))

/-- (A) [eq:gap] and (B) [eq:regular] form a measurable condition on the data of a state. -/
private theorem state_meas_good (hm : Measurable fun a => (d a).m)
    (hβ : Measurable fun a => (d a).β) (hG : Measurable fun a => (d a).G)
    (hν : Measurable fun a => (d a).ν) (p : GoodPar) (m₀ : ℂ) (e b : ℝ) :
    MeasurableSet {a | StateGood p m₀ e b (d a)} := by
  have e1 : {a | StateGood p m₀ e b (d a)} =
      {a | OpNormLe (analyticQ (d a).G (d a).β) p.q ∧ EmpErr (d a) m₀ p.ρ₀ e ∧
        (∀ G : CellGrid l, G.Comparable (1 / 4) 4 (ellOf (d a)) →
          FormBounds (d a) G p.O.bf p.O.Bf) ∧
        (∀ G : CellGrid l, G.Comparable (1 / 4) 4 (ellOf (d a)) → ∀ I,
          p.O.mlo ≤ G.cellMass (d a).mass I ∧ G.cellMass (d a).mass I ≤ p.O.mhi) ∧
        (∀ j ∈ p.low, (d a).J j ≤ p.O.K j) ∧
        (∀ G : CellGrid l, G.Comparable (1 / 4) 4 (ellOf (d a)) →
          EntranceHigh (d a) p.k p.Ch G) ∧
        GlobalNorm (d a) p.Ch ∧
        ∀ x z, Real.log (2 + (‖(d a).G x z‖ + 1 / (d a).y x)) ≤ b} := by
    ext a
    exact ⟨fun h => ⟨h.gap, h.emp, h.form, h.cells, h.moments, h.high, h.global, h.cap⟩,
      fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩
  have hℓ : Measurable fun a => ellOf (d a) := by
    unfold ellOf
    exact measurable_const.div (state_meas_h hm hβ).sqrt
  have hQ : Measurable fun a => analyticQ (d a).G (d a).β :=
    Measurable.of_eval_matrix _ fun x z => by
      simp only [analyticQ, Matrix.of_apply]
      exact (Complex.measurable_ofReal.comp hβ).mul (hG.eval_matrix.pow_const 2)
  have hc := state_meas_mass hm hβ hν
  rw [e1, measurableSet_setOfPred]
  refine (state_meas_opNorm hQ _).and ((state_meas_emp hm hβ hν _ _ _).and
    ((state_meas_grids _ _ hℓ fun Gr => state_meas_formBounds hm hβ hG hν Gr _ _).and
    ((state_meas_grids _ _ hℓ fun Gr => Measurable.forall fun I =>
      (state_meas_le measurable_const (state_meas_cellMass Gr hc I)).and
        (state_meas_le (state_meas_cellMass Gr hc I) measurable_const)).and
    ((Measurable.forall fun j => measurable_const.imp
      (state_meas_le (state_meas_J hm hβ hG hν j) measurable_const)).and
    ((state_meas_grids _ _ hℓ fun Gr => state_meas_high hm hβ hG hν Gr _ _).and
    ((state_meas_global hm hβ hG hν _).and
      (Measurable.forall fun x => Measurable.forall fun z => state_meas_le
        (Real.measurable_log.comp (measurable_const.add (hG.eval_matrix.norm.add
          (measurable_const.div (state_meas_y hν x))))) measurable_const)))))))

/-- (A) [eq:gap] and (B) [eq:regular] form a measurable condition on the data of a state. -/
theorem stateDat_good (hm : Measurable fun a => (d a).m)
    (hβ : Measurable fun a => (d a).β) (hG : Measurable fun a => (d a).G)
    (hν : Measurable fun a => (d a).ν) (p : GoodPar) (m₀ : ℂ) (e b : ℝ) :
    MeasurableSet {a | StateGood p m₀ e b (d a)} :=
  state_meas_good hm hβ hG hν p m₀ e b

/-- The source bounds of (24.6) [eq:G62] at one site are a measurable condition. -/
private theorem state_meas_source (hm : Measurable fun a => (d a).m)
    (hβ : Measurable fun a => (d a).β) (hG : Measurable fun a => (d a).G)
    (hν : Measurable fun a => (d a).ν) (ϖ : ℝ) (m : ℕ) (S : ℕ → ℝ) {N : ℕ}
    {W : α → Matrix (Site l) (Fin N) ℝ} (hW : Measurable W) (x : Site l) :
    MeasurableSet {a | SourceFirst (d a) ϖ m S (W a) x} := by
  classical
  have hℓ : Measurable fun a => ellOf (d a) := by
    unfold ellOf
    exact measurable_const.div (state_meas_h hm hβ).sqrt
  have hc := state_meas_mass hm hβ hν
  have hR : Measurable fun a => Return.Rmat (d a) :=
    Measurable.of_eval_matrix _ fun y z => by
      simp only [Return.Rmat, Matrix.diagonal_apply]
      split_ifs
      exacts [Complex.measurable_ofReal.comp (hβ.mul (state_meas_y hν y)).sqrt, measurable_const]
  have hder : ∀ (i : Fin 4) (j : ℕ) (A : α → Matrix (Site l) (Site l) ℂ), Measurable A →
      Measurable fun a => Return.derIter (Return.chord (ellOf (d a)) i) j (A a) := by
    intro i j A hA
    have hw : Measurable fun a => Return.diagR (Return.chord (l := l) (ellOf (d a)) i) :=
      Measurable.of_eval_matrix _ fun y z => by
        simp only [Return.diagR, Matrix.diagonal_apply]
        split_ifs
        · refine Complex.measurable_ofReal.comp ?_
          unfold Return.chord
          exact (measurable_const.div (measurable_const.mul hℓ)).mul_const _
        · exact measurable_const
    induction j with
    | zero => exact hA
    | succ j ih =>
      simp only [Return.derIter, Function.iterate_succ_apply'] at ih ⊢
      exact Measurable.of_eval_matrix _ fun x z =>
        (state_meas_mul hw ih).eval_matrix.sub (state_meas_mul ih hw).eval_matrix
  have hWc : Measurable fun a => toC (W a) :=
    Measurable.of_eval_matrix _ fun y z => by
      simp only [toC, Matrix.map_apply]
      exact Complex.measurable_ofReal.comp hW.eval_matrix
  -- the source and the right side of the form, in the data and in the coefficients
  have hξm : ∀ (z : Fin N → ℂ) (b : ℂ), Measurable fun a => srcVec (W a) x z b := fun z b =>
    (state_meas_mulVec hWc measurable_const).add measurable_const
  have hξc : ∀ a, Continuous fun v : (Fin N → ℂ) × ℂ => srcVec (W a) x v.1 v.2 := fun a =>
    (continuous_const.matrix_mulVec continuous_fst).add
      ((continuous_single x).comp continuous_snd)
  have hF : ∀ (a : α), Continuous fun v : (Fin N → ℂ) × ℂ =>
      (star (srcVec (W a) x v.1 v.2) ⬝ᵥ ((d a).G *ᵥ srcVec (W a) x v.1 v.2)).im +
        ϖ * ((∑ y, ‖(toC (W a) *ᵥ v.1) y‖) + ‖v.2‖) ^ 2 := fun a => by
    refine (Complex.continuous_im.comp ((continuous_star.comp (hξc a)).dotProduct
      (continuous_const.matrix_mulVec (hξc a)))).add (continuous_const.mul
      (((continuous_finsetSum _ fun y _ => ?_).add continuous_snd.norm).pow 2))
    exact ((continuous_apply y).comp (continuous_const.matrix_mulVec continuous_fst)).norm
  have hFm : ∀ (z : Fin N → ℂ) (b : ℂ), Measurable fun a =>
      (star (srcVec (W a) x z b) ⬝ᵥ ((d a).G *ᵥ srcVec (W a) x z b)).im +
        ϖ * ((∑ y, ‖(toC (W a) *ᵥ z) y‖) + ‖b‖) ^ 2 := fun z b => by
    refine (Complex.measurable_im.comp (Finset.measurable_sum _ fun y _ => ?_)).add
      (measurable_const.mul (((Finset.measurable_sum _ fun y _ => ?_).add_const _).pow_const 2))
    · exact (continuous_star.measurable.comp ((measurable_pi_apply y).comp (hξm z b))).mul
        ((measurable_pi_apply y).comp (state_meas_mulVec hG (hξm z b)))
    · exact ((measurable_pi_apply y).comp (state_meas_mulVec hWc measurable_const)).norm
  -- the bound of the norms for one orientation
  have h1 : ∀ A : α → Matrix (Site l) (Site l) ℂ, Measurable A → Measurable fun a =>
      ∀ (i : Fin 4) (j : ℕ), j ≤ m → ∀ v : (Fin N → ℂ) × ℂ,
        Real.sqrt (Return.l2sq ((Return.Rmat (d a) *
            Return.derIter (Return.chord (ellOf (d a)) i) j (A a)) *ᵥ
              srcVec (W a) x v.1 v.2)) +
          wNorm 4 (d a).mass ((Return.Rmat (d a) *
            Return.derIter (Return.chord (ellOf (d a)) i) j (A a)) *ᵥ
              srcVec (W a) x v.1 v.2) ≤
          S j * Real.sqrt ((star (srcVec (W a) x v.1 v.2) ⬝ᵥ
              ((d a).G *ᵥ srcVec (W a) x v.1 v.2)).im +
            ϖ * ((∑ y, ‖(toC (W a) *ᵥ v.1) y‖) + ‖v.2‖) ^ 2) := by
    intro A hA
    refine Measurable.forall fun i => Measurable.forall fun j => measurable_const.imp ?_
    have hM := state_meas_mul hR (hder i j A hA)
    refine state_meas_forall_le (fun a => ?_) (fun a => ?_) (fun v => ?_) fun v => ?_
    · have h2 : Continuous fun v : (Fin N → ℂ) × ℂ => (Return.Rmat (d a) *
          Return.derIter (Return.chord (ellOf (d a)) i) j (A a)) *ᵥ srcVec (W a) x v.1 v.2 :=
        continuous_const.matrix_mulVec (hξc a)
      refine Continuous.add ?_ ((state_cont_wNorm (by norm_num) _).comp h2)
      exact (continuous_finsetSum _ fun y _ => ((continuous_apply y).comp h2).norm.pow 2).sqrt
    · exact continuous_const.mul (hF a).sqrt
    · have h2 := state_meas_mulVec hM (hξm v.1 v.2)
      refine Measurable.add ?_ (state_meas_wNorm 4 hc h2)
      exact (Finset.measurable_sum _ fun y _ =>
        ((measurable_pi_apply y).comp h2).norm.pow_const 2).sqrt
    · exact measurable_const.mul (hFm v.1 v.2).sqrt
  -- the bound of the commutators of the resolvent
  have h3 : Measurable fun a => ∀ (i : Fin 4) (j : ℕ), 1 ≤ j → j ≤ m →
      ∀ v : ((Fin N → ℂ) × ℂ) × ((Fin N → ℂ) × ℂ),
        ‖star (srcVec (W a) x v.2.1 v.2.2) ⬝ᵥ
            (Return.derIter (Return.chord (ellOf (d a)) i) j (d a).G *ᵥ
              srcVec (W a) x v.1.1 v.1.2)‖ ≤
          S j * Real.sqrt ((star (srcVec (W a) x v.1.1 v.1.2) ⬝ᵥ
                ((d a).G *ᵥ srcVec (W a) x v.1.1 v.1.2)).im +
              ϖ * ((∑ y, ‖(toC (W a) *ᵥ v.1.1) y‖) + ‖v.1.2‖) ^ 2) *
            Real.sqrt ((star (srcVec (W a) x v.2.1 v.2.2) ⬝ᵥ
                ((d a).G *ᵥ srcVec (W a) x v.2.1 v.2.2)).im +
              ϖ * ((∑ y, ‖(toC (W a) *ᵥ v.2.1) y‖) + ‖v.2.2‖) ^ 2) := by
    refine Measurable.forall fun i => Measurable.forall fun j => measurable_const.imp
      (measurable_const.imp ?_)
    refine state_meas_forall_le (fun a => ?_) (fun a => ?_) (fun v => ?_) fun v => ?_
    · refine ((continuous_star.comp ((hξc a).comp continuous_snd)).dotProduct
        (continuous_const.matrix_mulVec ((hξc a).comp continuous_fst))).norm
    · exact (continuous_const.mul ((hF a).comp continuous_fst).sqrt).mul
        ((hF a).comp continuous_snd).sqrt
    · have h4 := state_meas_mulVec (hder i j _ hG) (hξm v.1.1 v.1.2)
      refine (Finset.measurable_sum _ fun y _ => ?_).norm
      exact (continuous_star.measurable.comp
        ((measurable_pi_apply y).comp (hξm v.2.1 v.2.2))).mul ((measurable_pi_apply y).comp h4)
    · exact (measurable_const.mul (hFm v.1.1 v.1.2).sqrt).mul (hFm v.2.1 v.2.2).sqrt
  have e : {a | SourceFirst (d a) ϖ m S (W a) x} =
      {a | (∀ (i : Fin 4) (j : ℕ), j ≤ m → ∀ v : (Fin N → ℂ) × ℂ,
        Real.sqrt (Return.l2sq ((Return.Rmat (d a) *
            Return.derIter (Return.chord (ellOf (d a)) i) j (d a).G) *ᵥ
              srcVec (W a) x v.1 v.2)) +
          wNorm 4 (d a).mass ((Return.Rmat (d a) *
            Return.derIter (Return.chord (ellOf (d a)) i) j (d a).G) *ᵥ
              srcVec (W a) x v.1 v.2) ≤
          S j * Real.sqrt ((star (srcVec (W a) x v.1 v.2) ⬝ᵥ
              ((d a).G *ᵥ srcVec (W a) x v.1 v.2)).im +
            ϖ * ((∑ y, ‖(toC (W a) *ᵥ v.1) y‖) + ‖v.2‖) ^ 2)) ∧
        (∀ (i : Fin 4) (j : ℕ), j ≤ m → ∀ v : (Fin N → ℂ) × ℂ,
        Real.sqrt (Return.l2sq ((Return.Rmat (d a) *
            Return.derIter (Return.chord (ellOf (d a)) i) j (d a).Gᴴ) *ᵥ
              srcVec (W a) x v.1 v.2)) +
          wNorm 4 (d a).mass ((Return.Rmat (d a) *
            Return.derIter (Return.chord (ellOf (d a)) i) j (d a).Gᴴ) *ᵥ
              srcVec (W a) x v.1 v.2) ≤
          S j * Real.sqrt ((star (srcVec (W a) x v.1 v.2) ⬝ᵥ
              ((d a).G *ᵥ srcVec (W a) x v.1 v.2)).im +
            ϖ * ((∑ y, ‖(toC (W a) *ᵥ v.1) y‖) + ‖v.2‖) ^ 2)) ∧
        ∀ (i : Fin 4) (j : ℕ), 1 ≤ j → j ≤ m →
          ∀ v : ((Fin N → ℂ) × ℂ) × ((Fin N → ℂ) × ℂ),
            ‖star (srcVec (W a) x v.2.1 v.2.2) ⬝ᵥ
                (Return.derIter (Return.chord (ellOf (d a)) i) j (d a).G *ᵥ
                  srcVec (W a) x v.1.1 v.1.2)‖ ≤
              S j * Real.sqrt ((star (srcVec (W a) x v.1.1 v.1.2) ⬝ᵥ
                    ((d a).G *ᵥ srcVec (W a) x v.1.1 v.1.2)).im +
                  ϖ * ((∑ y, ‖(toC (W a) *ᵥ v.1.1) y‖) + ‖v.1.2‖) ^ 2) *
                Real.sqrt ((star (srcVec (W a) x v.2.1 v.2.2) ⬝ᵥ
                    ((d a).G *ᵥ srcVec (W a) x v.2.1 v.2.2)).im +
                  ϖ * ((∑ y, ‖(toC (W a) *ᵥ v.2.1) y‖) + ‖v.2.2‖) ^ 2)} := by
    ext a
    constructor
    · intro h
      exact ⟨fun i j hj v => (h i v.1 v.2).1 j hj _ (Or.inl rfl),
        fun i j hj v => (h i v.1 v.2).1 j hj _ (Or.inr rfl),
        fun i j h1j hj v => (h i v.1.1 v.1.2).2 j h1j hj v.2.1 v.2.2⟩
    · rintro ⟨g1, g2, g3⟩ i z b
      refine ⟨fun j hj A hA => ?_, fun j h1j hj z' b' => g3 i j h1j hj ((z, b), (z', b'))⟩
      rcases hA with rfl | rfl
      exacts [g1 i j hj (z, b), g2 i j hj (z, b)]
  rw [e, measurableSet_setOfPred]
  exact (h1 _ hG).and ((h1 _ (state_meas_adjoint hG)).and h3)

/-- The success tests of §25.5 [sub:common-path-5] are a measurable condition on the resolvent of
the state and the change. -/
private theorem state_meas_success (hG : Measurable fun a => (d a).G)
    {Δ : α → Matrix (Site l) (Site l) ℂ} (hΔ : Measurable Δ) (F : Finset (Site l))
    (τ t X : ℝ) : MeasurableSet {a | Success (d a) (Δ a) F τ t X} := by
  have hsum : Measurable fun a => (d a).G⁻¹ + Δ a :=
    Measurable.of_eval_matrix _ fun x z =>
      (state_meas_inv hG).eval_matrix.add hΔ.eval_matrix
  have hgB : Measurable fun a => Return.gB (d a) (Δ a) := state_meas_inv hsum
  rw [measurableSet_setOfPred]
  unfold Success
  refine Measurable.forall fun x => measurable_const.imp
    ((state_meas_le measurable_const (Complex.measurable_im.comp hgB.eval_matrix)).and
      (Measurable.forall fun z => measurable_const.imp ?_))
  exact state_meas_le hgB.eval_matrix.norm measurable_const

/-- The success tests of §25.5 [sub:common-path-5] are a measurable condition on the resolvent of
the state and the change. -/
theorem stateDat_success (hG : Measurable fun a => (d a).G)
    {Δ : α → Matrix (Site l) (Site l) ℂ} (hΔ : Measurable Δ) (F : Finset (Site l))
    (τ t X : ℝ) : MeasurableSet {a | Success (d a) (Δ a) F τ t X} :=
  state_meas_success hG hΔ F τ t X

/-- The data of the state of a measurable real symmetric matrix field at a measurable point are
measurable, and so is the set where the point has a gapped positive root. -/
private theorem state_meas_data {E γ : ℝ} (hγ : 0 < γ) {H : α → Matrix (Site l) (Site l) ℂ}
    (hH : Measurable H) (hr : ∀ a, RealSym (H a)) {pt : α → (Site l → ℝ) × ℝ}
    (hpt : Measurable pt) :
    MeasurableSet {a | pt a ∈ rootDomain' (H a) E γ} ∧
      Measurable (fun a => (stateData' (H a) E γ (pt a)).m) ∧
      Measurable (fun a => (stateData' (H a) E γ (pt a)).β) ∧
      Measurable (fun a => (stateData' (H a) E γ (pt a)).G) ∧
      Measurable (fun a => (stateData' (H a) E γ (pt a)).ν) := by
  have hΦ : Measurable fun a =>
      ((⟨H a, hr a⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}), pt a) :=
    (hH.subtype_mk).prodMk hpt
  -- compose before stating the type, so that the root field is not unfolded
  have h1 := rootField_smooth' (l := l) E γ hγ
  have hν' := h1.2.1.comp hΦ
  have hν : Measurable fun a => rootField' (H a) E γ (pt a) := hν'
  have hG' := h1.2.2.comp hΦ
  have hG : Measurable fun a => stateG' (H a) E γ (pt a) := hG'
  have e : {a | pt a ∈ rootDomain' (H a) E γ} =
      {a | ∀ x, 0 < (rootField' (H a) E γ (pt a) x).im} := by
    ext a
    constructor
    · rintro ⟨ν, q, h⟩ x
      rw [(rootField_eq' (hr a) h hγ).2]
      exact h.1.2.2 x
    · intro h
      by_contra h0
      have h2 := h 0
      have h3 : rootField' (H a) E γ (pt a) = 0 := by
        unfold rootField'
        exact dite_eq_right h0
      rw [h3] at h2
      simp at h2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [e, measurableSet_setOfPred]
    exact Measurable.forall fun x => measurableSet_setOfPred.1 (measurableSet_lt measurable_const
      (Complex.measurable_im.comp ((measurable_pi_apply x).comp hν)))
  · simp only [stateData']
    exact measurable_const
  · simp only [stateData', remVar]
    exact measurable_const.mul (Real.measurable_exp.comp (measurable_snd.comp hpt).neg)
  · simp only [stateData']
    exact hG
  · simp only [stateData']
    exact hν

/-- The data of the state of a measurable real symmetric matrix field at a measurable point are
measurable, and so is the set where the point has a gapped positive root. -/
theorem stateDat_meas {E γ : ℝ} (hγ : 0 < γ) {H : α → Matrix (Site l) (Site l) ℂ}
    (hH : Measurable H) (hr : ∀ a, RealSym (H a)) {pt : α → (Site l → ℝ) × ℝ}
    (hpt : Measurable pt) :
    MeasurableSet {a | pt a ∈ rootDomain' (H a) E γ} ∧
      Measurable (fun a => (stateData' (H a) E γ (pt a)).m) ∧
      Measurable (fun a => (stateData' (H a) E γ (pt a)).β) ∧
      Measurable (fun a => (stateData' (H a) E γ (pt a)).G) ∧
      Measurable (fun a => (stateData' (H a) E γ (pt a)).ν) :=
  state_meas_data hγ hH hr hpt

end Meas

/-- The data of the state at the node `k`, for an operator known at an earlier node, are measurable
for the past of `k`, and so is the set where the node has a gapped positive root. -/
private theorem state_meas_node (g : GridNodes n) {u : ℝ} (hu : 0 < u) (E : ℝ) {n₀ k₀ k : ℕ}
    (hn : n₀ ≤ k) (hk : k₀ ≤ k)
    {H : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ}
    (hH : Measurable[gridPast k₀] H) (hr : ∀ ω, RealSym (H ω)) :
    MeasurableSet[gridPast k] {ω | nodePt g u n₀ k ω ∈ rootDomain' (H ω) E (1 / u)} ∧
      Measurable[gridPast k] (fun ω => (nodeSt g u E n₀ (H ω) k ω).m) ∧
      Measurable[gridPast k] (fun ω => (nodeSt g u E n₀ (H ω) k ω).β) ∧
      Measurable[gridPast k] (fun ω => (nodeSt g u E n₀ (H ω) k ω).G) ∧
      Measurable[gridPast k] (fun ω => (nodeSt g u E n₀ (H ω) k ω).ν) := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k
  have hH' : Measurable H := hH.mono (gridPast_mono hk) le_rfl
  have hpt : Measurable fun ω : GridSpace (Site l) n Ωs => nodePt g u n₀ k ω := by
    refine Measurable.prodMk (Measurable.of_eval fun x => ?_) measurable_const
    exact ((measurable_pi_apply x).comp (Stage.stp_gridX_measurable g (1 / u) (le_refl k))).sub
      ((measurable_pi_apply x).comp (Stage.stp_gridX_measurable g (1 / u) hn))
  exact state_meas_data (one_div_pos.2 hu) hH' hr hpt

/-- The data of the state at a node of the path are known in the past of the node, §25.4
[sub:common-path-4]. -/
theorem stateDat_node (g : GridNodes n) {u : ℝ} (hu : 0 < u) (E : ℝ) {n₀ k₀ k : ℕ}
    (hn : n₀ ≤ k) (hk : k₀ ≤ k)
    {H : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ}
    (hH : Measurable[gridPast k₀] H) (hr : ∀ ω, RealSym (H ω)) :
    MeasurableSet[gridPast k] {ω | nodePt g u n₀ k ω ∈ rootDomain' (H ω) E (1 / u)} ∧
      Measurable[gridPast k] (fun ω => (nodeSt g u E n₀ (H ω) k ω).m) ∧
      Measurable[gridPast k] (fun ω => (nodeSt g u E n₀ (H ω) k ω).β) ∧
      Measurable[gridPast k] (fun ω => (nodeSt g u E n₀ (H ω) k ω).G) ∧
      Measurable[gridPast k] (fun ω => (nodeSt g u E n₀ (H ω) k ω).ν) :=
  state_meas_node g hu E hn hk hH hr

/-- The tests (A) [eq:gap] and (B) [eq:regular] at the node `k`, for an operator known at an earlier
node, are an event of the past of `k`, §25.7 [sub:common-path-7]. -/
theorem stateGood_meas (g : GridNodes n) {u : ℝ} (hu : 0 < u) (E e b : ℝ) (p : GoodPar)
    (m₀ : ℂ) {n₀ k₀ k : ℕ} (hn : n₀ ≤ k) (hk : k₀ ≤ k)
    {H : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ}
    (hH : Measurable[gridPast k₀] H) (hr : ∀ ω, RealSym (H ω)) :
    MeasurableSet[gridPast k] {ω | nodePt g u n₀ k ω ∈ rootDomain' (H ω) E (1 / u) ∧
      StateGood p m₀ e b (nodeSt g u E n₀ (H ω) k ω)} := by
  obtain ⟨hdom, hm, hβ, hG, hν⟩ := state_meas_node g hu E hn hk hH hr
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k
  exact hdom.inter (state_meas_good hm hβ hG hν p m₀ e b)

/-- The source bounds of (24.6) [eq:G62] at the node `k` for a coefficient matrix known at an
earlier node are an event of the past of `k`. -/
theorem sourceFirst_meas (g : GridNodes n) {u : ℝ} (hu : 0 < u) (E ϖ : ℝ) (m : ℕ) (S : ℕ → ℝ)
    {n₀ k₀ k N : ℕ} (hn : n₀ ≤ k) (hk : k₀ ≤ k)
    {H : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ}
    (hH : Measurable[gridPast k₀] H) (hr : ∀ ω, RealSym (H ω))
    {W : GridSpace (Site l) n Ωs → Matrix (Site l) (Fin N) ℝ} (hW : Measurable[gridPast k₀] W) :
    MeasurableSet[gridPast k] {ω | nodePt g u n₀ k ω ∈ rootDomain' (H ω) E (1 / u) ∧
      ∀ x, SourceFirst (nodeSt g u E n₀ (H ω) k ω) ϖ m S (W ω) x} := by
  obtain ⟨hdom, hm, hβ, hG, hν⟩ := state_meas_node g hu E hn hk hH hr
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k
  have hW' : Measurable W := hW.mono (gridPast_mono hk) le_rfl
  have h : MeasurableSet[gridPast k] {ω : GridSpace (Site l) n Ωs |
      ∀ x, SourceFirst (nodeSt g u E n₀ (H ω) k ω) ϖ m S (W ω) x} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun x => state_meas_source hm hβ hG hν ϖ m S hW' x
  exact hdom.inter h

/-- The success of a component of §25.5 [sub:common-path-5], for a change known at an earlier node,
is an event of the past of `k`. -/
theorem success_meas (g : GridNodes n) {u : ℝ} (hu : 0 < u) (E τ t X : ℝ) (F : Finset (Site l))
    {n₀ k₀ k : ℕ} (hn : n₀ ≤ k) (hk : k₀ ≤ k)
    {H Δ : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ}
    (hH : Measurable[gridPast k₀] H) (hr : ∀ ω, RealSym (H ω)) (hΔ : Measurable[gridPast k₀] Δ) :
    MeasurableSet[gridPast k] {ω | nodePt g u n₀ k ω ∈ rootDomain' (H ω) E (1 / u) ∧
      Success (nodeSt g u E n₀ (H ω) k ω) (Δ ω) F τ t X} := by
  obtain ⟨hdom, -, -, hG, -⟩ := state_meas_node g hu E hn hk hH hr
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k
  have hΔ' : Measurable Δ := hΔ.mono (gridPast_mono hk) le_rfl
  exact hdom.inter (state_meas_success hG hΔ' F τ t X)

end AndersonEdge
