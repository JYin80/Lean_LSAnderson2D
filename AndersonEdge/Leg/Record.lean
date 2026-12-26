module

public import Anderson2D.Flow.ContinuationTheorem

/-!
# One interval of the evolution: data, entrance record, labels and stop

§15 [sec:continuation]: the constants of the low data, one interval of the frozen evolution from a
start node, the entrance record of Proposition 17 [pr:continuation], the comparison with labels
(15.2) [eq:labels], and the common stop of §15.2.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Warm

noncomputable section

namespace AndersonEdge

/-- The conditional failure bound `P(A ∩ bad) ≤ e^{−Dp}P(A)` of Proposition 17
[pr:continuation]. -/
def CondFailP {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (p : ℝ) (A bad : Set Ω) (D : ℝ) :
    Prop :=
  μ (A ∩ bad) ≤ ENNReal.ofReal (Real.exp (-(D * p))) * μ A

/-- The constants of the low data of Proposition 17 [pr:continuation]. -/
structure LegLow where
  /-- The incoming bound `q_i` of `‖Q_i‖`. -/
  qin : ℝ
  /-- The smallest scaled side `ρ₀` of the squares of the empirical error. -/
  ρ₀ : ℝ
  /-- The lower constant of the incoming form comparison. -/
  b : ℝ
  /-- The upper constant of the incoming form comparison. -/
  B : ℝ
  /-- The lower ratio of the sides of the incoming partition to `ℓ_i`. -/
  κm : ℝ
  /-- The upper ratio of the sides of the incoming partition to `ℓ_i`. -/
  κp : ℝ
  /-- The lower bound of `Im m₀`. -/
  ym : ℝ
  /-- The upper bound of `Im m₀`. -/
  Yp : ℝ
  /-- The constant `C_lab` in the number of labels and in `log(2 + L/ℓ_i)`. -/
  Clab : ℝ
  /-- The exponent of the crude bound `‖H₀‖ ≤ (L²)^{a_H}`. -/
  aH : ℝ
  /-- The finite list of low orders, with `0` and `60`. -/
  low : Finset ℕ
  /-- The incoming bounds of the low moments. -/
  K : ℕ → ℝ

/-- The ranges of the constants of the low data, Proposition 17 [pr:continuation]. -/
structure LegLow.Ok (c : LegLow) : Prop where
  /-- `0 ≤ q_i < 1`. -/
  gap : 0 ≤ c.qin ∧ c.qin < 1
  /-- `0 < ρ₀ ≤ 1/32`. -/
  side : 0 < c.ρ₀ ∧ c.ρ₀ ≤ 1 / 32
  /-- `0 < b ≤ B`. -/
  form : 0 < c.b ∧ c.b ≤ c.B
  /-- `0 < κ₋ ≤ κ₊`. -/
  part : 0 < c.κm ∧ c.κm ≤ c.κp
  /-- `0 < y₋ ≤ Y_p`. -/
  center : 0 < c.ym ∧ c.ym ≤ c.Yp
  /-- `0 ≤ C_lab`. -/
  lab : 0 ≤ c.Clab
  /-- The orders `0` and `60` are listed, and every other order is at least `60`. -/
  orders : 0 ∈ c.low ∧ 60 ∈ c.low ∧ ∀ j ∈ c.low, j = 0 ∨ 60 ≤ j

/-- The rectangles of the fixed cut of the torus with corners in a finite set of cut points,
§15.2 after (15.5) [eq:F37]. -/
def cutRects {l : ℕ} [NeZero l] (cut : Finset ℕ) : Finset (Finset (Site l)) :=
  ((cut ×ˢ cut) ×ˢ (cut ×ˢ cut)).image fun q =>
    rectSet q.1.1 q.2.1 (q.1.2 - q.1.1) (q.2.2 - q.2.1)

/-- One interval of the evolution, §15.1 [sub:continuation-1]: a frozen run from the node `k₀` at
the size `u = 1/γ`, with the scale `p` of the exceptional probabilities, the entrance tolerances,
the partitions, the labels and the events. -/
structure Leg (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) extends Run l n Ωs where
  /-- The number of steps of the interval. -/
  nT : ℕ
  /-- The parameter of the grid. -/
  Ng : ℝ
  /-- The scale `p` of the exceptional probabilities. -/
  p : ℝ
  /-- The entrance scale `b_i` of the entries and of `1/y`. -/
  bi : ℝ
  /-- The scale `b_*` of (15.2) [eq:labels]. -/
  bs : ℝ
  /-- The incoming empirical error `e_i`. -/
  ei : ℝ
  /-- The center `m₀`. -/
  m₀ : ℂ
  /-- The incoming partition. -/
  part : Spatial.CellGrid l
  /-- The partition used at each node. -/
  Gs : ℕ → Spatial.CellGrid l
  /-- The cut points of the family of rectangles. -/
  cut : Finset ℕ
  /-- The map `x ↦ o(x)` to the labels. -/
  lab : Site l → Site l
  /-- The event `𝓗` of (15.2) [eq:labels]. -/
  Hev : Set (GridSpace (Site l) n Ωs)
  /-- The entrance event. -/
  A : Set (GridSpace (Site l) n Ωs)

/-- The comparison (15.2) [eq:labels] at one state, for a finite list of orders. -/
structure LabelCmp {l : ℕ} [NeZero l] (d : RespData l) (lab : Site l → Site l) (p bs : ℝ)
    (orders : Finset ℕ) : Prop where
  /-- `|log y_x − log y_{o(x)}| ≤ p⁻¹√(p/u)`. -/
  logy : ∀ x, |Real.log (d.y x) - Real.log (d.y (lab x))| ≤ p⁻¹ * Real.sqrt (p / d.m)
  /-- `|J_{j,x} − J_{j,o(x)}| ≤ p⁻¹`. -/
  row : ∀ j ∈ orders, ∀ x, |rowF d j x - rowF d j (lab x)| ≤ p⁻¹
  /-- `M_all ≤ e^{b_*}(1 + M_O)`. -/
  entry : ∀ x z, ∃ x' z', ‖d.G x z‖ ≤ Real.exp bs * (1 + ‖d.G (lab x') (lab z')‖)

/-- The local tests of (15.5) [eq:F37] at the fraction `θ` of their bounds, on the rectangles of a
family with scaled diameter at most `C₀`. -/
def LocalTestsOn {l : ℕ} [NeZero l] (fam : Finset (Finset (Site l))) (sc : Schedule)
    (d : RespData l) (s C₀ θ : ℝ) : Prop :=
  ∀ R ∈ fam, (∀ a ∈ R, ∀ b ∈ R, d.rho a b ≤ C₀) → ∀ x : Site l → ℂ, (∀ a ∉ R, x a = 0) →
    ∀ S ∈ ({d.C, d.Cᴴ} : Set (Matrix (Site l) (Site l) ℂ)),
      wNorm 4 d.mass (S *ᵥ x) ≤ θ * sc.Lfun s * sc.Lam d.mass s x ∧
      ∀ m ∈ sc.orders, wNorm 4 d.mass (fun y => ((sc.dw m s * rhoSet d R y) ^ m : ℝ) *
        (S *ᵥ x) y) ≤ θ * sc.Lfun s * sc.Lam d.mass s x

/-- The constants of the common stop, §15.2 [sub:continuation-2]. -/
structure LegStop where
  /-- The guard: `q`, the bound of `J₀`, `A`, the mass constant and the bound of `I₄₀`. -/
  gp : GuardPar
  /-- The high order `k`. -/
  k : ℕ
  /-- The weight `δ`. -/
  δ : ℝ
  /-- The factor `λ_op`. -/
  lam : ℝ
  /-- The amplitude `A` of (15.5) [eq:F37]. -/
  Amp : ℝ
  /-- The scaled diameter at which a rectangle is admitted. -/
  C₀ : ℝ
  /-- The tolerance `η₀` of the temporal guard (15.6) [eq:F1]. -/
  η₀ : ℝ
  /-- The length `D₁` of the windows. -/
  D₁ : ℝ
  /-- The lower bound of the cell masses. -/
  mlo : ℝ
  /-- The upper bound of the cell masses. -/
  mhi : ℝ
  /-- The ceilings of the low moments. -/
  Hc : ℕ → ℝ
  /-- The constant of the shell bounds. -/
  Csh : ℝ
  /-- The constant of the compactness. -/
  Cε : ℝ
  /-- The radii of the tail bounds. -/
  Rst : ℝ → ℝ
  /-- The finite list of accuracies of the tail bounds. -/
  W : Finset ℝ

/-- The tests of (15.5) [eq:F37] with constant `A, δ, λ_op` and the single order `k`. -/
def LegStop.sc (S : LegStop) : Schedule :=
  ⟨S.k, {S.k}, fun _ _ => S.δ, fun _ => S.Amp, S.lam⟩

/-- The ranges of the constants of the common stop, §15.2 [sub:continuation-2]. -/
structure LegStop.Ok (S : LegStop) (low : Finset ℕ) : Prop where
  /-- The guard has `0 < q < 1`, `J ≥ 1` and `A ≥ 1`. -/
  guard : 0 < S.gp.q ∧ S.gp.q < 1 ∧ 1 ≤ S.gp.J ∧ 1 ≤ S.gp.Ac
  /-- The high order is at least `600` and above the low orders. -/
  order : 600 ≤ S.k ∧ ∀ j ∈ low, j < S.k
  /-- `δ > 0` and `0 < λ_op ≤ 1`. -/
  weight : 0 < S.δ ∧ 0 < S.lam ∧ S.lam ≤ 1
  /-- `A ≥ 1`, and the global bound `A²` is the one of the guard. -/
  amp : 1 ≤ S.Amp ∧ S.Amp = S.gp.Ac
  /-- Rectangles are admitted at a scaled diameter above `5`. -/
  diam : 5 < S.C₀
  /-- `0 < η₀ ≤ 1/8` and `D₁ > 2`. -/
  window : 0 < S.η₀ ∧ S.η₀ ≤ 1 / 8 ∧ 2 < S.D₁
  /-- `0 < m₋ ≤ m₊`. -/
  cells : 0 < S.mlo ∧ S.mlo ≤ S.mhi
  /-- The ceilings are at least `4`. -/
  ceil : ∀ j ∈ low, 4 ≤ S.Hc j
  /-- The constants of the shells, of the compactness and of the tails are positive. -/
  tails : 0 < S.Csh ∧ 0 < S.Cε ∧ (∀ w, 1 ≤ S.Rst w) ∧ ∀ w ∈ S.W, 0 < w

namespace Leg

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
  (L : Leg l n Ωs)

/-- The size `u = 1/γ` of the interval in the normalization (15.4) [eq:dictionary]. -/
def uSize : ℝ := 1 / L.γ

/-- The elapsed time `s − i` at the relative index `j`. -/
def el (j : ℕ) : ℝ := L.t j - L.t 0

/-- The potential and the time at the relative index `j`. -/
def pt (ω : GridSpace (Site l) n Ωs) (j : ℕ) : (Site l → ℝ) × ℝ := ((L.st ω j).2, L.t j)

/-- The deviation `√((1 + t)p/u) + (1 + t)/√u` of (15.3) [eq:F36] at the elapsed time `t`. -/
def dev (j : ℕ) : ℝ :=
  Real.sqrt ((1 + L.el j) * L.p / L.uSize) + (1 + L.el j) / Real.sqrt L.uSize

/-- The sizes of Proposition 17 [pr:continuation] at the smallness `ε`, on a grid with the
parameters `N₀, A_F` and the truncation power `D`. -/
structure Adm (c : LegLow) (ε N0 AF D : ℝ) : Prop where
  /-- The size conditions of the grid. -/
  grid : GridSizes l L.γ L.g L.Ng L.x N0 AF D
  /-- The energy is bounded. -/
  energy : |L.E| ≤ 4
  /-- The matrix at the start is a function of the past. -/
  base : L.BaseOK
  /-- The crude bound of the matrix at the start. -/
  norm : ∀ ω, BaseMat (L.H0 ω) c.aH ((l : ℝ) ^ 2)
  /-- `p ≥ 1`. -/
  one_le_p : 1 ≤ L.p
  /-- `p ≤ 1 + log L²`. -/
  p_le : L.p ≤ pVol l
  /-- `p ≤ εu`. -/
  p_small : L.p ≤ ε * L.uSize
  /-- `log u ≤ εp`. -/
  log_small : Real.log L.uSize ≤ ε * L.p
  /-- The interval lies on the grid. -/
  nodes : L.k₀ + L.nT ≤ n
  /-- `T − i ≤ p`. -/
  len : L.el L.nT ≤ L.p
  /-- `ℓ_T ≤ L`. -/
  range : Spatial.ellAt L.uSize (L.t L.nT) ≤ l
  /-- The last time of the grid. -/
  time : gridTime L.g n ≤ pVol l
  /-- `log(2 + L/ℓ_i) ≤ C_lab p`. -/
  side : Real.log (2 + l / Spatial.ellAt L.uSize (L.t 0)) ≤ c.Clab * L.p
  /-- There are at most `e^{C_lab p}` labels. -/
  labels : ((Finset.univ.image L.lab).card : ℝ) ≤ Real.exp (c.Clab * L.p)
  /-- There are at most `e^{C_lab p}` cut points. -/
  cuts : (L.cut.card : ℝ) ≤ Real.exp (c.Clab * L.p)
  /-- `0 ≤ b_i ≤ εp`. -/
  bi_small : 0 ≤ L.bi ∧ L.bi ≤ ε * L.p
  /-- `0 ≤ b_* ≤ εp`. -/
  bs_small : 0 ≤ L.bs ∧ L.bs ≤ ε * L.p
  /-- `0 ≤ e_i ≤ ε`. -/
  ei_small : 0 ≤ L.ei ∧ L.ei ≤ ε
  /-- The partition at a node has sides in `[ℓ/2, 2ℓ]`. -/
  cells : ∀ j ≤ L.nT, (L.Gs j).Comparable (1 / 2) 2 (Spatial.ellAt L.uSize (L.t j))
  /-- The cells are rectangles of the family. -/
  rects : ∀ j ≤ L.nT, ∀ I, cellSet (L.Gs j) I ∈ cutRects (l := l) L.cut
  /-- The start potential is a function of the past. -/
  meas_z : Measurable[gridPast L.k₀] L.z₀
  /-- The entrance event belongs to the past. -/
  meas_A : MeasurableSet[gridPast L.k₀] L.A
  /-- The event `𝓗` is measurable. -/
  meas_H : MeasurableSet L.Hev

/-- The low data at the entrance, Proposition 17 [pr:continuation], on the entrance event. -/
structure Low (c : LegLow) : Prop where
  /-- There is a positive root with a strict gap. -/
  root : ∀ ω ∈ L.A, (L.z₀ ω, L.t 0) ∈ rootDomain' (L.H0 ω) L.E L.γ
  /-- `‖Q_i‖ ≤ q_i`. -/
  gap : ∀ ω ∈ L.A, OpNormLe (analyticQ (L.dat ω 0).G (L.dat ω 0).β) c.qin
  /-- `log(2 + |G_i(x, z)| + 1/y_x(i)) ≤ b_i`. -/
  cap : ∀ ω ∈ L.A, ∀ x z,
    Real.log (2 + (‖(L.dat ω 0).G x z‖ + 1 / (L.dat ω 0).y x)) ≤ L.bi
  /-- `y₋ ≤ Im m₀ ≤ Y_p`. -/
  center : c.ym ≤ L.m₀.im ∧ L.m₀.im ≤ c.Yp
  /-- The empirical error at scaled sides at least `ρ₀` is at most `e_i`. -/
  emp : ∀ ω ∈ L.A, EmpErr (L.dat ω 0) L.m₀ c.ρ₀ L.ei
  /-- The incoming partition has sides comparable to `ℓ_i`. -/
  part_cmp : ∀ ω ∈ L.A, L.part.Comparable c.κm c.κp (ellOf (L.dat ω 0))
  /-- The incoming two-sided form comparison. -/
  form : ∀ ω ∈ L.A, FormBounds (L.dat ω 0) L.part c.b c.B
  /-- The incoming low moments. -/
  moments : ∀ ω ∈ L.A, ∀ j ∈ c.low, (L.dat ω 0).J j ≤ c.K j

/-- The high data (15.1) [eq:F35] at the entrance. -/
def High (k : ℕ) (Ck : ℝ) : Prop := ∀ ω ∈ L.A, EntranceHigh (L.dat ω 0) k Ck L.part

/-- The comparison (15.2) [eq:labels] on `𝓗` at every node up to and including `τ`. -/
def Cmp (orders : Finset ℕ) (τ : GridSpace (Site l) n Ωs → ℕ) : Prop :=
  ∀ ω ∈ L.A ∩ L.Hev, ∀ j ≤ τ ω, (L.st ω j).1 = true →
    L.pt ω j ∈ rootDomain' (L.H0 ω) L.E L.γ → LabelCmp (L.dat ω j) L.lab L.p L.bs orders

/-- The tests of the common stop at the relative index `j`, §15.2 [sub:continuation-2]. -/
structure NodeOK (c : LegLow) (S : LegStop) (ω : GridSpace (Site l) n Ωs) (j : ℕ) : Prop where
  /-- The run is alive. -/
  alive : (L.st ω j).1 = true
  /-- The analytic guard, the global mixed bound and the caps of the guard hold. -/
  guard : (L.st ω j).2 ∈ L.guard ω (L.k₀ + j)
  /-- The ceilings of the low moments. -/
  ceil : ∀ i ∈ c.low, (L.dat ω j).J i ≤ S.Hc i
  /-- The high tests of (15.5) [eq:F37] on the partition of the node. -/
  matrix : MatrixBounds S.sc (L.dat ω j) (L.t j) (L.Gs j)
  /-- The tests of (15.5) [eq:F37] on every admitted rectangle. -/
  rect : LocalTestsOn (cutRects L.cut) S.sc (L.dat ω j) (L.t j) S.C₀ 1
  /-- The entry and reciprocal caps `e^p`. -/
  cap : ∀ x z, ‖(L.dat ω j).G x z‖ + 1 / (L.dat ω j).y x ≤ Real.exp L.p
  /-- The cell masses. -/
  cells : ∀ I, S.mlo ≤ (L.Gs j).cellMass (L.dat ω j).mass I ∧
    (L.Gs j).cellMass (L.dat ω j).mass I ≤ S.mhi
  /-- The temporal guard (15.6) [eq:F1] against every earlier node. -/
  pair : ∀ i ≤ j, MassPair (L.dat ω i) (L.dat ω j) (L.t i) (L.t j) S.η₀
  /-- The comparison `1/2 ≤ y_x(s)/y_x(a) ≤ 2` on windows of length `D₁`. -/
  window : ∀ i ≤ j, L.t j - L.t i ≤ S.D₁ →
    WindowComp S.sc (L.dat ω i) (L.dat ω j) (L.t i) (L.t j)
  /-- The shell bounds at the ceilings. -/
  shell : ∀ i ∈ c.low, Shell (L.dat ω j) S.Csh i (S.Hc i)
  /-- The compactness and the tail bounds on the list of accuracies. -/
  compact : ∀ w ∈ S.W, Compact (L.dat ω j) (L.Gs j) (1 / 24) S.Cε w (S.Rst w)

/-- The first contact of the common stop, §15.2 [sub:continuation-2]. -/
def tau (c : LegLow) (S : LegStop) : GridSpace (Site l) n Ωs → ℕ :=
  firstBad (fun j ω => ¬ L.NodeOK c S ω j) L.nT

/-- Every test of the common stop holds before `τ`. -/
def Before (c : LegLow) (S : LegStop) (τ : GridSpace (Site l) n Ωs → ℕ) : Prop :=
  ∀ ω j, j < τ ω → L.NodeOK c S ω j

/-- The weighted Markov bound `‖((δρ)^kP)‖_{L²(c)} ≤ η₁` at every node before `j`, §15.5
[sub:continuation-5]. -/
def EtaBefore (S : LegStop) (η₁ : ℝ) (ω : GridSpace (Site l) n Ωs) (j : ℕ) : Prop :=
  ∀ i < j, EtaBound S.sc (L.dat ω i) (L.t i) fun _ => η₁

end Leg

/-- The hypotheses of an estimate along one interval up to a stopping index `τ`: the sizes, the
low data, the guard before `τ`, the temporal guard with the tolerance `η` before `τ`, and the
comparison with labels up to `τ`. -/
structure LegRun (c : LegLow) (gp : GuardPar) (η ε N0 AF D : ℝ) {l : ℕ} [NeZero l] {n : ℕ}
    {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] (L : Leg l n Ωs)
    (τ : GridSpace (Site l) n Ωs → ℕ) : Prop where
  /-- The sizes. -/
  adm : L.Adm c ε N0 AF D
  /-- The low data at the entrance. -/
  low : L.Low c
  /-- The parameters of the guard. -/
  gp_eq : L.gp = gp
  /-- `τ` is a stopping index. -/
  stop : L.IsStop τ
  /-- `τ` is at most the length of the interval. -/
  le_nT : ∀ ω, τ ω ≤ L.nT
  /-- The run is alive and inside the guard before `τ`. -/
  alive : L.AliveBefore τ
  /-- The temporal guard (15.6) [eq:F1] before `τ`. -/
  pair : ∀ ω j, j < τ ω → ∀ i ≤ j, MassPair (L.dat ω i) (L.dat ω j) (L.t i) (L.t j) η
  /-- The comparison (15.2) [eq:labels] up to `τ`, for the low orders. -/
  cmp : L.Cmp c.low τ

/-- An estimate along the interval: if `ε` is small, `A_F` large, and then `N₀` large, then for
every interval and every stopping index with the hypotheses `LegRun` and `extra`, conditionally on
the entrance event, the event `𝓗` together with the violation `bad` at an alive node up to `τ` has
probability at most `e^{−Dp}`. -/
def LegFails (c : LegLow) (gp : GuardPar) (η D : ℝ)
    (extra : ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (_ : Leg l n Ωs) (_ : GridSpace (Site l) n Ωs → ℕ), Prop)
    (bad : ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (_ : Leg l n Ωs) (_ : GridSpace (Site l) n Ωs) (_ : ℕ), Prop) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (L : Leg l n Ωs)
      (τ : GridSpace (Site l) n Ωs → ℕ), LegRun c gp η ε N0 AF D L τ → extra l n Ωs L τ →
      CondFailP (gridMeasure P) L.p L.A
        (L.Hev ∩ {ω | ∃ j ≤ τ ω, (L.st ω j).1 = true ∧ bad l n Ωs L ω j}) D

/-- The sizes along one interval: `u ≥ 1/ε`, `u² ≤ L²`, the elapsed times are monotone and lie in
`[0, p]`, and `u ≤ ℓ_s ≤ L`. -/
theorem Leg.sizes {c : LegLow} {ε N0 AF D : ℝ} (hε : 0 < ε) {l : ℕ} [NeZero l] {n : ℕ}
    {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] (L : Leg l n Ωs)
    (h : L.Adm c ε N0 AF D) :
    1 / ε ≤ L.uSize ∧ L.uSize ^ 2 ≤ (l : ℝ) ^ 2 ∧ ∀ i j, i ≤ j → j ≤ L.nT →
      0 ≤ L.el i ∧ L.el i ≤ L.el j ∧ L.el j ≤ L.p ∧ L.uSize ≤ Spatial.ellAt L.uSize (L.t j) ∧
        Spatial.ellAt L.uSize (L.t j) ≤ l := by
  have hγ : 0 < L.γ := h.grid.1
  have hu : 0 < L.uSize := one_div_pos.2 hγ
  have hmono : Monotone L.t := fun i j hij => L.g.strictMono.monotone
    (Fin.mk_le_mk.2 (min_le_min_right n (Nat.add_le_add_left hij _)))
  have hell : ∀ s, 0 ≤ s → L.uSize ≤ Spatial.ellAt L.uSize s := fun s hs => by
    unfold Spatial.ellAt
    exact le_mul_of_one_le_right hu.le (Real.one_le_exp (by linarith))
  have hell2 : ∀ j ≤ L.nT, Spatial.ellAt L.uSize (L.t j) ≤ l := fun j hj => by
    refine le_trans ?_ h.range
    unfold Spatial.ellAt
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [hmono hj])) hu.le
  have h0 : ∀ j, 0 ≤ L.t j := fun j => by
    have h1 := L.g.strictMono.monotone (Fin.zero_le ⟨min (L.k₀ + j) n, by omega⟩)
    rwa [L.g.time_zero] at h1
  refine ⟨?_, ?_, fun i j hij hj => ⟨?_, ?_, ?_, hell _ (h0 j), hell2 j hj⟩⟩
  · rw [div_le_iff₀ hε, mul_comm]
    exact h.one_le_p.trans h.p_small
  · exact pow_le_pow_left₀ hu.le ((hell _ (h0 0)).trans (hell2 0 (Nat.zero_le _))) 2
  · unfold Leg.el
    linarith [hmono (Nat.zero_le i)]
  · unfold Leg.el
    linarith [hmono hij]
  · refine le_trans ?_ h.len
    unfold Leg.el
    linarith [hmono hj]

/-! ### Measurability of the tests -/

section Meas

variable {l : ℕ} [NeZero l]

section State

variable {α : Type*} [MeasurableSpace α]

/-- A predicate closed in a separable variable and measurable at each value of it stays
measurable under the universal quantifier. -/
private theorem record_forall {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.SeparableSpace X] {P : α → X → Prop} (hc : ∀ a, IsClosed {x | P a x})
    (hm : ∀ x, Measurable fun a => P a x) : Measurable fun a => ∀ x, P a x := by
  obtain ⟨s, hs, hd⟩ := TopologicalSpace.exists_countable_dense X
  have hset : {a | ∀ x, P a x} = ⋂ x ∈ s, {a | P a x} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun h x _ => h x, fun h x => ?_⟩
    have hcl : closure s ⊆ {x | P a x} := (hc a).closure_subset_iff.2 fun y hy => h y hy
    exact hcl (hd.closure_eq ▸ Set.mem_univ x)
  rw [← measurableSet_setOfPred, hset]
  exact MeasurableSet.biInter hs fun x _ => measurableSet_setOfPred.2 (hm x)

/-- `‖·‖_{p,c}` with `p > 0` is continuous along a continuous family of vectors. -/
private theorem record_wNorm_cont {X : Type*} [TopologicalSpace X] {p : ℝ} (hp : 0 < p)
    (c : Site l → ℝ) {f : X → Site l → ℂ} (hf : Continuous f) :
    Continuous fun x => wNorm p c (f x) := by
  unfold wNorm
  refine (Real.continuous_rpow_const (by positivity)).comp
    (continuous_finsetSum _ fun a _ => continuous_const.mul
      ((Real.continuous_rpow_const hp.le).comp (continuous_norm.comp
        ((continuous_apply a).comp hf))))

/-- `‖·‖_{p,c}` is measurable in the masses and the vector. -/
private theorem record_wNorm_meas (p : ℝ) {c : α → Site l → ℝ} (hc : ∀ y, Measurable fun a => c a y)
    {f : α → Site l → ℂ} (hf : ∀ y, Measurable fun a => f a y) :
    Measurable fun a => wNorm p (c a) (f a) := by
  unfold wNorm
  fun_prop

omit [NeZero l] in
/-- The restriction `P_B` is continuous. -/
private theorem record_restrict_cont (B : Finset (Site l)) :
    Continuous fun x : Site l → ℂ => restrictTo B x := by
  refine continuous_pi fun y => ?_
  unfold restrictTo
  split_ifs
  · exact continuous_apply y
  · exact continuous_const

/-- `x ↦ Sx` is continuous. -/
private theorem record_mulVec_cont (S : Matrix (Site l) (Site l) ℂ) {X : Type*} [TopologicalSpace X]
    {f : X → Site l → ℂ} (hf : Continuous f) : Continuous fun x => S *ᵥ f x :=
  continuous_const.matrix_mulVec hf

/-- Each coordinate of `S(a)x` is measurable in `a` for a measurable matrix `S`. -/
private theorem record_mulVec_meas {S : α → Matrix (Site l) (Site l) ℂ} (hS : Measurable S)
    (v : Site l → ℂ) (y : Site l) : Measurable fun a => (S a *ᵥ v) y := by
  simp only [Matrix.mulVec, dotProduct]
  have := fun z => hS.eval_matrix (i := y) (j := z)
  fun_prop

/-- `b_* > 0`. -/
private theorem record_bStar_pos : 0 < bStar := by
  unfold bStar dExp
  norm_num

/-- `Λ_s` is continuous along a continuous family of vectors. -/
private theorem record_lam_cont (sc : Schedule) (c : Site l → ℝ) (s : ℝ) {X : Type*}
    [TopologicalSpace X] {f : X → Site l → ℂ} (hf : Continuous f) :
    Continuous fun x => sc.Lam c s (f x) := by
  have h1 := record_wNorm_cont record_bStar_pos c hf
  have h2 := record_wNorm_cont (p := 4 / 3) (by norm_num) c hf
  change Continuous fun x => wNorm bStar c (f x) + sc.A s ^ (-dExp) * wNorm (4 / 3) c (f x)
  exact h1.add (continuous_const.mul h2)

/-- `Λ_s(x)` is measurable in the masses. -/
private theorem record_lam_meas (sc : Schedule) (s : ℝ) {c : α → Site l → ℝ}
    (hc : ∀ y, Measurable fun a => c a y) (v : Site l → ℂ) :
    Measurable fun a => sc.Lam (c a) s v := by
  have h1 := record_wNorm_meas bStar hc (f := fun _ => v) fun _ => measurable_const
  have h2 := record_wNorm_meas (4 / 3) hc (f := fun _ => v) fun _ => measurable_const
  change Measurable fun a => wNorm bStar (c a) v + sc.A s ^ (-dExp) * wNorm (4 / 3) (c a) v
  exact h1.add (measurable_const.mul h2)

variable {D : α → RespData l}

/-- The masses `c_x` of a measurable state are measurable. -/
private theorem record_meas_mass (hD : Measurable (fun a => (D a).m) ∧
      Measurable (fun a => (D a).β) ∧ Measurable (fun a => (D a).G) ∧
      Measurable (fun a => (D a).ν)) (x : Site l) :
    Measurable fun a => (D a).mass x := by
  obtain ⟨hm, hβ, hG, hν⟩ := hD
  simp only [RespData.mass, RespData.h, RespData.y]
  fun_prop

/-- The matrix `C` of a measurable state is measurable. -/
private theorem record_meas_C (hD : Measurable (fun a => (D a).m) ∧
      Measurable (fun a => (D a).β) ∧ Measurable (fun a => (D a).G) ∧
      Measurable (fun a => (D a).ν)) :
    Measurable fun a => (D a).C := by
  obtain ⟨hm, hβ, hG, hν⟩ := hD
  refine Measurable.of_eval_matrix _ fun x z => ?_
  simp only [RespData.C, RespData.y, Matrix.of_apply]
  have := hG.eval_matrix (i := x) (j := z)
  fun_prop

/-- The matrix `C*` of a measurable state is measurable. -/
private theorem record_meas_CH (hD : Measurable (fun a => (D a).m) ∧
      Measurable (fun a => (D a).β) ∧ Measurable (fun a => (D a).G) ∧
      Measurable (fun a => (D a).ν)) :
    Measurable fun a => (D a).Cᴴ := by
  have hC := record_meas_C hD
  refine Measurable.of_eval_matrix _ fun x z => ?_
  simp only [Matrix.conjTranspose_apply]
  exact continuous_star.measurable.comp hC.eval_matrix

/-- The scaled distances `ρ_xz` of a measurable state are measurable. -/
private theorem record_meas_rho (hD : Measurable (fun a => (D a).m) ∧
      Measurable (fun a => (D a).β) ∧ Measurable (fun a => (D a).G) ∧
      Measurable (fun a => (D a).ν)) (x z : Site l) :
    Measurable fun a => (D a).rho x z := by
  obtain ⟨hm, hβ, -, -⟩ := hD
  simp only [RespData.rho, RespData.h]
  fun_prop

/-- The moments `J_k` of a measurable state are measurable. -/
private theorem record_meas_J (hD : Measurable (fun a => (D a).m) ∧
      Measurable (fun a => (D a).β) ∧ Measurable (fun a => (D a).G) ∧
      Measurable (fun a => (D a).ν)) (k : ℕ) :
    Measurable fun a => (D a).J k := by
  have hC := record_meas_C hD
  have hρ := record_meas_rho hD
  have hc := record_meas_mass hD
  obtain ⟨hm, -, -, -⟩ := hD
  simp only [RespData.J, RespData.D]
  refine Measurable.iSup fun x => ?_
  have := fun z => hC.eval_matrix (i := x) (j := z)
  have := hρ x
  fun_prop

/-- The distances `ρ_{xB}` of a measurable state are measurable. -/
private theorem record_meas_rhoSet (hD : Measurable (fun a => (D a).m) ∧
      Measurable (fun a => (D a).β) ∧ Measurable (fun a => (D a).G) ∧
      Measurable (fun a => (D a).ν)) (B : Finset (Site l)) (x : Site l) :
    Measurable fun a => rhoSet (D a) B x := by
  unfold rhoSet
  by_cases hB : B.Nonempty
  · simp only [hB, ↓reduceDIte]
    have e : (fun a => B.inf' hB ((D a).rho x)) = B.inf' hB (fun b a => (D a).rho x b) := by
      funext a
      rw [Finset.inf'_apply]
    rw [e]
    exact Finset.inf'_induction hB _ (p := Measurable) (fun f hf g hg => hf.inf hg)
      fun b _ => record_meas_rho hD x b
  · simp only [hB, ↓reduceDIte]
    exact measurable_const

/-- The bounds of the matrix tests for one matrix `S` are measurable in a measurable state. -/
private theorem record_meas_matS (sc : Schedule) (s : ℝ) (G : Spatial.CellGrid l)
    (hD : Measurable (fun a => (D a).m) ∧
      Measurable (fun a => (D a).β) ∧ Measurable (fun a => (D a).G) ∧
      Measurable (fun a => (D a).ν)) {S : α → Matrix (Site l) (Site l) ℂ} (hS : Measurable S) :
    Measurable fun a =>
      (∀ x, wNorm 4 (D a).mass (S a *ᵥ x) ≤ sc.A s ^ 2 * wNorm (4 / 3) (D a).mass x) ∧
      ∀ (I : Fin G.k₁ × Fin G.k₂) (x : Site l → ℂ), ∀ m ∈ sc.orders,
        wNorm 4 (D a).mass (fun y => ((sc.dw m s * rhoSet (D a) (cellSet G I) y) ^ m : ℝ) *
          (S a *ᵥ restrictTo (cellSet G I) x) y) ≤
        sc.Lfun s * sc.Lam (D a).mass s (restrictTo (cellSet G I) x) := by
  have hc := record_meas_mass hD
  refine Measurable.and (record_forall (fun a => isClosed_le ?_ ?_) fun x => ?_)
    (Measurable.forall fun I => record_forall (fun a => ?_) fun x => ?_)
  · exact record_wNorm_cont (by norm_num) _ (record_mulVec_cont _ continuous_id)
  · exact continuous_const.mul (record_wNorm_cont (by norm_num) _ continuous_id)
  · exact measurableSet_setOfPred.1 (measurableSet_le
      (record_wNorm_meas _ hc (record_mulVec_meas hS x))
      (measurable_const.mul (record_wNorm_meas _ hc (f := fun _ => x) fun _ => measurable_const)))
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun m => isClosed_iInter fun _ => isClosed_le
      (record_wNorm_cont (by norm_num) _ (continuous_pi fun y => continuous_const.mul
        ((continuous_apply y).comp (record_mulVec_cont _ (record_restrict_cont _)))))
      (continuous_const.mul (record_lam_cont _ _ _ (record_restrict_cont _)))
  · refine Measurable.forall fun m => Measurable.forall fun _ =>
      measurableSet_setOfPred.1 (measurableSet_le ?_ ?_)
    · refine record_wNorm_meas _ hc fun y => ?_
      have h1 := record_meas_rhoSet hD (cellSet G I) y
      have h2 := record_mulVec_meas hS (restrictTo (cellSet G I) x) y
      fun_prop
    · exact measurable_const.mul (record_lam_meas _ _ hc _)

/-- A statement for `S ∈ {A, B}` is the conjunction of the two cases. -/
private theorem record_pair_iff {β : Type*} {A B : β} (R : β → Prop) :
    (∀ S ∈ ({A, B} : Set β), R S) ↔ R A ∧ R B := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]

/-- `MatrixBounds` is measurable in a measurable state. -/
private theorem record_meas_matrixBounds (sc : Schedule) (s : ℝ) (G : Spatial.CellGrid l)
    (hD : Measurable (fun a => (D a).m) ∧
      Measurable (fun a => (D a).β) ∧ Measurable (fun a => (D a).G) ∧
      Measurable (fun a => (D a).ν)) :
    Measurable fun a => MatrixBounds sc (D a) s G := by
  unfold MatrixBounds
  simp only [record_pair_iff]
  exact (Measurable.forall fun m => Measurable.forall fun _ => measurableSet_setOfPred.1
    (measurableSet_le (measurable_const.mul (record_meas_J hD _)) measurable_const)).and
    ((record_meas_matS sc s G hD (record_meas_C hD)).and
      (record_meas_matS sc s G hD (record_meas_CH hD)))

omit [NeZero l] in
/-- A statement for all vectors supported in `B` is the statement for all `P_B x`. -/
private theorem record_supp_iff (B : Finset (Site l)) (Q : (Site l → ℂ) → Prop) :
    (∀ x : Site l → ℂ, (∀ c ∉ B, x c = 0) → Q x) ↔ ∀ x, Q (restrictTo B x) := by
  refine ⟨fun h x => h _ fun c hc => by simp [restrictTo, hc], fun h x hx => ?_⟩
  have e : restrictTo B x = x := by
    funext c
    unfold restrictTo
    split_ifs with hc
    · rfl
    · exact (hx c hc).symm
  simpa [e] using h x

/-- The local tests on one rectangle for two matrices are measurable in a measurable
state. -/
private theorem record_meas_locS (sc : Schedule) (s θ : ℝ) (B : Finset (Site l))
    (hD : Measurable (fun a => (D a).m) ∧
      Measurable (fun a => (D a).β) ∧ Measurable (fun a => (D a).G) ∧
      Measurable (fun a => (D a).ν)) {S S' : α → Matrix (Site l) (Site l) ℂ} (hS : Measurable S)
    (hS' : Measurable S') :
    Measurable fun a => ∀ x : Site l → ℂ,
      (wNorm 4 (D a).mass (S a *ᵥ restrictTo B x) ≤
          θ * sc.Lfun s * sc.Lam (D a).mass s (restrictTo B x) ∧
        ∀ m ∈ sc.orders, wNorm 4 (D a).mass (fun y => ((sc.dw m s * rhoSet (D a) B y) ^ m : ℝ) *
          (S a *ᵥ restrictTo B x) y) ≤ θ * sc.Lfun s * sc.Lam (D a).mass s (restrictTo B x)) ∧
      (wNorm 4 (D a).mass (S' a *ᵥ restrictTo B x) ≤
          θ * sc.Lfun s * sc.Lam (D a).mass s (restrictTo B x) ∧
        ∀ m ∈ sc.orders, wNorm 4 (D a).mass (fun y => ((sc.dw m s * rhoSet (D a) B y) ^ m : ℝ) *
          (S' a *ᵥ restrictTo B x) y) ≤ θ * sc.Lfun s * sc.Lam (D a).mass s (restrictTo B x)) := by
  have hc := record_meas_mass hD
  have hcl : ∀ (M : Matrix (Site l) (Site l) ℂ) (c : Site l → ℝ) (w : Site l → ℝ),
      IsClosed {x : Site l → ℂ | wNorm 4 c (M *ᵥ restrictTo B x) ≤
          θ * sc.Lfun s * sc.Lam c s (restrictTo B x) ∧
        ∀ m ∈ sc.orders, wNorm 4 c (fun y => ((sc.dw m s * w y) ^ m : ℝ) *
          (M *ᵥ restrictTo B x) y) ≤ θ * sc.Lfun s * sc.Lam c s (restrictTo B x)} := by
    intro M c w
    simp only [Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_le (record_wNorm_cont (by norm_num) _
        (record_mulVec_cont _ (record_restrict_cont _)))
        (continuous_const.mul (record_lam_cont _ _ _ (record_restrict_cont _)))).inter
      (isClosed_iInter fun m => isClosed_iInter fun _ => isClosed_le
        (record_wNorm_cont (by norm_num) _ (continuous_pi fun y => continuous_const.mul
          ((continuous_apply y).comp (record_mulVec_cont _ (record_restrict_cont _)))))
        (continuous_const.mul (record_lam_cont _ _ _ (record_restrict_cont _))))
  have hm : ∀ {M : α → Matrix (Site l) (Site l) ℂ}, Measurable M → ∀ x : Site l → ℂ,
      Measurable fun a => wNorm 4 (D a).mass (M a *ᵥ restrictTo B x) ≤
          θ * sc.Lfun s * sc.Lam (D a).mass s (restrictTo B x) ∧
        ∀ m ∈ sc.orders, wNorm 4 (D a).mass (fun y => ((sc.dw m s * rhoSet (D a) B y) ^ m : ℝ) *
          (M a *ᵥ restrictTo B x) y) ≤ θ * sc.Lfun s * sc.Lam (D a).mass s (restrictTo B x) := by
    intro M hM x
    refine (measurableSet_setOfPred.1 (measurableSet_le
      (record_wNorm_meas _ hc (record_mulVec_meas hM _))
      (measurable_const.mul (record_lam_meas _ _ hc _)))).and
      (Measurable.forall fun m => Measurable.forall fun _ =>
        measurableSet_setOfPred.1 (measurableSet_le ?_ (measurable_const.mul
          (record_lam_meas _ _ hc _))))
    refine record_wNorm_meas _ hc fun y => ?_
    have h1 := record_meas_rhoSet hD B y
    have h2 := record_mulVec_meas hM (restrictTo B x) y
    fun_prop
  refine record_forall (fun a => ?_) fun x => (hm hS x).and (hm hS' x)
  rw [Set.ofPred_and]
  exact (hcl (S a) (D a).mass (rhoSet (D a) B)).inter (hcl (S' a) (D a).mass (rhoSet (D a) B))

/-- The mass comparison between two measurable states is measurable. -/
private theorem record_meas_massPair {D' : α → RespData l}
    (hD : Measurable (fun a => (D a).m) ∧
      Measurable (fun a => (D a).β) ∧ Measurable (fun a => (D a).G) ∧
      Measurable (fun a => (D a).ν))
    (hD' : Measurable (fun a => (D' a).m) ∧
      Measurable (fun a => (D' a).β) ∧ Measurable (fun a => (D' a).G) ∧
      Measurable (fun a => (D' a).ν)) (v u η : ℝ) :
    Measurable fun a => MassPair (D a) (D' a) v u η := by
  have hc := record_meas_mass hD
  have hc' := record_meas_mass hD'
  unfold MassPair
  fun_prop

/-- The window comparison of the masses between two measurable fields is measurable. -/
private theorem record_meas_windowComp (sc : Schedule) {D' : α → RespData l}
    (hν : Measurable (fun a => (D a).ν)) (hν' : Measurable (fun a => (D' a).ν)) (a₀ s : ℝ) :
    Measurable fun a => WindowComp sc (D a) (D' a) a₀ s := by
  unfold WindowComp
  simp only [RespData.y]
  fun_prop

/-- The kernel `P` of a measurable state is measurable. -/
private theorem record_meas_P (hD : Measurable (fun a => (D a).m) ∧
      Measurable (fun a => (D a).β) ∧ Measurable (fun a => (D a).G) ∧
      Measurable (fun a => (D a).ν)) (x z : Site l) :
    Measurable fun a => (D a).P x z := by
  have hC := (record_meas_C hD).eval_matrix (i := x) (j := z)
  have hx := record_meas_mass hD x
  have hz := record_meas_mass hD z
  obtain ⟨hm, -, -, -⟩ := hD
  simp only [RespData.P, RespData.D]
  fun_prop

/-- The bound of a measurable matrix in `L²(c)` is measurable. -/
private theorem record_meas_l2c {c : α → Site l → ℝ} (hc : ∀ y, Measurable fun a => c a y)
    {M : α → Matrix (Site l) (Site l) ℂ} (hM : Measurable M) (t : ℝ) :
    Measurable fun a => L2cLe (c a) (M a) t := by
  unfold L2cLe
  refine record_forall (fun a => isClosed_le ?_ ?_) fun x => ?_
  · have := record_mulVec_cont (M a) (continuous_id (X := Site l → ℂ))
    fun_prop
  · fun_prop
  · have := record_mulVec_meas hM x
    fun_prop

/-- The bounds of the kernel `P`, cut off to a set of pairs that depends on a parameter, with a
continuous right side, are measurable for all values of the parameter at once. -/
private theorem record_meas_cutoff {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    (T : X → Finset (Site l × Site l)) {b : X → ℝ} (hb : Continuous b)
    (hD : Measurable (fun a => (D a).m) ∧
      Measurable (fun a => (D a).β) ∧ Measurable (fun a => (D a).G) ∧
      Measurable (fun a => (D a).ν)) :
    Measurable fun a => ∀ R : X, L2cLe (D a).mass
      (of fun x z => ((if (x, z) ∈ T R then (D a).P x z else 0 : ℝ) : ℂ)) (b R) := by
  have hiff : ∀ a, (∀ R : X, L2cLe (D a).mass
      (of fun x z => ((if (x, z) ∈ T R then (D a).P x z else 0 : ℝ) : ℂ)) (b R)) ↔
      ∀ (T₀ : Finset (Site l × Site l)) (R : {R : X // T R = T₀}), L2cLe (D a).mass
        (of fun x z => ((if (x, z) ∈ T₀ then (D a).P x z else 0 : ℝ) : ℂ)) (b R.val) := by
    intro a
    constructor
    · rintro h T₀ ⟨R, rfl⟩
      exact h R
    · intro h R
      exact h (T R) ⟨R, rfl⟩
  simp only [hiff]
  refine Measurable.forall fun T₀ => ?_
  have : SecondCountableTopology {R : X // T R = T₀} :=
    TopologicalSpace.Subtype.secondCountableTopology {R : X | T R = T₀}
  refine record_forall (fun a => ?_) fun R => ?_
  · unfold L2cLe
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun f => isClosed_le continuous_const ?_
    exact ((hb.comp continuous_subtypeVal).pow 2).mul continuous_const
  · refine record_meas_l2c (record_meas_mass hD) (Measurable.of_eval_matrix _ fun x z => ?_) _
    simp only [Matrix.of_apply]
    by_cases h : (x, z) ∈ T₀
    · simp only [h, ↓reduceIte]
      exact Complex.measurable_ofReal.comp (record_meas_P hD x z)
    · simp only [h, ↓reduceIte]
      exact measurable_const

/-- The local tests on a family of rectangles are measurable in a measurable state. -/
private theorem record_meas_localOn (fam : Finset (Finset (Site l))) (sc : Schedule) (s C₀ θ : ℝ)
    (hD : Measurable (fun a => (D a).m) ∧
      Measurable (fun a => (D a).β) ∧ Measurable (fun a => (D a).G) ∧
      Measurable (fun a => (D a).ν)) :
    Measurable fun a => LocalTestsOn fam sc (D a) s C₀ θ := by
  unfold LocalTestsOn
  refine Measurable.forall fun B => measurable_const.imp (Measurable.imp ?_ ?_)
  · refine Measurable.forall fun x => Measurable.forall fun _ => Measurable.forall fun z =>
      Measurable.forall fun _ => measurableSet_setOfPred.1 (measurableSet_le
        (record_meas_rho hD x z) measurable_const)
  · simp only [record_supp_iff B, record_pair_iff]
    exact record_meas_locS sc s θ B hD (record_meas_C hD) (record_meas_CH hD)

/-- The shell bound at all radii `R ≥ 1` is measurable in a measurable state with constant scaled
distances. -/
private theorem record_meas_shell {r : Site l → Site l → ℝ} (hr : ∀ a x z, (D a).rho x z = r x z)
    (C : ℝ) (j : ℕ) (K : ℝ) (hD : Measurable (fun a => (D a).m) ∧
      Measurable (fun a => (D a).β) ∧ Measurable (fun a => (D a).G) ∧
      Measurable (fun a => (D a).ν)) :
    Measurable fun a => Shell (D a) C j K := by
  classical
  have hb : Continuous fun R : {R : ℝ // 1 ≤ R} =>
      C * min 1 (K ^ (1 / 3 : ℝ) * R.val ^ (-(2 * j : ℝ) / 3)) := by
    refine continuous_const.mul (continuous_const.min (continuous_const.mul ?_))
    exact continuous_subtypeVal.rpow_const fun R => Or.inl (by linarith [R.property])
  have h := record_meas_cutoff (D := D) (fun R : {R : ℝ // 1 ≤ R} =>
    Finset.univ.filter fun q : Site l × Site l => R.val ≤ r q.1 q.2 ∧ r q.1 q.2 < 2 * R.val) hb hD
  simpa only [Shell, hr, Finset.mem_filter, Finset.mem_univ, true_and, Subtype.forall] using h

/-- The compactness and the tail bound at all radii `R ≥ R_*` are measurable in a measurable state
with constant scaled distances. -/
private theorem record_meas_compact {r : Site l → Site l → ℝ} (hr : ∀ a x z, (D a).rho x z = r x z)
    (G : Spatial.CellGrid l) (ε Cε w Rst : ℝ) (hD : Measurable (fun a => (D a).m) ∧
      Measurable (fun a => (D a).β) ∧ Measurable (fun a => (D a).G) ∧
      Measurable (fun a => (D a).ν)) :
    Measurable fun a => Compact (D a) G ε Cε w Rst := by
  classical
  have h := record_meas_cutoff (D := D) (fun R : {R : ℝ // Rst ≤ R} =>
    Finset.univ.filter fun q : Site l × Site l => R.val ≤ r q.1 q.2)
    (continuous_const (y := w)) hD
  have hc := record_meas_mass hD
  have hP := record_meas_P hD
  unfold Compact
  refine Measurable.and (record_forall (fun a => isClosed_le ?_ ?_) fun f => ?_) ?_
  · fun_prop
  · fun_prop
  · fun_prop
  · simpa only [FarCut, hr, Finset.mem_filter, Finset.mem_univ, true_and, Subtype.forall] using h

end State

omit [NeZero l] in
/-- The draw of step `k` is measurable for the past at node `k + 1`. -/
private theorem record_drawAt {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (k : ℕ) : Measurable[gridPast (k + 1)] (fun ω : GridSpace (Site l) n Ωs => drawAt ω k) := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k + 1)
  by_cases h : k < n
  · simp only [drawAt, dite_eq_left h]
    exact Measurable.of_comap_le
      (le_sup_of_le_right (le_iSup₂_of_le (⟨k, h⟩ : Fin n) (Nat.lt_succ_self k) le_rfl))
  · simp only [drawAt, dite_eq_right h]
    exact measurable_const

/-- The frozen run with the history-dependent guard is adapted: the state at relative index `m`
and its alive event are measurable at node `k₀ + m`. -/
private theorem record_st {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (r : Run l n Ωs)
    (hguard : ∀ k, MeasurableSet {q : {H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      (Site l → ℝ) | q.2 ∈ respGuardSet' q.1.1 r.E r.γ r.gp.q r.gp.J r.gp.Ac r.gp.KV r.gp.K40
        ((l : ℝ) ^ 2) 40 r.g k})
    (hbase : r.BaseOK) (hz : Measurable[gridPast r.k₀] r.z₀) (m : ℕ) :
    Measurable[gridPast (r.k₀ + m)] (fun ω => (r.st ω m).2) ∧
      MeasurableSet[gridPast (r.k₀ + m)] {ω | (r.st ω m).1 = true} := by
  classical
  induction m with
  | zero => exact ⟨hz, @MeasurableSet.const _ (gridPast (r.k₀ + 0)) (true = true)⟩
  | succ m ih =>
    have hle : gridPast (ι := Site l) (n := n) (Ωs := Ωs) (r.k₀ + m) ≤
        gridPast (r.k₀ + (m + 1)) := gridPast_mono (Nat.le_succ _)
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + (m + 1))
    have hZ : Measurable (fun ω => (r.st ω m).2) := ih.1.mono hle le_rfl
    have hdraw : Measurable (fun ω : GridSpace (Site l) n Ωs => drawAt ω (r.k₀ + m)) :=
      record_drawAt (r.k₀ + m)
    have hH : Measurable fun ω =>
        (⟨r.H0 ω, hbase.2 ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}) :=
      (hbase.1.mono (gridPast_mono (by omega)) le_rfl).subtype_mk
    have hbox : MeasurableSet
        {ω : GridSpace (Site l) n Ωs | ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun y =>
        measurableSet_le (continuous_abs.measurable.comp ((measurable_pi_apply y).comp hdraw))
          measurable_const
    have hgd : MeasurableSet {ω | (r.st ω m).2 ∈ r.guard ω (r.k₀ + m)} :=
      (hH.prodMk hZ) (hguard (r.k₀ + m))
    have hstep : MeasurableSet {ω | (r.st ω m).1 = true ∧ (r.st ω m).2 ∈ r.guard ω (r.k₀ + m) ∧
        ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x} :=
      (hle _ ih.2).inter (hgd.inter hbox)
    have hval : (fun ω => (r.st ω (m + 1)).2) = fun ω =>
        if (r.st ω m).1 = true ∧ (r.st ω m).2 ∈ r.guard ω (r.k₀ + m) ∧
            ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x then
          (r.st ω m).2 + Real.sqrt (r.g.stepVarN r.γ (r.k₀ + m)) • drawAt ω (r.k₀ + m)
        else (r.st ω m).2 := by
      funext ω
      exact apply_ite Prod.snd _ _ _
    have halive : {ω | (r.st ω (m + 1)).1 = true} =
        {ω | (r.st ω m).1 = true ∧ (r.st ω m).2 ∈ r.guard ω (r.k₀ + m) ∧
          ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Run.st, frozenSeq]
      split_ifs with h
      · exact iff_of_true rfl h
      · exact iff_of_false (by simp) h
    refine ⟨?_, halive ▸ hstep⟩
    rw [hval]
    exact Measurable.ite hstep
      (hZ.add (hdraw.const_smul (Real.sqrt (r.g.stepVarN r.γ (r.k₀ + m))))) hZ

/-- The scaled distances of a state of the run depend only on the time. -/
private theorem record_rho_dat {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (r : Run l n Ωs) (j : ℕ) (ω : GridSpace (Site l) n Ωs) (x z : Site l) :
    (r.dat ω j).rho x z = (torusDist x z : ℝ) * Real.sqrt (remVar r.γ (r.t j) / (1 / r.γ)) := by
  simp only [Run.dat, stateData', RespData.rho, RespData.h]

/-- The tests of the common stop as a conjunction. -/
private theorem record_nodeOK_iff {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (L : Leg l n Ωs) (c : LegLow) (S : LegStop)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) :
    L.NodeOK c S ω j ↔ (L.st ω j).1 = true ∧ (L.st ω j).2 ∈ L.guard ω (L.k₀ + j) ∧
      (∀ i ∈ c.low, (L.dat ω j).J i ≤ S.Hc i) ∧
      MatrixBounds S.sc (L.dat ω j) (L.t j) (L.Gs j) ∧
      LocalTestsOn (cutRects L.cut) S.sc (L.dat ω j) (L.t j) S.C₀ 1 ∧
      (∀ x z, ‖(L.dat ω j).G x z‖ + 1 / (L.dat ω j).y x ≤ Real.exp L.p) ∧
      (∀ I, S.mlo ≤ (L.Gs j).cellMass (L.dat ω j).mass I ∧
        (L.Gs j).cellMass (L.dat ω j).mass I ≤ S.mhi) ∧
      (∀ i ≤ j, MassPair (L.dat ω i) (L.dat ω j) (L.t i) (L.t j) S.η₀) ∧
      (∀ i ≤ j, L.t j - L.t i ≤ S.D₁ →
        WindowComp S.sc (L.dat ω i) (L.dat ω j) (L.t i) (L.t j)) ∧
      (∀ i ∈ c.low, Shell (L.dat ω j) S.Csh i (S.Hc i)) ∧
      ∀ w ∈ S.W, Compact (L.dat ω j) (L.Gs j) (1 / 24) S.Cε w (S.Rst w) :=
  ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ =>
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ =>
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩⟩

end Meas

/-- Each violation of the tests of the common stop is measurable at its node, §15.2
[sub:continuation-2]. -/
theorem Leg.nodeOK_measurable {c : LegLow} {ε N0 AF D : ℝ} {l : ℕ} [NeZero l] {n : ℕ}
    {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] (L : Leg l n Ωs) (S : LegStop)
    (h : L.Adm c ε N0 AF D) (j : ℕ) :
    MeasurableSet[gridPast (L.k₀ + j)] {ω | ¬ L.NodeOK c S ω j} := by
  have hγ : 0 < L.γ := h.grid.1
  obtain ⟨-, hroot, hG⟩ := rootField_smooth' (l := l) L.E L.γ hγ
  have hguard := stopRun_guard_measurable (l := l) L.E L.γ hγ L.gp.q L.gp.J L.gp.Ac L.gp.KV
    L.gp.K40 ((l : ℝ) ^ 2) 40 L.g
  have hbase := h.base
  have hz := h.meas_z
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (L.k₀ + j)
  have hH : Measurable fun ω =>
      (⟨L.H0 ω, hbase.2 ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}) :=
    (hbase.1.mono (gridPast_mono (by omega)) le_rfl).subtype_mk
  have hZ : ∀ i ≤ j, Measurable fun ω => (L.st ω i).2 := fun i hi =>
    (record_st L.toRun hguard hbase hz i).1.mono (gridPast_mono (by omega)) le_rfl
  have hq : ∀ i ≤ j, Measurable fun ω => ((⟨L.H0 ω, hbase.2 ω⟩ :
      {H : Matrix (Site l) (Site l) ℂ // RealSym H}), ((L.st ω i).2, L.t i)) :=
    fun i hi => hH.prodMk ((hZ i hi).prodMk measurable_const)
  have hD : ∀ i ≤ j, Measurable (fun ω => (L.dat ω i).m) ∧
      Measurable (fun ω => (L.dat ω i).β) ∧ Measurable (fun ω => (L.dat ω i).G) ∧
      Measurable (fun ω => (L.dat ω i).ν) := by
    intro i hi
    have h1 := hG.comp (hq i hi)
    have h2 := hroot.comp (hq i hi)
    have h3 : Measurable fun _ : GridSpace (Site l) n Ωs => 1 / L.γ := measurable_const
    have h4 : Measurable fun _ : GridSpace (Site l) n Ωs => remVar L.γ (L.t i) :=
      measurable_const
    exact ⟨h3, h4, h1, h2⟩
  have hDj := hD j le_rfl
  have hρ := record_rho_dat L.toRun j
  have halive : Measurable fun ω => (L.st ω j).1 = true :=
    measurableSet_setOfPred.1 (record_st L.toRun hguard hbase hz j).2
  have hgd : Measurable fun ω => (L.st ω j).2 ∈ L.guard ω (L.k₀ + j) :=
    measurableSet_setOfPred.1 ((hH.prodMk (hZ j le_rfl)) (hguard (L.k₀ + j)))
  have hceil : Measurable fun ω => ∀ i ∈ c.low, (L.dat ω j).J i ≤ S.Hc i :=
    Measurable.forall fun i => Measurable.forall fun _ => measurableSet_setOfPred.1
      (measurableSet_le (record_meas_J hDj i) measurable_const)
  have hcap : Measurable fun ω => ∀ x z,
      ‖(L.dat ω j).G x z‖ + 1 / (L.dat ω j).y x ≤ Real.exp L.p := by
    refine Measurable.forall fun x => Measurable.forall fun z => ?_
    have h1 := hDj.2.2.1.eval_matrix (i := x) (j := z)
    have h2 := hDj.2.2.2.eval (a := x)
    simp only [RespData.y]
    fun_prop
  have hcell : Measurable fun ω => ∀ I, S.mlo ≤ (L.Gs j).cellMass (L.dat ω j).mass I ∧
      (L.Gs j).cellMass (L.dat ω j).mass I ≤ S.mhi := by
    refine Measurable.forall fun I => ?_
    have h1 : Measurable fun ω => (L.Gs j).cellMass (L.dat ω j).mass I := by
      unfold Spatial.CellGrid.cellMass
      refine Finset.measurable_sum _ fun a _ => ?_
      exact Measurable.ite (MeasurableSet.const _) (record_meas_mass hDj a) measurable_const
    fun_prop
  have hpair : Measurable fun ω => ∀ i ≤ j,
      MassPair (L.dat ω i) (L.dat ω j) (L.t i) (L.t j) S.η₀ :=
    Measurable.forall fun i => Measurable.forall fun hi =>
      record_meas_massPair (hD i hi) hDj _ _ _
  have hwin : Measurable fun ω => ∀ i ≤ j, L.t j - L.t i ≤ S.D₁ →
      WindowComp S.sc (L.dat ω i) (L.dat ω j) (L.t i) (L.t j) :=
    Measurable.forall fun i => Measurable.forall fun hi => measurable_const.imp
      (record_meas_windowComp S.sc (hD i hi).2.2.2 hDj.2.2.2 _ _)
  have hshell : Measurable fun ω => ∀ i ∈ c.low, Shell (L.dat ω j) S.Csh i (S.Hc i) :=
    Measurable.forall fun i => Measurable.forall fun _ => record_meas_shell hρ _ _ _ hDj
  have hcomp : Measurable fun ω => ∀ w ∈ S.W,
      Compact (L.dat ω j) (L.Gs j) (1 / 24) S.Cε w (S.Rst w) :=
    measurableSet_setOfPred.1 (by
      simp only [Set.ofPred_forall]
      exact Finset.measurableSet_biInter _ fun w _ =>
        measurableSet_setOfPred.2 (record_meas_compact hρ _ _ _ _ _ hDj))
  simp only [record_nodeOK_iff]
  exact measurableSet_setOfPred.2 (halive.and (hgd.and (hceil.and
    ((record_meas_matrixBounds S.sc _ _ hDj).and ((record_meas_localOn _ S.sc _ _ _ hDj).and
      (hcap.and (hcell.and (hpair.and (hwin.and (hshell.and hcomp)))))))))).not

/-- The first contact is a stopping index at most `n_T`, and every test holds before it, §15.2
[sub:continuation-2]. -/
theorem Leg.tau_stop {c : LegLow} {ε N0 AF D : ℝ} {l : ℕ} [NeZero l] {n : ℕ}
    {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] (L : Leg l n Ωs) (S : LegStop)
    (h : L.Adm c ε N0 AF D) :
    L.IsStop (L.tau c S) ∧ (∀ ω, L.tau c S ω ≤ L.nT) ∧
      (∀ ω j, j < L.tau c S ω → L.NodeOK c S ω j) ∧
      ∀ ω, L.NodeOK c S ω (L.tau c S ω) → L.tau c S ω = L.nT := by
  have hle : ∀ ω, L.tau c S ω ≤ L.nT := fun ω => firstBad_le _ _ ω
  refine ⟨⟨fun j => ?_, fun ω => ?_⟩, hle, fun ω j hj => ?_, fun ω hω => ?_⟩
  · exact firstBad_measurable gridPast gridPast_mono _ L.nT L.k₀
      (fun i => L.nodeOK_measurable S h i) j
  · exact (Nat.add_le_add_left (hle ω) _).trans h.nodes
  · by_contra hbad
    have h1 : L.tau c S ω ≤ j :=
      (firstBad_le_iff _ _ ω j).2 (Or.inr ⟨j, le_rfl, (hj.trans_le (hle ω)).le, hbad⟩)
    omega
  · rcases (firstBad_le_iff (fun j ω => ¬ L.NodeOK c S ω j) L.nT ω (L.tau c S ω)).1 le_rfl with
      h1 | ⟨i, hi, hiT, hbad⟩
    · exact le_antisymm (hle ω) h1
    · have h2 : L.tau c S ω ≤ i := (firstBad_le_iff _ _ ω i).2 (Or.inr ⟨i, le_rfl, hiT, hbad⟩)
      exact absurd (le_antisymm hi h2 ▸ hω) hbad

end AndersonEdge
