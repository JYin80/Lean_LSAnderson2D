module

public import AndersonEdge.Discard.Late
public import AndersonEdge.Discard.Trace
public import AndersonEdge.Growth.Evolution
public import AndersonEdge.Growth.Retained
public import AndersonEdge.Growth.StartAt

/-!
# One candidate along the evolution

§38.4 [sub:growth-4]: the record of a candidate of §38.1 [sub:growth-1] on an observed evolution,
the discarded change on one interval by (37.4) [eq:L25], and the chain of the changes of `Z` with
(38.6) [eq:L32] up to a late test. -/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Growth Anderson2D.Return
  Anderson2D.Probe Anderson2D.Resp Anderson2D.TwoGauss

noncomputable section

namespace AndersonEdge

/-- A candidate of §38.1 [sub:growth-1] on an evolution: `N` boxes with their weights and one real
scalar, known at `s_w`; the site of every box on every interval; the cover used on the interval `k`,
which is known at the preceding observation; the sites of the candidate and its enlargement; and the
event that the candidate survives through an observation. -/
structure GrowthCand (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) where
  /-- The number of labels; no bound uses it. -/
  N : ℕ
  /-- The scalar. -/
  g : ℝ
  /-- The weights. -/
  w : GridSpace (Site l) n Ωs → Fin N → ℝ
  /-- The site of each label on each interval. -/
  x : ℕ → GridSpace (Site l) n Ωs → Fin N → Site l
  /-- The bound of the number of parts of the cover used on each interval. -/
  m : ℕ → ℕ
  /-- The part of each label in the cover used on each interval. -/
  pt : ∀ k, GridSpace (Site l) n Ωs → Fin N → Fin (m k)
  /-- The sites of the candidate and of its prescribed enlargement. -/
  nbhd : GridSpace (Site l) n Ωs → Finset (Site l)
  /-- The candidate survives through the start of an interval. -/
  alive : ℕ → Set (GridSpace (Site l) n Ωs)

namespace GrowthCand

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
  (Y : GrowthCand l n Ωs) (V : Evo l n Ωs)

/-- The hypotheses on a candidate: every object is known when it is used, the weights are those of
`LabelFam` with the constant `C₁`, the sites are distinct, and the parts used on the interval `k +
1` have the diameter of (34.6) [eq:L19] at the preceding observation. -/
structure Ok (C₁ u : ℝ) : Prop where
  /-- The weights are known at `s_w`. -/
  meas_w : Measurable[gridPast (V.node 0)] Y.w
  /-- The sites of an interval are known at its start. -/
  meas_x : ∀ k < V.K, Measurable[gridPast (V.node k)] (Y.x k)
  /-- The cover of the next interval is known at the start of an interval. -/
  meas_pt : ∀ k, k + 1 < V.K → Measurable[gridPast (V.node k)] (Y.pt (k + 1))
  /-- The survival is known at the observation. -/
  meas_alive : ∀ k < V.K, MeasurableSet[gridPast (V.node k)] (Y.alive k)
  /-- A candidate that is dropped stays dropped. -/
  anti : ∀ k, k + 1 < V.K → Y.alive (k + 1) ⊆ Y.alive k
  /-- The weights and the scalar. -/
  fam : ∀ ω ∈ Y.alive 0, LabelFam C₁ u (Y.w ω) Y.g
  /-- The sites are distinct and belong to the enlargement. -/
  sites : ∀ k < V.K, ∀ ω ∈ Y.alive k, Function.Injective (Y.x k ω) ∧ ∀ j, Y.x k ω j ∈ Y.nbhd ω
  /-- The scaled diameter of the parts of the cover; the side of a tile is a power of `u` that is
  fixed with the path. -/
  diam : ∀ k, k + 1 < V.K → ∀ ω ∈ Y.alive k, ∀ j j', Y.pt (k + 1) ω j = Y.pt (k + 1) ω j' →
    Real.exp (-V.X / 2) * Anderson2D.torusDist (Y.x k ω j) (Y.x k ω j') ≤
      u ^ C₁ * Real.exp (12 * V.o k)
  /-- The number of parts. -/
  parts : ∀ k, 1 ≤ k → k < V.K → (Y.m k : ℝ) ≤ u

/-- The matrix `Z` at the end of the interval `k`. -/
def Zm (ω : GridSpace (Site l) n Ωs) (k : ℕ) : Matrix (Fin Y.N) (Fin Y.N) ℂ :=
  weightA (Y.w ω) ((V.dm ω k).G.submatrix (Y.x k ω) (Y.x k ω))

/-- The condition at the observation `k + 1`, §38.3 [sub:growth-3]: at the index `jI` of `i` the
change (38.5) [eq:L31], and at every other observation a return with unchanged sites. -/
def Jump (u : ℝ) (jI : ℕ) (ω : GridSpace (Site l) n Ωs) (k : ℕ) : Prop :=
  if k + 1 = jI then
    InsStep (V.dm ω k) (V.dp ω (k + 1)) (Y.w ω) (Y.x k ω) (Y.x (k + 1) ω) (Lower.listCost u / 1000)
      (Real.exp (-(Lower.listCost u / 40)))
  else Y.x (k + 1) ω = Y.x k ω ∧
    RetStep (V.dm ω k) (V.dp ω (k + 1)) (Y.w ω) (Y.x k ω)
      (Real.exp (-(Real.exp (V.o (k + 1)) / 24)))

/-- The realizations on which Lemma 26 [lem:volume] is stated for the test at the end of the
interval `K' − 1`: the candidate survives, the guards hold on all intervals, (33.4) [eq:L14] holds
at `s_w`, and every jump is small for `Z` and at the sites of the enlargement. -/
structure Path (Q : EvoPar) (B₀ u : ℝ) (jI K' : ℕ) (ω : GridSpace (Site l) n Ωs) : Prop where
  /-- The candidate survives. -/
  alive : ∀ k < K', ω ∈ Y.alive k
  /-- The guards. -/
  run : ∀ k < K', V.Run Q ω k
  /-- (33.4) [eq:L14] at `s_w`. -/
  init : smoothTrace (cenA (Y.w ω) ((V.dp ω 0).G.submatrix (Y.x 0 ω) (Y.x 0 ω)) Y.g) +
    diagSum (cenA (Y.w ω) ((V.dp ω 0).G.submatrix (Y.x 0 ω) (Y.x 0 ω)) Y.g) ≤ u ^ (1.2 : ℝ)
  /-- The changes at the observations. -/
  jump : ∀ k, k + 1 < K' → Y.Jump V u jI ω k
  /-- The jumps at the sites. -/
  site : ∀ y ∈ Y.nbhd ω, ∀ z ∈ Y.nbhd ω, V.SiteJumps B₀ u ω (K' - 1) y z

end GrowthCand

/-- The projection used on the interval `k + 1`, §38.3 [sub:growth-3]: the leading projections of
the cover known at the observation `k`, at the end of the interval `k`, for the sites of that
interval. -/
def GrowthCand.proj {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (Y : GrowthCand l n Ωs) (V : Evo l n Ωs) (c₁ a : ℝ)
    (Pr : ∀ N : ℕ, ℝ → Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ)
    (ω : GridSpace (Site l) n Ωs) (k : ℕ) :
    Matrix (Fin Y.N × Fin (Y.m (k + 1))) (Fin Y.N × Fin (Y.m (k + 1))) ℝ :=
  coverProj (Pr Y.N (Real.exp (-(c₁ * (a * V.o (k + 1)))))) (V.dm ω k)
    (pointCols (Y.w ω) (Y.x k ω)) (Y.pt (k + 1) ω)

/-- The discarded map `V = X⁺(I − P)` at the start of the interval `k + 1`, §38.3 [sub:growth-3]:
the updated sites of the labels, and the projection of the interval `k`. -/
def GrowthCand.disc {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (Y : GrowthCand l n Ωs) (V : Evo l n Ωs) (c₁ a : ℝ)
    (Pr : ∀ N : ℕ, ℝ → Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ)
    (ω : GridSpace (Site l) n Ωs) (k : ℕ) : Matrix (Site l) (Fin Y.N × Fin (Y.m (k + 1))) ℝ :=
  discCols (Y.w ω) (Y.x (k + 1) ω) (Y.pt (k + 1) ω) (Y.proj V c₁ a Pr ω k)

/-! ### Tools on the nodes and the columns -/

section Tools

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The start of an interval is not after its end, which is the start of the next interval. -/
private theorem candidate_node {Q : EvoPar} {V : Evo l n Ωs} {ε N0 AF D cst u : ℝ}
    (h : V.Ok Q ε N0 AF D cst u) {k : ℕ} (hk : k + 1 < V.K) :
    V.node k ≤ (V.L (V.lg k)).k₀ + V.b k ∧ (V.L (V.lg k)).k₀ + V.b k = V.node (k + 1) := by
  obtain ⟨-, hab, -⟩ := h.interval k (by omega)
  unfold Evo.node
  rcases h.link k hk with ⟨h1, h2⟩ | ⟨-, h2, h3, h4, -⟩
  · rw [h1, h2]; omega
  · rw [h3, h4]; omega

omit [NeZero l] in
/-- An entry `√w_j` at the site of the label `j`, under a condition on its part, is a measurable
function of the weights, the sites and the parts. -/
private theorem candidate_entry {Ω : Type*} {_ : MeasurableSpace Ω} {N m : ℕ} {w : Ω → Fin N → ℝ}
    {x : Ω → Fin N → Site l} {pt : Ω → Fin N → Fin m} (hw : Measurable w) (hx : Measurable x)
    (hpt : Measurable pt) (α : Fin m) (y : Site l) (j : Fin N) :
    Measurable fun ω => if pt ω j = α then pointCols (w ω) (x ω) y j else 0 := by
  have h1 : Measurable fun ω => w ω j := (measurable_pi_apply j).comp hw
  have h2 : Measurable fun ω => x ω j := (measurable_pi_apply j).comp hx
  have h3 : Measurable fun ω => pt ω j := (measurable_pi_apply j).comp hpt
  have e2 : MeasurableSet {ω | y = x ω j} := by
    simpa only [Set.preimage, Set.mem_singleton_iff, eq_comm] using h2 (measurableSet_singleton y)
  have e3 : MeasurableSet {ω | pt ω j = α} := h3 (measurableSet_singleton α)
  simp only [pointCols, Matrix.of_apply]
  exact Measurable.ite e3 (Measurable.ite e2 h1.sqrt measurable_const) measurable_const

end Tools

/-- The discarded map of an interval is known at its start, §38.4 [sub:growth-4], so that it is an
admissible map in (37.4) [eq:L25]. -/
theorem discMap_past (Q : EvoPar) {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (Y : GrowthCand l n Ωs) (V : Evo l n Ωs)
    {ε N0 AF Dt cst u C₁ : ℝ} (hV : V.Ok Q ε N0 AF Dt cst u) (hY : Y.Ok V C₁ u) (c₁ a : ℝ)
    (Pr : ∀ N : ℕ, ℝ → Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ)
    (hPr : ∀ N θ, Measurable (Pr N θ)) {k : ℕ} (hk : k + 1 < V.K) :
    Measurable[gridPast (V.node (k + 1))] fun ω => Y.disc V c₁ a Pr ω k := by
  obtain ⟨n1, n2⟩ := candidate_node hV hk
  have hk' : k < V.K := by omega
  have hL := (hV.adm k hk').1
  have h0 : V.node 0 ≤ V.node k := by
    clear n1 n2 hL
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      obtain ⟨n1, n2⟩ := candidate_node hV hk'
      exact (ih hk' (by omega)).trans (n2 ▸ n1)
  have hG := ((leg_measurable (V.L (V.lg k)) hL.grid.1 hL.base hL.meas_z).2 (V.b k)).1
  have hw : Measurable[gridPast (V.node (k + 1))] Y.w :=
    hY.meas_w.mono (gridPast_mono (by omega)) le_rfl
  have hx : Measurable[gridPast (V.node (k + 1))] (Y.x k) :=
    (hY.meas_x k hk').mono (gridPast_mono (by omega)) le_rfl
  have hx' := hY.meas_x (k + 1) hk
  have hpt : Measurable[gridPast (V.node (k + 1))] (Y.pt (k + 1)) :=
    (hY.meas_pt k hk).mono (gridPast_mono (by omega)) le_rfl
  rw [n2] at hG
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (V.node (k + 1))
  have hg : ∀ x y, Measurable fun ω => ((V.dm ω k).G x y).im := fun x y =>
    Complex.measurable_im.comp ((measurable_pi_apply y).comp ((measurable_pi_apply x).comp hG))
  have hP : ∀ α, Measurable fun ω => Pr Y.N (Real.exp (-(c₁ * (a * V.o (k + 1)))))
      ((partCols (pointCols (Y.w ω) (Y.x k ω)) (Y.pt (k + 1) ω) α)ᵀ * (V.dm ω k).G.map Complex.im *
        partCols (pointCols (Y.w ω) (Y.x k ω)) (Y.pt (k + 1) ω) α) := fun α => by
    refine (hPr _ _).comp (measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, partCols,
      Matrix.of_apply]
    exact Finset.measurable_sum _ fun x _ => (Finset.measurable_sum _ fun y _ =>
      (candidate_entry hw hx hpt α y i).mul (hg y x)).mul (candidate_entry hw hx hpt α x j)
  refine measurable_pi_iff.2 fun y => measurable_pi_iff.2 fun p => ?_
  simp only [GrowthCand.disc, GrowthCand.proj, discCols, coverProj, padCols, Matrix.mul_apply,
    Matrix.of_apply, Matrix.sub_apply, blockDiagonal_apply]
  refine Finset.measurable_sum _ fun q _ =>
    (candidate_entry hw hx' hpt q.2 y q.1).mul (measurable_const.sub ?_)
  split_ifs with h
  · exact (measurable_pi_apply p.1).comp ((measurable_pi_apply q.1).comp (hP q.2))
  · exact measurable_const

/-- The outcome of the tests of a candidate through the end of the interval `K' − 1`, §38.4
[sub:growth-4]: (38.4) [eq:L30] at `s₀`, the projection at every observation, and the discarded
change on every interval. -/
structure GrowthCand.Good {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (Y : GrowthCand l n Ωs) (V : Evo l n Ωs) (c₁ a : ℝ)
    (Pr : ∀ N : ℕ, ℝ → Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ) (u : ℝ) (jI K' : ℕ)
    (ω : GridSpace (Site l) n Ωs) : Prop where
  /-- The smooth trace at `s₀`. -/
  trace : smoothTrace (cenA (Y.w ω) ((V.dm ω 0).G.submatrix (Y.x 0 ω) (Y.x 0 ω)) Y.g) ≤
    2 * u ^ (1.3 : ℝ)
  /-- The absolute diagonal at `s₀`. -/
  diag : diagSum (cenA (Y.w ω) ((V.dm ω 0).G.submatrix (Y.x 0 ω) (Y.x 0 ω)) Y.g) ≤
    2 * u ^ (1.3 : ℝ)
  /-- The rank and the discarded trace of the projection. -/
  proj : ∀ k, k + 1 < K' → ProjGood (V.dm ω k) (pointCols (Y.w ω) (Y.x k ω)) (Y.pt (k + 1) ω)
    (Y.proj V c₁ a Pr ω k) (Y.m (k + 1) * (a * u))
    (Y.m (k + 1) * Real.exp (-(c₁ * (a * V.o (k + 1)) / 2)))
  /-- The discarded change. -/
  disc : ∀ k, k + 1 < K' →
    errSize (gramMat (V.dm ω (k + 1)) (Y.disc V c₁ a Pr ω k) -
      gramMat (V.dp ω (k + 1)) (Y.disc V c₁ a Pr ω k)) ≤
        Real.exp (-(growGam c₁ a * obsScale u jI V.o (k + 1) / 2))

/-! ### Tools for the legs of the evolution -/

/-- A bound for finitely many real numbers. -/
private theorem candidate_max (H : ℕ) (f : ℕ → ℝ) : ∃ M : ℝ, 0 < M ∧ ∀ h ≤ H, f h ≤ M := by
  refine ⟨(∑ h ∈ Finset.range (H + 1), |f h|) + 1, by positivity, fun h hh => ?_⟩
  have h1 := Finset.single_le_sum (f := fun h => |f h|) (fun i _ => abs_nonneg _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hh))
  have h2 := le_abs_self (f h)
  linarith

/-- A positive lower bound for finitely many positive numbers. -/
private theorem candidate_min (H : ℕ) (f : ℕ → ℝ) (hf : ∀ h ≤ H, 0 < f h) :
    ∃ m : ℝ, 0 < m ∧ ∀ h ≤ H, m ≤ f h := by
  obtain ⟨M, hM, h⟩ := candidate_max H fun h => 1 / f h
  refine ⟨1 / M, one_div_pos.2 hM, fun k hk => ?_⟩
  rw [one_div_le hM (hf k hk)]
  exact h k hk

/-- The ratios (38.3) [eq:L29] weaken when `ε₂` grows. -/
private theorem candidate_ratios {ε ε' γ B v p u : ℝ} (h : StartRatios ε γ B v p u) (h0 : 0 < ε)
    (hε : ε ≤ ε') (hB : 0 ≤ B) : StartRatios ε' γ B v p u where
  large := (one_div_le_one_div_of_le h0 hε).trans h.large
  length := h.length.trans (mul_le_mul_of_nonneg_right hε (by positivity))
  square := h.square.trans (mul_le_mul_of_nonneg_right hε (by positivity))
  poly := h.poly
  size := h.size

section Legs

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The size of a leg is positive. -/
private theorem candidate_size_pos {c : LegLow} {ε N0 AF D : ℝ} {L : Leg l n Ωs}
    (h : L.Adm c ε N0 AF D) : 0 < L.uSize := by
  unfold Leg.uSize; exact one_div_pos.2 h.grid.1

/-- The size of a leg is at least one. -/
private theorem candidate_one_le {c : LegLow} {ε N0 AF D : ℝ} {L : Leg l n Ωs}
    (h : L.Adm c ε N0 AF D) : 1 ≤ L.uSize := by
  unfold Leg.uSize; rw [le_div_iff₀ h.grid.1, one_mul]; exact h.grid.2.1

/-- The sizes of a leg weaken when `ε` grows and `N₀` decreases. -/
private theorem candidate_adm {c : LegLow} {ε ε' N0 N0' AF D : ℝ} {L : Leg l n Ωs}
    (h : L.Adm c ε N0 AF D) (hε : ε ≤ ε') (hN : N0' ≤ N0) : L.Adm c ε' N0' AF D := by
  have hp : 0 ≤ L.p := by linarith [h.one_le_p]
  obtain ⟨a1, a2, a3, a4, a5⟩ := h.grid
  exact { h with
    grid := ⟨a1, a2, a3, hN.trans a4, a5⟩
    p_small := h.p_small.trans (mul_le_mul_of_nonneg_right hε (candidate_size_pos h).le)
    log_small := h.log_small.trans (mul_le_mul_of_nonneg_right hε hp)
    bi_small := ⟨h.bi_small.1, h.bi_small.2.trans (mul_le_mul_of_nonneg_right hε hp)⟩
    bs_small := ⟨h.bs_small.1, h.bs_small.2.trans (mul_le_mul_of_nonneg_right hε hp)⟩
    ei_small := ⟨h.ei_small.1, h.ei_small.2.trans hε⟩ }

/-- The observation times are in `[60 log u, u]`. -/
private theorem candidate_times {Q : EvoPar} {V : Evo l n Ωs} {ε N0 AF D cst u : ℝ}
    (h : V.Ok Q ε N0 AF D cst u) (h60 : 60 * Real.log u ≤ V.o 0) :
    1 ≤ u ∧ ∀ k ≤ V.K, 60 * Real.log u ≤ V.o k ∧ 0 ≤ V.o k ∧ V.o k ≤ u := by
  have hu : 1 ≤ u := (h.adm 0 h.first.1).2.2.1 ▸ candidate_one_le (h.adm 0 h.first.1).1
  have hl : 0 ≤ Real.log u := Real.log_nonneg hu
  have h1 : ∀ k ≤ V.K, 60 * Real.log u ≤ V.o k := by
    intro k
    induction k with
    | zero => exact fun _ => h60
    | succ k ih => intro hk; have := ih (by omega); have := h.times.1 k hk; linarith
  exact ⟨hu, fun k hk => ⟨h1 k hk, by linarith [h1 k hk], h.times.2 k hk⟩⟩

/-- The guards of a leg are guards of the leg up to a node. -/
private theorem candidate_upto_guard {c : LegLow} {S : LegStop} {KV KJ Ce : ℝ} {ν : ℕ}
    (L : Leg l n Ωs) (r : ℕ) {ω : GridSpace (Site l) n Ωs} {j : ℕ}
    (hR : RankGuard c S KV KJ Ce ν L ω j) : RankGuard c S KV KJ Ce ν (L.upto r) ω j := by
  have hrun : (L.upto r).toRun = L.toRun := by simp only [Leg.upto]
  have ht : ∀ i, (L.upto r).t i = L.t i := fun i => by rw [hrun]
  have hst : ∀ i, (L.upto r).st ω i = L.st ω i := fun i => by rw [hrun]
  have hd : ∀ i, (L.upto r).dat ω i = L.dat ω i := fun i => by rw [hrun]
  have hguard : (L.upto r).guard ω = L.guard ω := by rw [hrun]
  have hk : (L.upto r).k₀ = L.k₀ := by rw [hrun]
  have hu : (L.upto r).uSize = L.uSize := by simp only [Leg.uSize, hrun]
  have hel : ∀ i, (L.upto r).el i = L.el i := fun i => by simp only [Leg.el, ht]
  have hGs : (L.upto r).Gs = L.Gs := by simp only [Leg.upto]
  have hcut : (L.upto r).cut = L.cut := by simp only [Leg.upto]
  have hp : (L.upto r).p = L.p := by simp only [Leg.upto]
  have hbi : (L.upto r).bi = L.bi := by simp only [Leg.upto]
  have hN := hR.node
  refine ⟨⟨?alive, ?guard, ?ceil, ?matrix, ?rect, ?cap, ?cells, ?pair, ?window, ?shell,
    ?compact⟩, ?mass, ?moments, ?gap, ?entry⟩
  case alive => rw [hst]; exact hN.alive
  case guard => rw [hst, hguard, hk]; exact hN.guard
  case ceil => rw [hd]; exact hN.ceil
  case matrix => rw [hd, ht, hGs]; exact hN.matrix
  case rect => rw [hcut, hd, ht]; exact hN.rect
  case cap => rw [hd, hp]; exact hN.cap
  case cells => rw [hGs, hd]; exact hN.cells
  case pair => intro i hi; simp only [hd, ht]; exact hN.pair i hi
  case window => intro i hi; simp only [hd, ht]; exact hN.window i hi
  case shell => rw [hd]; exact hN.shell
  case compact => rw [hd, hGs]; exact hN.compact
  case mass => rw [hd]; exact hR.mass
  case moments => rw [hd]; exact hR.moments
  case gap => rw [hd]; exact hR.gap
  case entry => intro x z; rw [hd, hbi, hu, hel]; exact hR.entry x z

end Legs

/-- The discarded change on an interval, §38.4 [sub:growth-4]: from (37.3) [eq:L24] at the start,
`‖Vᵗ(G_{v⁻} − G_{s⁺})V‖_HS` plus the absolute diagonal sum is at most `e^{−γB/2}`, except with
probability `C(1 + u)e^{−cu}`. The map `V` is a function of the past at `s⁺`. -/
theorem interval_disc (Q : EvoPar) (hQ : Q.Ok) (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1) :
    ∃ C cs ε₂ ε : ℝ, 0 < C ∧ 0 < cs ∧ 0 < ε₂ ∧ 0 < ε ∧ ∀ Dt : ℝ, ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF →
    ∃ N0 : ℝ, ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
        (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (V : Evo l n Ωs) (cst u : ℝ),
        V.Ok Q ε N0 AF Dt cst u → 60 * Real.log u ≤ V.o 0 → ∀ k < V.K, ∀ (B : ℝ),
        StartRatios ε₂ γ B (V.o (k + 1)) (pVol l) u → ∀ (ι : Type) [Fintype ι]
        (W : GridSpace (Site l) n Ωs → Matrix (Site l) ι ℝ), Measurable[gridPast (V.node k)] W →
      gridMeasure P {ω | V.Run Q ω k ∧ firstSq (W ω) ≤ u ^ 4 ∧
          zeroOut (V.dp ω k) (W ω) ≤ Real.exp (-(γ * B)) ∧
          Real.exp (-(γ * B / 2)) < errSize (gramMat (V.dm ω k) (W ω) - gramMat (V.dp ω k) (W ω))} ≤
        ENNReal.ofReal (C * (1 + u) * Real.exp (-(cs * u))) := by
  have hν : ∀ h, h ≤ Q.H → 2 ≤ 2 * (Q.S h).k := fun h hh => by
    have := (hQ.legs h hh).2.order.1; omega
  have H := fun h (hh : h ≤ Q.H) => disc_trace Q.KV (max Q.KJ (4 / (Q.S h).δ ^ (4 * (Q.S h).k)))
    (2 * (Q.S h).k) (hν h hh) (Q.S h) (Q.c h).low (hQ.legs h hh).2 γ hγ
  choose! C cs ε₂ ε hC hcs hε₂ hε H using H
  obtain ⟨C', hC', hCm⟩ := candidate_max Q.H C
  obtain ⟨cs', hcs', hcsm⟩ := candidate_min Q.H cs hcs
  obtain ⟨ε₂', hε₂', hε₂m⟩ := candidate_min Q.H ε₂ hε₂
  obtain ⟨ε', hε', hεm⟩ := candidate_min Q.H ε hε
  refine ⟨C', cs', ε₂', ε', hC', hcs', hε₂', hε', fun Dt => ?_⟩
  have H := fun h hh => H h hh (Q.c h) Dt 4
  choose! F H using H
  obtain ⟨F', -, hFm⟩ := candidate_max Q.H F
  refine ⟨F', fun AF hAF => ?_⟩
  have H := fun h hh => H h hh AF ((hFm h hh).trans hAF)
  choose! N H using H
  obtain ⟨N', -, hNm⟩ := candidate_max Q.H N
  refine ⟨N', ?_⟩
  intro l _ n Ωs _ P _ V cst u hV h60 k hk B hB ι _ W hW
  obtain ⟨hh, hab, hbn, hta, htb⟩ := hV.interval k hk
  obtain ⟨hadm, hgp, huS, hp⟩ := hV.adm k hk
  set L := V.L (V.lg k) with hLdef
  have hu : 0 < u := huS ▸ candidate_size_pos hadm
  have hoo : ∀ i < V.K, 0 ≤ V.o i ∧ V.o i ≤ u := fun i hi =>
    ((candidate_times hV h60).2 i hi.le).2
  have hγB : 0 < γ * B := (one_div_pos.2 hε₂').trans_le hB.large
  have hB0 : 0 ≤ B := (pos_of_mul_pos_right hγB hγ.1.le).le
  -- the leg up to `v⁻`
  obtain ⟨up1, up2, up3, up4, up5⟩ := upto_adm L hadm hbn
  have hbu : V.o (k + 1) ≤ u := hV.times.2 (k + 1) hk
  obtain ⟨τ, hτ1, hτ2⟩ := guard_stop (KV := Q.KV) (KJ := Q.KJ) (Ce := Q.Ce) (ν := Q.ν)
    (L.upto (V.b k)) up1 (hQ.legs _ hh).2 hgp
  have hrun : DiscRun (Q.c (V.lg k)) (Q.S (V.lg k)) Q.KV
      (max Q.KJ (4 / (Q.S (V.lg k)).δ ^ (4 * (Q.S (V.lg k)).k))) (2 * (Q.S (V.lg k)).k)
      (ε (V.lg k)) (N (V.lg k)) AF Dt (L.upto (V.b k)) τ (V.a k) Set.univ W :=
    ⟨candidate_adm up1 (hεm _ hh) (hNm _ hh), up4.trans hp, hτ1,
      by simpa only [Leg.upto] using hab, MeasurableSet.univ, by rw [up2]; exact hW⟩
  have hel : (L.upto (V.b k)).t (L.upto (V.b k)).nT - (L.upto (V.b k)).t (V.a k) ≤ V.o (k + 1) := by
    rw [show (L.upto (V.b k)).nT = V.b k by simp only [Leg.upto], up2, hta, htb]
    linarith [(hoo k hk).1]
  have hB' : StartRatios (ε₂ (V.lg k)) γ B (V.o (k + 1)) (L.upto (V.b k)).p
      (L.upto (V.b k)).uSize := by
    rw [up3, up4, huS, hp]; exact candidate_ratios hB hε₂' (hε₂m _ hh) hB0
  have := H (V.lg k) hh l n Ωs P (L.upto (V.b k)) τ (V.a k) Set.univ B (V.o (k + 1)) ι W hrun
    hel hB'
  have hPm : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
    unfold gridMeasure; infer_instance
  rw [measure_univ, mul_one] at this
  refine (measure_mono ?_).trans (this.trans (ENNReal.ofReal_le_ofReal ?_))
  · rintro ω ⟨hr, h1, h2, h3⟩
    have hgu : ∀ i ≤ V.b k, RankGuard (Q.c (V.lg k)) (Q.S (V.lg k)) Q.KV Q.KJ Q.Ce Q.ν
        (L.upto (V.b k)) ω i := fun i hi => candidate_upto_guard L (V.b k) (hr.upto i hi)
    obtain ⟨t1, t2⟩ := hτ2 ω (V.b k) le_rfl hgu
    have hdat : ∀ i, (L.upto (V.b k)).dat ω i = L.dat ω i := fun i => by rw [up2]
    refine ⟨Set.mem_univ ω, ?_, ?_, V.b k, hab, t1, t2, fun hD => ?_⟩
    · rw [up3, huS]; exact h1
    · rw [hdat]; exact h2
    · rw [hdat, hdat] at hD
      exact absurd hD.pair (not_le.2 h3)
  · rw [up3, huS]
    have : Real.exp (-(cs (V.lg k) * u)) ≤ Real.exp (-(cs' * u)) :=
      Real.exp_le_exp.2 (by nlinarith [hcsm _ hh])
    have h1 := hCm _ hh
    have h2 := hC _ hh
    have h3 : 0 ≤ V.o (k + 1) := by
      have := (hoo k hk).1; have := hV.times.1 k hk; linarith
    gcongr

open scoped Matrix.Norms.L2Operator in
/-- The logarithm of `2 + ‖Z‖` before (38.8) [eq:L34], from the entries (38.1) [eq:L28] and the sum
of the weights. -/
private theorem candidate_norm {N : ℕ} {w : Fin N → ℝ} (hw : ∀ j, 0 ≤ w j)
    {C : Matrix (Fin N) (Fin N) ℂ} {Cs u t : ℝ} (hCs : 0 ≤ Cs) (hu : Real.exp 1 ≤ u)
    (hs : ∑ j, w j ≤ u ^ (1.1 : ℝ))
    (hB : ∀ i j, Real.log (2 + ‖C i j‖) ≤ Cs * (1 + Real.log u + √t)) :
    Real.log (2 + ‖weightA w C‖) ≤ (Cs + 3) * (1 + Real.log u + √t) := by
  have hu0 : 0 < u := (Real.exp_pos 1).trans_le hu
  have hl : 1 ≤ Real.log u := (Real.le_log_iff_exp_le hu0).2 hu
  set A := Cs * (1 + Real.log u + √t) with hA
  have hA0 : 0 ≤ A := by positivity
  have h1 := (weightA_norm hw (C := C) (B := Real.exp A) (fun i j => by
    have h0 : (0 : ℝ) < 2 + ‖C i j‖ := by positivity
    have := (Real.log_le_iff_le_exp h0).1 (hB i j)
    linarith) (Real.exp_pos _).le).1
  have h2 : ‖weightA w C‖ ≤ Real.exp (A + 1.1 * Real.log u) := by
    refine h1.trans ?_
    rw [Real.exp_add]
    refine mul_le_mul_of_nonneg_left (hs.trans ?_) (Real.exp_pos _).le
    rw [Real.rpow_def_of_pos hu0]; exact Real.exp_le_exp.2 (by linarith)
  rw [Real.log_le_iff_le_exp (by positivity)]
  have h3 : (1 : ℝ) ≤ Real.exp (A + 1.1 * Real.log u) := Real.one_le_exp (by positivity)
  have h4 : (3 : ℝ) ≤ Real.exp 2 := by
    have := Real.add_one_le_exp (2 : ℝ); linarith
  calc 2 + ‖weightA w C‖ ≤ Real.exp 2 * Real.exp (A + 1.1 * Real.log u) := by nlinarith
    _ = Real.exp (2 + (A + 1.1 * Real.log u)) := (Real.exp_add _ _).symm
    _ ≤ _ := by
        refine Real.exp_le_exp.2 ?_
        have := Real.sqrt_nonneg t
        have : (Cs + 3) * (1 + Real.log u + √t) = A + 3 * (1 + Real.log u + √t) := by rw [hA]; ring
        rw [this]; nlinarith

/-- The realization of one candidate up to a test, §38.4 [sub:growth-4]: with the projections and
the discarded changes on every interval, (38.4) [eq:L30] at `s₀` and (38.1) [eq:L28] on the label
sites, the matrices at the ends of the intervals form a chain with the retained ranks `2um_s`, the
logarithms of (38.8) [eq:L34], and the errors of (38.6) [eq:L32]. -/
theorem cand_chain (Q : EvoPar) (C₁ B₀ c₁ a Cs C₀ R : ℝ) (hc : 0 < c₁ * a) (ha : 0 ≤ a ∧ a ≤ 1)
    (hCs : 0 ≤ Cs) (hR : 2 ≤ R) (hC : 61 * R ≤ C₀) : ∃ u₀ : ℝ, 1 ≤ u₀ ∧
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (V : Evo l n Ωs) (Y : GrowthCand l n Ωs) (ε N0 AF Dt cst u : ℝ) (τ : ℕ → ℝ) (jI jT K' : ℕ)
      (Pr : ∀ N : ℕ, ℝ → Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ)
      (ω : GridSpace (Site l) n Ωs), u₀ ≤ u → V.Ok Q ε N0 AF Dt cst u → Y.Ok V C₁ u →
      Lower.RoundedTimes u τ → ObsTimes u C₀ R τ jI jT V.o → V.K ≤ obsLast jT → 1 ≤ K' → K' ≤ V.K →
      Y.Path V Q B₀ u jI K' ω → Y.Good V c₁ a Pr u jI K' ω →
      (∀ k < K', ∀ i j, SiteBound Cs u (V.o (k + 1)) (V.dp ω 0) (V.dm ω k) (Y.x k ω i)
        (Y.x k ω j)) →
        RetChain (Y.w ω) Y.g (2 * u ^ (1.3 : ℝ)) (K' - 1) (Y.Zm V ω)
          (fun h => 2 * (u * Y.m (h + 1)))
          (fun h => (Cs + 3) * (1 + Real.log u + √(V.o (h + 2))))
          (fun h => Real.exp (-(growGam c₁ a * obsScale u jI V.o (h + 1) / 2)) +
            if h + 1 = jI then Real.exp (-(Lower.listCost u / 40))
            else Real.exp (-(Real.exp (V.o (h + 1)) / 24))) := by
  have hγ : 0 < growGam c₁ a := lt_min (by positivity) (by norm_num)
  obtain ⟨u₁, -, H1⟩ := labelFam_small C₁
  obtain ⟨u₂, -, H2⟩ := obs_errors C₀ R (growGam c₁ a) (1 / 32) hR hC hγ (by norm_num)
  refine ⟨max 1 (max (Real.exp 1) (max u₁ u₂)), le_max_left _ _, ?_⟩
  intro l _ n Ωs _ V Y ε N0 AF Dt cst u τ jI jT K' Pr ω hu hV hY hτ ho hK h1 h2 hp hg hs
  simp only [max_le_iff] at hu
  obtain ⟨hu0, hue, hu1, hu2⟩ := hu
  have hfam := hY.fam ω (hp.alive 0 h1)
  have hw : ∀ j, 0 ≤ Y.w ω j := fun j => (hfam.pos j).le
  have hu13 : (1 : ℝ) ≤ u ^ (1.3 : ℝ) := Real.one_le_rpow hu0 (by norm_num)
  obtain ⟨hs1, hs2⟩ := H1 u hu1 _ _ _ hfam
  refine ⟨⟨by linarith, hw, hg.trace, hg.diag, hs1, by linarith⟩, ?_, ?_, ?_⟩
  · intro h hh
    have hk : h + 1 < K' := by omega
    have hP := (hg.proj h hk)
    obtain ⟨K, E, hKE, hKr, hE⟩ := split_change (V.dp ω (h + 1)) (V.dm ω (h + 1))
      (pointCols (Y.w ω) (Y.x (h + 1) ω)) (Y.pt (h + 1) ω) (Y.proj V c₁ a Pr ω h) hP.proj
    have g1 := (pointCols_gram (V.dm ω (h + 1)) hw (Y.x (h + 1) ω)).1
    have g2 := (pointCols_gram (V.dp ω (h + 1)) hw (Y.x (h + 1) ω)).1
    set J : Matrix (Fin Y.N) (Fin Y.N) ℂ :=
      weightA (Y.w ω) ((V.dp ω (h + 1)).G.submatrix (Y.x (h + 1) ω) (Y.x (h + 1) ω)) - Y.Zm V ω h
      with hJ
    refine ⟨K, E + J, ?_, ?_, ?_⟩
    · rw [g1, g2] at hKE
      have : Y.Zm V ω (h + 1) = (K + E) + weightA (Y.w ω)
        ((V.dp ω (h + 1)).G.submatrix (Y.x (h + 1) ω) (Y.x (h + 1) ω)) := by
        rw [← hKE]; simp [GrowthCand.Zm]
      rw [this, hJ]; abel
    · have h3 := hP.rank
      have h4 : (K.rank : ℝ) ≤ 2 * (Y.proj V c₁ a Pr ω h).rank := by exact_mod_cast hKr
      have h5 : (Y.m (h + 1) : ℝ) * (a * u) ≤ u * Y.m (h + 1) := by
        have : 0 ≤ (Y.m (h + 1) : ℝ) * u := by positivity
        nlinarith [ha.2]
      linarith
    · refine (errSize_rules E J (Function.Embedding.refl _)).2.1.trans (add_le_add ?_ ?_)
      · exact hE.trans (hg.disc h hk)
      · have hj := hp.jump h hk
        unfold GrowthCand.Jump at hj
        split_ifs at hj ⊢ with hI
        · exact hj.change
        · obtain ⟨hx, hj⟩ := hj
          have := hj.change
          rw [hJ, hx]; exact this
  · intro h hh
    exact candidate_norm hw hCs hue hfam.total fun i j => (hs (h + 1) (by omega) i j).entry
  · refine le_trans ?_ (H2 u hu2 τ jI jT V.o hτ ho)
    rw [Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_comm 1]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
      fun i _ _ => ?_
    split_ifs <;> positivity

end AndersonEdge
