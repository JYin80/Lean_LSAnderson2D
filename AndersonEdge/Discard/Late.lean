module

public import AndersonEdge.Discard.PairDecay
public import AndersonEdge.Discard.Start
public import AndersonEdge.Discard.Trace
public import AndersonEdge.Response.Rank
public import AndersonEdge.Response.Schedule
public import AndersonEdge.Discard.LateNumbers

/-!
# Higher derivatives from one earlier projection

(37.6) [eq:L27] at the end of a late leg: for a map known at the projection time `s = δt` that
satisfies (37.5) [eq:L26], and for the direct sum of the maps `W_α(1 − P_α)` with the projections of
Lemma 25 [lem:rank] at `s`. All numbers of columns come after the constants.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Probe Anderson2D.Resp

noncomputable section

namespace AndersonEdge

/-- The hypotheses of §37.3 [sub:discard-3] on a leg from the elapsed time `r` to `t`, with the
projection node `js` at the elapsed time `s` between `δt` and `δt + 1`. -/
structure LateRun (c : LegLow) (S : LegStop) (ε N0 AF Dt ε₁ a₀ δ r X a s t : ℝ) {l : ℕ} [NeZero l]
    {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] (L : Leg l n Ωs) (js : ℕ) :
    Prop where
  /-- The sizes of the leg. -/
  adm : L.Adm c ε N0 AF Dt
  /-- The constants of the stop fit the low orders of the leg. -/
  low : S.Ok c.low
  /-- The parameters of the guard. -/
  gp_eq : L.gp = S.gp
  /-- `p = 1 + log L²`. -/
  volume : L.p = pVol l
  /-- The clock at the start. -/
  start : 0 ≤ X ∧ L.t 0 = r + X
  /-- The clock at the projection. -/
  node : js ≤ L.nT ∧ L.t js = s + X
  /-- The clock at the end. -/
  finish : L.t L.nT = t + X
  /-- (34.5) [eq:L18] at the projection. -/
  ratios : RankRatios ε₁ a₀ a r s L.uSize L.bi
  /-- `s = δt` up to one unit. -/
  time : δ * t ≤ s ∧ s ≤ δ * t + 1

/-- The conclusion (37.6) [eq:L27] at one state with the bound `b` for the four chords: the sums of
the outputs of `X` through the order `m`, and the pairings of the orders `1, …, m` with every map of
a family with `∑‖y_k‖₁² ≤ F` and with every singleton. The order zero of the pairings is not
asserted. -/
structure LateGood {l : ℕ} [NeZero l] (d : RespData l) (m : ℕ) (b F : ℝ) {card : ℕ}
    {κ : Fin card → Type} [∀ v, Fintype (κ v)] (Y : ∀ v, Matrix (Site l) (κ v) ℝ) {ι : Type}
    [Fintype ι] (X : Matrix (Site l) ι ℝ) : Prop where
  /-- The first line. -/
  out : ∀ (i : Fin 4) (o : ℕ), o ≤ m →
    sumN d (Return.chord 1 i) o X + sumS d (Return.chord 1 i) o X ≤ b
  /-- The second line for the maps of the family. -/
  pair : ∀ (i : Fin 4) (o : ℕ), 1 ≤ o → o ≤ m → ∀ v, firstSq (Y v) ≤ F →
    √(hsSq (pairMat d (Return.chord 1 i) o (Y v) X)) ≤ b
  /-- The second line for the singletons. -/
  single : ∀ (i : Fin 4) (o : ℕ), 1 ≤ o → o ≤ m → ∀ z : Site l,
    √(hsSq (pairMat d (Return.chord 1 i) o (unitMap z) X)) ≤ b

/-- The high order of the stop gives the moment `J_{2k} ≤ 4δ^{−4k}`, which the rates of §37.1
[sub:discard-1] at the orders `l ≤ m`, `2l + 2 ≤ 2k`, read. -/
theorem stop_high {l : ℕ} [NeZero l] {S : LegStop} {low : Finset ℕ} (hS : S.Ok low)
    {d : RespData l} {s : ℝ} {G : Spatial.CellGrid l} (h : MatrixBounds S.sc d s G) :
    d.J (2 * S.k) ≤ 4 / S.δ ^ (4 * S.k) := by
  have h1 := h.1 S.k (by simp only [LegStop.sc, Finset.mem_singleton])
  simp only [LegStop.sc] at h1
  rw [le_div_iff₀ (pow_pos hS.weight.1 _), mul_comm]
  exact h1

/-- The guards of Lemma 25 [lem:rank] give one stopping index for all uses of §37 on a leg, with the
moment order `2k`: it is not reached before a node up to which the guards hold. -/
theorem guard_stop {c : LegLow} {S : LegStop} {KV KJ Ce ε N0 AF Dt : ℝ} {ν : ℕ} {l : ℕ} [NeZero l]
    {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] (L : Leg l n Ωs)
    (hL : L.Adm c ε N0 AF Dt) (hS : S.Ok c.low) (hgp : L.gp = S.gp) :
    ∃ τ : GridSpace (Site l) n Ωs → ℕ,
      SrcStop S KV (max KJ (4 / S.δ ^ (4 * S.k))) (2 * S.k) L τ ∧
      ∀ ω, ∀ j ≤ L.nT, (∀ i ≤ j, RankGuard c S KV KJ Ce ν L ω i) →
        j ≤ τ ω ∧ (L.st ω j).1 = true := by
  refine ⟨L.srcTau c S KV (max KJ (4 / S.δ ^ (4 * S.k))) (2 * S.k), L.srcTau_stop hS hL hgp _ _ _,
    fun ω j hj h => ⟨?_, (h j le_rfl).node.alive⟩⟩
  by_contra h1
  rcases (firstBad_le_iff _ _ ω _).1 (le_refl (L.srcTau c S KV (max KJ (4 / S.δ ^ (4 * S.k)))
    (2 * S.k) ω)) with h2 | ⟨i, h2, -, h3⟩
  · omega
  · have hi := h i (by omega)
    exact h3 ⟨hi.node, hi.mass, hi.moments.1.trans (le_max_left _ _),
      (stop_high hS hi.node.matrix).trans (le_max_right _ _)⟩

/-- The direct sum `W = ⊕_αW_α` over the parts of a component, §42.1 [sub:restoration-1]. -/
def partsMap {l : ℕ} [NeZero l] {m₀ N : ℕ} (W : Fin m₀ → Matrix (Site l) (Fin N) ℝ) :
    Matrix (Site l) (Fin N × Fin m₀) ℝ := Matrix.of fun x p => W p.2 x p.1

/-! ### Tools -/

section Tools

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- (34.5) [eq:L18] weakens when `ε₁` and `a₀` grow. -/
private theorem late_ratios_mono {ε₁ ε₁' a₀ a₀' a r v u b : ℝ}
    (h : RankRatios ε₁ a₀ a r v u b) (hε : 0 < ε₁) (hv : 0 ≤ v) (h1 : ε₁ ≤ ε₁') (h2 : a₀ ≤ a₀') :
    RankRatios ε₁' a₀' a r v u b :=
  ⟨⟨h.slope.1, h.slope.2.trans h2⟩,
    h.small.trans (mul_le_mul_of_nonneg_right h1 (mul_nonneg h.slope.1.le hv)),
    h.start.trans (mul_le_mul_of_nonneg_right h1 hv), h.late,
    (one_div_le_one_div_of_le hε h1).trans h.rate⟩

/-- The sizes of a leg weaken when `ε` grows and `N₀` decreases. -/
private theorem late_adm_mono {c : LegLow} {ε ε' N0 N0' AF Dt : ℝ} {L : Leg l n Ωs}
    (h : L.Adm c ε N0 AF Dt) (hε : ε ≤ ε') (hN : N0' ≤ N0) : L.Adm c ε' N0' AF Dt := by
  have hu : 0 ≤ L.uSize := (one_div_pos.2 h.grid.1).le
  have hp : 0 ≤ L.p := zero_le_one.trans h.one_le_p
  have h1 := mul_le_mul_of_nonneg_right hε hp
  obtain ⟨g1, g2, g3, g4, g5⟩ := h.grid
  exact { h with
    grid := ⟨g1, g2, g3, hN.trans g4, g5⟩
    p_small := h.p_small.trans (mul_le_mul_of_nonneg_right hε hu)
    log_small := h.log_small.trans h1
    bi_small := ⟨h.bi_small.1, h.bi_small.2.trans h1⟩
    bs_small := ⟨h.bs_small.1, h.bs_small.2.trans h1⟩
    ei_small := ⟨h.ei_small.1, h.ei_small.2.trans hε⟩ }

/-- The output of a product with a real matrix of coefficients. -/
private theorem late_outMat_mul {N : ℕ} (d : RespData l) (W : Matrix (Site l) (Fin N) ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) : outMat d (W * M) = outMat d W * toC M := by
  unfold outMat toC
  have h : (W * M).map Complex.ofReal = W.map Complex.ofReal * M.map Complex.ofReal := by
    ext i j
    simp [Matrix.mul_apply]
  rw [h, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]

/-- The conclusion for a larger family bound contains the one for a smaller bound. -/
private theorem late_good_mono {d : RespData l} {m : ℕ} {b F F' : ℝ} {card : ℕ}
    {κ : Fin card → Type} [∀ v, Fintype (κ v)] {Y : ∀ v, Matrix (Site l) (κ v) ℝ}
    {ι : Type} [Fintype ι] {X : Matrix (Site l) ι ℝ} (hF : F ≤ F') (h : LateGood d m b F' Y X) :
    LateGood d m b F Y X :=
  ⟨h.out, fun i o h1 h2 v hv => h.pair i o h1 h2 v (hv.trans hF), h.single⟩

/-- The end of §37.3 [sub:discard-3] at one state, for `X = ⊕W_α(1 − P_α)`: the rank of the sum of
the projections, `N₀(X)`, and `∑_i‖x_i‖₁²`. -/
private theorem late_parts_det {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} {d : RespData l}
    (hd : StatePt H E d) {m₀ N k : ℕ} (W : Fin m₀ → Matrix (Site l) (Fin N) ℝ)
    (P : Fin m₀ → Matrix (Fin N) (Fin N) ℝ)
    {η F : ℝ} (hP : ∀ α, (P α)ᵀ = P α ∧ P α * P α = P α) (hr : ∀ α, (P α).rank ≤ k)
    (hη : ∀ α, hsSq (outMat d (W α * (1 - P α))) ≤ η) (hF : ∀ α, firstSq (W α) ≤ F) :
    (blockDiagonal P).rank ≤ m₀ * k ∧
      sumN d (fun _ => 0) 0 (partsMap W * (1 - blockDiagonal P)) ≤ m₀ * η ∧
      firstSq (partsMap W * (1 - blockDiagonal P)) ≤ m₀ * (2 * (1 + k) * F) := by
  obtain ⟨h1, h2, -⟩ := parts_sums W P d (fun _ => 0) 0
  refine ⟨?_, ?_, ?_⟩
  · exact (parts_proj (η := η) (fun α => outMat d (W α)) P fun α =>
      ⟨(hP α).1, (hP α).2, hr α, by rw [← late_outMat_mul]; exact hη α⟩).2.2.1
  · unfold partsMap
    rw [h2]
    calc _ ≤ ∑ _α : Fin m₀, η := Finset.sum_le_sum fun α _ => by
          rw [(sumN_zero hd (fun _ => 0) (W α * (1 - P α))).2 N]
          exact hη α
      _ = _ := by simp
  · unfold partsMap
    rw [h1]
    calc _ ≤ ∑ _α : Fin m₀, 2 * (1 + k) * F := Finset.sum_le_sum fun α _ => by
          have h3 := split_first (W α) (P α) (hP α).1 (hP α).2
          have h4 : 0 ≤ firstSq (W α) := Finset.sum_nonneg fun _ _ => sq_nonneg _
          have h5 : ((P α).rank : ℝ) ≤ k := by exact_mod_cast hr α
          refine h3.trans (mul_le_mul (by linarith) (hF α) h4 (by positivity))
      _ = _ := by simp

/-- With at most `u^{C₀}` parts and ranks at most `⌊au⌋ − 1` the columns of `X` have
`∑_i‖x_i‖₁² ≤ u^{e + C₀ + 3}`. -/
private theorem late_size_pow {u a F X : ℝ} {k m₀ e C₀ : ℕ} (hu : 2 ≤ u) (ha : 0 < a ∧ a ≤ 1)
    (hk : k = ⌊a * u⌋₊ - 1) (hm : (m₀ : ℝ) ≤ u ^ C₀) (hF : F = u ^ e)
    (hX : X ≤ m₀ * (2 * (1 + k) * F)) : X ≤ u ^ (e + C₀ + 3) := by
  have h0 : (0 : ℝ) ≤ u := by linarith
  have h1 : (k : ℝ) ≤ u := by
    have h2 : (k : ℝ) ≤ (⌊a * u⌋₊ : ℝ) := by exact_mod_cast hk ▸ Nat.sub_le _ _
    refine h2.trans ((Nat.floor_le (mul_nonneg ha.1.le h0)).trans ?_)
    nlinarith [ha.2]
  have h3 : 2 * (1 + (k : ℝ)) ≤ u ^ 3 := by nlinarith [mul_nonneg h0 h0, sq_nonneg (u - 2)]
  refine hX.trans ?_
  rw [hF]
  calc (m₀ : ℝ) * (2 * (1 + k) * u ^ e) ≤ u ^ C₀ * (u ^ 3 * u ^ e) := by gcongr
    _ = _ := by ring

/-- The number `m₀ ≤ u^{C₀}` of parts is absorbed by half of the rate. -/
private theorem late_parts_rate {ε₁ a₀ a r s u b c₅ c₁ : ℝ} {m₀ C₀ : ℕ}
    (h : RankRatios ε₁ a₀ a r s u b) (hs : 0 ≤ s) (hu : 1 ≤ u) (hb : 0 ≤ b) (hc₁ : c₁ ≤ c₅ / 2)
    (hC : 0 < ε₁) (hε : ε₁ ≤ c₅ / (4 * (C₀ + 1))) (hm : (m₀ : ℝ) ≤ u ^ C₀) :
    m₀ * Real.exp (-(c₅ * (a * s) / 2)) ≤ Real.exp (-(c₁ * (a * s) / 2)) := by
  have h0 : 0 < u := by linarith
  have has : 0 ≤ a * s := mul_nonneg h.slope.1.le hs
  have h1 : Real.log u ≤ ε₁ * (a * s) := by
    have h2 := h.small
    have h3 : 0 ≤ s / √u := by positivity
    linarith [Real.sqrt_nonneg s]
  have h4 : (C₀ : ℝ) * ε₁ ≤ c₅ / 4 := by
    rw [le_div_iff₀ (by positivity)] at hε
    linarith
  have h5 : (C₀ : ℝ) * Real.log u ≤ c₅ / 4 * (a * s) := by
    calc (C₀ : ℝ) * Real.log u ≤ C₀ * (ε₁ * (a * s)) := by gcongr
      _ = C₀ * ε₁ * (a * s) := by ring
      _ ≤ _ := by gcongr
  have h6 : u ^ C₀ = Real.exp (C₀ * Real.log u) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log h0, Real.rpow_natCast]
  calc _ ≤ Real.exp (C₀ * Real.log u) * Real.exp (-(c₅ * (a * s) / 2)) := by
        rw [← h6]; gcongr
    _ = Real.exp (C₀ * Real.log u + -(c₅ * (a * s) / 2)) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_right hc₁ has])

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The size parameter of the state data at a node is `u`. -/
private theorem late_dat_m (L : Leg l n Ωs) (ω : GridSpace (Site l) n Ωs) (j : ℕ) :
    (L.dat ω j).m = L.uSize := by
  simp only [Run.dat, stateData', Leg.uSize]

/-- A node at which the guards hold gives a point of the root domain with its state data. -/
private theorem late_statePt {c : LegLow} {S : LegStop} {KV KJ Ce ε N0 AF Dt : ℝ} {ν : ℕ}
    {L : Leg l n Ωs} (hL : L.Adm c ε N0 AF Dt) {ω : GridSpace (Site l) n Ωs} {j : ℕ}
    (h : RankGuard c S KV KJ Ce ν L ω j) :
    StatePt (respHam' (L.H0 ω) (L.st ω j).2) L.E (L.dat ω j) := by
  have h1 : ((L.st ω j).2, L.t j) ∈ rootDomain' (L.H0 ω) L.E L.γ := h.node.guard.1
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := commOps_root (hL.base.2 ω) hL.grid.1 h1
  exact ⟨⟨h1, h2⟩, h3, h4, h5, h6⟩

/-- `W(1 − P)` is a function of the past at the projection node, since the projection is a
measurable function of the Gram matrix. -/
private theorem late_proj_meas {c : LegLow} {ε N0 AF Dt θ : ℝ} {L : Leg l n Ωs}
    (hL : L.Adm c ε N0 AF Dt)
    {Pr : ∀ N : ℕ, ℝ → Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hPr : ∀ N θ, Measurable (Pr N θ)) {m₀ N : ℕ} (js : ℕ)
    {W : Fin m₀ → GridSpace (Site l) n Ωs → Matrix (Site l) (Fin N) ℝ}
    (hW : ∀ α, Measurable[gridPast L.k₀] (W α)) :
    Measurable[gridPast (L.k₀ + js)] fun ω => partsMap (fun α => W α ω) *
      (1 - blockDiagonal fun α => Pr N θ ((W α ω)ᵀ * (L.dat ω js).G.map Complex.im * W α ω)) := by
  have hG := ((leg_measurable L hL.grid.1 hL.base hL.meas_z).2 js).1
  have hW' : ∀ α, Measurable[gridPast (L.k₀ + js)] (W α) := fun α =>
    (hW α).mono (gridPast_mono (by omega)) le_rfl
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (L.k₀ + js)
  have hg : ∀ x y, Measurable fun ω => ((L.dat ω js).G x y).im := fun x y =>
    Complex.measurable_im.comp ((measurable_pi_apply y).comp ((measurable_pi_apply x).comp hG))
  have hw : ∀ α x i, Measurable fun ω => W α ω x i := fun α x i =>
    (measurable_pi_apply i).comp ((measurable_pi_apply x).comp (hW' α))
  have hP : ∀ α, Measurable fun ω =>
      Pr N θ ((W α ω)ᵀ * (L.dat ω js).G.map Complex.im * W α ω) := fun α => by
    refine (hPr N θ).comp (measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply]
    exact Finset.measurable_sum _ fun x _ => (Finset.measurable_sum _ fun y _ =>
      (hw α y i).mul (hg y x)).mul (hw α x j)
  have hP' : ∀ α i j, Measurable fun ω =>
      Pr N θ ((W α ω)ᵀ * (L.dat ω js).G.map Complex.im * W α ω) i j := fun α i j =>
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (hP α))
  refine measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun p => ?_
  simp only [Matrix.mul_apply, partsMap, Matrix.of_apply, Matrix.sub_apply, blockDiagonal_apply]
  refine Finset.measurable_sum _ fun q _ => (hw q.2 x q.1).mul (measurable_const.sub ?_)
  split_ifs with h
  · exact hP' q.2 q.1 p.1
  · exact measurable_const

/-- `∑_i‖y_i‖₁² = 1` for a singleton. -/
private theorem late_firstSq_unit (z : Site l) : firstSq (unitMap z) = 1 := by
  have h : ∀ y, |(if y = z then (1 : ℝ) else 0)| = if y = z then 1 else 0 := fun y => by
    split_ifs <;> simp
  simp [firstSq, unitMap, h]

/-- The bound of `y` by the entry logarithm. -/
private theorem late_y_le {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} {d : RespData l}
    (hd : StatePt H E d) {b : ℝ} (hb : ∀ x z, Real.log (2 + (‖d.G x z‖ + 1 / d.y x)) ≤ b)
    (x : Site l) : d.y x ≤ Real.exp b := by
  have hy : 0 < d.y x := hd.2.2.2.1.2.2 x
  have h1 : d.ν x = d.G x x := by rw [hd.2.2.2.2]; exact hd.2.2.2.1.2.1 x
  have h2 : d.y x ≤ ‖d.G x x‖ := by
    unfold RespData.y
    rw [h1]
    exact (le_abs_self _).trans (Complex.abs_im_le_norm _)
  have h3 : 0 ≤ 1 / d.y x := by positivity
  have h4 := (Real.log_le_iff_le_exp (by positivity)).1 (hb x x)
  linarith

/-- The sums through the order `m` and the pairings from (34.2) [eq:restr] for the pairs of sites:
they are at most `β₁ + β₂`, the parts of the entries and of the regularizer. -/
private theorem late_pairs_bounds {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} {d : RespData l}
    (hd : StatePt H E d)
    (hl : 2 ≤ l) {b κ' u K₀ CC β₁ β₂ : ℝ} {e m m' : ℕ} (hmm : m ≤ m') {C : ℕ → ℝ}
    (hC : ∀ j, 1 ≤ C j)
    (hb : ∀ x z, Real.log (2 + (‖d.G x z‖ + 1 / d.y x)) ≤ b) (hκ : 0 ≤ κ')
    (h : ∀ x x' : Site l, x ≠ x' → RestrAt d κ' m' C (siteMap x x')) (hu : 0 ≤ u)
    (hCC : CC = ∑ a ∈ Finset.range (m + 1), C a ^ 2) (hK : CC ≤ Real.exp K₀)
    (h1 : Real.exp K₀ * Real.exp b * u ^ e ≤ β₁) (h2 : Real.exp K₀ * κ' * u ^ e ≤ β₂) (i : Fin 4)
    {ι : Type} [Fintype ι] (X : Matrix (Site l) ι ℝ) (hX : firstSq X ≤ u ^ e) :
    ∑ a ∈ Finset.range (m + 1), (sumN d (Return.chord 1 i) a X + sumS d (Return.chord 1 i) a X) ≤
        β₁ + β₂ ∧
      ∀ (κ : Type) [Fintype κ] (Y : Matrix (Site l) κ ℝ), firstSq Y ≤ u ^ e → ∀ o, 1 ≤ o → o ≤ m →
        √(hsSq (pairMat d (Return.chord 1 i) o Y X)) ≤ β₁ + β₂ := by
  have h0 : ∀ j, 0 ≤ C j := fun j => zero_le_one.trans (hC j)
  have hu' : 0 ≤ u ^ e := pow_nonneg hu e
  have hM : 0 ≤ Real.exp b + κ' := add_nonneg (Real.exp_pos b).le hκ
  have key : CC * (Real.exp b + κ') * u ^ e ≤ β₁ + β₂ := by
    calc _ ≤ Real.exp K₀ * (Real.exp b + κ') * u ^ e := by gcongr
      _ = Real.exp K₀ * Real.exp b * u ^ e + Real.exp K₀ * κ' * u ^ e := by ring
      _ ≤ _ := add_le_add h1 h2
  refine ⟨?_, fun κ _ Y hY o h3 h4 => ?_⟩
  · refine le_trans ?_ key
    rw [hCC, mul_assoc, Finset.sum_mul]
    refine Finset.sum_le_sum fun a ha => ?_
    have h5 := sum_of_pairs hd hl hκ h0 h (late_y_le hd hb) i a
      ((Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)).trans hmm) X
    rw [← mul_assoc]
    exact h5.trans (mul_le_mul_of_nonneg_left hX (by positivity))
  · have h5 := pair_of_pairs hd hl hκ h0 h (late_y_le hd hb) i o h3 (h4.trans hmm) Y X
    refine h5.trans (le_trans ?_ key)
    have h6 : √(firstSq X) * √(firstSq Y) ≤ u ^ e := by
      calc _ ≤ √(u ^ e) * √(u ^ e) :=
            mul_le_mul (Real.sqrt_le_sqrt hX) (Real.sqrt_le_sqrt hY) (Real.sqrt_nonneg _)
              (Real.sqrt_nonneg _)
        _ = _ := Real.mul_self_sqrt hu'
    have h7 : C o ≤ CC := by
      rw [hCC]
      refine le_trans ?_ (Finset.single_le_sum (f := fun a => C a ^ 2)
        (fun a _ => sq_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_iff.2 h4)))
      nlinarith [hC o]
    exact mul_le_mul (mul_le_mul_of_nonneg_right h7 hM) h6
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (mul_nonneg ((h0 o).trans h7) hM)

/-- (37.3) [eq:L24] at the projection time from (37.5) [eq:L26], (34.1) [eq:L15] and the numbers
of `late_start`. -/
private theorem late_zero_start {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} {d : RespData l}
    (hd : StatePt H E d) {u b c₁ δ a s t : ℝ} {e : ℕ} (hdm : d.m = u) (hu : 1 ≤ u)
    (hc : 0 < c₁) (ha : 0 < a) (hs : 0 ≤ s) (hts : δ * t ≤ s)
    (hb : ∀ x z, Real.log (2 + (‖d.G x z‖ + 1 / d.y x)) ≤ b) (hb0 : 0 ≤ b)
    (h1 : 3 / 2 * b + (e + 1 : ℕ) * Real.log u + 1 ≤ c₁ * (a * s) / 8)
    {ι : Type} [Fintype ι] (X : Matrix (Site l) ι ℝ) (hX : firstSq X ≤ u ^ e)
    (h2 : sumN d (fun _ => 0) 0 X ≤ Real.exp (-(c₁ * (a * s) / 2))) :
    zeroOut d X ≤ Real.exp (-(c₁ * δ / 8 * (a * t))) := by
  have hu0 : 0 < u := by linarith
  have hlog : 0 ≤ Real.log u := Real.log_nonneg hu
  have has : 0 ≤ c₁ * (a * s) := by positivity
  have h3 := fourth_start hd hb (fun _ => 0) X
  rw [hdm] at h3
  have h4 : √(firstSq X) ≤ Real.exp (e * Real.log u) := by
    have h5 : u ^ e = Real.exp (e * Real.log u) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log hu0, Real.rpow_natCast]
    rw [Real.sqrt_le_left (Real.exp_pos _).le, ← h5]
    refine hX.trans ?_
    have h6 : 1 ≤ u ^ e := one_le_pow₀ hu
    nlinarith
  have h5 : √u ≤ Real.exp (Real.log u) := by
    rw [Real.exp_log hu0, Real.sqrt_le_left hu0.le]; nlinarith
  have h6 : √(sumN d (fun _ => 0) 0 X) ≤ Real.exp (-(c₁ * (a * s) / 4)) := by
    rw [Real.sqrt_le_left (Real.exp_pos _).le, sq, ← Real.exp_add]
    refine h2.trans (Real.exp_le_exp.2 (by linarith))
  have h7 : sumS d (fun _ => 0) 0 X ≤ Real.exp (-(c₁ * (a * s) / 8) - 1) := by
    refine h3.trans ?_
    calc _ ≤ Real.exp (Real.log u) * Real.exp (3 / 2 * b) * Real.exp (e * Real.log u) *
          Real.exp (-(c₁ * (a * s) / 4)) := by gcongr
      _ = Real.exp (Real.log u + 3 / 2 * b + e * Real.log u + -(c₁ * (a * s) / 4)) := by
          simp only [Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.2 (by push_cast at h1; linarith)
  have h8 : sumN d (fun _ => 0) 0 X ≤ Real.exp (-(c₁ * (a * s) / 8) - 1) := by
    refine h2.trans (Real.exp_le_exp.2 ?_)
    have h9 : 0 ≤ ((e + 1 : ℕ) : ℝ) * Real.log u := by positivity
    linarith
  have h9 : 2 * Real.exp (-1) ≤ 1 := by
    have h10 := Real.add_one_le_exp (1 : ℝ)
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith
  unfold zeroOut
  calc _ ≤ 2 * Real.exp (-1) * Real.exp (-(c₁ * (a * s) / 8)) := by
        rw [sub_eq_add_neg, Real.exp_add] at h7 h8
        linarith
    _ ≤ 1 * Real.exp (-(c₁ * (a * s) / 8)) := by gcongr
    _ ≤ _ := by
        rw [one_mul]
        refine Real.exp_le_exp.2 ?_
        have h10 := mul_le_mul_of_nonneg_left hts (mul_nonneg hc.le ha.le)
        nlinarith

/-- A power as an exponential. -/
private theorem late_exp_pow {u : ℝ} (hu : 0 < u) (e : ℕ) : u ^ e = Real.exp (e * Real.log u) := by
  rw [mul_comm, Real.exp_mul, Real.exp_log hu, Real.rpow_natCast]

/-- `2e^{−1} ≤ 1`. -/
private theorem late_two_exp : 2 * Real.exp (-1) ≤ 1 := by
  have h10 := Real.add_one_le_exp (1 : ℝ)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  linarith

/-- The exponents of the pairs at the projection time and later. -/
private theorem late_pairs_nums {K₀ b u Cκ r s w g : ℝ} {e : ℕ} (hK₀ : 0 ≤ K₀) (hu : 1 ≤ u)
    (hb : 0 ≤ b) (hCκ : 0 ≤ Cκ) (hr : r ≤ s) (h1 : b + (e + 1 : ℕ) * Real.log u + (K₀ + 1) ≤ s)
    (h2 : b + (e + 1 : ℕ) * Real.log u + (K₀ + 1) ≤ g / 16) :
    Real.exp K₀ * Real.exp b * u ^ e ≤ Real.exp (g / 16) ∧
      Real.exp K₀ * Real.exp (Cκ * (1 + r) - 1 / 100 * (w - r)) * u ^ e ≤
        Real.exp ((Cκ + 1) * (1 + s) - (w - s) / 100) ∧
      Real.exp K₀ * Real.exp b * u ^ e + Real.exp K₀ *
        Real.exp (Cκ * (1 + r) - 1 / 100 * (s - r)) * u ^ e ≤ Real.exp ((Cκ + 1) * (1 + s)) := by
  have hu0 : 0 < u := by linarith
  have hlog : 0 ≤ Real.log u := Real.log_nonneg hu
  push_cast at h1 h2
  have h3 := mul_le_mul_of_nonneg_left hr hCκ
  rw [late_exp_pow hu0]
  simp only [← Real.exp_add]
  refine ⟨Real.exp_le_exp.2 (by linarith), Real.exp_le_exp.2 (by linarith), ?_⟩
  have h4 : Real.exp (K₀ + b + e * Real.log u) ≤ Real.exp (-1) * Real.exp ((Cκ + 1) * (1 + s)) := by
    rw [← Real.exp_add]
    have h6 : 0 ≤ (e : ℝ) * Real.log u := mul_nonneg (Nat.cast_nonneg _) hlog
    have h5 : 0 ≤ s := by linarith
    have h7 : 0 ≤ Cκ * (1 + s) := mul_nonneg hCκ (by linarith)
    refine Real.exp_le_exp.2 (by linarith)
  have h5 : Real.exp (K₀ + (Cκ * (1 + r) - 1 / 100 * (s - r)) + e * Real.log u) ≤
      Real.exp (-1) * Real.exp ((Cκ + 1) * (1 + s)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have h6 := mul_le_mul_of_nonneg_right late_two_exp (Real.exp_pos ((Cκ + 1) * (1 + s))).le
  linarith

/-- A finite union of conditional failures. -/
private theorem late_union {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A bad : Set Ω)
    {Q : Type} [Fintype Q] (T : Q → Set Ω) (f : Q → ℝ) (hf : ∀ q, 0 ≤ f q) (hT : bad ⊆ ⋃ q, T q)
    (h : ∀ q, μ (T q) ≤ ENNReal.ofReal (f q) * μ A) :
    μ bad ≤ ENNReal.ofReal (∑ q, f q) * μ A := by
  refine (measure_mono hT).trans ((measure_iUnion_le _).trans ((tsum_le_tsum h).trans ?_))
  rw [tsum_fintype, ← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun q _ => hf q]

/-- The five failures of the late estimate. -/
private theorem late_union_five {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {A bad : Set Ω}
    {κ ζ : Type} [Fintype κ] [Fintype ζ] {T0 T1 : Set Ω} {T2 : Fin 4 → Set Ω}
    {T3 : Fin 4 → κ → Set Ω} {T4 : Fin 4 → ζ → Set Ω} {f0 f1 f2 f3 : ℝ}
    (h0 : μ T0 ≤ ENNReal.ofReal f0 * μ A) (h1 : μ T1 ≤ ENNReal.ofReal f1 * μ A)
    (h2 : ∀ i, μ (T2 i) ≤ ENNReal.ofReal f2 * μ A)
    (h3 : ∀ i v, μ (T3 i v) ≤ ENNReal.ofReal f3 * μ A)
    (h4 : ∀ i v, μ (T4 i v) ≤ ENNReal.ofReal f3 * μ A) (hf0 : 0 ≤ f0) (hf1 : 0 ≤ f1)
    (hf2 : 0 ≤ f2) (hf3 : 0 ≤ f3)
    (hbad : ∀ ω ∈ bad, ω ∉ T0 → ω ∉ T1 → (∀ i, ω ∉ T2 i) → (∀ i v, ω ∉ T3 i v) →
      (∀ i v, ω ∉ T4 i v) → False) :
    μ bad ≤ ENNReal.ofReal (f0 + (f1 + (4 * f2 + (4 * Fintype.card κ * f3 +
      4 * Fintype.card ζ * f3)))) * μ A := by
  have key := late_union μ A bad (Q := Unit ⊕ Unit ⊕ Fin 4 ⊕ (Fin 4 × κ) ⊕ (Fin 4 × ζ))
    (Sum.elim (fun _ => T0) (Sum.elim (fun _ => T1) (Sum.elim T2
      (Sum.elim (fun q => T3 q.1 q.2) fun q => T4 q.1 q.2))))
    (Sum.elim (fun _ => f0) (Sum.elim (fun _ => f1) (Sum.elim (fun _ => f2)
      (Sum.elim (fun _ => f3) fun _ => f3))))
    (by rintro (_ | _ | i | q | q) <;> simpa) (fun ω hω => by
      by_contra hn
      simp only [Set.mem_iUnion, not_exists] at hn
      exact hbad ω hω (hn (Sum.inl ())) (hn (Sum.inr (Sum.inl ())))
        (fun i => hn (Sum.inr (Sum.inr (Sum.inl i))))
        (fun i v => hn (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, v))))))
        fun i v => hn (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, v))))))
    (by
      rintro (_ | _ | i | q | q)
      · exact h0
      · exact h1
      · exact h2 i
      · exact h3 q.1 q.2
      · exact h4 q.1 q.2)
  refine key.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) _)
  simp [Fintype.sum_sum_type]
  ring

/-- (34.1) [eq:L15] is monotone in the elapsed time. -/
private theorem late_entry_mono {Ce b x y u : ℝ} (hCe : 0 ≤ Ce) (hxy : x ≤ y) :
    Ce * (1 + b + √(1 + x) + (1 + x) / √u) ≤ Ce * (1 + b + √(1 + y) + (1 + y) / √u) := by
  gcongr

/-- The states of the late leg along one configuration. -/
structure Late_Path (H : ℕ → Matrix (Site l) (Site l) ℂ) (E : ℝ) (d : ℕ → RespData l)
    (js nT m e : ℕ) (b Cκ r s t u g CC : ℝ) (C : ℕ → ℝ) (w : ℕ → ℝ) (κ₁ κ₂ : ℝ) : Prop where
  /-- The projection node is a node of the leg. -/
  le : js ≤ nT
  /-- There are two different sites. -/
  two_le : 2 ≤ l
  /-- The state data at the nodes after the projection. -/
  pt : ∀ j, js ≤ j → j ≤ nT → StatePt (H j) E (d j)
  /-- `u ≥ 1`. -/
  one_le : 1 ≤ u
  /-- The elapsed time after the projection is at least `s`. -/
  time : ∀ j, js ≤ j → j ≤ nT → s ≤ w j
  /-- The elapsed time at the projection. -/
  first : w js = s
  /-- The elapsed time at the end. -/
  last : w nT = t
  /-- (34.1) [eq:L15] with one bound `b`. -/
  entry : ∀ j, js ≤ j → j ≤ nT → ∀ x z, Real.log (2 + (‖(d j).G x z‖ + 1 / (d j).y x)) ≤ b
  /-- The bound of the entries is nonnegative. -/
  b_nonneg : 0 ≤ b
  /-- (34.2) [eq:restr] for all pairs of sites. -/
  restr : ∀ j, js ≤ j → j ≤ nT → ∀ x x' : Site l, x ≠ x' →
    RestrAt (d j) (Real.exp (Cκ * (1 + r) - 1 / 100 * (w j - r))) (max m 1) C (siteMap x x')
  /-- The constants of (34.2) [eq:restr] are at least one. -/
  one_le_C : ∀ j, 1 ≤ C j
  /-- The sum of the squares of these constants. -/
  CC_eq : CC = ∑ a ∈ Finset.range (m + 1), C a ^ 2
  /-- The rate of the regularizer is nonnegative. -/
  Cκ_nonneg : 0 ≤ Cκ
  /-- The start is before the projection. -/
  r_le : r ≤ s
  /-- The projection time is nonnegative. -/
  s_nonneg : 0 ≤ s
  /-- `0 ≤ g ≤ s` for `g = γat`. -/
  g_mem : 0 ≤ g ∧ g ≤ s
  /-- The entries and the powers of `u` are at most `s` in the exponent. -/
  num₁ : b + (e + 1 : ℕ) * Real.log u + (CC + 1) ≤ s
  /-- The entries and the powers of `u` are at most `g/16` in the exponent. -/
  num₂ : b + (e + 1 : ℕ) * Real.log u + (CC + 1) ≤ g / 16
  /-- The comparison function of the outputs in the elapsed time. -/
  clock₁ : ∀ j, js ≤ j → j ≤ nT →
    compH κ₁ (1 / 100) (Real.exp (-(g / 2))) (d j) = lateH (Cκ + 1) g s (w j)
  /-- The comparison function of the pairings in the elapsed time. -/
  clock₂ : ∀ j, js ≤ j → j ≤ nT →
    compH κ₂ (1 / 200) (Real.exp (-(g / 8))) (d j) = lateH' (Cκ + 1) g s (w j)

variable {H : ℕ → Matrix (Site l) (Site l) ℂ} {E : ℝ} {d : ℕ → RespData l} {js nT m e : ℕ}
  {b Cκ r s t u g CC : ℝ} {C : ℕ → ℝ} {w : ℕ → ℝ} {κ₁ κ₂ : ℝ}

/-- The maps of site pairs give the sums and pairings along the leg. -/
private theorem Late_Path.sums (h : Late_Path H E d js nT m e b Cκ r s t u g CC C w κ₁ κ₂) {j : ℕ}
    (h1 : js ≤ j) (h2 : j ≤ nT) (i : Fin 4) {ι : Type} [Fintype ι] (X : Matrix (Site l) ι ℝ)
    (hX : firstSq X ≤ u ^ e) :
    ∑ a ∈ Finset.range (m + 1),
        (sumN (d j) (Return.chord 1 i) a X + sumS (d j) (Return.chord 1 i) a X) ≤
      Real.exp (g / 16) + Real.exp ((Cκ + 1) * (1 + s) - (w j - s) / 100) := by
  have hC0 : 0 ≤ CC := h.CC_eq ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨p1, p2, -⟩ := late_pairs_nums (w := w j) hC0 h.one_le h.b_nonneg h.Cκ_nonneg h.r_le h.num₁
    h.num₂
  exact (late_pairs_bounds (h.pt j h1 h2) h.two_le (le_max_left m 1) h.one_le_C (h.entry j h1 h2)
    (Real.exp_pos _).le (h.restr j h1 h2) (zero_le_one.trans h.one_le) h.CC_eq
    (by linarith [Real.add_one_le_exp CC]) p1 p2 i X hX).1

/-- The bounds at the projection time. -/
private theorem Late_Path.start (h : Late_Path H E d js nT m e b Cκ r s t u g CC C w κ₁ κ₂)
    (i : Fin 4) {ι : Type} [Fintype ι] (X : Matrix (Site l) ι ℝ) (hX : firstSq X ≤ u ^ e) :
    ∑ a ∈ Finset.range (m + 1),
        (sumN (d js) (Return.chord 1 i) a X + sumS (d js) (Return.chord 1 i) a X) ≤
        Real.exp ((Cκ + 1) * (1 + s)) ∧
      ∀ (κ : Type) [Fintype κ] (Y : Matrix (Site l) κ ℝ), firstSq Y ≤ u ^ e → ∀ o, 1 ≤ o → o ≤ m →
        √(hsSq (pairMat (d js) (Return.chord 1 i) o Y X)) ≤ Real.exp ((Cκ + 1) * (1 + s)) := by
  have hC0 : 0 ≤ CC := h.CC_eq ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨-, -, p3⟩ := late_pairs_nums (w := s) hC0 h.one_le h.b_nonneg h.Cκ_nonneg h.r_le h.num₁
    h.num₂
  have hr := h.restr js le_rfl h.le
  rw [h.first] at hr
  have key := late_pairs_bounds (h.pt js le_rfl h.le) h.two_le (le_max_left m 1) h.one_le_C
    (h.entry js le_rfl h.le) (Real.exp_pos _).le hr (zero_le_one.trans h.one_le) h.CC_eq
    (K₀ := CC) (by linarith [Real.add_one_le_exp CC]) le_rfl le_rfl i X hX
  exact ⟨key.1.trans p3, fun κ _ Y hY o h1 h2 => (key.2 κ Y hY o h1 h2).trans p3⟩

/-- One pairing at the end, from the two maximal estimates. -/
private theorem Late_Path.pair (h : Late_Path H E d js nT m e b Cκ r s t u g CC C w κ₁ κ₂) {K : ℝ}
    (hK : 1 ≤ K) (i : Fin 4) {ι κ : Type} [Fintype ι] [Fintype κ] (X : Matrix (Site l) ι ℝ)
    (Y : Matrix (Site l) κ ℝ) (hX : firstSq X ≤ u ^ e) (hY : firstSq Y ≤ u ^ e)
    (hcl : ∀ j, js ≤ j → j ≤ nT → ∀ o ≤ m,
      sumN (d j) (Return.chord 1 i) o X + sumS (d j) (Return.chord 1 i) o X ≤
        K * lateH (Cκ + 1) g s (w j))
    (hpr : (∀ o, 1 ≤ o → o ≤ m → √(hsSq (pairMat (d js) (Return.chord 1 i) o Y X)) ≤
        compH κ₂ (1 / 200) (Real.exp (-(g / 8))) (d js)) →
      (∀ j, js ≤ j → j < nT →
        (∑ a ∈ Finset.range (m + 1),
            (sumN (d j) (Return.chord 1 i) a Y + sumS (d j) (Return.chord 1 i) a Y)) *
          (∑ a ∈ Finset.range (m + 1),
            (sumN (d j) (Return.chord 1 i) a X + sumS (d j) (Return.chord 1 i) a X)) ≤
          (2 * ((m : ℝ) + 1) * K * compH κ₂ (1 / 200) (Real.exp (-(g / 8))) (d j)) ^ 2) →
      ∀ o, 1 ≤ o → o ≤ m → √(hsSq (pairMat (d nT) (Return.chord 1 i) o Y X)) ≤
        2 * compH κ₂ (1 / 200) (Real.exp (-(g / 8))) (d nT)) (o : ℕ) (h1 : 1 ≤ o) (h2 : o ≤ m) :
    √(hsSq (pairMat (d nT) (Return.chord 1 i) o Y X)) ≤ 2 * lateH' (Cκ + 1) g s t := by
  have hC : 1 ≤ Cκ + 1 := by linarith [h.Cκ_nonneg]
  have h3 := hpr (fun o h1 h2 => ?_) (fun j h1 h2 => ?_) o h1 h2
  · rwa [h.clock₂ nT h.le le_rfl, h.last] at h3
  · rw [h.clock₂ js le_rfl h.le, h.first]
    exact ((h.start i X hX).2 κ Y hY o h1 h2).trans
      (late_products (Cκ + 1) g s s hC h.s_nonneg h.g_mem le_rfl).2.2.2
  · rw [h.clock₂ j h1 h2.le]
    have p := (late_products (Cκ + 1) g s (w j) hC h.s_nonneg h.g_mem (h.time j h1 h2.le)).1
    have q1 := h.sums h1 h2.le i Y hY
    have q2 : ∑ a ∈ Finset.range (m + 1),
        (sumN (d j) (Return.chord 1 i) a X + sumS (d j) (Return.chord 1 i) a X) ≤
        ((m : ℝ) + 1) * (K * lateH (Cκ + 1) g s (w j)) := by
      calc _ ≤ ∑ _a ∈ Finset.range (m + 1), K * lateH (Cκ + 1) g s (w j) :=
            Finset.sum_le_sum fun a ha =>
              hcl j h1 h2.le a (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha))
        _ = _ := by simp
    have hm : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hq : 1 ≤ ((m : ℝ) + 1) * K := one_le_mul_of_one_le_of_one_le hm hK
    have hH : 0 ≤ lateH (Cκ + 1) g s (w j) := by unfold lateH; positivity
    have hH' : 0 ≤ lateH' (Cκ + 1) g s (w j) := by unfold lateH'; positivity
    have hZ : 0 ≤ Real.exp (g / 16) + Real.exp ((Cκ + 1) * (1 + s) - (w j - s) / 100) := by
      positivity
    refine (mul_le_mul_of_nonneg_right q1 (Finset.sum_nonneg fun a _ => add_nonneg
      (Finset.sum_nonneg fun _ _ => ?_) (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _))).trans
      ((mul_le_mul_of_nonneg_left q2 hZ).trans ?_)
    · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    · calc _ = ((m : ℝ) + 1) * K * ((Real.exp (g / 16) +
            Real.exp ((Cκ + 1) * (1 + s) - (w j - s) / 100)) * lateH (Cκ + 1) g s (w j)) := by ring
        _ ≤ ((m : ℝ) + 1) * K * (4 * lateH' (Cκ + 1) g s (w j) ^ 2) := by gcongr
        _ ≤ (((m : ℝ) + 1) * K) * (((m : ℝ) + 1) * K) * (4 * lateH' (Cκ + 1) g s (w j) ^ 2) := by
            exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by linarith) hq)
              (by positivity)
        _ = _ := by ring

/-- The conclusion of the late estimate from the negations of the five failures. -/
private theorem Late_Path.good (h : Late_Path H E d js nT m e b Cκ r s t u g CC C w κ₁ κ₂)
    {K b₁ : ℝ} (hK : 1 ≤ K) {card : ℕ} {κ : Fin card → Type} [∀ v, Fintype (κ v)]
    (Y : ∀ v, Matrix (Site l) (κ v) ℝ) {ι : Type} [Fintype ι] (X : Matrix (Site l) ι ℝ)
    (hX : firstSq X ≤ u ^ e) (hu : 1 ≤ u ^ e)
    (h1 : ∀ j, js ≤ j → j ≤ nT → zeroOut (d j) X ≤ Real.exp (-(3 / 4 * g)))
    (h2 : ∀ i : Fin 4, (∀ o ≤ m, sumN (d js) (Return.chord 1 i) o X +
          sumS (d js) (Return.chord 1 i) o X ≤ compH κ₁ (1 / 100) (Real.exp (-(g / 2))) (d js)) →
        ∀ j, js ≤ j → j ≤ nT → (∀ j', js ≤ j' → j' ≤ j →
          zeroOut (d j') X ≤ compH κ₁ (1 / 100) (Real.exp (-(g / 2))) (d j')) → ∀ o ≤ m,
          sumN (d j) (Return.chord 1 i) o X + sumS (d j) (Return.chord 1 i) o X ≤
            K * compH κ₁ (1 / 100) (Real.exp (-(g / 2))) (d j))
    (hv : ∀ (i : Fin 4) (v : Fin card), firstSq (Y v) ≤ u ^ e →
      (∀ o, 1 ≤ o → o ≤ m → √(hsSq (pairMat (d js) (Return.chord 1 i) o (Y v) X)) ≤
        compH κ₂ (1 / 200) (Real.exp (-(g / 8))) (d js)) →
      (∀ j, js ≤ j → j < nT →
        (∑ a ∈ Finset.range (m + 1),
            (sumN (d j) (Return.chord 1 i) a (Y v) + sumS (d j) (Return.chord 1 i) a (Y v))) *
          (∑ a ∈ Finset.range (m + 1),
            (sumN (d j) (Return.chord 1 i) a X + sumS (d j) (Return.chord 1 i) a X)) ≤
          (2 * ((m : ℝ) + 1) * K * compH κ₂ (1 / 200) (Real.exp (-(g / 8))) (d j)) ^ 2) →
      ∀ o, 1 ≤ o → o ≤ m → √(hsSq (pairMat (d nT) (Return.chord 1 i) o (Y v) X)) ≤
        2 * compH κ₂ (1 / 200) (Real.exp (-(g / 8))) (d nT))
    (hz : ∀ (i : Fin 4) (z : Site l),
      (∀ o, 1 ≤ o → o ≤ m → √(hsSq (pairMat (d js) (Return.chord 1 i) o (unitMap z) X)) ≤
        compH κ₂ (1 / 200) (Real.exp (-(g / 8))) (d js)) →
      (∀ j, js ≤ j → j < nT →
        (∑ a ∈ Finset.range (m + 1),
            (sumN (d j) (Return.chord 1 i) a (unitMap z) +
              sumS (d j) (Return.chord 1 i) a (unitMap z))) *
          (∑ a ∈ Finset.range (m + 1),
            (sumN (d j) (Return.chord 1 i) a X + sumS (d j) (Return.chord 1 i) a X)) ≤
          (2 * ((m : ℝ) + 1) * K * compH κ₂ (1 / 200) (Real.exp (-(g / 8))) (d j)) ^ 2) →
      ∀ o, 1 ≤ o → o ≤ m → √(hsSq (pairMat (d nT) (Return.chord 1 i) o (unitMap z) X)) ≤
        2 * compH κ₂ (1 / 200) (Real.exp (-(g / 8))) (d nT))
    (e1 : (K + 2) * lateH (Cκ + 1) g s t ≤ b₁) (e2 : (K + 2) * lateH' (Cκ + 1) g s t ≤ b₁) :
    LateGood (d nT) m b₁ (u ^ e) Y X := by
  have hC : 1 ≤ Cκ + 1 := by linarith [h.Cκ_nonneg]
  have hH : 0 ≤ lateH (Cκ + 1) g s t := by unfold lateH; positivity
  have hH' : 0 ≤ lateH' (Cκ + 1) g s t := by unfold lateH'; positivity
  have hcl : ∀ i : Fin 4, ∀ j, js ≤ j → j ≤ nT → ∀ o ≤ m,
      sumN (d j) (Return.chord 1 i) o X + sumS (d j) (Return.chord 1 i) o X ≤
        K * lateH (Cκ + 1) g s (w j) := by
    intro i j hj1 hj2 o ho
    rw [← h.clock₁ j hj1 hj2]
    refine h2 i (fun o ho => ?_) j hj1 hj2 (fun j' h3 h4 => ?_) o ho
    · rw [h.clock₁ js le_rfl h.le, h.first]
      refine le_trans ?_ ((h.start i X hX).1.trans
        (late_products (Cκ + 1) g s s hC h.s_nonneg h.g_mem le_rfl).2.2.1)
      exact Finset.single_le_sum (f := fun a => sumN (d js) (Return.chord 1 i) a X +
        sumS (d js) (Return.chord 1 i) a X) (fun a _ => add_nonneg
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _))
        (Finset.mem_range.2 (Nat.lt_succ_iff.2 ho))
    · rw [h.clock₁ j' h3 (h4.trans hj2)]
      exact (h1 j' h3 (h4.trans hj2)).trans (late_products (Cκ + 1) g s (w j') hC h.s_nonneg
        h.g_mem (h.time j' h3 (h4.trans hj2))).2.1
  refine ⟨fun i o ho => ?_, fun i o ho1 ho2 v hF => ?_, fun i o ho1 ho2 z => ?_⟩
  · have h4 := hcl i nT h.le le_rfl o ho
    rw [h.last] at h4
    linarith
  · have h4 := h.pair hK i X (Y v) hX hF (hcl i) (hv i v hF) o ho1 ho2
    nlinarith
  · have h4 := h.pair hK i X (unitMap z) hX ((late_firstSq_unit z).trans_le hu) (hcl i) (hz i z)
      o ho1 ho2
    nlinarith

end Tools

set_option maxHeartbeats 1000000 in
-- one application of each of the six estimates at a leg with all constants in the context
/-- (37.6) [eq:L27] for a map `X` known at the projection time with (37.5) [eq:L26] and
`∑_i‖x_i‖₁² ≤ u^e`: at the end `t` of the leg both lines hold with `γ₁ = c₁δ/256`, for every map of
a finite family known at `s` and for all singletons, except with probability
`C(1 + p)(card + L²)e^{−cu}` relative to the start of the leg. The order: the low data and the rate
`c₁`; the orders and the stop; `C_G, C_e, e`; every `δ ≤ δ₀`; `ε₁, C, c, ε`; the grid; the leg and
all numbers of columns. -/
theorem disc_late (KV KJ c₁ : ℝ) (ν : ℕ) (hKV : 1 ≤ KV) (hν : 4 ≤ ν) (hc : 0 < c₁ ∧ c₁ ≤ 1)
    (S : LegStop) (low : Finset ℕ) (hS : S.Ok low) (m : ℕ) (hm : 2 * m + 200 < S.k)
    (CG Ce : ℝ) (e : ℕ) (hCG : 0 ≤ CG) (hCe : 0 ≤ Ce) : ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 / 8 ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    ∃ ε₁ C cs ε : ℝ, 0 < ε₁ ∧ 0 < C ∧ 0 < cs ∧ 0 < ε ∧ ∀ (c : LegLow) (Dt : ℝ), 0 < Dt →
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
      ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
        (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (L : Leg l n Ωs) (js : ℕ)
        (r X a s t : ℝ) (card : ℕ) (κ : Fin card → Type) [∀ v, Fintype (κ v)]
        (Y : ∀ v, GridSpace (Site l) n Ωs → Matrix (Site l) (κ v) ℝ) (ι : Type) [Fintype ι]
        (Xm : GridSpace (Site l) n Ωs → Matrix (Site l) ι ℝ),
        LateRun c S ε N0 AF Dt ε₁ 1 δ r X a s t L js →
        (∀ v, Measurable[gridPast (L.k₀ + js)] (Y v)) →
        Measurable[gridPast (L.k₀ + js)] Xm →
      gridMeasure P (L.A ∩ {ω | KernelStart (L.dat ω 0) CG r X ∧
          (∀ j ≤ L.nT, RankGuard c S KV KJ Ce ν L ω j) ∧ firstSq (Xm ω) ≤ L.uSize ^ e ∧
          sumN (L.dat ω js) (fun _ => 0) 0 (Xm ω) ≤ Real.exp (-(c₁ * (a * s) / 2)) ∧
          ¬ LateGood (L.dat ω L.nT) m (Real.exp (-(c₁ * δ / 256 * (a * t)))) (L.uSize ^ e)
            (fun v => Y v ω) (Xm ω)}) ≤
        ENNReal.ofReal (C * (1 + L.p) * (card + (l : ℝ) ^ 2) * Real.exp (-(cs * L.uSize))) *
          gridMeasure P L.A := by
  have hk600 := hS.order.1
  -- the constants of the pairs of sites
  obtain ⟨_, _, HP⟩ := resp_pairs KV (max KJ (4 / S.δ ^ (4 * S.k))) CG hCG 1 (2 * S.k) (by omega)
  obtain ⟨Cκ, hCκ, HP⟩ := HP (max m 1) S.k (le_max_right _ _) (by omega)
  obtain ⟨C, hC1, -, HP⟩ := HP S.δ hS.weight.1
  obtain ⟨csP, εP, hcsP, hεP, HP⟩ := HP S low hS rfl rfl
  -- the ceilings
  obtain ⟨K, hK1, HH⟩ := high_run KV (max KJ (4 / S.δ ^ (4 * S.k))) m (2 * S.k) (by omega)
  obtain ⟨CH, csH, εH, hCH, hcsH, hεH, HH⟩ := HH S low hS (by omega)
  have hM : 1 ≤ 2 * ((m : ℝ) + 1) * K := by
    have h1 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  obtain ⟨CA, csA, εA, hCA, hcsA, hεA, HA⟩ := pair_run KV (max KJ (4 / S.δ ^ (4 * S.k))) m
    (2 * S.k) S low hS (by omega) (2 * ((m : ℝ) + 1) * K) hM
  -- the numbers
  obtain ⟨CC, hCC⟩ : ∃ CC, CC = ∑ a ∈ Finset.range (m + 1), C a ^ 2 := ⟨_, rfl⟩
  have hCC0 : 0 ≤ CC := hCC ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hK₀ : CC ≤ Real.exp CC := by linarith [Real.add_one_le_exp CC]
  obtain ⟨δ₀, hδ₀, hδ8, HD⟩ := late_delta (Cκ + 1) (by linarith)
  refine ⟨δ₀, hδ₀, hδ8, fun δ hδ hδδ => ?_⟩
  have hδ' : 0 < δ ∧ δ ≤ 1 / 8 := ⟨hδ, hδδ.trans hδ8⟩
  have hγ : 0 < c₁ * δ / 8 ∧ c₁ * δ / 8 ≤ 1 := by
    refine ⟨by have := hc.1; positivity, ?_⟩
    nlinarith [hc.1, hc.2, hδ'.2]
  obtain ⟨CT, csT, ε₂, εT, hCT, hcsT, hε₂, hεT, HT⟩ := disc_trace KV
    (max KJ (4 / S.δ ^ (4 * S.k))) (2 * S.k) (by omega) S low hS _ hγ
  obtain ⟨ε₁a, hε₁a, HS⟩ := late_start c₁ δ Ce (CC + 1) ε₂ (e + 1) hc hδ' hCe (by linarith) hε₂
  obtain ⟨ε₁b, hε₁b, HE⟩ := late_end c₁ δ (Cκ + 1) (K + 2) hc hδ' (by linarith) (by linarith)
    (HD δ hδ hδδ)
  have hεm : 0 < min (min (min εP εH) (min εA εT)) (1 / 2) :=
    lt_min (lt_min (lt_min hεP hεH) (lt_min hεA hεT)) (by norm_num)
  refine ⟨min (min ε₁a ε₁b) 1, 1 + CT + 4 * CH + 4 * CA, min (min csP csH) (min csA csT),
    min (min (min εP εH) (min εA εT)) (1 / 2), lt_min (lt_min hε₁a hε₁b) one_pos, by positivity,
    lt_min (lt_min hcsP hcsH) (lt_min hcsA hcsT), hεm, fun c Dt hDt => ?_⟩
  obtain ⟨AF1, HP⟩ := HP c Dt hDt
  obtain ⟨AF2, HT⟩ := HT c Dt e
  obtain ⟨AF3, HH⟩ := HH c Dt e (4 * (Cκ + 1) + 1) (by linarith)
  obtain ⟨AF4, HA⟩ := HA c Dt e (4 * (Cκ + 1) + 1) (by linarith)
  refine ⟨max (max AF1 AF2) (max AF3 AF4), fun AF hAF => ?_⟩
  obtain ⟨N1, HP⟩ := HP AF (((le_max_left _ _).trans (le_max_left _ _)).trans hAF)
  obtain ⟨N2, HT⟩ := HT AF (((le_max_right _ _).trans (le_max_left _ _)).trans hAF)
  obtain ⟨N3, HH⟩ := HH AF (((le_max_left _ _).trans (le_max_right _ _)).trans hAF)
  obtain ⟨N4, HA⟩ := HA AF (((le_max_right _ _).trans (le_max_right _ _)).trans hAF)
  refine ⟨max (max N1 N2) (max N3 N4), ?_⟩
  intro l _ n Ωs _ P _ L js r X a s t card κ _ Y ι _ Xm hL hY hXm
  have hadm := hL.adm
  have hγL : 0 < L.γ := hadm.grid.1
  -- the sizes
  obtain ⟨hu1, hul, hel⟩ := Leg.sizes hεm L hadm
  have hu2 : 2 ≤ L.uSize := by
    refine le_trans ?_ hu1
    rw [le_div_iff₀ hεm]
    linarith [min_le_right (min (min εP εH) (min εA εT)) (1 / 2 : ℝ)]
  have hl2 : 2 ≤ l := by
    have h1 : (2 : ℝ) ^ 2 ≤ (l : ℝ) ^ 2 := le_trans (by gcongr) hul
    have h2 : (2 : ℝ) ≤ l := le_of_sq_le_sq h1 (Nat.cast_nonneg l)
    exact_mod_cast h2
  have hu0 : 0 < L.uSize := by linarith
  have hlogu : 0 ≤ Real.log L.uSize := Real.log_nonneg (by linarith)
  have hp1 : 1 ≤ L.p := hadm.one_le_p
  have hbi := hadm.bi_small.1
  have hr0 : 0 ≤ r := by linarith [hL.ratios.late]
  have hs0 : 0 ≤ s := by
    by_contra h5
    have h6 : 0 < min (min ε₁a ε₁b) 1 := lt_min (lt_min hε₁a hε₁b) one_pos
    nlinarith [mul_pos h6 (neg_pos.2 (not_le.1 h5)), hL.ratios.start]
  have hrs : r ≤ s := by
    have h6 : min (min ε₁a ε₁b) 1 ≤ 1 := min_le_right _ _
    exact hL.ratios.start.trans (mul_le_of_le_one_left hs0 h6)
  have htime : ∀ j, js ≤ j → j ≤ L.nT → s ≤ L.t j - X ∧ L.t j - X ≤ t := by
    intro j h1 h2
    have h3 := (hel js j h1 h2).2.1
    have h4 := (hel j L.nT h2 le_rfl).2.1
    unfold Leg.el at h3 h4
    rw [hL.node.2] at h3
    rw [hL.finish] at h4
    exact ⟨by linarith, by linarith⟩
  have hst : s ≤ t := (htime L.nT hL.node.1 le_rfl).1.trans (htime L.nT hL.node.1 le_rfl).2
  have ht0 : 0 ≤ t := hs0.trans hst
  have hX0 := hL.start.1
  have htp : t + X ≤ L.p := by
    rw [hL.volume, ← hL.finish]
    refine le_trans ?_ hadm.time
    exact L.g.strictMono.monotone (Fin.mk_le_mk.2 (by rw [min_self]; exact min_le_right _ _))
  have ha0 := hL.ratios.slope.1
  have hsm := hL.ratios
  have hε0 : 0 < min (min ε₁a ε₁b) 1 := lt_min (lt_min hε₁a hε₁b) one_pos
  obtain ⟨g, hg⟩ : ∃ g, g = c₁ * δ / 8 * (a * t) := ⟨_, rfl⟩
  obtain ⟨n1, n2, n3, n4⟩ := HS 1 a r s t L.uSize L.bi L.p le_rfl (by linarith) hbi
    (late_ratios_mono hsm hε0 hs0 ((min_le_left _ _).trans (min_le_left _ _)) le_rfl) hL.time.1
    hL.time.2 (by linarith)
  obtain ⟨m1, m2⟩ := HE 1 a r s t L.uSize L.bi le_rfl (by linarith) hbi
    (late_ratios_mono hsm hε0 hs0 ((min_le_left _ _).trans (min_le_right _ _)) le_rfl) hL.time.1
    hL.time.2
  rw [← hg] at n2 m1 m2
  have hg0 : 0 ≤ g := by rw [hg]; exact mul_nonneg hγ.1.le (mul_nonneg ha0.le ht0)
  have hgs : g ≤ s := by
    have h1 : c₁ * a ≤ 1 := by nlinarith [hc.1, hc.2, hL.ratios.slope.2]
    have h2 : 0 ≤ δ * t := mul_nonneg hδ.le ht0
    have h3 : g = c₁ * a * (δ * t) / 8 := by rw [hg]; ring
    rw [h3]
    nlinarith [mul_le_mul_of_nonneg_right h1 h2, hL.time.1]
  have hgp : g ≤ L.p := by linarith
  -- one stop
  obtain ⟨τ, hτ, hall⟩ := guard_stop (KV := KV) (KJ := KJ) (Ce := Ce) (ν := ν) L hadm hL.low
    hL.gp_eq
  have hn1 : N1 ≤ max (max N1 N2) (max N3 N4) := (le_max_left _ _).trans (le_max_left _ _)
  have hn2 : N2 ≤ max (max N1 N2) (max N3 N4) := (le_max_right _ _).trans (le_max_left _ _)
  have hn3 : N3 ≤ max (max N1 N2) (max N3 N4) := (le_max_left _ _).trans (le_max_right _ _)
  have hn4 : N4 ≤ max (max N1 N2) (max N3 N4) := (le_max_right _ _).trans (le_max_right _ _)
  have he1 : min (min (min εP εH) (min εA εT)) (1 / 2) ≤ εP :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have he2 : min (min (min εP εH) (min εA εT)) (1 / 2) ≤ εT :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have he3 : min (min (min εP εH) (min εA εT)) (1 / 2) ≤ εH :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have he4 : min (min (min εP εH) (min εA εT)) (1 / 2) ≤ εA :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hA' : MeasurableSet[gridPast (L.k₀ + js)] L.A :=
    gridPast_mono (Nat.le_add_right _ _) _ hadm.meas_A
  have hv : L.t L.nT - L.t js ≤ t := by rw [hL.finish, hL.node.2]; linarith
  -- the five failures
  have F0 := HP l n Ωs P L τ r X Cκ (1 / 100) (late_adm_mono hadm he1 hn1) hL.volume hτ hX0
    hL.start.2 hL.ratios.late le_rfl (by norm_num) le_rfl
  have F1 := HT l n Ωs P L τ js L.A (a * t) t ι Xm
    ⟨late_adm_mono hadm he2 hn2, hL.volume, hτ, hL.node.1, hA', hXm⟩ hv n4
  have hrunH : DiscRun c S KV (max KJ (4 / S.δ ^ (4 * S.k))) (2 * S.k) εH N3 AF Dt L τ js L.A Xm :=
    ⟨late_adm_mono hadm he3 hn3, hL.volume, hτ, hL.node.1, hA', hXm⟩
  have hrunA : DiscRun c S KV (max KJ (4 / S.δ ^ (4 * S.k))) (2 * S.k) εA N4 AF Dt L τ js L.A Xm :=
    ⟨late_adm_mono hadm he4 hn4, hL.volume, hτ, hL.node.1, hA', hXm⟩
  obtain ⟨clock, amp⟩ := compH_clock L hγL (Cκ + 1) g s X
  obtain ⟨amp1, amp2⟩ := amp (by linarith) hs0 hX0 (by linarith) hp1
  have hlip : ∀ i : Fin 4, IsLip (Return.chord (l := l) 1 i) := fun i =>
    (srcChord (l := l) ⟨1, 1, 0, 0⟩ i).2
  have hh1 : Real.exp (-L.p) ≤ Real.exp (-(g / 2)) := Real.exp_le_exp.2 (by linarith)
  have hh2 : Real.exp (-L.p) ≤ Real.exp (-(g / 8)) := Real.exp_le_exp.2 (by linarith)
  have F2 := fun i => HH l n Ωs P L τ js L.A t _ _ (Return.chord 1 i) ι Xm hrunH hv (hlip i)
    (Real.exp_pos _) amp1 hh1
  have F3 := fun i v => HA l n Ωs P L τ js L.A t _ _ (Return.chord 1 i) (κ v) ι (Y v) Xm hrunA
    (hY v) hv (hlip i) (Real.exp_pos _) amp2 hh2
  have F4 := fun i (z : Site l) => HA l n Ωs P L τ js L.A t _ _ (Return.chord 1 i) Unit ι
    (fun _ => unitMap z) Xm hrunA measurable_const hv (hlip i) (Real.exp_pos _) amp2 hh2
  obtain ⟨csm, hcsm⟩ : ∃ x, x = min (min csP csH) (min csA csT) := ⟨_, rfl⟩
  have ec : ∀ x, csm ≤ x → Real.exp (-(x * L.uSize)) ≤ Real.exp (-(csm * L.uSize)) :=
    fun x hx => Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hx hu0.le))
  have hc1 : csm ≤ csP := hcsm ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hc2 : csm ≤ csH := hcsm ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hc3 : csm ≤ csA := hcsm ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hc4 : csm ≤ csT := hcsm ▸ (min_le_right _ _).trans (min_le_right _ _)
  rw [← hcsm]
  refine (late_union_five (gridMeasure P) F0 F1 F2 F3 F4 (Real.exp_pos _).le (by positivity)
    (by positivity) (by positivity) ?_).trans ?_
  · rintro ω ⟨hA, hK, hG, hX, hN, hbad⟩ g0 g1 g2 g3 g4
    have hal := fun j (hj : j ≤ L.nT) => hall ω j hj fun i hi => hG i (hi.trans hj)
    have hpath : Late_Path (fun j => respHam' (L.H0 ω) (L.st ω j).2) L.E (L.dat ω) js L.nT m e
        (Ce * (1 + L.bi + √(1 + t) + (1 + t) / √L.uSize)) Cκ r s t L.uSize g CC C
        (fun j => L.t j - X) (Real.exp ((Cκ + 1) * (1 + s) + (s + X) / 100))
        (Real.exp (2 * (Cκ + 1) * (1 + s) + (s + X) / 200)) := by
      have hel' : ∀ j, L.el j = L.t j - X - r := fun j => by
        unfold Leg.el
        rw [hL.start.2]
        ring
      refine ⟨hL.node.1, hl2, fun j _ h2 => late_statePt hadm (hG j h2), by linarith,
        fun j h1 h2 => (htime j h1 h2).1, ?_, ?_, fun j h1 h2 x z => ?_, ?_,
        fun j h1 h2 x x' hx => ?_, hC1, hCC, hCκ.le, hrs, hs0, ⟨hg0, hgs⟩, n1, n2,
        fun j _ _ => (clock ω j _ (by ring)).1, fun j _ _ => (clock ω j _ (by ring)).2⟩
      · simp only [hL.node.2]; ring
      · simp only [hL.finish]; ring
      · refine ((hG j h2).entry x z).trans (late_entry_mono hCe ?_)
        rw [hel']
        linarith [(htime j h1 h2).2]
      · positivity
      · by_contra hn
        refine g0 ⟨hA, hK, x, x', hx, j, (hal j h2).1, (hal j h2).2, fun hr => hn ?_⟩
        unfold respKap at hr
        rw [hel'] at hr
        exact hr
    have hz : zeroOut (L.dat ω js) (Xm ω) ≤ Real.exp (-(c₁ * δ / 8 * (a * t))) :=
      late_zero_start (hpath.pt js le_rfl hL.node.1) (late_dat_m L ω js) (by linarith) hc.1 ha0 hs0
        hL.time.1 (hpath.entry js le_rfl hL.node.1) hpath.b_nonneg
        ((add_le_add_right (by linarith : (1 : ℝ) ≤ CC + 1) _).trans n3) _ hX hN
    refine hbad (hpath.good hK1 (fun v => Y v ω) (Xm ω) hX (one_le_pow₀ (by linarith))
      (fun j h1 h2 => ?_) (fun i hs j h1 h2 h3 o ho => ?_) (fun i v hF hs hp o h1 h2 => ?_)
      (fun i z hs hp o h1 h2 => ?_) m1 m2)
    · by_contra hn
      refine g1 ⟨hA, hX, hz, j, h1, (hal j h2).1, (hal j h2).2, fun hgood => hn ?_⟩
      rw [hg]
      exact hgood.first
    · by_contra hn
      exact g2 i ⟨hA, hX, hs, j, h1, (hal j h2).1, (hal j h2).2, h3, o, ho, not_le.1 hn⟩
    · by_contra hn
      exact g3 i v ⟨hA, hX, hF, hs, L.nT, hL.node.1, (hal _ le_rfl).1, (hal _ le_rfl).2, hp, o,
        h1, h2, not_le.1 hn⟩
    · by_contra hn
      exact g4 i z ⟨hA, hX, (late_firstSq_unit z).trans_le (one_le_pow₀ (by linarith)), hs, L.nT,
        hL.node.1, (hal _ le_rfl).1, (hal _ le_rfl).2, hp, o, h1, h2, not_le.1 hn⟩
  · refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have q0 : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
      simp [Site, ZMod.card, sq]
    have q1 : (0 : ℝ) ≤ card := Nat.cast_nonneg _
    have q2 : 1 ≤ (l : ℝ) ^ 2 := le_trans (by nlinarith) hul
    have q3 : 1 + t ≤ 1 + L.p := by linarith
    have q4 : 1 ≤ (card : ℝ) + (l : ℝ) ^ 2 := by linarith
    have q5 : 1 ≤ 1 + L.p := by linarith
    have q6 : 1 ≤ (1 + L.p) * (card + (l : ℝ) ^ 2) := one_le_mul_of_one_le_of_one_le q5 q4
    have q7 : 1 + t ≤ (1 + L.p) * (card + (l : ℝ) ^ 2) :=
      q3.trans (le_mul_of_one_le_right (by linarith) q4)
    obtain ⟨x, hx⟩ : ∃ x, x = Real.exp (-(csm * L.uSize)) := ⟨_, rfl⟩
    have x0 : 0 < x := hx ▸ Real.exp_pos _
    rw [q0, Fintype.card_fin, ← hx]
    calc _ ≤ x + (CT * (1 + t) * x + (4 * (CH * (1 + t) * x) +
          (4 * card * (CA * (1 + t) * x) + 4 * (l : ℝ) ^ 2 * (CA * (1 + t) * x)))) := by
          rw [hx]
          have := ec _ hc1
          have := ec _ hc2
          have := ec _ hc3
          have := ec _ hc4
          gcongr
      _ = x + CT * (1 + t) * x + 4 * CH * (1 + t) * x +
          4 * CA * ((1 + t) * (card + (l : ℝ) ^ 2)) * x := by ring
      _ ≤ 1 * ((1 + L.p) * (card + (l : ℝ) ^ 2)) * x + CT * ((1 + L.p) * (card + (l : ℝ) ^ 2)) * x +
          4 * CH * ((1 + L.p) * (card + (l : ℝ) ^ 2)) * x +
          4 * CA * ((1 + L.p) * (card + (l : ℝ) ^ 2)) * x := by
          gcongr
          rw [one_mul]
          exact le_mul_of_one_le_left x0.le q6
      _ = _ := by ring

/-- (37.6) [eq:L27] for `X = W(I − P)`, the application at the end of §37.3 [sub:discard-3]:
`W = ⊕_αW_α` with at most `u^{C₀}` parts known at the start of the leg, and `P` the direct sum of
the projections of Lemma 25 [lem:rank] at the time `s = δt`. The projection is one measurable
function of the Gram matrix and is made once. Its rank is at most `m₀(⌊au⌋ − 1)`, (37.5) [eq:L26]
holds, and both lines hold at the end `t`, for every map of a finite family known at `s` and for all
singletons. -/
theorem late_discard (KV KJ : ℝ) (ν : ℕ) (hKV : 1 ≤ KV) (hν : 4 ≤ ν) :
    ∃ c₁ c₅ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧ 0 < c₅ ∧
    ∃ Pr : ∀ N : ℕ, ℝ → Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ,
    (∀ N θ, Measurable (Pr N θ) ∧ ∀ Γ, (Pr N θ Γ)ᵀ = Pr N θ Γ ∧ Pr N θ Γ * Pr N θ Γ = Pr N θ Γ) ∧
    ∀ (S : LegStop) (low : Finset ℕ), S.Ok low → ∀ m : ℕ, 2 * m + 200 < S.k →
    ∃ a₀ : ℝ, 0 < a₀ ∧ a₀ ≤ 1 ∧ ∀ (CG Ce : ℝ) (e C₀ : ℕ), 0 ≤ CG → 0 ≤ Ce →
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 / 8 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    ∃ ε₁ C cs ε : ℝ, 0 < ε₁ ∧ 0 < C ∧ 0 < cs ∧ 0 < ε ∧ ∀ (c : LegLow) (Dt : ℝ), 0 < Dt →
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
      ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
        (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (L : Leg l n Ωs) (js : ℕ)
        (r X a s t : ℝ) (card : ℕ) (κ : Fin card → Type) [∀ v, Fintype (κ v)]
        (Y : ∀ v, GridSpace (Site l) n Ωs → Matrix (Site l) (κ v) ℝ) (m₀ N : ℕ)
        (W : Fin m₀ → GridSpace (Site l) n Ωs → Matrix (Site l) (Fin N) ℝ),
        LateRun c S ε N0 AF Dt ε₁ a₀ δ r X a s t L js →
        (∀ v, Measurable[gridPast (L.k₀ + js)] (Y v)) →
        (∀ α, Measurable[gridPast L.k₀] (W α)) → (m₀ : ℝ) ≤ L.uSize ^ C₀ →
        let Q : GridSpace (Site l) n Ωs → Matrix (Fin N × Fin m₀) (Fin N × Fin m₀) ℝ := fun ω =>
          blockDiagonal fun α => Pr N (Real.exp (-(c₅ * (a * s))))
            ((W α ω)ᵀ * (L.dat ω js).G.map Complex.im * W α ω)
        let Xm : GridSpace (Site l) n Ωs → Matrix (Site l) (Fin N × Fin m₀) ℝ := fun ω =>
          partsMap (fun α => W α ω) * (1 - Q ω)
      gridMeasure P (L.A ∩ {ω | KernelStart (L.dat ω 0) CG r X ∧
          (∀ α, RankStart CG e r X L (W α ω) ω) ∧
          (∀ j ≤ L.nT, RankGuard c S KV KJ Ce ν L ω j) ∧
          ¬ ((Q ω).rank ≤ m₀ * (⌊a * L.uSize⌋₊ - 1) ∧
            sumN (L.dat ω js) (fun _ => 0) 0 (Xm ω) ≤ Real.exp (-(c₁ * (a * s) / 2)) ∧
            LateGood (L.dat ω L.nT) m (Real.exp (-(c₁ * δ / 256 * (a * t)))) (L.uSize ^ e)
              (fun v => Y v ω) (Xm ω))}) ≤
        ENNReal.ofReal ((m₀ + C * (1 + L.p) * (card + (l : ℝ) ^ 2)) *
          Real.exp (-(cs * L.uSize))) * gridMeasure P L.A := by
  obtain ⟨c₅, hc5, Pr, hPr, H⟩ := rank_proj KV KJ ν hKV hν
  have hc1 : 0 < min (c₅ / 2) 1 := lt_min (by linarith) one_pos
  refine ⟨min (c₅ / 2) 1, c₅, hc1, min_le_right _ _, hc5, Pr, hPr, fun S low hS m hm => ?_⟩
  obtain ⟨a₀, ha0, ha1, H⟩ := H S low hS
  refine ⟨a₀, ha0, ha1, fun CG Ce e C₀ hCG hCe => ?_⟩
  obtain ⟨ε₁r, c₀, εr, hε1r, hc0, hεr, H⟩ := H CG Ce e hCG hCe
  obtain ⟨δ₀, hδ₀, hδ8, D⟩ := disc_late KV KJ _ ν hKV hν ⟨hc1, min_le_right _ _⟩ S low hS m hm
    CG Ce (e + C₀ + 3) hCG hCe
  refine ⟨δ₀, hδ₀, hδ8, fun δ hδ hδδ => ?_⟩
  obtain ⟨ε₁d, C, cs, εd, hε1d, hC, hcs, hεd, D⟩ := D δ hδ hδδ
  have h1 : 0 < c₅ / (4 * ((C₀ : ℝ) + 1)) := by positivity
  refine ⟨min (min ε₁r ε₁d) (c₅ / (4 * ((C₀ : ℝ) + 1))), C, min c₀ cs, min (min εr εd) (1 / 2),
    lt_min (lt_min hε1r hε1d) h1, hC, lt_min hc0 hcs, lt_min (lt_min hεr hεd) (by norm_num),
    fun c Dt hDt => ?_⟩
  obtain ⟨AF1, H⟩ := H c Dt hDt
  obtain ⟨AF2, D⟩ := D c Dt hDt
  refine ⟨max AF1 AF2, fun AF hAF => ?_⟩
  obtain ⟨N1, H⟩ := H AF ((le_max_left _ _).trans hAF)
  obtain ⟨N2, D⟩ := D AF ((le_max_right _ _).trans hAF)
  refine ⟨max N1 N2, ?_⟩
  intro l _ n Ωs _ P _ L js r X a s t card κ _ Y m₀ N W hL hY hW hm₀ Q Xm
  set ε₁ := min (min ε₁r ε₁d) (c₅ / (4 * ((C₀ : ℝ) + 1))) with hε₁
  have hε₁0 : 0 < ε₁ := lt_min (lt_min hε1r hε1d) h1
  have hadm := hL.adm
  obtain ⟨hu1, -, -⟩ := Leg.sizes (lt_min (lt_min hεr hεd) (by norm_num)) L hadm
  have hu2 : 2 ≤ L.uSize := by
    refine le_trans ?_ hu1
    rw [le_div_iff₀ (lt_min (lt_min hεr hεd) (by norm_num))]
    linarith [min_le_right (min εr εd) (1 / 2 : ℝ)]
  have hs : 0 ≤ s := by
    have h2 := hL.ratios.start
    have h3 := hL.ratios.late
    have h4 : 0 ≤ Real.log L.uSize := Real.log_nonneg (by linarith)
    by_contra h5
    nlinarith [mul_pos hε₁0 (neg_pos.2 (not_le.1 h5))]
  have hrank : ∀ α, RankRun c S εr N1 AF Dt ε₁r a₀ r X s a L js (W α) := fun α =>
    ⟨late_adm_mono hadm ((min_le_left _ _).trans (min_le_left _ _)) (le_max_left _ _), hL.gp_eq,
      hL.volume, hL.start, hL.node,
      late_ratios_mono hL.ratios hε₁0 hs ((min_le_left _ _).trans (min_le_left _ _)) le_rfl, hW α⟩
  have hlate : LateRun c S εd N2 AF Dt ε₁d 1 δ r X a s t L js :=
    ⟨late_adm_mono hadm ((min_le_left _ _).trans (min_le_right _ _)) (le_max_right _ _), hL.low,
      hL.gp_eq, hL.volume, hL.start, hL.node, hL.finish,
      late_ratios_mono hL.ratios hε₁0 hs ((min_le_left _ _).trans (min_le_right _ _)) ha1, hL.time⟩
  have hXm : Measurable[gridPast (L.k₀ + js)] Xm :=
    late_proj_meas hadm (fun N θ => (hPr N θ).1) js hW
  have B1 := fun α => H l n Ωs P L js N r X s a (W α) (hrank α)
  have B2 := D l n Ωs P L js r X a s t card κ Y _ Xm hlate hY hXm
  have B3 := (measure_union_le _ _).trans (add_le_add ((measure_iUnion_le _).trans
    (tsum_le_tsum B1)) B2)
  refine ((measure_mono (t := (⋃ α, L.A ∩ {ω | RankStart CG e r X L (W α ω) ω ∧
      (∀ j ≤ js, RankGuard c S KV KJ Ce ν L ω j) ∧
      ¬ ((Pr N (Real.exp (-(c₅ * (a * s))))
            ((W α ω)ᵀ * (L.dat ω js).G.map Complex.im * W α ω)).rank ≤ ⌊a * L.uSize⌋₊ - 1 ∧
        hsSq (outMat (L.dat ω js) (W α ω * (1 - Pr N (Real.exp (-(c₅ * (a * s))))
            ((W α ω)ᵀ * (L.dat ω js).G.map Complex.im * W α ω)))) ≤
          Real.exp (-(c₅ * (a * s) / 2)))}) ∪ _) ?_).trans B3).trans ?_
  · rintro ω ⟨hA, hK, hR, hG, hbad⟩
    by_cases hall : ∀ α, (Pr N (Real.exp (-(c₅ * (a * s))))
            ((W α ω)ᵀ * (L.dat ω js).G.map Complex.im * W α ω)).rank ≤ ⌊a * L.uSize⌋₊ - 1 ∧
        hsSq (outMat (L.dat ω js) (W α ω * (1 - Pr N (Real.exp (-(c₅ * (a * s))))
            ((W α ω)ᵀ * (L.dat ω js).G.map Complex.im * W α ω)))) ≤
          Real.exp (-(c₅ * (a * s) / 2))
    · refine Or.inr ⟨hA, hK, hG, ?_⟩
      obtain ⟨d1, d2, d3⟩ := late_parts_det (late_statePt hadm (hG js hL.node.1))
        (fun α => W α ω) (fun α => Pr N (Real.exp (-(c₅ * (a * s))))
          ((W α ω)ᵀ * (L.dat ω js).G.map Complex.im * W α ω))
        (fun α => ((hPr N _).2 _)) (fun α => (hall α).1) (fun α => (hall α).2)
        (F := L.uSize ^ e) (fun α => (hR α).cols)
      have d4 := late_size_pow hu2 ⟨hL.ratios.slope.1, hL.ratios.slope.2.trans ha1⟩ rfl hm₀ rfl d3
      have d5 := d2.trans (late_parts_rate (c₁ := min (c₅ / 2) 1) hL.ratios hs (by linarith)
        hadm.bi_small.1 (min_le_left _ _) hε₁0 (min_le_right _ _) hm₀)
      refine ⟨d4, d5, fun hgood => hbad ⟨d1, d5, late_good_mono ?_ hgood⟩⟩
      exact pow_le_pow_right₀ (by linarith) (by omega)
    · obtain ⟨α, hα⟩ := not_forall.1 hall
      exact Or.inl (Set.mem_iUnion.2 ⟨α, hA, hR α, fun j hj => hG j (hj.trans hL.node.1), hα⟩)
  · have hu0 : 0 ≤ L.uSize := by linarith
    have hp : 0 ≤ L.p := zero_le_one.trans hadm.one_le_p
    have e1 : ∀ x, x = c₀ ∨ x = cs → Real.exp (-(x * L.uSize)) ≤
        Real.exp (-(min c₀ cs * L.uSize)) := fun x hx => by
      refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right ?_ hu0))
      rcases hx with rfl | rfl
      · exact min_le_left _ _
      · exact min_le_right _ _
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, ← add_mul]
    refine mul_le_mul_left ?_ _
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (e1 _ (Or.inl rfl)) (by positivity))
      (mul_le_mul_of_nonneg_left (e1 _ (Or.inr rfl)) (by positivity))

end AndersonEdge
