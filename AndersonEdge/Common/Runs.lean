module

public import AndersonEdge.Common.ForestTail
public import AndersonEdge.Common.Step

/-!
# The entrance at `i` on the native operator

§25.7 [sub:common-path-7]: all intervals and returns on one probability space, the event on which no
tile is left after the last return, and the event `F_i` for the operator without corrections.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial Anderson2D.Forest

noncomputable section

namespace AndersonEdge

/-- The grids of Proposition 22 [pr:common] at the size `u`: the sizes, the edge family with
`dd ≤ d₀`, and nodes at a prescribed finite set `Tm` of physical times and at `s_w`, where the extra
coins carry the seeds. -/
structure CommonGrid (l : ℕ) [NeZero l] (ε d₀ AF Dt N0 : ℝ) (Tm : Finset ℝ) {n : ℕ}
    {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k))
    (u M dd h Ng x : ℝ) (g : GridNodes n) (n₀ kw : ℕ) : Prop where
  /-- The ranges of the parameters and the mesh. -/
  grid : NodeGrid ε l u h (4 - dd) (upT u) Ng x N0 AF Dt g n₀
  /-- The edge family. -/
  edge : EdgeGrid u (upT u) M dd h ∧ dd ≤ d₀
  /-- The times. -/
  times : ∀ s ∈ Tm, ∃ k ≤ n, n₀ ≤ k ∧ physTime g h k = s
  /-- The seeds. -/
  seeds : n₀ ≤ kw ∧ HasSeeds P g u h kw

/-- The probability along the intervals: if each event contains the next one up to `δ`, the last one
fails with probability at most that of the first one plus `Nδ`. -/
theorem chain_events {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {N : ℕ} {A : ℕ → Set Ω}
    {δ₀ δ : ENNReal} (h0 : μ (A 0)ᶜ ≤ δ₀) (hA : ∀ m < N, A (m + 1) ⊆ A m)
    (h : ∀ m < N, μ (A m \ A (m + 1)) ≤ δ) : μ (A N)ᶜ ≤ δ₀ + N * δ := by
  induction N with
  | zero => simpa using h0
  | succ N ih =>
    have h1 := ih (fun m hm => hA m (by omega)) (fun m hm => h m (by omega))
    have hs : (A (N + 1))ᶜ ⊆ (A N)ᶜ ∪ A N \ A (N + 1) := fun ω hω => by
      by_cases hc : ω ∈ A N
      · exact Or.inr ⟨hc, hω⟩
      · exact Or.inl hc
    refine (measure_mono hs).trans ((measure_union_le _ _).trans
      ((add_le_add h1 (h N (Nat.lt_succ_self N))).trans_eq ?_))
    push_cast
    rw [add_assoc, add_mul, one_mul]

/-! ### Sizes, nodes and finite lists of constants -/

/-- The clock is at least `32`. -/
private theorem runs_clock {u : ℝ} (hu : 1 ≤ u) : 32 ≤ upT u := by
  have := Real.one_le_rpow hu (show (0 : ℝ) ≤ 0.9 by norm_num)
  unfold upT
  linarith

/-- A lower bound of `u` from the range `1/ε ≤ u`. -/
private theorem runs_ge {ε U u : ℝ} (hε : 0 < ε) (h : ε ≤ 1 / U) (hu : 1 / ε ≤ u) :
    U ≤ u := by
  have h1 := (one_div_le_one_div_of_le hε h).trans hu
  rwa [one_div_one_div] at h1

/-- The physical times increase along the nodes. -/
private theorem runs_mono {n : ℕ} (g : GridNodes n) {h : ℝ} {i j : ℕ} (hij : i ≤ j) :
    physTime g h i ≤ physTime g h j := by
  have h1 : gridTime g i ≤ gridTime g j :=
    g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n hij))
  unfold physTime
  linarith

/-- The order of two nodes with different times. -/
private theorem runs_lt {n : ℕ} (g : GridNodes n) {h : ℝ} {i j : ℕ}
    (hij : physTime g h i < physTime g h j) : i < j := by
  by_contra hc
  exact absurd (runs_mono g (h := h) (not_lt.1 hc)) (not_le.2 hij)

/-- The conditions on the grid weaken as `ε` grows and `N₀` decreases. -/
private theorem runs_grid {l : ℕ} [NeZero l] {ε ε' : ℝ} (hε : 0 < ε) (he : ε ≤ ε') {n : ℕ}
    {u h E T Ng x N0 N0' AF Dt : ℝ} {g : GridNodes n} {n₀ : ℕ}
    (H : NodeGrid ε l u h E T Ng x N0 AF Dt g n₀) (h0 : N0' ≤ N0) (hT : 0 ≤ T) :
    NodeGrid ε' l u h E T Ng x N0' AF Dt g n₀ := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := H.sizes
  exact ⟨H.scale.mono hε he hT, ⟨g1, g2, g3, h0.trans g4, g5⟩, H.start, H.last⟩

/-- A lower bound of finitely many positive numbers. -/
private theorem runs_min (N : ℕ) (f : ℕ → ℝ) (hf : ∀ m < N, 0 < f m) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ m < N, ε ≤ f m := by
  induction N with
  | zero => exact ⟨1, one_pos, fun m hm => absurd hm (Nat.not_lt_zero m)⟩
  | succ N ih =>
    obtain ⟨ε, h0, h1⟩ := ih fun m hm => hf m (by omega)
    refine ⟨min ε (f N), lt_min h0 (hf N (Nat.lt_succ_self N)), fun m hm => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with h | rfl
    · exact (min_le_left _ _).trans (h1 m h)
    · exact min_le_right _ _

/-- An upper bound of finitely many numbers. -/
private theorem runs_max (N : ℕ) (f : ℕ → ℝ) : ∃ b : ℝ, ∀ m < N, f m ≤ b := by
  induction N with
  | zero => exact ⟨0, fun m hm => absurd hm (Nat.not_lt_zero m)⟩
  | succ N ih =>
    obtain ⟨b, h1⟩ := ih
    refine ⟨max b (f N), fun m hm => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with h | rfl
    · exact (h1 m h).trans (le_max_left _ _)
    · exact le_max_right _ _

/-- Exponents of the tests for finitely many orders at once, §25.1 [sub:common-path-1]. -/
private theorem runs_exps (N : ℕ) (k : ℕ → ℕ) : ∃ θ : ℝ, (0 < θ ∧ θ ≤ 1 / 1000) ∧
    ∀ m < N, TestExp (k (m + 1)) (1 / 200) θ (θ / 10 ^ 9) := by
  obtain ⟨b, hb⟩ := runs_max N fun m => (k (m + 1) : ℝ)
  obtain ⟨K, hK⟩ : ∃ K, K = max b 0 := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := hK ▸ le_max_right _ _
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 1 / (40000 * (K + 15)) := ⟨_, rfl⟩
  have h0 : 0 < θ := by rw [hθ]; positivity
  have h1 : θ ≤ 1 / 40000 := by
    rw [hθ]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  refine ⟨θ, ⟨h0, by linarith⟩, fun m hm => ⟨by norm_num,
    ⟨h0, le_min (by linarith) ?_⟩, by positivity, by gcongr; norm_num⟩⟩
  have h2 : (k (m + 1) : ℝ) ≤ K := (hb m hm).trans (hK ▸ le_max_left _ _)
  have h3 : (0 : ℝ) ≤ k (m + 1) := Nat.cast_nonneg _
  rw [hθ]
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

/-- The loss `(1 − α₁)^N` of the lower bound over `N ≤ 2s` half units and the constant `lo` stay
above `e^{−θs/50000}`, §25.4 [sub:common-path-4]. -/
private theorem runs_loss {θ α₁ lo η t₀ s : ℝ} {N : ℕ} (hθ : 0 < θ) (hα₁ : α₁ = θ / 10 ^ 7)
    (hα0 : 0 < α₁ ∧ α₁ ≤ 1 / 100) (hlo : 0 < lo) (hη : 0 < η)
    (r5 : η * (10 ^ 6 * (|Real.log lo| + 1)) ≤ θ) (ht : 1 ≤ η * t₀) (hs : t₀ ≤ s) (hs0 : 0 ≤ s)
    (hN : (N : ℝ) ≤ 2 * s) : Real.exp (-(θ * s / 50000)) ≤ (1 - α₁) ^ N * lo := by
  have h1 := span_loss hα0 (η := θ / 10 ^ 6) (by rw [hα₁]; linarith) hN
  have h2 : Real.exp (-(θ / 10 ^ 6 * s)) ≤ lo := by
    rw [← Real.le_log_iff_exp_le hlo]
    have h3 := neg_abs_le (Real.log lo)
    have h4 : |Real.log lo| + 1 ≤ θ / 10 ^ 6 * s := by
      have h6 : η * t₀ ≤ η * s := by gcongr
      have h7 : 0 ≤ |Real.log lo| + 1 := by positivity
      calc |Real.log lo| + 1 ≤ (|Real.log lo| + 1) * (η * s) :=
            le_mul_of_one_le_right h7 (by linarith)
        _ = η * (10 ^ 6 * (|Real.log lo| + 1)) * (s / 10 ^ 6) := by ring
        _ ≤ θ * (s / 10 ^ 6) := by gcongr
        _ = _ := by ring
    linarith
  have h3 : Real.exp (-(θ * s / 50000)) ≤
      Real.exp (-(θ / 10 ^ 6 * s)) * Real.exp (-(θ / 10 ^ 6 * s)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : 0 ≤ θ * s := mul_nonneg hθ.le hs0
    nlinarith
  exact h3.trans (mul_le_mul h1 h2 (Real.exp_pos _).le (pow_nonneg (by linarith [hα0.2]) _))

/-- The mesh of the annular theorem and the mesh of the physical path are small for large `u`:
`u/M = d + (log M)/(4πM)` and `h² = (u/M)/(1 − e^{−T})`, (15.4) [eq:dictionary]. -/
private theorem runs_mesh : ∃ u₀ : ℝ, 1 < u₀ ∧ ∀ u M dd h : ℝ, u₀ ≤ u →
    EdgeGrid u (upT u) M dd h → dd ≤ 1 / 80000 → annH u M ≤ 1 / 200 ∧ h ≤ 1 / 4 := by
  refine ⟨100000, by norm_num, fun u M dd h hu hg hd => ?_⟩
  have hu0 : 0 < u := by linarith
  have hM1 := hg.one_le
  have hM0 : 0 < M := by linarith
  have hπ := Real.pi_gt_three
  have hlog : Real.log M ≤ 2 * Real.sqrt M := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hM0)
    rw [Real.log_sqrt hM0.le] at h1
    linarith
  have hsq := Real.sq_sqrt hM0.le
  have hs1 : 1 ≤ Real.sqrt M := Real.one_le_sqrt.2 hM1
  have hL : Real.log M / (4 * Real.pi) ≤ Real.sqrt M / 6 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hs := hg.size
  -- `M` is large
  have hdM : M * dd ≤ M * (1 / 80000) := mul_le_mul_of_nonneg_left hd hM0.le
  have hsM : 20000 ≤ Real.sqrt M := by
    by_contra hc
    have hc := not_le.1 hc
    nlinarith
  have huM : u ≤ M * (1 / 40000) := by nlinarith
  have hw : u / M ≤ 1 / 40000 := by rw [div_le_iff₀ hM0]; linarith
  have hw0 : 0 ≤ u / M := by positivity
  have hT := runs_clock (show 1 ≤ u by linarith)
  have hq : 1 / 2 ≤ 1 - Real.exp (-upT u) := by
    have h1 : Real.exp (-upT u) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
    linarith [Real.exp_neg_one_lt_d9]
  refine ⟨Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩, ?_⟩
  have huγ : 0 < u * edgeVar M (upT u) :=
    mul_pos hu0 (one_div_pos.2 (mul_pos hM0 (by linarith)))
  have hh0 : 0 < h := hg.mesh ▸ Real.exp_pos _
  have hh : h ^ 2 = u / (M * (1 - Real.exp (-upT u))) := by
    rw [hg.mesh, ← Real.exp_natCast_mul, edgeLog,
      show ((2 : ℕ) : ℝ) * -(-Real.log (u * edgeVar M (upT u)) / 2) =
        Real.log (u * edgeVar M (upT u)) by push_cast; ring, Real.exp_log huγ, edgeVar, mul_one_div]
  have h2 : h ^ 2 ≤ (1 / 4) ^ 2 := by
    rw [hh, div_le_iff₀ (mul_pos hM0 (by linarith))]
    nlinarith
  exact (pow_le_pow_iff_left₀ hh0.le (by norm_num) two_ne_zero).1 h2

/-- A bound `w e^{−(a+b)T} ≤ e^{−aT}` for `w ≤ e^{bT}`. -/
private theorem runs_exp {w a b T : ℝ} (hw : w ≤ Real.exp (b * T)) :
    w * Real.exp (-((a + b) * T)) ≤ Real.exp (-(a * T)) := by
  refine (mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  ring_nf

/-! ### The start of the first interval and the active tiles -/

section Warm

variable {l : ℕ} [NeZero l]

/-- The facts of the root at a point of the domain. -/
private theorem runs_root {H : Matrix (Site l) (Site l) ℂ} {E γ : ℝ}
    {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H E γ) :
    (∀ x, (stateData' H E γ p).ν x = (stateData' H E γ p).G x x) ∧
      ∀ x, 0 < (stateData' H E γ p).y x := by
  obtain ⟨q, hq⟩ := (show ∃ ν q, _ from hp).choose_spec
  have e : rootField' H E γ p = (show ∃ ν q, _ from hp).choose := by
    unfold rootField'; exact dite_eq_left hp
  rw [← e] at hq
  exact ⟨hq.1.2.1, hq.1.2.2⟩

omit [NeZero l] in
/-- With all cells kept the sum of the retained blocks of (24.1) [eq:G59] is the sum of the
layers. -/
private theorem runs_blockSum {nl : ℕ} (cg : Fin nl → CellGrid l)
    (B : Fin nl → Matrix (Site l) (Site l) ℂ) :
    blockSum cg B (fun _ => Finset.univ) = ∑ j, B j := by
  unfold blockSum
  refine Finset.sum_congr rfl fun j _ => ?_
  ext x y; simp

/-- The initial estimate of §16.3 [sub:sources-3] is monotone in its constant. -/
private theorem runs_kernel {d : RespData l} {C C' r X : ℝ} (hr : 0 ≤ r) (hC : C ≤ C')
    (h : KernelStart d C r X) : KernelStart d C' r X := by
  have h0 : C * (1 + r) ≤ C' * (1 + r) := by gcongr
  refine ⟨fun x z => (h.1 x z).trans ?_, fun x => ⟨(h.2 x).1, (h.2 x).2.trans (by gcongr)⟩⟩
  gcongr

/-- The operator of §25.4 [sub:common-path-4] with measurable residuals is measurable. -/
private theorem runs_tileOp_meas {kt : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {R : Ω → TileIndex kt kt → Matrix (Site l) (Site l) ℂ} (h : ∀ a, Measurable fun ω => R ω a)
    (S : Finset (TileIndex kt kt)) : Measurable fun ω => tileOp (R ω) S := by
  unfold tileOp
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  simp only [Matrix.sub_apply, Matrix.sum_apply]
  exact measurable_const.sub (Finset.measurable_sum _ fun b _ =>
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (h b)))

/-- A function of a finite set that is known is known. -/
private theorem runs_meas_pick {Ω α β : Type*} [Finite α] {mΩ : MeasurableSpace Ω}
    [MeasurableSpace β] {X : Ω → Finset α} (hX : ∀ S, MeasurableSet {ω | X ω = S})
    {f : Finset α → Ω → β} (hf : ∀ S, Measurable (f S)) : Measurable fun ω => f (X ω) ω := by
  intro B hB
  have e : (fun ω => f (X ω) ω) ⁻¹' B = ⋃ S, {ω | X ω = S} ∩ f S ⁻¹' B := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
    exact ⟨fun h => ⟨X ω, rfl, h⟩, by rintro ⟨S, rfl, h⟩; exact h⟩
  rw [e]
  exact MeasurableSet.iUnion fun S => (hX S).inter (hf S hB)

variable {kt : ℕ} [NeZero kt] {Ω : Type} {mp : MeasurableSpace Ω} [MeasurableSpace Ω]
  {μ : Measure Ω} {κ Ca u h T : ℝ} {A : Set Ω} {Fa : TileIndex kt kt → Finset (Site l)}
  {R : Ω → TileIndex kt kt → Matrix (Site l) (Site l) ℂ} {BA : Ω → TileIndex kt kt → ℝ}
  {X : Ω → Finset (TileIndex kt kt)}

/-- An inactive tile has no residual on the event, so the operator with the residual of the active
tiles is the operator with the residual of all tiles, §25.4 [sub:common-path-4]. -/
private theorem runs_active_op (hR : TileSum mp μ κ Ca u h T A Fa R BA) (hu : 1 ≤ u)
    (hX : ∀ ω a, a ∈ X ω ↔ 0 < actCh A R BA ω a) {ω : Ω} (hω : ω ∈ A) :
    tileOp (R ω) (X ω) = tileOp (R ω) Finset.univ := by
  have h1 : ∑ a ∈ X ω, R ω a = ∑ a, R ω a := by
    refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_
    by_contra hne
    obtain ⟨h2, h3⟩ := actCh_min hR hu hω hne
    refine ha ((hX ω a).2 ?_)
    rw [h2]
    exact (Real.rpow_pos_of_pos (by linarith) _).trans_le h3
  rw [tileOp, tileOp, h1]

/-- The set of the active tiles is known at `s_w`, §25.4 [sub:common-path-4]. -/
private theorem runs_active_meas (hR : TileSum mp μ κ Ca u h T A Fa R BA)
    (hX : ∀ ω a, a ∈ X ω ↔ 0 < actCh A R BA ω a) (S : Finset (TileIndex kt kt)) :
    MeasurableSet[mp] {ω | X ω = S} := by
  classical
  have hB : ∀ a, MeasurableSet[mp] {ω | 0 < actCh A R BA ω a} := fun a => by
    have h1 : MeasurableSet[mp] {ω | ω ∈ A ∧ R ω a ≠ 0} :=
      hR.meas.1.inter ((hR.meas.2 a).1 (measurableSet_singleton 0).compl)
    have h2 : Measurable[mp] fun ω => actCh A R BA ω a := by
      unfold actCh
      exact Measurable.ite h1 (hR.meas.2 a).2 measurable_const
    exact h2 measurableSet_Ioi
  have e : {ω | X ω = S} = ⋂ a, {ω | 0 < actCh A R BA ω a ↔ a ∈ S} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.ext_iff, hX]
  rw [e]
  refine MeasurableSet.iInter fun a => ?_
  by_cases ha : a ∈ S
  · simpa only [ha, iff_true] using hB a
  · simp only [ha, iff_false]
    exact (hB a).compl

end Warm

section Start

variable {l n kt : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
  [∀ k, MeasurableSpace (Ωs k)]

/-- The lists and the entrance data for the residual of all tiles give those for the residual of the
active tiles, §25.4 [sub:common-path-4]. -/
private theorem runs_active {κ ε CG u h E T : ℝ} {c : LegLow} {k : ℕ} {Ck e : ℝ} {m₀ : ℂ}
    {G : CellGrid l} {g : GridNodes n} {n₀ k₀ : ℕ}
    {R : GridSpace (Site l) n Ωs → TileIndex kt kt → Matrix (Site l) (Site l) ℂ}
    {X : GridSpace (Site l) n Ωs → Finset (TileIndex kt kt)} {A : Set (GridSpace (Site l) n Ωs)}
    (hop : ∀ ω ∈ A, tileOp (R ω) (X ω) = tileOp (R ω) Finset.univ)
    (hm : Measurable[gridPast k₀] fun ω => tileOp (R ω) (X ω))
    (hb : ∀ ω, BaseMat (tileOp (R ω) (X ω)) c.aH ((l : ℝ) ^ 2))
    (H : LegStart κ ε CG c k Ck e m₀ G u h E T g n₀ k₀ (fun ω => tileOp (R ω) Finset.univ) A) :
    LegStart κ ε CG c k Ck e m₀ G u h E T g n₀ k₀ (fun ω => tileOp (R ω) (X ω)) A :=
  { node := H.node
    meas := ⟨H.meas.1, hm⟩
    base := hb
    pert := fun ω hω => by rw [hop ω hω]; exact H.pert ω hω
    root := fun ω hω => by rw [hop ω hω]; exact H.root ω hω
    state := fun ω hω => by rw [hop ω hω]; exact H.state ω hω
    kernel := fun ω hω => by rw [hop ω hω]; exact H.kernel ω hω
    center := H.center }

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The conclusions at a node see the operator of the interval at the history only. -/
private theorem runs_test {p : GoodPar} {m₀ : ℂ} {κ CD e b u h E T : ℝ} {g : GridNodes n}
    {n₀ k₀ j : ℕ} {H0 H0' : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ}
    {ω : GridSpace (Site l) n Ωs} (h1 : H0 ω = H0' ω)
    (H : LegTest p m₀ κ CD e b u h E T g n₀ k₀ H0 j ω) :
    LegTest p m₀ κ CD e b u h E T g n₀ k₀ H0' j ω := by
  unfold LegTest at H ⊢
  rwa [h1] at H

/-- The lists for the residual of all tiles give those for the residual of the active tiles, since a
list near an active tile is near a tile, §25.4 [sub:common-path-4]. -/
private theorem runs_active_lists {ι : Type} {κ CD e u h E : ℝ} {g : GridNodes n}
    {n₀ k₀ k₁ : ℕ} {Fa : TileIndex kt kt → Finset (Site l)} {kk : ι → ℕ}
    {S : ∀ i, Matrix (Site l) (Fin (kk i)) ℝ} {c₂ lo H : ℝ} {p : GoodPar} {m₀ : ℂ}
    {R : GridSpace (Site l) n Ωs → TileIndex kt kt → Matrix (Site l) (Site l) ℂ}
    {X : GridSpace (Site l) n Ωs → Finset (TileIndex kt kt)} {A B : Set (GridSpace (Site l) n Ωs)}
    (hop : ∀ ω ∈ A, tileOp (R ω) (X ω) = tileOp (R ω) Finset.univ) (hB : B ⊆ A)
    (hL : ListsOK κ CD e u h E g n₀ k₀ k₁ Fa S c₂ lo H p m₀ R (fun _ => Finset.univ) B) :
    ListsOK κ CD e u h E g n₀ k₀ k₁ Fa S c₂ lo H p m₀ R X B := by
  intro ω hω b hb htest i hi
  have h1 := hop ω (hB hω)
  rw [h1]
  refine hL ω hω b hb (fun j hj1 hj2 => runs_test (by exact h1) (htest j hj1 hj2)) i
    fun x j hx => ?_
  obtain ⟨s, hs, hd⟩ := hi x j hx
  exact ⟨s, Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.subset_univ _) hs,
    hd⟩

/-- The smallness of an interval weakens. -/
private theorem runs_leg_mono {κ ε ε' CG u h E T : ℝ} {c : LegLow} {k : ℕ} {Ck e : ℝ} {m₀ : ℂ}
    {G : CellGrid l} {g : GridNodes n} {n₀ k₀ : ℕ}
    {H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ}
    {A : Set (GridSpace (Site l) n Ωs)} (hε : ε ≤ ε') (hT : 0 ≤ T)
    (H : LegStart κ ε CG c k Ck e m₀ G u h E T g n₀ k₀ H0 A) :
    LegStart κ ε' CG c k Ck e m₀ G u h E T g n₀ k₀ H0 A :=
  { H with
    node := ⟨H.node.1, H.node.2.1, H.node.2.2.1,
      H.node.2.2.2.trans (mul_le_mul_of_nonneg_right hε hT)⟩
    center := ⟨H.center.1, H.center.2.1, H.center.2.2.trans hε⟩ }

end Start

set_option maxHeartbeats 1000000 in
-- one proof gives all fields of the entrance data at once
/-- The start of the first interval, §25.4 [sub:common-path-4], for every smallness of the interval
and every order: the warm host of §25.3 [sub:common-path-3] at `s_w = 60 log u` with the residual of
all tiles has the entrance data `LegStart`, with (24.3) [eq:G61] from the event of the native
potential. The operator with the residual of any set of tiles has the crude bound. -/
private theorem runs_warm (hE : EdgeListsStmt) (a : ℝ) (ha : 0 < a) (low : Finset ℕ)
    (hlow : 0 ∈ low ∧ 60 ∈ low ∧ ∀ j ∈ low, j = 0 ∨ 60 ≤ j) :
    ∃ (c : LegLow) (κ Ca CG B Y d₀ : ℝ), c.Ok ∧ c.low = low ∧ c.Clab = 652 ∧ c.qin = 5 / 8 ∧
      (1 / 16 ≤ c.ym ∧ c.Yp ≤ 1) ∧ 3 ≤ κ ∧ 0 ≤ Ca ∧ 0 ≤ CG ∧ 1 ≤ B ∧ 1 ≤ Y ∧ 0 < d₀ ∧
      ∀ k : ℕ, ∃ Ck : ℝ,
    ∀ e₀ cs Cs CL Cl : ℝ, 0 < e₀ → 0 < cs → 0 < Cs → 0 < CL → 0 ≤ Cl →
    ∃ c' ε : ℝ, 0 < c' ∧ 0 < ε ∧ ∀ (u M dd h : ℝ) (l : ℕ) [NeZero l],
    PhysScale 1 d₀ u (upT u) M dd h l → NatScale ε l u h (4 - dd) (upT u) →
    ∀ (ι : Type) [Fintype ι] (kk : ι → ℕ)
      (S : ∀ i, Matrix (Site l) (Fin (kk i)) ℝ), ListFam h u B cs Cs CL Cl kk S →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ i, MeasurableSpace (Ωs i)] (P : ∀ i, Measure (Ωs i))
      [∀ i, IsProbabilityMeasure (P i)] (g : GridNodes n) (n₀ kw : ℕ), n₀ ≤ kw → kw ≤ n →
      physTime g h n₀ = 0 → HasSeeds P g u h kw →
    ∃ (kt : ℕ) (_ : NeZero kt) (Fa : TileIndex kt kt → Finset (Site l))
      (R : GridSpace (Site l) n Ωs → TileIndex kt kt → Matrix (Site l) (Site l) ℂ)
      (BA : GridSpace (Site l) n Ωs → TileIndex kt kt → ℝ) (A : Set (GridSpace (Site l) n Ωs))
      (m₀ : ℂ) (G : CellGrid l),
      TileSum (gridPast kw) (gridMeasure P) κ Ca u h (upT u) A Fa R BA ∧
      gridMeasure P Aᶜ ≤ ENNReal.ofReal (Real.exp (-(a * upT u))) ∧
      (∀ ω X, BaseMat (tileOp (R ω) X) c.aH ((l : ℝ) ^ 2)) ∧
      (∀ εl, e₀ ≤ εl → 60 * Real.log u ≤ εl * upT u →
        LegStart (2 * κ + 1) εl CG c k Ck e₀ m₀ G u h (4 - dd) (upT u) g n₀ kw
          (fun ω => tileOp (R ω) Finset.univ) A) ∧
      ∀ ω ∈ A, (∀ x, Y⁻¹ ≤ (nodeSt g u (4 - dd) n₀ (tileOp (R ω) Finset.univ) kw ω).y x ∧
          (nodeSt g u (4 - dd) n₀ (tileOp (R ω) Finset.univ) kw ω).y x ≤ Y) ∧
        ∀ i, GramCount (nodeSt g u (4 - dd) n₀ (tileOp (R ω) Finset.univ) kw ω) (S i) c' := by
  obtain ⟨c, κ, Ca, C₀, B, Y, d₀, hc, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, HW⟩ :=
    warm_start hE (a + 1) (1 / 32) 652 (by linarith) (by norm_num) (by norm_num) low hlow
  obtain ⟨CK, hCK, HK⟩ := entranceCap_blocks κ C₀ (by linarith) h9.le
  obtain ⟨εp, hεp, HP⟩ := tileOp_pert κ Ca (by linarith)
  obtain ⟨uN, HN⟩ := natEvent_prob κ (a + 1) h7 (by linarith)
  refine ⟨c, κ, Ca, max CK C₀, B, Y, d₀, hc, h1, h3, h4, h6, h7, h8,
    h9.le.trans (le_max_right _ _), h10, h11, h12, fun k => ?_⟩
  obtain ⟨Ck, HW⟩ := HW k
  refine ⟨Ck, fun e₀ cs Cs CL Cl b1 b2 b3 b4 b5 => ?_⟩
  obtain ⟨c', u₀, hc', HW⟩ := HW e₀ cs Cs CL Cl b1 b2 b3 b4 b5
  refine ⟨c', (max (max (1 / εp) u₀) (max uN 3))⁻¹, hc', by positivity, ?_⟩
  intro u M dd h l _ hph hsc ι _ kk S hS n Ωs _ P _ g n₀ kw hn hkn h0 hs
  have hmx : max (max (1 / εp) u₀) (max uN 3) ≤ u := by simpa using hsc.large
  have hu3 : 3 ≤ u := (le_max_right _ _).trans ((le_max_right _ _).trans hmx)
  have huN : uN ≤ u := (le_max_left _ _).trans ((le_max_right _ _).trans hmx)
  have hu₀ : u₀ ≤ u := (le_max_right _ _).trans ((le_max_left _ _).trans hmx)
  have hup : 1 / εp ≤ u := (le_max_left _ _).trans ((le_max_left _ _).trans hmx)
  have hεle : (max (max (1 / εp) u₀) (max uN 3))⁻¹ ≤ εp := by
    rw [inv_le_comm₀ (by positivity) hεp, ← one_div]
    exact (le_max_left _ _).trans (le_max_left _ _)
  have hT1 : 32 ≤ upT u := runs_clock (by linarith)
  have hT : 0 < upT u := by linarith
  have hscp : NatScale εp l u h (4 - dd) (upT u) :=
    ⟨hsc.base, hup, hsc.log_small.trans (by gcongr), hsc.clock.trans (by gcongr), hsc.side⟩
  obtain ⟨kt, ikt, Fa, R, BA, A, m₀, G, d1, d2, d3, d4⟩ :=
    HW u M dd h l hu₀ hph ι kk S hS n Ωs P g n₀ kw hn h0 hs
  obtain ⟨N, hNdef⟩ : ∃ N : Set (GridSpace (Site l) n Ωs),
    N = {ω | LocalGood h (u ^ κ) 0 (u ^ κ) (nativeX g (1 / u) n₀ kw ω)} := ⟨_, rfl⟩
  have hNm : MeasurableSet[gridPast kw] N := hNdef ▸ natEvent_node g (1 / u) h _ 0 _ hn
  have hlog : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
  have hh := hsc.base.mesh
  have hl14 : Real.log l ≤ 14 * u := by
    have hl0 : (0 : ℝ) < l := by exact_mod_cast NeZero.pos l
    have e1 : Real.log (h * l) ≤ 6 * upT u := by
      rw [Real.log_le_iff_le_exp (mul_pos hh.1 hl0)]; exact hsc.side.2
    have := hph.clock.2
    have e2 := hsc.base.log_le
    rw [Real.log_mul hh.1.ne' hl0.ne'] at e1
    rw [one_div, Real.log_inv] at e2
    linarith
  have hNP : gridMeasure P Nᶜ ≤ ENNReal.ofReal (Real.exp (-((a + 1) * u))) := by
    refine (measure_mono ?_).trans (HN l u h (4 - dd) huN hsc.base hl14 n g n₀ Ωs P (hn.trans hkn)
      (by unfold physTime at h0; linarith))
    rw [hNdef]
    exact Set.compl_subset_compl.2 fun ω hω => hω kw hn hkn
  have hw : physTime g h kw = 60 * Real.log u := hs.1
  have hV : (1 : ℝ) ≤ (l : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ l := by exact_mod_cast NeZero.pos l
    nlinarith
  have hP := fun ω X => HP l kt _ (gridPast kw) (gridMeasure P) u h (4 - dd) _ Fa R BA hscp d1 ω X
  have hbase : ∀ ω X, BaseMat (tileOp (R ω) X) c.aH ((l : ℝ) ^ 2) := fun ω X =>
    ⟨(hP ω X).1.1, Anderson2D.Evol.lateSteps_opNormLe_mono (hP ω X).1.2 (by positivity)
      (Real.rpow_le_rpow_of_exponent_le hV h5)⟩
  refine ⟨kt, ikt, Fa, R, BA, A ∩ N, m₀, G, ?_, ?_, hbase, fun εl e1 e2 => ?_,
    fun ω hω => (d4 ω hω.1).2.2⟩
  · exact ⟨⟨d1.meas.1.inter hNm, d1.meas.2⟩, d1.layers, d1.support, d1.near, d1.count,
      fun ω hω => d1.rank ω hω.1, ⟨d1.charge.1, fun ω hω => d1.charge.2 ω hω.1⟩⟩
  · rw [Set.compl_inter]
    refine (measure_union_le _ _).trans ((add_le_add d2 hNP).trans ?_)
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hTu := hph.clock.2
    have f1 : Real.exp (-((a + 1) * u)) ≤ Real.exp (-((a + 1) * upT u)) :=
      Real.exp_le_exp.2 (by nlinarith)
    have f2 := runs_exp (w := 2) (a := a) (b := 1) (T := upT u)
      (by linarith [Real.add_one_le_exp (1 * upT u)])
    linarith
  have hr0 : 0 ≤ physTime g h kw := by rw [hw]; positivity
  refine
    { node := ⟨hn, hkn, hw.ge, hw.trans_le e2⟩
      meas := ⟨d1.meas.1.inter hNm, ?_⟩
      base := fun ω => hbase ω _
      pert := fun ω _ => (hP ω _).2
      root := fun ω hω => (d4 ω hω.1).1
      state := fun ω hω => ?_
      kernel := fun ω hω => ?_
      center := ⟨d3, b1.le, e1⟩ }
  · exact @runs_tileOp_meas l _ kt _ (gridPast kw) R (fun b => (d1.meas.2 b).1) Finset.univ
  · have st := (d4 ω hω.1).2.1
    refine { st with cap := fun x z => (st.cap x z).trans ?_ }
    rw [hw]
    have : C₀ ≤ max CK C₀ := le_max_right _ _
    nlinarith [mul_nonneg h9.le hlog]
  · have st := (d4 ω hω.1).2.1
    have hrt := runs_root (d4 ω hω.1).1
    have hcp : ∀ x z, ‖(nodeSt g u (4 - dd) n₀ (tileOp (R ω) Finset.univ) kw ω).G x z‖ +
        1 / (nodeSt g u (4 - dd) n₀ (tileOp (R ω) Finset.univ) kw ω).y x ≤
          Real.exp (C₀ * (1 + physTime g h kw)) := fun x z => by
      have e1 := st.cap x z
      have e3 : 0 ≤ 1 / (nodeSt g u (4 - dd) n₀ (tileOp (R ω) Finset.univ) kw ω).y x :=
        (one_div_pos.2 (hrt.2 x)).le
      have e4 := norm_nonneg ((nodeSt g u (4 - dd) n₀ (tileOp (R ω) Finset.univ) kw ω).G x z)
      rw [Real.log_le_iff_le_exp (by linarith)] at e1
      have e5 : Real.exp (C₀ * Real.log u) ≤ Real.exp (C₀ * (1 + physTime g h kw)) := by
        rw [hw]; gcongr; linarith
      linarith
    obtain ⟨nl, cg, Bl, f1, f2⟩ := d1.layers ω Finset.univ
    have hop : tileOp (R ω) Finset.univ =
        Anderson2D.hopping l - blockSum cg Bl fun _ => Finset.univ := by
      unfold tileOp; rw [f2, runs_blockSum]
    have ht : gridTime g kw = physTime g h kw - 2 * Real.log h := by unfold physTime; ring
    have hZ : LocalGood h (u ^ κ) 0 (u ^ κ) (nativeX g (1 / u) n₀ kw ω) := by
      have := hω.2; rwa [hNdef] at this
    refine runs_kernel hr0 (le_max_left CK C₀) (HK l u h (4 - dd) (physTime g h kw)
      (nativeX g (1 / u) n₀ kw ω) nl cg Bl (fun _ => Finset.univ) _ (by linarith) hsc.base hw.ge
      hZ.full f1 ?_ ?_ fun x => ?_).1
    · have := (d4 ω hω.1).1
      unfold nodePt at this
      rwa [hop, ht] at this
    · unfold nodeSt nodePt; rw [hop, ht]
    · have e6 : (nodeSt g u (4 - dd) n₀ (tileOp (R ω) Finset.univ) kw ω).ν x =
          (nodeSt g u (4 - dd) n₀ (tileOp (R ω) Finset.univ) kw ω).G x x := hrt.1 x
      rw [e6]
      exact hcp x x

/-! ### The constants of the chain of intervals -/

/-- The constants of §25.1 [sub:common-path-1] that are common to all intervals. -/
structure runs_Fix where
  /-- The power of `u` in the residual. -/
  κ : ℝ
  /-- The constant of the largest charge. -/
  Ca : ℝ
  /-- The constant of Lemma 20 [lem:annular] on the charts. -/
  Cc : ℝ
  /-- The lower constant of the lists. -/
  cs : ℝ
  /-- The upper constant of the lists. -/
  Cs : ℝ
  /-- The constant of the length of the lists. -/
  cl : ℝ
  /-- The constant of the radius of the candidate sets. -/
  cρ : ℝ
  /-- The constant of the families of candidate sets. -/
  Cf : ℝ
  /-- The constant of the number of the lists. -/
  CU : ℝ
  /-- The exponent of the tests. -/
  θ : ℝ
  /-- The loss of the lower bound in half a unit of time. -/
  α₁ : ℝ

/-- The constants of the retained span, §25.4 [sub:common-path-4], which are chosen after the
empirical error at the start. -/
structure runs_Span where
  /-- The exponent of the upper bound `H = (1 + log u)^{C₁}` of the lists. -/
  C₁ : ℝ
  /-- The constant of the dimension of the retained span. -/
  c₂ : ℝ
  /-- The lower bound at the start. -/
  lo : ℝ

/-- The entrance data of an interval, §25.1 [sub:common-path-1]: the low data, the constant of the
entries, the high order and its constant. -/
structure runs_Data where
  /-- The low data. -/
  c : LegLow
  /-- The constant of the entries and of (24.3) [eq:G61]. -/
  CG : ℝ
  /-- The high order. -/
  k : ℕ
  /-- The high constant. -/
  Ck : ℝ

/-- The output data of an interval, §25.1 [sub:common-path-1]: the constants of (A) [eq:gap] and
(B) [eq:regular], of the sources and of the errors. -/
structure runs_Out where
  /-- The constants of (A) [eq:gap] and (B) [eq:regular]. -/
  p : GoodPar
  /-- The constants of the sources. -/
  C : ℕ → ℝ
  /-- The constant of the errors. -/
  CD : ℝ

/-- The first interval at given constants, §25.4 [sub:common-path-4]: on every grid there are the
charts and lists of all returns, the tiles, an event at `s_w` with failure at most `e^{−73T}`, the
entrance data for the residual of the active tiles, and the lists up to the first return. -/
def runs_FirstAt (F : runs_Fix) (z : runs_Span) (s : runs_Data) (o : runs_Out)
    (e₀ d₀ ε AF N0 : ℝ) : Prop :=
  ∀ (l n : ℕ) [NeZero l] (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
    (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (u M dd h Ng x : ℝ)
    (g : GridNodes n) (n₀ kw : ℕ) (t : ℕ → ℝ) (a : ℕ) (kn : ℕ → ℕ),
  NodeGrid ε l u h (4 - dd) (upT u) Ng x N0 AF 74 g n₀ → EdgeGrid u (upT u) M dd h → dd ≤ d₀ →
  h ≤ 1 / 4 → IsSched u 44991 t → n₀ ≤ kw → kw ≤ n → HasSeeds P g u h kw → 1 ≤ a →
  (∀ i ≤ a, kn i ≤ n ∧ physTime g h (kn i) = 80 * Real.log u + i) →
  ∃ (ι : Type) (_ : Fintype ι) (kk : ι → ℕ) (S : ∀ i, Matrix (Site l) (Fin (kk i)) ℝ) (Nc : ℕ → ℕ)
    (cell : ℕ → Site l → ℕ) (net : ℕ → Finset (Site l))
    (𝒬 : ℕ → Site l → Finset (Finset (Site l))) (kt : ℕ) (_ : NeZero kt)
    (Fa : TileIndex kt kt → Finset (Site l))
    (R : GridSpace (Site l) n Ωs → TileIndex kt kt → Matrix (Site l) (Site l) ℂ)
    (BA : GridSpace (Site l) n Ωs → TileIndex kt kt → ℝ) (Aw : Set (GridSpace (Site l) n Ωs))
    (m₀ : ℂ),
    (∀ i, ProbList u (S i)) ∧ (Fintype.card ι : ℝ) ≤ Real.exp (F.CU * upT u * Real.log u) ∧
    (∀ m ≤ (44991 : ℕ), 0 < Nc m ∧ ChartSys (Nc m) u M h (t m) F.θ F.Cf F.cρ F.cs F.Cs F.cl (cell m)
      (net m) (𝒬 m) S) ∧
    TileSum (gridPast kw) (gridMeasure P) F.κ F.Ca u h (upT u) Aw Fa R BA ∧
    gridMeasure P Awᶜ ≤ ENNReal.ofReal (Real.exp (-(73 * upT u))) ∧
    ∀ X : GridSpace (Site l) n Ωs → Finset (TileIndex kt kt),
      (∀ ω a, a ∈ X ω ↔ 0 < actCh Aw R BA ω a) →
      (∀ X₀, MeasurableSet[gridPast kw] {ω | X ω = X₀}) ∧
      (∀ εl, e₀ ≤ εl → 60 * Real.log u ≤ εl * upT u → ∃ G : CellGrid l,
        LegStart (2 * F.κ + 1) εl s.CG s.c s.k s.Ck e₀ m₀ G u h (4 - dd) (upT u) g n₀ kw
          (fun ω => tileOp (R ω) (X ω)) Aw) ∧
      ∃ Bl : Set (GridSpace (Site l) n Ωs),
        gridMeasure P Bl ≤ ENNReal.ofReal (Real.exp (-(73 * upT u))) ∧
        ListsOK (2 * F.κ + 1) o.CD e₀ u h (4 - dd) g n₀ kw (kn a) Fa S z.c₂
          ((1 - F.α₁) ^ (2 * a) * z.lo) ((1 + Real.log u) ^ z.C₁) o.p m₀ R X (Aw \ Bl)

/-- One interval and its return at given constants, §25.4 [sub:common-path-4] to §25.6
[sub:common-path-6], with the failure `e^{−72T}`. -/
def runs_LegAt (F : runs_Fix) (s s' : runs_Data) (o : runs_Out) (ε AF N0 : ℝ) : Prop :=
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
  let ok := okAt u h (4 - dd) F.θ t g n₀ k₁ Fa R
  let X' := fun ω => afterRet u h t Fa (actCh Aw R BA ω) (ok ω (X ω)) (X ω)
  NodeGrid ε l u h (4 - dd) (upT u) Ng x N0 AF (72 + 2) g n₀ → EdgeGrid u (upT u) M dd h →
  n₀ ≤ kw → kw ≤ k₀ → k₀ ≤ ka → ka < k₁ → k₁ ≤ n → physTime g h ka = F.θ * t →
  u ^ (0.00016 : ℝ) ≤ t → r ≤ ε * t →
  TileSum (gridPast kw) (gridMeasure P) F.κ F.Ca u h (upT u) Aw Fa R BA → A ⊆ Aw →
  (∀ i, ProbList u (S i)) →
  ChartSys N u M h t F.θ F.Cf F.cρ F.cs F.Cs F.cl cell net 𝒬 S →
  1 ≤ H → Real.exp (-(F.θ * t / 50000)) ≤ lo →
  gridMeasure P {ω | ¬ ChartsGood N F.Cc u M dd net (nativeX g (1 / u) n₀ k₁ ω)} ≤
    ENNReal.ofReal (Real.exp (-((72 + 1) * upT u))) →
  gridMeasure P Bl ≤ ENNReal.ofReal (Real.exp (-((72 + 1) * upT u))) →
  (∀ X₀, MeasurableSet[gridPast k₀] {ω | X ω = X₀}) →
  LegStart (2 * F.κ + 1) ε s.CG s.c s.k s.Ck e m₀ G u h (4 - dd) (upT u) g n₀ k₀
    (fun ω => tileOp (R ω) (X ω)) A →
  ListsOK (2 * F.κ + 1) o.CD e u h (4 - dd) g n₀ k₀ k₁ Fa S c₂ lo H o.p m₀ R X (A \ Bl) →
  ∃ (A' : Set (GridSpace (Site l) n Ωs)) (G' : CellGrid l), A' ⊆ A ∧
    MeasurableSet[gridPast k₁] A' ∧
    gridMeasure P (A \ A') ≤ ENNReal.ofReal (Real.exp (-(72 * upT u))) ∧
    (∀ X₀ P₀, MeasurableSet[gridPast k₁] (A' ∩ {ω | ok ω X₀ P₀})) ∧
    (∀ ε₂, NatScale ε₂ l u h (4 - dd) (upT u) → ∀ ω ∈ A',
      FailGuard (N := N) o.p m₀ (e + o.CD * Real.sqrt (upT u / u)) F.κ ε₂ (F.θ / 10 ^ 9) F.θ
        (s'.k + 10) o.C u M dd h t F.Cc F.cs F.Cs F.cl c₂ (0.41 * H) g n₀ ka k₁ Fa cell net 𝒬
        (R ω) (X ω) ω) ∧
    (t ≤ ε' * upT u → e + u ^ (-(1 / 40) : ℝ) ≤ ε' →
      Entry (2 * F.κ + 1) ε' s'.CG s'.c s'.k s'.Ck (e + u ^ (-(1 / 40) : ℝ)) m₀ G' u h (4 - dd) g
        n₀ k₁ Fa S c₂ ((1 - F.α₁) * lo) H R X' A')

/-- The lists on an interval between two returns at given constants, §25.4
[sub:common-path-4]. -/
def runs_ListAt (F : runs_Fix) (z : runs_Span) (s : runs_Data) (o : runs_Out)
    (ε H₀ AF N0 : ℝ) : Prop :=
  ∀ (l kt n Nu : ℕ) [NeZero l] [NeZero kt] (Ωs : Fin (n + 1) → Type)
    [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (u h E Ng x e lo H εl : ℝ) (m₀ : ℂ) (G : CellGrid l)
    (g : GridNodes n) (n₀ k₀ k₁ : ℕ) (kn : ℕ → ℕ) (Fa : TileIndex kt kt → Finset (Site l))
    (R : GridSpace (Site l) n Ωs → TileIndex kt kt → Matrix (Site l) (Site l) ℂ)
    (X : GridSpace (Site l) n Ωs → Finset (TileIndex kt kt)) (A : Set (GridSpace (Site l) n Ωs))
    (ι : Type) [Fintype ι] (kk : ι → ℕ) (S : ∀ i, Matrix (Site l) (Fin (kk i)) ℝ),
  NodeGrid ε l u h E (upT u) Ng x N0 AF 74 g n₀ → k₁ ≤ n → 1 ≤ Nu → kn 0 = k₀ → kn Nu = k₁ →
  (∀ i ≤ Nu, physTime g h (kn i) = physTime g h k₀ + i) → (∀ i, ProbList u (S i)) →
  (Fintype.card ι : ℝ) ≤ Real.exp (F.CU * upT u * Real.log u) → 0 < lo →
  Real.exp (-(upT u / 2)) ≤ lo → H₀ ≤ H → H ≤ (1 + Real.log u) ^ z.C₁ →
  Entry (2 * F.κ + 1) εl s.CG s.c s.k s.Ck e m₀ G u h E g n₀ k₀ Fa S z.c₂ lo H R X A →
  ∃ Bl : Set (GridSpace (Site l) n Ωs),
    gridMeasure P Bl ≤ ENNReal.ofReal (Real.exp (-(73 * upT u))) ∧
    ListsOK (2 * F.κ + 1) o.CD e u h E g n₀ k₀ k₁ Fa S z.c₂ ((1 - F.α₁) ^ (2 * Nu) * lo) H o.p m₀ R
      X (A \ Bl)

/-- The joint failure (25.5) [eq:G99] at given constants, with the rate `cF`, for the order `k`
after the return, §25.5 [sub:common-path-5]. -/
def runs_FailAt (F : runs_Fix) (z : runs_Span) (k : ℕ) (o : runs_Out) (cF ε : ℝ) :
    Prop :=
  ∀ (l kt n N : ℕ) [NeZero l] [NeZero kt] [NeZero N] (Ωs : Fin (n + 1) → Type)
    [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (u M dd h t e Hs : ℝ) (m₀ : ℂ) (g : GridNodes n) (n₀ kw k₀ ka k₁ : ℕ)
    (Fa : TileIndex kt kt → Finset (Site l))
    (R : GridSpace (Site l) n Ωs → TileIndex kt kt → Matrix (Site l) (Site l) ℂ)
    (BA : GridSpace (Site l) n Ωs → TileIndex kt kt → ℝ) (A : Set (GridSpace (Site l) n Ωs))
    (X : GridSpace (Site l) n Ωs → Finset (TileIndex kt kt)) (cell : Site l → ℕ)
    (net : Finset (Site l)) (𝒬 : Site l → Finset (Finset (Site l)))
    (Q : Finset (Finset (TileIndex kt kt))),
  EdgeGrid u (upT u) M dd h → annH u M ≤ 1 / 200 →
  NatScale ε l u h (4 - dd) (upT u) → n₀ ≤ kw → kw ≤ k₀ →
  k₀ ≤ ka → ka < k₁ → k₁ ≤ n → physTime g h n₀ = 0 → physTime g h ka = F.θ * t →
  physTime g h k₁ = t → 5 * t ≤ annH u M * N → annH u M * N ≤ 8 * t → N ≤ l →
  TileSum (gridPast kw) (gridMeasure P) F.κ F.Ca u h (upT u) A Fa R BA →
  (∀ S, MeasurableSet[gridPast k₀] {ω | X ω = S}) →
  (∀ ω ∈ A, ∀ a ∈ X ω, 0 < actCh A R BA ω a) → ChartFam F.Cf F.cρ h t cell net 𝒬 →
  (∀ x y, cell x = cell y → h * torusDist x y ≤ Real.exp (-(F.θ * t / 32))) →
  (∀ x, Real.exp (-(F.θ * t / 32)) ^ 2 / 100 ≤ h ^ 2 * (Nat.card {y // cell y = cell x} : ℝ)) →
  Anderson2D.Return.JointFailureBound (gridMeasure P) (gridPast k₀)
    {ω | ω ∈ A ∧ FailGuard (N := N) o.p m₀ e F.κ ε (F.θ / 10 ^ 9) F.θ (k + 10) o.C u M dd h t F.Cc
        F.cs F.Cs F.cl z.c₂ Hs g n₀ ka k₁ Fa cell net 𝒬 (R ω) (X ω) ω ∧
      ∀ S ∈ Q, EligComp u h t Fa (actCh A R BA ω) (X ω) S ∧
        ¬ Success (nodeSt g u (4 - dd) n₀ (tileOp (R ω) (X ω)) k₁ ω) (tilePt (R ω) S)
          (tileReg Fa S) F.θ t (-(2 * Real.log h))}
    (Real.exp (-(cF * Q.card * (t ^ 2 / Real.log (2 + t)))))

/-- The chart event at given constants, with the failure `e^{−73T}`, §25.5 [sub:common-path-5]. -/
def runs_ChartsAt (Cc d₀ ε : ℝ) : Prop :=
  ∀ (l n N : ℕ) [NeZero l] [NeZero N] (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
    (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (u M dd h t : ℝ)
    (g : GridNodes n) (n₀ k : ℕ) (net : Finset (Site l)),
  NatScale ε l u h (4 - dd) (upT u) → EdgeGrid u (upT u) M dd h → dd ≤ d₀ → n₀ ≤ k → k ≤ n →
  physTime g h n₀ = 0 → physTime g h k = t → u ^ (0.00016 : ℝ) ≤ t → t ≤ upT u →
  5 * t ≤ annH u M * N → annH u M * N ≤ 8 * t → (net.card : ℝ) ≤ Real.exp (14 * upT u) →
  gridMeasure P {ω | ¬ ChartsGood N Cc u M dd net (nativeX g (1 / u) n₀ k ω)} ≤
    ENNReal.ofReal (Real.exp (-(73 * upT u)))

/-- The separation of the scales of the schedule at given constants, §25.1 [sub:common-path-1]: the
start of each interval against its end and against `θt`, the times against `T`, the loss of the
lower bound of the lists, and the sum of the empirical errors. -/
structure runs_Sep (F : runs_Fix) (z : runs_Span) (e₀ ε u : ℝ) (t : ℕ → ℝ) : Prop where
  /-- The schedule. -/
  sched : IsSched u 44991 t
  /-- The first interval. -/
  start : 60 * Real.log u ≤ ε * t 0 ∧ 60 * Real.log u ≤ F.θ * t 0 ∧ 60 * Real.log u ≤ ε * upT u
  /-- The later intervals. -/
  step : ∀ m < (44991 : ℕ), t m ≤ ε * t (m + 1) ∧ t m ≤ F.θ * t (m + 1)
  /-- The first return comes after more than one unit from `80 log u`. -/
  unit : 80 * Real.log u + 1 ≤ t 0
  /-- The times of the returns. -/
  times : ∀ m ≤ (44991 : ℕ), u ^ (0.00016 : ℝ) ≤ t m ∧ 0 < t m ∧ t m ≤ ε * upT u ∧ t m ≤ upT u
  /-- The loss of the lower bound. -/
  loss : ∀ m ≤ (44991 : ℕ), ∀ N : ℕ, (N : ℝ) ≤ 2 * t m →
    Real.exp (-(F.θ * t m / 50000)) ≤ (1 - F.α₁) ^ N * z.lo
  /-- The number of returns against `log u`. -/
  count : 44992 ≤ 160 * Real.log u
  /-- The empirical errors. -/
  emp : e₀ + 44992 * u ^ (-(1 / 40) : ℝ) ≤ ε

/-- All constants of the chain of intervals with their properties, §25.1 [sub:common-path-1]: the
ranges, the first interval, every interval with its return, the lists, (25.5) [eq:G99] and the
charts. The smallness `εs` of the intervals is chosen before the constants of the lists, and the
smallness `ε` of the grid after them. -/
structure runs_Ready (F : runs_Fix) (z : runs_Span) (s : ℕ → runs_Data) (o : ℕ → runs_Out)
    (e₀ d₀ cF εs ε AF N0 : ℝ) : Prop where
  /-- The powers. -/
  pow : 3 ≤ F.κ ∧ 0 ≤ F.Ca
  /-- The exponents. -/
  exps : 0 < F.θ ∧ F.θ < 1
  /-- The loss. -/
  loss : 0 < F.α₁ ∧ F.α₁ ≤ 1 / 100 ∧ 0 < z.lo ∧ 0 < z.C₁
  /-- The rate and the smallness. -/
  small : 0 < cF ∧ 0 < ε ∧ 0 < εs ∧ 0 < e₀ ∧ e₀ ≤ εs
  /-- The first interval. -/
  first : ∃ ε' N', ε ≤ ε' ∧ N' ≤ N0 ∧ runs_FirstAt F z (s 0) (o 0) e₀ d₀ ε' AF N'
  /-- The intervals. -/
  legs : ∀ m < (44992 : ℕ), ∃ ε' N', (εs ≤ ε' ∧ ε ≤ ε') ∧ N' ≤ N0 ∧
    runs_LegAt F (s m) (s (m + 1)) (o m) ε' AF N'
  /-- The lists. -/
  lists : ∀ m < (44992 : ℕ), ∃ ε' H₀ N', ε ≤ ε' ∧ N' ≤ N0 ∧
    runs_ListAt F z (s m) (o m) ε' H₀ AF N' ∧ ∀ u, 1 / ε ≤ u → H₀ ≤ (1 + Real.log u) ^ z.C₁
  /-- The joint failures. -/
  fails : ∀ m < (44992 : ℕ), ∃ c ε', cF ≤ c ∧ ε ≤ ε' ∧ runs_FailAt F z (s (m + 1)).k (o m) c ε'
  /-- The charts. -/
  charts : ∃ ε', ε ≤ ε' ∧ runs_ChartsAt F.Cc d₀ ε'

/-- The schedule at the size `u`, if there is one, §25.1 [sub:common-path-1]. -/
def runs_times (u : ℝ) : ℕ → ℝ := by
  classical
  exact if h : ∃ t, IsSched u 44991 t then h.choose else 0

set_option maxHeartbeats 1000000 in
-- the charts, the warm host and the first lists at one grid
/-- The first interval, §25.3 [sub:common-path-3] and §25.4 [sub:common-path-4], with its constants
in the order of §25.1 [sub:common-path-1]: the low data, the high constant, the exponents, the
charts, the empirical error `e₀`, and then the constants of the lists. -/
private theorem runs_first (hE : EdgeListsStmt) (low : Finset ℕ)
    (hlow : 0 ∈ low ∧ 60 ∈ low ∧ ∀ j ∈ low, j = 0 ∨ 60 ≤ j) :
    ∃ (c : LegLow) (κ Ca CG d₀ : ℝ), c.Ok ∧ c.low = low ∧ c.Clab = 652 ∧ c.qin = 5 / 8 ∧
      (1 / 16 ≤ c.ym ∧ c.Yp ≤ 1) ∧ 3 ≤ κ ∧ 0 ≤ Ca ∧ 0 ≤ CG ∧ 0 < d₀ ∧ ∀ k : ℕ, ∃ Ck : ℝ,
    ∀ cs Cs cl cρ θ : ℝ, (0 < cs ∧ 0 < Cs) → (0 < cl ∧ cl ≤ 1) → (0 < cρ ∧ cρ ≤ 1 / 400) →
      (0 < θ ∧ θ ≤ 1 / 1000) → ∃ Cf CU : ℝ, 1 ≤ Cf ∧ ∀ e₀ : ℝ, 0 < e₀ →
    ∀ (o : runs_Out) (α₁ : ℝ), 0 ∈ o.p.low → (0 ≤ o.p.q ∧ o.p.q < 1) → 5 ≤ o.p.k → 0 ≤ o.CD →
      (0 < α₁ ∧ α₁ ≤ 1 / 100) →
    ∃ C₁ c₂ lo ε AF0 : ℝ, 0 < C₁ ∧ 0 < c₂ ∧ 0 < lo ∧ 0 < ε ∧ ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ Cc : ℝ, runs_FirstAt ⟨κ, Ca, Cc, cs, Cs, cl, cρ, Cf, CU, θ, α₁⟩ ⟨C₁, c₂, lo⟩
      ⟨c, CG, k, Ck⟩ o e₀ d₀ ε AF N0 := by
  obtain ⟨c, κ, Ca, CG, B, Y, d₀, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, HW⟩ :=
    runs_warm hE 73 (by norm_num) low hlow
  refine ⟨c, κ, Ca, CG, d₀, w1, w2, w3, w4, w5, w6, w7, w8, w11, fun k => ?_⟩
  obtain ⟨Ck, HW⟩ := HW k
  refine ⟨Ck, fun cs Cs cl cρ θ hcs hcl hcρ hθ => ?_⟩
  obtain ⟨Cf, CL, Cl, CU, εc, hCf, hCL, hCl, hεc, HC⟩ := chartSys_exists B cs Cs cl cρ θ w9
    hcs hcl hcρ hθ
  refine ⟨Cf, CU, hCf, fun e₀ he₀ o α₁ hp hq hk hCD hα => ?_⟩
  obtain ⟨c', εw, hc', hεw, HW⟩ := HW e₀ cs Cs CL Cl he₀ hcs.1 hcs.2 hCL hCl
  obtain ⟨C₁, c₂, lo, εf, AF0, hC₁, hc₂, hlo, hεf, HF⟩ := first_lists (2 * κ + 1) Y c' α₁ CU o.CD
    73 o.p hp hq hk w10 hc' hα hCD
  obtain ⟨ε, hε, x1, x2, x3, x4⟩ : ∃ ε, 0 < ε ∧ ε ≤ εc ∧ ε ≤ εw ∧ ε ≤ εf ∧ ε ≤ 1 := by
    refine ⟨min (min εc εw) (min εf 1), by positivity, ?_, ?_, ?_, ?_⟩ <;> simp
  refine ⟨C₁, c₂, lo, ε, AF0, hC₁, hc₂, hlo, hε, fun AF hAF => ?_⟩
  obtain ⟨N0, HF⟩ := HF AF hAF
  refine ⟨N0, fun Cc => ?_⟩
  intro l n _ Ωs _ P _ u M dd h Ng x g n₀ kw t a kn hg hgE hdd hh4 ht hn hkn hseed ha hknt
  have hsc := hg.scale
  have hu1 : 1 ≤ u := hsc.base.size
  have hu0 : 0 < u := by linarith
  have hT32 := runs_clock hu1
  have hT0 : 0 ≤ upT u := by linarith
  have hNS : ∀ {ε'}, ε ≤ ε' → NatScale ε' l u h (4 - dd) (upT u) :=
    fun h1 => hsc.mono hε h1 hT0
  have hph : PhysScale 1 d₀ u (upT u) M dd h l := by
    refine ⟨⟨?_, (hNS x4).clock⟩, hgE, hdd, hsc.side⟩
    rw [Real.sqrt_eq_rpow]
    have h1 := Real.rpow_le_rpow_of_exponent_le hu1 (show (1 / 2 : ℝ) ≤ 0.9 by norm_num)
    have h2 := Real.rpow_nonneg hu0.le (0.9 : ℝ)
    unfold upT
    linarith
  obtain ⟨ι, iι, kk, S, Nc, cell, net, 𝒬, hLF, hPL, hcard, hCS⟩ :=
    HC l 44991 u M dd h t (hNS x1) hgE hh4 ht
  obtain ⟨kt, ikt, Fa, R, BA, Aw, m₀, G, hTS, hAw, hbase, hLS, hYG⟩ := HW u M dd h l hph (hNS x2) ι
    kk S hLF n Ωs P g n₀ kw hn hkn hg.start.2 hseed
  refine ⟨ι, iι, kk, S, Nc, cell, net, 𝒬, kt, ikt, Fa, R, BA, Aw, m₀, hPL, hcard, hCS, hTS, hAw,
    fun X hX => ?_⟩
  have hop := fun ω (hω : ω ∈ Aw) => runs_active_op hTS hu1 hX hω
  have hXm := runs_active_meas hTS hX
  have hopm : Measurable[gridPast kw] fun ω => tileOp (R ω) (X ω) :=
    @runs_meas_pick _ _ _ _ (gridPast kw) _ X hXm (fun S₀ ω => tileOp (R ω) S₀) fun S₀ =>
      @runs_tileOp_meas l _ kt _ (gridPast kw) R (fun b => (hTS.meas.2 b).1) S₀
  refine ⟨hXm, fun εl h1 h2 => ⟨G, runs_active hop hopm (fun ω => hbase ω _) (hLS εl h1 h2)⟩, ?_⟩
  obtain ⟨b, hb1, hb2⟩ : ∃ b, e₀ ≤ b ∧ 60 * Real.log u ≤ b * upT u := by
    refine ⟨max e₀ (60 * Real.log u / upT u), le_max_left _ _, ?_⟩
    rw [← div_le_iff₀ (by linarith)]
    exact le_max_right _ _
  obtain ⟨Bl, hBl, hLO⟩ := HF l kt n a Ωs P u h (4 - dd) Ng x Ck e₀ CG 74 b c k m₀ G g n₀ kw (kn a)
    kn Fa R Aw ι kk S (runs_grid hε x3 hg le_rfl hT0) (hknt a le_rfl).1 ha rfl hseed.1
    (fun i hi => (hknt i hi).2) hPL hcard (hLS b hb1 hb2) hYG
  exact ⟨Bl, hBl, runs_active_lists hop Set.sdiff_subset hLO⟩

/-- One step of the recursion of §25.1 [sub:common-path-1] with `Rn` returns left after it: the
order before the return is admissible for the step before, and for every admissible order `k'` after
it there are output data with `leg_step` at the failure `e^{−72T}`. -/
def runs_Link (κ Ca δ : ℝ) (Rn : ℕ) (c c' : LegLow × ℝ) (k k' : ℕ) (Ck Ck' : ℝ) : Prop :=
  120 ≤ k ∧ 62 + 2 * Rn ≤ k ∧ (120 ≤ k' → 60 + 2 * Rn ≤ k' → ∃ o : runs_Out,
    (o.p.O.Holds ∧ o.p.low = c.1.low ∧ o.p.q = c.1.qin + δ ∧ 4 * k' ≤ o.p.k ∧ Monotone o.C ∧
      (∀ j, 1 ≤ o.C j) ∧ 0 < o.CD) ∧
    ∀ F : runs_Fix, F.κ = κ → F.Ca = Ca → TestExp k' (1 / 200) F.θ (F.θ / 10 ^ 9) → 0 < F.Cc →
      0 < F.α₁ → F.α₁ ≤ 1 / 100 → ∃ ε AF0 : ℝ, 0 < ε ∧ ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
        runs_LegAt F ⟨c.1, c.2, k, Ck⟩ ⟨c'.1, c'.2, k', Ck'⟩ o ε AF N0)

/-- The recursion of §25.1 [sub:common-path-1] over the `44992` returns: the low data forwards, the
orders backwards from the last one, the high constants forwards. The gap grows from `5/8` by
`2·10⁻⁶` in each step. -/
private theorem runs_chain (κ Ca : ℝ) (hκ : 3 ≤ κ) (c₀ : LegLow) (CG₀ : ℝ) (hc : c₀.Ok)
    (hlow : c₀.low = lowOrd 44992) (hlab : c₀.Clab = 652) (hq : c₀.qin = 5 / 8) (hCG : 0 ≤ CG₀) :
    ∃ c : ℕ → LegLow × ℝ, c 0 = (c₀, CG₀) ∧
      (∀ ν ≤ (44992 : ℕ), (c ν).1.Ok ∧ (c ν).1.low = lowOrd (44992 - ν) ∧ 652 ≤ (c ν).1.Clab ∧
        (c ν).1.qin = 5 / 8 + 2 * ν * (1 / 10 ^ 6) ∧ 0 ≤ (c ν).2 ∧
        (c ν).1.ym = c₀.ym ∧ (c ν).1.Yp = c₀.Yp) ∧
      ∀ kf : ℕ, 120 ≤ kf → ∃ k : ℕ → ℕ, k 44992 = kf ∧ (∀ ν < (44992 : ℕ), 120 ≤ k (ν + 1)) ∧
        ∀ Ck₀ : ℝ, ∃ Ck : ℕ → ℝ, Ck 0 = Ck₀ ∧ ∀ ν < (44992 : ℕ), ∃ o : runs_Out,
          (o.p.O.Holds ∧ o.p.low = (c ν).1.low ∧ o.p.q = (c ν).1.qin + 1 / 10 ^ 6 ∧
            4 * k (ν + 1) ≤ o.p.k ∧ Monotone o.C ∧ (∀ j, 1 ≤ o.C j) ∧ 0 < o.CD) ∧
          ∀ F : runs_Fix, F.κ = κ → F.Ca = Ca →
            TestExp (k (ν + 1)) (1 / 200) F.θ (F.θ / 10 ^ 9) → 0 < F.Cc →
            0 < F.α₁ → F.α₁ ≤ 1 / 100 → ∃ ε AF0 : ℝ, 0 < ε ∧ ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
              runs_LegAt F ⟨(c ν).1, (c ν).2, k ν, Ck ν⟩
                ⟨(c (ν + 1)).1, (c (ν + 1)).2, k (ν + 1), Ck (ν + 1)⟩ o ε AF N0 := by
  obtain ⟨Pr, hPr⟩ : ∃ Pr : ℕ → LegLow × ℝ → Prop, Pr = fun (ν : ℕ) (c : LegLow × ℝ) =>
      c.1.Ok ∧ c.1.low = lowOrd (44992 - ν) ∧ 652 ≤ c.1.Clab ∧
      c.1.qin = (5 / 8 + 2 * ν * (1 / 10 ^ 6) : ℝ) ∧ 0 ≤ c.2 ∧ c.1.ym = c₀.ym ∧ c.1.Yp = c₀.Yp :=
    ⟨_, rfl⟩
  have key : ∀ ν < (44992 : ℕ), ∀ c, Pr ν c → ∃ c', Pr (ν + 1) c' ∧ ∀ k', ∃ k, ∀ Ck, ∃ Ck',
      runs_Link κ Ca (1 / 10 ^ 6) (44991 - ν) c c' k k' Ck Ck' := by
    intro ν hν c hc
    rw [hPr] at hc ⊢
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hc
    have hν' : (ν : ℝ) ≤ 44991 := by exact_mod_cast Nat.lt_succ_iff.1 hν
    obtain ⟨c', CG', b1, b2, b3, -, b5, b6, b7, b8, H⟩ := leg_step κ Ca hκ (44991 - ν) c.1 a1 a3
      (by rw [a2]; exact congrArg lowOrd (by omega)) c.2 (1 / 10 ^ 6) a5
      ⟨by norm_num, by rw [a4]; linarith⟩
    refine ⟨(c', CG'), ⟨b1, by rw [b2]; exact congrArg lowOrd (by omega), b5 ▸ a3,
      by rw [b3, a4]; push_cast; ring, b8, b6.trans a6, b7.trans a7⟩, fun k' => ?_⟩
    by_cases hk' : 120 ≤ k' ∧ 60 + 2 * (44991 - ν) ≤ k'
    · obtain ⟨k, d1, d2, H⟩ := H k' hk'.1 hk'.2
      refine ⟨k, fun Ck => ?_⟩
      obtain ⟨p, C, Ck', e1, e2, e3, e4, e5, e6, H⟩ := H Ck
      obtain ⟨CD, hCD, H⟩ := H 72 (by norm_num)
      refine ⟨Ck', d1, d2, fun _ _ => ⟨⟨p, C, CD⟩, ⟨e1, e2, e3, e4, e5, e6, hCD⟩, ?_⟩⟩
      rintro F rfl rfl hT hCc hα hα'
      obtain ⟨ε, hε, AF0, H⟩ := H F.θ (F.θ / 10 ^ 9) hT le_rfl F.Cc F.α₁ F.Cf F.cρ F.cs F.Cs F.cl
        hCc hα hα'
      exact ⟨ε, AF0, hε, H⟩
    · exact ⟨max 120 (62 + 2 * (44991 - ν)), fun Ck => ⟨0, le_max_left _ _, le_max_right _ _,
        fun h1 h2 => absurd ⟨h1, h2⟩ hk'⟩⟩
  obtain ⟨c, h0, hP, H⟩ := chain_constants 44992 Pr
    (fun ν => runs_Link κ Ca (1 / 10 ^ 6) (44991 - ν)) key (c₀, CG₀)
    (by rw [hPr]; exact ⟨hc, hlow, hlab.ge, by rw [hq]; norm_num, hCG, rfl, rfl⟩)
  refine ⟨c, h0, fun ν hν => by have := hP ν hν; rwa [hPr] at this, fun kf hkf => ?_⟩
  obtain ⟨k, hk, H⟩ := H kf
  have hk120 : ∀ ν < (44992 : ℕ), 120 ≤ k (ν + 1) ∧ 60 + 2 * (44991 - ν) ≤ k (ν + 1) := by
    intro ν hν
    obtain ⟨Ck, -, H⟩ := H 0
    rcases Nat.lt_or_ge (ν + 1) 44992 with h1 | h1
    · obtain ⟨a1, a2, -⟩ := H (ν + 1) h1
      exact ⟨a1, by omega⟩
    · have : ν + 1 = 44992 := by omega
      rw [this, hk]
      exact ⟨hkf, by omega⟩
  refine ⟨k, hk, fun ν hν => (hk120 ν hν).1, fun Ck₀ => ?_⟩
  obtain ⟨Ck, hCk, H⟩ := H Ck₀
  exact ⟨Ck, hCk, fun ν hν => (H ν hν).2.2 (hk120 ν hν).1 (hk120 ν hν).2⟩

/-- The scales of the schedule are separated for all large `u`, §25.1 [sub:common-path-1]. -/
private theorem runs_sep (F : runs_Fix) (z : runs_Span) (e₀ ε : ℝ) (hθ : 0 < F.θ ∧ F.θ < 1)
    (hα₁ : F.α₁ = F.θ / 10 ^ 7) (hα : 0 < F.α₁ ∧ F.α₁ ≤ 1 / 100) (hlo : 0 < z.lo) (hε : 0 < ε)
    (he : e₀ ≤ ε / 2) :
    ∃ u₀ : ℝ, 1 < u₀ ∧ ∀ u : ℝ, u₀ ≤ u → runs_Sep F z e₀ ε u (runs_times u) := by
  obtain ⟨uS, HS⟩ := sched_exists
  obtain ⟨η, hη, r1, r2, r4, r5⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ F.θ ∧ η ≤ ε ∧ η ≤ 1 / 1000 ∧
      η * (10 ^ 6 * (|Real.log z.lo| + 1)) ≤ F.θ := by
    have hD : 0 < 10 ^ 6 * (|Real.log z.lo| + 1) := by positivity
    have h0 := hθ.1
    refine ⟨min (min F.θ ε) (min (1 / 1000) (F.θ / (10 ^ 6 * (|Real.log z.lo| + 1)))),
      by positivity, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · simp
    · rw [← le_div_iff₀ hD]; exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨uR, -, HR⟩ := sched_small η hη
  obtain ⟨uQ, hQ⟩ : ∃ uQ : ℝ, ∀ u, uQ ≤ u → 300 ≤ Real.log u ∧
      u ^ (-(1 / 40) : ℝ) ≤ ε / (2 * 44992) := by
    have h2 : ∀ᶠ u : ℝ in Filter.atTop, u ^ (-(1 / 40) : ℝ) ≤ ε / (2 * 44992) :=
      (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 40 by norm_num)).eventually_le_const
        (by positivity)
    exact Filter.eventually_atTop.1 ((Real.tendsto_log_atTop.eventually_ge_atTop 300).and h2)
  obtain ⟨U, v1, v2, v3, v4⟩ : ∃ U, uS ≤ U ∧ uR ≤ U ∧ uQ ≤ U ∧ 1 < U := by
    refine ⟨max (max uS uR) (max uQ 2), by simp, by simp, by simp, ?_⟩
    exact lt_of_lt_of_le one_lt_two ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨U, v4, fun u hu => ?_⟩
  have hex := HS u (v1.trans hu)
  obtain ⟨t, ht'⟩ : ∃ t, t = runs_times u := ⟨_, rfl⟩
  have ht : IsSched u 44991 t := by
    rw [ht', runs_times, dite_eq_left hex]
    exact hex.choose_spec
  rw [← ht']
  obtain ⟨q1, q2, q3, q4, q5, q6, -⟩ := HR u (v2.trans hu) _ t ht
  obtain ⟨g1, g2⟩ := hQ u (v3.trans hu)
  have hu1 : 1 ≤ u := by linarith
  have hT := runs_clock hu1
  have hT0 : 0 ≤ upT u := by linarith
  have hpos : ∀ m ≤ (44991 : ℕ), 1 ≤ η * t m ∧ 0 < t m := fun m hm => by
    have h1 : 1 ≤ η * t m := by linarith [q4 m hm]
    refine ⟨h1, ?_⟩
    by_contra hc
    linarith [mul_nonpos_of_nonneg_of_nonpos hη.le (not_lt.1 hc)]
  have hmul : ∀ {b s : ℝ}, η ≤ b → 0 ≤ s → η * s ≤ b * s :=
    fun h1 h2 => mul_le_mul_of_nonneg_right h1 h2
  have hle : ∀ {s : ℝ}, 0 ≤ s → η * s ≤ 1 / 1000 * s := fun h2 => hmul r4 h2
  have up : ∀ m < (44991 : ℕ), t m ≤ t (m + 1) := fun m hm => by
    have h1 := (hpos (m + 1) hm).2
    linarith [q3 m hm, hle h1.le]
  have key : ∀ a b : ℕ, a ≤ b → b ≤ 44991 → t a ≤ t b := fun a b hab => by
    induction b, hab using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ b _ ih => exact fun h => (ih (by omega)).trans (up b (by omega))
  have hNT : t 44991 ≤ η * upT u := by
    have h1 : markT u ≤ upT u := q6.trans (by linarith [hle hT0])
    exact q5.trans (mul_le_mul_of_nonneg_left h1 hη.le)
  have h00 := hpos 0 (Nat.zero_le _)
  have hlog : 0 ≤ Real.log u := by linarith
  have hT' : ∀ m ≤ (44991 : ℕ), t m ≤ ε * upT u ∧ t m ≤ upT u := fun m hm => by
    have h1 := (key m 44991 hm le_rfl).trans hNT
    exact ⟨h1.trans (hmul r2 hT0), h1.trans (by linarith [hle hT0])⟩
  refine ⟨ht, ⟨?_, ?_, ?_⟩, fun m hm => ⟨(q3 m hm).trans (hmul r2 (hpos (m + 1) hm).2.le),
    (q3 m hm).trans (hmul r1 (hpos (m + 1) hm).2.le)⟩, ?_, fun m hm =>
    ⟨ht.first.1.trans (key 0 m (Nat.zero_le _) hm), (hpos m hm).2, hT' m hm⟩, fun m hm N hN =>
    runs_loss hθ.1 hα₁ hα hlo hη r5 (hpos m hm).1 le_rfl (hpos m hm).2.le hN, by linarith, ?_⟩
  · linarith [hmul r2 h00.2.le]
  · linarith [hmul r1 h00.2.le]
  · linarith [hle h00.2.le, (hT' 0 (Nat.zero_le _)).1]
  · linarith [hle h00.2.le, h00.1]
  · rw [le_div_iff₀ (by norm_num)] at g2
    linarith

set_option maxHeartbeats 1000000 in
-- the choice of all constants in one order
/-- The order of all constants of §25.1 [sub:common-path-1]: the low data forwards, the orders
backwards from `kf`, the high constants forwards, the exponents of the tests, the charts, the
smallness of the intervals, the empirical error at the start, the constants of the lists, the rate
of (25.5) [eq:G99], and the smallness and the mesh of the grid. -/
private theorem runs_ready (hE : EdgeListsStmt) : ∃ (c : LegLow) (CG κ d₀ : ℝ), c.Ok ∧
    c.qin < 3 / 4 ∧ 652 ≤ c.Clab ∧ (1 / 16 ≤ c.ym ∧ c.Yp ≤ 1) ∧ 0 ≤ CG ∧ 3 ≤ κ ∧
    (0 < d₀ ∧ d₀ ≤ 1 / 80000) ∧ ∀ kf : ℕ, 120 ≤ kf → ∃ Ck : ℝ, ∀ ε : ℝ, 0 < ε →
    ∃ (F : runs_Fix) (z : runs_Span) (s : ℕ → runs_Data) (o : ℕ → runs_Out) (e₀ cF εs ε' u₀ : ℝ),
      (F.κ = κ ∧ s 44992 = ⟨c, CG, kf, Ck⟩ ∧ 1 < u₀ ∧ εs ≤ ε) ∧
      (∀ u, u₀ ≤ u → runs_Sep F z e₀ εs u (runs_times u)) ∧ 0 < ε' ∧
      ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ, runs_Ready F z s o e₀ d₀ cF εs ε' AF N0 := by
  obtain ⟨c₀, κ, Ca, CG₀, d₁, w1, w2, w3, w4, w5, w6, w7, w8, w9, HW⟩ :=
    runs_first hE (lowOrd 44992) (lowOrd_ok 44992).1
  obtain ⟨d₂, Cc, hd₂, hCc, HCh⟩ := charts_good
  obtain ⟨εh, hεh, HCh⟩ := HCh 73
  obtain ⟨c, h0, hP, H⟩ := runs_chain κ Ca w6 c₀ CG₀ w1 w2 w3 w4 w8
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hP 44992 le_rfl
  refine ⟨(c 44992).1, (c 44992).2, κ, min d₁ (min d₂ (1 / 80000)), a1, by rw [a4]; norm_num, a3,
    ⟨a6 ▸ w5.1, a7 ▸ w5.2⟩, a5, w6, ⟨by positivity, by simp⟩, fun kf hkf => ?_⟩
  obtain ⟨k, hk, hk120, H⟩ := H kf hkf
  obtain ⟨Ck₀, HW⟩ := HW (k 0)
  obtain ⟨Ck, hCk, H⟩ := H Ck₀
  have hne : Nonempty runs_Out := by
    obtain ⟨o, -⟩ := H 0 (by norm_num)
    exact ⟨o⟩
  choose! o ho H using H
  refine ⟨Ck 44992, fun ε hε => ?_⟩
  -- the exponents and the charts
  obtain ⟨θ, hθ, hTE⟩ := runs_exps 44992 k
  obtain ⟨α₁, hα₁⟩ : ∃ α₁, α₁ = θ / 10 ^ 7 := ⟨_, rfl⟩
  have hθ0 := hθ.1
  have hα : 0 < α₁ ∧ α₁ ≤ 1 / 100 := by rw [hα₁]; constructor <;> [positivity; linarith [hθ.2]]
  obtain ⟨cs, Cs, hcs, hCs, FJ⟩ := fail_joint Cc hCc
  obtain ⟨cl, cρ, hcl, hcl1, hcρ, hcρ1, FJ⟩ := FJ θ hθ.1 hθ.2
  obtain ⟨Cf, CU, hCf, HW⟩ := HW cs Cs cl cρ θ ⟨hcs, hCs⟩ ⟨hcl, hcl1⟩ ⟨hcρ, hcρ1⟩ hθ
  -- the smallness of the intervals
  have H := fun ν (hν : ν < 44992) => H ν hν ⟨κ, Ca, Cc, cs, Cs, cl, cρ, Cf, CU, θ, α₁⟩ rfl rfl
    (hTE ν hν) hCc hα.1 hα.2
  choose! εa A₁ hεa H using H
  obtain ⟨ε₁, hε₁, hε₁'⟩ := runs_min 44992 εa hεa
  obtain ⟨εs, hεs, y1, y2⟩ : ∃ εs, 0 < εs ∧ εs ≤ ε ∧ εs ≤ ε₁ :=
    ⟨min ε ε₁, lt_min hε hε₁, min_le_left _ _, min_le_right _ _⟩
  -- the lists
  have hp : ∀ ν < (44992 : ℕ), 0 ∈ (o ν).p.low ∧ (0 ≤ (o ν).p.q ∧ (o ν).p.q < 1) ∧ 5 ≤ (o ν).p.k ∧
      0 ≤ (o ν).CD := fun ν hν => by
    obtain ⟨-, b2, b3, b4, -, -, b7⟩ := ho ν hν
    obtain ⟨-, d2, -, d4, -⟩ := hP ν hν.le
    have hν' : (ν : ℝ) ≤ 44991 := by exact_mod_cast Nat.lt_succ_iff.1 hν
    have hν0 : (0 : ℝ) ≤ ν := Nat.cast_nonneg ν
    have h1 := hk120 ν hν
    refine ⟨by rw [b2, d2]; exact (lowOrd_ok _).1.1, ?_, by omega, b7.le⟩
    rw [b3, d4]
    constructor <;> linarith
  obtain ⟨hp1, hp2, hp3, hp4⟩ := hp 0 (by norm_num)
  obtain ⟨C₁, c₂, lo, ε₂, A₂, hC₁, hc₂, hlo, hε₂, HF⟩ := HW (εs / 2) (half_pos hεs) (o 0) α₁ hp1 hp2
    hp3 hp4 hα
  have HL := fun ν (hν : ν < 44992) => entry_lists (2 * κ + 1) C₁ α₁ CU (o ν).CD 73 (o ν).p
    (hp ν hν).1 (hp ν hν).2.1 (hp ν hν).2.2.1 hC₁ hα (hp ν hν).2.2.2
  choose! εb Hb A₃ hεb _ HL using HL
  obtain ⟨ε₃, hε₃, hε₃'⟩ := runs_min 44992 εb hεb
  obtain ⟨Hm, hHm⟩ := runs_max 44992 Hb
  obtain ⟨uH, hH⟩ : ∃ uH : ℝ, ∀ u, uH ≤ u → Hm ≤ (1 + Real.log u) ^ C₁ :=
    Filter.eventually_atTop.1 (((tendsto_rpow_atTop hC₁).comp (Filter.tendsto_atTop_add_const_left
      _ 1 Real.tendsto_log_atTop)).eventually_ge_atTop _)
  -- the joint failures
  have FJ := fun ν (hν : ν < 44992) => FJ (o ν).p (k (ν + 1)) κ Ca (o ν).C (θ / 10 ^ 9) Cf c₂
    (ho ν hν).1 (hp ν hν).1 (hp ν hν).2.1.1 (hp ν hν).2.1.2 (hk120 ν hν) (ho ν hν).2.2.2.1 w6
    (ho ν hν).2.2.2.2.1 (ho ν hν).2.2.2.2.2.1 (hTE ν hν) le_rfl hCf hc₂
  choose! cf εc hcf hεc FJ using FJ
  obtain ⟨cF, hcF, hcF'⟩ := runs_min 44992 cf hcf
  obtain ⟨ε₄, hε₄, hε₄'⟩ := runs_min 44992 εc hεc
  obtain ⟨u₀, hu₀, HS⟩ := runs_sep ⟨κ, Ca, Cc, cs, Cs, cl, cρ, Cf, CU, θ, α₁⟩ ⟨C₁, c₂, lo⟩ (εs / 2)
    εs ⟨hθ0, hθ.2.trans_lt (by norm_num)⟩ hα₁ hα hlo hεs le_rfl
  have hU0 : 0 < max uH 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨ε', hε', x1, x2, x3, x4, x5, x6⟩ : ∃ ε', 0 < ε' ∧ ε' ≤ ε₁ ∧ ε' ≤ ε₂ ∧ ε' ≤ ε₃ ∧ ε' ≤ ε₄ ∧
      ε' ≤ εh ∧ ε' ≤ 1 / max uH 1 := by
    refine ⟨min (min ε₁ ε₂) (min (min ε₃ ε₄) (min εh (1 / max uH 1))), by positivity,
      ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp
  refine ⟨⟨κ, Ca, Cc, cs, Cs, cl, cρ, Cf, CU, θ, α₁⟩, ⟨C₁, c₂, lo⟩,
    fun ν => ⟨(c ν).1, (c ν).2, k ν, Ck ν⟩, o, εs / 2, cF, εs, ε', u₀,
    ⟨rfl, by simp only [hk], hu₀, y1⟩, HS, hε', ?_⟩
  obtain ⟨b₁, hb₁⟩ := runs_max 44992 A₁
  obtain ⟨b₃, hb₃⟩ := runs_max 44992 A₃
  refine ⟨max (max b₁ b₃) A₂, fun AF hAF => ?_⟩
  obtain ⟨hA, z2⟩ := max_le_iff.1 hAF
  obtain ⟨z1, z3⟩ := max_le_iff.1 hA
  have H := fun ν (hν : ν < 44992) => H ν hν AF ((hb₁ ν hν).trans z1)
  have HL := fun ν (hν : ν < 44992) => HL ν hν AF ((hb₃ ν hν).trans z3)
  obtain ⟨N₂, HF⟩ := HF AF z2
  choose! N₁ H using H
  choose! N₃ HL using HL
  obtain ⟨B₁, hB₁⟩ := runs_max 44992 N₁
  obtain ⟨B₃, hB₃⟩ := runs_max 44992 N₃
  refine ⟨max (max B₁ B₃) N₂, ⟨w6, w7⟩, ⟨hθ0, hθ.2.trans_lt (by norm_num)⟩, ⟨hα.1, hα.2, hlo, hC₁⟩,
    ⟨hcF, hε', hεs, half_pos hεs, by linarith⟩, ?_, fun ν hν => ?_, fun ν hν => ?_,
      fun ν hν => ?_, ?_⟩
  · refine ⟨ε₂, N₂, x2, le_max_right _ _, ?_⟩
    have h1 := HF Cc
    simp only [h0, hCk]
    intro l n _ Ωs _ P _ u M dd h Ng x g n₀ kw t a kn b1 b2 b3
    exact h1 l n Ωs P u M dd h Ng x g n₀ kw t a kn b1 b2 (b3.trans (min_le_left _ _))
  · exact ⟨εa ν, N₁ ν, ⟨y2.trans (hε₁' ν hν), x1.trans (hε₁' ν hν)⟩,
      (hB₁ ν hν).trans ((le_max_left _ _).trans (le_max_left _ _)), H ν hν⟩
  · refine ⟨εb ν, Hb ν, N₃ ν, x3.trans (hε₃' ν hν),
      (hB₃ ν hν).trans ((le_max_right _ _).trans (le_max_left _ _)), ?_, fun u hu =>
        (hHm ν hν).trans (hH u ((le_max_left _ _).trans (runs_ge hε' x6 hu)))⟩
    intro l kt n Nu _ _ Ωs _ P _ u h E Ng x e lo' H' εl m₀ G g n₀ k₀ k₁ kn Fa R X A ι _ kk S
    exact HL ν hν l kt n Nu Ωs P u h E Ng x (Ck ν) e c₂ lo' H' (c ν).2 74 εl (c ν).1 (k ν) m₀ G g n₀
      k₀ k₁ kn Fa R X A ι kk S
  · exact ⟨cf ν, εc ν, hcF' ν hν, x4.trans (hε₄' ν hν), FJ ν hν⟩
  · refine ⟨εh, x5, ?_⟩
    intro l n N _ _ Ωs _ P _ u M dd h t g n₀ k net b1 b2 b3
    exact HCh l n N Ωs P u M dd h t g n₀ k net b1 b2
      (b3.trans ((min_le_right _ _).trans (min_le_left _ _)))

/-! ### One interval and its return on a grid -/

/-- The node at the start of the interval `m`, §25.4 [sub:common-path-4]: `s_w` for the first one
and the preceding return for the others. -/
def runs_nd (kw : ℕ) (kb : ℕ → ℕ) : ℕ → ℕ
  | 0 => kw
  | m + 1 => kb m

/-- The nodes of the chain of intervals, §25.1 [sub:common-path-1]: the sizes, the separated
schedule, `s_w = 60 log u`, the unit steps `kn i` after `80 log u`, the returns
`t m = 80 log u + a m`, and the starts `ka m` of the tests at `θt m`. -/
structure runs_Grid (F : runs_Fix) (z : runs_Span) (e₀ d₀ εs ε AF N0 : ℝ) (l : ℕ) [NeZero l] {n : ℕ}
    (u M dd h Ng x : ℝ) (g : GridNodes n) (n₀ kw : ℕ) (kn a ka : ℕ → ℕ) (t : ℕ → ℝ) : Prop where
  /-- The sizes. -/
  grid : NodeGrid ε l u h (4 - dd) (upT u) Ng x N0 AF 74 g n₀
  /-- The edge family. -/
  edge : EdgeGrid u (upT u) M dd h ∧ dd ≤ d₀
  /-- The meshes. -/
  mesh : annH u M ≤ 1 / 200 ∧ h ≤ 1 / 4
  /-- The schedule. -/
  sep : runs_Sep F z e₀ εs u t
  /-- The start. -/
  start : n₀ ≤ kw ∧ kw ≤ n ∧ physTime g h kw = 60 * Real.log u
  /-- The unit steps. -/
  units : ∀ i ≤ a 44991, kn i ≤ n ∧ physTime g h (kn i) = 80 * Real.log u + i
  /-- The returns. -/
  ends : ∀ m ≤ (44991 : ℕ), t m = 80 * Real.log u + a m
  /-- The starts of the tests. -/
  tests : ∀ m ≤ (44991 : ℕ), physTime g h (ka m) = F.θ * t m

/-- The host of the chain of intervals, §25.3 [sub:common-path-3]: the lists, the charts of all
returns, and the tiles of the residual on the event `Aw` at `s_w`. -/
structure runs_Host (F : runs_Fix) {l n kt : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    {ι : Type} [Fintype ι] (u M h : ℝ) (kw : ℕ) (t : ℕ → ℝ) {kk : ι → ℕ}
    (S : ∀ i, Matrix (Site l) (Fin (kk i)) ℝ) (Nc : ℕ → ℕ)
    (cell : ℕ → Site l → ℕ) (net : ℕ → Finset (Site l))
    (𝒬 : ℕ → Site l → Finset (Finset (Site l))) (Fa : TileIndex kt kt → Finset (Site l))
    (R : GridSpace (Site l) n Ωs → TileIndex kt kt → Matrix (Site l) (Site l) ℂ)
    (BA : GridSpace (Site l) n Ωs → TileIndex kt kt → ℝ) (Aw : Set (GridSpace (Site l) n Ωs)) :
    Prop where
  /-- The lists. -/
  lists : ∀ i, ProbList u (S i)
  /-- The number of the lists. -/
  card : (Fintype.card ι : ℝ) ≤ Real.exp (F.CU * upT u * Real.log u)
  /-- The charts. -/
  charts : ∀ m ≤ (44991 : ℕ), 0 < Nc m ∧ ChartSys (Nc m) u M h (t m) F.θ F.Cf F.cρ F.cs F.Cs F.cl
    (cell m) (net m) (𝒬 m) S
  /-- The tiles. -/
  tiles : TileSum (gridPast kw) (gridMeasure P) F.κ F.Ca u h (upT u) Aw Fa R BA

/-- The state at the start of the interval `m`, §25.4 [sub:common-path-4]: the entrance data for the
residual of the surviving tiles `X m` on the event `A` and, up to the last return, the lists at the
end of the interval. -/
structure runs_St (F : runs_Fix) (z : runs_Span) (s : ℕ → runs_Data) (o : ℕ → runs_Out) (e₀ εs : ℝ)
    {l n kt : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] {ι : Type} (u h dd : ℝ) (m₀ : ℂ)
    (g : GridNodes n) (n₀ kw : ℕ)
    (kn a : ℕ → ℕ) {kk : ι → ℕ} (S : ∀ i, Matrix (Site l) (Fin (kk i)) ℝ)
    (Fa : TileIndex kt kt → Finset (Site l))
    (R : GridSpace (Site l) n Ωs → TileIndex kt kt → Matrix (Site l) (Site l) ℂ)
    (X : ℕ → GridSpace (Site l) n Ωs → Finset (TileIndex kt kt))
    (Aw : Set (GridSpace (Site l) n Ωs)) (m : ℕ) (A : Set (GridSpace (Site l) n Ωs)) : Prop where
  /-- The events decrease. -/
  sub : A ⊆ Aw
  /-- The entrance data. -/
  leg : ∃ G : CellGrid l, LegStart (2 * F.κ + 1) εs (s m).CG (s m).c (s m).k (s m).Ck
    (e₀ + m * u ^ (-(1 / 40) : ℝ)) m₀ G u h (4 - dd) (upT u) g n₀ (runs_nd kw (fun m => kn (a m)) m)
    (fun ω => tileOp (R ω) (X m ω)) A
  /-- The surviving tiles are known. -/
  tiles : ∀ X₀, MeasurableSet[gridPast (runs_nd kw (fun m => kn (a m)) m)] {ω | X m ω = X₀}
  /-- The lists at the end of the interval. -/
  lists : m ≤ 44991 → ∃ Bl : Set (GridSpace (Site l) n Ωs),
    gridMeasure P Bl ≤ ENNReal.ofReal (Real.exp (-(73 * upT u))) ∧
    ListsOK (2 * F.κ + 1) (o m).CD (e₀ + m * u ^ (-(1 / 40) : ℝ)) u h (4 - dd) g n₀
      (runs_nd kw (fun m => kn (a m)) m) (kn (a m)) Fa S z.c₂
      ((1 - F.α₁) ^ (2 * a m + m) * z.lo) ((1 + Real.log u) ^ z.C₁) (o m).p m₀ R (X m) (A \ Bl)

/-- The order of two nodes from the order of their times. -/
private theorem runs_le {n : ℕ} (g : GridNodes n) {h : ℝ} {a b : ℕ} (ha : a ≤ n)
    (hab : physTime g h a ≤ physTime g h b) : a ≤ b := by
  by_contra hc
  have h1 : (⟨min b n, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (n + 1)) <
      ⟨min a n, Nat.lt_succ_of_le (min_le_right _ _)⟩ := by
    simp only [Fin.mk_lt_mk]
    omega
  have := g.strictMono h1
  unfold physTime gridTime at hab
  linarith

section Grid

variable {F : runs_Fix} {z : runs_Span} {e₀ d₀ εs ε AF N0 : ℝ} {l : ℕ} [NeZero l] {n : ℕ}
  {u M dd h Ng x : ℝ} {g : GridNodes n} {n₀ kw : ℕ} {kn a ka : ℕ → ℕ} {t : ℕ → ℝ}

/-- The numbers of units increase strictly along the returns, §25.1 [sub:common-path-1]. -/
private theorem runs_count (H : runs_Grid F z e₀ d₀ εs ε AF N0 l u M dd h Ng x g n₀ kw kn a ka t)
    (hθ : F.θ < 1) {m : ℕ} (hm : m < 44991) : a m < a (m + 1) := by
  have h1 := (H.sep.step m hm).2
  have h2 := (H.sep.times (m + 1) hm).2.1
  have h3 : t m < t (m + 1) := by nlinarith
  rw [H.ends m hm.le, H.ends (m + 1) hm] at h3
  exact_mod_cast (add_lt_add_iff_left _).1 h3

/-- The numbers of units are at most the last one, §25.1 [sub:common-path-1]. -/
private theorem runs_count_le (H : runs_Grid F z e₀ d₀ εs ε AF N0 l u M dd h Ng x g n₀ kw kn a ka t)
    (hθ : F.θ < 1) {m : ℕ} (hm : m ≤ 44991) : a m ≤ a 44991 := by
  have key : ∀ b, m ≤ b → b ≤ 44991 → a m ≤ a b := fun b hb => by
    induction b, hb using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ b _ ih => exact fun h => (ih (by omega)).trans (runs_count H hθ (by omega)).le
  exact key _ hm le_rfl

/-- The node of a return, §25.1 [sub:common-path-1]. -/
private theorem runs_end (H : runs_Grid F z e₀ d₀ εs ε AF N0 l u M dd h Ng x g n₀ kw kn a ka t)
    (hθ : F.θ < 1) {m : ℕ} (hm : m ≤ 44991) :
    kn (a m) ≤ n ∧ physTime g h (kn (a m)) = t m := by
  obtain ⟨h1, h2⟩ := H.units (a m) (runs_count_le H hθ hm)
  exact ⟨h1, h2.trans (H.ends m hm).symm⟩

/-- The order of the nodes of an interval: its start, the start of the tests, and the return, with
the times of the start against `εt` and `θt`, §25.1 [sub:common-path-1]. -/
private theorem runs_order (H : runs_Grid F z e₀ d₀ εs ε AF N0 l u M dd h Ng x g n₀ kw kn a ka t)
    (hθ : 0 < F.θ ∧ F.θ < 1) {m : ℕ} (hm : m ≤ 44991) :
    kw ≤ runs_nd kw (fun m => kn (a m)) m ∧ runs_nd kw (fun m => kn (a m)) m ≤ ka m ∧
      ka m < kn (a m) ∧ physTime g h (runs_nd kw (fun m => kn (a m)) m) ≤ εs * t m := by
  have h0 := (H.sep.times m hm).2.1
  have e1 := (runs_end H hθ.2 hm).2
  have h1 : ka m < kn (a m) := runs_lt g (h := h) (by rw [H.tests m hm, e1]; nlinarith)
  have h2 : runs_nd kw (fun m => kn (a m)) m ≤ n ∧
      physTime g h (runs_nd kw (fun m => kn (a m)) m) ≤ εs * t m ∧
      physTime g h (runs_nd kw (fun m => kn (a m)) m) ≤ F.θ * t m ∧
      60 * Real.log u ≤ physTime g h (runs_nd kw (fun m => kn (a m)) m) := by
    cases m with
    | zero =>
      simp only [runs_nd]
      rw [H.start.2.2]
      exact ⟨H.start.2.1, H.sep.start.1, H.sep.start.2.1, le_rfl⟩
    | succ m =>
      simp only [runs_nd]
      obtain ⟨h3, h4⟩ := runs_end H hθ.2 (show m ≤ 44991 by omega)
      rw [h4]
      refine ⟨h3, (H.sep.step m hm).1, (H.sep.step m hm).2, ?_⟩
      rw [H.ends m (by omega)]
      have : 0 ≤ Real.log u := by linarith [H.sep.count]
      have : (0 : ℝ) ≤ a m := Nat.cast_nonneg _
      linarith
  exact ⟨runs_le g H.start.2.1 (H.start.2.2.trans_le h2.2.2.2),
    runs_le g h2.1 (by rw [H.tests m hm]; exact h2.2.2.1), h1, h2.2.1⟩

/-- The lower bounds of the lists along the chain stay above the levels that the return and the
next interval need, §25.4 [sub:common-path-4]. -/
private theorem runs_low (H : runs_Grid F z e₀ d₀ εs ε AF N0 l u M dd h Ng x g n₀ kw kn a ka t)
    (hθ : 0 < F.θ ∧ F.θ < 1) {m : ℕ} (hm : m ≤ 44991) :
    Real.exp (-(F.θ * t m / 50000)) ≤ (1 - F.α₁) ^ (2 * a m + m) * z.lo ∧
      Real.exp (-(upT u / 2)) ≤ (1 - F.α₁) ^ (2 * a m + m + 1) * z.lo := by
  have h1 : (m : ℝ) ≤ 44991 := by exact_mod_cast hm
  have h2 := H.sep.count
  have h3 := H.ends m hm
  obtain ⟨-, h4, -, h5⟩ := H.sep.times m hm
  refine ⟨H.sep.loss m hm _ (by push_cast; linarith), le_trans (Real.exp_le_exp.2 ?_)
    (H.sep.loss m hm _ (by push_cast; linarith))⟩
  nlinarith

end Grid

set_option maxHeartbeats 1000000 in
-- the return, the joint failure and the next lists at one grid
/-- One step of the chain, §25.4 [sub:common-path-4] to §25.6 [sub:common-path-6]: from the state at
the start of the interval `m` there is a smaller event, known at the return `t m`, with failure at
most `e^{−72T}`, on which the tests are known and (25.5) [eq:G99] holds, with the state at the start
of the next interval. -/
private theorem runs_next {F : runs_Fix} {z : runs_Span} {s : ℕ → runs_Data} {o : ℕ → runs_Out}
    {e₀ d₀ cF εs ε AF N0 : ℝ} (HR : runs_Ready F z s o e₀ d₀ cF εs ε AF N0) {l n kt : ℕ} [NeZero l]
    [NeZero kt] {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] {P : ∀ k, Measure (Ωs k)}
    [∀ k, IsProbabilityMeasure (P k)] {ι : Type} [Fintype ι] {u M dd h Ng x : ℝ} {g : GridNodes n}
    {n₀ kw : ℕ} {kn a ka : ℕ → ℕ} {t : ℕ → ℝ}
    (HG : runs_Grid F z e₀ d₀ εs ε AF N0 l u M dd h Ng x g n₀ kw kn a ka t) {kk : ι → ℕ}
    {S : ∀ i, Matrix (Site l) (Fin (kk i)) ℝ} {Nc : ℕ → ℕ} {cell : ℕ → Site l → ℕ}
    {net : ℕ → Finset (Site l)} {𝒬 : ℕ → Site l → Finset (Finset (Site l))}
    {Fa : TileIndex kt kt → Finset (Site l)}
    {R : GridSpace (Site l) n Ωs → TileIndex kt kt → Matrix (Site l) (Site l) ℂ}
    {BA : GridSpace (Site l) n Ωs → TileIndex kt kt → ℝ} {Aw : Set (GridSpace (Site l) n Ωs)}
    (HH : runs_Host F P u M h kw t S Nc cell net 𝒬 Fa R BA Aw) {m₀ : ℂ}
    {X : ℕ → GridSpace (Site l) n Ωs → Finset (TileIndex kt kt)}
    (hXp : ∀ m ω, ∀ b ∈ X m ω, 0 < actCh Aw R BA ω b) {m : ℕ} (hm : m ≤ 44991)
    (hXs : X (m + 1) = fun ω => afterRet u h (t m) Fa (actCh Aw R BA ω)
      (okAt u h (4 - dd) F.θ (t m) g n₀ (kn (a m)) Fa R ω (X m ω)) (X m ω))
    {A : Set (GridSpace (Site l) n Ωs)}
    (HS : runs_St F z s o e₀ εs P u h dd m₀ g n₀ kw kn a S Fa R X Aw m A) :
    ∃ A' : Set (GridSpace (Site l) n Ωs),
      runs_St F z s o e₀ εs P u h dd m₀ g n₀ kw kn a S Fa R X Aw (m + 1) A' ∧ A' ⊆ A ∧
      gridMeasure P (A \ A') ≤ ENNReal.ofReal (Real.exp (-(72 * upT u))) ∧
      (∀ X₀ P₀, MeasurableSet[gridPast (kn (a m))]
        (A' ∩ {ω | okAt u h (4 - dd) F.θ (t m) g n₀ (kn (a m)) Fa R ω X₀ P₀})) ∧
      ∀ Q : Finset (Finset (TileIndex kt kt)), Anderson2D.Return.JointFailureBound (gridMeasure P)
        (gridPast (runs_nd kw (fun m => kn (a m)) m))
        {ω | ω ∈ A' ∧ ∀ S ∈ Q, EligComp u h (t m) Fa (actCh Aw R BA ω) (X m ω) S ∧
          ¬ okAt u h (4 - dd) F.θ (t m) g n₀ (kn (a m)) Fa R ω (X m ω) S}
        (Real.exp (-(cF * Q.card * (t m ^ 2 / Real.log (2 + t m))))) := by
  classical
  have hm' : m < 44992 := by omega
  have hθ := HR.exps
  obtain ⟨hcF, hε, hεs, he₀, he₀s⟩ := HR.small
  obtain ⟨hα, hα1, hlo, hC₁⟩ := HR.loss
  have hsc := HG.grid.scale
  have hu1 : 1 ≤ u := hsc.base.size
  have hT32 := runs_clock hu1
  have hT0 : 0 ≤ upT u := by linarith
  have hlog : 0 ≤ Real.log u := Real.log_nonneg hu1
  obtain ⟨k1, k2, k3, k4⟩ := runs_order HG hθ hm
  obtain ⟨k5, k6⟩ := runs_end HG hθ.2 hm
  obtain ⟨t1, t2, t3, t4⟩ := HG.sep.times m hm
  obtain ⟨lo1, lo2⟩ := runs_low HG hθ hm
  obtain ⟨hNc, hCS⟩ := HH.charts m hm
  have : NeZero (Nc m) := ⟨hNc.ne'⟩
  obtain ⟨G, hG⟩ := HS.leg
  obtain ⟨Bl, hBl, hLO⟩ := HS.lists hm
  obtain ⟨kb, hkb⟩ : ∃ kb, kb = kn (a m) := ⟨_, rfl⟩
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, k₀ = runs_nd kw (fun m => kn (a m)) m := ⟨_, rfl⟩
  have hH1 : 1 ≤ (1 + Real.log u) ^ z.C₁ := Real.one_le_rpow (by linarith) hC₁.le
  have hupow : 0 ≤ u ^ (-(1 / 40) : ℝ) := Real.rpow_nonneg (by linarith) _
  have hemp : e₀ + m * u ^ (-(1 / 40) : ℝ) + u ^ (-(1 / 40) : ℝ) ≤ εs := by
    have h1 : (m : ℝ) + 1 ≤ 44992 := by exact_mod_cast hm'
    have h2 := HG.sep.emp
    nlinarith
  -- the charts
  obtain ⟨ε₁, x1, HC⟩ := HR.charts
  have hch := HC l n (Nc m) Ωs P u M dd h (t m) g n₀ (kn (a m)) (net m) (hsc.mono hε x1 hT0)
    HG.edge.1 HG.edge.2 (HG.start.1.trans (k1.trans (k2.trans k3.le))) k5 HG.grid.start.2 k6 t1 t4
    hCS.side.1 hCS.side.2.1 hCS.card
  -- the interval
  obtain ⟨ε₂, N₂, ⟨x2, x2'⟩, y2, HL⟩ := HR.legs m hm'
  have HL := HL l kt n (Nc m) Ωs P u M dd h Ng x (e₀ + m * u ^ (-(1 / 40) : ℝ)) εs z.c₂
    ((1 - F.α₁) ^ (2 * a m + m) * z.lo) ((1 + Real.log u) ^ z.C₁) m₀ G g n₀ kw
    (runs_nd kw (fun m => kn (a m)) m) (ka m) (kn (a m)) Fa R BA (X m) Aw A Bl ι kk S (cell m)
    (net m) (𝒬 m)
  simp only [k6] at HL
  rw [show (72 : ℝ) + 2 = 74 by norm_num, show (72 : ℝ) + 1 = 73 by norm_num] at HL
  obtain ⟨A', G', b1, b2, b3, b4, b5, b6⟩ := HL (runs_grid hε x2' HG.grid y2 hT0) HG.edge.1
    HG.start.1 k1 k2 k3 k5 (HG.tests m hm) t1
    (k4.trans (mul_le_mul_of_nonneg_right x2 t2.le)) HH.tiles HS.sub HH.lists hCS hH1 lo1 hch hBl
    HS.tiles (runs_leg_mono x2 hT0 hG) hLO
  have hEn := b6 t3 hemp
  rw [← hXs] at hEn
  have he' : e₀ + m * u ^ (-(1 / 40) : ℝ) + u ^ (-(1 / 40) : ℝ) =
      e₀ + (m + 1 : ℕ) * u ^ (-(1 / 40) : ℝ) := by push_cast; ring
  rw [he'] at hEn
  refine ⟨A', ⟨b1.trans HS.sub, ⟨G', hEn.leg⟩, hEn.tiles, fun hm1 => ?_⟩, b1, b3, b4, fun Q => ?_⟩
  · -- the lists at the next return
    obtain ⟨ε₃, H₀, N₃, x3, y3, HL, hH₀⟩ := HR.lists (m + 1) (by omega)
    have hlt := runs_count HG hθ.2 (show m < 44991 by omega)
    have hle := runs_count_le HG hθ.2 hm1
    have hlow : (1 - F.α₁) * ((1 - F.α₁) ^ (2 * a m + m) * z.lo) =
        (1 - F.α₁) ^ (2 * a m + m + 1) * z.lo := by ring
    rw [hlow] at hEn
    obtain ⟨Bl', hBl', hLO'⟩ := HL l kt n (a (m + 1) - a m) Ωs P u h (4 - dd) Ng x _ _ _ εs m₀ G' g
      n₀ (kn (a m)) (kn (a (m + 1))) (fun i => kn (a m + i)) Fa R (X (m + 1)) A' ι kk S
      (runs_grid hε x3 HG.grid y3 hT0) (runs_end HG hθ.2 hm1).1 (by omega) rfl
      (by rw [show a m + (a (m + 1) - a m) = a (m + 1) by omega])
      (fun i hi => by
        rw [(HG.units (a m + i) (by omega)).2, k6, HG.ends m hm]; push_cast; ring)
      HH.lists HH.card (mul_pos (pow_pos (by linarith) _) hlo) lo2 (hH₀ u hsc.large) le_rfl hEn
    refine ⟨Bl', hBl', ?_⟩
    have hpow : (1 - F.α₁) ^ (2 * (a (m + 1) - a m)) * ((1 - F.α₁) ^ (2 * a m + m + 1) * z.lo) =
        (1 - F.α₁) ^ (2 * a (m + 1) + (m + 1)) * z.lo := by
      rw [← mul_assoc, ← pow_add]
      congr 2
      omega
    rw [hpow] at hLO'
    exact hLO'
  · -- the joint failure
    obtain ⟨c, ε₄, x4, x5, HF⟩ := HR.fails m hm'
    have hJ := HF l kt n (Nc m) Ωs P u M dd h (t m)
      (e₀ + m * u ^ (-(1 / 40) : ℝ) + (o m).CD * Real.sqrt (upT u / u))
      (0.41 * (1 + Real.log u) ^ z.C₁) m₀ g n₀ kw (runs_nd kw (fun m => kn (a m)) m) (ka m)
      (kn (a m)) Fa R BA Aw (X m) (cell m) (net m) (𝒬 m) Q HG.edge.1 HG.mesh.1
      (hsc.mono hε x5 hT0) HG.start.1 k1 k2 k3 k5 HG.grid.start.2 (HG.tests m hm) k6 hCS.side.1
      hCS.side.2.1 hCS.side.2.2 HH.tiles HS.tiles (fun ω _ => hXp m ω) hCS.fam hCS.cells.1
      hCS.cells.2
    intro E hE
    refine (measure_mono (Set.inter_subset_inter_right E fun ω hω => ?_)).trans ((hJ E hE).trans ?_)
    · exact ⟨HS.sub (b1 hω.1), b5 ε₄ (hsc.mono hε x5 hT0) ω hω.1, hω.2⟩
    · refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg ?_))) _
      have h1 : 0 ≤ t m ^ 2 / Real.log (2 + t m) :=
        div_nonneg (sq_nonneg _) (Real.log_nonneg (by linarith))
      gcongr

/-! ### The whole chain on one grid -/

/-- A sequence of events with a property of each one and a relation of consecutive ones. -/
private theorem runs_seq {α : Type*} {N : ℕ} {St : ℕ → α → Prop} {Nx : ℕ → α → α → Prop} {A₀ : α}
    (h0 : St 0 A₀) (h : ∀ m < N, ∀ A, St m A → ∃ A', St (m + 1) A' ∧ Nx m A A') :
    ∃ A : ℕ → α, A 0 = A₀ ∧ (∀ m ≤ N, St m (A m)) ∧ ∀ m < N, Nx m (A m) (A (m + 1)) := by
  classical
  have h' : ∀ m A, ∃ A', m < N → St m A → St (m + 1) A' ∧ Nx m A A' := fun m A => by
    by_cases hc : m < N ∧ St m A
    · obtain ⟨A', h1⟩ := h m hc.1 A hc.2
      exact ⟨A', fun _ _ => h1⟩
    · exact ⟨A, fun h1 h2 => absurd ⟨h1, h2⟩ hc⟩
  choose f hf using h'
  obtain ⟨A, hA0, hA⟩ : ∃ A : ℕ → α, A 0 = A₀ ∧ ∀ m, A (m + 1) = f m (A m) :=
    ⟨fun m => Nat.rec A₀ f m, rfl, fun _ => rfl⟩
  have hSt : ∀ m ≤ N, St m (A m) := fun m => by
    induction m with
    | zero => exact fun _ => by rw [hA0]; exact h0
    | succ m ih => exact fun hm => by rw [hA]; exact (hf m _ hm (ih (by omega))).1
  exact ⟨A, hA0, hSt, fun m hm => by rw [hA]; exact (hf m _ hm (hSt m hm.le)).2⟩

/-- The tests of the returns along the chain, §25.7 [sub:common-path-7]; there is no test after the
last return. -/
def runs_ok {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type} (u h E θ : ℝ) (t : ℕ → ℝ)
    (g : GridNodes n) (n₀ : ℕ) (kb : ℕ → ℕ) (Fa : TileIndex kt kt → Finset (Site l))
    (R : GridSpace (Site l) n Ωs → TileIndex kt kt → Matrix (Site l) (Site l) ℂ)
    (ω : GridSpace (Site l) n Ωs) (m : ℕ) (X S : Finset (TileIndex kt kt)) : Prop :=
  m ≤ 44991 → okAt u h E θ (t m) g n₀ (kb m) Fa R ω X S

set_option maxHeartbeats 1000000 in
-- the premises of the forest iteration are checked at one grid
/-- The chain of all intervals on one grid, §25.7 [sub:common-path-7]: except for a failure
`e^{−68T}` no tile is left after the last return, and the native operator has the entrance data
there. -/
private theorem runs_run {F : runs_Fix} {z : runs_Span} {s : ℕ → runs_Data} {o : ℕ → runs_Out}
    {e₀ d₀ cF εs ε AF N0 : ℝ} (HR : runs_Ready F z s o e₀ d₀ cF εs ε AF N0) {l n : ℕ} [NeZero l]
    {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] {P : ∀ k, Measure (Ωs k)}
    [∀ k, IsProbabilityMeasure (P k)] {u M dd h Ng x : ℝ} {g : GridNodes n}
    {n₀ kw : ℕ} {kn a ka : ℕ → ℕ} {t : ℕ → ℝ}
    (HG : runs_Grid F z e₀ d₀ εs ε AF N0 l u M dd h Ng x g n₀ kw kn a ka t)
    (hseed : HasSeeds P g u h kw)
    (hFE : ∀ (Ω : Type) [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (k : ℕ)
      [NeZero k] (ℱ : Filtration ℕ mΩ) (A : Set Ω)
      (Fa : TileIndex k k → Finset (Site l)) (R : Ω → TileIndex k k → Matrix (Site l) (Site l) ℂ)
      (BA : Ω → TileIndex k k → ℝ) (Good : ℕ → Set Ω)
      (ok : Ω → ℕ → Finset (TileIndex k k) → Finset (TileIndex k k) → Prop),
      ForestHyp μ ℱ F.κ F.Ca cF u h 44991 t A Fa R BA Good ok →
      μ {ω | ω ∈ Good (44991 + 1) ∧ surv u h t Fa (actCh A R BA ω) (ok ω) (44991 + 1) ≠ ∅} ≤
        ENNReal.ofReal (Real.exp (-(71 * upT u)))) :
    ∃ (A : Set (GridSpace (Site l) n Ωs)) (m₀ : ℂ) (G : CellGrid l),
      gridMeasure P Aᶜ ≤ ENNReal.ofReal (Real.exp (-(68 * upT u))) ∧
      LegStart (2 * F.κ + 1) εs (s 44992).CG (s 44992).c (s 44992).k (s 44992).Ck
        (e₀ + (44992 : ℕ) * u ^ (-(1 / 40) : ℝ)) m₀ G u h (4 - dd) (upT u) g n₀ (kn (a 44991))
        (fun _ => Anderson2D.hopping l) A := by
  classical
  have hθ := HR.exps
  obtain ⟨hcF, hε, hεs, he₀, he₀s⟩ := HR.small
  have hsc := HG.grid.scale
  have hu1 : 1 ≤ u := hsc.base.size
  have hT32 := runs_clock hu1
  have hT0 : 0 ≤ upT u := by linarith
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := Anderson2D.Assign.run_grid_prob P
  have ha0 : 1 ≤ a 0 := by
    have h1 := HG.sep.unit
    rw [HG.ends 0 (Nat.zero_le _)] at h1
    exact_mod_cast (add_le_add_iff_left _).1 h1
  -- the first interval
  obtain ⟨ε₁, N₁, x1, y1, H1⟩ := HR.first
  obtain ⟨ι, iι, kk, S, Nc, cell, net, 𝒬, kt, ikt, Fa, R, BA, Aw, m₀, c1, c2, c3, c4, c5, H1⟩ :=
    H1 l n Ωs P u M dd h Ng x g n₀ kw t (a 0) kn (runs_grid hε x1 HG.grid y1 hT0) HG.edge.1
      HG.edge.2 HG.mesh.2 HG.sep.sched HG.start.1 HG.start.2.1 hseed ha0
      fun i hi => HG.units i (hi.trans (runs_count_le HG hθ.2 (Nat.zero_le _)))
  have HH : runs_Host F P u M h kw t S Nc cell net 𝒬 Fa R BA Aw := ⟨c1, c2, c3, c4⟩
  obtain ⟨okk, hokk⟩ : ∃ okk, okk = fun ω : GridSpace (Site l) n Ωs =>
    runs_ok u h (4 - dd) F.θ t g n₀ (fun m => kn (a m)) Fa R ω := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : ℕ → GridSpace (Site l) n Ωs → Finset (TileIndex kt kt), X = fun m ω =>
    surv u h t Fa (actCh Aw R BA ω) (okk ω) m := ⟨_, rfl⟩
  have hX0 : ∀ ω b, b ∈ X 0 ω ↔ 0 < actCh Aw R BA ω b := fun ω b => by
    rw [hX]; simp only [surv, Finset.mem_filter, Finset.mem_univ, true_and]
  have hokm : ∀ m ≤ (44991 : ℕ), ∀ ω, okk ω m =
      okAt u h (4 - dd) F.θ (t m) g n₀ (kn (a m)) Fa R ω := fun m hm ω => by
    rw [hokk]
    funext Y P₀
    exact propext ⟨fun h1 => h1 hm, fun h1 _ => h1⟩
  have hXs : ∀ m ≤ (44991 : ℕ), X (m + 1) = fun ω => afterRet u h (t m) Fa (actCh Aw R BA ω)
      (okAt u h (4 - dd) F.θ (t m) g n₀ (kn (a m)) Fa R ω (X m ω)) (X m ω) := fun m hm => by
    funext ω
    rw [← hokm m hm ω, hX]
    simp only [surv]
  have hXp : ∀ m ω, ∀ b ∈ X m ω, 0 < actCh Aw R BA ω b := fun m ω => by
    induction m with
    | zero => exact fun b hb => (hX0 ω b).1 hb
    | succ m ih =>
      intro b hb
      refine ih b ?_
      rw [hX] at hb ⊢
      simp only [surv, afterRet] at hb
      exact (Finset.mem_filter.1 hb).1
  obtain ⟨d1, d2, Bl, d3, d4⟩ := H1 (X 0) hX0
  obtain ⟨G, hG⟩ := d2 εs he₀s HG.sep.start.2.2
  have hS0 : runs_St F z s o e₀ εs P u h dd m₀ g n₀ kw kn a S Fa R X Aw 0 Aw := by
    refine ⟨subset_rfl, ⟨G, ?_⟩, d1, fun _ => ⟨Bl, d3, ?_⟩⟩
    · simpa only [Nat.cast_zero, zero_mul, add_zero, runs_nd] using hG
    · simpa only [Nat.cast_zero, zero_mul, add_zero, runs_nd] using d4
  obtain ⟨A, hA0, hSt, hNx⟩ := runs_seq (N := 44992) hS0 fun m hm A hA =>
    runs_next HR HG HH hXp (Nat.lt_succ_iff.1 hm) (hXs m (Nat.lt_succ_iff.1 hm)) hA
  -- the filtration and the guards
  obtain ⟨nd, hnd⟩ : ∃ nd, nd = runs_nd kw fun m => kn (a m) := ⟨_, rfl⟩
  have hnds : ∀ m, nd (m + 1) = kn (a m) := fun m => by rw [hnd]; simp only [runs_nd]
  have hndm : Monotone fun m => nd (min m 44992) := monotone_nat_of_le_succ fun m => by
    rcases Nat.lt_or_ge m 44992 with h1 | h1
    · rw [min_eq_left h1.le, min_eq_left (Nat.succ_le_of_lt h1), hnds, hnd]
      obtain ⟨-, k2, k3, -⟩ := runs_order HG hθ (Nat.lt_succ_iff.1 h1)
      exact k2.trans k3.le
    · rw [min_eq_right h1, min_eq_right (h1.trans (Nat.le_succ m))]
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (GridSpace (Site l) n Ωs)) :=
    { seq := fun m => gridPast (nd (min m 44992))
      mono' := fun i j hij => gridPast_mono (hndm hij)
      le' := fun m => gridPast_le _ }
  have hsub : ∀ m < (44992 : ℕ), A (m + 1) ⊆ A m := fun m hm => (hNx m hm).1
  have hanti : Antitone fun m => A (min m 44992) := antitone_nat_of_succ_le fun m => by
    rcases Nat.lt_or_ge m 44992 with h1 | h1
    · rw [min_eq_left h1.le, min_eq_left (Nat.succ_le_of_lt h1)]
      exact hsub m h1
    · rw [min_eq_right h1, min_eq_right (h1.trans (Nat.le_succ m))]
  have hFH : ForestHyp (gridMeasure P) ℱ F.κ F.Ca cF u h 44991 t Aw Fa R BA
      (fun m => A (min m 44992)) okk := by
    refine ⟨?_, HG.sep.sched, ⟨?_, hanti, fun m => ?_⟩, fun m Y P₀ => ?_, fun m hm Q => ?_⟩
    · have e : ℱ 0 = gridPast kw := by
        change gridPast (nd (min 0 44992)) = _
        rw [Nat.zero_min, hnd]; simp only [runs_nd]
      rw [e]; exact c4
    · rw [Nat.zero_min, hA0]
    · obtain ⟨G', h1⟩ := (hSt (min m 44992) (min_le_right _ _)).leg
      have := h1.meas.1
      rw [← hnd] at this
      exact this
    · rcases Nat.lt_or_ge m 44992 with h1 | h1
      · have h2 := (hNx m h1).2.2.1 Y P₀
        simp only [← hokm m (Nat.lt_succ_iff.1 h1)] at h2
        rw [← hnds] at h2
        have e : ℱ (m + 1) = gridPast (nd (m + 1)) := by
          change gridPast (nd (min (m + 1) 44992)) = _
          rw [min_eq_left (Nat.succ_le_of_lt h1)]
        rw [e, min_eq_left (Nat.succ_le_of_lt h1)]
        exact h2
      · have e : {ω | okk ω m Y P₀} = Set.univ := by
          refine Set.eq_univ_of_forall fun ω => ?_
          rw [Set.mem_ofPred_eq, hokk]
          exact fun h2 => absurd h2 (by omega)
        rw [e, Set.inter_univ]
        obtain ⟨G', h3⟩ := (hSt (min (m + 1) 44992) (min_le_right _ _)).leg
        have := h3.meas.1
        rw [← hnd] at this
        exact this
    · have h1 : m < 44992 := by omega
      have h2 := (hNx m h1).2.2.2 Q
      have e : ℱ m = gridPast (nd m) := by
        change gridPast (nd (min m 44992)) = _
        rw [min_eq_left h1.le]
      rw [e, min_eq_left (Nat.succ_le_of_lt h1)]
      rw [← hnd] at h2
      have hXm : ∀ ω, surv u h t Fa (actCh Aw R BA ω) (okk ω) m = X m ω := fun ω => by rw [hX]
      simp only [hokm m hm, hXm]
      exact h2
  have hE := hFE _ (gridMeasure P) kt ℱ Aw Fa R BA _ okk hFH
  -- the event
  obtain ⟨G', hG'⟩ := (hSt 44992 le_rfl).leg
  obtain ⟨A', hA'⟩ : ∃ A' : Set (GridSpace (Site l) n Ωs), A' = A 44992 ∩ {ω | X 44992 ω = ∅} :=
    ⟨_, rfl⟩
  have hP : gridMeasure P A'ᶜ ≤ ENNReal.ofReal (Real.exp (-(68 * upT u))) := by
    have h1 : gridMeasure P (A 44992)ᶜ ≤ ENNReal.ofReal (Real.exp (-(73 * upT u))) +
        (44992 : ℕ) * ENNReal.ofReal (Real.exp (-(72 * upT u))) :=
      chain_events (gridMeasure P) (N := 44992) (by rw [hA0]; exact c5) hsub
        fun m hm => (hNx m hm).2.1
    have h2 : A'ᶜ ⊆ (A 44992)ᶜ ∪ {ω | ω ∈ A (min (44991 + 1) 44992) ∧
        surv u h t Fa (actCh Aw R BA ω) (okk ω) (44991 + 1) ≠ ∅} := fun ω hω => by
      by_cases h3 : ω ∈ A 44992
      · refine Or.inr ⟨h3, fun h4 => hω ?_⟩
        rw [hA']
        refine ⟨h3, ?_⟩
        rw [Set.mem_ofPred_eq, hX]
        exact h4
      · exact Or.inl h3
    refine (measure_mono h2).trans ((measure_union_le _ _).trans ((add_le_add h1 hE).trans ?_))
    rw [show ((44992 : ℕ) : ENNReal) = ENNReal.ofReal 44992 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have f1 : Real.exp (-(73 * upT u)) ≤ Real.exp (-(71 * upT u)) := Real.exp_le_exp.2 (by linarith)
    have f2 : Real.exp (-(72 * upT u)) ≤ Real.exp (-(71 * upT u)) := Real.exp_le_exp.2 (by linarith)
    have f3 : (44994 : ℝ) ≤ Real.exp (3 * upT u) := by
      have g1 := Real.add_one_le_exp (upT u / 2)
      have g2 : Real.exp (3 * upT u) = Real.exp (upT u / 2) ^ 6 := by
        rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
      rw [g2]
      calc (44994 : ℝ) ≤ 17 ^ 6 := by norm_num
        _ ≤ _ := by gcongr; linarith
    have f4 := runs_exp (a := 68) f3
    norm_num at f4
    linarith
  have hne : A'.Nonempty := by
    rw [← Set.ne_empty_iff_nonempty]
    intro h1
    rw [h1, Set.compl_empty, measure_univ] at hP
    have : Real.exp (-(68 * upT u)) < 1 :=
      (Real.exp_lt_exp.2 (by linarith)).trans_eq Real.exp_zero
    exact absurd (hP.trans_lt (ENNReal.ofReal_lt_one.2 this)) (lt_irrefl _)
  have hop : ∀ ω ∈ A', tileOp (R ω) (X 44992 ω) = Anderson2D.hopping l := fun ω hω => by
    rw [hA'] at hω
    rw [show X 44992 ω = ∅ from hω.2, tileOp, Finset.sum_empty, sub_zero]
  have hAs : A' ⊆ A 44992 := by rw [hA']; exact Set.inter_subset_left
  have hndN : runs_nd kw (fun m => kn (a m)) 44992 = kn (a 44991) := rfl
  rw [hndN] at hG'
  have hXm := (hSt 44992 le_rfl).tiles ∅
  rw [hndN] at hXm
  refine ⟨A', m₀, G', hP, ?_⟩
  exact
    { node := hG'.node
      meas := ⟨by rw [hA']; exact hG'.meas.1.inter hXm, measurable_const⟩
      base := fun _ => by
        obtain ⟨ω, hω⟩ := hne
        have := hG'.base ω
        rwa [hop ω hω] at this
      pert := fun ω hω => by have := hG'.pert ω (hAs hω); rwa [hop ω hω] at this
      root := fun ω hω => by have := hG'.root ω (hAs hω); rwa [hop ω hω] at this
      state := fun ω hω => by have := hG'.state ω (hAs hω); rwa [hop ω hω] at this
      kernel := fun ω hω => by have := hG'.kernel ω (hAs hω); rwa [hop ω hω] at this
      center := hG'.center }

/-! ### The state after the last return -/

/-- The entrance data with a high order give the entrance data with every smaller order, since the
moments are interpolated between the orders `0` and `2j`, §25.7 [sub:common-path-7]. -/
private theorem runs_order_mono {l n : ℕ} [NeZero l] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] {κ ε CG u h E T : ℝ} {c : LegLow} (hc : c.Ok) {i j : ℕ}
    (hij : i ≤ j) {Ck e : ℝ} {m₀ : ℂ} {G : CellGrid l} {g : GridNodes n} {n₀ k₀ : ℕ} (hu : 0 < u)
    {H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ} {A : Set (GridSpace (Site l) n Ωs)}
    (H : LegStart κ ε CG c j Ck e m₀ G u h E T g n₀ k₀ H0 A) :
    LegStart κ ε CG c i (|c.K 0| + max Ck 0) e m₀ G u h E T g n₀ k₀ H0 A := by
  refine { H with state := fun ω hω => ?_ }
  have h1 := H.state ω hω
  have hmass : ∀ x, 0 ≤ (nodeSt g u E n₀ (H0 ω) k₀ ω).mass x := fun x => by
    obtain ⟨a1, a2⟩ : (nodeSt g u E n₀ (H0 ω) k₀ ω).m = u ∧
        (nodeSt g u E n₀ (H0 ω) k₀ ω).β = remVar (1 / u) (gridTime g k₀) := by
      unfold nodeSt nodePt stateData'
      exact ⟨one_div_one_div u, by simp only⟩
    unfold RespData.mass RespData.h
    rw [a1, a2]
    unfold remVar
    positivity
  have c1 : Ck ≤ |c.K 0| + max Ck 0 := by linarith [abs_nonneg (c.K 0), le_max_left Ck 0]
  have c2 : 0 ≤ |c.K 0| + max Ck 0 := add_nonneg (abs_nonneg _) (le_max_right _ _)
  refine { h1 with high := ⟨?_, ?_⟩ }
  · have h2 := moment_between hmass (Nat.mul_le_mul_left 2 hij)
    have h3 := h1.moments 0 hc.orders.1
    linarith [h1.high.1, le_abs_self (c.K 0), le_max_left Ck 0]
  · refine cellWeighted_anti hmass hij c2 fun S hS I x => (h1.high.2 S hS I x).trans ?_
    refine mul_le_mul_of_nonneg_right c1 ?_
    unfold wNorm
    exact Real.rpow_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (hmass a) _)
      (Real.rpow_nonneg (norm_nonneg _) _)) _

/-- The prescribed times at the size `u`, §25.1 [sub:common-path-1]: the unit steps after
`80 log u` and the starts `θt m` of the tests, as far as they lie in `[0, T]`. -/
def runs_Tm (θ u : ℝ) : Finset ℝ := by
  classical
  exact ((Finset.range (⌈upT u⌉₊ + 1)).image (fun i : ℕ => 80 * Real.log u + i) ∪
    (Finset.range 44992).image fun m => θ * runs_times u m).filter fun s => 0 ≤ s ∧ s ≤ upT u

/-- A grid with nodes at the prescribed times carries the nodes of the chain of intervals, §25.1
[sub:common-path-1]. -/
private theorem runs_nodes {F : runs_Fix} {z : runs_Span} {e₀ d₀ εs ε ε₁ AF N0 : ℝ} {l n : ℕ}
    [NeZero l] {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] {P : ∀ k, Measure (Ωs k)}
    {u M dd h Ng x : ℝ} {g : GridNodes n} {n₀ kw : ℕ} (hθ : 0 < F.θ ∧ F.θ < 1) (hε₁ : 0 < ε₁)
    (hε : ε₁ ≤ ε) (hsep : runs_Sep F z e₀ εs u (runs_times u))
    (hmesh : annH u M ≤ 1 / 200 ∧ h ≤ 1 / 4)
    (H : CommonGrid l ε₁ d₀ AF 74 N0 (runs_Tm F.θ u) P u M dd h Ng x g n₀ kw) :
    ∃ kn a ka : ℕ → ℕ,
      runs_Grid F z e₀ d₀ εs ε AF N0 l u M dd h Ng x g n₀ kw kn a ka (runs_times u) := by
  classical
  have hu1 : 1 ≤ u := H.grid.scale.base.size
  have hT0 : 0 ≤ upT u := by linarith [runs_clock hu1]
  have hlog : 0 ≤ Real.log u := Real.log_nonneg hu1
  have h1 : ∀ m, ∃ b : ℕ, m ≤ 44991 → runs_times u m = 80 * Real.log u + b := fun m => by
    by_cases hm : m ≤ 44991
    · obtain ⟨b, hb⟩ := hsep.sched.unit m hm
      exact ⟨b, fun _ => hb⟩
    · exact ⟨0, fun h => absurd h hm⟩
  choose a ha using h1
  have h2 : ∀ i : ℕ, ∃ k, i ≤ a 44991 → k ≤ n ∧ physTime g h k = 80 * Real.log u + i := fun i => by
    by_cases hi : i ≤ a 44991
    · have e1 := (hsep.times 44991 le_rfl).2.2.2
      rw [ha 44991 le_rfl] at e1
      have e2 : (i : ℝ) ≤ a 44991 := by exact_mod_cast hi
      have e3 : i < ⌈upT u⌉₊ + 1 := by
        have : (i : ℝ) ≤ ⌈upT u⌉₊ := by linarith [Nat.le_ceil (upT u)]
        exact Nat.lt_succ_of_le (by exact_mod_cast this)
      obtain ⟨k, k1, -, k2⟩ := H.times (80 * Real.log u + i) (by
        rw [runs_Tm, Finset.mem_filter]
        exact ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 e3)),
          by positivity, by linarith⟩)
      exact ⟨k, fun _ => ⟨k1, k2⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose kn hkn using h2
  have h3 : ∀ m, ∃ k, m ≤ 44991 → physTime g h k = F.θ * runs_times u m := fun m => by
    by_cases hm : m ≤ 44991
    · obtain ⟨-, e1, -, e2⟩ := hsep.times m hm
      obtain ⟨k, -, -, k2⟩ := H.times (F.θ * runs_times u m) (by
        rw [runs_Tm, Finset.mem_filter]
        exact ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem (fun m => F.θ * runs_times u m)
          (Finset.mem_range.2 (by omega))), (mul_pos hθ.1 e1).le, by nlinarith⟩)
      exact ⟨k, fun _ => k2⟩
    · exact ⟨0, fun h => absurd h hm⟩
  choose ka hka using h3
  exact ⟨kn, a, ka, runs_grid hε₁ hε H.grid le_rfl hT0, H.edge, hmesh, hsep,
    ⟨H.seeds.1, Nat.lt_succ_iff.1 H.seeds.2.2.choose, H.seeds.2.1⟩, hkn, ha, hka⟩

/-- The state after the last return, §25.7 [sub:common-path-7]: at a node at a physical time in
`[j, j + 1]` there is an event of the past with failure at most `e^{−68T}` on which the native
operator, without any correction, has the entrance data of an interval. The low data `c, C_G` are
fixed before the high order `k`. -/
theorem returns_done (hE : EdgeListsStmt) : ∃ (c : LegLow) (CG κ d₀ : ℝ), c.Ok ∧ c.qin < 3 / 4 ∧
    652 ≤ c.Clab ∧
    (1 / 16 ≤ c.ym ∧ c.Yp ≤ 1) ∧ 0 ≤ CG ∧ 3 ≤ κ ∧ 0 < d₀ ∧ ∀ k : ℕ, ∃ Ck : ℝ, ∀ ε : ℝ, 0 < ε →
    ∃ (Tm : ℝ → Finset ℝ) (ε₁ : ℝ), 0 < ε₁ ∧ (∀ u, 1 < u → ∀ s ∈ Tm u, 0 ≤ s ∧ s ≤ upT u) ∧
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
      ∀ (l n : ℕ) [NeZero l] (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
        (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (u M dd h Ng x : ℝ)
        (g : GridNodes n) (n₀ kw : ℕ),
      CommonGrid l ε₁ d₀ AF 74 N0 (Tm u) P u M dd h Ng x g n₀ kw →
      ∃ (kj : ℕ) (F : Set (GridSpace (Site l) n Ωs)) (m₀ : ℂ) (G : CellGrid l) (e : ℝ),
        (lastT u ≤ physTime g h kj ∧ physTime g h kj ≤ lastT u + 1) ∧
        gridMeasure P Fᶜ ≤ ENNReal.ofReal (Real.exp (-(68 * upT u))) ∧
        LegStart κ ε CG c k Ck e m₀ G u h (4 - dd) (upT u) g n₀ kj
          (fun _ => Anderson2D.hopping l) F := by
  obtain ⟨c, CG, κ, d₀, h1, h2, h3, h4, h5, h6, h7, H⟩ := runs_ready hE
  refine ⟨c, CG, 2 * κ + 1, d₀, h1, h2, h3, h4, h5, by linarith, h7.1, fun k => ?_⟩
  obtain ⟨Ck, H⟩ := H (max k 120) (le_max_right _ _)
  refine ⟨|c.K 0| + max Ck 0, fun ε hε => ?_⟩
  obtain ⟨F, z, s, o, e₀, cF, εs, ε', u₀, ⟨q1, q2, q3, q4⟩, HS, hε', AF0, H⟩ := H ε hε
  obtain ⟨u₁, q5, HM⟩ := runs_mesh
  -- the constants of the forest do not depend on the grid
  obtain ⟨N₀, HR₀⟩ := H AF0 le_rfl
  have hθ := HR₀.exps
  obtain ⟨u₂, q6, HF⟩ := forest_empty F.κ F.Ca cF (by linarith [HR₀.pow.1]) HR₀.pow.2 HR₀.small.1
  obtain ⟨U, v1, v2, v3⟩ : ∃ U, u₀ ≤ U ∧ u₁ ≤ U ∧ u₂ ≤ U :=
    ⟨max u₀ (max u₁ u₂), by simp, by simp, by simp⟩
  have hU : 0 < U := by linarith
  refine ⟨runs_Tm F.θ, min ε' (1 / U), by positivity, fun u _ s hs => ?_, AF0, fun AF hAF => ?_⟩
  · rw [runs_Tm, Finset.mem_filter] at hs
    exact hs.2
  obtain ⟨N0, HR⟩ := H AF hAF
  refine ⟨N0, ?_⟩
  intro l n _ Ωs _ P _ u M dd h Ng x g n₀ kw HC
  have hε₁ : 0 < min ε' (1 / U) := by positivity
  have hu := runs_ge hε₁ (min_le_right _ _) HC.grid.scale.large
  have hu0 : 0 < u := by linarith
  have hsep := HS u (v1.trans hu)
  have hmesh := HM u M dd h (v2.trans hu) HC.edge.1 (HC.edge.2.trans h7.2)
  obtain ⟨kn, a, ka, HG⟩ := runs_nodes hθ hε₁ (min_le_left _ _) hsep hmesh HC
  obtain ⟨A, m₀, G, w1, w2⟩ := runs_run HR HG HC.seeds.2
    fun Ω mΩ μ _ k _ ℱ A Fa R BA Good ok h0 =>
      HF Ω μ l k ℱ u h 44991 (runs_times u) A Fa R BA Good ok (v3.trans hu)
        HC.grid.scale.base.mesh.1 h0
  refine ⟨kn (a 44991), A, m₀, G, e₀ + (44992 : ℕ) * u ^ (-(1 / 40) : ℝ), ?_, w1, ?_⟩
  · rw [(runs_end HG hθ.2 le_rfl).2]
    exact hsep.sched.last
  · rw [q2, q1] at w2
    exact runs_order_mono h1 (le_max_left _ _) hu0
      (runs_leg_mono q4 (by linarith [runs_clock HC.grid.scale.base.size]) w2)

/-! ### The entrance at `i` -/

/-- The bound (24.2) [eq:G60] at `i` from the last return: with any number `r` in the unit window
after `j` as start, the logarithm of the entries is at most `ε₀i`, and the empirical error is at
most `ε₀`, §25.7 [sub:common-path-7]. -/
private theorem runs_cap (C CG Cb CD ε₀ : ℝ) (hC : 0 < C) (hCG : 0 ≤ CG) (hCb : 0 < Cb)
    (hCD : 0 < CD) (hε₀ : 0 < ε₀) : ∃ u₀ : ℝ, 1 < u₀ ∧ ∀ u : ℝ, u₀ ≤ u → ∀ r : ℝ, lastT u ≤ r →
      r ≤ lastT u + 1 → r ≤ markT u ∧
      C * (1 + CG * (1 + r) + Cb * Real.log u) + CD * legDev u (upT u) (markT u - r) ≤
        ε₀ * markT u ∧ CD * Real.sqrt (upT u / u) ≤ ε₀ / 2 := by
  obtain ⟨C0, hC0⟩ : ∃ C0, C0 = 2 * (C * (1 + CG + Cb) + CD) := ⟨_, rfl⟩
  have hC00 : 0 ≤ C0 := by rw [hC0]; positivity
  obtain ⟨u₁, g1, H1⟩ := legCap_small C0 ε₀ hC00 hε₀
  obtain ⟨u₂, H2⟩ := sched_exists
  obtain ⟨η, hη, e1, e2⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 4 ∧ η ≤ (ε₀ / (2 * CD)) ^ 2 :=
    ⟨min (1 / 4) ((ε₀ / (2 * CD)) ^ 2), by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨u₃, -, H3⟩ := sched_small η hη
  refine ⟨max u₁ (max u₂ u₃), lt_of_lt_of_le g1 (le_max_left _ _), fun u hu r hr1 hr2 => ?_⟩
  obtain ⟨a1, a2⟩ := max_le_iff.1 hu
  obtain ⟨a2, a3⟩ := max_le_iff.1 a2
  obtain ⟨t, ht⟩ := H2 u a2
  obtain ⟨q1, -, -, q4, q5, -, q7⟩ := H3 u a3 _ t ht
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have hT := runs_clock hu1
  obtain ⟨t1, t2⟩ := ht.last
  have hlt : 0 ≤ lastT u := by unfold lastT; positivity
  have ht0 : 0 ≤ t 44991 := hlt.trans t1
  have hi0 : 0 ≤ markT u := div_nonneg (by linarith) (by linarith)
  have hr0 : 0 ≤ r := hlt.trans hr1
  have b1 : r ≤ t 44991 + 1 := by linarith
  have b2 : t 44991 ≤ r + 1 := by linarith
  have b3 := q4 44991 le_rfl
  have b4 : η * t 44991 ≤ 1 / 4 * t 44991 := by gcongr
  have b5 : η * markT u ≤ 1 / 4 * markT u := by gcongr
  have hri : r ≤ markT u := by linarith
  refine ⟨hri, ?_, ?_⟩
  · have h1 := H1 u a1 _ t ht (t 44991) (markT u) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    refine le_trans ?_ h1
    obtain ⟨s, hs⟩ : ∃ s, s = markT u - t 44991 := ⟨_, rfl⟩
    have hs0 : 0 ≤ s := by rw [hs]; linarith
    have h2 : legDev u (upT u) (markT u - r) ≤ 2 * legDev u (upT u) s := by
      unfold legDev
      have h3 : 1 + (markT u - r) ≤ 2 * (1 + s) := by rw [hs]; linarith
      have h4 : Real.sqrt ((1 + (markT u - r)) * upT u / u) ≤
          2 * Real.sqrt ((1 + s) * upT u / u) := by
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        rw [mul_pow, Real.sq_sqrt (by positivity), ← mul_div_assoc]
        refine div_le_div_of_nonneg_right ?_ hu0.le
        nlinarith [mul_le_mul_of_nonneg_right h3 (show 0 ≤ upT u by linarith),
          mul_nonneg (show 0 ≤ 1 + s by linarith) (show 0 ≤ upT u by linarith)]
      have h5 : (1 + (markT u - r)) / Real.sqrt u ≤ 2 * ((1 + s) / Real.sqrt u) := by
        rw [← mul_div_assoc]; gcongr
      linarith
    have h3 : 0 ≤ legDev u (upT u) s := by
      unfold legDev; positivity
    rw [← hs, hC0]
    have h4 : 0 ≤ Real.log u := by linarith
    have k1 : 1 + CG * (1 + r) + Cb * Real.log u ≤
        (1 + CG + Cb) * (2 * (1 + t 44991 + Real.log u)) := by
      nlinarith [mul_nonneg hCG ht0, mul_nonneg hCG h4, mul_nonneg hCb.le ht0,
        mul_nonneg hCb.le h4, mul_nonneg hCG (sub_nonneg.2 b1)]
    calc C * (1 + CG * (1 + r) + Cb * Real.log u) + CD * legDev u (upT u) (markT u - r)
        ≤ C * ((1 + CG + Cb) * (2 * (1 + t 44991 + Real.log u))) +
          CD * (2 * legDev u (upT u) s) := by gcongr
      _ ≤ _ := by
          have m1 : 0 ≤ C * (1 + CG + Cb) * legDev u (upT u) s := by positivity
          have m2 : 0 ≤ CD * (1 + t 44991 + Real.log u) := by positivity
          nlinarith
  · have h1 : upT u / u ≤ (ε₀ / (2 * CD)) ^ 2 := by
      rw [div_le_iff₀ hu0]
      exact q7.trans (mul_le_mul_of_nonneg_right e2 hu0.le)
    have h2 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_sq (by positivity)] at h2
    calc CD * Real.sqrt (upT u / u) ≤ CD * (ε₀ / (2 * CD)) := by gcongr
      _ = _ := by field_simp

set_option maxHeartbeats 1000000 in
-- the last interval is applied at one grid
/-- The event `F_i` of Proposition 22 [pr:common]: it belongs to the past of the node `i`, fails
with probability at most `e^{−66T}`, and on it the native root at `i` has (A) [eq:gap] with
`q = 3/4`, (B) [eq:regular] with an order at least `k`, and `log(2 + |G| + 1/y) ≤ ε₀i`. The low
constants `O, ρ₀, low` do not depend on `k`. -/
theorem native_entrance (hE : EdgeListsStmt) : ∃ (O : LegOut) (ρ₀ d₀ : ℝ) (low : Finset ℕ),
    O.Holds ∧ (0 < ρ₀ ∧ ρ₀ ≤ 1 / 32) ∧ 0 < d₀ ∧
    (0 ∈ low ∧ 60 ∈ low ∧ ∀ j ∈ low, j = 0 ∨ 60 ≤ j) ∧ ∀ k : ℕ, ∃ (ki : ℕ) (Ch : ℝ), k ≤ ki ∧
    ∀ ε₀ : ℝ, 0 < ε₀ → ∃ (Tm : ℝ → Finset ℝ) (ε₁ : ℝ), 0 < ε₁ ∧
    (∀ u, 1 < u → ∀ s ∈ Tm u, 0 ≤ s ∧ s ≤ upT u) ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
      ∀ (l n : ℕ) [NeZero l] (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
        (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (u M dd h Ng x : ℝ)
        (g : GridNodes n) (n₀ kw im : ℕ),
      CommonGrid l ε₁ d₀ AF 74 N0 (Tm u) P u M dd h Ng x g n₀ kw → im ≤ n →
      physTime g h im = markT u →
      ∃ (F : Set (GridSpace (Site l) n Ωs)) (m₀ : ℂ) (e : ℝ), MeasurableSet[gridPast im] F ∧
        gridMeasure P Fᶜ ≤ ENNReal.ofReal (Real.exp (-(66 * upT u))) ∧ 0 ≤ e ∧ e ≤ ε₀ ∧
        (1 / 16 ≤ m₀.im ∧ m₀.im ≤ 1) ∧ ∀ ω ∈ F,
          nodePt g u n₀ im ω ∈ rootDomain' (Anderson2D.hopping l) (4 - dd) (1 / u) ∧
          LocalGood h (u ^ (3 : ℝ)) 0 (u ^ (3 : ℝ)) (nativeX g (1 / u) n₀ im ω) ∧
          StateGood ⟨O, 3 / 4, ρ₀, low, ki, Ch⟩ m₀ e (ε₀ * markT u)
            (nodeSt g u (4 - dd) n₀ (Anderson2D.hopping l) im ω) := by
  obtain ⟨c, CG, κ, d₀, h1, h2, h3, h4, h5, h6, h7, H⟩ := returns_done hE
  obtain ⟨O, hO, HL⟩ := leg_run 3 le_rfl c h1 h3 (3 / 4) ⟨h2, by norm_num⟩
  obtain ⟨Clow, -, HL⟩ := HL CG 29 h5 h1.orders.2.1
  refine ⟨O, c.ρ₀, d₀, c.low, hO, h1.side, h7, h1.orders, fun k => ?_⟩
  obtain ⟨ki, hki, -, -, Cκ, -, HL⟩ := HL 29 k le_rfl
  obtain ⟨Ck, H⟩ := H ki
  obtain ⟨Ch, Cb, C, hCb, -, -, -, HL⟩ := HL Ck
  refine ⟨ki, Ch, hki, fun ε₀ hε₀ => ?_⟩
  obtain ⟨CD, ε₂, hCD, hε₂, A₂, HL⟩ := HL 73 0 (by norm_num)
  obtain ⟨Tm, ε₁, hε₁, hTm, A₁, H⟩ := H (min ε₂ (ε₀ / 2)) (by positivity)
  obtain ⟨u₀, hu₀, HC⟩ := runs_cap O.C CG Cb CD ε₀ hO.entry h5 hCb hCD hε₀
  obtain ⟨ε', hε', x1, x2, x3, x4⟩ : ∃ ε' : ℝ, 0 < ε' ∧ ε' ≤ ε₁ ∧ ε' ≤ ε₂ ∧ ε' ≤ 1 / u₀ ∧
      ε' ≤ 1 / (1 / ε₂) := by
    refine ⟨min (min ε₁ ε₂) (min (1 / u₀) (1 / (1 / ε₂))), by positivity, ?_, ?_, ?_, ?_⟩ <;> simp
  refine ⟨Tm, ε', hε', hTm, max A₁ A₂, fun AF hAF => ?_⟩
  obtain ⟨y1, y2⟩ := max_le_iff.1 hAF
  obtain ⟨N₁, H⟩ := H AF y1
  obtain ⟨N₂, HL⟩ := HL AF y2
  refine ⟨max N₁ N₂, ?_⟩
  intro l n _ Ωs _ P _ u M dd h Ng x g n₀ kw im HG him hi
  have hsc := HG.grid.scale
  have hu1 : 1 ≤ u := hsc.base.size
  have hu0 : 0 < u := by linarith
  have hT32 := runs_clock hu1
  have hT0 : 0 ≤ upT u := by linarith
  obtain ⟨kj, F, m₀, G, e, ⟨r1, r2⟩, r3, r4⟩ := H l n Ωs P u M dd h Ng x g n₀ kw
    ⟨runs_grid hε' x1 HG.grid (le_max_left _ _) hT0, HG.edge, HG.times, HG.seeds⟩
  obtain ⟨c1, c2, c3⟩ := HC u (runs_ge hε' x3 hsc.large) (physTime g h kj) r1 r2
  have hji : kj ≤ im := runs_le g r4.node.2.1 (hi ▸ c1)
  obtain ⟨e1, e2, e3⟩ := r4.center
  have e4 := e3.trans (min_le_right _ _)
  have hs0 : 0 ≤ CD * Real.sqrt (upT u / u) := by positivity
  -- the native operator is a perturbation of the hopping for every power
  have hS : LegStart 3 ε₂ CG c ki Ck e m₀ G u h (4 - dd) (upT u) g n₀ kj
      (fun _ => Anderson2D.hopping l) F :=
    { r4 with
      node := ⟨r4.node.1, r4.node.2.1, r4.node.2.2.1, r4.node.2.2.2.trans
        (mul_le_mul_of_nonneg_right (min_le_left _ _) hT0)⟩
      pert := fun ω hω => by
        have h8 := r4.pert ω hω
        simp only [sub_self] at h8 ⊢
        exact ⟨h8.real, h8.total, h8.rows, fun x y _ => Matrix.zero_apply x y, h8.point, h8.apart⟩
      center := ⟨e1, e2, e3.trans (min_le_left _ _)⟩ }
  have hB := HL l n Ωs P u h (4 - dd) (upT u) Ng x e m₀ G g n₀ kj im (fun _ => Anderson2D.hopping l)
    F 0 0 (fun _ _ => 0) (by
      rw [show (73 : ℝ) + 1 = 74 by norm_num]
      exact runs_grid hε' x2 HG.grid (le_max_right _ _) hT0) hji him hS
    (by simp) (by
      have h8 := runs_ge hε' x4 hsc.large
      rw [div_le_iff₀ hε₂] at h8
      rw [Nat.cast_zero, zero_add]
      linarith) (fun v => measurable_const)
  dsimp only at hB
  obtain ⟨F', hF'⟩ : ∃ F' : Set (GridSpace (Site l) n Ωs), F' =
      {ω | nodePt g u n₀ im ω ∈ rootDomain' (Anderson2D.hopping l) (4 - dd) (1 / u) ∧
        StateGood ⟨O, 3 / 4, c.ρ₀, c.low, ki, Ch⟩ m₀ (e + CD * Real.sqrt (upT u / u))
          (ε₀ * markT u) (nodeSt g u (4 - dd) n₀ (Anderson2D.hopping l) im ω)} ∩
      {ω | LocalGood h (u ^ (3 : ℝ)) 0 (u ^ (3 : ℝ)) (nativeX g (1 / u) n₀ im ω)} := ⟨_, rfl⟩
  refine ⟨F', m₀, e + CD * Real.sqrt (upT u / u), ?_, ?_, by linarith, by linarith,
    ⟨h4.1.trans e1.1, e1.2.trans h4.2⟩, fun ω hω => ?_⟩
  · rw [hF']
    exact (stateGood_meas g hu0 (4 - dd) _ _ _ m₀ (r4.node.1.trans hji) hji measurable_const
      fun _ => Probe.realSym_hopping).inter (natEvent_node g (1 / u) h _ 0 _ (r4.node.1.trans hji))
  · refine (measure_mono (t := Fᶜ ∪ _) fun ω hω => ?_).trans
      ((measure_union_le _ _).trans ((add_le_add r3 hB).trans ?_))
    · by_cases h8 : ω ∈ F
      · refine Or.inr ⟨h8, im, hji, le_rfl, fun h9 => hω ?_⟩
        obtain ⟨⟨f1, f2, f3, -⟩, -⟩ := h9
        rw [hF']
        rw [hi] at f2
        exact ⟨⟨f1, { f2 with cap := fun x z => (f2.cap x z).trans c2 }⟩, f3⟩
      · exact Or.inl h8
    · rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      have f1 : Real.exp (-(73 * upT u)) ≤ Real.exp (-(68 * upT u)) :=
        Real.exp_le_exp.2 (by linarith)
      have f2 := runs_exp (w := 2) (a := 66) (b := 2) (T := upT u)
        (by linarith [Real.add_one_le_exp (2 * upT u)])
      norm_num at f2
      linarith
  · rw [hF'] at hω
    exact ⟨hω.1.1, hω.2, hω.1.2⟩

end AndersonEdge
