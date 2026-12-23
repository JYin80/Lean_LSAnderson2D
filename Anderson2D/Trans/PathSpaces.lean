module

public import Anderson2D.Trans.Host
public import Anderson2D.Trans.LowOrder

/-!
# Ranks and local costs of the tested parts

The rank (34.3) [trn:rank] of a tested part and the unmarked cost near a path, §34.2–§34.3.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif
open Anderson2D.Lists Anderson2D.Sharp Anderson2D.TwoGauss Anderson2D.Forest
open Anderson2D.Probe Anderson2D.Resp Anderson2D.Growth Anderson2D.RLists Anderson2D.Free
open Anderson2D.Native Anderson2D.Inner Anderson2D.PathWarm Anderson2D.Stage
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Anderson2D.Trans

/-! ### The rank of an unmarked set -/

/-- The rank of a sum of two matrices is at most the sum of their ranks. -/
private theorem pathSpaces_rank_add_le {ι : Type*} [Finite ι] (A B : Matrix ι ι ℂ) :
    (A + B).rank ≤ A.rank + B.rank := by
  cases nonempty_fintype ι
  rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin,
    ← Matrix.finrank_range_mulVecLin]
  refine (Submodule.finrank_mono ?_).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
  rintro _ ⟨v, rfl⟩
  rw [Matrix.mulVecLin_add, LinearMap.add_apply]
  exact Submodule.add_mem_sup (LinearMap.mem_range_self _ v) (LinearMap.mem_range_self _ v)

/-- An unmarked set of weight at most `U ≤ b`, under the second price of (28.6) [low:M:6]:
`rank D_P ≤ aU` and `D_P = Δ_P`. -/
private theorem pathSpaces_rank {L N₁ N₂ : ℕ} [NeZero L] (r : Resid L N₁ N₂)
    (C P : Finset (TileIndex N₁ N₂)) {a b U : ℝ} (ha : 0 ≤ a) (hP : ∀ A ∈ P, A ∉ C)
    (hB : ∀ A, 0 ≤ r.B A) (hdg : ∀ A ∉ C, r.dg A = 0)
    (hprice : ∀ A ∉ C, r.B A ≤ b → ((r.lr A).rank : ℝ) ≤ a * r.B A)
    (hwt : ∑ A ∈ P, r.B A ≤ U) (hUb : U ≤ b) :
    ((r.D P).rank : ℝ) ≤ a * U ∧ r.D P = r.Δ P := by
  constructor
  · have hsum : ∀ s : Finset (TileIndex N₁ N₂),
        (∑ A ∈ s, r.lr A).rank ≤ ∑ A ∈ s, (r.lr A).rank := fun s => by
      induction s using Finset.induction_on with
      | empty => rw [Finset.sum_empty, Matrix.rank_zero, Finset.sum_empty]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact (pathSpaces_rank_add_le _ _).trans (Nat.add_le_add_left ih _)
    have h1 : (r.D P).rank ≤ ∑ A ∈ P, (r.lr A).rank := hsum P
    have h2 : ∀ A ∈ P, ((r.lr A).rank : ℝ) ≤ a * r.B A := fun A hA =>
      hprice A (hP A hA) ((Finset.single_le_sum (fun A _ => hB A) hA).trans (hwt.trans hUb))
    calc ((r.D P).rank : ℝ) ≤ ∑ A ∈ P, ((r.lr A).rank : ℝ) := by exact_mod_cast h1
      _ ≤ ∑ A ∈ P, a * r.B A := Finset.sum_le_sum h2
      _ = a * ∑ A ∈ P, r.B A := (Finset.mul_sum _ _ _).symm
      _ ≤ a * U := mul_le_mul_of_nonneg_left hwt ha
  · refine Finset.sum_congr rfl fun A hA => ?_
    rw [hdg A (hP A hA)]
    simp [rdiag]

/-! ### The cost near a component -/

/-- The unmarked cost of the supertiles at grid distance at most one from sites within `R < S` of
the cells of a component `P`, on supertiles of scale `S`, is at most the unmarked weight of `P`:
such a supertile of positive cost is within grid distance two of `P`, hence outstanding and joined
to `P` by the first graph. -/
private theorem pathSpaces_local {L N₁ N₂ : ℕ} [NeZero L] [NeZero N₁] [NeZero N₂]
    (D : GraphData (TileIndex N₁ N₂)) (fail : ℕ → Finset (TileIndex N₁ N₂) → Prop)
    (r : Resid L N₁ N₂) (tile : Site L → TileIndex N₁ N₂) {S R : ℝ} (hRS : R < S)
    (hB : ∀ A, 0 ≤ D.B A) (hcells : ∀ A, ∀ x ∈ r.cells A, tile x = A)
    (htiles : ∀ x z, ((indexDist (tile x) (tile z) : ℝ) - 1) * S ≤ torusDist x z)
    (hfirst : ∀ A A', A ≠ A' → indexDist A A' ≤ 5 → (D.act 1).Adj A A')
    (hmono : ∀ j, 1 ≤ j → D.act j ≤ D.act (j + 1)) {j : ℕ} (hj : 1 ≤ j) (hjt : j ≤ D.Jt + 1)
    {P : Finset (TileIndex N₁ N₂)} (hP : P ∈ comps (D.act j) (D.out fail (j - 1)))
    {kk : ℕ} (p : Fin kk → Site L) (hp : ∀ i, ∃ z ∈ r.supp P, (torusDist (p i) z : ℝ) ≤ R) :
    ∑ A ∈ Finset.univ.filter (fun A => A ∉ D.marked ∧ ∃ i, indexDist (tile (p i)) A ≤ 1), D.B A ≤
      ∑ A ∈ P with A ∉ D.marked, D.B A := by
  rw [← Finset.sum_filter_ne_zero]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun A hA => ?_) (fun A _ _ => hB A)
  obtain ⟨hA, hne⟩ := Finset.mem_filter.1 hA
  obtain ⟨-, hAm, i, hi⟩ := Finset.mem_filter.1 hA
  refine Finset.mem_filter.2 ⟨?_, hAm⟩
  obtain ⟨z, hz, hzd⟩ := hp i
  obtain ⟨A₀, hA₀, hzA⟩ := Finset.mem_biUnion.1 hz
  have h1 : indexDist (tile (p i)) A₀ ≤ 1 := by
    by_contra hcon
    have h2 : (2 : ℝ) ≤ indexDist (tile (p i)) A₀ := by exact_mod_cast not_le.1 hcon
    have h3 := htiles (p i) z
    rw [hcells A₀ z hzA] at h3
    have h4 : 0 ≤ S := by linarith [(Nat.cast_nonneg (torusDist (p i) z) : (0 : ℝ) ≤ _)]
    have h5 := mul_le_mul_of_nonneg_right
      (show (1 : ℝ) ≤ (indexDist (tile (p i)) A₀ : ℝ) - 1 by linarith) h4
    linarith
  have h5 : indexDist A₀ A ≤ 5 := by
    have htri : ∀ (n : ℕ) [NeZero n] (a b c : ZMod n),
        cyclicDist a c ≤ cyclicDist a b + cyclicDist b c := by
      intro n _ a b c
      have h : ∀ x y : ZMod n, cyclicDist x y = (x - y).valMinAbs.natAbs := fun x y => by
        rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub x y, ZMod.neg_val]
        split_ifs with h
        · simp [h]
        · rfl
      have h' := ZMod.natAbs_valMinAbs_add_le (a - b) (b - c)
      rw [sub_add_sub_cancel] at h'
      rw [h, h, h]
      exact h'.trans (Int.natAbs_add_le _ _)
    have hcomm : ∀ (n : ℕ) (a b : ZMod n), cyclicDist a b = cyclicDist b a := fun n a b =>
      min_comm _ _
    have h6 : indexDist A₀ A ≤ indexDist (tile (p i)) A₀ + indexDist (tile (p i)) A := by
      have e1 := htri N₁ A₀.1 (tile (p i)).1 A.1
      have e2 := htri N₂ A₀.2 (tile (p i)).2 A.2
      rw [hcomm N₁ A₀.1 (tile (p i)).1] at e1
      rw [hcomm N₂ A₀.2 (tile (p i)).2] at e2
      simp only [indexDist]
      omega
    omega
  by_cases h : A₀ = A
  · exact h ▸ hA₀
  have hA₀O := graphs_subset hP hA₀
  have hadj : (D.act 1).Adj A₀ A := hfirst A₀ A h h5
  have hAO : A ∈ D.out fail (j - 1) :=
    (inner_graphs D hmono fail).2.2 (j - 1) (by omega) A₀ hA₀O A
      (lt_of_le_of_ne (hB A) (Ne.symm hne)) hadj
  rw [← graphs_eq_compOf hP hA₀,
    ← graphs_compOf_adj hA₀O hAO (D.graphs_act_mono hmono le_rfl hj hadj)]
  exact graphs_self_mem _ hAO

/-! ### The rows in the order -/

/-- In the order of the constants: `R_* ≥ 4`, `H ≥ 2`, `k_1 ≥ 1`, `12Λ² ≤ M`, and `U_h` is below
the ceiling `(M/2)D^{−.0105}` of the second price of (28.6) [low:M:6] at every ordinary level. -/
private theorem pathSpaces_order : InOrder fun pr _ M =>
    4 ≤ pr.Rs ∧ 1 < M ∧ 2 ≤ lvJ pr M ∧ 1 ≤ pathLen (cPath pr) pr.C₁ pr.Rs M 1 ∧
      12 * Real.log M ^ 2 ≤ M ∧
      ∀ j ≤ lvJ pr M, lvU pr M j ≤ M / 2 * dPow M (-(105 / 10000)) := by
  refine Eventually.of_forall fun k => Eventually.of_forall fun H₁ => ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  refine Eventually.of_forall fun α => Eventually.of_forall fun H₂ =>
    Eventually.of_forall fun Hs => ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with C₁ hC₁
  refine Eventually.of_forall fun D₁ => ?_
  filter_upwards [eventually_ge_atTop (4 : ℝ)] with Rs hR
  refine Eventually.of_forall fun c₂ => Eventually.of_forall fun c₃ =>
    Eventually.of_forall fun H₃ => fun e _ => Eventually.of_forall fun cv =>
    Eventually.of_forall fun AF => Eventually.of_forall fun N0 => ?_
  have hcp : 0 < τ / 800 := div_pos hτ (by norm_num)
  have hrpow := (tendsto_rpow_atTop (show (0 : ℝ) < 2938 / 100000 / 10000 by norm_num))
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    path_schedule_eventually hcp hC₁ (show 1 < Rs by linarith) one_pos,
    (Real.isLittleO_pow_log_id_atTop (n := 2)).bound (show (0 : ℝ) < 1 / 12 by norm_num),
    hrpow.eventually_ge_atTop (2 * (τ / 800) * Rs)] with M hM hsch hlog hpow
  obtain ⟨hH, hk, -, hJ, -⟩ := hsch
  have hM0 : 0 < M := by linarith
  have hΛ : 0 < Real.log M := Real.log_pos hM
  refine ⟨hR, hM, hH, hk, ?_, fun j hj => ?_⟩
  · rw [Real.norm_of_nonneg (sq_nonneg _), id, Real.norm_of_nonneg hM0.le] at hlog
    linarith
  have hD : 0 < Transmission.transD M := Real.rpow_pos_of_pos hM0 _
  have hd : ∀ x, 0 < dPow M x := fun x => Real.rpow_pos_of_pos hD x
  have hadd : ∀ x y, dPow M x * dPow M y = dPow M (x + y) := fun x y =>
    (Real.rpow_add hD x y).symm
  have hR0 : 0 ≤ Rs := by linarith
  -- `T_H < R_* M D^{−.04}`, from the upper bound of the last return time
  have hTH : levelTime C₁ Rs M (pathH C₁ Rs M) ≤ Rs * M * dPow M (-(4 / 100)) := by
    have hJ' : pathJ C₁ Rs M = levelTime C₁ Rs M (pathH C₁ Rs M) * dPow M (3 / 100) := by
      unfold pathJ roundTime
      congr 2
      norm_num
    have h1 : Rs * M * dPow M (-(1 / 100)) =
        Rs * M * dPow M (-(4 / 100)) * dPow M (3 / 100) := by
      rw [mul_assoc (Rs * M), hadd]
      norm_num
    rw [hJ', h1] at hJ
    exact (lt_of_mul_lt_mul_right hJ (hd _).le).le
  have hT : levelTime C₁ Rs M j ≤ levelTime C₁ Rs M (pathH C₁ Rs M) := by
    unfold levelTime
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (Nat.sub_le_sub_right hj 1))
      (mul_nonneg hC₁.le hΛ.le)
  have hk' : (pathLen (τ / 800) C₁ Rs M j : ℝ) ≤ τ / 800 * (Rs * M * dPow M (-(4 / 100))) := by
    refine le_trans (Nat.floor_le (mul_nonneg hcp.le ?_))
      (mul_le_mul_of_nonneg_left (hT.trans hTH) hcp.le)
    unfold levelTime
    exact mul_nonneg (mul_nonneg hC₁.le hΛ.le) (pow_nonneg hR0 _)
  have h2 : 2 * (τ / 800) * Rs ≤ dPow M (2938 / 100000) := by
    refine hpow.trans_eq ?_
    unfold dPow Transmission.transD
    rw [← Real.rpow_mul hM0.le]
    congr 1
    ring
  have h3 : dPow M (12 / 100000) * dPow M (-(4 / 100)) * dPow M (2938 / 100000) =
      dPow M (-(105 / 10000)) := by
    rw [hadd, hadd]
    norm_num
  unfold lvU
  rw [ite_eq_left hj]
  change dPow M (12 / 100000) * (pathLen (τ / 800) C₁ Rs M j : ℝ) ≤ _
  refine (mul_le_mul_of_nonneg_left hk' (hd _).le).trans ?_
  have h4 := mul_le_mul_of_nonneg_left h2
    (mul_nonneg (mul_nonneg hM0.le (hd (12 / 100000)).le) (hd (-(4 / 100))).le)
  rw [← h3]
  linarith

/-! ### Ranks and local costs -/

/-- The ranks and the local costs in the order of the constants, for every evolution at any low
data. -/
private theorem pathSpaces_all (lo : TrnLow) (hlo : lo.OK) : InOrder fun pr e M =>
    ∀ (lo' : TrnLow) (h : TrnHost), h.OK lo' pr e M →
    ∀ ω ∈ h.warm, ∀ j, 1 ≤ j → j ≤ lvJ pr M + 500 →
    ∀ P, h.Tst pr M ω j P →
      (j ≤ lvJ pr M → (((h.rs ω).D P).rank : ℝ) ≤ pathRank (cPath pr) pr.C₁ pr.Rs M j ∧
        (h.rs ω).D P = (h.rs ω).Δ P ∧
        pathRank (cPath pr) pr.C₁ pr.Rs M j ≤
          dPow M (-(6 / 100000)) * pathLen (cPath pr) pr.C₁ pr.Rs M j) ∧
      ∀ (kk : ℕ) (p : Fin kk → Site h.L), (∀ i, p i ∈ h.nb M ω P) →
        h.pathCost pr M ω p ≤ ∑ A ∈ P with A ∉ (h.gdT pr M ω).marked, (h.rs ω).B A := by
  refine ((trn_order lo hlo).and pathSpaces_order).mono
    fun pr e M hpr lo' h ok ω hω j hj hjt P hP => ?_
  obtain ⟨⟨⟨-, -, -, -, -, -, -, -, hC₁, -, -, -, -, -, hΛ1⟩, -⟩, hR, hM, hH, -, hsq, hU⟩ := hpr
  have hM0 : 0 < M := by linarith
  have hC : 833 ≤ pr.C₁ := by linarith
  have hΛ : 0 ≤ Real.log M := by linarith
  have hD1 : 1 ≤ Transmission.transD M := Real.one_le_rpow hM.le (by norm_num)
  have hres := ok.resid ω hω
  have hB : ∀ A, 0 ≤ (h.rs ω).B A := ok.cost.1 ω
  -- the supertiles
  set S : ℝ := M ^ (30 * pr.C₁) * Real.log M ^ 2 with hS
  have hpow : 0 < M ^ (30 * pr.C₁) := Real.rpow_pos_of_pos hM0 _
  have hS0 : 0 ≤ S := mul_nonneg hpow.le (sq_nonneg _)
  have hMS : M ^ 2 < S := by
    refine lt_of_lt_of_le ?_ (le_mul_of_one_le_right hpow.le (one_le_pow₀ hΛ1))
    rw [← Real.rpow_natCast]
    exact Real.rpow_lt_rpow_of_exponent_lt hM (by push_cast; linarith)
  -- the times increase with the level
  have hlev : ∀ i i' : ℕ, i ≤ i' → levelTime pr.C₁ pr.Rs M i ≤ levelTime pr.C₁ pr.Rs M i' := by
    intro i i' hi
    unfold levelTime
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (Nat.sub_le_sub_right hi 1))
      (mul_nonneg (by linarith) hΛ)
  have hlev0 : ∀ i, 0 ≤ levelTime pr.C₁ pr.Rs M i := fun i => by
    unfold levelTime
    exact mul_nonneg (mul_nonneg (by linarith) hΛ) (pow_nonneg (by linarith) _)
  have hround : ∀ s s' : ℕ, s ≤ s' → roundTime pr.C₁ pr.Rs M s ≤ roundTime pr.C₁ pr.Rs M s' := by
    intro s s' hs
    unfold roundTime dPow
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hD1 ?_) (hlev0 _)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hs) (by norm_num)
  have hstart : ∀ s : ℕ, levelTime pr.C₁ pr.Rs M (lvJ pr M) ≤ roundTime pr.C₁ pr.Rs M s :=
    fun s => by
      unfold roundTime dPow
      exact le_mul_of_one_le_right (hlev0 _) (Real.one_le_rpow hD1 (by positivity))
  have hlvT : ∀ i, lvT pr M i ≤ lvT pr M (i + 1) := by
    intro i
    unfold lvT
    split_ifs with h1 h2 h2
    · exact hlev _ _ (Nat.le_succ i)
    · exact (hlev _ _ h1).trans (hstart _)
    · omega
    · exact hround _ _ (by omega)
  -- the two graphs increase from level one on
  have hnear : ∀ (s t : ℝ) A A', s ≤ t → h.Near s A A' → h.Near t A A' :=
    fun s t A A' hst ⟨x, z, hx, hz, hd⟩ => ⟨x, z, hx, hz, hd.trans hst⟩
  have hbase : ∀ A A' : TileIndex h.N₁ h.N₂, indexDist A A' ≤ 5 →
      h.Near (Real.exp (10 * lvT pr M 2)) A A' := by
    intro A A' h5
    obtain ⟨x, hx⟩ := ok.onto A
    obtain ⟨z, hz⟩ := ok.onto A'
    refine ⟨x, z, hx, hz, (ok.tiles A A' x z hx hz).2.trans ?_⟩
    have h6 : (indexDist A A' : ℝ) ≤ 5 := by exact_mod_cast h5
    have h7 : 2 * ((indexDist A A' : ℝ) + 1) * S ≤ 12 * S :=
      mul_le_mul_of_nonneg_right (by linarith) hS0
    have h8 : 10 * pr.C₁ * 4 ≤ 10 * pr.C₁ * pr.Rs := mul_le_mul_of_nonneg_left hR (by linarith)
    have h9 : 12 * Real.log M ^ 2 ≤ M ^ (10 * pr.C₁) := by
      refine hsq.trans ?_
      conv_lhs => rw [← Real.rpow_one M]
      exact Real.rpow_le_rpow_of_exponent_le hM.le (by linarith)
    have h10 : Real.exp (10 * lvT pr M 2) = M ^ (10 * pr.C₁ * pr.Rs) := by
      rw [Real.rpow_def_of_pos hM0, lvT, ite_eq_left hH]
      unfold levelTime
      congr 1
      ring
    refine h7.trans ?_
    rw [h10]
    calc 12 * S = M ^ (30 * pr.C₁) * (12 * Real.log M ^ 2) := by rw [hS]; ring
      _ ≤ M ^ (30 * pr.C₁) * M ^ (10 * pr.C₁) := mul_le_mul_of_nonneg_left h9 hpow.le
      _ = M ^ (40 * pr.C₁) := by rw [← Real.rpow_add hM0]; ring_nf
      _ ≤ M ^ (10 * pr.C₁ * pr.Rs) := Real.rpow_le_rpow_of_exponent_le hM.le (by linarith)
  have hexp : ∀ a b : ℝ, a ≤ b → Real.exp a ≤ Real.exp b := fun _ _ => Real.exp_le_exp.2
  have hGa : ∀ i, 1 ≤ i → h.Ga i ≤ h.Ga (i + 1) := by
    intro i hi A A' hA
    rcases hi.eq_or_lt with rfl | hi
    · obtain ⟨hne, h5⟩ := (ok.first A A').2.1 hA
      exact (ok.edges.2.2 2 le_rfl A A').2 ⟨hne, hbase A A' h5⟩
    · obtain ⟨hne, hn⟩ := (ok.edges.2.2 i hi A A').1 hA
      exact (ok.edges.2.2 (i + 1) (by omega) A A').2
        ⟨hne, hnear _ _ _ _ (hexp _ _ (by linarith [hlvT i])) hn⟩
  have hGs : ∀ i, 1 ≤ i → h.Gs i ≤ h.Gs (i + 1) := by
    intro i hi A A' hA
    rcases hi.eq_or_lt with rfl | hi
    · obtain ⟨hne, h5⟩ := (ok.first A A').1.1 hA
      have h2 : 0 ≤ lvT pr M 2 := by
        rw [lvT, ite_eq_left hH]
        exact hlev0 2
      exact (ok.edges.1 2 le_rfl hH A A').2
        ⟨hne, hnear _ _ _ _ (hexp _ _ (by linarith)) (hbase A A' h5)⟩
    by_cases hiH : i + 1 ≤ lvJ pr M
    · obtain ⟨hne, hn⟩ := (ok.edges.1 i hi (by omega) A A').1 hA
      exact (ok.edges.1 (i + 1) (by omega) hiH A A').2
        ⟨hne, hnear _ _ _ _ (hexp _ _ (by linarith [hlvT i])) hn⟩
    · have e1 : h.Gs (i + 1) = h.Gs (lvJ pr M) := ok.edges.2.1 _ (by omega)
      have e2 : h.Gs i = h.Gs (lvJ pr M) := by
        rcases (show lvJ pr M ≤ i by omega).eq_or_lt with e | e
        · rw [e]
        · exact ok.edges.2.1 _ e
      rw [e1, ← e2]
      exact hA
  have hmono : ∀ i, 1 ≤ i → (h.gdT pr M ω).act i ≤ (h.gdT pr M ω).act (i + 1) :=
    fun i hi _ _ hxy => hxy.imp (fun ha => hGa i hi ha) fun hs => ⟨hGs i hi hs.1, hs.2⟩
  refine ⟨fun hjH => ?_, fun kk p hp => ?_⟩
  · have hl := hP.2 (by omega)
    have hr := pathSpaces_rank (h.rs ω) (h.gdT pr M ω).marked P
      (a := dPow M (-(18 / 100000))) (b := M / 2 * dPow M (-(105 / 10000))) (U := lvU pr M j)
      (Real.rpow_nonneg (by linarith) _) (hl.1 hjH) hB
      (fun A hA => ((hres.1 A).2.2.2.2.2.2.1 hA).1) (fun A hA => (hres.2 A hA).2) hl.2 (hU j hjH)
    have e : lvU pr M j = pathU (cPath pr) pr.C₁ pr.Rs M j := ite_eq_left hjH
    rw [e] at hr
    exact ⟨hr.1, hr.2, (pathRank_eq _ _ _ hM0 j).le⟩
  · have hnb : ∀ i, ∃ z ∈ (h.rs ω).supp P, (torusDist (p i) z : ℝ) ≤ M ^ 2 := by
      intro i
      have hi := hp i
      simp only [CenHost.nb, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact hi
    have key := pathSpaces_local (h.gdT pr M ω) (h.failT pr M ω) (h.rs ω) h.tile hMS hB
      (fun A => (hres.1 A).2.2.1) (fun x z => (ok.tiles _ _ x z rfl rfl).1)
      (fun A A' hne h5 => Or.inl ((ok.first A A').2.2 ⟨hne, h5⟩)) hmono hj
      (show j ≤ lvJ pr M + 499 + 1 by omega) hP.1 p hnb
    unfold TrnHost.pathCost
    convert key <;> rfl

/-- (34.3) [trn:rank] and the local cost: a component tested at an ordinary level has rank
at most `r_h ≤ D^{−.00006}k_h` and is unmarked, and the unmarked cost within `M²` of a path near
it is at most its weight; at a round the local cost is at most the unmarked weight of the
component. -/
theorem trn_ranks' (lo : TrnLow) (hlo : lo.OK)
    : ForTrn' lo fun _ pr _ M h => ∀ ω ∈ h.warm, ∀ j, 1 ≤ j → j ≤ lvJ pr M + 500 →
    ∀ P, h.Tst pr M ω j P →
      (j ≤ lvJ pr M → (((h.rs ω).D P).rank : ℝ) ≤ pathRank (cPath pr) pr.C₁ pr.Rs M j ∧
        (h.rs ω).D P = (h.rs ω).Δ P ∧
        pathRank (cPath pr) pr.C₁ pr.Rs M j ≤
          dPow M (-(6 / 100000)) * pathLen (cPath pr) pr.C₁ pr.Rs M j) ∧
      ∀ (kk : ℕ) (p : Fin kk → Site h.L), (∀ i, p i ∈ h.nb M ω P) →
        h.pathCost pr M ω p ≤ ∑ A ∈ P with A ∉ (h.gdT pr M ω).marked, (h.rs ω).B A := by
  exact (InLow.of_order (pathSpaces_all lo hlo)).mono fun _ _ _ _ _ _ _ H => H _

end Anderson2D.Trans
