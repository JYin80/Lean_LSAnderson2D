module

public import AndersonEdge.Common.CompRank

/-!
# The surviving tiles along the schedule

§25.4 [sub:common-path-4] and §25.7 [sub:common-path-7]: the surviving tiles after each return, and
the graphs, thresholds and costs of the forest iteration.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Spatial Anderson2D.Forest Anderson2D.Inner

noncomputable section

namespace AndersonEdge

variable {l k : ℕ} [NeZero l] [NeZero k]

open Classical in
/-- The tiles that remain after the return at `t`, §25.4 [sub:common-path-4]: a component on the
surviving tiles `X` is removed if its charge is at most `tu^{.00008}` and it passes its tests
`ok`. -/
def afterRet (u h t : ℝ) (Fa : TileIndex k k → Finset (Site l)) (B : TileIndex k k → ℝ)
    (ok : Finset (TileIndex k k) → Prop) (X : Finset (TileIndex k k)) :
    Finset (TileIndex k k) :=
  X.filter fun a => ¬ (EligComp u h t Fa B X (compOf (joinG h Fa t) X a) ∧
    ok (compOf (joinG h Fa t) X a))

open Classical in
/-- The surviving tiles before the return at `t m`, §25.4 [sub:common-path-4]: at first the active
tiles; `ok m X S` says that the component `S` of the surviving set `X` passes its tests at `t m`. -/
def surv (u h : ℝ) (t : ℕ → ℝ) (Fa : TileIndex k k → Finset (Site l)) (B : TileIndex k k → ℝ)
    (ok : ℕ → Finset (TileIndex k k) → Finset (TileIndex k k) → Prop) : ℕ → Finset (TileIndex k k)
  | 0 => Finset.univ.filter fun a => 0 < B a
  | m + 1 => afterRet u h (t m) Fa B (ok m (surv u h t Fa B ok m)) (surv u h t Fa B ok m)

/-- The data of the forest iteration, §25.7 [sub:common-path-7]: the level `m + 2` is the return at
`t m` with the graph at `t m` and the threshold `t_m u^{.00008}`; the first level has no edges and a
threshold below the least charge; the static graphs have no edges. -/
def forestGraph (u h : ℝ) (Nr : ℕ) (t : ℕ → ℝ) (Fa : TileIndex k k → Finset (Site l))
    (B : TileIndex k k → ℝ) : GraphData (TileIndex k k) where
  B := B
  Gs := fun _ => ⊥
  Ga := fun j => if j ≤ 1 then ⊥ else joinG h Fa (t (min (j - 2) Nr))
  U := fun j => if j ≤ 1 then u ^ (0.00018 : ℝ) / 2 else t (min (j - 2) Nr) * u ^ (0.00008 : ℝ)
  δ := 1 / 2
  J := Nr + 2
  Jt := Nr + 2

omit [NeZero l] in
/-- The actual graph of `forestGraph` has the edges `Ga` only, since its static graphs have none,
§25.7 [sub:common-path-7]. -/
private lemma forestRun_act (u h : ℝ) (Nr : ℕ) (t : ℕ → ℝ) (Fa : TileIndex k k → Finset (Site l))
    (B : TileIndex k k → ℝ) (j : ℕ) :
    (forestGraph u h Nr t Fa B).act j = (forestGraph u h Nr t Fa B).Ga j := by
  ext x y
  simp [GraphData.act, forestGraph]

omit [NeZero l] in
/-- The graph of the level `m + 2` is the graph at `t m`, §25.7 [sub:common-path-7]. -/
private lemma forestRun_act_level (u h : ℝ) {Nr m : ℕ} (t : ℕ → ℝ)
    (Fa : TileIndex k k → Finset (Site l)) (B : TileIndex k k → ℝ) (hm : m ≤ Nr) :
    (forestGraph u h Nr t Fa B).act (m + 2) = joinG h Fa (t m) := by
  rw [forestRun_act]
  simp only [forestGraph]
  rw [ite_eq_right (by omega), Nat.add_sub_cancel, min_eq_left hm]

omit [NeZero l] in
/-- The first level has no edges, §25.7 [sub:common-path-7]. -/
private lemma forestRun_act_one (u h : ℝ) (Nr : ℕ) (t : ℕ → ℝ)
    (Fa : TileIndex k k → Finset (Site l)) (B : TileIndex k k → ℝ) :
    (forestGraph u h Nr t Fa B).act 1 = ⊥ := by
  rw [forestRun_act]
  simp [forestGraph]

omit [NeZero l] [NeZero k] in
/-- The threshold of the level `m + 2` is `t_m u^{.00008}`, §25.7 [sub:common-path-7]. -/
private lemma forestRun_thr (u h : ℝ) {Nr m : ℕ} (t : ℕ → ℝ)
    (Fa : TileIndex k k → Finset (Site l)) (B : TileIndex k k → ℝ) (hm : m ≤ Nr) :
    (forestGraph u h Nr t Fa B).U (m + 2) = t m * u ^ (0.00008 : ℝ) := by
  simp only [forestGraph]
  rw [ite_eq_right (by omega), Nat.add_sub_cancel, min_eq_left hm]

/-- A component of the graph without edges is one tile, §25.7 [sub:common-path-7]. -/
private lemma forestRun_compOf_bot {α : Type*} {X : Finset α} {x : α} (hx : x ∈ X) :
    compOf (⊥ : SimpleGraph α) X x = {x} := by
  ext y
  rw [graphs_mem_compOf, Finset.mem_singleton]
  constructor
  · rintro ⟨_, _, hr⟩
    have h0 : (⊥ : SimpleGraph α).induce (X : Set α) = ⊥ := by
      ext
      simp
    rw [h0, SimpleGraph.reachable_bot] at hr
    exact (congrArg Subtype.val hr).symm
  · rintro rfl
    exact ⟨hx, hx, SimpleGraph.Reachable.refl _⟩

omit [NeZero l] in
/-- No tile is marked, since one charge is at most half of the last threshold,
§25.7 [sub:common-path-7]. -/
private lemma forestRun_marked (u h : ℝ) (Nr : ℕ) (t : ℕ → ℝ)
    (Fa : TileIndex k k → Finset (Site l)) {B : TileIndex k k → ℝ}
    (hN : ∀ a, B a ≤ t Nr * u ^ (0.00008 : ℝ) / 2) :
    (forestGraph u h Nr t Fa B).marked = ∅ := by
  have hJ : (forestGraph u h Nr t Fa B).J = (Nr + 1) + 1 := by simp only [forestGraph]
  have hG : (forestGraph u h Nr t Fa B).Gs (Nr + 1 + 1) = ⊥ := by simp only [forestGraph]
  have hB : (forestGraph u h Nr t Fa B).B = B := by simp only [forestGraph]
  have hδ : (forestGraph u h Nr t Fa B).δ = 1 / 2 := by simp only [forestGraph]
  have hU : (forestGraph u h Nr t Fa B).U (Nr + 1 + 1) = t Nr * u ^ (0.00008 : ℝ) :=
    forestRun_thr u h t Fa B le_rfl
  unfold GraphData.marked
  rw [hJ, staticSel]
  refine Finset.filter_eq_empty_iff.2 fun x hx => not_lt.2 ?_
  rw [graphs_compWeight_eq, hG, forestRun_compOf_bot hx, Finset.sum_singleton, hB, hδ, hU]
  linarith [hN x]

omit [NeZero l] in
/-- With no marked tile, a set is light when its charge is at most the threshold,
§25.7 [sub:common-path-7]. -/
private lemma forestRun_light (u h : ℝ) (Nr : ℕ) (t : ℕ → ℝ)
    (Fa : TileIndex k k → Finset (Site l)) (B : TileIndex k k → ℝ)
    (hmk : (forestGraph u h Nr t Fa B).marked = ∅) (j : ℕ) (P : Finset (TileIndex k k)) :
    (forestGraph u h Nr t Fa B).Light j P ↔
      ∑ a ∈ P, B a ≤ (forestGraph u h Nr t Fa B).U j := by
  have hB : (forestGraph u h Nr t Fa B).B = B := by simp only [forestGraph]
  simp only [GraphData.Light, GraphData.wt, hmk, hB, Finset.notMem_empty, not_false_eq_true,
    implies_true, true_and]

/-- The surviving tiles are the outstanding sets of the forest iteration, §25.7
[sub:common-path-7]: no tile is marked, since one charge is below half of the last threshold, and no
component is light at the first level. -/
theorem surv_out {u h : ℝ} {Nr : ℕ} {t : ℕ → ℝ} (ht : ∀ m ≤ Nr, 0 < t m) (hu : 1 ≤ u)
    (Fa : TileIndex k k → Finset (Site l)) {B : TileIndex k k → ℝ}
    (hB : ∀ a, B a = 0 ∨ u ^ (0.00018 : ℝ) ≤ B a)
    (hN : ∀ a, B a ≤ t Nr * u ^ (0.00008 : ℝ) / 2)
    (ok : ℕ → Finset (TileIndex k k) → Finset (TileIndex k k) → Prop) :
    let D := forestGraph u h Nr t Fa B
    let fail : ℕ → Finset (TileIndex k k) → Prop := fun j S =>
      ¬ ok (j - 2) (surv u h t Fa B ok (j - 2)) S
    D.marked = ∅ ∧ (∀ m ≤ Nr + 1, D.out fail (m + 1) = surv u h t Fa B ok m) ∧
      ∀ m ≤ Nr, ∀ S, D.Elig fail (m + 2) S ↔
        EligComp u h (t m) Fa B (surv u h t Fa B ok m) S := by
  classical
  intro D fail
  have hmk : D.marked = ∅ := forestRun_marked u h Nr t Fa hN
  have hzero : D.out fail 0 = surv u h t Fa B ok 0 := by
    have hDB : D.B = B := by simp only [D, forestGraph]
    ext x
    rw [D.graphs_mem_out_zero, hDB, surv, Finset.mem_filter]
    simp
  have hstep : ∀ m ≤ Nr + 1, D.out fail (m + 1) = surv u h t Fa B ok m := by
    intro m
    induction m with
    | zero =>
      intro _
      ext x
      rw [D.graphs_mem_out_succ, hzero]
      refine and_iff_left_of_imp fun hx => Or.inl ?_
      have hx0 : 0 < B x := by
        rw [surv, Finset.mem_filter] at hx
        exact hx.2
      have hact : D.act (0 + 1) = ⊥ := forestRun_act_one u h Nr t Fa B
      have hthr : D.U (0 + 1) = u ^ (0.00018 : ℝ) / 2 := by simp [D, forestGraph]
      rw [hact, forestRun_compOf_bot hx, forestRun_light u h Nr t Fa B hmk, Finset.sum_singleton,
        hthr, not_le]
      have hpos : 0 < u ^ (0.00018 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
      rcases hB x with h0 | h0 <;> linarith
    | succ m ih =>
      intro hm
      have hm' : m ≤ Nr := by omega
      have hsucc : surv u h t Fa B ok (m + 1) =
          afterRet u h (t m) Fa B (ok m (surv u h t Fa B ok m)) (surv u h t Fa B ok m) := by
        rw [surv]
      have hact : D.act (m + 1 + 1) = joinG h Fa (t m) := forestRun_act_level u h t Fa B hm'
      have hthr : D.U (m + 1 + 1) = t m * u ^ (0.00008 : ℝ) := forestRun_thr u h t Fa B hm'
      ext x
      rw [D.graphs_mem_out_succ, ih (by omega), hact, hsucc, afterRet, Finset.mem_filter]
      refine and_congr_right fun hx => ?_
      have hP : compOf (joinG h Fa (t m)) (surv u h t Fa B ok m) x ∈
          comps (joinG h Fa (t m)) (surv u h t Fa B ok m) := graphs_mem_comps.2 ⟨x, hx, rfl⟩
      rw [forestRun_light u h Nr t Fa B hmk, hthr]
      simp only [fail, show m + 1 + 1 - 2 = m by omega, EligComp, hP, true_and, not_and_or]
  refine ⟨hmk, hstep, fun m hm S => ?_⟩
  have hact : D.act (m + 2) = joinG h Fa (t m) := forestRun_act_level u h t Fa B hm
  have hthr : D.U (m + 2) = t m * u ^ (0.00008 : ℝ) := forestRun_thr u h t Fa B hm
  rw [GraphData.Elig, hact, show m + 2 - 1 = m + 1 by omega, hstep m (by omega),
    forestRun_light u h Nr t Fa B hmk, hthr, EligComp]

/-- The rows of the forest iteration in the schedule, §25.7 [sub:common-path-7], with `a₁ = 1/32`:
the sum of `t_{d+1}/U_{t_d}` and of `t₁u^{−.00018}`, the row
`t_{d+1} ≤ (c/268)t_d²/log(2 + t_d)`, the charge of one tile, and `e^{12T}` tiles. -/
theorem forest_sched_rows (Ca c : ℝ) (hc : 0 < c) : ∃ u₀ : ℝ, 1 < u₀ ∧ ∀ (u : ℝ) (Nr : ℕ)
    (t : ℕ → ℝ),
    u₀ ≤ u → IsSched u Nr t →
      268 * (t 0 / (1 / 2 * (u ^ (0.00018 : ℝ) / 2)) +
          (∑ m ∈ Finset.range Nr, t (m + 1) / (1 / 2 * (t m * u ^ (0.00008 : ℝ)))) +
          t Nr / (1 / 2 * (t Nr * u ^ (0.00008 : ℝ)))) ≤ 1 / 32 ∧
      (∀ m < Nr, 268 * t (m + 1) ≤ c * (t m ^ 2 / Real.log (2 + t m))) ∧
      268 * t Nr ≤ c * (t Nr ^ 2 / Real.log (2 + t Nr)) ∧
      Ca * upT u ≤ t Nr * u ^ (0.00008 : ℝ) / 2 ∧
      332 * (1 + 12 * upT u) < c * (t Nr ^ 2 / Real.log (2 + t Nr)) ∧
      130000 * upT u ≤ t Nr * u ^ (0.00008 : ℝ) := by
  obtain ⟨u₁, -, H1⟩ := sched_rows
  have small : ∀ a ε : ℝ, 0 < a → 0 < ε → ∀ᶠ u : ℝ in Filter.atTop, u ^ (-a) ≤ ε :=
    fun a ε ha hε => (tendsto_rpow_neg_atTop ha).eventually_le_const hε
  have big : ∀ a M : ℝ, 0 < a → ∀ᶠ u : ℝ in Filter.atTop, M ≤ u ^ a := fun a M ha =>
    (tendsto_rpow_atTop ha).eventually_ge_atTop M
  have logsmall : ∀ a d : ℝ, 0 < a → 0 < d →
      ∀ᶠ u : ℝ in Filter.atTop, Real.log u ≤ d * u ^ a := fun a d ha hd => by
    filter_upwards [(isLittleO_log_rpow_atTop ha).bound hd,
      Filter.eventually_ge_atTop (1 : ℝ)] with u hu h0
    rwa [Real.norm_of_nonneg (Real.log_nonneg h0),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hu
  have e1 := small 0.00002 (1 / (32 * 53601608)) (by norm_num) (by norm_num)
  have e2 := small 0.00013 (c / 268) (by norm_num) (by positivity)
  have e3 := logsmall 0.89996 (c / 20) (by norm_num) (by positivity)
  have e4 := big 0.00004 (max (2 * Ca) 130000) (by norm_num)
  have e5 := logsmall 0.89992 (c / 600) (by norm_num) (by positivity)
  obtain ⟨u₂, H2⟩ := Filter.eventually_atTop.1
    ((((e1.and e2).and (e3.and e4)).and e5).and (Filter.eventually_ge_atTop (100 : ℝ)))
  refine ⟨max (max u₁ u₂) 100, lt_of_lt_of_le (by norm_num) (le_max_right _ _),
    fun u Nr t hu H => ?_⟩
  obtain ⟨⟨⟨⟨a1, a2⟩, a3, a4⟩, a5⟩, a6⟩ :=
    H2 u (((le_max_right _ _).trans (le_max_left _ _)).trans hu)
  obtain ⟨hr, h0, hlast⟩ := H1 u (((le_max_left _ _).trans (le_max_left _ _)).trans hu) Nr t H
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hlog0 : 0 < Real.log u := Real.log_pos (by linarith)
  have pos : ∀ m ≤ Nr, 1 ≤ t m := by
    intro m
    induction m with
    | zero => exact fun _ => (Real.one_le_rpow hu1 (by norm_num)).trans H.first.1
    | succ m ih =>
      intro hm
      exact (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hu1 (by norm_num))
        (ih (by omega))).trans (H.ratio m (by omega)).1
  have hNr : Nr ≤ 49999 := by
    have := H.count.2
    omega
  have htN : 1 ≤ t Nr := pos Nr le_rfl
  have hw : 0 < u ^ (0.00008 : ℝ) := Real.rpow_pos_of_pos hu0 _
  have hL : ∀ m ≤ Nr, 0 < Real.log (2 + t m) := fun m hm =>
    Real.log_pos (by linarith [pos m hm])
  have mono : ∀ a : ℝ, 0.00002 ≤ a → u ^ (-a) ≤ u ^ (-(0.00002 : ℝ)) := fun a ha =>
    Real.rpow_le_rpow_of_exponent_le hu1 (neg_le_neg ha)
  have hsum : 268 * (t 0 / (1 / 2 * (u ^ (0.00018 : ℝ) / 2)) +
      (∑ m ∈ Finset.range Nr, t (m + 1) / (1 / 2 * (t m * u ^ (0.00008 : ℝ)))) +
      t Nr / (1 / 2 * (t Nr * u ^ (0.00008 : ℝ)))) ≤ 1 / 32 := by
    have hx0 : 0 ≤ u ^ (-(0.00002 : ℝ)) := Real.rpow_nonneg hu0.le _
    have first : t 0 / (1 / 2 * (u ^ (0.00018 : ℝ) / 2)) ≤ 8 * u ^ (-(0.00002 : ℝ)) := by
      have e : t 0 / (1 / 2 * (u ^ (0.00018 : ℝ) / 2)) = 4 * (t 0 * u ^ (-(0.00018 : ℝ))) := by
        rw [Real.rpow_neg hu0.le]
        ring
      rw [e]
      linarith
    have mid : ∑ m ∈ Finset.range Nr, t (m + 1) / (1 / 2 * (t m * u ^ (0.00008 : ℝ))) ≤
        199996 * u ^ (-(0.00002 : ℝ)) := by
      have each : ∀ m ∈ Finset.range Nr,
          t (m + 1) / (1 / 2 * (t m * u ^ (0.00008 : ℝ))) ≤ 4 * u ^ (-(0.00002 : ℝ)) := by
        intro m hm
        have h1 := (hr m (Finset.mem_range.1 hm)).1
        have h2 := mono 0.00006 (by norm_num)
        have e : t (m + 1) / (1 / 2 * (t m * u ^ (0.00008 : ℝ))) =
            2 * (t (m + 1) / (t m * u ^ (0.00008 : ℝ))) := by ring
        rw [e]
        linarith
      refine (Finset.sum_le_sum each).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have : (Nr : ℝ) ≤ 49999 := by exact_mod_cast hNr
      nlinarith
    have last : t Nr / (1 / 2 * (t Nr * u ^ (0.00008 : ℝ))) ≤ 2 * u ^ (-(0.00002 : ℝ)) := by
      have h2 := mono 0.00008 (by norm_num)
      have e : t Nr / (1 / 2 * (t Nr * u ^ (0.00008 : ℝ))) = 2 * u ^ (-(0.00008 : ℝ)) := by
        have h3 : t Nr ≠ 0 := by linarith
        rw [Real.rpow_neg hu0.le]
        field_simp
      rw [e]
      linarith
    linarith
  have row : ∀ m < Nr, 268 * t (m + 1) ≤ c * (t m ^ 2 / Real.log (2 + t m)) := by
    intro m hm
    have h1 := (hr m hm).2
    have hm0 : 0 < t m := by linarith [pos m hm.le]
    rw [div_le_iff₀ (pow_pos hm0 2)] at h1
    rw [mul_div_assoc', le_div_iff₀ (hL m hm.le)]
    have h2 := mul_le_mul_of_nonneg_right a2 (sq_nonneg (t m))
    linarith
  -- the last time is at least `j = 32u^{.89996}`
  have hq : 32 * u ^ (0.89996 : ℝ) ≤ t Nr := by
    have e : lastT u = 32 * u ^ (0.89996 : ℝ) := by
      rw [lastT, upT, mul_assoc, ← Real.rpow_add hu0]
      norm_num
    exact e ▸ H.last.1
  have hq0 : 0 < u ^ (0.89996 : ℝ) := Real.rpow_pos_of_pos hu0 _
  have hLN : Real.log (2 + t Nr) ≤ 2 * Real.log u := by
    have h1 : t Nr ≤ 32 * u + 1 := by
      have h2 : lastT u ≤ 32 * u := by
        have h3 : u ^ (0.9 : ℝ) * u ^ (-(0.00004 : ℝ)) ≤ u := by
          rw [← Real.rpow_add hu0]
          conv_rhs => rw [← Real.rpow_one u]
          exact Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
        rw [lastT, upT, mul_assoc]
        linarith
      linarith [H.last.2]
    have h4 : 2 + t Nr ≤ u ^ 2 := by nlinarith
    refine (Real.log_le_log (by linarith) h4).trans_eq ?_
    rw [Real.log_pow]
    norm_num
  have hLN0 : 0 < Real.log (2 + t Nr) := hL Nr le_rfl
  have rowN : 268 * t Nr ≤ c * (t Nr ^ 2 / Real.log (2 + t Nr)) := by
    rw [mul_div_assoc', le_div_iff₀ hLN0]
    have h1 : 268 * Real.log (2 + t Nr) ≤ c * t Nr := by
      have h2 := mul_le_mul_of_nonneg_left hq hc.le
      have h3 : 0 ≤ c * u ^ (0.89996 : ℝ) := by positivity
      linarith
    have h4 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ t Nr by linarith)
    linarith
  have hT0 : 0 ≤ upT u := mul_nonneg (by norm_num) (Real.rpow_nonneg hu0.le _)
  have hCa : upT u * max (2 * Ca) 130000 ≤ t Nr * u ^ (0.00008 : ℝ) :=
    (mul_le_mul_of_nonneg_left a4 hT0).trans hlast
  have charge : Ca * upT u ≤ t Nr * u ^ (0.00008 : ℝ) / 2 := by
    have := mul_le_mul_of_nonneg_left (le_max_left (2 * Ca) 130000) hT0
    linarith
  have tiles : 130000 * upT u ≤ t Nr * u ^ (0.00008 : ℝ) := by
    have := mul_le_mul_of_nonneg_left (le_max_right (2 * Ca) 130000) hT0
    linarith
  have count : 332 * (1 + 12 * upT u) < c * (t Nr ^ 2 / Real.log (2 + t Nr)) := by
    have hv1 : 1 ≤ u ^ (0.9 : ℝ) := Real.one_le_rpow hu1 (by norm_num)
    have hr0 : 0 < u ^ (0.89992 : ℝ) := Real.rpow_pos_of_pos hu0 _
    have e : u ^ (0.9 : ℝ) * u ^ (0.89992 : ℝ) = (u ^ (0.89996 : ℝ)) ^ 2 := by
      rw [sq, ← Real.rpow_add hu0, ← Real.rpow_add hu0]
      norm_num
    have hT : upT u = 32 * u ^ (0.9 : ℝ) := rfl
    rw [mul_div_assoc', lt_div_iff₀ hLN0]
    have h1 : 332 * (1 + 12 * upT u) ≤ 138112 * u ^ (0.9 : ℝ) := by
      rw [hT]
      linarith
    have h2 : Real.log (2 + t Nr) ≤ 2 * (c / 600 * u ^ (0.89992 : ℝ)) := by linarith
    have h3 : (32 * u ^ (0.89996 : ℝ)) ^ 2 ≤ t Nr ^ 2 := pow_le_pow_left₀ (by positivity) hq 2
    have h4 : 0 < c * (u ^ (0.89996 : ℝ)) ^ 2 := by positivity
    calc 332 * (1 + 12 * upT u) * Real.log (2 + t Nr)
        ≤ 138112 * u ^ (0.9 : ℝ) * (2 * (c / 600 * u ^ (0.89992 : ℝ))) :=
          mul_le_mul h1 h2 hLN0.le (by positivity)
      _ = 138112 * 2 / 600 * (c * (u ^ (0.9 : ℝ) * u ^ (0.89992 : ℝ))) := by ring
      _ = 138112 * 2 / 600 * (c * (u ^ (0.89996 : ℝ)) ^ 2) := by rw [e]
      _ < c * (32 * u ^ (0.89996 : ℝ)) ^ 2 := by linarith
      _ ≤ c * t Nr ^ 2 := mul_le_mul_of_nonneg_left h3 hc.le
  exact ⟨hsum, row, rowN, charge, count, tiles⟩

/-- A removal takes whole components, §25.7 [sub:common-path-7]: the tiles removed at `t` are the
union of the eligible components that passed, and all of them are components of `X`. -/
theorem afterRet_eq (u h t : ℝ) (Fa : TileIndex k k → Finset (Site l)) (B : TileIndex k k → ℝ)
    (ok : Finset (TileIndex k k) → Prop) (X : Finset (TileIndex k k)) :
    ∃ Q : Finset (Finset (TileIndex k k)), (∀ S, S ∈ Q ↔ EligComp u h t Fa B X S ∧ ok S) ∧
      afterRet u h t Fa B ok X = X \ Q.biUnion id := by
  classical
  refine ⟨(comps (joinG h Fa t) X).filter fun S => EligComp u h t Fa B X S ∧ ok S,
    fun S => ?_, ?_⟩
  · rw [Finset.mem_filter]
    exact ⟨And.right, fun hS => ⟨hS.1.1, hS⟩⟩
  · ext a
    rw [afterRet, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_biUnion]
    refine and_congr_right fun ha => not_congr ⟨fun hP => ?_, fun hS => ?_⟩
    · exact ⟨_, Finset.mem_filter.2 ⟨hP.1.1, hP⟩, graphs_self_mem _ ha⟩
    · obtain ⟨S, hS, haS⟩ := hS
      obtain ⟨hS1, hS2⟩ := Finset.mem_filter.1 hS
      rwa [graphs_eq_compOf hS1 haS]

end AndersonEdge
