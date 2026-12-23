module

public import Anderson2D.Assign.RunTest
public import Anderson2D.Assign.Retry

/-!
# The acceptance of a position

A position of a primary square is accepted when the conditional probabilities of the tests that it
touches stay small, §27.3; a position of an auxiliary square is accepted on its success set next to
the primary square. The tests are read near the position only.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open scoped ENNReal ComplexOrder

noncomputable section

namespace Anderson2D.Assign

variable {n : ℕ} {L k np : ℕ} [NeZero L] [NeZero np] [NeZero k] {κ I : Type} [Fintype I]

/-- The tests of the square `a` read the position. -/
def run_touch (a : Tl k) : Run_Pos k I → Prop
  | Sum.inl (Sum.inl b) => tdist a b ≤ 1
  | Sum.inl (Sum.inr b) => a = b
  | Sum.inr _ => False

omit [NeZero np] [NeZero L] [Fintype I] in
/-- The steps of a stage. -/
theorem run_stg_eq {F : Fr n} (hm : StrictMono F.k) (j : Fin (F.N + 1)) {i : Fin n}
    (h1 : F.lo j ≤ i) (h2 : (i : ℕ) < F.k j) : run_stg F i = j :=
  Fin.ext (le_antisymm (run_stg_le hm h2) (run_stg_ge hm (Nat.lt_succ_iff.1 j.isLt) h1))

omit [Fintype I] in
/-- In one stage a primary square reads the positions that touch it. -/
theorem run_rd_stage (hk : 4 ≤ k) {F : Fr n} (hm : StrictMono F.k) (j : Fin (F.N + 1)) {a : Tl k}
    {z z' : Run_St L k np n I F.N} (h : ∀ p, run_touch a p → (z (j, p)).1 = (z' (j, p)).1)
    {i : Fin n} (h1 : F.lo j ≤ i) (h2 : (i : ℕ) < F.k j) :
    run_rd F z (Sum.inl a) i = run_rd F z' (Sum.inl a) i := by
  refine run_rd_congr F fun y => ?_
  rw [run_stg_eq hm j h1 h2]
  rcases run_src_pos (L := L) (np := np) hk (Sum.inl a : Tl k ⊕ I) (i, y) with ⟨b, hb, e⟩ | e
  · rw [e]
    exact h _ hb
  · rw [e]
    exact h _ (rfl : a = a)

omit [Fintype I] [NeZero L] [NeZero k] in
/-- The next history reads the draws of the stage. -/
private theorem run_nxt_congr (F : Fr n) (j : ℕ) (p : Run_HS np n κ)
    {g g' : Fin n → Site np → ℝ} (h : ∀ i : Fin n, F.lo j ≤ i → (i : ℕ) < F.k j → g i = g' i) :
    run_nxt F j p g = run_nxt F j p g' := by
  refine Prod.ext rfl (funext fun i => ?_)
  simp only [run_nxt]
  split_ifs with h1 h2
  · rfl
  · exact h i (not_lt.1 h1) h2
  · rfl

/-- The tests of a square read the pasts of the square and of its auxiliary squares and the
assigned values at the positions of the stage that touch the square. -/
theorem run_bad_congr {Y : Run_Sys L k np n κ I} (hY : Y.OK) (j : Fin (Y.C.F.N + 1)) {a : Tl k}
    {θ θ' : Run_Pasts k np n κ I} {z z' : Run_St L k np n I Y.C.F.N}
    (h0 : θ (Sum.inl a) = θ' (Sum.inl a)) (h1 : ∀ q, Y.C.la q = a → θ (Sum.inr q) = θ' (Sum.inr q))
    (h2 : ∀ p, run_touch a p → (z (j, p)).1 = (z' (j, p)).1) :
    z ∈ run_bad Y j a θ ↔ z' ∈ run_bad Y j a θ' := by
  have hg : ∀ i : Fin n, Y.C.F.lo j ≤ i → (i : ℕ) < Y.C.F.k j →
      run_rd Y.C.F z (Sum.inl a) i = run_rd Y.C.F z' (Sum.inl a) i := fun i a1 a2 =>
    run_rd_stage hY.C.hk hY.C.mono j h2 a1 a2
  have e1 : run_nxt Y.C.F j (θ (Sum.inl a)) (run_rd Y.C.F z (Sum.inl a)) =
      run_nxt Y.C.F j (θ' (Sum.inl a)) (run_rd Y.C.F z' (Sum.inl a)) := by
    rw [h0]
    exact run_nxt_congr Y.C.F j _ hg
  have e2 : Y.C.F.stEnd j (run_rd Y.C.F z (Sum.inl a)) =
      Y.C.F.stEnd j (run_rd Y.C.F z' (Sum.inl a)) :=
    funext fun y => run_stEnd_congr Y.C.F j fun i a1 a2 => congrFun (hg i a1 a2) y
  have e3 : (fun q : {q // Y.C.la q = a} => run_Fv Y j θ q) =
      fun q : {q // Y.C.la q = a} => run_Fv Y j θ' q := by
    funext q
    simp only [run_Fv, q.property, h0, h1 q q.property]
  have e4 : ∀ q : {q // Y.C.la q = a}, run_sg Y j q θ = run_sg Y j q θ' := by
    intro q
    simp only [run_sg, run_sx, run_scs, h1 q q.property]
  have e5 : run_pg Y (Sum.inl a) j θ ↔ run_pg Y (Sum.inl a) j θ' := by
    simp only [run_pg, h0]
  simp only [run_bad, run_lbad, run_abad, Set.mem_ofPred_eq, e1, e2, e4, e5]
  have e6 : ∀ q : {q // Y.C.la q = a}, run_Fv Y j θ q = run_Fv Y j θ' q := congrFun e3
  simp only [e6]

/-! ### The number of positions that touch a square -/

/-- The number of positions of the stage `j` before the time `t` that touch the square `a`. -/
def run_cnt {N : ℕ} (j : Fin (N + 1)) (a : Tl k) (t : ℕ) : ℕ := by
  classical exact (Finset.univ.filter fun p : Run_Pos k I => run_touch a p ∧ run_rk (j, p) < t).card

/-- A square is touched by at most ten positions of a stage. -/
theorem run_cnt_le {N : ℕ} (j : Fin (N + 1)) (a : Tl k) (t : ℕ) :
    run_cnt (I := I) j a t ≤ 10 := by
  classical
  have h1 : (Finset.univ.filter fun p : Run_Pos k I => run_touch a p ∧ run_rk (j, p) < t) ⊆
      ((Finset.univ.filter fun b : Tl k => tdist a b ≤ 1).image fun b => Sum.inl (Sum.inl b)) ∪
        {Sum.inl (Sum.inr a)} := by
    intro p hp
    have h2 := (Finset.mem_filter.1 hp).2.1
    rcases p with (b | b) | q
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩))
    · have h3 : a = b := h2
      exact Finset.mem_union_right _ (Finset.mem_singleton.2 (by rw [h3]))
    · exact absurd h2 id
  refine (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans ?_)
  have h2 := Finset.card_image_le (s := Finset.univ.filter fun b : Tl k => tdist a b ≤ 1)
    (f := fun b => (Sum.inl (Sum.inl b) : Run_Pos k I))
  have h3 := run_ball_card a
  rw [Finset.card_singleton]
  omega

/-- The number of positions increases in time. -/
theorem run_cnt_mono {N : ℕ} (j : Fin (N + 1)) (a : Tl k) {t t' : ℕ} (h : t ≤ t') :
    run_cnt (I := I) j a t ≤ run_cnt (I := I) j a t' := by
  classical
  refine Finset.card_le_card fun p hp => ?_
  obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hp
  exact Finset.mem_filter.2 ⟨h1, h2, h3.trans_le h⟩

/-- A position that touches the square is counted at its time. -/
theorem run_cnt_succ {N : ℕ} (s : Fin (N + 1) × Run_Pos k I) {a : Tl k} (h : run_touch a s.2) :
    run_cnt (I := I) s.1 a (run_rk s) + 1 ≤ run_cnt (I := I) s.1 a (run_rk s + 1) := by
  classical
  unfold run_cnt
  have h1 : s.2 ∉ Finset.univ.filter fun p : Run_Pos k I =>
      run_touch a p ∧ run_rk (s.1, p) < run_rk s := fun h' =>
    lt_irrefl _ (Finset.mem_filter.1 h').2.2
  rw [← Finset.card_insert_of_notMem h1]
  refine Finset.card_le_card fun p hp => ?_
  rcases Finset.mem_insert.1 hp with rfl | hp
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h, Nat.lt_succ_self _⟩
  · obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hp
    exact Finset.mem_filter.2 ⟨h1, h2, h3.trans (Nat.lt_succ_self _)⟩

/-- A position touches at most nine squares. -/
theorem run_touch_card (p : Run_Pos k I) :
    (by classical exact (Finset.univ.filter fun a : Tl k => run_touch a p).card : ℕ) ≤ 9 := by
  classical
  rcases p with (b | b) | q
  · refine le_trans (Finset.card_le_card fun a ha => ?_) (run_ball_card b)
    have h : tdist a b ≤ 1 := (Finset.mem_filter.1 ha).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (run_tdist_comm b a).trans_le h⟩
  · refine le_trans (Finset.card_le_card (t := {b}) fun a ha => ?_) (by simp)
    exact Finset.mem_singleton.2 (Finset.mem_filter.1 ha).2
  · refine le_trans (le_of_eq (Finset.card_eq_zero.2 ?_)) (Nat.zero_le 9)
    exact Finset.filter_eq_empty_iff.2 fun a _ h => h

/-! ### The acceptance sets -/

/-- What a position reads: the pasts of all squares and the state. -/
abbrev Run_Arg (L k np n : ℕ) (κ I : Type) (N : ℕ) : Type :=
  Run_Pasts k np n κ I × Run_St L k np n I N

/-- The acceptance of a position of a primary square: the conditional probability of a failure of
each touched test stays below its threshold. -/
def run_A0 (Y : Run_Sys L k np n κ I) (s : Fin (Y.C.F.N + 1) × Run_Pos k I) :
    Set (Run_Arg L k np n κ I Y.C.F.N × (Run_Ix L np n → ℝ)) := open Classical in
  {q | ∀ a, run_touch a s.2 → run_cond (fun _ => run_r0 L np n) run_rk (run_rk s + 1)
    (run_bad Y s.1 a q.1.1) (Function.update q.1.2 s (q.2, 0)) ≤
      ENNReal.ofReal (Real.exp (-(Y.Hrej / 2 ^ run_cnt (I := I) s.1 a (run_rk s + 1))))}

/-- The acceptance set, all vectors when the rejection has a large probability. -/
def run_A1 (Y : Run_Sys L k np n κ I) (s : Fin (Y.C.F.N + 1) × Run_Pos k I) :
    Set (Run_Arg L k np n κ I Y.C.F.N × (Run_Ix L np n → ℝ)) :=
  {q | stdGauss (Run_Ix L np n) {x | (q.1, x) ∉ run_A0 Y s} ≤
    ENNReal.ofReal (9 * Real.exp (-Y.Hrej / 2 ^ 19)) → q ∈ run_A0 Y s}

/-- The draws of an auxiliary square in a vector. -/
def run_gx (x : Run_Ix L np n → ℝ) : Fin n → Site np → ℝ := fun i y => x (i, Sum.inr y)

/-- The acceptance of the position of an auxiliary square: success, and an endpoint next to the
one of the primary square. -/
def run_Ax (Y : Run_Sys L k np n κ I) (j : Fin (Y.C.F.N + 1)) (i : I) :
    Set (Run_Arg L k np n κ I Y.C.F.N × (Run_Ix L np n → ℝ)) :=
  {q | run_gx q.2 ∈ run_sx Y j i q.1.1 ∧
    Host.eDist (Y.C.F.stEnd j (run_rd Y.C.F q.1.2 (Sum.inl (Y.C.la i))))
      (Y.C.F.stEnd j (run_gx q.2)) < 1 + Host.suppDist (run_sg Y j i q.1.1)
        (Y.C.F.stEnd j (run_rd Y.C.F q.1.2 (Sum.inl (Y.C.la i))))}

/-- The acceptance set of a position of a primary square is measurable. -/
theorem run_A0_meas {Y : Run_Sys L k np n κ I} (hY : Y.OK)
    (s : Fin (Y.C.F.N + 1) × Run_Pos k I) : MeasurableSet (run_A0 Y s) := by
  classical
  unfold run_A0
  simp only [Set.ofPred_forall]
  refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun _ => ?_
  have h1 := run_cond_meas (fun _ : Fin (Y.C.F.N + 1) × Run_Pos k I => run_r0 L np n) run_rk
    (run_rk s + 1) (run_bad_meas hY s.1 a)
  have h2 : Measurable fun q : Run_Arg L k np n κ I Y.C.F.N × (Run_Ix L np n → ℝ) =>
      (q.1.1, Function.update q.1.2 s ((q.2, 0) : Run_Z L np n)) := by
    refine (measurable_fst.comp measurable_fst).prodMk ?_
    exact (run_pi_update (fun _ : Fin (Y.C.F.N + 1) × Run_Pos k I => run_r0 L np n)
      s).measurable.comp ((measurable_snd.comp measurable_fst).prodMk
        (measurable_snd.prodMk measurable_const))
  exact measurableSet_le (h1.comp h2) measurable_const

/-- The acceptance set of a position of a primary square is measurable and has mass at least one
half. -/
theorem run_A1_meas {Y : Run_Sys L k np n κ I} (hY : Y.OK)
    (s : Fin (Y.C.F.N + 1) × Run_Pos k I) : MeasurableSet (run_A1 Y s) ∧
      ∀ θ, stdGauss (Run_Ix L np n) {x | (θ, x) ∉ run_A1 Y s} ≤
        ENNReal.ofReal (9 * Real.exp (-Y.Hrej / 2 ^ 19)) := by
  have := run_std_prob (Run_Ix L np n)
  have h1 := run_A0_meas hY s
  constructor
  · have h2 : MeasurableSet {q : Run_Arg L k np n κ I Y.C.F.N × (Run_Ix L np n → ℝ) |
        stdGauss (Run_Ix L np n) {x | (q.1, x) ∉ run_A0 Y s} ≤
          ENNReal.ofReal (9 * Real.exp (-Y.Hrej / 2 ^ 19))} :=
      measurableSet_le ((measurable_measure_prodMk_left h1.compl).comp measurable_fst)
        measurable_const
    have h3 : run_A1 Y s = {q : Run_Arg L k np n κ I Y.C.F.N × (Run_Ix L np n → ℝ) |
        stdGauss (Run_Ix L np n) {x | (q.1, x) ∉ run_A0 Y s} ≤
          ENNReal.ofReal (9 * Real.exp (-Y.Hrej / 2 ^ 19))}ᶜ ∪ run_A0 Y s := by
      ext q
      simp only [run_A1, Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff]
      exact imp_iff_not_or
    rw [h3]
    exact h2.compl.union h1
  · intro θ
    by_cases h : stdGauss (Run_Ix L np n) {x | (θ, x) ∉ run_A0 Y s} ≤
        ENNReal.ofReal (9 * Real.exp (-Y.Hrej / 2 ^ 19))
    · refine (measure_mono fun x hx => ?_).trans h
      exact fun h' => hx fun _ => h'
    · have h2 : {x | (θ, x) ∉ run_A1 Y s} = ∅ :=
        Set.eq_empty_of_forall_notMem fun x hx => hx fun h' => absurd h' h
      rw [h2, measure_empty]
      exact zero_le

/-- When the conditional probabilities of the touched tests are below their thresholds before the
position, the rejection has probability at most `9e^{−H_rej/2^{19}}`. -/
theorem run_A0_mass {Y : Run_Sys L k np n κ I} (hY : Y.OK) (s : Fin (Y.C.F.N + 1) × Run_Pos k I)
    (θ : Run_Arg L k np n κ I Y.C.F.N)
    (h : ∀ a, run_touch a s.2 → run_cond (fun _ => run_r0 L np n) run_rk (run_rk s)
      (run_bad Y s.1 a θ.1) θ.2 ≤
        ENNReal.ofReal (Real.exp (-(Y.Hrej / 2 ^ run_cnt (I := I) s.1 a (run_rk s))))) :
    stdGauss (Run_Ix L np n) {x | (θ, x) ∉ run_A0 Y s} ≤
      ENNReal.ofReal (9 * Real.exp (-Y.Hrej / 2 ^ 19)) := by
  classical
  have := run_std_prob (Run_Ix L np n)
  have := run_mixLaw_prob (Run_Ix L np n)
  have hH := hY.pos
  let ρ : Fin (Y.C.F.N + 1) × Run_Pos k I → Measure (Run_Z L np n) := fun _ => run_r0 L np n
  let hh : Tl k → ℝ := fun a => Y.Hrej / 2 ^ run_cnt (I := I) s.1 a (run_rk s + 1)
  let U : Tl k → Set (Run_Z L np n) := fun a => {u | ENNReal.ofReal (Real.exp (-hh a)) <
    run_cond ρ run_rk (run_rk s + 1) (run_bad Y s.1 a θ.1) (Function.update θ.2 s u)}
  have h1 : ∀ a, run_touch a s.2 → run_r0 L np n (U a) ≤
      ENNReal.ofReal (Real.exp (-Y.Hrej / 2 ^ 19)) := by
    intro a ha
    have h2 := run_cond_markov ρ run_rk_inj s (B := run_bad Y s.1 a θ.1)
      (measurable_prodMk_left (run_bad_meas hY s.1 a)) θ.2 (hh a) (by
        refine (h a ha).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg ?_)))
        have h3 := run_cnt_succ s ha
        have h4 : (2 : ℝ) ^ (run_cnt (I := I) s.1 a (run_rk s) + 1) ≤
          2 ^ run_cnt (I := I) s.1 a (run_rk s + 1) := pow_le_pow_right₀ (by norm_num) h3
        calc 2 * hh a ≤ 2 * (Y.Hrej / 2 ^ (run_cnt (I := I) s.1 a (run_rk s) + 1)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hH.le (by positivity) h4)
                (by norm_num)
          _ = _ := by rw [pow_succ]; field_simp)
    refine h2.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    rw [neg_div]
    refine neg_le_neg (div_le_div_of_nonneg_left hH.le (by positivity) ?_)
    exact pow_le_pow_right₀ (by norm_num) ((run_cnt_le s.1 a _).trans (by norm_num))
  have h2 : (Prod.fst ⁻¹' {x | (θ, x) ∉ run_A0 Y s} : Set (Run_Z L np n)) ⊆
      ⋃ a ∈ Finset.univ.filter fun a : Tl k => run_touch a s.2, U a := by
    intro u hu
    simp only [Set.mem_preimage, run_A0, Set.mem_ofPred_eq, not_forall, not_le] at hu
    obtain ⟨a, ha, h3⟩ := hu
    refine Set.mem_biUnion (Finset.mem_filter.2 ⟨Finset.mem_univ a, ha⟩) ?_
    refine h3.trans_le (le_of_eq (run_cond_congr ρ run_rk _ fun z => ?_))
    refine run_bad_congr hY s.1 rfl (fun _ _ => rfl) fun p _ => ?_
    simp only [run_mix]
    split_ifs
    · by_cases h5 : (s.1, p) = s
      · rw [h5, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne h5, Function.update_of_ne h5]
    · rfl
  have hm : MeasurableSet {x | (θ, x) ∉ run_A0 Y s} :=
    (measurable_prodMk_left (x := θ) (run_A0_meas hY s)).compl
  have h3 := (measurePreserving_fst (μ := stdGauss (Run_Ix L np n))
    (ν := mixLaw (Run_Ix L np n))).measure_preimage hm.nullMeasurableSet
  rw [← h3]
  refine (measure_mono h2).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun a ha => h1 a (Finset.mem_filter.1 ha).2).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by norm_num)]
  gcongr
  rw [ENNReal.ofReal_ofNat]
  exact_mod_cast run_touch_card s.2

/-- The acceptance set of an auxiliary square is measurable and has positive mass. -/
theorem run_Ax_meas {Y : Run_Sys L k np n κ I} (hY : Y.OK) (j : Fin (Y.C.F.N + 1)) (i : I) :
    MeasurableSet (run_Ax Y j i) ∧
      ∀ θ, stdGauss (Run_Ix L np n) {x | (θ, x) ∈ run_Ax Y j i} ≠ 0 := by
  have := run_std_prob (Run_Ix L np n)
  have := run_std_prob (Site np)
  have hgx : Measurable fun x : Run_Ix L np n → ℝ => run_gx x :=
    Measurable.of_eval fun i => Measurable.of_eval fun y => measurable_pi_apply _
  have hst := run_stEnd_meas (ι := Site np) Y.C.F j
  have hsx := (run_sx_meas hY j i).1
  have hj : (j : ℕ) ≤ Y.C.F.N := Nat.lt_succ_iff.1 j.isLt
  constructor
  · have h1 : Measurable fun q : Run_Arg L k np n κ I Y.C.F.N × (Run_Ix L np n → ℝ) =>
        Y.C.F.stEnd j (run_rd Y.C.F q.1.2 (Sum.inl (Y.C.la i))) :=
      hst.comp ((run_rd_meas Y.C.F _).comp (measurable_snd.comp measurable_fst))
    have h2 : Measurable fun q : Run_Arg L k np n κ I Y.C.F.N × (Run_Ix L np n → ℝ) =>
        Y.C.F.stEnd j (run_gx q.2) := hst.comp (hgx.comp measurable_snd)
    have h3 : Measurable fun q : Run_Arg L k np n κ I Y.C.F.N × (Run_Ix L np n → ℝ) =>
        (q.1.1, run_gx q.2) := (measurable_fst.comp measurable_fst).prodMk
      (hgx.comp measurable_snd)
    have h4 : Measurable fun q : Run_Arg L k np n κ I Y.C.F.N × (Run_Ix L np n → ℝ) =>
        Host.eDist (Y.C.F.stEnd j (run_rd Y.C.F q.1.2 (Sum.inl (Y.C.la i))))
          (Y.C.F.stEnd j (run_gx q.2)) := by
      unfold Host.eDist
      exact (Finset.measurable_sum _ fun y _ => (((measurable_pi_apply y).comp h1).sub
        ((measurable_pi_apply y).comp h2)).pow_const 2).sqrt
    have h5 : Measurable fun q : Run_Arg L k np n κ I Y.C.F.N × (Run_Ix L np n → ℝ) =>
        1 + Host.suppDist (run_sg Y j i q.1.1)
          (Y.C.F.stEnd j (run_rd Y.C.F q.1.2 (Sum.inl (Y.C.la i)))) :=
      ((run_cost_meas (run_gm np n) _ hsx (Y.C.F.stEnd j) hst).comp
        ((measurable_fst.comp measurable_fst).prodMk h1)).const_add 1
    exact (h3 hsx).inter (measurableSet_lt h4 h5)
  · intro θ
    let σ := run_sg Y j i θ.1
    let v := Y.C.F.stEnd j (run_rd Y.C.F θ.2 (Sum.inl (Y.C.la i)))
    have h1 : 0 < σ {y | Host.eDist v y < 1 + Host.suppDist σ v} := by
      rcases (run_suppDist_lt σ v (1 + Host.suppDist σ v)).1 (lt_one_add _) with h | h
      · have h2 := (run_sg_mass hY hj i θ.1).2
        rw [h.1] at h2
        exact absurd h2 (by simp)
      · exact h
    have hm : MeasurableSet {y : Site np → ℝ | Host.eDist v y < 1 + Host.suppDist σ v} := by
      refine measurableSet_lt ?_ measurable_const
      unfold Host.eDist
      exact (Finset.measurable_sum _ fun y _ =>
        (measurable_const.sub (measurable_pi_apply y)).pow_const 2).sqrt
    have h2 : σ {y | Host.eDist v y < 1 + Host.suppDist σ v} =
        run_gm np n {g | g ∈ run_sx Y j i θ.1 ∧
          Host.eDist v (Y.C.F.stEnd j g) < 1 + Host.suppDist σ v} := by
      change ((run_gm np n).restrict (run_sx Y j i θ.1)).map (Y.C.F.stEnd j) _ = _
      rw [Measure.map_apply hst hm, Measure.restrict_apply (hst hm), Set.inter_comm]
      rfl
    have h3 : MeasurePreserving (fun x : Run_Ix L np n → ℝ => run_gx x)
        (stdGauss (Run_Ix L np n)) (run_gm np n) := by
      have a1 : MeasurePreserving (fun (w : Run_Ix L np n → ℝ) (q : Fin n × Site np) =>
          w (q.1, Sum.inr q.2)) (Measure.infinitePi fun _ : Run_Ix L np n => gaussianReal 0 1)
          (Measure.infinitePi fun _ : Fin n × Site np => gaussianReal 0 1) :=
        ⟨by fun_prop, Measure.map_infinitePi_infinitePi_of_inj fun q q' h => by
          have h' := Prod.ext_iff.1 h
          exact Prod.ext h'.1 (Sum.inr.inj h'.2)⟩
      have a3 := run_curry_law.comp a1
      rw [Measure.infinitePi_eq_pi] at a3
      exact a3
    have h4 := h3.measure_preimage (s := {g | g ∈ run_sx Y j i θ.1 ∧
      Host.eDist v (Y.C.F.stEnd j g) < 1 + Host.suppDist σ v})
      ((measurable_prodMk_left hsx).inter (hst hm)).nullMeasurableSet
    rw [← h2] at h4
    exact (h4.trans_ne h1.ne')

/-! ### The choice of an accepted value -/

/-- The own variable of a position: the native vector and the retries. -/
abbrev Run_X (L np n : ℕ) : Type := (Run_Ix L np n → ℝ) × (ℕ → Run_Ix L np n → ℝ)

/-- The law of the own variable of a position. -/
abbrev run_eta (L np n : ℕ) [NeZero L] [NeZero np] : Measure (Run_X L np n) :=
  (stdGauss (Run_Ix L np n)).prod (Measure.infinitePi fun _ : ℕ =>
    (Measure.pi fun _ : Run_Ix L np n => gaussianReal 0 1))

/-- The accepted values of a position. -/
def run_Aa (Y : Run_Sys L k np n κ I) (s : Fin (Y.C.F.N + 1) × Run_Pos k I) :
    Set (Run_Arg L k np n κ I Y.C.F.N × (Run_Ix L np n → ℝ)) :=
  match s with
  | (j, Sum.inl p) => run_A1 Y (j, Sum.inl p)
  | (j, Sum.inr i) => run_Ax Y j i

/-- The choice at one position: measurable, almost surely accepted, with a law dominated by the
reference law; at a position of a primary square the native vector is kept with the bounds of
§27.3 for the displacement. -/
structure Run_RetOK (Y : Run_Sys L k np n κ I) (s : Fin (Y.C.F.N + 1) × Run_Pos k I)
    (ret : Run_Arg L k np n κ I Y.C.F.N × Run_X L np n → Run_Z L np n) : Prop where
  /-- The choice is measurable. -/
  meas : Measurable ret
  /-- The choice is accepted. -/
  acc : ∀ θ, ∀ᵐ x ∂run_eta L np n, (θ, (ret (θ, x)).1) ∈ run_Aa Y s
  /-- The law of the choice. -/
  dom : ∀ θ, (run_eta L np n).map (fun x => ret (θ, x)) ≪ run_r0 L np n
  /-- The assigned vector plus the displacement is the native vector. -/
  nat : ∀ p, s.2 = Sum.inl p → ∀ θ x q, (ret (θ, x)).2 q = x.1 q - (ret (θ, x)).1 q
  /-- The probability of a displacement. -/
  rej : ∀ p, s.2 = Sum.inl p → ∀ θ, run_eta L np n {x | (ret (θ, x)).2 ≠ 0} ≤
    ENNReal.ofReal (9 * Real.exp (-Y.Hrej / 2 ^ 19))
  /-- The exponential moment of a displacement. -/
  mom : ∀ p, s.2 = Sum.inl p → ∀ θ, ∫⁻ x, ENNReal.ofReal (Real.exp
    ((∑ q, (ret (θ, x)).2 q ^ 2) / 8)) ∂run_eta L np n ≤ ENNReal.ofReal (Host.costConst (1 / 2))

/-- Every position has a choice. -/
theorem run_ret {Y : Run_Sys L k np n κ I} (hY : Y.OK) (s : Fin (Y.C.F.N + 1) × Run_Pos k I) :
    ∃ ret, Run_RetOK Y s ret := by
  have := run_std_prob (Run_Ix L np n)
  have := run_mixLaw_prob (Run_Ix L np n)
  obtain ⟨j, p | i⟩ := s
  · obtain ⟨h1, h2⟩ := run_A1_meas hY (j, Sum.inl p)
    obtain ⟨ret, r1, r2, r3, r4, r5⟩ := retry_exists (run_A1 Y (j, Sum.inl p)) h1 fun θ => by
      have h3 : MeasurableSet {z | (θ, z) ∈ run_A1 Y (j, Sum.inl p)} := measurable_prodMk_left h1
      have h4 := prob_compl_eq_one_sub (μ := stdGauss (Run_Ix L np n)) h3.compl
      rw [compl_compl] at h4
      rw [h4]
      have h5 : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) = 1 := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num
      refine ENNReal.le_sub_of_add_le_left (measure_ne_top _ _) ?_
      rw [← h5]
      gcongr
      exact (h2 θ).trans (ENNReal.ofReal_le_ofReal hY.rej)
    have hm : Measurable fun q : Run_Arg L k np n κ I Y.C.F.N × Run_X L np n =>
        ret (q.1, q.2.1, q.2.2) := r1.comp (measurable_fst.prodMk ((measurable_fst.comp
          measurable_snd).prodMk (measurable_snd.comp measurable_snd)))
    have hm2 : Measurable fun q : Run_Arg L k np n κ I Y.C.F.N × Run_X L np n =>
        fun x => q.2.1 x - ret (q.1, q.2.1, q.2.2) x := (measurable_fst.comp measurable_snd).sub hm
    refine ⟨fun q => (ret (q.1, q.2.1, q.2.2), fun x => q.2.1 x - ret (q.1, q.2.1, q.2.2) x),
      hm.prodMk hm2, fun θ => ?_, r5, fun _ _ θ x q => rfl, fun _ _ θ => ?_, fun _ _ θ => ?_⟩
    · have h3 : MeasurableSet {x : Run_X L np n | (θ, ret (θ, x.1, x.2)) ∈
          run_A1 Y (j, Sum.inl p)} :=
        (measurable_const.prodMk (hm.comp measurable_prodMk_left)) h1
      exact (Measure.ae_prod_iff_ae_ae h3).2 (ae_of_all _ fun X => r3 θ X)
    · have h3 := (measurePreserving_fst (μ := stdGauss (Run_Ix L np n))
        (ν := Measure.infinitePi fun _ : ℕ => (Measure.pi fun _ : Run_Ix L np n =>
          gaussianReal 0 1))).measure_preimage (s := {x | (θ, x) ∉ run_A1 Y (j, Sum.inl p)})
        (measurable_prodMk_left (x := θ) h1).compl.nullMeasurableSet
      refine (measure_mono fun x hx => ?_).trans (h3.trans_le (h2 θ))
      intro hc
      refine hx (funext fun q => ?_)
      change x.1 q - ret (θ, x.1, x.2) q = 0
      rw [r2 θ x.1 x.2 hc, sub_self]
    · refine le_trans (le_of_eq (lintegral_prod _ ?_)) (r4 θ)
      have h3 := hm2.comp (measurable_prodMk_left (x := θ))
      exact (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ((Finset.measurable_sum _
        fun q _ => ((measurable_pi_apply q).comp h3).pow_const 2).div_const 8))).aemeasurable
  · obtain ⟨h1, h2⟩ := run_Ax_meas hY j i
    obtain ⟨ret, r1, r2, r3⟩ := run_retry (stdGauss (Run_Ix L np n)) (run_Ax Y j i) h1 h2
    have hp : (Measure.infinitePi fun _ : ℕ => (Measure.pi fun _ : Run_Ix L np n =>
      gaussianReal 0 1)) = Measure.infinitePi fun _ : ℕ => stdGauss (Run_Ix L np n) := rfl
    have hm : Measurable fun q : Run_Arg L k np n κ I Y.C.F.N × Run_X L np n =>
        ret (q.1, q.2.2) := r1.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    refine ⟨fun q => (ret (q.1, q.2.2), 0), hm.prodMk measurable_const, fun θ => ?_, fun θ => ?_,
      fun p h => absurd h Sum.inr_ne_inl, fun p h => absurd h Sum.inr_ne_inl,
      fun p h => absurd h Sum.inr_ne_inl⟩
    · exact (measurePreserving_snd (μ := stdGauss (Run_Ix L np n))
        (ν := Measure.infinitePi fun _ : ℕ => stdGauss (Run_Ix L np n))).quasiMeasurePreserving.ae
          (r2 θ)
    · have a1 : (fun x : Run_X L np n => ((ret (θ, x.2), 0) : Run_Z L np n)) =
          (fun y => (y, 0)) ∘ (fun s => ret (θ, s)) ∘ Prod.snd := rfl
      have m1 : Measurable fun s : ℕ → Run_Ix L np n → ℝ => ret (θ, s) :=
        r1.comp measurable_prodMk_left
      have m2 : Measurable fun y : Run_Ix L np n → ℝ => ((y, 0) : Run_Z L np n) :=
        measurable_id.prodMk measurable_const
      change (run_eta L np n).map (fun x : Run_X L np n =>
        ((ret (θ, x.2), 0) : Run_Z L np n)) ≪ _
      rw [a1, ← Measure.map_map m2 (m1.comp measurable_snd), ← Measure.map_map m1 measurable_snd]
      have a2 : (run_eta L np n).map Prod.snd = Measure.infinitePi fun _ : ℕ =>
          stdGauss (Run_Ix L np n) := measurePreserving_snd.map_eq
      rw [a2]
      refine ((r3 θ).map m2).trans ?_
      refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
      rw [Measure.map_apply m2 hA]
      have h3 := Measure.measure_ae_null_of_prod_null h0
      have h4 := (Measure.prod_apply_symm (μ := stdGauss (Run_Ix L np n))
        (ν := mixLaw (Run_Ix L np n)) hA).symm.trans h0
      rw [lintegral_eq_zero_iff (measurable_measure_prodMk_right hA)] at h4
      have h5 : (2 : ℝ≥0∞)⁻¹ • Measure.dirac (0 : Run_Ix L np n → ℝ) ≤
          mixLaw (Run_Ix L np n) := Measure.le_add_right le_rfl
      have h6 := ae_mono h5 h4
      have h7 : ∀ᵐ y ∂Measure.dirac (0 : Run_Ix L np n → ℝ),
          stdGauss (Run_Ix L np n) ((fun x => (x, y)) ⁻¹' A) = 0 := by
        have h8 := ae_iff.1 h6
        rw [smul_apply, smul_eq_mul, mul_eq_zero] at h8
        exact ae_iff.2 (h8.resolve_left (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top))
      exact (ae_dirac_iff ((measurable_measure_prodMk_right hA) (measurableSet_singleton 0))).1 h7

end Anderson2D.Assign
