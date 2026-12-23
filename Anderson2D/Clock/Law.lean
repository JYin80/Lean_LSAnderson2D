module

public import Anderson2D.Clock.Space

/-!
# Laws of the contact clocks at the nodes

The law of the rung set at a node, the law of the closure node indices (rate-one clocks rounded up
to the nodes), and the lower tail of the number of open copies of one mark.

The clocks are those of the independent clock, §37.2.1 [step:SC1].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal Classical

noncomputable section

namespace Anderson2D.Clock

open Anderson2D.Grid

variable {m n : ℕ} {ι : Type*} [Fintype ι]

/-! ### Node times -/

/-- The node time `s_j` is the grid time of index `min j n`. -/
private theorem law_clockTime_eq (g : GridNodes n) (j : ℕ) :
    clockTime g j = g.time ⟨min j n, Nat.lt_succ_of_le (min_le_right _ _)⟩ := by
  unfold clockTime
  split_ifs with hj
  · exact congrArg g.time (Fin.ext (min_eq_left hj).symm)
  · exact congrArg g.time (Fin.ext (min_eq_right (not_le.1 hj).le).symm)

/-- The node times do not decrease. -/
private theorem law_clockTime_mono (g : GridNodes n) : Monotone (clockTime g) := by
  intro i j hij
  rw [law_clockTime_eq, law_clockTime_eq]
  exact g.strictMono.monotone (min_le_min hij le_rfl)

/-- The first node time is `0`. -/
private theorem law_clockTime_zero (g : GridNodes n) : clockTime g 0 = 0 := by
  rw [law_clockTime_eq, ← g.time_zero]
  exact congrArg g.time (Fin.ext (Nat.zero_min n))

/-- The node times are nonnegative. -/
private theorem law_clockTime_nonneg (g : GridNodes n) (j : ℕ) : 0 ≤ clockTime g j :=
  (law_clockTime_zero g).symm.le.trans (law_clockTime_mono g j.zero_le)

/-- The node times are frozen at `s_n`. -/
private theorem law_clockTime_min (g : GridNodes n) (j : ℕ) :
    clockTime g (min j n) = clockTime g j := by
  rw [law_clockTime_eq, law_clockTime_eq g j]
  exact congrArg g.time (Fin.ext (by simp))

/-! ### The coins of the steps -/

omit [Fintype ι] in
/-- The coins of the steps `0, …, n − 1`, one row per copy. -/
def law_coins (ω : ClockSpace ι n m) (a : Fin m) (i : Fin n) : Bool := (ω.1 i.succ).1 a

omit [Fintype ι] in
/-- The coins are measurable functions of the sample point. -/
private theorem law_coins_measurable :
    Measurable (law_coins : ClockSpace ι n m → Fin m → Fin n → Bool) :=
  measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun i =>
    (measurable_pi_apply a).comp
      (measurable_fst.comp ((measurable_pi_apply i.succ).comp measurable_fst))

omit [Fintype ι] in
/-- The coin of step `i` is the row entry before the last node, and does not fire after it. -/
private theorem law_coin (ω : ClockSpace ι n m) (i : ℕ) (a : Fin m) :
    clockCoin ω i a = if h : i < n then law_coins ω a ⟨i, h⟩ else false := by
  unfold clockCoin clockSeedAt
  by_cases h : i < n
  · rw [dite_eq_left h, dite_eq_left (Nat.succ_lt_succ h)]
    rfl
  · rw [dite_eq_right h, dite_eq_right (by omega)]

/-- The law of the coins of one copy: independent over the steps, closing over step `i` with
probability `1 − e^{−h_i}`. -/
def law_row (g : GridNodes n) : Measure (Fin n → Bool) :=
  Measure.pi fun i : Fin n => bernoulliMeasure true false (clockProb (clockStep g i))

/-- The law of the coins of one copy is a probability measure. -/
instance law_row_isProb (g : GridNodes n) : IsProbabilityMeasure (law_row g) := by
  unfold law_row; infer_instance

/-- The rows of coins are independent over the copies. -/
private theorem law_coins_map (g : GridNodes n) (ν : Fin m → Measure ℝ)
    [∀ a, IsProbabilityMeasure (ν a)] :
    (clockMeasure (ι := ι) g ν).map law_coins = Measure.pi fun _ : Fin m => law_row g := by
  have : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  refine Measure.ext_of_singleton fun c => ?_
  rw [Measure.map_apply law_coins_measurable (measurableSet_singleton c)]
  set T : Fin (n + 1) → Fin m → Set Bool := fun k a =>
    Fin.cases (motive := fun _ => Set Bool) Set.univ (fun i => {c a i}) k with hT
  have hpre : (law_coins ⁻¹' {c} : Set (ClockSpace ι n m)) =
      Prod.fst ⁻¹' Set.univ.pi fun k => Prod.fst ⁻¹' Set.univ.pi (T k) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ_pi]
    constructor
    · rintro rfl k a
      refine Fin.cases ?_ (fun i => ?_) k
      · trivial
      · simp [hT, law_coins]
    · intro h
      funext a i
      simpa [hT, law_coins] using h i.succ a
  have hbox : ∀ k, MeasurableSet (Prod.fst ⁻¹' Set.univ.pi (T k) : Set (ClockSeed m)) :=
    fun k => measurable_fst MeasurableSet.of_discrete
  have hfac : ∀ k, clockSeedLaw g ν k (Prod.fst ⁻¹' Set.univ.pi (T k)) =
      ∏ a, bernoulliMeasure true false
        (clockProb (if (k : ℕ) = 0 then 0 else clockStep g ((k : ℕ) - 1))) (T k a) := by
    intro k
    unfold clockSeedLaw
    rw [(measurePreserving_fst (ν := Measure.pi ν)).measure_preimage
      MeasurableSet.of_discrete.nullMeasurableSet, Measure.pi_pi]
  rw [hpre]
  unfold clockMeasure gridMeasure
  rw [(measurePreserving_fst (μ := Measure.pi (clockSeedLaw g ν))).measure_preimage
      (MeasurableSet.univ_pi hbox).nullMeasurableSet, Measure.pi_pi,
    Finset.prod_congr rfl fun k _ => hfac k, Fin.prod_univ_succ, Measure.pi_singleton]
  have h0 : ∏ a, bernoulliMeasure true false
      (clockProb (if ((0 : Fin (n + 1)) : ℕ) = 0 then 0
        else clockStep g (((0 : Fin (n + 1)) : ℕ) - 1))) (T 0 a) = 1 :=
    Finset.prod_eq_one fun a _ => by simp [hT]
  simp only [law_row, Measure.pi_singleton]
  rw [h0, one_mul, Finset.prod_comm]
  simp only [hT, Fin.cases_succ, Fin.val_succ, Nat.add_one_ne_zero, ite_false,
    add_tsub_cancel_right]

/-! ### Open copies -/

/-- The rows of coins of a copy that is open at node `j`. -/
def law_open (n j : ℕ) : Set (Fin n → Bool) := {r | ∀ i : Fin n, (i : ℕ) < j → r i = false}

omit [Fintype ι] in
/-- A copy is in the rung set at node `j` exactly when its row is not open at `j`. -/
private theorem law_mem_rung (ω : ClockSpace ι n m) (j : ℕ) (a : Fin m) :
    a ∈ clockRung ω j ↔ law_coins ω a ∉ law_open n j := by
  simp only [clockRung, mem_filter, mem_univ, true_and, law_open, Set.mem_ofPred_eq,
    not_forall, Bool.not_eq_false]
  constructor
  · rintro ⟨i, hi, hc⟩
    rw [law_coin] at hc
    split_ifs at hc with h
    exact ⟨⟨i, h⟩, hi, hc⟩
  · rintro ⟨i, hi, hc⟩
    exact ⟨i, hi, by rw [law_coin, dite_eq_left i.isLt]; exact hc⟩

omit [Fintype ι] in
/-- The event `{A_j = A}` in terms of the rows of coins. -/
private theorem law_rung_preimage (j : ℕ) (A : Finset (Fin m)) :
    {ω : ClockSpace ι n m | clockRung ω j = A} =
      law_coins ⁻¹' Set.univ.pi fun a => if a ∈ A then (law_open n j)ᶜ else law_open n j := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi, Finset.ext_iff, law_mem_rung]
  refine forall_congr' fun a => ?_
  by_cases ha : a ∈ A
  · simp [ha]
  · simp [ha]

/-- One copy is open at node `j` with probability `e^{−s_j}`. -/
private theorem law_row_open (g : GridNodes n) (j : ℕ) :
    (law_row g).real (law_open n j) = Real.exp (-clockTime g j) := by
  have hset : law_open n j =
      Set.univ.pi fun i : Fin n => if (i : ℕ) < j then {false} else Set.univ := by
    ext r
    simp only [law_open, Set.mem_ofPred_eq, Set.mem_univ_pi]
    refine forall_congr' fun i => ?_
    by_cases h : (i : ℕ) < j <;> simp [h]
  have hprob : ∀ i : ℕ, (clockProb (clockStep g i) : ℝ) = 1 - Real.exp (-clockStep g i) := by
    intro i
    have h0 : 0 ≤ clockStep g i := sub_nonneg.2 (law_clockTime_mono g i.le_succ)
    have h1 : Real.exp (-clockStep g i) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 h0)
    have h2 := (Real.exp_pos (-clockStep g i)).le
    unfold clockProb
    rw [Set.projIcc_of_mem zero_le_one ⟨by linarith, by linarith⟩]
  have hfac : ∀ i : Fin n, (bernoulliMeasure true false (clockProb (clockStep g i))).real
      (if (i : ℕ) < j then {false} else Set.univ) =
        if (i : ℕ) < j then Real.exp (-clockStep g i) else 1 := by
    intro i
    split_ifs
    · rw [bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton _) (by simp) rfl,
        hprob, sub_sub_cancel]
    · exact probReal_univ
  rw [hset, law_row, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  simp only [← measureReal_def]
  rw [Finset.prod_congr rfl fun i _ => hfac i,
    Fin.prod_univ_eq_prod_range (fun i => if i < j then Real.exp (-clockStep g i) else 1) n,
    ← Finset.prod_filter]
  have hfil : (range n).filter (· < j) = range (min j n) := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  rw [hfil, ← Real.exp_sum, sum_neg_distrib]
  unfold clockStep
  rw [sum_range_sub (clockTime g), law_clockTime_zero, sub_zero, law_clockTime_min]

/-! ### The laws at the nodes -/

/-- Law of the rung set at a node, `(1 − e^{−s_j})^{|A|} e^{−s_j(m − |A|)}`. -/
theorem clockRung_law (g : GridNodes n) (ν : Fin m → Measure ℝ)
    [∀ a, IsProbabilityMeasure (ν a)] (j : ℕ) (A : Finset (Fin m)) :
    clockMeasure (ι := ι) g ν {ω | clockRung ω j = A} =
      ENNReal.ofReal ((1 - Real.exp (-clockTime g j)) ^ A.card *
        Real.exp (-clockTime g j) ^ (m - A.card)) := by
  rw [law_rung_preimage j A,
    ← Measure.map_apply law_coins_measurable MeasurableSet.of_discrete, law_coins_map g ν,
    Measure.pi_pi]
  have hfac : ∀ a : Fin m, law_row g (if a ∈ A then (law_open n j)ᶜ else law_open n j) =
      ENNReal.ofReal (if a ∈ A then 1 - Real.exp (-clockTime g j)
        else Real.exp (-clockTime g j)) := by
    intro a
    rw [← ofReal_measureReal]
    split_ifs
    · rw [probReal_compl_eq_one_sub MeasurableSet.of_discrete, law_row_open]
    · rw [law_row_open]
  have h1 : Real.exp (-clockTime g j) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (law_clockTime_nonneg g j))
  have h0 : ∀ a : Fin m, 0 ≤ (if a ∈ A then 1 - Real.exp (-clockTime g j)
      else Real.exp (-clockTime g j)) := by
    intro a
    split_ifs
    · exact sub_nonneg.2 h1
    · exact (Real.exp_pos _).le
  have hcompl : univ.filter (fun a => a ∉ A) = Aᶜ := by
    ext a
    simp
  rw [Finset.prod_congr rfl fun a _ => hfac a,
    ← ENNReal.ofReal_prod_of_nonneg fun a _ => h0 a, Finset.prod_ite, prod_const, prod_const,
    filter_univ_mem, hcompl, card_compl, Fintype.card_fin]

/-- Count event at a node: among the copies `S` of one mark, fewer than
`|S| e^{−s_j}/2` are open with probability at most `exp(−|S| e^{−s_j}/8)`. -/
theorem clock_count_tail (g : GridNodes n) (ν : Fin m → Measure ℝ)
    [∀ a, IsProbabilityMeasure (ν a)] (S : Finset (Fin m)) (j : ℕ) :
    clockMeasure (ι := ι) g ν
        {ω | ((S \ clockRung ω j).card : ℝ) ≤ S.card * Real.exp (-clockTime g j) / 2} ≤
      ENNReal.ofReal (Real.exp (-(S.card * Real.exp (-clockTime g j) / 8))) := by
  set p := Real.exp (-clockTime g j) with hp
  have hp0 : 0 ≤ p := (Real.exp_pos _).le
  have hp1 : p ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (law_clockTime_nonneg g j))
  set T : Finset (Finset (Fin m)) :=
    univ.filter fun A => ((S \ A).card : ℝ) ≤ S.card * p / 2 with hT
  have hev : {ω : ClockSpace ι n m | ((S \ clockRung ω j).card : ℝ) ≤ S.card * p / 2} =
      (fun ω => clockRung ω j) ⁻¹' (T : Set (Finset (Fin m))) := by
    ext ω
    simp [hT]
  have hmeas : ∀ A ∈ T,
      MeasurableSet ((fun ω : ClockSpace ι n m => clockRung ω j) ⁻¹' {A}) := by
    intro A _
    have h : (fun ω : ClockSpace ι n m => clockRung ω j) ⁻¹' {A} =
        {ω | clockRung ω j = A} := rfl
    rw [h, law_rung_preimage]
    exact law_coins_measurable MeasurableSet.of_discrete
  have hlaw : ∀ A : Finset (Fin m),
      clockMeasure (ι := ι) g ν ((fun ω => clockRung ω j) ⁻¹' {A}) =
        ENNReal.ofReal ((1 - p) ^ A.card * p ^ (m - A.card)) := fun A =>
    clockRung_law g ν j A
  have hnn : ∀ A : Finset (Fin m), 0 ≤ (1 - p) ^ A.card * p ^ (m - A.card) := fun A =>
    mul_nonneg (pow_nonneg (sub_nonneg.2 hp1) _) (pow_nonneg hp0 _)
  rw [hev, ← sum_measure_preimage_singleton T hmeas,
    Finset.sum_congr rfl fun A _ => hlaw A, ← ENNReal.ofReal_sum_of_nonneg fun A _ => hnn A]
  refine ENNReal.ofReal_le_ofReal ?_
  set E := Real.exp (Real.log 2 * (S.card * p / 2)) with hE
  have hhalf : ∀ k : ℕ, Real.exp (Real.log 2 * (S.card * p / 2)) * (1 / 2) ^ k =
      Real.exp (Real.log 2 * (S.card * p / 2 - k)) := by
    intro k
    have h : (1 / 2 : ℝ) ^ k = Real.exp (-(k * Real.log 2)) := by
      rw [Real.exp_neg, Real.exp_natCast_mul, Real.exp_log two_pos, one_div, inv_pow]
    rw [h, ← Real.exp_add]
    congr 1
    ring
  have hterm : ∀ A ∈ T, (1 - p) ^ A.card * p ^ (m - A.card) ≤
      E * ((1 / 2) ^ (S \ A).card * ((1 - p) ^ A.card * p ^ (m - A.card))) := by
    intro A hA
    have hle : ((S \ A).card : ℝ) ≤ S.card * p / 2 := (mem_filter.1 hA).2
    have h1 : 1 ≤ E * (1 / 2) ^ (S \ A).card := by
      rw [hE, hhalf]
      exact Real.one_le_exp (mul_nonneg (Real.log_nonneg one_le_two) (sub_nonneg.2 hle))
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (hnn A) h1
  have hsum : ∑ A : Finset (Fin m), (1 / 2 : ℝ) ^ (S \ A).card *
      ((1 - p) ^ A.card * p ^ (m - A.card)) = (1 - p / 2) ^ S.card := by
    have hprod : ∀ A : Finset (Fin m), (1 / 2 : ℝ) ^ (S \ A).card *
        ((1 - p) ^ A.card * p ^ (m - A.card)) =
        (∏ _a ∈ A, (1 - p)) * ∏ a ∈ univ \ A, p * (if a ∈ S then 1 / 2 else 1) := by
      intro A
      have hfil : (univ \ A).filter (fun a => a ∈ S) = S \ A := by
        ext a
        simp [and_comm]
      rw [prod_const, prod_mul_distrib, prod_const, prod_ite, prod_const, prod_const_one, mul_one,
        hfil, card_sdiff_of_subset (subset_univ A), card_univ, Fintype.card_fin]
      ring
    have hfac : ∀ a : Fin m, 1 - p + p * (if a ∈ S then 1 / 2 else 1) =
        if a ∈ S then 1 - p / 2 else 1 := by
      intro a
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun A _ => hprod A, ← powerset_univ, ← Finset.prod_add,
      Finset.prod_congr rfl fun a _ => hfac a, prod_ite_mem, univ_inter, prod_const]
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  calc ∑ A ∈ T, (1 - p) ^ A.card * p ^ (m - A.card)
      ≤ ∑ A ∈ T, E * ((1 / 2) ^ (S \ A).card * ((1 - p) ^ A.card * p ^ (m - A.card))) :=
        sum_le_sum hterm
    _ ≤ ∑ A, E * ((1 / 2) ^ (S \ A).card * ((1 - p) ^ A.card * p ^ (m - A.card))) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ T) fun A _ _ =>
          mul_nonneg hE0 (mul_nonneg (pow_nonneg (by norm_num) _) (hnn A))
    _ = E * (1 - p / 2) ^ S.card := by rw [← mul_sum, hsum]
    _ ≤ E * Real.exp (-(p / 2)) ^ S.card :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg _) _) hE0
    _ ≤ Real.exp (-(S.card * p / 8)) := by
        rw [hE, ← Real.exp_natCast_mul, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have hlog : Real.log 2 ≤ 3 / 4 := by
          rw [Real.log_le_iff_le_exp two_pos]
          exact le_trans (by norm_num) (Real.quadratic_le_exp_of_nonneg (by norm_num))
        have hμ : (0 : ℝ) ≤ S.card * p := mul_nonneg (Nat.cast_nonneg _) hp0
        have hmul := mul_le_mul_of_nonneg_right hlog hμ
        linarith

end Anderson2D.Clock
