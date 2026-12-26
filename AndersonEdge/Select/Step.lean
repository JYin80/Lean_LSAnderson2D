module

public import Anderson2D.Assign.RunAcc
public import Anderson2D.Assign.RunProc
public import Anderson2D.Assign.RunPos
public import Anderson2D.Assign.Retry

/-!
# One position of the assignment

§32.3 [sub:admission-4]: a test of a stage is read by the endpoints and bridges of nine tiles and by
the private sites of its square, and a position is read by at most nine tests. The acceptable set of
a position keeps the conditional failure of each test below a threshold.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Assign

noncomputable section

namespace AndersonEdge

variable {L k np n : ℕ} [NeZero L] [NeZero np] [NeZero k]

/-- The assigned values and displacements of all positions of all stages, for the assignment without
auxiliary squares, §32.3 [sub:admission-4]. -/
abbrev SelSt (L k np n N : ℕ) : Type := Run_St L k np n Empty N

/-- The state `w` before the stage `j`, continued by `z`. -/
def spliceSt {N : ℕ} (j : ℕ) (w z : SelSt L k np n N) : SelSt L k np n N :=
  fun s => if (s.1 : ℕ) < j then w s else z s

/-- A family of tests of §32.3 [sub:admission-4]: the set `B j a` of the states that fail the test
of the square of `a` at the stage `j`. A test reads the earlier stages, and of its own stage the
assigned values of the positions that touch the square. Given a past that has passed, it fails with
probability at most `e^{−H}`. -/
structure SelTests (F : Fr n) (H : ℝ) (B : Fin (F.N + 1) → Tl k → Set (SelSt L k np n F.N)) :
    Prop where
  /-- The tests are measurable. -/
  meas : ∀ j a, MeasurableSet (B j a)
  /-- What a test reads. -/
  reads : ∀ j a (z z' : SelSt L k np n F.N), (∀ s, s.1 < j → z s = z' s) →
    (∀ p, run_touch a p → (z (j, p)).1 = (z' (j, p)).1) → (z ∈ B j a ↔ z' ∈ B j a)
  /-- The failure, given a past that has passed all earlier tests. -/
  rate : ∀ j, ∀ᵐ w ∂run_ref L k np n Empty F.N, (∀ i < j, ∀ a, w ∉ B i a) → ∀ a,
    run_ref L k np n Empty F.N {z | spliceSt j w z ∈ B j a} ≤ ENNReal.ofReal (Real.exp (-H))

/-- The conditional failure of the test `B j a` when the positions of rank below `t` are those of
`w`, §32.3 [sub:admission-4]. -/
def selCond {F : Fr n} (B : Fin (F.N + 1) → Tl k → Set (SelSt L k np n F.N)) (j : Fin (F.N + 1))
    (a : Tl k) (t : ℕ) (w : SelSt L k np n F.N) : ENNReal :=
  run_cond (fun _ => run_r0 L np n) run_rk t (B j a) w

/-- The acceptable values of the position `s` after the past `w`, §32.3 [sub:admission-4]: each test
that reads the position keeps its conditional failure at most `e^{−H/2^l}`, where `l` counts the
positions of the stage read by the test up to `s`. -/
def selAcc {F : Fr n} (H : ℝ) (B : Fin (F.N + 1) → Tl k → Set (SelSt L k np n F.N))
    (s : Fin (F.N + 1) × Run_Pos k Empty) : Set (SelSt L k np n F.N × (Run_Ix L np n → ℝ)) :=
  open Classical in {q | ∀ a, run_touch a s.2 →
    selCond B s.1 a (run_rk s + 1) (Function.update q.1 s (q.2, 0)) ≤
      ENNReal.ofReal (Real.exp (-(H / 2 ^ run_cnt (I := Empty) s.1 a (run_rk s + 1))))}

omit [NeZero L] [NeZero np] [NeZero k] in
/-- The mixture up to the start of the stage `j` is the splice at `j`. -/
private theorem step_mix_start {N : ℕ} (j : ℕ) (w z : SelSt L k np n N) :
    run_mix run_rk (j * run_len k Empty) w z = spliceSt j w z := by
  funext s
  have h1 := run_rk_mem (I := Empty) s
  have h2 : run_rk s < j * run_len k Empty ↔ (s.1 : ℕ) < j := by
    constructor
    · intro h
      by_contra hc
      have := Nat.mul_le_mul_right (run_len k Empty) (not_lt.1 hc)
      omega
    · intro h
      have := Nat.mul_le_mul_right (run_len k Empty) (Nat.succ_le_of_lt h)
      rw [Nat.succ_eq_add_one] at this
      omega
  exact if_congr h2 rfl rfl

omit [NeZero L] [NeZero np] [NeZero k] in
/-- One step of the time does not change a coordinate of another rank. -/
private theorem step_mix_later {N : ℕ} {t : ℕ} {s : Fin (N + 1) × Run_Pos k Empty}
    (h : run_rk s ≠ t) (w z : SelSt L k np n N) :
    run_mix run_rk (t + 1) w z s = run_mix run_rk t w z s := by
  have h1 : run_rk s < t + 1 ↔ run_rk s < t := by omega
  exact if_congr h1 rfl rfl

omit [NeZero L] [NeZero np] [NeZero k] in
/-- An updated past does not change the mixture at another position. -/
private theorem step_mix_ne {N : ℕ} {t : ℕ} {s s' : Fin (N + 1) × Run_Pos k Empty} (h : s' ≠ s)
    (w z : SelSt L k np n N) (u : Run_Z L np n) :
    run_mix run_rk t (Function.update w s u) z s' = run_mix run_rk t w z s' := by
  simp only [run_mix, Function.update_of_ne h]

omit [NeZero L] [NeZero np] [NeZero k] in
/-- The mixture at an updated position of the past is the new value. -/
private theorem step_mix_self {N : ℕ} {t : ℕ} {s : Fin (N + 1) × Run_Pos k Empty}
    (h : run_rk s < t) (w z : SelSt L k np n N) (u : Run_Z L np n) :
    run_mix run_rk t (Function.update w s u) z s = u := by
  simp only [run_mix, h, ite_true, Function.update_self]

omit [NeZero L] [NeZero np] [NeZero k] in
/-- After the update of the position `s`, the mixture reads the past at the earlier ranks only. -/
private theorem step_mix_past {N : ℕ} (s : Fin (N + 1) × Run_Pos k Empty) (u : Run_Z L np n)
    {w w' : SelSt L k np n N} (h : ∀ s', run_rk s' < run_rk s → w s' = w' s')
    (z : SelSt L k np n N) :
    run_mix run_rk (run_rk s + 1) (Function.update w s u) z =
      run_mix run_rk (run_rk s + 1) (Function.update w' s u) z := by
  funext s'
  by_cases e : s' = s
  · rw [e, step_mix_self (Nat.lt_succ_self _), step_mix_self (Nat.lt_succ_self _)]
  · rw [step_mix_ne e, step_mix_ne e]
    have h1 : run_rk s' ≠ run_rk s := fun e' => e (run_rk_inj e')
    by_cases h2 : run_rk s' < run_rk s + 1
    · simp only [run_mix, h2, ite_true]
      exact h s' (by omega)
    · simp only [run_mix, h2, ite_false]

/-- The conditional failure does not read the displacement of a position of the stage of the test,
§32.3 [sub:admission-4]. -/
private theorem step_cond_disp {F : Fr n} {H : ℝ}
    {B : Fin (F.N + 1) → Tl k → Set (SelSt L k np n F.N)} (hB : SelTests F H B)
    (s : Fin (F.N + 1) × Run_Pos k Empty) (a : Tl k) {t : ℕ} (ht : run_rk s < t)
    (w : SelSt L k np n F.N) {u u' : Run_Z L np n} (h : u.1 = u'.1) :
    selCond B s.1 a t (Function.update w s u) = selCond B s.1 a t (Function.update w s u') := by
  refine run_cond_congr _ _ _ fun z => hB.reads s.1 a _ _ (fun s' hs' => ?_) fun q _ => ?_
  · have e : s' ≠ s := fun e => by
      rw [e] at hs'
      exact lt_irrefl _ hs'
    rw [step_mix_ne e, step_mix_ne e]
  · by_cases e : (s.1, q) = s
    · rw [e, step_mix_self ht, step_mix_self ht]
      exact h
    · rw [step_mix_ne e, step_mix_ne e]

/-- The conditional failures and the acceptable sets are measurable, and they read the past of the
position. -/
theorem selAcc_meas {F : Fr n} {H : ℝ} {B : Fin (F.N + 1) → Tl k → Set (SelSt L k np n F.N)}
    (hB : SelTests F H B) (s : Fin (F.N + 1) × Run_Pos k Empty) : MeasurableSet (selAcc H B s) ∧
      (∀ a t, Measurable (selCond B s.1 a t)) ∧
      ∀ (w w' : SelSt L k np n F.N) (x : Run_Ix L np n → ℝ),
        (∀ s', run_rk s' < run_rk s → w s' = w' s') →
          ((w, x) ∈ selAcc H B s ↔ (w', x) ∈ selAcc H B s) := by
  classical
  have hc : ∀ a t, Measurable (selCond B s.1 a t) := by
    intro a t
    have h1 := run_cond_meas (Θ := Unit)
      (fun _ : Fin (F.N + 1) × Run_Pos k Empty => run_r0 L np n) run_rk t
      (B := fun _ => B s.1 a) (measurable_snd (hB.meas s.1 a))
    exact h1.comp ((measurable_const (a := ())).prodMk measurable_id)
  refine ⟨?_, hc, fun w w' x h => ?_⟩
  · unfold selAcc
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun _ => ?_
    have h2 : Measurable fun q : SelSt L k np n F.N × (Run_Ix L np n → ℝ) =>
        Function.update q.1 s ((q.2, 0) : Run_Z L np n) :=
      (run_pi_update (fun _ : Fin (F.N + 1) × Run_Pos k Empty => run_r0 L np n)
        s).measurable.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
    exact measurableSet_le ((hc a _).comp h2) measurable_const
  · have e : ∀ a, selCond B s.1 a (run_rk s + 1) (Function.update w s (x, 0)) =
        selCond B s.1 a (run_rk s + 1) (Function.update w' s (x, 0)) := fun a =>
      run_cond_congr _ _ _ fun z => by rw [step_mix_past s (x, 0) h z]
    simp only [selAcc, Set.mem_ofPred_eq, e]

/-- The forbidden mass of a position, §32.3 [sub:admission-4]: when the thresholds hold before the
position, its rejection has probability at most `9e^{−H/2^{19}}`, which is `1/4` for
`H_rej = 2^{19} log 36`. -/
theorem sel_mass (hk : 4 ≤ k) {F : Fr n} {H : ℝ} (hH : 0 ≤ H)
    {B : Fin (F.N + 1) → Tl k → Set (SelSt L k np n F.N)} (hB : SelTests F H B)
    (s : Fin (F.N + 1) × Run_Pos k Empty) (w : SelSt L k np n F.N)
    (h : ∀ a, run_touch a s.2 → selCond B s.1 a (run_rk s) w ≤
      ENNReal.ofReal (Real.exp (-(H / 2 ^ run_cnt (I := Empty) s.1 a (run_rk s))))) :
    stdGauss (Run_Ix L np n) {x | (w, x) ∉ selAcc H B s} ≤
      ENNReal.ofReal (9 * Real.exp (-H / 2 ^ 19)) := by
  classical
  have := run_std_prob (Run_Ix L np n)
  have := run_mixLaw_prob (Run_Ix L np n)
  let ρ : Fin (F.N + 1) × Run_Pos k Empty → Measure (Run_Z L np n) := fun _ => run_r0 L np n
  let hh : Tl k → ℝ := fun a => H / 2 ^ run_cnt (I := Empty) s.1 a (run_rk s + 1)
  -- the values of the position that break the threshold of one square
  let U : Tl k → Set (Run_Z L np n) := fun a => {u | ENNReal.ofReal (Real.exp (-hh a)) <
    run_cond ρ run_rk (run_rk s + 1) (B s.1 a) (Function.update w s u)}
  have h1 : ∀ a, run_touch a s.2 → run_r0 L np n (U a) ≤
      ENNReal.ofReal (Real.exp (-H / 2 ^ 19)) := by
    intro a ha
    have h2 := run_cond_markov ρ run_rk_inj s (B := B s.1 a) (hB.meas s.1 a) w (hh a) (by
      refine (h a ha).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg ?_)))
      have h3 := run_cnt_succ s ha
      have h4 : (2 : ℝ) ^ (run_cnt (I := Empty) s.1 a (run_rk s) + 1) ≤
          2 ^ run_cnt (I := Empty) s.1 a (run_rk s + 1) := pow_le_pow_right₀ (by norm_num) h3
      calc 2 * hh a ≤ 2 * (H / 2 ^ (run_cnt (I := Empty) s.1 a (run_rk s) + 1)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hH (by positivity) h4)
              (by norm_num)
        _ = _ := by
          rw [pow_succ]
          field_simp)
    refine h2.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    rw [neg_div]
    refine neg_le_neg (div_le_div_of_nonneg_left hH (by positivity) ?_)
    exact pow_le_pow_right₀ (by norm_num) ((run_cnt_le s.1 a _).trans (by norm_num))
  have h2 : (Prod.fst ⁻¹' {x | (w, x) ∉ selAcc H B s} : Set (Run_Z L np n)) ⊆
      ⋃ a ∈ Finset.univ.filter fun a : Tl k => run_touch a s.2, U a := by
    intro u hu
    simp only [Set.mem_preimage, selAcc, Set.mem_ofPred_eq, not_forall, not_le] at hu
    obtain ⟨a, ha, h3⟩ := hu
    refine Set.mem_biUnion (Finset.mem_filter.2 ⟨Finset.mem_univ a, ha⟩) ?_
    have e : selCond B s.1 a (run_rk s + 1) (Function.update w s (u.1, 0)) =
        selCond B s.1 a (run_rk s + 1) (Function.update w s u) :=
      step_cond_disp hB s a (Nat.lt_succ_self _) w rfl
    exact h3.trans_eq e
  have hm : MeasurableSet {x | (w, x) ∉ selAcc H B s} :=
    (measurable_prodMk_left (x := w) (selAcc_meas hB s).1).compl
  have h3 := (measurePreserving_fst (μ := stdGauss (Run_Ix L np n))
    (ν := mixLaw (Run_Ix L np n))).measure_preimage hm.nullMeasurableSet
  rw [← h3]
  refine (measure_mono h2).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun a ha => h1 a (Finset.mem_filter.1 ha).2).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by norm_num)]
  gcongr
  rw [ENNReal.ofReal_ofNat]
  exact_mod_cast run_touch_card s.2

/-- When every position of a stage is accepted and the failure at the start of the stage is at most
`e^{−H}`, no test of the stage fails, §32.3 [sub:admission-4]. -/
theorem sel_stage (hk : 4 ≤ k) {F : Fr n} {H : ℝ} (hH : 0 < H)
    {B : Fin (F.N + 1) → Tl k → Set (SelSt L k np n F.N)} (hB : SelTests F H B) (j : Fin (F.N + 1))
    (z : SelSt L k np n F.N)
    (h0 : ∀ a, run_ref L k np n Empty F.N {z' | spliceSt j z z' ∈ B j a} ≤
      ENNReal.ofReal (Real.exp (-H)))
    (hacc : ∀ p, (∀ a, run_touch a p → selCond B j a (run_rk (j, p)) z ≤ ENNReal.ofReal
        (Real.exp (-(H / 2 ^ run_cnt (I := Empty) j a (run_rk (j, p)))))) →
      (z, (z (j, p)).1) ∈ selAcc H B (j, p)) : ∀ a, z ∉ B j a := by
  classical
  have hlo : ∀ p : Run_Pos k Empty, (j : ℕ) * run_len k Empty ≤ run_rk (j, p) := fun p =>
    (run_rk_mem (j, p)).1
  have hup : ∀ p : Run_Pos k Empty, run_rk (j, p) < ((j : ℕ) + 1) * run_len k Empty := fun p =>
    (run_rk_mem (j, p)).2
  have hpast : ∀ s : Fin (F.N + 1) × Run_Pos k Empty, s.1 < j →
      run_rk s < (j : ℕ) * run_len k Empty := fun s hs =>
    (run_rk_mem s).2.trans_le (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (Fin.lt_def.1 hs)))
  have hstep : (j : ℕ) * run_len k Empty ≤ ((j : ℕ) + 1) * run_len k Empty :=
    Nat.mul_le_mul_right _ (Nat.le_succ _)
  -- the thresholds hold at every time of the stage
  have key : ∀ t, (j : ℕ) * run_len k Empty ≤ t → t ≤ ((j : ℕ) + 1) * run_len k Empty →
      ∀ a, selCond B j a t z ≤
        ENNReal.ofReal (Real.exp (-(H / 2 ^ run_cnt (I := Empty) j a t))) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      intro _ a
      have hc : run_cnt (I := Empty) j a ((j : ℕ) * run_len k Empty) = 0 := by
        unfold run_cnt
        exact Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun p _ h =>
          absurd h.2 (not_lt.2 (hlo p)))
      rw [hc, pow_zero, div_one]
      simp only [selCond, run_cond, step_mix_start]
      exact h0 a
    | succ t ht ih =>
      intro hle a
      have ih' := ih (by omega)
      by_cases h : ∃ p : Run_Pos k Empty, run_rk (j, p) = t ∧ run_touch a p
      · -- the position of rank `t` is read by the test: it is accepted
        obtain ⟨p, hp, ha⟩ := h
        have h1 := hacc p fun a' _ => by
          rw [hp]
          exact ih' a'
        have h2 : selCond B j a (run_rk (j, p) + 1) (Function.update z (j, p) ((z (j, p)).1, 0)) ≤
            ENNReal.ofReal
              (Real.exp (-(H / 2 ^ run_cnt (I := Empty) j a (run_rk (j, p) + 1)))) := h1 a ha
        rw [hp] at h2
        have h3 : Function.update z (j, p) (z (j, p)) = z := Function.update_eq_self _ _
        have e : selCond B j a (t + 1) (Function.update z (j, p) (z (j, p))) =
            selCond B j a (t + 1) (Function.update z (j, p) ((z (j, p)).1, 0)) :=
          step_cond_disp hB (j, p) a (by omega) z rfl
        rw [h3] at e
        exact e.trans_le h2
      · -- the test does not read the position of rank `t`
        have hc : run_cnt (I := Empty) j a (t + 1) = run_cnt (I := Empty) j a t := by
          unfold run_cnt
          refine congrArg Finset.card (Finset.filter_congr fun p _ => and_congr_right fun ha => ?_)
          have : run_rk (j, p) ≠ t := fun e => h ⟨p, e, ha⟩
          omega
        have e : selCond B j a (t + 1) z = selCond B j a t z := by
          unfold selCond run_cond
          refine congrArg _ (Set.ext fun z' => hB.reads j a _ _ (fun s hs => ?_) fun p ha => ?_)
          · have := hpast s hs
            exact step_mix_later (by omega) z z'
          · exact congrArg Prod.fst (step_mix_later (fun e => h ⟨p, e, ha⟩) z z')
        rw [hc, e]
        exact ih' a
  intro a
  have hend := key _ hstep le_rfl a
  refine run_cond_end (fun _ : Fin (F.N + 1) × Run_Pos k Empty => run_r0 L np n) run_rk
    (((j : ℕ) + 1) * run_len k Empty) (fun z' => ?_) (hend.trans_lt ?_)
  · refine hB.reads j a _ _ (fun s hs => ?_) fun p _ => ?_
    · simp only [run_mix, (hpast s hs).trans_le hstep, ite_true]
    · simp only [run_mix, hup p, ite_true]
  · exact ENNReal.ofReal_lt_one.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 (by positivity)))

end AndersonEdge
