module

public import AndersonEdge.Select.Step
public import Anderson2D.Assign.RunInfo

/-!
# The assignment passes every test

§32.3 [sub:admission-4]: the native group is used when it is acceptable, and otherwise the group is
resampled to acceptance. All registers pass on one assignment.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Assign

noncomputable section

namespace AndersonEdge

variable {L k np n : ℕ} [NeZero L] [NeZero np] [NeZero k]

/-- The own variables of all positions: a native vector and a sequence of retries for each position,
§32.3 [sub:admission-4]. -/
abbrev SelIn (L k np n N : ℕ) : Type := Fin (N + 1) × Run_Pos k Empty → Run_X L np n

/-- An assignment `Z` for the tests `B`, §32.3 [sub:admission-4]: the value of a position is a
function of the variables up to its rank; assigned vector plus displacement is the native vector;
the displacement vanishes outside an event of probability `p₀`, and its square has the exponential
moment `C₀(1/2)` at the rate `1/8`, given the past; almost surely no test fails. -/
structure SelRun (F : Fr n) (p₀ : ℝ) (B : Fin (F.N + 1) → Tl k → Set (SelSt L k np n F.N))
    (Z : SelIn L k np n F.N → SelSt L k np n F.N) : Prop where
  /-- The value of a position reads the variables up to its rank. -/
  adapted : ∀ s, Measurable[⨆ s', ⨆ _ : run_rk s' ≤ run_rk s,
    MeasurableSpace.comap (fun x : SelIn L k np n F.N => x s') inferInstance] fun x => Z x s
  /-- Assigned vector plus displacement is the native vector. -/
  nat : ∀ x s q, (Z x s).1 q + (Z x s).2 q = (x s).1 q
  /-- The probability of a displacement, given the past. -/
  rej : open Classical in ∀ s x, (run_eta L np n) {ξ | (Z (Function.update x s ξ) s).2 ≠ 0} ≤
    ENNReal.ofReal p₀
  /-- The exponential moment of the displacement, given the past. -/
  mom : open Classical in ∀ s x, ∫⁻ ξ, ENNReal.ofReal (Real.exp
    ((∑ q, (Z (Function.update x s ξ) s).2 q ^ 2) / 8)) ∂run_eta L np n ≤
      ENNReal.ofReal (Host.costConst (1 / 2))
  /-- A property that holds almost surely under the reference law holds for the assignment. -/
  dom : ∀ p : SelSt L k np n F.N → Prop, (∀ᵐ z ∂run_ref L k np n Empty F.N, p z) →
    ∀ᵐ x ∂run_law L k np n Empty F.N, p (Z x)
  /-- No test fails. -/
  pass : ∀ᵐ x ∂run_law L k np n Empty F.N, ∀ j a, Z x ∉ B j a

/-- The choice at one position, §32.3 [sub:admission-4]: a measurable function of the past and of
the own variable, almost surely in the acceptable set when the forbidden mass is at most `p₀ ≤ 1/2`,
with a law dominated by the reference law. It reads the positions of smaller rank only. -/
theorem sel_choice {F : Fr n} {H p₀ : ℝ} (hp : 0 ≤ p₀ ∧ p₀ ≤ 1 / 2)
    {B : Fin (F.N + 1) → Tl k → Set (SelSt L k np n F.N)} (hB : SelTests F H B)
    (s : Fin (F.N + 1) × Run_Pos k Empty) :
    ∃ ζ : SelSt L k np n F.N × Run_X L np n → Run_Z L np n, Measurable ζ ∧
      (∀ w w' x, (∀ s', run_rk s' < run_rk s → w s' = w' s') → ζ (w, x) = ζ (w', x)) ∧
      (∀ w x q, (ζ (w, x)).1 q + (ζ (w, x)).2 q = x.1 q) ∧
      (∀ w, stdGauss (Run_Ix L np n) {x | (w, x) ∉ selAcc H B s} ≤ ENNReal.ofReal p₀ →
        ∀ᵐ x ∂run_eta L np n, (w, (ζ (w, x)).1) ∈ selAcc H B s) ∧
      (∀ w, run_eta L np n {x | (ζ (w, x)).2 ≠ 0} ≤ ENNReal.ofReal p₀) ∧
      (∀ w, ∫⁻ x, ENNReal.ofReal (Real.exp ((∑ q, (ζ (w, x)).2 q ^ 2) / 8)) ∂run_eta L np n ≤
        ENNReal.ofReal (Host.costConst (1 / 2))) ∧
      ∀ w, (run_eta L np n).map (fun x => ζ (w, x)) ≪ run_r0 L np n := by
  classical
  have := run_std_prob (Run_Ix L np n)
  obtain ⟨hA, -, hpast⟩ := selAcc_meas hB s
  -- the pasts at which the forbidden mass is at most `p₀`
  let G : Set (SelSt L k np n F.N) :=
    {w | stdGauss (Run_Ix L np n) {x | (w, x) ∉ selAcc H B s} ≤ ENNReal.ofReal p₀}
  have hG : MeasurableSet G :=
    measurableSet_le (measurable_measure_prodMk_left hA.compl) measurable_const
  -- the past, set to `0` from the rank of the position on
  let cut : SelSt L k np n F.N → SelSt L k np n F.N :=
    fun w s' => if run_rk s' < run_rk s then w s' else 0
  have hcut : Measurable cut := by
    refine Measurable.of_eval fun s' => ?_
    by_cases h : run_rk s' < run_rk s
    · simp only [cut, h, ite_true]
      exact measurable_pi_apply s'
    · simp only [cut, h, ite_false]
      exact measurable_const
  have hsec : ∀ w x, (cut w, x) ∈ selAcc H B s ↔ (w, x) ∈ selAcc H B s :=
    fun w x => hpast _ _ x fun s' hs' => by simp only [cut, hs', ite_true]
  have hset : ∀ w, {x | (cut w, x) ∉ selAcc H B s} = {x | (w, x) ∉ selAcc H B s} :=
    fun w => Set.ext fun x => not_congr (hsec w x)
  -- the acceptable set, completed to everything outside `G`
  let A : Set (SelSt L k np n F.N × (Run_Ix L np n → ℝ)) := selAcc H B s ∪ Prod.fst ⁻¹' Gᶜ
  have hAm : MeasurableSet A := hA.union (measurable_fst hG.compl)
  have hmass : ∀ w, ENNReal.ofReal (1 / 2) ≤ stdGauss (Run_Ix L np n) {x | (w, x) ∈ A} := by
    intro w
    by_cases hw : w ∈ G
    · have h3 : MeasurableSet {x | (w, x) ∈ selAcc H B s} := measurable_prodMk_left hA
      have h4 := prob_compl_eq_one_sub (μ := stdGauss (Run_Ix L np n)) h3.compl
      rw [compl_compl] at h4
      have h5 : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) = 1 := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num
      have h6 : ENNReal.ofReal (1 / 2) ≤
          stdGauss (Run_Ix L np n) {x | (w, x) ∈ selAcc H B s} := by
        rw [h4]
        refine ENNReal.le_sub_of_add_le_left (measure_ne_top _ _) ?_
        rw [← h5]
        gcongr
        exact le_trans hw (ENNReal.ofReal_le_ofReal hp.2)
      exact h6.trans (measure_mono fun x hx => Or.inl hx)
    · have h3 : {x | (w, x) ∈ A} = Set.univ := Set.eq_univ_of_forall fun x => Or.inr hw
      rw [h3, measure_univ, ENNReal.ofReal_le_one]
      norm_num
  obtain ⟨ret, r1, r2, r3, r4, r5⟩ := retry_exists A hAm hmass
  have hm : Measurable fun q : SelSt L k np n F.N × Run_X L np n =>
      ret (cut q.1, q.2.1, q.2.2) :=
    r1.comp ((hcut.comp measurable_fst).prodMk
      ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd)))
  have hm2 : Measurable fun q : SelSt L k np n F.N × Run_X L np n =>
      fun i => q.2.1 i - ret (cut q.1, q.2.1, q.2.2) i :=
    (measurable_fst.comp measurable_snd).sub hm
  refine ⟨fun q => (ret (cut q.1, q.2.1, q.2.2), fun i => q.2.1 i - ret (cut q.1, q.2.1, q.2.2) i),
    hm.prodMk hm2, fun w w' x h => ?_, fun w x q => add_sub_cancel _ _, fun w hw => ?_,
    fun w => ?_, fun w => ?_, fun w => r5 (cut w)⟩
  · have e : cut w = cut w' := by
      funext s'
      by_cases h' : run_rk s' < run_rk s
      · simp only [cut, h', ite_true]
        exact h s' h'
      · simp only [cut, h', ite_false]
    simp only [e]
  · have hw' : cut w ∈ G := by
      simp only [G, Set.mem_ofPred_eq, hset]
      exact hw
    have h3 : MeasurableSet {x : Run_X L np n | (w, ret (cut w, x.1, x.2)) ∈ selAcc H B s} :=
      (measurable_const.prodMk (hm.comp (measurable_prodMk_left (x := w)))) hA
    refine (Measure.ae_prod_iff_ae_ae h3).2
      (ae_of_all _ fun X => (r3 (cut w) X).mono fun t ht => ?_)
    rcases ht with ht | ht
    · exact (hsec w _).1 ht
    · exact absurd hw' ht
  · dsimp only
    by_cases hw : cut w ∈ G
    · have h3 := (measurePreserving_fst (μ := stdGauss (Run_Ix L np n))
        (ν := Measure.infinitePi fun _ : ℕ => (Measure.pi fun _ : Run_Ix L np n =>
          ProbabilityTheory.gaussianReal 0 1))).measure_preimage
        (s := {x | (w, x) ∉ selAcc H B s})
        (measurable_prodMk_left (x := w) hA).compl.nullMeasurableSet
      have h4 : stdGauss (Run_Ix L np n) {x | (w, x) ∉ selAcc H B s} ≤ ENNReal.ofReal p₀ :=
        hset w ▸ hw
      refine le_trans (measure_mono (t := Prod.fst ⁻¹' {x | (w, x) ∉ selAcc H B s})
        fun x hx => ?_) (h3.trans_le h4)
      intro hc
      have e := r2 (cut w) x.1 x.2 (Or.inl ((hsec w _).2 hc))
      exact hx (funext fun i => sub_eq_zero.2 (congrFun e i).symm)
    · refine le_of_eq_of_le (measure_mono_null (t := ∅) (fun x hx => ?_) measure_empty) zero_le
      have e := r2 (cut w) x.1 x.2 (Or.inr hw)
      exact (hx (funext fun i => sub_eq_zero.2 (congrFun e i).symm)).elim
  · refine le_trans (le_of_eq (lintegral_prod _ ?_)) (r4 (cut w))
    have h3 := hm2.comp (measurable_prodMk_left (x := w))
    exact (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ((Finset.measurable_sum _
      fun q _ => ((measurable_pi_apply q).comp h3).pow_const 2).div_const 8))).aemeasurable

/-- The choices of all positions in the order endpoints and bridges by colors, then private sites,
§32.3 [sub:admission-4], define one state, whose law is dominated by the reference law. A property
of the past and the value of a position that holds almost surely for every past holds along the
assignment. -/
theorem sel_proc {F : Fr n}
    {ζ : Fin (F.N + 1) × Run_Pos k Empty → SelSt L k np n F.N × Run_X L np n → Run_Z L np n}
    (hm : ∀ s, Measurable (ζ s))
    (hd : ∀ s w, (run_eta L np n).map (fun x => ζ s (w, x)) ≪ run_r0 L np n)
    (hpast : ∀ s w w' x, (∀ s', run_rk s' < run_rk s → w s' = w' s') → ζ s (w, x) = ζ s (w', x)) :
    ∃ Z : SelIn L k np n F.N → SelSt L k np n F.N, (∀ x s, Z x s = ζ s (Z x, x s)) ∧
      (∀ s, Measurable[⨆ s', ⨆ _ : run_rk s' ≤ run_rk s, MeasurableSpace.comap
        (fun x : SelIn L k np n F.N => x s') inferInstance] fun x => Z x s) ∧
      (∀ s (E : Set (SelSt L k np n F.N × Run_Z L np n)), MeasurableSet E →
        (∀ w w' z, (∀ s', run_rk s' < run_rk s → w s' = w' s') → ((w, z) ∈ E ↔ (w', z) ∈ E)) →
        (∀ w, ∀ᵐ x ∂run_eta L np n, (w, ζ s (w, x)) ∈ E) →
          ∀ᵐ x ∂run_law L k np n Empty F.N, (Z x, Z x s) ∈ E) ∧
      ∀ p : SelSt L k np n F.N → Prop, (∀ᵐ z ∂run_ref L k np n Empty F.N, p z) →
        ∀ᵐ x ∂run_law L k np n Empty F.N, p (Z x) := by
  have := run_std_prob (Run_Ix L np n)
  let ζ' : Fin (F.N + 1) × Run_Pos k Empty → SelSt L k np n F.N → Run_X L np n → Run_Z L np n :=
    fun s w x => ζ s (w, x)
  have hζ : ∀ s, Measurable fun q : SelSt L k np n F.N × Run_X L np n => ζ' s q.1 q.2 := hm
  let T : ℕ := (F.N + 1) * run_len k Empty
  let Z : SelIn L k np n F.N → SelSt L k np n F.N := fun x => run_proc run_rk 0 ζ' x T
  have hlt : ∀ s : Fin (F.N + 1) × Run_Pos k Empty, run_rk s < T := fun s => run_rk_lt s
  -- the state at the time of a position is final on the earlier ranks
  have hstab : ∀ x (s s' : Fin (F.N + 1) × Run_Pos k Empty), run_rk s' < run_rk s →
      run_proc run_rk 0 ζ' x (run_rk s) s' = Z x s' :=
    fun x s s' h => (run_proc_stable run_rk 0 ζ' x h (hlt s).le).symm
  have hstep : ∀ x (s : Fin (F.N + 1) × Run_Pos k Empty),
      run_proc run_rk 0 ζ' x (run_rk s + 1) s = Z x s :=
    fun x s => (run_proc_stable run_rk 0 ζ' x (Nat.lt_succ_self _) (hlt s)).symm
  refine ⟨Z, fun x s => ?_, fun s => ?_, fun s E hE hinv h => ?_, fun p hp => ?_⟩
  · exact (run_proc_val run_rk 0 ζ' x (hlt s)).trans (hpast s _ _ _ (hstab x s))
  · let m : MeasurableSpace (SelIn L k np n F.N) := ⨆ s', ⨆ _ : run_rk s' ≤ run_rk s,
      MeasurableSpace.comap (fun x : SelIn L k np n F.N => x s') inferInstance
    have h1 : ∀ s', run_rk s' < run_rk s + 1 →
        Measurable[m] fun x : SelIn L k np n F.N => x s' := fun s' hs' =>
      Measurable.of_comap_le (le_iSup₂_of_le s' (Nat.lt_succ_iff.1 hs') le_rfl)
    have h2 := @run_proc_meas _ _ _ _ _ _ run_rk 0 ζ' hζ (SelIn L k np n F.N) m id
      (run_rk s + 1) h1
    have e : (fun x => Z x s) = fun x => run_proc run_rk 0 ζ' x (run_rk s + 1) s :=
      funext fun x => (hstep x s).symm
    rw [e]
    exact (measurable_pi_apply s).comp h2
  · have h1 := run_proc_step (run_eta L np n) (rk := run_rk) (z₀ := 0) hζ s
      (p := fun w v => (w, v) ∈ E) hE (ae_of_all _ fun x => h _)
    refine h1.mono fun x hx => ?_
    rw [← hstep x s]
    exact (hinv _ _ _ (hstab x s)).1 hx
  · refine run_proc_ae (fun _ : Fin (F.N + 1) × Run_Pos k Empty => run_r0 L np n) (run_eta L np n)
      run_rk_inj hζ (fun s w => hd s w) T hp fun w z h => ?_
    have h1 : run_mix run_rk T w z = w := funext fun s => ite_eq_left (hlt s)
    rwa [h1] at h

/-- One assignment passes all tests of all squares, §32.3 [sub:admission-4], when the forbidden mass
`9e^{−H/2^{19}}` is at most `1/2`. -/
theorem sel_exists (hk : 4 ≤ k) {F : Fr n} {H : ℝ} (hH : 9 * Real.exp (-H / 2 ^ 19) ≤ 1 / 2)
    {B : Fin (F.N + 1) → Tl k → Set (SelSt L k np n F.N)} (hB : SelTests F H B) :
    ∃ Z : SelIn L k np n F.N → SelSt L k np n F.N,
      SelRun F (9 * Real.exp (-H / 2 ^ 19)) B Z := by
  classical
  have hH0 : 0 < H := by
    by_contra h0
    have h1 : (1 : ℝ) ≤ Real.exp (-H / 2 ^ 19) := Real.one_le_exp (by
      have := not_lt.1 h0
      exact div_nonneg (by linarith) (by norm_num))
    linarith
  set p₀ := 9 * Real.exp (-H / 2 ^ 19) with hp₀
  have hp : 0 ≤ p₀ ∧ p₀ ≤ 1 / 2 := ⟨by positivity, hH⟩
  choose ζ h1 h2 h3 h4 h5 h6 h7 using fun s => sel_choice (L := L) (np := np) hp hB s
  obtain ⟨Z, z1, z2, z3, z4⟩ := sel_proc h1 h7 h2
  -- the past is not changed by a later variable
  have hloc : ∀ (s : Fin (F.N + 1) × Run_Pos k Empty) x ξ s', run_rk s' < run_rk s →
      Z (Function.update x s ξ) s' = Z x s' := by
    intro s x ξ
    have : ∀ t s', run_rk s' = t → t < run_rk s → Z (Function.update x s ξ) s' = Z x s' := by
      intro t
      induction t using Nat.strong_induction_on with
      | _ t ih =>
        intro s' hs' ht
        have hne : s' ≠ s := by
          rintro rfl
          omega
        rw [z1, z1 x, Function.update_of_ne hne]
        exact h2 s' _ _ _ fun s'' h'' => ih _ (hs' ▸ h'') s'' rfl (by omega)
    exact fun s' h => this _ s' rfl h
  have hupd : ∀ s x ξ, Z (Function.update x s ξ) s = ζ s (Z x, ξ) := fun s x ξ => by
    rw [z1, Function.update_self]
    exact h2 s _ _ _ (hloc s x ξ)
  refine ⟨Z, z2, fun x s q => by rw [z1 x s]; exact h3 s _ _ q, fun s x => ?_, fun s x => ?_,
    z4, ?_⟩
  · simp only [hupd]
    exact h5 s (Z x)
  · simp only [hupd]
    exact h6 s (Z x)
  -- every position is accepted when its forbidden mass is at most `p₀`
  have hacc : ∀ s, ∀ᵐ x ∂run_law L k np n Empty F.N,
      stdGauss (Run_Ix L np n) {y | (Z x, y) ∉ selAcc H B s} ≤ ENNReal.ofReal p₀ →
        (Z x, (Z x s).1) ∈ selAcc H B s := fun s => by
    obtain ⟨m1, -, m3⟩ := selAcc_meas hB s
    refine z3 s {q | stdGauss (Run_Ix L np n) {y | (q.1, y) ∉ selAcc H B s} ≤ ENNReal.ofReal p₀ →
      (q.1, q.2.1) ∈ selAcc H B s} ?_ ?_ ?_
    · have : IsProbabilityMeasure (stdGauss (Run_Ix L np n)) := run_std_prob _
      have e1 : Measurable fun w : SelSt L k np n F.N =>
          stdGauss (Run_Ix L np n) {y | (w, y) ∉ selAcc H B s} :=
        measurable_measure_prodMk_left m1.compl
      have e2 : MeasurableSet {q : SelSt L k np n F.N × Run_Z L np n |
          stdGauss (Run_Ix L np n) {y | (q.1, y) ∉ selAcc H B s} ≤ ENNReal.ofReal p₀} :=
        measurableSet_le (e1.comp measurable_fst) measurable_const
      have e3 : Measurable fun q : SelSt L k np n F.N × Run_Z L np n => (q.1, q.2.1) := by
        fun_prop
      exact e2.imp (e3 m1)
    · intro w w' z hw
      have e1 : ∀ y, (w, y) ∈ selAcc H B s ↔ (w', y) ∈ selAcc H B s := fun y => m3 w w' y hw
      simp only [Set.mem_ofPred_eq, e1]
    · intro w
      by_cases hm : stdGauss (Run_Ix L np n) {y | (w, y) ∉ selAcc H B s} ≤ ENNReal.ofReal p₀
      · filter_upwards [h4 s w hm] with x hx _ using hx
      · exact Filter.Eventually.of_forall fun x h => absurd h hm
  have hrate : ∀ j, ∀ᵐ x ∂run_law L k np n Empty F.N, (∀ i < j, ∀ a, Z x ∉ B i a) → ∀ a,
      run_ref L k np n Empty F.N {z | spliceSt j (Z x) z ∈ B j a} ≤
        ENNReal.ofReal (Real.exp (-H)) := fun j => z4 _ (hB.rate j)
  filter_upwards [ae_all_iff.2 hacc, ae_all_iff.2 hrate] with x q1 q2
  intro j
  induction j using WellFoundedLT.induction with
  | _ j ih =>
    refine sel_stage hk hH0 hB j (Z x) (q2 j ih) fun p hp' => q1 (j, p) ?_
    exact sel_mass hk hH0.le hB (j, p) (Z x) hp'

end AndersonEdge
