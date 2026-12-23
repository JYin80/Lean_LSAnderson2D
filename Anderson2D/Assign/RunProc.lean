module

public import Anderson2D.Assign.RunTools

/-!
# Sequential choice of the coordinates of a finite product

One coordinate after the other is chosen from its past and an independent variable. The law of the
result is dominated by the product law, and the conditional probability of a test is controlled
through Markov's inequality, §27.3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace Anderson2D.Assign

section Proc

variable {𝕋 Z Ξ Θ : Type*} [Fintype 𝕋] [DecidableEq 𝕋] [MeasurableSpace Z] [MeasurableSpace Ξ]
  [MeasurableSpace Θ]

/-- The coordinates of rank below `t` from `w`, the other coordinates from `z`. -/
def run_mix (rk : 𝕋 → ℕ) (t : ℕ) (w z : 𝕋 → Z) : 𝕋 → Z := fun s => if rk s < t then w s else z s

/-- The sequential choice: at time `t` the coordinate of rank `t` is chosen from the past and its
own variable. -/
def run_proc (rk : 𝕋 → ℕ) (z₀ : 𝕋 → Z) (ζ : 𝕋 → (𝕋 → Z) → Ξ → Z) (x : 𝕋 → Ξ) : ℕ → 𝕋 → Z
  | 0 => z₀
  | t + 1 => fun s => if rk s = t then ζ s (run_proc rk z₀ ζ x t) (x s) else
      run_proc rk z₀ ζ x t s

omit [Fintype 𝕋] [DecidableEq 𝕋] [MeasurableSpace Z] [MeasurableSpace Ξ] in
/-- The state at time `t` reads the variables of rank below `t`. -/
theorem run_proc_congr (rk : 𝕋 → ℕ) (z₀ : 𝕋 → Z) (ζ : 𝕋 → (𝕋 → Z) → Ξ → Z) {x x' : 𝕋 → Ξ} (t : ℕ)
    (h : ∀ s, rk s < t → x s = x' s) : run_proc rk z₀ ζ x t = run_proc rk z₀ ζ x' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h1 := ih fun s hs => h s (by omega)
    funext s
    simp only [run_proc]
    split_ifs with hs
    · rw [h1, h s (by omega)]
    · rw [h1]

omit [Fintype 𝕋] [DecidableEq 𝕋] [MeasurableSpace Z] [MeasurableSpace Ξ] in
/-- A chosen coordinate does not change later. -/
theorem run_proc_stable (rk : 𝕋 → ℕ) (z₀ : 𝕋 → Z) (ζ : 𝕋 → (𝕋 → Z) → Ξ → Z) (x : 𝕋 → Ξ) {t t' : ℕ}
    {s : 𝕋} (hs : rk s < t) (ht : t ≤ t') :
    run_proc rk z₀ ζ x t' s = run_proc rk z₀ ζ x t s := by
  induction t', ht using Nat.le_induction with
  | base => rfl
  | succ t' ht ih =>
    rw [← ih]
    simp only [run_proc]
    exact ite_eq_right (by omega)

omit [Fintype 𝕋] [DecidableEq 𝕋] [MeasurableSpace Z] [MeasurableSpace Ξ] in
/-- The value of a chosen coordinate. -/
theorem run_proc_val (rk : 𝕋 → ℕ) (z₀ : 𝕋 → Z) (ζ : 𝕋 → (𝕋 → Z) → Ξ → Z) (x : 𝕋 → Ξ) {t : ℕ}
    {s : 𝕋} (hs : rk s < t) :
    run_proc rk z₀ ζ x t s = ζ s (run_proc rk z₀ ζ x (rk s)) (x s) := by
  rw [run_proc_stable rk z₀ ζ x (Nat.lt_succ_self (rk s)) hs]
  simp only [run_proc, ite_true]

omit [DecidableEq 𝕋] [Fintype 𝕋] in
/-- The state at time `t` is measurable in the variables of rank below `t`. -/
theorem run_proc_meas [Countable 𝕋] (rk : 𝕋 → ℕ) (z₀ : 𝕋 → Z) {ζ : 𝕋 → (𝕋 → Z) → Ξ → Z}
    (hζ : ∀ s, Measurable fun q : (𝕋 → Z) × Ξ => ζ s q.1 q.2) {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → 𝕋 → Ξ} (t : ℕ) (hX : ∀ s, rk s < t → Measurable fun ω => X ω s) :
    Measurable fun ω => run_proc rk z₀ ζ (X ω) t := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have h1 := ih fun s hs => hX s (by omega)
    refine Measurable.of_eval fun s => ?_
    simp only [run_proc]
    split_ifs with hs
    · exact (hζ s).comp (h1.prodMk (hX s (by omega)))
    · exact (measurable_pi_apply s).comp h1

omit [DecidableEq 𝕋] [Fintype 𝕋] in
/-- The mixture is measurable. -/
theorem run_mix_meas [Countable 𝕋] (rk : 𝕋 → ℕ) (t : ℕ) :
    Measurable fun q : (𝕋 → Z) × (𝕋 → Z) => run_mix rk t q.1 q.2 := by
  refine Measurable.of_eval fun s => ?_
  simp only [run_mix]
  split_ifs
  · exact (measurable_pi_apply s).comp measurable_fst
  · exact (measurable_pi_apply s).comp measurable_snd

omit [Fintype 𝕋] [MeasurableSpace Z] in
/-- The mixture one step later. -/
theorem run_mix_succ {rk : 𝕋 → ℕ} (hrk : Function.Injective rk) {s : 𝕋} (w z : 𝕋 → Z) (u : Z) :
    run_mix rk (rk s + 1) (Function.update w s u) z = Function.update (run_mix rk (rk s) w z) s u ∧
      run_mix rk (rk s) w (Function.update z s u) =
        Function.update (run_mix rk (rk s) w z) s u := by
  constructor
  · funext s'
    by_cases h : s' = s
    · subst h
      simp [run_mix]
    · have h1 : rk s' ≠ rk s := fun h' => h (hrk h')
      simp only [run_mix, Function.update_of_ne h]
      by_cases h2 : rk s' < rk s
      · rw [ite_eq_left h2, ite_eq_left (by omega)]
      · rw [ite_eq_right h2, ite_eq_right (by omega)]
  · funext s'
    by_cases h : s' = s
    · subst h
      simp [run_mix]
    · simp [run_mix, Function.update_of_ne h]

variable (ρ : 𝕋 → Measure Z) [∀ s, IsProbabilityMeasure (ρ s)] (η : Measure Ξ)
  [IsProbabilityMeasure η]

/-- A property of a chosen coordinate that holds almost surely over its own variable. -/
theorem run_proc_step {rk : 𝕋 → ℕ} {z₀ : 𝕋 → Z} {ζ : 𝕋 → (𝕋 → Z) → Ξ → Z}
    (hζ : ∀ s, Measurable fun q : (𝕋 → Z) × Ξ => ζ s q.1 q.2) (s : 𝕋) {p : (𝕋 → Z) → Z → Prop}
    (hp : MeasurableSet {q : (𝕋 → Z) × Z | p q.1 q.2})
    (h : ∀ᵐ x ∂(Measure.pi fun _ : 𝕋 => η), ∀ᵐ ξ ∂η, p (run_proc rk z₀ ζ x (rk s))
      (ζ s (run_proc rk z₀ ζ x (rk s)) ξ)) :
    ∀ᵐ x ∂(Measure.pi fun _ : 𝕋 => η), p (run_proc rk z₀ ζ x (rk s))
      (run_proc rk z₀ ζ x (rk s + 1) s) := by
  have hmp := run_pi_update (fun _ : 𝕋 => η) s
  have hP : ∀ t, Measurable fun x : 𝕋 → Ξ => run_proc rk z₀ ζ x t := fun t =>
    run_proc_meas rk z₀ hζ t fun s _ => measurable_pi_apply s
  have hS : MeasurableSet {x : 𝕋 → Ξ | p (run_proc rk z₀ ζ x (rk s))
      (run_proc rk z₀ ζ x (rk s + 1) s)} := by
    have h1 : Measurable fun x : 𝕋 → Ξ => (run_proc rk z₀ ζ x (rk s),
        run_proc rk z₀ ζ x (rk s + 1) s) :=
      (hP (rk s)).prodMk ((measurable_pi_apply s).comp (hP (rk s + 1)))
    exact h1 hp
  rw [← hmp.map_eq]
  refine (ae_map_iff hmp.measurable.aemeasurable hS).2 ?_
  have h1 : ∀ (x : 𝕋 → Ξ) ξ, run_proc rk z₀ ζ (Function.update x s ξ) (rk s) =
      run_proc rk z₀ ζ x (rk s) := fun x ξ => run_proc_congr rk z₀ ζ _ fun s' hs' =>
    Function.update_of_ne (fun h => by rw [h] at hs'; exact lt_irrefl _ hs') _ _
  have h2 : ∀ (x : 𝕋 → Ξ) ξ, run_proc rk z₀ ζ (Function.update x s ξ) (rk s + 1) s =
      ζ s (run_proc rk z₀ ζ x (rk s)) ξ := by
    intro x ξ
    rw [run_proc_val rk z₀ ζ _ (Nat.lt_succ_self _), h1, Function.update_self]
  simp only [h1, h2]
  have hS2 : MeasurableSet {q : (𝕋 → Ξ) × Ξ | p (run_proc rk z₀ ζ q.1 (rk s))
      (ζ s (run_proc rk z₀ ζ q.1 (rk s)) q.2)} := by
    have h3 : Measurable fun q : (𝕋 → Ξ) × Ξ => run_proc rk z₀ ζ q.1 (rk s) :=
      (hP _).comp measurable_fst
    exact (h3.prodMk ((hζ s).comp (h3.prodMk measurable_snd))) hp
  exact (Measure.ae_prod_iff_ae_ae hS2).2 h

/-- A property that holds almost surely under the product law and reads the coordinates of rank
below `t` holds almost surely for the state at time `t`, when every choice has a law dominated by
the one of its coordinate. -/
theorem run_proc_ae {rk : 𝕋 → ℕ} (hrk : Function.Injective rk) {z₀ : 𝕋 → Z}
    {ζ : 𝕋 → (𝕋 → Z) → Ξ → Z} (hζ : ∀ s, Measurable fun q : (𝕋 → Z) × Ξ => ζ s q.1 q.2)
    (hd : ∀ s w, η.map (ζ s w) ≪ ρ s) (t : ℕ) {p : (𝕋 → Z) → Prop} (hp : ∀ᵐ w ∂Measure.pi ρ, p w)
    (hinv : ∀ w z, p (run_mix rk t w z) → p w) :
    ∀ᵐ x ∂(Measure.pi fun _ : 𝕋 => η), p (run_proc rk z₀ ζ x t) := by
  have hP : ∀ t, Measurable fun x : 𝕋 → Ξ => run_proc rk z₀ ζ x t := fun t =>
    run_proc_meas rk z₀ hζ t fun s _ => measurable_pi_apply s
  have hM : ∀ t, Measurable fun q : (𝕋 → Ξ) × (𝕋 → Z) =>
      run_mix rk t (run_proc rk z₀ ζ q.1 t) q.2 := fun t =>
    (run_mix_meas rk t).comp (((hP t).comp measurable_fst).prodMk measurable_snd)
  have key : ∀ t, ((Measure.pi fun _ : 𝕋 => η).prod (Measure.pi ρ)).map
      (fun q => run_mix rk t (run_proc rk z₀ ζ q.1 t) q.2) ≪ Measure.pi ρ := by
    intro t
    induction t with
    | zero =>
      have h : (fun q : (𝕋 → Ξ) × (𝕋 → Z) => run_mix rk 0 (run_proc rk z₀ ζ q.1 0) q.2) =
          Prod.snd := by
        funext q s
        simp [run_mix]
      rw [h, (measurePreserving_snd (μ := Measure.pi fun _ : 𝕋 => η)
        (ν := Measure.pi ρ)).map_eq]
    | succ t ih =>
      by_cases hs : ∃ s, rk s = t
      · obtain ⟨s, rfl⟩ := hs
        refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
        have hu := run_pi_update ρ s
        have h1 : ∀ᵐ y ∂Measure.pi ρ, ρ s {u | Function.update y s u ∈ A} = 0 := by
          have h2 : ((Measure.pi ρ).prod (ρ s))
              ((fun q : (𝕋 → Z) × Z => Function.update q.1 s q.2) ⁻¹' A) = 0 := by
            rw [hu.measure_preimage hA.nullMeasurableSet, h0]
          exact Measure.ae_ae_of_ae_prod (p := fun q : (𝕋 → Z) × Z =>
            Function.update q.1 s q.2 ∉ A) (measure_eq_zero_iff_ae_notMem.1 h2) |>.mono
              fun y hy => measure_eq_zero_iff_ae_notMem.2 hy
        have h3 := ae_of_ae_map (hM (rk s)).aemeasurable (ih.ae_le h1)
        rw [Measure.map_apply (hM _) hA]
        -- the variable of the coordinate is refreshed
        have hv := (run_pi_update (fun _ : 𝕋 => η) s).prod (MeasurePreserving.id (Measure.pi ρ))
        rw [← hv.measure_preimage (hM _ hA).nullMeasurableSet]
        have h4 : (Prod.map (fun q : (𝕋 → Ξ) × Ξ => Function.update q.1 s q.2) id) ⁻¹'
            ((fun q : (𝕋 → Ξ) × (𝕋 → Z) =>
              run_mix rk (rk s + 1) (run_proc rk z₀ ζ q.1 (rk s + 1)) q.2) ⁻¹' A) =
            {q : ((𝕋 → Ξ) × Ξ) × (𝕋 → Z) | Function.update (run_mix rk (rk s)
              (run_proc rk z₀ ζ q.1.1 (rk s)) q.2) s (ζ s (run_proc rk z₀ ζ q.1.1 (rk s)) q.1.2)
                ∈ A} := by
          ext q
          have a1 : run_proc rk z₀ ζ (Function.update q.1.1 s q.1.2) (rk s) =
              run_proc rk z₀ ζ q.1.1 (rk s) := run_proc_congr rk z₀ ζ _ fun s' hs' =>
            Function.update_of_ne (fun h => by rw [h] at hs'; exact lt_irrefl _ hs') _ _
          have a2 : run_proc rk z₀ ζ (Function.update q.1.1 s q.1.2) (rk s + 1) =
              Function.update (run_proc rk z₀ ζ q.1.1 (rk s)) s
                (ζ s (run_proc rk z₀ ζ q.1.1 (rk s)) q.1.2) := by
            funext s'
            by_cases h : s' = s
            · subst h
              simp only [run_proc, ite_true, Function.update_self, a1]
            · have h' : rk s' ≠ rk s := fun h' => h (hrk h')
              simp only [run_proc, h', ite_false, Function.update_of_ne h, a1]
          change run_mix rk (rk s + 1) (run_proc rk z₀ ζ (Function.update q.1.1 s q.1.2) (rk s + 1))
            q.2 ∈ A ↔ _
          rw [a2, (run_mix_succ hrk _ _ _).1]
          rfl
        rw [h4]
        have hS : MeasurableSet {q : ((𝕋 → Ξ) × Ξ) × (𝕋 → Z) | Function.update
            (run_mix rk (rk s) (run_proc rk z₀ ζ q.1.1 (rk s)) q.2) s
              (ζ s (run_proc rk z₀ ζ q.1.1 (rk s)) q.1.2) ∈ A} := by
          have b1 : Measurable fun q : ((𝕋 → Ξ) × Ξ) × (𝕋 → Z) =>
              run_proc rk z₀ ζ q.1.1 (rk s) := (hP _).comp (measurable_fst.comp measurable_fst)
          have b2 := (run_mix_meas (Z := Z) rk (rk s)).comp (b1.prodMk measurable_snd)
          have b3 := (hζ s).comp (b1.prodMk (measurable_snd.comp
            (measurable_fst (α := (𝕋 → Ξ) × Ξ) (β := 𝕋 → Z))))
          exact (hu.measurable.comp (b2.prodMk b3)) hA
        -- the order of the integrations
        have h5 : MeasurePreserving (fun q : ((𝕋 → Ξ) × (𝕋 → Z)) × Ξ => ((q.1.1, q.2), q.1.2))
            (((Measure.pi fun _ : 𝕋 => η).prod (Measure.pi ρ)).prod η)
            (((Measure.pi fun _ : 𝕋 => η).prod η).prod (Measure.pi ρ)) := by
          have a1 : MeasurePreserving (fun q : ((𝕋 → Ξ) × (𝕋 → Z)) × Ξ => (q.1.1, q.1.2, q.2))
              (((Measure.pi fun _ : 𝕋 => η).prod (Measure.pi ρ)).prod η)
              ((Measure.pi fun _ : 𝕋 => η).prod ((Measure.pi ρ).prod η)) :=
            measurePreserving_prodAssoc _ _ _
          have a2 : MeasurePreserving (fun q : (𝕋 → Ξ) × (𝕋 → Z) × Ξ => (q.1, q.2.2, q.2.1))
              ((Measure.pi fun _ : 𝕋 => η).prod ((Measure.pi ρ).prod η))
              ((Measure.pi fun _ : 𝕋 => η).prod (η.prod (Measure.pi ρ))) :=
            (MeasurePreserving.id _).prod Measure.measurePreserving_swap
          have a3 : MeasurePreserving (fun q : (𝕋 → Ξ) × Ξ × (𝕋 → Z) => ((q.1, q.2.1), q.2.2))
              ((Measure.pi fun _ : 𝕋 => η).prod (η.prod (Measure.pi ρ)))
              (((Measure.pi fun _ : 𝕋 => η).prod η).prod (Measure.pi ρ)) :=
            (measurePreserving_prodAssoc _ _ _).symm
          exact a3.comp (a2.comp a1)
        rw [← h5.measure_preimage hS.nullMeasurableSet, Measure.measure_prod_null
          (h5.measurable hS)]
        refine h3.mono fun q hq => ?_
        have h6 : Measurable (ζ s (run_proc rk z₀ ζ q.1 (rk s))) :=
          (hζ s).comp measurable_prodMk_left
        have h7 : MeasurableSet {u | Function.update
            (run_mix rk (rk s) (run_proc rk z₀ ζ q.1 (rk s)) q.2) s u ∈ A} :=
          (hu.measurable.comp measurable_prodMk_left) hA
        have h8 := hd s (run_proc rk z₀ ζ q.1 (rk s)) hq
        rw [Measure.map_apply h6 h7] at h8
        exact h8
      · have h : ∀ q : (𝕋 → Ξ) × (𝕋 → Z), run_mix rk (t + 1) (run_proc rk z₀ ζ q.1 (t + 1)) q.2 =
            run_mix rk t (run_proc rk z₀ ζ q.1 t) q.2 := by
          intro q
          funext s
          have hne : rk s ≠ t := fun h => hs ⟨s, h⟩
          simp only [run_mix, run_proc, hne, ite_false]
          by_cases h2 : rk s < t
          · rw [ite_eq_left h2, ite_eq_left (by omega)]
          · rw [ite_eq_right h2, ite_eq_right (by omega)]
        simp only [h]
        exact ih
  have h1 := ae_of_ae_map (hM t).aemeasurable ((key t).ae_le hp)
  refine (Measure.ae_ae_of_ae_prod h1).mono fun x hx => ?_
  have : NeZero (Measure.pi ρ) := ⟨IsProbabilityMeasure.ne_zero _⟩
  obtain ⟨z, hz⟩ := hx.exists
  exact hinv _ _ hz

/-! ### Conditional probability of a test -/

/-- The conditional probability of `B` when the coordinates of rank below `t` are those of `w`. -/
def run_cond (rk : 𝕋 → ℕ) (t : ℕ) (B : Set (𝕋 → Z)) (w : 𝕋 → Z) : ℝ≥0∞ :=
  Measure.pi ρ {z | run_mix rk t w z ∈ B}

omit [DecidableEq 𝕋] in
/-- The conditional probability is measurable in a parameter and the state. -/
theorem run_cond_meas (rk : 𝕋 → ℕ) (t : ℕ) {B : Θ → Set (𝕋 → Z)}
    (hB : MeasurableSet {q : Θ × (𝕋 → Z) | q.2 ∈ B q.1}) :
    Measurable fun q : Θ × (𝕋 → Z) => run_cond ρ rk t (B q.1) q.2 := by
  have h : Measurable fun q : (Θ × (𝕋 → Z)) × (𝕋 → Z) => (q.1.1, run_mix rk t q.1.2 q.2) :=
    (measurable_fst.comp measurable_fst).prodMk ((run_mix_meas rk t).comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  exact measurable_measure_prodMk_left (h hB)

omit [DecidableEq 𝕋] [∀ s, IsProbabilityMeasure (ρ s)] in
/-- The conditional probability reads the coordinates of rank below `t` that the test reads. -/
theorem run_cond_congr (rk : 𝕋 → ℕ) (t : ℕ) {B B' : Set (𝕋 → Z)} {w w' : 𝕋 → Z}
    (h : ∀ z, run_mix rk t w z ∈ B ↔ run_mix rk t w' z ∈ B') :
    run_cond ρ rk t B w = run_cond ρ rk t B' w' := by
  unfold run_cond
  congr 1
  ext z
  exact h z

/-- The conditional probability is the average over the next coordinate. -/
theorem run_cond_tower {rk : 𝕋 → ℕ} (hrk : Function.Injective rk) (s : 𝕋) {B : Set (𝕋 → Z)}
    (hB : MeasurableSet B) (w : 𝕋 → Z) :
    run_cond ρ rk (rk s) B w =
      ∫⁻ u, run_cond ρ rk (rk s + 1) B (Function.update w s u) ∂ρ s := by
  have hu := run_pi_update ρ s
  have hm : ∀ t w, Measurable fun z : 𝕋 → Z => run_mix rk t w z := fun t w =>
    (run_mix_meas rk t).comp measurable_prodMk_left
  change Measure.pi ρ ((fun z => run_mix rk (rk s) w z) ⁻¹' B) = _
  rw [← hu.measure_preimage ((hm _ w) hB).nullMeasurableSet,
    Measure.prod_apply_symm (hu.measurable ((hm _ w) hB))]
  refine lintegral_congr fun u => ?_
  unfold run_cond
  congr 1
  ext z
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  rw [(run_mix_succ hrk w z u).1, (run_mix_succ hrk w z u).2]

/-- Markov's inequality for the next coordinate. -/
theorem run_cond_markov {rk : 𝕋 → ℕ} (hrk : Function.Injective rk) (s : 𝕋) {B : Set (𝕋 → Z)}
    (hB : MeasurableSet B) (w : 𝕋 → Z) (h : ℝ)
    (hP : run_cond ρ rk (rk s) B w ≤ ENNReal.ofReal (Real.exp (-(2 * h)))) :
    ρ s {u | ENNReal.ofReal (Real.exp (-h)) <
      run_cond ρ rk (rk s + 1) B (Function.update w s u)} ≤ ENNReal.ofReal (Real.exp (-h)) := by
  have h0 : ENNReal.ofReal (Real.exp (-h)) ≠ 0 := by
    simp [Real.exp_pos]
  have hm : Measurable fun u => run_cond ρ rk (rk s + 1) B (Function.update w s u) := by
    have h1 : Measurable fun u : Z => Function.update w s u :=
      (run_pi_update ρ s).measurable.comp measurable_prodMk_left
    have h2 := run_cond_meas (Θ := Unit) ρ rk (rk s + 1) (B := fun _ => B)
      (measurable_snd hB)
    exact h2.comp (measurable_const (a := ()) |>.prodMk h1)
  have h1 := mul_meas_ge_le_lintegral (μ := ρ s) hm (ENNReal.ofReal (Real.exp (-h)))
  rw [← run_cond_tower ρ hrk s hB w] at h1
  have h2 : ENNReal.ofReal (Real.exp (-h)) * ρ s {u | ENNReal.ofReal (Real.exp (-h)) ≤
      run_cond ρ rk (rk s + 1) B (Function.update w s u)} ≤
      ENNReal.ofReal (Real.exp (-h)) * ENNReal.ofReal (Real.exp (-h)) := by
    refine (h1.trans hP).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    ring_nf
  have h3 : {u | ENNReal.ofReal (Real.exp (-h)) <
      run_cond ρ rk (rk s + 1) B (Function.update w s u)} ⊆ {u | ENNReal.ofReal (Real.exp (-h)) ≤
        run_cond ρ rk (rk s + 1) B (Function.update w s u)} := by
    intro u hu
    simp only [Set.mem_ofPred_eq] at hu ⊢
    exact hu.le
  exact (measure_mono h3).trans
    ((ENNReal.mul_le_mul_iff_right h0 ENNReal.ofReal_ne_top).1 h2)

omit [∀ s, IsProbabilityMeasure (ρ s)] [DecidableEq 𝕋] in
/-- At the end of the tests the conditional probability is the indicator of the test. -/
theorem run_cond_end (rk : 𝕋 → ℕ) (t : ℕ) {B : Set (𝕋 → Z)} {w : 𝕋 → Z}
    [IsProbabilityMeasure (Measure.pi ρ)] (hB : ∀ z, run_mix rk t w z ∈ B ↔ w ∈ B)
    (h : run_cond ρ rk t B w < 1) : w ∉ B := by
  intro hw
  refine h.ne ?_
  unfold run_cond
  have h1 : {z | run_mix rk t w z ∈ B} = Set.univ :=
    Set.eq_univ_of_forall fun z => (hB z).2 hw
  rw [h1, measure_univ]

/-! ### Conditional moments -/

/-- A bound of the integral over the variable of one coordinate gives the conditional bound on
every event of the past. -/
theorem run_proc_mom (s : 𝕋) (J : 𝕋 → Prop) (hs : ¬ J s) {E : Set (𝕋 → Ξ)}
    (hE : MeasurableSet[⨆ s', ⨆ (_ : J s'),
      MeasurableSpace.comap (fun x : 𝕋 → Ξ => x s') inferInstance] E)
    {g : (𝕋 → Ξ) → ℝ≥0∞} (hg : Measurable g) (ε : ℝ≥0∞)
    (h : ∀ x, ∫⁻ ξ, g (Function.update x s ξ) ∂η ≤ ε) :
    ∫⁻ x in E, g x ∂(Measure.pi fun _ : 𝕋 => η) ≤ ε * (Measure.pi fun _ : 𝕋 => η) E := by
  have hu := run_pi_update (fun _ : 𝕋 => η) s
  have hle : (⨆ s', ⨆ (_ : J s'), MeasurableSpace.comap (fun x : 𝕋 → Ξ => x s') inferInstance) ≤
      (inferInstance : MeasurableSpace (𝕋 → Ξ)) :=
    iSup₂_le fun s' _ => (measurable_pi_apply s').comap_le
  have hE' : MeasurableSet E := hle _ hE
  -- an event of the past does not read the coordinate
  have hinv : ∀ x ξ, Function.update x s ξ ∈ E ↔ x ∈ E := by
    intro x ξ
    have h1 : Measurable[⨆ s', ⨆ (_ : J s'),
        MeasurableSpace.comap (fun x : 𝕋 → Ξ => x s') inferInstance,
        ⨆ s', ⨆ (_ : J s'), MeasurableSpace.comap (fun x : 𝕋 → Ξ => x s') inferInstance]
        (id : (𝕋 → Ξ) → 𝕋 → Ξ) := measurable_id
    have h2 : (⨆ s', ⨆ (_ : J s'), MeasurableSpace.comap (fun x : 𝕋 → Ξ => x s') inferInstance) ≤
        MeasurableSpace.comap (fun (x : 𝕋 → Ξ) (s' : {s' // J s'}) => x s') inferInstance := by
      refine iSup₂_le fun s' hs' => ?_
      have h3 : (fun x : 𝕋 → Ξ => x s') =
          (fun y : {s' // J s'} → Ξ => y ⟨s', hs'⟩) ∘ fun x s' => x s' := rfl
      rw [h3, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le
    obtain ⟨E₀, -, rfl⟩ := h2 _ hE
    simp only [Set.mem_preimage]
    have h4 : (fun s' : {s' // J s'} => Function.update x s ξ s'.1) = fun s' => x s'.1 := by
      funext s'
      have hne : s'.1 ≠ s := fun h => hs (h ▸ s'.property)
      exact Function.update_of_ne hne _ _
    rw [h4]
  have h1 : ∫⁻ x in E, g x ∂(Measure.pi fun _ : 𝕋 => η) =
      ∫⁻ x, ∫⁻ ξ, E.indicator g (Function.update x s ξ) ∂η ∂(Measure.pi fun _ : 𝕋 => η) := by
    rw [← lintegral_indicator hE']
    conv_lhs => rw [← hu.map_eq]
    rw [lintegral_map (hg.indicator hE') hu.measurable]
    exact lintegral_prod _ ((hg.indicator hE').comp hu.measurable).aemeasurable
  rw [h1]
  have h2 : ∀ x, ∫⁻ ξ, E.indicator g (Function.update x s ξ) ∂η ≤ E.indicator (fun _ => ε) x := by
    intro x
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx]
      refine le_trans (le_of_eq (lintegral_congr fun ξ => ?_)) (h x)
      exact Set.indicator_of_mem ((hinv x ξ).2 hx) _
    · rw [Set.indicator_of_notMem hx]
      refine le_of_eq ((lintegral_congr fun ξ => ?_).trans lintegral_zero)
      exact Set.indicator_of_notMem (fun h' => hx ((hinv x ξ).1 h')) _
  refine (lintegral_mono h2).trans (le_of_eq ?_)
  rw [lintegral_indicator hE', setLIntegral_const]

end Proc

end Anderson2D.Assign
