module

public import Anderson2D.Clock.Space

/-!
# One step of the contact clocks

The conditional mean and second moment of the jump part of one step against the generator and the
squared-jump rate, the endpoint rules for both, and the conditional exponential moment of the
compensated jump part.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal Classical

noncomputable section

namespace Anderson2D.Clock

open Anderson2D.Grid

variable {m n : ℕ} {ι : Type*} [Fintype ι]

/-! ### Freezing the past -/

/-- With `X` measurable for `𝓖` and `Y` independent of `𝓖`, the conditional expectation given `𝓖`
of a bounded measurable `φ(X, Y)` is `∫ φ(X, y)` against the law of `Y`. -/
private theorem step_freeze {Ω α β : Type*} {𝓖 m0 : MeasurableSpace Ω} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hle : 𝓖 ≤ m0) {X : Ω → α} {Y : Ω → β} (hX : Measurable[𝓖] X) (hY : Measurable Y)
    (hind : Indep 𝓖 (MeasurableSpace.comap Y inferInstance) μ) {φ : α × β → ℝ}
    (hφ : Measurable φ) {C : ℝ} (hC : ∀ p, |φ p| ≤ C) :
    μ[fun ω => φ (X ω, Y ω) | 𝓖] =ᵐ[μ] fun ω => ∫ y, φ (X ω, y) ∂(μ.map Y) := by
  have hXm : Measurable X := hX.mono hle le_rfl
  set ψ : α → ℝ := fun x => ∫ y, φ (x, y) ∂(μ.map Y) with hψ
  have hψm : Measurable ψ :=
    (hφ.stronglyMeasurable.integral_prod_right' (ν := μ.map Y)).measurable
  have hψb : ∀ x, |ψ x| ≤ C := by
    intro x
    have := norm_integral_le_of_norm_le_const (μ := μ.map Y) (f := fun y => φ (x, y)) (C := C)
      (ae_of_all _ fun y => by simpa [Real.norm_eq_abs] using hC (x, y))
    simpa [Real.norm_eq_abs] using this
  have hfi : Integrable (fun ω => φ (X ω, Y ω)) μ :=
    Integrable.of_bound (hφ.comp (hXm.prodMk hY)).aestronglyMeasurable C
      (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hC _)
  have hgi : Integrable (fun ω => ψ (X ω)) μ :=
    Integrable.of_bound (hψm.comp hXm).aestronglyMeasurable C
      (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hψb _)
  have hgm : StronglyMeasurable[𝓖] (fun ω => ψ (X ω)) := (hψm.comp hX).stronglyMeasurable
  refine (ae_eq_condExp_of_forall_setIntegral_eq hle hfi (fun s _ _ => hgi.integrableOn) ?_
    hgm.aestronglyMeasurable).symm
  intro s hs _
  set U : Ω → ℝ × α := fun ω => (s.indicator (fun _ => (1 : ℝ)) ω, X ω) with hU
  have hUm𝓖 : Measurable[𝓖] U := (measurable_const.indicator hs).prodMk hX
  have hUm : Measurable U := hUm𝓖.mono hle le_rfl
  have hind' : IndepFun U Y μ := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left hind hUm𝓖.comap_le
  set Φ : (ℝ × α) × β → ℝ := fun p => if p.1.1 = 1 then φ (p.1.2, p.2) else 0 with hΦ
  have hΦm : Measurable Φ :=
    Measurable.ite (measurableSet_eq_fun (measurable_fst.comp measurable_fst) measurable_const)
      (hφ.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)) measurable_const
  have hΦb : ∀ p, |Φ p| ≤ |C| := by
    intro p
    simp only [hΦ]
    split_ifs
    · exact (hC _).trans (le_abs_self C)
    · simp
  have hΦi : Integrable Φ ((μ.map U).prod (μ.map Y)) :=
    Integrable.of_bound hΦm.aestronglyMeasurable |C|
      (ae_of_all _ fun p => by simpa [Real.norm_eq_abs] using hΦb p)
  have hin : Measurable fun u => ∫ y, Φ (u, y) ∂(μ.map Y) :=
    (hΦm.stronglyMeasurable.integral_prod_right' (ν := μ.map Y)).measurable
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hUm.aemeasurable hY.aemeasurable).1 hind'
  have hpt : ∀ ω, ∫ y, Φ (U ω, y) ∂(μ.map Y) = s.indicator (fun ω => ψ (X ω)) ω := by
    intro ω
    by_cases hω : ω ∈ s
    · simp [hΦ, hU, hω, hψ]
    · simp [hΦ, hU, hω]
  have hpt' : ∀ ω, Φ (U ω, Y ω) = s.indicator (fun ω => φ (X ω, Y ω)) ω := by
    intro ω
    by_cases hω : ω ∈ s
    · simp [hΦ, hU, hω]
    · simp [hΦ, hU, hω]
  calc ∫ ω in s, ψ (X ω) ∂μ = ∫ ω, ∫ y, Φ (U ω, y) ∂(μ.map Y) ∂μ := by
        rw [← integral_indicator (hle s hs)]
        exact integral_congr_ae (ae_of_all _ fun ω => (hpt ω).symm)
    _ = ∫ u, ∫ y, Φ (u, y) ∂(μ.map Y) ∂(μ.map U) :=
        (integral_map hUm.aemeasurable hin.aestronglyMeasurable).symm
    _ = ∫ p, Φ p ∂((μ.map U).prod (μ.map Y)) := (integral_prod _ hΦi).symm
    _ = ∫ p, Φ p ∂(μ.map fun ω => (U ω, Y ω)) := by rw [hmap]
    _ = ∫ ω, Φ (U ω, Y ω) ∂μ :=
        integral_map (hUm.prodMk hY).aemeasurable hΦm.aestronglyMeasurable
    _ = ∫ ω in s, φ (X ω, Y ω) ∂μ := by
        rw [← integral_indicator (hle s hs)]
        exact integral_congr_ae (ae_of_all _ fun ω => hpt' ω)

/-! ### One step of the coins -/

/-- The copies outside `A` whose coin in `c` is true: the closing set of a step from the rung set
`A`. -/
def step_closing (A : Finset (Fin m)) (c : Fin m → Bool) : Finset (Fin m) :=
  univ.filter (fun a => c a = true) \ A

/-- The shifts `y` with the coordinates in `B` replaced by those of `z`. -/
def step_upd (y : Fin m → ℝ) (B : Finset (Fin m)) (z : Fin m → ℝ) : Fin m → ℝ :=
  fun a => if a ∈ B then z a else y a

/-- The jump of `F` at time `s` from the state `(A, y)` under the seed `x` of one step: the copies
of `step_closing A x.1` close and take their shifts from `x.2`. -/
def step_jump (F : Finset (Fin m) → (Fin m → ℝ) → ℝ → ℝ) (s : ℝ) (A : Finset (Fin m))
    (y : Fin m → ℝ) (x : ClockSeed m) : ℝ :=
  F (A ∪ step_closing A x.1) (step_upd y (step_closing A x.1) x.2) s - F A y s

/-- The coin indicator `1{c a}`. -/
def step_ind (a : Fin m) (c : Fin m → Bool) : ℝ := if c a = true then 1 else 0

omit [Fintype ι] in
/-- The closing set is the set of copies of `Aᶜ` with a true coin. -/
private theorem step_closing_eq (A : Finset (Fin m)) (c : Fin m → Bool) :
    step_closing A c = Aᶜ.filter (fun a => c a = true) := by
  ext a
  simp [step_closing, and_comm]

/-- The number of closing copies as a sum of coin indicators. -/
private theorem step_card_closing (A : Finset (Fin m)) (c : Fin m → Bool) :
    ((step_closing A c).card : ℝ) = ∑ a ∈ Aᶜ, step_ind a c := by
  rw [step_closing_eq, natCast_card_filter]
  rfl

/-- A sum over the closing set as a sum of coin indicators. -/
private theorem step_sum_closing (A : Finset (Fin m)) (c : Fin m → Bool) (f : Fin m → ℝ) :
    ∑ a ∈ step_closing A c, f a = ∑ a ∈ Aᶜ, step_ind a c * f a := by
  rw [step_closing_eq, sum_filter]
  refine sum_congr rfl fun a _ => ?_
  unfold step_ind
  split_ifs <;> simp

/-- The mean of a function of one coin under the product Bernoulli law. -/
private theorem step_bern_eval (q : unitInterval) (a : Fin m) (f : Bool → ℝ) :
    ∫ c, f (c a) ∂(Measure.pi fun _ : Fin m => bernoulliMeasure true false q) =
      q * f true + (1 - q) * f false := by
  have hmp := measurePreserving_eval (fun _ : Fin m => bernoulliMeasure true false q) a
  rw [← integral_map (measurable_pi_apply a).aemeasurable
    (measurable_of_countable f).aestronglyMeasurable, hmp.map_eq, integral_bernoulliMeasure]
  simp [smul_eq_mul]

/-- Each coin indicator has mean `q`. -/
private theorem step_bern_ind (q : unitInterval) (a : Fin m) :
    ∫ c, step_ind a c ∂(Measure.pi fun _ : Fin m => bernoulliMeasure true false q) = q := by
  have := step_bern_eval q a (fun b => if b = true then (1 : ℝ) else 0)
  simpa [step_ind] using this

/-- Two distinct coin indicators have product mean `q²`. -/
private theorem step_bern_pair (q : unitInterval) {a b : Fin m} (hab : a ≠ b) :
    ∫ c, step_ind a c * step_ind b c
        ∂(Measure.pi fun _ : Fin m => bernoulliMeasure true false q) = (q : ℝ) ^ 2 := by
  set κ := Measure.pi fun _ : Fin m => bernoulliMeasure true false q with hκ
  have hind : iIndepFun (fun i (c : Fin m → Bool) => c i) κ :=
    iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  have hm := IndepFun.measure_inter_preimage_eq_mul (hind.indepFun hab) {true} {true}
    (measurableSet_singleton _) (measurableSet_singleton _)
  have hS : ∀ i : Fin m, MeasurableSet ((fun c : Fin m → Bool => c i) ⁻¹' {true}) :=
    fun i => measurable_pi_apply i (measurableSet_singleton true)
  have hset : ∀ i : Fin m, ∫ c, step_ind i c ∂κ = κ.real ((fun c => c i) ⁻¹' {true}) := by
    intro i
    rw [← integral_indicator_one (hS i)]
    congr 1
    funext c
    simp [step_ind, Set.indicator_apply]
  have hpt : (fun c => step_ind a c * step_ind b c) =
      ((fun c : Fin m → Bool => c a) ⁻¹' {true} ∩ (fun c => c b) ⁻¹' {true}).indicator 1 := by
    funext c
    by_cases ha : c a = true <;> by_cases hb : c b = true <;> simp [step_ind, ha, hb]
  rw [hpt, integral_indicator_one ((hS a).inter (hS b)), measureReal_def, hm, ENNReal.toReal_mul,
    ← measureReal_def, ← measureReal_def, ← hset, ← hset, step_bern_ind, step_bern_ind, sq]

/-- The mean of `N(N − 1)`, with `N` the number of closing copies, is `|Aᶜ|(|Aᶜ| − 1)q²`. -/
private theorem step_bern_pairs (q : unitInterval) (A : Finset (Fin m)) :
    ∫ c, (((step_closing A c).card : ℝ) ^ 2 - (step_closing A c).card)
        ∂(Measure.pi fun _ : Fin m => bernoulliMeasure true false q) =
      (((Aᶜ.card : ℝ) ^ 2 - Aᶜ.card) * (q : ℝ) ^ 2) := by
  have hpt : ∀ c : Fin m → Bool,
      ((step_closing A c).card : ℝ) ^ 2 - (step_closing A c).card =
        ∑ a ∈ Aᶜ, ∑ b ∈ Aᶜ.erase a, step_ind a c * step_ind b c := by
    intro c
    rw [step_card_closing, sq, sum_mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun a ha => ?_
    rw [← add_sum_erase _ _ ha]
    have : step_ind a c * step_ind a c = step_ind a c := by
      unfold step_ind; split_ifs <;> simp
    rw [this]
    ring
  simp_rw [hpt]
  rw [integral_finsetSum _ fun a _ => Integrable.of_finite]
  rw [sum_congr rfl fun a _ => integral_finsetSum _ fun b _ => Integrable.of_finite]
  rw [sum_congr rfl fun a _ => sum_congr rfl fun b hb =>
    step_bern_pair q (Finset.ne_of_mem_erase hb).symm]
  simp only [sum_const, nsmul_eq_mul]
  rw [sum_congr rfl fun a ha => by rw [card_erase_of_mem ha]]
  rw [sum_const, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos Aᶜ.card with h0 | hpos
  · simp [h0]
  · rw [Nat.cast_sub hpos]
    push_cast
    ring

/-- The mean number of closing copies is `|Aᶜ|q`. -/
private theorem step_bern_card (q : unitInterval) (A : Finset (Fin m)) :
    ∫ c, ((step_closing A c).card : ℝ)
        ∂(Measure.pi fun _ : Fin m => bernoulliMeasure true false q) = Aᶜ.card * q := by
  simp_rw [step_card_closing]
  rw [integral_finsetSum _ fun a _ => Integrable.of_finite]
  simp [step_bern_ind]

/-- `u(u − 1) ≤ m(m − 1)` for naturals `u ≤ m`. -/
private theorem step_pairs_le {u : ℕ} (hu : u ≤ m) :
    ((u : ℝ) ^ 2 - u) ≤ (m : ℝ) ^ 2 - m := by
  have h1 : (u : ℝ) ≤ m := by exact_mod_cast hu
  rcases Nat.eq_zero_or_pos u with h0 | hpos
  · subst h0
    have : (0 : ℝ) ≤ (m : ℝ) ^ 2 - m := by
      rcases Nat.eq_zero_or_pos m with hm | hm
      · simp [hm]
      · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
        nlinarith
    simpa using this
  · have : (1 : ℝ) ≤ u := by exact_mod_cast hpos
    nlinarith

/-- `0 ≤ u(u − 1)` for a natural `u`. -/
private theorem step_pairs_nonneg (u : ℕ) : (0 : ℝ) ≤ (u : ℝ) ^ 2 - u := by
  rcases Nat.eq_zero_or_pos u with h0 | hpos
  · simp [h0]
  · have : (1 : ℝ) ≤ u := by exact_mod_cast hpos
    nlinarith

/-- The remainder of `Ψ(B)` after its singleton terms is at most `(3/2)K|B|(|B| − 1)`. -/
private theorem step_rem_bound (Ψ : Finset (Fin m) → ℝ) {K : ℝ} (hΨ0 : Ψ ∅ = 0)
    (hK : ∀ B, |Ψ B| ≤ K) (B : Finset (Fin m)) :
    |Ψ B - ∑ a ∈ B, Ψ {a}| ≤ 3 / 2 * K * ((B.card : ℝ) ^ 2 - B.card) := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK ∅)
  rcases Nat.lt_or_ge B.card 2 with hc | hc
  · interval_cases hB : B.card
    · rw [card_eq_zero] at hB
      subst hB
      simp [hΨ0]
    · obtain ⟨a, rfl⟩ := card_eq_one.1 hB
      simp
  · have hsum : |∑ a ∈ B, Ψ {a}| ≤ B.card * K := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine (sum_le_sum fun a _ => hK {a}).trans ?_
      simp
    have h2 : (2 : ℝ) ≤ B.card := by exact_mod_cast hc
    calc |Ψ B - ∑ a ∈ B, Ψ {a}| ≤ |Ψ B| + |∑ a ∈ B, Ψ {a}| := abs_sub _ _
      _ ≤ K + B.card * K := add_le_add (hK B) hsum
      _ ≤ 3 / 2 * K * ((B.card : ℝ) ^ 2 - B.card) := by
          nlinarith [mul_nonneg hK0 (mul_nonneg (by linarith : (0 : ℝ) ≤ 3 * B.card + 1)
            (by linarith : (0 : ℝ) ≤ B.card - 2))]

/-- One step of the coins: the mean of `Ψ` over the closing set against `h ∑_{a ∉ A} Ψ{a}`, for
`Ψ ∅ = 0`, `|Ψ| ≤ K` and a closing probability `q` with `0 ≤ q ≤ h` and `h − q ≤ h²`. -/
private theorem step_bern_bound {q : unitInterval} {h K : ℝ} (hqh : (q : ℝ) ≤ h)
    (hhq : h - q ≤ h ^ 2) (A : Finset (Fin m)) (Ψ : Finset (Fin m) → ℝ) (hΨ0 : Ψ ∅ = 0)
    (hK : ∀ B, |Ψ B| ≤ K) :
    |∫ c, Ψ (step_closing A c) ∂(Measure.pi fun _ : Fin m => bernoulliMeasure true false q) -
        h * ∑ a ∈ Aᶜ, Ψ {a}| ≤ 3 * m ^ 2 * K * h ^ 2 / 2 := by
  set κ := Measure.pi fun _ : Fin m => bernoulliMeasure true false q with hκ
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK ∅)
  have hq0 : (0 : ℝ) ≤ q := unitInterval.nonneg q
  set R : (Fin m → Bool) → ℝ := fun c =>
    Ψ (step_closing A c) - ∑ a ∈ step_closing A c, Ψ {a} with hR
  have hsplit : ∫ c, Ψ (step_closing A c) ∂κ =
      (∑ a ∈ Aᶜ, (q : ℝ) * Ψ {a}) + ∫ c, R c ∂κ := by
    have : ∀ c, Ψ (step_closing A c) = (∑ a ∈ Aᶜ, step_ind a c * Ψ {a}) + R c := by
      intro c
      simp only [hR, step_sum_closing]
      ring
    simp_rw [this]
    rw [integral_add Integrable.of_finite Integrable.of_finite,
      integral_finsetSum _ fun a _ => Integrable.of_finite]
    congr 1
    refine sum_congr rfl fun a _ => ?_
    rw [integral_mul_const, step_bern_ind]
  have hRb : |∫ c, R c ∂κ| ≤ 3 / 2 * K * (((Aᶜ.card : ℝ) ^ 2 - Aᶜ.card) * (q : ℝ) ^ 2) := by
    refine (abs_integral_le_integral_abs).trans ?_
    rw [← step_bern_pairs, ← integral_const_mul]
    exact integral_mono Integrable.of_finite Integrable.of_finite fun c =>
      step_rem_bound Ψ hΨ0 hK _
  have hlin : |(∑ a ∈ Aᶜ, (q : ℝ) * Ψ {a}) - h * ∑ a ∈ Aᶜ, Ψ {a}| ≤ m * K * h ^ 2 := by
    rw [mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ a ∈ Aᶜ, |(q : ℝ) * Ψ {a} - h * Ψ {a}| ≤ K * h ^ 2 := by
      intro a _
      rw [← sub_mul, abs_mul, abs_sub_comm, abs_of_nonneg (by linarith)]
      calc (h - q) * |Ψ {a}| ≤ h ^ 2 * K :=
            mul_le_mul hhq (hK _) (abs_nonneg _) (by positivity)
        _ = K * h ^ 2 := by ring
    refine (sum_le_sum hterm).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have hc : (Aᶜ.card : ℝ) ≤ m := by
      exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin m)
    have : 0 ≤ K * h ^ 2 := by positivity
    nlinarith
  have hpairs : ((Aᶜ.card : ℝ) ^ 2 - Aᶜ.card) * (q : ℝ) ^ 2 ≤ ((m : ℝ) ^ 2 - m) * h ^ 2 :=
    mul_le_mul (step_pairs_le ((card_le_univ _).trans_eq (Fintype.card_fin m)))
      (pow_le_pow_left₀ hq0 hqh 2) (sq_nonneg _) (step_pairs_nonneg m)
  rw [hsplit]
  calc |(∑ a ∈ Aᶜ, (q : ℝ) * Ψ {a}) + ∫ c, R c ∂κ - h * ∑ a ∈ Aᶜ, Ψ {a}|
      ≤ |(∑ a ∈ Aᶜ, (q : ℝ) * Ψ {a}) - h * ∑ a ∈ Aᶜ, Ψ {a}| + |∫ c, R c ∂κ| := by
        rw [add_sub_right_comm]; exact abs_add_le _ _
    _ ≤ m * K * h ^ 2 + 3 / 2 * K * (((m : ℝ) ^ 2 - m) * h ^ 2) := by
        refine add_le_add hlin (hRb.trans ?_)
        exact mul_le_mul_of_nonneg_left hpairs (by positivity)
    _ ≤ 3 * m ^ 2 * K * h ^ 2 / 2 := by
        have : 0 ≤ (m : ℝ) * K * h ^ 2 := by positivity
        nlinarith

/-! ### One step of the seed -/

/-- The closing probability `1 − e^{−h}` satisfies `h − h² ≤ 1 − e^{−h} ≤ h` for `h ≥ 0`. -/
private theorem step_prob_bounds {h : ℝ} (hh : 0 ≤ h) :
    (clockProb h : ℝ) = 1 - Real.exp (-h) ∧ (clockProb h : ℝ) ≤ h ∧ h - clockProb h ≤ h ^ 2 := by
  have h1 : Real.exp (-h) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 hh)
  have h2 := (Real.exp_pos (-h)).le
  have hq : (clockProb h : ℝ) = 1 - Real.exp (-h) := by
    unfold clockProb
    rw [Set.projIcc_of_mem zero_le_one ⟨by linarith, by linarith⟩]
  refine ⟨hq, ?_, ?_⟩
  · rw [hq]
    linarith [Real.add_one_le_exp (-h)]
  · rw [hq]
    rcases le_or_gt h 1 with hle | hgt
    · have := Real.abs_exp_sub_one_sub_id_le (x := -h)
        (by rw [abs_neg, abs_of_nonneg hh]; exact hle)
      rw [abs_le] at this
      nlinarith [this.2]
    · nlinarith

/-- The update of the shifts on `B` is measurable in the pair `(y, z)`. -/
private theorem step_upd_measurable (B : Finset (Fin m)) :
    Measurable fun p : (Fin m → ℝ) × (Fin m → ℝ) => step_upd p.1 B p.2 := by
  refine measurable_pi_iff.2 fun a => ?_
  by_cases ha : a ∈ B
  · simp only [step_upd, ha, ite_true]
    exact (measurable_pi_apply a).comp measurable_snd
  · simp only [step_upd, ha, ite_false]
    exact (measurable_pi_apply a).comp measurable_fst

omit [Fintype ι] in
/-- Updating on the empty set changes nothing. -/
private theorem step_upd_empty (y z : Fin m → ℝ) : step_upd y ∅ z = y := by
  funext a
  simp [step_upd]

omit [Fintype ι] in
/-- Updating on a singleton is `Function.update`. -/
private theorem step_upd_singleton (y z : Fin m → ℝ) (a : Fin m) :
    step_upd y {a} z = Function.update y a (z a) := by
  funext b
  by_cases hb : b = a
  · subst hb; simp [step_upd]
  · simp [step_upd, hb]

/-- The jump `g(step_jump F s A y x)` is measurable jointly in the state `(A, y)` and the seed
`x`. -/
private theorem step_jump_measurable {F : Finset (Fin m) → (Fin m → ℝ) → ℝ → ℝ}
    (hFm : ∀ A s, Measurable fun y => F A y s) (s : ℝ) {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable fun p : (Finset (Fin m) × (Fin m → ℝ)) × ClockSeed m =>
      g (step_jump F s p.1.1 p.1.2 p.2) := by
  have h' : Measurable fun r : (Finset (Fin m) × (Fin m → Bool)) × ((Fin m → ℝ) × (Fin m → ℝ)) =>
      g (F (r.1.1 ∪ step_closing r.1.1 r.1.2) (step_upd r.2.1 (step_closing r.1.1 r.1.2) r.2.2) s -
        F r.1.1 r.2.1 s) := by
    refine measurable_from_prod_countable_right fun Ac => ?_
    have h1 : Measurable fun yz : (Fin m → ℝ) × (Fin m → ℝ) =>
        F (Ac.1 ∪ step_closing Ac.1 Ac.2) (step_upd yz.1 (step_closing Ac.1 Ac.2) yz.2) s :=
      (hFm _ _).comp (step_upd_measurable _)
    have h2 : Measurable fun yz : (Fin m → ℝ) × (Fin m → ℝ) => F Ac.1 yz.1 s :=
      (hFm _ _).comp measurable_fst
    exact hg.comp (h1.fun_sub h2)
  have hem : Measurable fun p : (Finset (Fin m) × (Fin m → ℝ)) × ClockSeed m =>
      ((p.1.1, p.2.1), (p.1.2, p.2.2)) :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  have := h'.comp hem
  unfold step_jump
  exact this

/-- The jump `g(step_jump F s A y ·)` at a fixed state is measurable in the seed. -/
private theorem step_jump_measurable_seed {F : Finset (Fin m) → (Fin m → ℝ) → ℝ → ℝ}
    (hFm : ∀ A s, Measurable fun y => F A y s) (s : ℝ) {g : ℝ → ℝ} (hg : Measurable g)
    (A : Finset (Fin m)) (y : Fin m → ℝ) :
    Measurable fun x : ClockSeed m => g (step_jump F s A y x) := by
  have := (step_jump_measurable hFm s hg).comp
    ((measurable_const (a := (A, y))).prodMk (measurable_id (α := ClockSeed m)))
  exact this

/-- The jump is bounded by `2‖F‖`. -/
private theorem step_jump_bound {F : Finset (Fin m) → (Fin m → ℝ) → ℝ → ℝ} {Fb : ℝ}
    (hFb : ∀ A y s, |F A y s| ≤ Fb) (s : ℝ) (A : Finset (Fin m)) (y : Fin m → ℝ)
    (x : ClockSeed m) : |step_jump F s A y x| ≤ 2 * Fb := by
  unfold step_jump
  calc _ ≤ |F (A ∪ step_closing A x.1) (step_upd y (step_closing A x.1) x.2) s| + |F A y s| :=
        abs_sub _ _
    _ ≤ Fb + Fb := add_le_add (hFb _ _ _) (hFb _ _ _)
    _ = 2 * Fb := by ring

/-- One step of the seed: the mean of `g` of the jump against `h ∑_{a ∉ A} 𝖤_a g(Δ_a)`, for
`g 0 = 0` and `|g t| ≤ K` for `|t| ≤ 2‖F‖`. -/
private theorem step_seed_bound (ν : Fin m → Measure ℝ) [∀ a, IsProbabilityMeasure (ν a)]
    {F : Finset (Fin m) → (Fin m → ℝ) → ℝ → ℝ} {Fb K h : ℝ}
    (hFm : ∀ A s, Measurable fun y => F A y s) (hFb : ∀ A y s, |F A y s| ≤ Fb)
    {g : ℝ → ℝ} (hg : Measurable g) (hg0 : g 0 = 0) (hgK : ∀ t, |t| ≤ 2 * Fb → |g t| ≤ K)
    (hh : 0 ≤ h) (s : ℝ) (A : Finset (Fin m)) (y : Fin m → ℝ) :
    |∫ x, g (step_jump F s A y x) ∂((Measure.pi fun _ : Fin m =>
          bernoulliMeasure true false (clockProb h)).prod (Measure.pi ν)) -
        h * ∑ a ∈ Aᶜ, ∫ z, g (F (insert a A) (Function.update y a z) s - F A y s) ∂(ν a)| ≤
      3 * m ^ 2 * K * h ^ 2 / 2 := by
  obtain ⟨-, hqh, hhq⟩ := step_prob_bounds hh
  set Ψ : Finset (Fin m) → ℝ := fun B =>
    ∫ z, g (F (A ∪ B) (step_upd y B z) s - F A y s) ∂(Measure.pi ν) with hΨ
  have hgb : ∀ x, |g (step_jump F s A y x)| ≤ K := fun x => hgK _ (step_jump_bound hFb s A y x)
  have hint : Integrable (fun x => g (step_jump F s A y x)) ((Measure.pi fun _ : Fin m =>
      bernoulliMeasure true false (clockProb h)).prod (Measure.pi ν)) :=
    Integrable.of_bound (step_jump_measurable_seed hFm s hg A y).aestronglyMeasurable K
      (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hgb x)
  have hprod : ∫ x, g (step_jump F s A y x) ∂((Measure.pi fun _ : Fin m =>
      bernoulliMeasure true false (clockProb h)).prod (Measure.pi ν)) =
      ∫ c, Ψ (step_closing A c) ∂(Measure.pi fun _ : Fin m =>
        bernoulliMeasure true false (clockProb h)) := integral_prod _ hint
  have hΨ0 : Ψ ∅ = 0 := by simp [hΨ, step_upd_empty, hg0]
  have hΨK : ∀ B, |Ψ B| ≤ K := by
    intro B
    have := norm_integral_le_of_norm_le_const (μ := Measure.pi ν)
      (f := fun z => g (F (A ∪ B) (step_upd y B z) s - F A y s)) (C := K)
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs]
        refine hgK _ ?_
        calc _ ≤ |F (A ∪ B) (step_upd y B z) s| + |F A y s| := abs_sub _ _
          _ ≤ Fb + Fb := add_le_add (hFb _ _ _) (hFb _ _ _)
          _ = 2 * Fb := by ring)
    simpa [Real.norm_eq_abs] using this
  have hΨa : ∀ a ∈ Aᶜ, Ψ {a} =
      ∫ z, g (F (insert a A) (Function.update y a z) s - F A y s) ∂(ν a) := by
    intro a _
    simp only [hΨ, step_upd_singleton, union_singleton]
    have hmp := measurePreserving_eval ν a
    have hG : Measurable fun w : ℝ => g (F (insert a A) (Function.update y a w) s - F A y s) :=
      hg.comp (((hFm _ _).comp (measurable_update y)).sub_const _)
    rw [← hmp.map_eq, integral_map (measurable_pi_apply a).aemeasurable hG.aestronglyMeasurable]
  rw [hprod, ← sum_congr rfl hΨa]
  exact step_bern_bound hqh hhq A Ψ hΨ0 hΨK

/-- With at most one closing copy, the jump is bounded by a bound `J ≥ 0` of single jumps. -/
private theorem step_jump_small {F : Finset (Fin m) → (Fin m → ℝ) → ℝ → ℝ} {J : ℝ}
    (hJ : ∀ A y s a z, a ∉ A → |F (insert a A) (Function.update y a z) s - F A y s| ≤ J)
    (hJ0 : 0 ≤ J) (s : ℝ) (A : Finset (Fin m)) (y : Fin m → ℝ) (x : ClockSeed m)
    (hx : (step_closing A x.1).card ≤ 1) : |step_jump F s A y x| ≤ J := by
  interval_cases hc : (step_closing A x.1).card
  · rw [card_eq_zero] at hc
    simp [step_jump, hc, step_upd_empty, hJ0]
  · obtain ⟨a, ha⟩ := card_eq_one.1 hc
    have haA : a ∉ A := by
      have : a ∈ step_closing A x.1 := by rw [ha]; exact mem_singleton_self a
      exact (mem_sdiff.1 this).2
    unfold step_jump
    rw [ha, step_upd_singleton, union_singleton]
    exact hJ _ _ _ _ _ haA

omit [Fintype ι] in
/-- With no closing copy, the jump is `0`. -/
private theorem step_jump_zero {F : Finset (Fin m) → (Fin m → ℝ) → ℝ → ℝ} {s : ℝ}
    {A : Finset (Fin m)} {y : Fin m → ℝ} {x : ClockSeed m} (hx : (step_closing A x.1).card = 0) :
    step_jump F s A y x = 0 := by
  rw [card_eq_zero] at hx
  simp [step_jump, hx, step_upd_empty]

/-- `1 + t + t² ≥ 0`. -/
private theorem step_quad_nonneg (t : ℝ) : 0 ≤ 1 + t + t ^ 2 := by nlinarith [sq_nonneg (t + 1 / 2)]

/-- Exponential step on the seed: under `|θ|J ≤ 1/2`, `mh ≤ 1/2` and `|θ|‖F‖m²h² ≤ 1/4`, the
exponential moment of the centred jump is at most `exp(θ² 𝖤 D² + e^{4|θ|‖F‖} m² h²)`. -/
private theorem step_seed_exp (ν : Fin m → Measure ℝ) [∀ a, IsProbabilityMeasure (ν a)]
    {F : Finset (Fin m) → (Fin m → ℝ) → ℝ → ℝ} {Fb J θ h : ℝ}
    (hFm : ∀ A s, Measurable fun y => F A y s) (hFb : ∀ A y s, |F A y s| ≤ Fb)
    (hJ : ∀ A y s a z, a ∉ A → |F (insert a A) (Function.update y a z) s - F A y s| ≤ J)
    (hJ0 : 0 ≤ J) (hh : 0 ≤ h) (hθJ : |θ| * J ≤ 1 / 2) (hmh : m * h ≤ 1 / 2)
    (hθF : |θ| * Fb * m ^ 2 * h ^ 2 ≤ 1 / 4) (s : ℝ) (A : Finset (Fin m)) (y : Fin m → ℝ) :
    ∫ x, Real.exp (θ * (step_jump F s A y x - ∫ x', step_jump F s A y x'
        ∂((Measure.pi fun _ : Fin m => bernoulliMeasure true false (clockProb h)).prod
          (Measure.pi ν)))) ∂((Measure.pi fun _ : Fin m =>
            bernoulliMeasure true false (clockProb h)).prod (Measure.pi ν)) ≤
      Real.exp (θ ^ 2 * ∫ x, step_jump F s A y x ^ 2 ∂((Measure.pi fun _ : Fin m =>
            bernoulliMeasure true false (clockProb h)).prod (Measure.pi ν)) +
        Real.exp (4 * |θ| * Fb) * m ^ 2 * h ^ 2) := by
  set κ := Measure.pi fun _ : Fin m => bernoulliMeasure true false (clockProb h) with hκ
  set σ := κ.prod (Measure.pi ν) with hσ
  obtain ⟨-, hqh, -⟩ := step_prob_bounds hh
  have hq0 : (0 : ℝ) ≤ clockProb h := unitInterval.nonneg _
  have hFb0 : 0 ≤ Fb := (abs_nonneg _).trans (hFb ∅ (fun _ => 0) 0)
  set Φ : ClockSeed m → ℝ := fun x => step_jump F s A y x with hΦ
  set N : ClockSeed m → ℝ := fun x => ((step_closing A x.1).card : ℝ) with hN
  set P : ClockSeed m → ℝ := fun x => N x ^ 2 - N x with hP
  set μ0 := ∫ x, Φ x ∂σ with hμ0
  set E := Real.exp (4 * |θ| * Fb) with hE
  have hΦm : Measurable Φ := step_jump_measurable_seed hFm s (g := id) measurable_id A y
  have hΦb : ∀ x, |Φ x| ≤ 2 * Fb := fun x => step_jump_bound hFb s A y x
  have hΦi : Integrable Φ σ := Integrable.of_bound hΦm.aestronglyMeasurable (2 * Fb)
    (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hΦb x)
  have hΦ2i : Integrable (fun x => Φ x ^ 2) σ :=
    Integrable.of_bound (hΦm.pow_const 2).aestronglyMeasurable (4 * Fb ^ 2)
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_pow]
        nlinarith [hΦb x, abs_nonneg (Φ x)])
  have hc : ∀ B : Finset (Fin m), (B.card : ℝ) ≤ m := fun B => by
    exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin m)
  have hPm : Measurable P :=
    (measurable_of_countable (fun c : Fin m → Bool =>
      ((step_closing A c).card : ℝ) ^ 2 - (step_closing A c).card)).comp measurable_fst
  have hNm : Measurable N :=
    (measurable_of_countable (fun c : Fin m → Bool => ((step_closing A c).card : ℝ))).comp
      measurable_fst
  have hPb : ∀ x, |P x| ≤ (m : ℝ) ^ 2 := by
    intro x
    have h1 := step_pairs_nonneg (step_closing A x.1).card
    have h2 := hc (step_closing A x.1)
    have h3 : (0 : ℝ) ≤ (step_closing A x.1).card := by positivity
    rw [abs_of_nonneg h1]
    nlinarith
  have hPi : Integrable P σ := Integrable.of_bound hPm.aestronglyMeasurable _
    (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hPb x)
  have hNi : Integrable N σ := Integrable.of_bound hNm.aestronglyMeasurable m
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hc _)
  have hEP : ∫ x, P x ∂σ ≤ (m : ℝ) ^ 2 * h ^ 2 := by
    have : ∫ x, P x ∂σ = ∫ c, (((step_closing A c).card : ℝ) ^ 2 - (step_closing A c).card) ∂κ := by
      have := integral_fun_fst (μ := κ) (ν := Measure.pi ν)
        (fun c => ((step_closing A c).card : ℝ) ^ 2 - (step_closing A c).card)
      simpa using this
    rw [this, step_bern_pairs]
    have h1 := step_pairs_le (m := m) ((card_le_univ Aᶜ).trans_eq (Fintype.card_fin m))
    have h2 := step_pairs_nonneg Aᶜ.card
    have h3 : ((clockProb h : ℝ)) ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ hq0 hqh 2
    have h4 : (0 : ℝ) ≤ m := by positivity
    nlinarith [sq_nonneg (clockProb h : ℝ)]
  have hEN : ∫ x, N x ∂σ ≤ m * h := by
    have : ∫ x, N x ∂σ = ∫ c, ((step_closing A c).card : ℝ) ∂κ := by
      have := integral_fun_fst (μ := κ) (ν := Measure.pi ν)
        (fun c => ((step_closing A c).card : ℝ))
      simpa using this
    rw [this, step_bern_card]
    have := hc Aᶜ
    nlinarith
  have hP0 : ∀ x, 0 ≤ P x := fun x => step_pairs_nonneg _
  -- pointwise bound of the jump by the closing count
  have hΦNP : ∀ x, |Φ x| ≤ J * N x + Fb * P x := by
    intro x
    change |Φ x| ≤ J * ((step_closing A x.1).card : ℝ) +
      Fb * (((step_closing A x.1).card : ℝ) ^ 2 - (step_closing A x.1).card)
    rcases Nat.lt_or_ge (step_closing A x.1).card 2 with h1 | h2
    · have hsm := step_jump_small hJ hJ0 s A y x (by omega)
      interval_cases hcard : (step_closing A x.1).card
      · simp [hΦ, step_jump_zero hcard]
      · simpa [hΦ] using hsm
    · have h2' : (2 : ℝ) ≤ (step_closing A x.1).card := by exact_mod_cast h2
      have hJN : 0 ≤ J * ((step_closing A x.1).card : ℝ) := mul_nonneg hJ0 (by linarith)
      nlinarith [hΦb x, mul_nonneg hFb0 (mul_nonneg (by linarith : (0 : ℝ) ≤
        (step_closing A x.1).card - 2) (by linarith : (0 : ℝ) ≤ (step_closing A x.1).card + 1))]
  have hμ0b : |μ0| ≤ J * (m * h) + Fb * ((m : ℝ) ^ 2 * h ^ 2) := by
    refine (abs_integral_le_integral_abs).trans ?_
    calc ∫ x, |Φ x| ∂σ ≤ ∫ x, (J * N x + Fb * P x) ∂σ :=
          integral_mono hΦi.abs ((hNi.const_mul J).add (hPi.const_mul Fb)) hΦNP
      _ = J * ∫ x, N x ∂σ + Fb * ∫ x, P x ∂σ := by
          rw [integral_add (hNi.const_mul J) (hPi.const_mul Fb), integral_const_mul,
            integral_const_mul]
      _ ≤ J * (m * h) + Fb * ((m : ℝ) ^ 2 * h ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hEN hJ0) (mul_le_mul_of_nonneg_left hEP hFb0)
  have hθμ : |θ| * |μ0| ≤ 1 / 2 := by
    have hmh0 : 0 ≤ (m : ℝ) * h := by positivity
    have hθJ0 : 0 ≤ |θ| * J := by positivity
    calc |θ| * |μ0| ≤ |θ| * (J * (m * h) + Fb * ((m : ℝ) ^ 2 * h ^ 2)) :=
          mul_le_mul_of_nonneg_left hμ0b (abs_nonneg θ)
      _ = (|θ| * J) * (m * h) + |θ| * Fb * m ^ 2 * h ^ 2 := by ring
      _ ≤ 1 / 2 * (1 / 2) + 1 / 4 := add_le_add (mul_le_mul hθJ hmh hmh0 (by norm_num)) hθF
      _ = 1 / 2 := by norm_num
  have hμ0F : |μ0| ≤ 2 * Fb := by
    have := norm_integral_le_of_norm_le_const (μ := σ) (f := Φ) (C := 2 * Fb)
      (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hΦb x)
    simpa [Real.norm_eq_abs] using this
  -- pointwise bound of the exponential
  have hpt : ∀ x, Real.exp (θ * (Φ x - μ0)) ≤
      (1 - θ * μ0 + θ ^ 2 * μ0 ^ 2) + (θ - 2 * θ ^ 2 * μ0) * Φ x + θ ^ 2 * Φ x ^ 2 + E * P x := by
    intro x
    have hrw : (1 - θ * μ0 + θ ^ 2 * μ0 ^ 2) + (θ - 2 * θ ^ 2 * μ0) * Φ x + θ ^ 2 * Φ x ^ 2 +
        E * P x = 1 + θ * (Φ x - μ0) + (θ * (Φ x - μ0)) ^ 2 + E * P x := by ring
    rw [hrw]
    have hE0 : 0 ≤ E * P x := mul_nonneg (Real.exp_pos _).le (hP0 x)
    rcases Nat.lt_or_ge (step_closing A x.1).card 2 with h1 | h2
    · have hsmall : |θ| * |Φ x| ≤ 1 / 2 := by
        have := step_jump_small hJ hJ0 s A y x (by omega)
        calc |θ| * |Φ x| ≤ |θ| * J := mul_le_mul_of_nonneg_left this (abs_nonneg θ)
          _ ≤ 1 / 2 := hθJ
      have habs : |θ * (Φ x - μ0)| ≤ 1 := by
        rw [abs_mul]
        calc |θ| * |Φ x - μ0| ≤ |θ| * (|Φ x| + |μ0|) :=
              mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg θ)
          _ ≤ 1 := by nlinarith
      have := Real.abs_exp_sub_one_sub_id_le habs
      rw [abs_le] at this
      linarith [this.2]
    · have h2' : (2 : ℝ) ≤ N x := by simp only [hN]; exact_mod_cast h2
      have hP2 : 2 ≤ P x := by simp only [hP]; nlinarith
      have hexp : Real.exp (θ * (Φ x - μ0)) ≤ E := by
        refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
        rw [abs_mul]
        calc |θ| * |Φ x - μ0| ≤ |θ| * (|Φ x| + |μ0|) :=
              mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg θ)
          _ ≤ |θ| * (2 * Fb + 2 * Fb) :=
              mul_le_mul_of_nonneg_left (add_le_add (hΦb x) hμ0F) (abs_nonneg θ)
          _ = 4 * |θ| * Fb := by ring
      have hE1 : 0 ≤ E := (Real.exp_pos _).le
      nlinarith [step_quad_nonneg (θ * (Φ x - μ0))]
  have hexpi : Integrable (fun x => Real.exp (θ * (Φ x - μ0))) σ :=
    Integrable.of_bound ((hΦm.sub_const μ0).const_mul θ).exp.aestronglyMeasurable E
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
        rw [abs_mul]
        calc |θ| * |Φ x - μ0| ≤ |θ| * (|Φ x| + |μ0|) :=
              mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg θ)
          _ ≤ |θ| * (2 * Fb + 2 * Fb) :=
              mul_le_mul_of_nonneg_left (add_le_add (hΦb x) hμ0F) (abs_nonneg θ)
          _ = 4 * |θ| * Fb := by ring)
  have i3 : Integrable (fun x => (1 - θ * μ0 + θ ^ 2 * μ0 ^ 2) +
      (θ - 2 * θ ^ 2 * μ0) * Φ x) σ := (integrable_const _).add (hΦi.const_mul _)
  have i2 : Integrable (fun x => (1 - θ * μ0 + θ ^ 2 * μ0 ^ 2) + (θ - 2 * θ ^ 2 * μ0) * Φ x +
      θ ^ 2 * Φ x ^ 2) σ := i3.add (hΦ2i.const_mul _)
  have i1 : Integrable (fun x => (1 - θ * μ0 + θ ^ 2 * μ0 ^ 2) + (θ - 2 * θ ^ 2 * μ0) * Φ x +
      θ ^ 2 * Φ x ^ 2 + E * P x) σ := i2.add (hPi.const_mul _)
  have hint : ∫ x, ((1 - θ * μ0 + θ ^ 2 * μ0 ^ 2) + (θ - 2 * θ ^ 2 * μ0) * Φ x +
      θ ^ 2 * Φ x ^ 2 + E * P x) ∂σ =
      (1 - θ * μ0 + θ ^ 2 * μ0 ^ 2) + (θ - 2 * θ ^ 2 * μ0) * μ0 +
        θ ^ 2 * ∫ x, Φ x ^ 2 ∂σ + E * ∫ x, P x ∂σ := by
    rw [integral_add i2 (hPi.const_mul _), integral_add i3 (hΦ2i.const_mul _),
      integral_add (integrable_const _) (hΦi.const_mul _), integral_const, integral_const_mul,
      integral_const_mul, integral_const_mul]
    simp only [probReal_univ, one_smul]
    rfl
  calc ∫ x, Real.exp (θ * (Φ x - μ0)) ∂σ
      ≤ ∫ x, ((1 - θ * μ0 + θ ^ 2 * μ0 ^ 2) + (θ - 2 * θ ^ 2 * μ0) * Φ x +
          θ ^ 2 * Φ x ^ 2 + E * P x) ∂σ :=
        integral_mono hexpi i1 hpt
    _ = 1 + θ ^ 2 * (∫ x, Φ x ^ 2 ∂σ) - θ ^ 2 * μ0 ^ 2 + E * ∫ x, P x ∂σ := by
        rw [hint]; ring
    _ ≤ 1 + (θ ^ 2 * (∫ x, Φ x ^ 2 ∂σ) + E * m ^ 2 * h ^ 2) := by
        have : E * ∫ x, P x ∂σ ≤ E * (m ^ 2 * h ^ 2) :=
          mul_le_mul_of_nonneg_left hEP (Real.exp_pos _).le
        nlinarith [sq_nonneg (θ * μ0)]
    _ ≤ Real.exp (θ ^ 2 * (∫ x, Φ x ^ 2 ∂σ) + E * m ^ 2 * h ^ 2) := by
        linarith [Real.add_one_le_exp (θ ^ 2 * (∫ x, Φ x ^ 2 ∂σ) + E * m ^ 2 * h ^ 2)]

/-! ### The step on the clock space -/

omit [Fintype ι] in
/-- The seed of a node `k ≤ j` is measurable for the past of node `j`. -/
private theorem step_seedAt_measurable {j k : ℕ} (hk : k ≤ j) :
    Measurable[clockPast ι n m j] (fun ω : ClockSpace ι n m => clockSeedAt ω k) := by
  unfold clockSeedAt
  by_cases h : k < n + 1
  · simp only [h, dite_true]
    have hle : MeasurableSpace.comap (fun ω : ClockSpace ι n m => ω.1 ⟨k, h⟩) inferInstance ≤
        clockPast ι n m j :=
      le_sup_of_le_left (le_iSup₂_of_le (⟨k, h⟩ : Fin (n + 1)) hk le_rfl)
    exact Measurable.mono (comap_measurable _) hle le_rfl
  · simp only [h, dite_false]
    exact measurable_const

omit [Fintype ι] in
/-- The coins of the steps before `j`, as one vector, are measurable for the past of node `j`. -/
private theorem step_coins_measurable (j : ℕ) :
    Measurable[clockPast ι n m j]
      (fun ω : ClockSpace ι n m => fun (i : Fin j) (a : Fin m) => clockCoin ω i a) := by
  refine @Measurable.of_eval _ _ _ (clockPast ι n m j) _ _ fun i =>
    @Measurable.of_eval _ _ _ (clockPast ι n m j) _ _ fun a => ?_
  have h1 : Measurable fun s : ClockSeed m => s.1 a := (measurable_pi_apply a).comp measurable_fst
  exact h1.comp (step_seedAt_measurable (n := n) (m := m) (ι := ι) (j := j) (k := i + 1) i.isLt)

omit [Fintype ι] in
/-- The rung set at node `j` is measurable for the past of node `j`. -/
private theorem step_rung_measurable (j : ℕ) :
    Measurable[clockPast ι n m j] (fun ω : ClockSpace ι n m => clockRung ω j) := by
  have heq : (fun ω : ClockSpace ι n m => clockRung ω j) =
      (fun v : Fin j → Fin m → Bool => univ.filter fun a => ∃ i, v i a = true) ∘
        (fun ω : ClockSpace ι n m => fun (i : Fin j) (a : Fin m) => clockCoin ω i a) := by
    funext ω
    ext a
    simp only [clockRung, Function.comp_apply, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨i, hi, hc⟩ => ⟨⟨i, hi⟩, hc⟩, fun ⟨i, hc⟩ => ⟨i, i.isLt, hc⟩⟩
  rw [heq]
  exact (measurable_of_countable _).comp (step_coins_measurable j)

omit [Fintype ι] in
/-- The shift of copy `a` at node `j` as a sum over the step of its first true coin. -/
private theorem step_clockY_eq (ω : ClockSpace ι n m) (j : ℕ) (a : Fin m) :
    clockY ω j a = ∑ i : Fin j, if (clockCoin ω i a = true ∧
      ∀ i' : Fin j, i' < i → clockCoin ω i' a = false) then (clockSeedAt ω (i + 1)).2 a else 0 := by
  unfold clockY
  by_cases ha : a ∈ clockRung ω j
  · rw [ite_eq_left ha]
    have ha' : ∃ i < j, clockCoin ω i a = true := by simpa [clockRung] using ha
    have hex : ∃ i, clockCoin ω i a = true := by
      obtain ⟨i, -, hi⟩ := ha'
      exact ⟨i, hi⟩
    have hlt : Nat.find hex < j := by
      obtain ⟨i, hij, hi⟩ := ha'
      exact lt_of_le_of_lt (Nat.find_min' hex hi) hij
    unfold clockShift
    rw [dite_eq_left hex, Finset.sum_eq_single (⟨Nat.find hex, hlt⟩ : Fin j)]
    · rw [ite_eq_left]
      refine ⟨Nat.find_spec hex, fun i' hi' => ?_⟩
      have := Nat.find_min hex (show (i' : ℕ) < Nat.find hex from hi')
      simpa using this
    · intro i _ hi
      rw [ite_eq_right]
      rintro ⟨hc, hmin⟩
      apply hi
      apply Fin.ext
      apply le_antisymm
      · by_contra hlt'
        have := hmin ⟨Nat.find hex, hlt⟩ (not_le.1 hlt')
        rw [Nat.find_spec hex] at this
        exact Bool.noConfusion this
      · exact Nat.find_min' hex hc
    · intro h
      exact absurd (mem_univ _) h
  · rw [ite_eq_right ha]
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [ite_eq_right]
    rintro ⟨hc, -⟩
    exact ha (by simpa [clockRung] using ⟨(i : ℕ), i.isLt, hc⟩)

omit [Fintype ι] in
/-- The shifts at node `j` are measurable for the past of node `j`. -/
private theorem step_clockY_measurable (j : ℕ) :
    Measurable[clockPast ι n m j] (fun ω : ClockSpace ι n m => clockY ω j) := by
  refine @Measurable.of_eval _ _ _ (clockPast ι n m j) _ _ fun a => ?_
  simp_rw [step_clockY_eq]
  refine Finset.measurable_sum _ fun i _ => Measurable.ite ?_ ?_ measurable_const
  · have : {ω : ClockSpace ι n m | clockCoin ω i a = true ∧
        ∀ i' : Fin j, i' < i → clockCoin ω i' a = false} =
        (fun ω : ClockSpace ι n m => fun (i : Fin j) (a : Fin m) => clockCoin ω i a) ⁻¹'
          {v | v i a = true ∧ ∀ i' : Fin j, i' < i → v i' a = false} := rfl
    rw [this]
    exact step_coins_measurable j MeasurableSet.of_discrete
  · have h1 : Measurable fun s : ClockSeed m => s.2 a :=
      (measurable_pi_apply a).comp measurable_snd
    exact h1.comp (step_seedAt_measurable (n := n) (m := m) (ι := ι) (j := j) (k := i + 1) i.isLt)

omit [Fintype ι] in
/-- Membership in the rung set at node `j`: a true coin before step `j`. -/
private theorem step_mem_rung (ω : ClockSpace ι n m) (j : ℕ) (a : Fin m) :
    a ∈ clockRung ω j ↔ ∃ i < j, clockCoin ω i a = true := by
  simp [clockRung]

omit [Fintype ι] in
/-- The rung set at node `j + 1` adds to `A_j` the closing set of step `j`. -/
private theorem step_rung_succ (ω : ClockSpace ι n m) (j : ℕ) :
    clockRung ω (j + 1) =
      clockRung ω j ∪ step_closing (clockRung ω j) (clockSeedAt ω (j + 1)).1 := by
  ext a
  have hcl : a ∈ step_closing (clockRung ω j) (clockSeedAt ω (j + 1)).1 ↔
      clockCoin ω j a = true ∧ a ∉ clockRung ω j := by
    simp [step_closing, clockCoin]
  rw [mem_union, hcl, step_mem_rung, step_mem_rung]
  constructor
  · rintro ⟨i, hi, hc⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
    · exact Or.inl ⟨i, hlt, hc⟩
    · by_cases h : ∃ i' < i, clockCoin ω i' a = true
      · exact Or.inl h
      · exact Or.inr ⟨hc, h⟩
  · rintro (⟨i, hi, hc⟩ | ⟨hc, -⟩)
    · exact ⟨i, Nat.lt_succ_of_lt hi, hc⟩
    · exact ⟨j, j.lt_succ_self, hc⟩

omit [Fintype ι] in
/-- The shifts at node `j + 1` update those of node `j` on the closing set of step `j`. -/
private theorem step_y_succ (ω : ClockSpace ι n m) (j : ℕ) :
    clockY ω (j + 1) = step_upd (clockY ω j)
      (step_closing (clockRung ω j) (clockSeedAt ω (j + 1)).1) (clockSeedAt ω (j + 1)).2 := by
  funext a
  by_cases hB : a ∈ step_closing (clockRung ω j) (clockSeedAt ω (j + 1)).1
  · have hmem : a ∈ clockRung ω (j + 1) := by rw [step_rung_succ]; exact mem_union_right _ hB
    have hB' := mem_sdiff.1 hB
    have hc : clockCoin ω j a = true := (by simpa using hB'.1 : (clockSeedAt ω (j + 1)).1 a = true)
    have hnot : ∀ i < j, clockCoin ω i a ≠ true := by
      intro i hi hci
      exact hB'.2 ((step_mem_rung ω j a).2 ⟨i, hi, hci⟩)
    have hex : ∃ i, clockCoin ω i a = true := ⟨j, hc⟩
    have hfind : Nat.find hex = j := by
      rw [Nat.find_eq_iff]
      exact ⟨hc, fun i hi => hnot i hi⟩
    simp only [clockY, step_upd, hmem, hB, ite_true, clockShift, dite_eq_left hex, hfind]
  · have hiff : a ∈ clockRung ω (j + 1) ↔ a ∈ clockRung ω j := by
      rw [step_rung_succ, mem_union]
      exact ⟨fun h => h.resolve_right hB, Or.inl⟩
    simp only [clockY, step_upd, hB, ite_false, hiff]

omit [Fintype ι] in
/-- The jump part of step `j` is the jump of the state `(A_j, y_j)` under the seed of node
`j + 1`. -/
private theorem step_clockJump_eq (g : GridNodes n) (F : Finset (Fin m) → (Fin m → ℝ) → ℝ → ℝ)
    (j : ℕ) (ω : ClockSpace ι n m) :
    clockJump g F j ω = step_jump F (clockTime g (j + 1)) (clockRung ω j) (clockY ω j)
      (clockSeedAt ω (j + 1)) := by
  unfold clockJump step_jump
  rw [step_rung_succ, step_y_succ]

/-- The node times do not decrease from `j` to `j + 1`. -/
private theorem step_clockStep_nonneg (g : GridNodes n) (j : ℕ) : 0 ≤ clockStep g j := by
  have h : ∀ i, clockTime g i = g.time ⟨min i n, Nat.lt_succ_of_le (min_le_right _ _)⟩ := by
    intro i
    unfold clockTime
    split_ifs with hi
    · exact congrArg g.time (Fin.ext (min_eq_left hi).symm)
    · exact congrArg g.time (Fin.ext (min_eq_right (not_le.1 hi).le).symm)
  unfold clockStep
  rw [h, h, sub_nonneg]
  exact g.strictMono.monotone (min_le_min j.le_succ le_rfl)

/-- After the last node the step length is `0`. -/
private theorem step_clockStep_last (g : GridNodes n) {j : ℕ} (hj : ¬j + 1 < n + 1) :
    clockStep g j = 0 := by
  have h1 : clockTime g (j + 1) = g.time (Fin.last n) := dite_eq_right (by omega)
  have h2 : clockTime g j = g.time (Fin.last n) := by
    unfold clockTime
    split_ifs with hj'
    · exact congrArg g.time (Fin.ext (show j = n by omega))
    · rfl
  rw [clockStep, h1, h2, sub_self]

omit [Fintype ι] in
/-- After the last node the jump part is `0`. -/
private theorem step_clockJump_last (g : GridNodes n) (F : Finset (Fin m) → (Fin m → ℝ) → ℝ → ℝ)
    {j : ℕ} (hj : ¬j + 1 < n + 1) : clockJump (ι := ι) g F j = fun _ => 0 := by
  funext ω
  rw [step_clockJump_eq]
  apply step_jump_zero
  have : clockSeedAt ω (j + 1) = (fun _ => false, fun _ => 0) := dite_eq_right hj
  rw [this, card_eq_zero]
  ext a
  simp [step_closing]

omit [Fintype ι] in
/-- Before the last node the jump part is the jump of `(A_j, y_j)` under the seed of node
`j + 1`. -/
private theorem step_clockJump_lt (g : GridNodes n) (F : Finset (Fin m) → (Fin m → ℝ) → ℝ → ℝ)
    {j : ℕ} (hj : j + 1 < n + 1) :
    clockJump (ι := ι) g F j = fun ω => step_jump F (clockTime g (j + 1)) (clockRung ω j)
      (clockY ω j) (ω.1 ⟨j + 1, hj⟩) := by
  funext ω
  rw [step_clockJump_eq]
  have : clockSeedAt ω (j + 1) = ω.1 ⟨j + 1, hj⟩ := dite_eq_left hj
  rw [this]

/-- Before the last node, the seed of node `j + 1` has the law `Ber(1 − e^{−h_j})^{⊗m} ⊗ ν`. -/
private theorem step_seed_law (g : GridNodes n) (ν : Fin m → Measure ℝ)
    [∀ a, IsProbabilityMeasure (ν a)] {j : ℕ} (hj : j + 1 < n + 1) :
    (clockMeasure (ι := ι) g ν).map (fun ω => ω.1 ⟨j + 1, hj⟩) =
      (Measure.pi fun _ : Fin m => bernoulliMeasure true false (clockProb (clockStep g j))).prod
        (Measure.pi ν) := by
  have : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  have h1 : (fun ω : ClockSpace ι n m => ω.1 ⟨j + 1, hj⟩) =
      Function.eval (⟨j + 1, hj⟩ : Fin (n + 1)) ∘ Prod.fst := rfl
  rw [h1, ← Measure.map_map (measurable_pi_apply _) measurable_fst]
  unfold clockMeasure gridMeasure
  rw [(measurePreserving_fst (μ := Measure.pi (clockSeedLaw g ν))).map_eq,
    (measurePreserving_eval (clockSeedLaw g ν) _).map_eq]
  unfold clockSeedLaw
  simp

/-- Before the last node, the seed of node `j + 1` is independent of the past of node `j`. -/
private theorem step_seed_indep (g : GridNodes n) (ν : Fin m → Measure ℝ)
    [∀ a, IsProbabilityMeasure (ν a)] {j : ℕ} (hj : j + 1 < n + 1) :
    Indep (clockPast ι n m j)
      (MeasurableSpace.comap (fun ω : ClockSpace ι n m => ω.1 ⟨j + 1, hj⟩) inferInstance)
      (clockMeasure (ι := ι) g ν) := by
  have hle : MeasurableSpace.comap (fun ω : ClockSpace ι n m => ω.1 ⟨j + 1, hj⟩) inferInstance ≤
      gridFuture (ι := ι) (n := n) (Ωs := fun _ : Fin (n + 1) => ClockSeed m) j :=
    le_sup_of_le_left (le_sup_of_le_left
      (le_iSup₂_of_le (⟨j + 1, hj⟩ : Fin (n + 1)) j.lt_succ_self le_rfl))
  exact indep_of_indep_of_le_right (gridFuture_indep (ι := ι) (clockSeedLaw g ν) j) hle

/-- Before the last node, the conditional expectation given `𝓕_j` of a bounded measurable function
of `(A_j, y_j)` and the seed of node `j + 1` integrates the seed against its law. -/
private theorem step_condExp_freeze (g : GridNodes n) (ν : Fin m → Measure ℝ)
    [∀ a, IsProbabilityMeasure (ν a)] {j : ℕ} (hj : j + 1 < n + 1)
    {φ : (Finset (Fin m) × (Fin m → ℝ)) × ClockSeed m → ℝ} (hφ : Measurable φ) {C : ℝ}
    (hC : ∀ p, |φ p| ≤ C) :
    (clockMeasure (ι := ι) g ν)[fun ω => φ ((clockRung ω j, clockY ω j), ω.1 ⟨j + 1, hj⟩) |
        clockPast ι n m j] =ᵐ[clockMeasure (ι := ι) g ν]
      fun ω => ∫ x, φ ((clockRung ω j, clockY ω j), x)
        ∂((Measure.pi fun _ : Fin m => bernoulliMeasure true false (clockProb (clockStep g j))).prod
          (Measure.pi ν)) := by
  have hX : Measurable[clockPast ι n m j]
      fun ω : ClockSpace ι n m => (clockRung ω j, clockY ω j) :=
    Measurable.prodMk (step_rung_measurable j) (step_clockY_measurable j)
  have hY : Measurable fun ω : ClockSpace ι n m => ω.1 ⟨j + 1, hj⟩ :=
    (measurable_pi_apply _).comp measurable_fst
  have := step_freeze (gridPast_le j) hX hY (step_seed_indep g ν hj) hφ hC
  rwa [step_seed_law g ν hj] at this

/-! ### One step of the contact clocks -/

/-- The conditional mean of the jump part of step `j` is `h_j 𝓛F(A_j, y_j, s_{j+1})` up to
`3m²‖F‖h_j²`. -/
theorem clock_step_mean (g : GridNodes n) (ν : Fin m → Measure ℝ)
    [∀ a, IsProbabilityMeasure (ν a)] {F : Finset (Fin m) → (Fin m → ℝ) → ℝ → ℝ} {Fb : ℝ}
    (hFm : ∀ A s, Measurable fun y => F A y s) (hFb : ∀ A y s, |F A y s| ≤ Fb) (j : ℕ) :
    ∀ᵐ ω ∂(clockMeasure (ι := ι) g ν),
      |(clockMeasure (ι := ι) g ν)[clockJump g F j | clockPast ι n m j] ω -
          clockStep g j * clockGen ν F (clockRung ω j) (clockY ω j) (clockTime g (j + 1))| ≤
        3 * m ^ 2 * Fb * clockStep g j ^ 2 := by
  by_cases hj : j + 1 < n + 1
  · have hce := step_condExp_freeze (ι := ι) g ν hj
      (φ := fun p => step_jump F (clockTime g (j + 1)) p.1.1 p.1.2 p.2)
      (step_jump_measurable hFm _ (g := fun v => v) measurable_id) (C := 2 * Fb)
      (fun p => step_jump_bound hFb _ _ _ _)
    rw [step_clockJump_lt g F hj]
    filter_upwards [hce] with ω hω
    rw [hω]
    have := step_seed_bound ν hFm hFb (g := fun v => v) measurable_id rfl (K := 2 * Fb)
      (fun t ht => ht) (step_clockStep_nonneg g j) (clockTime g (j + 1)) (clockRung ω j)
      (clockY ω j)
    unfold clockGen
    calc _ ≤ 3 * m ^ 2 * (2 * Fb) * clockStep g j ^ 2 / 2 := this
      _ = 3 * m ^ 2 * Fb * clockStep g j ^ 2 := by ring
  · rw [step_clockJump_last g F hj, condExp_const (gridPast_le j), step_clockStep_last g hj]
    filter_upwards with ω
    simp

/-- The conditional second moment of the jump part of step `j` is
`h_j ΓF(A_j, y_j, s_{j+1})` up to `6m²‖F‖²h_j²`. -/
theorem clock_step_sq (g : GridNodes n) (ν : Fin m → Measure ℝ)
    [∀ a, IsProbabilityMeasure (ν a)] {F : Finset (Fin m) → (Fin m → ℝ) → ℝ → ℝ} {Fb : ℝ}
    (hFm : ∀ A s, Measurable fun y => F A y s) (hFb : ∀ A y s, |F A y s| ≤ Fb) (j : ℕ) :
    ∀ᵐ ω ∂(clockMeasure (ι := ι) g ν),
      |(clockMeasure (ι := ι) g ν)[fun ω => clockJump g F j ω ^ 2 | clockPast ι n m j] ω -
          clockStep g j * clockSqRate ν F (clockRung ω j) (clockY ω j) (clockTime g (j + 1))| ≤
        6 * m ^ 2 * Fb ^ 2 * clockStep g j ^ 2 := by
  have hsq : ∀ t : ℝ, |t| ≤ 2 * Fb → |t ^ 2| ≤ 4 * Fb ^ 2 := by
    intro t ht
    rw [abs_pow]
    nlinarith [abs_nonneg t]
  by_cases hj : j + 1 < n + 1
  · have hce := step_condExp_freeze (ι := ι) g ν hj
      (φ := fun p => (fun v => v ^ 2) (step_jump F (clockTime g (j + 1)) p.1.1 p.1.2 p.2))
      (step_jump_measurable hFm _ (measurable_id.pow_const 2)) (C := 4 * Fb ^ 2)
      (fun p => hsq _ (step_jump_bound hFb _ _ _ _))
    rw [step_clockJump_lt g F hj]
    filter_upwards [hce] with ω hω
    rw [hω]
    have := step_seed_bound ν hFm hFb (g := fun v => v ^ 2) (measurable_id.pow_const 2)
      (by norm_num) (K := 4 * Fb ^ 2) hsq (step_clockStep_nonneg g j) (clockTime g (j + 1))
      (clockRung ω j) (clockY ω j)
    unfold clockSqRate
    calc _ ≤ 3 * m ^ 2 * (4 * Fb ^ 2) * clockStep g j ^ 2 / 2 := this
      _ = 6 * m ^ 2 * Fb ^ 2 * clockStep g j ^ 2 := by ring
  · rw [step_clockJump_last g F hj]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    rw [condExp_const (gridPast_le j), step_clockStep_last g hj]
    filter_upwards with ω
    simp

/-- Exponential step: for `|θ|J ≤ 1/2`, `m h_j ≤ 1/2` and `|θ|‖F‖m²h_j² ≤ 1/4`, the compensated
jump part `ξ_j` satisfies `𝖤[e^{θξ_j} | 𝓕_j] ≤ exp(θ²𝖤[D_j² | 𝓕_j] + e^{4|θ|‖F‖}m²h_j²)`, with
`J` a bound of single jumps. -/
theorem clock_exp_step (g : GridNodes n) (ν : Fin m → Measure ℝ)
    [∀ a, IsProbabilityMeasure (ν a)] {F : Finset (Fin m) → (Fin m → ℝ) → ℝ → ℝ} {Fb J θ : ℝ}
    (hFm : ∀ A s, Measurable fun y => F A y s) (hFb : ∀ A y s, |F A y s| ≤ Fb)
    (hJ : ∀ A y s a z, a ∉ A → |F (insert a A) (Function.update y a z) s - F A y s| ≤ J)
    (j : ℕ) (hθJ : |θ| * J ≤ 1 / 2) (hmh : m * clockStep g j ≤ 1 / 2)
    (hθF : |θ| * Fb * m ^ 2 * clockStep g j ^ 2 ≤ 1 / 4) :
    ∀ᵐ ω ∂(clockMeasure (ι := ι) g ν),
      (clockMeasure (ι := ι) g ν)[fun ω => Real.exp (θ * (clockJump g F j ω -
          (clockMeasure (ι := ι) g ν)[clockJump g F j | clockPast ι n m j] ω)) |
          clockPast ι n m j] ω ≤
        Real.exp (θ ^ 2 *
            (clockMeasure (ι := ι) g ν)[fun ω => clockJump g F j ω ^ 2 | clockPast ι n m j] ω +
          Real.exp (4 * |θ| * Fb) * m ^ 2 * clockStep g j ^ 2) := by
  by_cases hj : j + 1 < n + 1
  · set s' := clockTime g (j + 1) with hs'
    set σ := (Measure.pi fun _ : Fin m =>
      bernoulliMeasure true false (clockProb (clockStep g j))).prod (Measure.pi ν) with hσ
    have hFb0 : 0 ≤ Fb := (abs_nonneg _).trans (hFb ∅ (fun _ => 0) 0)
    have hJ' : ∀ A y s a z, a ∉ A →
        |F (insert a A) (Function.update y a z) s - F A y s| ≤ max J 0 :=
      fun A y s a z ha => (hJ A y s a z ha).trans (le_max_left _ _)
    have hθJ' : |θ| * max J 0 ≤ 1 / 2 := by
      rcases le_total J 0 with h0 | h0
      · rw [max_eq_right h0, mul_zero]; norm_num
      · rwa [max_eq_left h0]
    set ψ : Finset (Fin m) × (Fin m → ℝ) → ℝ := fun p => ∫ x, step_jump F s' p.1 p.2 x ∂σ
      with hψ
    have hψm : Measurable ψ :=
      ((step_jump_measurable hFm s' measurable_id).stronglyMeasurable.integral_prod_right'
        (ν := σ)).measurable
    have hψb : ∀ p, |ψ p| ≤ 2 * Fb := by
      intro p
      have := norm_integral_le_of_norm_le_const (μ := σ) (f := fun x => step_jump F s' p.1 p.2 x)
        (C := 2 * Fb) (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs]; exact step_jump_bound hFb _ _ _ _)
      simpa [Real.norm_eq_abs] using this
    have hce1 := step_condExp_freeze (ι := ι) g ν hj
      (φ := fun p => step_jump F s' p.1.1 p.1.2 p.2)
      (step_jump_measurable hFm _ (g := fun v => v) measurable_id) (C := 2 * Fb)
      (fun p => step_jump_bound hFb _ _ _ _)
    have hsq : ∀ t : ℝ, |t| ≤ 2 * Fb → |t ^ 2| ≤ 4 * Fb ^ 2 := by
      intro t ht
      rw [abs_pow]
      nlinarith [abs_nonneg t]
    have hce2 := step_condExp_freeze (ι := ι) g ν hj
      (φ := fun p => (fun v => v ^ 2) (step_jump F s' p.1.1 p.1.2 p.2))
      (step_jump_measurable hFm _ (measurable_id.pow_const 2)) (C := 4 * Fb ^ 2)
      (fun p => hsq _ (step_jump_bound hFb _ _ _ _))
    set φe : (Finset (Fin m) × (Fin m → ℝ)) × ClockSeed m → ℝ :=
      fun p => Real.exp (θ * (step_jump F s' p.1.1 p.1.2 p.2 - ψ p.1)) with hφe
    have hφem : Measurable φe :=
      (((step_jump_measurable hFm s' measurable_id).sub (hψm.comp measurable_fst)).const_mul
        θ).exp
    have hφeb : ∀ p, |φe p| ≤ Real.exp (4 * |θ| * Fb) := by
      intro p
      rw [abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
      rw [abs_mul]
      calc |θ| * |step_jump F s' p.1.1 p.1.2 p.2 - ψ p.1|
          ≤ |θ| * (|step_jump F s' p.1.1 p.1.2 p.2| + |ψ p.1|) :=
            mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg θ)
        _ ≤ |θ| * (2 * Fb + 2 * Fb) :=
            mul_le_mul_of_nonneg_left (add_le_add (step_jump_bound hFb _ _ _ _) (hψb _))
              (abs_nonneg θ)
        _ = 4 * |θ| * Fb := by ring
    have hce3 := step_condExp_freeze (ι := ι) g ν hj hφem hφeb
    have hcongr : (fun ω => Real.exp (θ * (clockJump g F j ω -
        (clockMeasure (ι := ι) g ν)[clockJump g F j | clockPast ι n m j] ω))) =ᵐ[clockMeasure g ν]
        fun ω => φe ((clockRung ω j, clockY ω j), ω.1 ⟨j + 1, hj⟩) := by
      rw [step_clockJump_lt g F hj]
      filter_upwards [hce1] with ω hω
      rw [hω]
    have hce2' : (clockMeasure (ι := ι) g ν)[fun ω => clockJump g F j ω ^ 2 | clockPast ι n m j]
        =ᵐ[clockMeasure (ι := ι) g ν]
        fun ω => ∫ x, step_jump F s' (clockRung ω j) (clockY ω j) x ^ 2 ∂σ := by
      rw [step_clockJump_lt g F hj]
      exact hce2
    filter_upwards [(condExp_congr_ae hcongr).trans hce3, hce2'] with ω h3 h2
    rw [h3, h2]
    exact step_seed_exp ν hFm hFb hJ' (le_max_right _ _) (step_clockStep_nonneg g j) hθJ' hmh hθF
      s' (clockRung ω j) (clockY ω j)
  · have hD := step_clockJump_last (ι := ι) g F hj
    have hce0 : (clockMeasure (ι := ι) g ν)[clockJump g F j | clockPast ι n m j] = fun _ => 0 := by
      rw [hD]
      exact condExp_const (gridPast_le j) 0
    have hE : (fun ω => Real.exp (θ * (clockJump g F j ω -
        (clockMeasure (ι := ι) g ν)[clockJump g F j | clockPast ι n m j] ω))) =
        fun _ => (1 : ℝ) := by
      funext ω
      rw [hce0, hD]
      simp
    have hD2 : (fun ω => clockJump (ι := ι) g F j ω ^ 2) = fun _ => (0 : ℝ) := by
      funext ω
      rw [hD]
      simp
    rw [hE, hD2, condExp_const (gridPast_le j), condExp_const (gridPast_le j),
      step_clockStep_last g hj]
    filter_upwards with ω
    simp

end Anderson2D.Clock
