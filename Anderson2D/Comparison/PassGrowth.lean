module

public import Anderson2D.Comparison.PassDrift
public import Anderson2D.Scatter.Drift

/-!
# The growth along a pass, §46.1.5

The pass expectation from one start and the stage expectation along a pass as clock mixtures with
the generator of the pass as derivative; the Grönwall bounds with rate `4ε` behind (46.12) and
(46.13); the cell law is a probability measure for large `M`; the growth along one pass in the
setting of §46.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Comparison

open Anderson2D.Transmission Anderson2D.Transmission.Resonant Anderson2D.Boundary
  Anderson2D.Sampling

/-! ### Product measures and the clock weights -/

section Helpers

/-- A shift cutoff of (37.3) [ph:shift] takes values in `[0, 1]`. -/
private theorem pg_chi_mem {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (y : ℝ) :
    0 ≤ χ y ∧ χ y ≤ 1 := by
  have hz : ∀ y, 1 < |y| → χ y = 0 := hχ.2.2.2.2
  have habs : χ |y| = χ y := by
    rcases le_or_gt 0 y with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, hχ.1]
  rw [← habs]
  have h0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 le_rfl
  have ha : |y| ∈ Set.Ici (0 : ℝ) := abs_nonneg y
  have h2 : |y| + 2 ∈ Set.Ici (0 : ℝ) := by simp only [Set.mem_Ici]; positivity
  constructor
  · have := hχ.2.2.1 ha h2 (by linarith)
    rw [hz _ (by rw [abs_of_nonneg (by simp only [Set.mem_Ici] at h2; exact h2)]; linarith
      [abs_nonneg y])] at this
    exact this
  · have := hχ.2.2.1 h0 ha (abs_nonneg y)
    rwa [hχ.2.2.2.1 0 (by norm_num)] at this

/-- The Cauchy law centred at `0` charges every interval `[-t, t]` with `t > 0`. -/
private theorem pg_cauchy_Icc_ne {t : ℝ} (ht : 0 < t) (b : ℝ≥0) :
    cauchyMeasure 0 b (Set.Icc (-t) t) ≠ 0 := by
  rcases eq_or_ne b 0 with hb | hb
  · subst hb
    rw [cauchyMeasure_zero_scale, Measure.dirac_apply' _ measurableSet_Icc,
      Set.indicator_of_mem (show (0 : ℝ) ∈ Set.Icc (-t) t from ⟨by linarith, ht.le⟩)]
    simp
  · rw [cauchyMeasure_of_scale_ne_zero 0 hb, Ne, withDensity_apply_eq_zero'
      (measurable_cauchyPDF 0 b).aemeasurable]
    have : {x : ℝ | cauchyPDF 0 b x ≠ 0} ∩ Set.Icc (-t) t = Set.Icc (-t) t := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_iff_right_iff_imp]
      intro _
      rw [cauchyPDF_def, Ne, ENNReal.ofReal_eq_zero, not_le]
      exact cauchyPDF_pos 0 hb x
    rw [this, Real.volume_Icc]
    simp [ht]

/-- The unnormalized truncated Cauchy law charges every interval `[-t, t]`, `t > 0`. -/
private theorem pg_trunc_Icc_ne {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {A : ℝ} (hA : 0 < A)
    (b : ℝ≥0) {t : ℝ} (ht : 0 < t) :
    ((cauchyMeasure 0 b).withDensity fun y => ENNReal.ofReal (χ (y / A))) (Set.Icc (-t) t) ≠
      0 := by
  intro h0
  have h1 := measure_mono_null (show Set.Icc (-min t (A / 2)) (min t (A / 2)) ⊆ Set.Icc (-t) t
    from Set.Icc_subset_Icc (by linarith [min_le_left t (A / 2)]) (min_le_left _ _)) h0
  rw [withDensity_apply _ measurableSet_Icc,
    setLIntegral_congr_fun measurableSet_Icc (g := fun _ => 1) (fun y hy => by
      simp only
      rw [hχ.2.2.2.1 (y / A) (by
        rw [abs_div, abs_of_pos hA, div_le_iff₀ hA]
        have := abs_le.2 ⟨hy.1, hy.2⟩
        linarith [min_le_right t (A / 2)]), ENNReal.ofReal_one])] at h1
  simp only [lintegral_const, one_mul, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter] at h1
  exact pg_cauchy_Icc_ne (lt_min ht (by linarith)) b h1

/-- The law `ν_b` of (37.3) [ph:shift] with cutoff `A > 0` is a probability measure. -/
private theorem pg_shiftLaw_prob {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {A : ℝ} (hA : 0 < A)
    (b : ℝ≥0) : IsProbabilityMeasure (shiftLaw χ A b) := by
  have hne : ((cauchyMeasure 0 b).withDensity fun y => ENNReal.ofReal (χ (y / A))) Set.univ ≠
      0 := fun h0 => pg_trunc_Icc_ne hχ hA b one_pos
        (measure_mono_null (Set.subset_univ _) h0)
  have hnt : ((cauchyMeasure 0 b).withDensity fun y => ENNReal.ofReal (χ (y / A))) Set.univ ≠
      ⊤ := by
    rw [withDensity_apply _ MeasurableSet.univ]
    refine ne_top_of_le_ne_top (b := ∫⁻ _ in Set.univ, 1 ∂(cauchyMeasure 0 b)) (by simp) ?_
    refine lintegral_mono fun y => ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (pg_chi_mem hχ _).2
  refine ⟨?_⟩
  unfold shiftLaw
  simp only [smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hne hnt

/-- The law `ν_b` of (37.3) [ph:shift] with cutoff `A > 0` charges every interval `[-t, t]`,
`t > 0`. -/
private theorem pg_shiftLaw_Icc_pos {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {A : ℝ} (hA : 0 < A)
    (b : ℝ≥0) {t : ℝ} (ht : 0 < t) : 0 < shiftLaw χ A b (Set.Icc (-t) t) := by
  have hnt : ((cauchyMeasure 0 b).withDensity fun y => ENNReal.ofReal (χ (y / A))) Set.univ ≠
      ⊤ := by
    rw [withDensity_apply _ MeasurableSet.univ]
    refine ne_top_of_le_ne_top (b := ∫⁻ _ in Set.univ, 1 ∂(cauchyMeasure 0 b)) (by simp) ?_
    refine lintegral_mono fun y => ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (pg_chi_mem hχ _).2
  unfold shiftLaw
  simp only [smul_apply, smul_eq_mul]
  exact ENNReal.mul_pos (ENNReal.inv_ne_zero.2 hnt) (pg_trunc_Icc_ne hχ hA b ht)

/-- The law `ν_b` of (37.3) [ph:shift] has finite mass for every cutoff. -/
private theorem pg_shiftLaw_finite (χ : ℝ → ℝ) (A : ℝ) (b : ℝ≥0) :
    IsFiniteMeasure (shiftLaw χ A b) := by
  unfold shiftLaw
  simp only
  set μ := (cauchyMeasure 0 b).withDensity fun y => ENNReal.ofReal (χ (y / A)) with hμ
  by_cases h0 : μ Set.univ = 0
  · have : μ = 0 := Measure.measure_univ_eq_zero.1 h0
    rw [this, smul_zero]
    infer_instance
  · by_cases ht : μ Set.univ = ⊤
    · rw [ht, ENNReal.inv_top, zero_smul]
      infer_instance
    · refine ⟨?_⟩
      simp only [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 h0))
        (lt_top_iff_ne_top.2 ht)

/-- The integral of a product of functions of the coordinates under a product measure. -/
private theorem pg_lintegral_pi_prod {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, Nonempty (α i)] (μ : ∀ i, Measure (α i))
    [∀ i, SigmaFinite (μ i)]
    (f : ∀ i, α i → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ y, f i y ∂μ i := by
  classical
  have hF : Measurable fun x : ∀ i, α i => ∏ i, f i (x i) :=
    Finset.measurable_prod _ fun i _ => (hf i).comp (measurable_pi_apply i)
  have key : ∀ (s : Finset ι) (x : ∀ i, α i),
      (∫⋯∫⁻_s, (fun x => ∏ i, f i (x i)) ∂μ) x =
        (∏ i ∈ s, ∫⁻ y, f i y ∂μ i) * ∏ i ∈ sᶜ, f i (x i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro x; simp
    | insert i s hi ih =>
      intro x
      rw [lmarginal_insert _ hF hi]
      simp_rw [ih]
      have hc : ∀ xi : α i, ∏ j ∈ sᶜ, f j (Function.update x i xi j) =
          f i xi * ∏ j ∈ (insert i s)ᶜ, f j (x j) := by
        intro xi
        have hmem : i ∈ sᶜ := Finset.mem_compl.2 hi
        rw [← Finset.mul_prod_erase _ _ hmem, Function.update_self]
        congr 1
        have : sᶜ.erase i = (insert i s)ᶜ := by
          ext j
          simp only [Finset.mem_erase, Finset.mem_compl, Finset.mem_insert]
          tauto
        rw [this]
        refine Finset.prod_congr rfl fun j hj => ?_
        have hji : j ≠ i := by
          intro h
          subst h
          simp at hj
        rw [Function.update_of_ne hji]
      simp_rw [hc]
      rw [lintegral_const_mul _ (by fun_prop), Finset.prod_insert hi,
        lintegral_mul_const _ (hf i)]
      ring
  have x0 : ∀ i, α i := fun i => Classical.arbitrary _
  rw [lintegral_eq_lmarginal_univ x0, key]
  simp

/-- Regrouping the coordinates of a product measure on `Fin m` into blocks through
`e : β × Fin n ≃ Fin m`. -/
private theorem pg_pi_block {β : Type*} [Fintype β] {n m : ℕ}
    (e : β × Fin n ≃ Fin m) (l : Fin m → Measure ℝ) [∀ a, IsProbabilityMeasure (l a)] :
    (Measure.pi l).map (fun y : Fin m → ℝ => fun (b : β) (k : Fin n) => y (e (b, k))) =
      Measure.pi fun b => Measure.pi fun k => l (e (b, k)) := by
  have hm : Measurable fun y : Fin m → ℝ => fun (b : β) (k : Fin n) => y (e (b, k)) := by
    fun_prop
  refine (Measure.pi_eq_generateFrom
    (C := fun _ => Set.pi Set.univ '' Set.pi Set.univ fun _ => {s : Set ℝ | MeasurableSet s})
    (fun _ => generateFrom_pi) (fun _ => isPiSystem_pi)
    (fun b => Measure.FiniteSpanningSetsIn.pi fun k => (l (e (b, k))).toFiniteSpanningSetsIn)
    ?_).symm
  intro s hs
  choose t ht hts using hs
  have hmeas : MeasurableSet (Set.pi Set.univ s) := MeasurableSet.univ_pi fun b => by
    rw [← hts b]
    exact MeasurableSet.univ_pi fun k => ht b k (Set.mem_univ k)
  rw [Measure.map_apply hm hmeas]
  have hpre : (fun y : Fin m → ℝ => fun (b : β) (k : Fin n) => y (e (b, k))) ⁻¹'
      Set.pi Set.univ s = Set.pi Set.univ fun a => t (e.symm a).1 (e.symm a).2 := by
    ext y
    simp only [Set.mem_preimage, Set.mem_univ_pi, ← hts]
    constructor
    · intro h a
      have := h (e.symm a).1 (e.symm a).2
      simpa using this
    · intro h b k
      have := h (e (b, k))
      simpa using this
  rw [hpre, Measure.pi_pi]
  simp_rw [← hts, Measure.pi_pi]
  rw [← Fintype.prod_prod_type' (fun b k => l (e (b, k)) (t b k))]
  exact (Fintype.prod_equiv e _ _ fun p => by simp).symm

/-- The closed sets of the blocks have sizes adding up to `|A'|`. -/
private theorem pg_block_card {β : Type*} [Fintype β] {n m : ℕ} (e : β × Fin n ≃ Fin m)
    (A' : Finset (Fin m)) :
    ∑ b, (Finset.univ.filter fun k : Fin n => e (b, k) ∈ A').card = A'.card := by
  have h1 : A'.card = ∑ a : Fin m, if a ∈ A' then 1 else 0 := by
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]
  rw [h1, ← Fintype.sum_equiv e (fun p => if e p ∈ A' then 1 else 0) _ fun p => rfl,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.card_filter]

/-- The clock weights factor over the blocks of `e : β × Fin n ≃ Fin m` (§46.1.2). -/
private theorem pg_block_weight {β : Type*} [Fintype β] {n m : ℕ} (e : β × Fin n ≃ Fin m)
    (u : ℝ) (A' : Finset (Fin m)) :
    clockWeight m u A' =
      ∏ b, clockWeight n u (Finset.univ.filter fun k : Fin n => e (b, k) ∈ A') := by
  have hm : Fintype.card β * n = m := by
    have := Fintype.card_congr e
    simpa using this
  have hle : ∀ b, (Finset.univ.filter fun k : Fin n => e (b, k) ∈ A').card ≤ n := fun b => by
    simpa using Finset.card_le_univ (Finset.univ.filter fun k : Fin n => e (b, k) ∈ A')
  have hsum : ∑ b, (n - (Finset.univ.filter fun k : Fin n => e (b, k) ∈ A').card) =
      m - A'.card := by
    rw [← pg_block_card e A', Finset.sum_tsub_distrib _ fun b _ => hle b, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, hm]
  unfold clockWeight
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
    pg_block_card e A', hsum]

/-- The clock weights at time `u ≥ 0` are nonnegative. -/
private theorem pg_weight_nonneg (k : ℕ) {u : ℝ} (hu : 0 ≤ u) (A : Finset (Fin k)) :
    0 ≤ clockWeight k u A := by
  have h1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  unfold clockWeight
  exact mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (Real.exp_pos _).le _)

/-- The mixture over closed sets of `Fin m` of products over blocks is the product over blocks of
the mixtures over closed sets of `Fin n` (independence of the clocks, §46.1.2). -/
private theorem pg_block_mix {β : Type*} [Fintype β] {n m : ℕ}
    (e : β × Fin n ≃ Fin m) (ν : Measure ℝ) [IsProbabilityMeasure ν] {u : ℝ} (hu : 0 ≤ u)
    (H : β → Finset (Fin n) → (Fin n → ℝ) → ℝ≥0∞) (hH : ∀ b A, Measurable (H b A)) :
    ∑ A' : Finset (Fin m), ENNReal.ofReal (clockWeight m u A') *
        ∫⁻ y, ∏ b, H b (Finset.univ.filter fun k => e (b, k) ∈ A') (fun k => y (e (b, k)))
          ∂stateLaw (fun _ => ν) A' =
      ∏ b, ∑ A : Finset (Fin n), ENNReal.ofReal (clockWeight n u A) *
        ∫⁻ z, H b A z ∂stateLaw (fun _ => ν) A := by
  classical
  have hint : ∀ A' : Finset (Fin m),
      ∫⁻ y, ∏ b, H b (Finset.univ.filter fun k => e (b, k) ∈ A') (fun k => y (e (b, k)))
          ∂stateLaw (fun _ => ν) A' =
        ∏ b, ∫⁻ z, H b (Finset.univ.filter fun k => e (b, k) ∈ A') z
          ∂stateLaw (fun _ => ν) (Finset.univ.filter fun k => e (b, k) ∈ A') := by
    intro A'
    have hl : ∀ a, IsProbabilityMeasure ((fun a : Fin m => if a ∈ A' then ν else
        Measure.dirac (0 : ℝ)) a) := fun a => by
      dsimp only; split_ifs <;> infer_instance
    have hF : Measurable fun Y : β → Fin n → ℝ =>
        ∏ b, H b (Finset.univ.filter fun k => e (b, k) ∈ A') (Y b) :=
      Finset.measurable_prod _ fun b _ => (hH b _).comp (measurable_pi_apply b)
    have hm : Measurable fun y : Fin m → ℝ => fun (b : β) (k : Fin n) => y (e (b, k)) := by
      fun_prop
    unfold stateLaw
    rw [← lintegral_map (f := fun Y : β → Fin n → ℝ =>
        ∏ b, H b (Finset.univ.filter fun k => e (b, k) ∈ A') (Y b)) hF hm, pg_pi_block]
    have hsl : ∀ b, SigmaFinite (Measure.pi fun k : Fin n =>
        (fun a : Fin m => if a ∈ A' then ν else Measure.dirac (0 : ℝ)) (e (b, k))) :=
      fun b => inferInstance
    rw [pg_lintegral_pi_prod _ (fun b => H b (Finset.univ.filter fun k => e (b, k) ∈ A'))
      fun b => hH b _]
    refine Finset.prod_congr rfl fun b _ => ?_
    congr 2
    funext k
    simp
  simp_rw [hint, pg_block_weight e u, ENNReal.ofReal_prod_of_nonneg fun b _ =>
    pg_weight_nonneg n hu _, ← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum]
  let E : Finset (Fin m) ≃ (β → Finset (Fin n)) :=
    { toFun := fun A' b => Finset.univ.filter fun k => e (b, k) ∈ A'
      invFun := fun x => Finset.univ.filter fun a => (e.symm a).2 ∈ x (e.symm a).1
      left_inv := fun A' => by ext a; simp
      right_inv := fun x => by funext b; ext k; simp }
  exact Fintype.sum_equiv E _ _ fun A' => rfl

/-- The clock weights at time `u ≥ 0` sum to `1`. -/
private theorem pg_weight_sum (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    ∑ A : Finset (Fin k), ENNReal.ofReal (clockWeight k u A) = 1 := by
  have hsum : ∑ A : Finset (Fin k), clockWeight k u A = 1 := by
    have := Fin.sum_pow_mul_eq_add_pow (n := k) (1 - Real.exp (-u)) (Real.exp (-u))
    simpa [clockWeight] using this
  rw [← ENNReal.ofReal_sum_of_nonneg fun A _ => pg_weight_nonneg k hu A, hsum,
    ENNReal.ofReal_one]

/-- The sum of the shifts under `ν^A` has the law of a sum of `|A|` shifts. -/
private theorem pg_stateLaw_sum (ν : Measure ℝ) [IsProbabilityMeasure ν] {n : ℕ}
    (A : Finset (Fin n)) :
    (stateLaw (fun _ : Fin n => ν) A).map (fun y => ∑ k, y k) = pass_sumLaw ν A.card := by
  have : IsProbabilityMeasure (pass_sumLaw ν A.card) := by
    unfold pass_sumLaw; infer_instance
  have hst : ∀ a : Fin n, IsProbabilityMeasure (if a ∈ A then ν else Measure.dirac (0 : ℝ)) := by
    intro a; split_ifs <;> infer_instance
  refine Measure.ext_of_charFun ?_
  unfold stateLaw pass_sumLaw
  rw [charFun_map_sum_pi_eq_prod, charFun_map_sum_pi_eq_prod]
  have h1 : ∀ a : Fin n, charFun (if a ∈ A then ν else Measure.dirac (0 : ℝ)) =
      if a ∈ A then charFun ν else 1 := by
    intro a
    split_ifs
    · rfl
    · funext t; simp
  simp_rw [h1]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- `passOpen` recovers the number `n - a` of open copies at the status with `a` closed copies. -/
private theorem pg_passOpen_grid {τ : ℝ} (hτ1 : τ < 1) {n : ℕ} (hn : 1 ≤ n) {a : ℕ}
    (ha : a ≤ n) : passOpen τ n (τ + (1 - τ) / n * ((n : ℝ) - a)) = n - a := by
  unfold passOpen
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (0 : ℝ) < 1 - τ := by linarith
  have e : (τ + (1 - τ) / n * ((n : ℝ) - a) - τ) * n / (1 - τ) = ((n - a : ℕ) : ℝ) := by
    rw [Nat.cast_sub ha]
    field_simp
    ring
  rw [e, Nat.floor_eq_iff (by positivity)]
  constructor <;> linarith

/-- `passOpen` at the relative strength `τ + (1 - τ) k / n` is `k`. -/
private theorem pg_passOpen_cnt {τ : ℝ} (hτ1 : τ < 1) {n : ℕ} (hn : 1 ≤ n) {k : ℕ}
    (hk : k ≤ n) : passOpen τ n (τ + (1 - τ) / n * (k : ℝ)) = k := by
  have h := pg_passOpen_grid hτ1 hn (Nat.sub_le n k)
  rwa [Nat.cast_sub hk, sub_sub_cancel, Nat.sub_sub_self hk] at h

/-- `passKernel` with the sums of the closing shifts written as `pass_sumLaw`. -/
private theorem pg_passKernel_eq (χ : ℝ → ℝ) (Astar σ τ : ℝ) (n : ℕ) (s : ℝ) (p : ℝ × ℝ) :
    passKernel χ Astar σ τ n s p = ∑ j ∈ Finset.range (passOpen τ n p.1 + 1),
      ENNReal.ofReal (((passOpen τ n p.1).choose j : ℝ) * Real.exp (-s) ^ j *
        (1 - Real.exp (-s)) ^ (passOpen τ n p.1 - j)) •
      (pass_sumLaw (copyLaw χ Astar σ τ n 0) (passOpen τ n p.1 - j)).map
        (fun z => (τ + (1 - τ) / n * j, p.2 + z)) := by
  unfold passKernel pass_sumLaw
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Measure.map_map (by fun_prop) (Finset.measurable_sum _ fun k _ => measurable_pi_apply k)]
  rfl

end Helpers

/-! ### One marked cell along a pass -/

section Cell

/-- The status `(t, d)` of a marked cell along a pass from a start with `k` open ordinary copies
(§46.1.5): the copies `j < k` in the closed set `A` have closed with shifts `z j`, so the
relative strength is `τ + (1 - τ)/n` times the number of copies still open and the used shift
is the sum of the closed shifts. -/
def passGrowth_cell (τ : ℝ) (n k : ℕ) (A : Finset (Fin n)) (z : Fin n → ℝ) : ℝ × ℝ :=
  (τ + (1 - τ) / n * ((Finset.univ.filter fun j : Fin n => j.val < k ∧ j ∉ A).card : ℝ),
    ∑ j : Fin n, if j.val < k ∧ j ∈ A then z j else 0)

/-- The cell status is measurable in the shifts. -/
private theorem pg_cell_meas (τ : ℝ) (n k : ℕ) (A : Finset (Fin n)) :
    Measurable (passGrowth_cell τ n k A) := by
  unfold passGrowth_cell
  refine measurable_const.prodMk (Finset.measurable_sum _ fun j _ => ?_)
  split_ifs
  · exact measurable_pi_apply j
  · exact measurable_const

/-- The first `k ≤ n` copies of `Fin n`. -/
private theorem pg_card_lt {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter fun j : Fin n => j.val < k).card = k := by
  have h := Fin.card_filter_val_lt (n := n) (m := k)
  rw [min_eq_right hk] at h
  exact h

/-- Splitting the clock weights of `Fin n` into the first `k` copies and the others: a function
of the number of closed copies among the first `k` has the binomial mixture over `k` copies. -/
private theorem pg_weight_split {n k : ℕ} (hk : k ≤ n) {u : ℝ} (hu : 0 ≤ u) (g : ℕ → ℝ≥0∞) :
    ∑ A : Finset (Fin n), ENNReal.ofReal (clockWeight n u A) *
        g (Finset.univ.filter fun j : Fin n => j.val < k ∧ j ∈ A).card =
      ∑ c ∈ Finset.range (k + 1),
        ENNReal.ofReal ((k.choose c : ℝ) * ((1 - Real.exp (-u)) ^ c * Real.exp (-u) ^ (k - c))) *
          g c := by
  classical
  have hp0 : 0 ≤ Real.exp (-u) := (Real.exp_pos _).le
  have hp1 : 0 ≤ 1 - Real.exp (-u) := by
    have : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith
  set a := ENNReal.ofReal (1 - Real.exp (-u)) with ha
  set b := ENNReal.ofReal (Real.exp (-u)) with hb
  have hab : a + b = 1 := by
    rw [ha, hb, ← ENNReal.ofReal_add hp1 hp0, sub_add_cancel, ENNReal.ofReal_one]
  have hw : ∀ A : Finset (Fin n), ENNReal.ofReal (clockWeight n u A) =
      a ^ A.card * b ^ (n - A.card) := fun A => by
    unfold clockWeight
    rw [ENNReal.ofReal_mul (pow_nonneg hp1 _), ENNReal.ofReal_pow hp1, ENNReal.ofReal_pow hp0]
  set L := Finset.univ.filter fun j : Fin n => j.val < k with hL
  set R := Finset.univ.filter fun j : Fin n => ¬ j.val < k with hR
  have hLc : L.card = k := pg_card_lt hk
  have hRc : R.card = n - k := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun j : Fin n => j.val < k)
    rw [Finset.card_univ, Fintype.card_fin, ← hL, ← hR, hLc] at this
    omega
  have hLR : Disjoint L R := Finset.disjoint_filter_filter_not _ _ _
  have hcap : ∀ A : Finset (Fin n),
      (Finset.univ.filter fun j : Fin n => j.val < k ∧ j ∈ A) = A ∩ L := fun A => by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter, hL]
    tauto
  simp_rw [hcap, hw]
  rw [← Finset.powerset_univ]
  have hsplit : ∑ A ∈ (Finset.univ : Finset (Fin n)).powerset,
      a ^ A.card * b ^ (n - A.card) * g (A ∩ L).card =
      ∑ p ∈ L.powerset ×ˢ R.powerset,
        a ^ (p.1 ∪ p.2).card * b ^ (n - (p.1 ∪ p.2).card) * g ((p.1 ∪ p.2) ∩ L).card := by
    refine Finset.sum_nbij' (fun A => (A ∩ L, A ∩ R)) (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
    · intro A _
      simp only [Finset.mem_product, Finset.mem_powerset]
      exact ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩
    · intro p _
      simp
    · intro A _
      simp only
      rw [← Finset.inter_union_distrib_left]
      have : L ∪ R = Finset.univ := by
        ext j; simp only [hL, hR, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, not_lt, iff_true]; exact lt_or_ge _ _
      rw [this, Finset.inter_univ]
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_powerset] at hp
      have h1 : p.2 ∩ L = ∅ := Finset.disjoint_iff_inter_eq_empty.1
        (Finset.disjoint_of_subset_left hp.2 hLR.symm)
      have h2 : p.1 ∩ R = ∅ := Finset.disjoint_iff_inter_eq_empty.1
        (Finset.disjoint_of_subset_left hp.1 hLR)
      simp only [Finset.union_inter_distrib_right, h1, h2, Finset.union_empty,
        Finset.empty_union, Finset.inter_eq_left.2 hp.1, Finset.inter_eq_left.2 hp.2]
    · intro A _
      simp only
      rw [← Finset.inter_union_distrib_left]
      have : L ∪ R = Finset.univ := by
        ext j; simp only [hL, hR, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, not_lt, iff_true]; exact lt_or_ge _ _
      rw [this, Finset.inter_univ]
  rw [hsplit, Finset.sum_product]
  have hterm : ∀ A₁ ∈ L.powerset, ∀ A₂ ∈ R.powerset,
      a ^ (A₁ ∪ A₂).card * b ^ (n - (A₁ ∪ A₂).card) * g ((A₁ ∪ A₂) ∩ L).card =
        (a ^ A₁.card * b ^ (L.card - A₁.card) * g A₁.card) *
          (a ^ A₂.card * b ^ (R.card - A₂.card)) := by
    intro A₁ h₁ A₂ h₂
    rw [Finset.mem_powerset] at h₁ h₂
    have hd : Disjoint A₁ A₂ := Finset.disjoint_of_subset_left h₁
      (Finset.disjoint_of_subset_right h₂ hLR)
    have h1 : A₂ ∩ L = ∅ := Finset.disjoint_iff_inter_eq_empty.1
      (Finset.disjoint_of_subset_left h₂ hLR.symm)
    have hc1 : A₁.card ≤ L.card := Finset.card_le_card h₁
    have hc2 : A₂.card ≤ R.card := Finset.card_le_card h₂
    rw [Finset.card_union_of_disjoint hd, Finset.union_inter_distrib_right, h1,
      Finset.union_empty, Finset.inter_eq_left.2 h₁,
      show n - (A₁.card + A₂.card) = (L.card - A₁.card) + (R.card - A₂.card) by omega,
      pow_add, pow_add]
    ring
  rw [Finset.sum_congr rfl fun A₁ h₁ => Finset.sum_congr rfl fun A₂ h₂ => hterm A₁ h₁ A₂ h₂]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, Finset.sum_pow_mul_eq_add_pow, hab, one_pow, mul_one]
  rw [Finset.sum_powerset_apply_card (f := fun c => a ^ c * b ^ (L.card - c) * g c), hLc]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    ENNReal.ofReal_mul (pow_nonneg hp1 _), ENNReal.ofReal_pow hp1, ENNReal.ofReal_pow hp0]
  ring

/-- Under `ν^A`, the sum of the shifts of the closed copies among the first `k` has the law of a
sum of as many independent shifts. -/
private theorem pg_stateLaw_partial (ν : Measure ℝ) [IsProbabilityMeasure ν] {n k : ℕ}
    (A : Finset (Fin n)) :
    (stateLaw (fun _ : Fin n => ν) A).map
        (fun z => ∑ j : Fin n, if j.val < k ∧ j ∈ A then z j else 0) =
      pass_sumLaw ν (Finset.univ.filter fun j : Fin n => j.val < k ∧ j ∈ A).card := by
  classical
  set P := Finset.univ.filter fun j : Fin n => j.val < k ∧ j ∈ A with hPdef
  have hst : ∀ j : Fin n, IsProbabilityMeasure (if j ∈ A then ν else Measure.dirac (0 : ℝ)) := by
    intro j; split_ifs <;> infer_instance
  have hfin : ∀ j : Fin n, SigmaFinite (((fun j : Fin n =>
      if j ∈ A then ν else Measure.dirac (0 : ℝ)) j).map
        (fun x : ℝ => if j ∈ P then x else 0)) := fun j => by
    have : IsFiniteMeasure (((fun j : Fin n =>
        if j ∈ A then ν else Measure.dirac (0 : ℝ)) j).map
          (fun x : ℝ => if j ∈ P then x else 0)) := by
      dsimp only
      infer_instance
    infer_instance
  have hcoord : (stateLaw (fun _ : Fin n => ν) A).map
      (fun z => fun j : Fin n => if j ∈ P then z j else 0) = stateLaw (fun _ : Fin n => ν) P := by
    unfold stateLaw
    rw [Measure.pi_map_pi (f := fun j : Fin n => fun x : ℝ => if j ∈ P then x else 0)
      fun j => by split_ifs <;> fun_prop]
    congr 1
    funext j
    by_cases hj : j ∈ P
    · have hjA : j ∈ A := by
        simp only [hPdef, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact hj.2
      simp only [hj, hjA, ↓reduceIte, Measure.map_id']
    · simp only [hj, ↓reduceIte, Measure.map_const, measure_univ, one_smul]
  have e : (fun z : Fin n → ℝ => ∑ j : Fin n, if j.val < k ∧ j ∈ A then z j else 0) =
      (fun y : Fin n → ℝ => ∑ j, y j) ∘ fun z => fun j : Fin n => if j ∈ P then z j else 0 := by
    funext z
    simp only [Function.comp_apply, hPdef, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [e, ← Measure.map_map (Finset.measurable_sum _ fun j _ => measurable_pi_apply j)
    (by fun_prop), hcoord, pg_stateLaw_sum]

/-- One marked cell with `k ≤ n` open copies: the mixture over the closed sets of its `n` copies
at time `u ≥ 0` of the cell status is the pass kernel of length `u` with `k` open pieces
(proof of Lemma 28). -/
private theorem pg_cell_law (ν : Measure ℝ) [IsProbabilityMeasure ν] (τ : ℝ) {n k : ℕ}
    (hk : k ≤ n) {u : ℝ} (hu : 0 ≤ u) {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    ∑ A : Finset (Fin n), ENNReal.ofReal (clockWeight n u A) *
        stateLaw (fun _ => ν) A {z | passGrowth_cell τ n k A z ∈ S} =
      ∑ j ∈ Finset.range (k + 1),
        ENNReal.ofReal ((k.choose j : ℝ) * Real.exp (-u) ^ j * (1 - Real.exp (-u)) ^ (k - j)) *
          pass_sumLaw ν (k - j) {x | (τ + (1 - τ) / n * j, x) ∈ S} := by
  classical
  set g : ℕ → ℝ≥0∞ := fun c =>
    pass_sumLaw ν c {x | (τ + (1 - τ) / n * ((k - c : ℕ) : ℝ), x) ∈ S} with hg
  have hA : ∀ A : Finset (Fin n), stateLaw (fun _ => ν) A {z | passGrowth_cell τ n k A z ∈ S} =
      g (Finset.univ.filter fun j : Fin n => j.val < k ∧ j ∈ A).card := by
    intro A
    have hO : (Finset.univ.filter fun j : Fin n => j.val < k ∧ j ∉ A).card =
        k - (Finset.univ.filter fun j : Fin n => j.val < k ∧ j ∈ A).card := by
      have h := Finset.card_filter_add_card_filter_not
        (s := Finset.univ.filter fun j : Fin n => j.val < k) (fun j : Fin n => j ∈ A)
      rw [pg_card_lt hk, Finset.filter_filter, Finset.filter_filter] at h
      omega
    have hm : Measurable fun z : Fin n → ℝ => ∑ j : Fin n, if j.val < k ∧ j ∈ A then z j else 0 :=
      Finset.measurable_sum _ fun j _ => by split_ifs <;> fun_prop
    have hSl : MeasurableSet {x : ℝ | (τ + (1 - τ) / n *
        (((Finset.univ.filter fun j : Fin n => j.val < k ∧ j ∉ A).card : ℕ) : ℝ), x) ∈ S} :=
      measurable_prodMk_left hS
    have e1 : {z | passGrowth_cell τ n k A z ∈ S} =
        (fun z : Fin n → ℝ => ∑ j : Fin n, if j.val < k ∧ j ∈ A then z j else 0) ⁻¹'
          {x : ℝ | (τ + (1 - τ) / n *
            (((Finset.univ.filter fun j : Fin n => j.val < k ∧ j ∉ A).card : ℕ) : ℝ), x) ∈ S} := by
      ext z
      simp [passGrowth_cell]
    rw [e1, ← Measure.map_apply hm hSl, pg_stateLaw_partial, hg]
    simp only [hO]
  simp_rw [hA]
  rw [pg_weight_split hk hu g]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [show k + 1 - 1 - j = k - j by omega, Nat.choose_symm hj', hg]
  simp only [show k - (k - j) = j by omega]
  congr 2
  ring

end Cell

/-! ### The pass from one start as a clock mixture -/

section PassMix

variable {N : ℕ} [NeZero N]

/-- The statuses of the sites along a pass on `B` from the start `w₀` (§46.1.5), with the
ordinary copies of `B` indexed through `e` and closed at `A'` with shifts `y`: a cell of `B` of
positive strength has the status `passGrowth_cell` of its open copies, and every other site keeps
its start status `(w₀.2 c / σ, 0)`. -/
def passGrowth_status (M τ : ℝ) (n : ℕ) (B : Finset (Site N)) {m : ℕ} (e : B × Fin n ≃ Fin m)
    (w₀ : Sample N) (A' : Finset (Fin m)) (y : Fin m → ℝ) : Site N → ℝ × ℝ := fun c =>
  if hc : c ∈ B then
    if 0 < w₀.2 c then
      passGrowth_cell τ n (min (passOpen τ n (w₀.2 c / markProb M)) n)
        (Finset.univ.filter fun k => e (⟨c, hc⟩, k) ∈ A') (fun k => y (e (⟨c, hc⟩, k)))
    else (w₀.2 c / markProb M, 0)
  else (w₀.2 c / markProb M, 0)

/-- The sample along a pass on `B` from the start `w₀` (§46.1.5), at the closed copies `A'`
with shifts `y`: the root potential `w₀.1 c + d_c` and the strength `σ t_c` of the statuses
`passGrowth_status`. -/
def passGrowth_state (M τ : ℝ) (n : ℕ) (B : Finset (Site N)) {m : ℕ} (e : B × Fin n ≃ Fin m)
    (w₀ : Sample N) (A' : Finset (Fin m)) (y : Fin m → ℝ) : Sample N :=
  (fun c => w₀.1 c + (passGrowth_status M τ n B e w₀ A' y c).2,
    fun c => markProb M * (passGrowth_status M τ n B e w₀ A' y c).1)

omit [NeZero N] in
/-- The statuses along a pass are measurable in the shifts. -/
private theorem pg_status_meas (M τ : ℝ) (n : ℕ) (B : Finset (Site N)) {m : ℕ}
    (e : B × Fin n ≃ Fin m) (w₀ : Sample N) (A' : Finset (Fin m)) :
    Measurable (passGrowth_status M τ n B e w₀ A') := by
  refine measurable_pi_iff.2 fun c => ?_
  unfold passGrowth_status
  by_cases hc : c ∈ B
  · simp only [hc, ↓reduceDIte]
    split_ifs
    · exact (pg_cell_meas τ n _ _).comp (measurable_pi_iff.2 fun k => measurable_pi_apply _)
    · exact measurable_const
  · simp only [hc, ↓reduceDIte]
    exact measurable_const

omit [NeZero N] in
/-- The sample along a pass is measurable in the shifts. -/
private theorem pg_state_meas (M τ : ℝ) (n : ℕ) (B : Finset (Site N)) {m : ℕ}
    (e : B × Fin n ≃ Fin m) (w₀ : Sample N) (A' : Finset (Fin m)) :
    Measurable (passGrowth_state M τ n B e w₀ A') := by
  have h := pg_status_meas M τ n B e w₀ A'
  unfold passGrowth_state
  refine Measurable.prodMk (measurable_pi_iff.2 fun c => ?_)
    (measurable_pi_iff.2 fun c => ?_)
  · exact measurable_const.add (measurable_snd.comp ((measurable_pi_apply c).comp h))
  · exact measurable_const.mul (measurable_fst.comp ((measurable_pi_apply c).comp h))

/-- A pass of length `s ≥ 0` on one cell is a probability kernel. -/
private theorem pg_passKernel_prob {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {Astar : ℝ}
    (hA : 0 < Astar) (σ τ : ℝ) (n : ℕ) {s : ℝ} (hs : 0 ≤ s) (p : ℝ × ℝ) :
    IsProbabilityMeasure (passKernel χ Astar σ τ n s p) := by
  have : IsProbabilityMeasure (copyLaw χ Astar σ τ n 0) := pg_shiftLaw_prob hχ hA _
  have hx0 : 0 ≤ Real.exp (-s) := (Real.exp_pos _).le
  have hx1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  constructor
  rw [pg_passKernel_eq]
  simp only [_root_.sum_apply, smul_apply, smul_eq_mul]
  have hp : ∀ j, ((pass_sumLaw (copyLaw χ Astar σ τ n 0) (passOpen τ n p.1 - j)).map
      (fun z => (τ + (1 - τ) / n * j, p.2 + z))) Set.univ = 1 := fun j => by
    have : IsProbabilityMeasure (pass_sumLaw (copyLaw χ Astar σ τ n 0) (passOpen τ n p.1 - j)) := by
      unfold pass_sumLaw; infer_instance
    exact measure_univ
  simp only [hp, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (pow_nonneg hx0 _)) (pow_nonneg (by linarith) _), ENNReal.ofReal_eq_one]
  have h := add_pow (Real.exp (-s)) (1 - Real.exp (-s)) (passOpen τ n p.1)
  rw [show Real.exp (-s) + (1 - Real.exp (-s)) = 1 by ring, one_pow] at h
  exact (Finset.sum_congr rfl fun j _ => by ring).trans h.symm

/-- The per-site statuses of a pass of length `u ≥ 0` on `B` from a start on the grid are the
mixture over the closed sets and shifts of the copies of `B` of the statuses along the pass
(proof of Lemma 28). -/
private theorem pg_pass_mix {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {M : ℝ} (hM : 0 < M) {τ : ℝ}
    (hτ1 : τ < 1) {n : ℕ} (hn : 1 ≤ n) (B : Finset (Site N)) {m : ℕ}
    (e : B × Fin n ≃ Fin m) (w₀ : Sample N)
    (hw₀ : ∀ c ∈ B, 0 < w₀.2 c → ∃ a : ℕ, a ≤ n ∧
      w₀.2 c = markProb M * (τ + (1 - τ) / n * ((n : ℝ) - a))) {u : ℝ} (hu : 0 ≤ u) :
    Measure.pi (fun c : Site N => if c ∈ B ∧ 0 < w₀.2 c then
        passKernel χ (shiftCut M) (markProb M) τ n u (w₀.2 c / markProb M, 0)
      else Measure.dirac (w₀.2 c / markProb M, 0)) =
      ∑ A' : Finset (Fin m), ENNReal.ofReal (clockWeight m u A') •
        (stateLaw (fun _ => copyLaw χ (shiftCut M) (markProb M) τ n 0) A').map
          (passGrowth_status M τ n B e w₀ A') := by
  classical
  set ν := copyLaw χ (shiftCut M) (markProb M) τ n 0 with hν
  have hA : 0 < shiftCut M := Real.rpow_pos_of_pos hM _
  have hσ : 0 < markProb M := Real.exp_pos _
  have hνp : IsProbabilityMeasure ν := pg_shiftLaw_prob hχ hA _
  have hκ : ∀ c : Site N, IsProbabilityMeasure (if c ∈ B ∧ 0 < w₀.2 c then
      passKernel χ (shiftCut M) (markProb M) τ n u (w₀.2 c / markProb M, 0)
      else Measure.dirac (w₀.2 c / markProb M, 0)) := fun c => by
    split_ifs
    · exact pg_passKernel_prob hχ hA _ _ _ hu _
    · infer_instance
  refine Measure.pi_eq fun s hs => ?_
  -- the product over the sites splits into the sites off `B` and the cells of `B`
  have hsplit : ∀ f : Site N → ℝ≥0∞, ∏ c, f c =
      (∏ c ∈ Finset.univ.filter (fun c => c ∉ B), f c) * ∏ b : B, f b := fun f => by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun c => c ∈ B) f, mul_comm]
    congr 1
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.prod_coe_sort]
  set α : ℝ≥0∞ := ∏ c ∈ Finset.univ.filter (fun c => c ∉ B),
    (s c).indicator 1 (w₀.2 c / markProb M, (0 : ℝ)) with hα
  -- the status of a cell of `B` as a function of its block
  set Q : B → Finset (Fin n) → (Fin n → ℝ) → ℝ × ℝ := fun b A z =>
    if 0 < w₀.2 b then passGrowth_cell τ n (min (passOpen τ n (w₀.2 b / markProb M)) n) A z
    else (w₀.2 b / markProb M, 0) with hQ
  have hQm : ∀ b A, Measurable (Q b A) := fun b A => by
    simp only [hQ]
    split_ifs
    · exact pg_cell_meas τ n _ A
    · exact measurable_const
  set H : B → Finset (Fin n) → (Fin n → ℝ) → ℝ≥0∞ := fun b A z =>
    (s b).indicator 1 (Q b A z) with hH
  have hHm : ∀ b A, Measurable (H b A) := fun b A =>
    (measurable_one.indicator (hs b)).comp (hQm b A)
  have hstat : ∀ (A' : Finset (Fin m)) (y : Fin m → ℝ) (b : B),
      passGrowth_status M τ n B e w₀ A' y b =
        Q b (Finset.univ.filter fun k => e (b, k) ∈ A') (fun k => y (e (b, k))) := by
    intro A' y b
    simp only [passGrowth_status, b.property, ↓reduceDIte, hQ, Subtype.coe_eta]
  have hoff : ∀ (A' : Finset (Fin m)) (y : Fin m → ℝ) (c : Site N), c ∉ B →
      passGrowth_status M τ n B e w₀ A' y c = (w₀.2 c / markProb M, 0) := by
    intro A' y c hc
    simp only [passGrowth_status, hc, ↓reduceDIte]
  have hind : ∀ (A' : Finset (Fin m)) (y : Fin m → ℝ),
      (passGrowth_status M τ n B e w₀ A' ⁻¹' Set.univ.pi s).indicator 1 y =
        α * ∏ b : B, H b (Finset.univ.filter fun k => e (b, k) ∈ A') (fun k => y (e (b, k))) := by
    intro A' y
    have h1 : (passGrowth_status M τ n B e w₀ A' ⁻¹' Set.univ.pi s).indicator
        (1 : (Fin m → ℝ) → ℝ≥0∞) y =
        ∏ c, (s c).indicator 1 (passGrowth_status M τ n B e w₀ A' y c) := by
      by_cases hy : y ∈ passGrowth_status M τ n B e w₀ A' ⁻¹' Set.univ.pi s
      · rw [Set.indicator_of_mem hy]
        simp only [Set.mem_preimage, Set.mem_univ_pi] at hy
        exact (Finset.prod_eq_one fun c _ => by rw [Set.indicator_of_mem (hy c)]; rfl).symm
      · rw [Set.indicator_of_notMem hy]
        simp only [Set.mem_preimage, Set.mem_univ_pi, not_forall] at hy
        obtain ⟨c, hc⟩ := hy
        exact (Finset.prod_eq_zero (Finset.mem_univ c) (Set.indicator_of_notMem hc _)).symm
    rw [h1, hsplit, hα]
    congr 1
    · refine Finset.prod_congr rfl fun c hc => ?_
      rw [hoff A' y c (Finset.mem_filter.1 hc).2]
    · refine Finset.prod_congr rfl fun b _ => ?_
      rw [hstat A' y b]
  have hpm : ∀ A', MeasurableSet (passGrowth_status M τ n B e w₀ A' ⁻¹' Set.univ.pi s) :=
    fun A' => pg_status_meas M τ n B e w₀ A' (MeasurableSet.univ_pi hs)
  have hRHS : (∑ A' : Finset (Fin m), ENNReal.ofReal (clockWeight m u A') •
      (stateLaw (fun _ => ν) A').map (passGrowth_status M τ n B e w₀ A')) (Set.univ.pi s) =
      α * ∏ b : B, ∑ A : Finset (Fin n), ENNReal.ofReal (clockWeight n u A) *
        ∫⁻ z, H b A z ∂stateLaw (fun _ => ν) A := by
    simp only [_root_.sum_apply, smul_apply, smul_eq_mul]
    simp_rw [Measure.map_apply (pg_status_meas M τ n B e w₀ _) (MeasurableSet.univ_pi hs),
      ← lintegral_indicator_one (hpm _), hind]
    have hmeas : ∀ A' : Finset (Fin m), Measurable fun y : Fin m → ℝ =>
        ∏ b : B, H b (Finset.univ.filter fun k => e (b, k) ∈ A') (fun k => y (e (b, k))) :=
      fun A' => Finset.measurable_prod _ fun b _ => (hHm b _).comp
        (measurable_pi_iff.2 fun k => measurable_pi_apply _)
    simp_rw [lintegral_const_mul _ (hmeas _)]
    rw [← pg_block_mix e ν hu H hHm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A' _ => ?_
    ring
  rw [hRHS, hsplit]
  congr 1
  · rw [hα]
    refine Finset.prod_congr rfl fun c hc => ?_
    have hcB : c ∉ B := (Finset.mem_filter.1 hc).2
    simp only [hcB, false_and, ↓reduceIte]
    rw [Measure.dirac_apply' _ (hs c)]
  · refine Finset.prod_congr rfl fun b _ => ?_
    by_cases hpos : 0 < w₀.2 b
    · -- an active cell: the pass kernel with `k_b` open pieces
      obtain ⟨a, ha, hwa⟩ := hw₀ b b.property hpos
      have ht : w₀.2 b / markProb M = τ + (1 - τ) / n * ((n : ℝ) - a) := by
        rw [hwa, mul_div_cancel_left₀ _ hσ.ne']
      have hk : passOpen τ n (w₀.2 b / markProb M) = n - a := by
        rw [ht, pg_passOpen_grid hτ1 hn ha]
      have hkmin : min (passOpen τ n (w₀.2 b / markProb M)) n = n - a := by
        rw [hk]; exact min_eq_left (Nat.sub_le n a)
      have hint : ∀ A : Finset (Fin n), ∫⁻ z, H b A z ∂stateLaw (fun _ => ν) A =
          stateLaw (fun _ => ν) A {z | passGrowth_cell τ n (n - a) A z ∈ s b} := by
        intro A
        have hmset : MeasurableSet {z | passGrowth_cell τ n (n - a) A z ∈ s b} :=
          pg_cell_meas τ n _ A (hs b)
        rw [← lintegral_indicator_one hmset]
        refine lintegral_congr fun z => ?_
        simp only [hH, hQ, hpos, ↓reduceIte, hkmin]
        by_cases hz : passGrowth_cell τ n (n - a) A z ∈ s b
        · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (show z ∈ {z |
            passGrowth_cell τ n (n - a) A z ∈ s b} from hz)]
          rfl
        · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (show z ∉ {z |
            passGrowth_cell τ n (n - a) A z ∈ s b} from hz)]
      simp_rw [hint]
      rw [pg_cell_law ν τ (Nat.sub_le n a) hu (hs b)]
      simp only [b.property, hpos, and_self, ↓reduceIte]
      rw [pg_passKernel_eq]
      simp only [hk, _root_.sum_apply, smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Measure.map_apply (by fun_prop) (hs b)]
      congr 2
      ext x
      simp
    · -- an inactive cell keeps its start status
      have hconst : ∀ A : Finset (Fin n), ∫⁻ z, H b A z ∂stateLaw (fun _ => ν) A =
          (s b).indicator 1 (w₀.2 b / markProb M, (0 : ℝ)) := by
        intro A
        simp only [hH, hQ, hpos, ↓reduceIte, lintegral_const, measure_univ, mul_one]
      simp_rw [hconst]
      rw [← Finset.sum_mul, pg_weight_sum n hu, one_mul]
      simp only [hpos, and_false, ↓reduceIte]
      rw [Measure.dirac_apply' _ (hs b)]

/-- The pass expectation from a start on the grid at length `u ≥ 0` is the clock mixture over
the copies of `B` of the samples along the pass (proof of Lemma 28). -/
private theorem pg_pass_integral {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {M : ℝ} (hM : 0 < M)
    {τ : ℝ} (hτ1 : τ < 1) {n : ℕ} (hn : 1 ≤ n) (B : Finset (Site N)) {m : ℕ}
    (e : B × Fin n ≃ Fin m) (w₀ : Sample N)
    (hw₀ : ∀ c ∈ B, 0 < w₀.2 c → ∃ a : ℕ, a ≤ n ∧
      w₀.2 c = markProb M * (τ + (1 - τ) / n * ((n : ℝ) - a))) {u : ℝ} (hu : 0 ≤ u)
    {H : Sample N → ℝ} (hHm : Measurable H) {K : ℝ} (hHb : ∀ w, |H w| ≤ K) :
    ∫ w, H w ∂passSample χ M τ n u B w₀ =
      clockMix (fun _ : Fin m => copyLaw χ (shiftCut M) (markProb M) τ n 0)
        (fun A' y => H (passGrowth_state M τ n B e w₀ A' y)) u := by
  classical
  set ν := copyLaw χ (shiftCut M) (markProb M) τ n 0 with hν
  have hA : 0 < shiftCut M := Real.rpow_pos_of_pos hM _
  have hνp : IsProbabilityMeasure ν := pg_shiftLaw_prob hχ hA _
  have hφ : Measurable fun u : Site N → ℝ × ℝ =>
      ((fun c => w₀.1 c + (u c).2, fun c => markProb M * (u c).1) : Sample N) := by
    refine Measurable.prodMk (measurable_pi_iff.2 fun c => ?_)
      (measurable_pi_iff.2 fun c => ?_)
    · exact measurable_const.add (measurable_snd.comp (measurable_pi_apply c))
    · exact measurable_const.mul (measurable_fst.comp (measurable_pi_apply c))
  have hHφ : Measurable fun u : Site N → ℝ × ℝ =>
      H ((fun c => w₀.1 c + (u c).2, fun c => markProb M * (u c).1) : Sample N) := hHm.comp hφ
  unfold passSample
  rw [integral_map hφ.aemeasurable hHm.aestronglyMeasurable,
    pg_pass_mix hχ hM hτ1 hn B e w₀ hw₀ hu]
  have hfin : ∀ A' : Finset (Fin m), IsFiniteMeasure (ENNReal.ofReal (clockWeight m u A') •
      (stateLaw (fun _ => ν) A').map (passGrowth_status M τ n B e w₀ A')) := fun A' => by
    have : IsProbabilityMeasure ((stateLaw (fun _ => ν) A').map
        (passGrowth_status M τ n B e w₀ A')) := inferInstance
    exact ⟨by
      simp only [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  rw [integral_finsetSum_measure fun A' _ => Integrable.of_bound hHφ.aestronglyMeasurable K
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hHb _)]
  unfold clockMix
  refine Finset.sum_congr rfl fun A' _ => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (pg_weight_nonneg m hu A'), smul_eq_mul,
    integral_map (pg_status_meas M τ n B e w₀ A').aemeasurable hHφ.aestronglyMeasurable]
  rfl

end PassMix

/-! ### The generator along a pass -/

section Generator

open Anderson2D.Clock

variable {N : ℕ}

/-- Closing an open copy `k < k_b` of a cell moves its status by `(-(1 - τ)/n, z)`. -/
private theorem pg_cell_close (τ : ℝ) {n kb : ℕ} (A : Finset (Fin n)) (zs : Fin n → ℝ)
    {k : Fin n} (hk : k.val < kb) (hkA : k ∉ A) (z : ℝ) :
    passGrowth_cell τ n kb (insert k A) (Function.update zs k z) =
      ((passGrowth_cell τ n kb A zs).1 - (1 - τ) / n, (passGrowth_cell τ n kb A zs).2 + z) := by
  classical
  unfold passGrowth_cell
  have hset : (Finset.univ.filter fun j : Fin n => j.val < kb ∧ j ∉ insert k A) =
      (Finset.univ.filter fun j : Fin n => j.val < kb ∧ j ∉ A).erase k := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_erase]
    tauto
  have hmem : k ∈ (Finset.univ.filter fun j : Fin n => j.val < kb ∧ j ∉ A) := by
    simp [hk, hkA]
  have hcard := Finset.card_erase_add_one hmem
  refine Prod.ext ?_ ?_
  · simp only [hset]
    have : ((((Finset.univ.filter fun j : Fin n => j.val < kb ∧ j ∉ A).erase k).card : ℕ) : ℝ) =
        (((Finset.univ.filter fun j : Fin n => j.val < kb ∧ j ∉ A).card : ℕ) : ℝ) - 1 := by
      rw [← hcard]; push_cast; ring
    rw [this]
    ring
  · simp only
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k), ← Finset.sum_erase_add _ _
      (Finset.mem_univ k)]
    have hrest : ∑ j ∈ Finset.univ.erase k, (if j.val < kb ∧ j ∈ insert k A then
        Function.update zs k z j else 0) =
        ∑ j ∈ Finset.univ.erase k, (if j.val < kb ∧ j ∈ A then zs j else 0) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j ≠ k := Finset.ne_of_mem_erase hj
      simp only [Finset.mem_insert, hjk, false_or, Function.update_of_ne hjk]
    rw [hrest]
    simp only [Finset.mem_insert, true_or, and_true, hk, hkA, and_false, ↓reduceIte,
      Function.update_self]
    ring

/-- A copy `k ≥ k_b` of a cell is not open at the start: it does not change the status. -/
private theorem pg_cell_dummy (τ : ℝ) {n kb : ℕ} (A : Finset (Fin n)) (zs : Fin n → ℝ)
    {k : Fin n} (hk : kb ≤ k.val) (z : ℝ) :
    passGrowth_cell τ n kb (insert k A) (Function.update zs k z) =
      passGrowth_cell τ n kb A zs := by
  classical
  unfold passGrowth_cell
  have hset : (Finset.univ.filter fun j : Fin n => j.val < kb ∧ j ∉ insert k A) =
      (Finset.univ.filter fun j : Fin n => j.val < kb ∧ j ∉ A) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 (Or.inr h)⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun h => h.elim (fun h' => ?_) h2⟩
      subst h'
      omega
  refine Prod.ext ?_ ?_
  · simp only [hset]
  · simp only
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j.val < kb
    · have hjk : j ≠ k := fun h => by subst h; omega
      simp only [hj, true_and, Finset.mem_insert, hjk, false_or, Function.update_of_ne hjk]
    · simp only [hj, false_and, ↓reduceIte]

/-- The block of a cell `b' ≠ b` does not see the copies of `b`. -/
private theorem pg_block_other {B : Finset (Site N)} {n m : ℕ} (e : B × Fin n ≃ Fin m)
    (A' : Finset (Fin m)) (y : Fin m → ℝ) {b b' : B} (hb : b' ≠ b) (k : Fin n) (z : ℝ) :
    (Finset.univ.filter fun j => e (b', j) ∈ insert (e (b, k)) A') =
        (Finset.univ.filter fun j => e (b', j) ∈ A') ∧
      (fun j => Function.update y (e (b, k)) z (e (b', j))) = fun j => y (e (b', j)) := by
  classical
  have hne : ∀ j, e (b', j) ≠ e (b, k) := fun j h => hb (congrArg Prod.fst (e.injective h))
  refine ⟨?_, ?_⟩
  · ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hne j, false_or]
  · funext j
    rw [Function.update_of_ne (hne j)]

/-- The block of the cell `b` after the closure of its copy `k`. -/
private theorem pg_block_self {B : Finset (Site N)} {n m : ℕ} (e : B × Fin n ≃ Fin m)
    (A' : Finset (Fin m)) (y : Fin m → ℝ) (b : B) (k : Fin n) (z : ℝ) :
    (Finset.univ.filter fun j => e (b, j) ∈ insert (e (b, k)) A') =
        insert k (Finset.univ.filter fun j => e (b, j) ∈ A') ∧
      (fun j => Function.update y (e (b, k)) z (e (b, j))) =
        Function.update (fun j => y (e (b, j))) k z := by
  classical
  have hinj : ∀ j, e (b, j) = e (b, k) ↔ j = k := fun j =>
    ⟨fun h => congrArg Prod.snd (e.injective h), fun h => h ▸ rfl⟩
  refine ⟨?_, ?_⟩
  · ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hinj j]
  · funext j
    by_cases hj : j = k
    · subst hj; simp
    · rw [Function.update_of_ne (fun h => hj ((hinj j).1 h)), Function.update_of_ne hj]

/-- The statuses after closing the copy `e (b, k)` with shift `z`: unchanged off `b`. -/
private theorem pg_status_close_off (M τ : ℝ) (n : ℕ) (B : Finset (Site N)) {m : ℕ}
    (e : B × Fin n ≃ Fin m) (w₀ : Sample N) (A' : Finset (Fin m)) (y : Fin m → ℝ) (b : B)
    (k : Fin n) (z : ℝ) {c : Site N} (hc : c ≠ b) :
    passGrowth_status M τ n B e w₀ (insert (e (b, k)) A') (Function.update y (e (b, k)) z) c =
      passGrowth_status M τ n B e w₀ A' y c := by
  unfold passGrowth_status
  by_cases hcB : c ∈ B
  · have hb' : (⟨c, hcB⟩ : B) ≠ b := fun h => hc (congrArg Subtype.val h)
    obtain ⟨h1, h2⟩ := pg_block_other e A' y hb' k z
    simp only [hcB, ↓reduceDIte, h1, h2]
  · simp only [hcB, ↓reduceDIte]

/-- The statuses after closing the copy `e (b, k)` with shift `z`: the status at `b`. -/
private theorem pg_status_close_self (M τ : ℝ) (n : ℕ) (B : Finset (Site N)) {m : ℕ}
    (e : B × Fin n ≃ Fin m) (w₀ : Sample N) (A' : Finset (Fin m)) (y : Fin m → ℝ) (b : B)
    (k : Fin n) (z : ℝ) :
    passGrowth_status M τ n B e w₀ (insert (e (b, k)) A') (Function.update y (e (b, k)) z) b =
      if 0 < w₀.2 b then
        passGrowth_cell τ n (min (passOpen τ n (w₀.2 b / markProb M)) n)
          (insert k (Finset.univ.filter fun j => e (b, j) ∈ A'))
          (Function.update (fun j => y (e (b, j))) k z)
      else (w₀.2 b / markProb M, 0) := by
  obtain ⟨h1, h2⟩ := pg_block_self e A' y b k z
  simp only [passGrowth_status, b.property, ↓reduceDIte, Subtype.coe_eta, h1, h2]

/-- The status at a cell `b` of `B`. -/
private theorem pg_status_self (M τ : ℝ) (n : ℕ) (B : Finset (Site N)) {m : ℕ}
    (e : B × Fin n ≃ Fin m) (w₀ : Sample N) (A' : Finset (Fin m)) (y : Fin m → ℝ) (b : B) :
    passGrowth_status M τ n B e w₀ A' y b =
      if 0 < w₀.2 b then
        passGrowth_cell τ n (min (passOpen τ n (w₀.2 b / markProb M)) n)
          (Finset.univ.filter fun j => e (b, j) ∈ A') (fun j => y (e (b, j)))
      else (w₀.2 b / markProb M, 0) := by
  simp only [passGrowth_status, b.property, ↓reduceDIte, Subtype.coe_eta]

/-- Closing an open copy `e (b, k)`, `k < k_b`, of an active cell `b` is `copyClose` at `b`
(§46.1.5). -/
private theorem pg_state_close {M τ : ℝ} (hσ : 0 < markProb M) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    {n : ℕ} (B : Finset (Site N)) {m : ℕ} (e : B × Fin n ≃ Fin m) (w₀ : Sample N)
    (A' : Finset (Fin m)) (y : Fin m → ℝ) (b : B) (k : Fin n) (hA' : e (b, k) ∉ A')
    (hpos : 0 < w₀.2 b) (hk : k.val < min (passOpen τ n (w₀.2 b / markProb M)) n) (z : ℝ) :
    passGrowth_state M τ n B e w₀ (insert (e (b, k)) A') (Function.update y (e (b, k)) z) =
      copyClose M τ n b z (passGrowth_state M τ n B e w₀ A' y) := by
  classical
  have hkA : k ∉ (Finset.univ.filter fun j => e (b, j) ∈ A') := by simp [hA']
  have hnew := pg_status_close_self M τ n B e w₀ A' y b k z
  rw [ite_eq_left hpos, pg_cell_close τ _ _ hk hkA z] at hnew
  have hold := pg_status_self M τ n B e w₀ A' y b
  rw [ite_eq_left hpos] at hold
  have hstr : 0 < (passGrowth_state M τ n B e w₀ A' y).2 b := by
    simp only [passGrowth_state, hold, passGrowth_cell]
    refine mul_pos hσ (add_pos_of_pos_of_nonneg hτ0 ?_)
    rcases Nat.eq_zero_or_pos n with hn | hn
    · simp [hn]
    · exact mul_nonneg (div_nonneg (by linarith) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  unfold copyClose
  rw [ite_eq_left hstr]
  refine Prod.ext (funext fun c => ?_) (funext fun c => ?_)
  · by_cases hc : c = b
    · subst hc
      simp only [passGrowth_state, Function.update_self, hnew, hold]
      ring
    · simp only [passGrowth_state, Function.update_of_ne hc,
        pg_status_close_off M τ n B e w₀ A' y b k z hc]
  · by_cases hc : c = b
    · subst hc
      simp only [passGrowth_state, Function.update_self, hnew, hold]
      ring
    · simp only [passGrowth_state, Function.update_of_ne hc,
        pg_status_close_off M τ n B e w₀ A' y b k z hc]

/-- Closing a copy `e (b, k)` that is not open at the start (an inactive cell, or `k ≥ k_b`)
does not change the sample. -/
private theorem pg_state_dummy (M τ : ℝ) {n : ℕ} (B : Finset (Site N)) {m : ℕ}
    (e : B × Fin n ≃ Fin m) (w₀ : Sample N) (A' : Finset (Fin m)) (y : Fin m → ℝ) (b : B)
    (k : Fin n)
    (hd : ¬ (0 < w₀.2 b ∧ k.val < min (passOpen τ n (w₀.2 b / markProb M)) n)) (z : ℝ) :
    passGrowth_state M τ n B e w₀ (insert (e (b, k)) A') (Function.update y (e (b, k)) z) =
      passGrowth_state M τ n B e w₀ A' y := by
  classical
  have hb : passGrowth_status M τ n B e w₀ (insert (e (b, k)) A')
      (Function.update y (e (b, k)) z) b = passGrowth_status M τ n B e w₀ A' y b := by
    rw [pg_status_close_self, pg_status_self]
    by_cases hpos : 0 < w₀.2 b
    · rw [ite_eq_left hpos, ite_eq_left hpos]
      exact pg_cell_dummy τ _ _ (by
        by_contra h
        exact hd ⟨hpos, by omega⟩) z
    · rw [ite_eq_right hpos, ite_eq_right hpos]
  have hall : ∀ c, passGrowth_status M τ n B e w₀ (insert (e (b, k)) A')
      (Function.update y (e (b, k)) z) c = passGrowth_status M τ n B e w₀ A' y c := by
    intro c
    by_cases hc : c = b
    · subst hc; exact hb
    · exact pg_status_close_off M τ n B e w₀ A' y b k z hc
  simp only [passGrowth_state, hall]

/-- The copy closure is jointly measurable in the sample and the shift. -/
private theorem pg_copyClose_meas (M τ : ℝ) (n : ℕ) (c : Site N) :
    Measurable fun p : Sample N × ℝ => copyClose M τ n c p.2 p.1 := by
  unfold copyClose
  refine Measurable.ite (measurableSet_lt measurable_const
    ((measurable_pi_apply c).comp (measurable_snd.comp measurable_fst))) ?_
    (measurable_fst)
  refine Measurable.prodMk ?_ ?_
  · exact measurable_update'.comp ((measurable_fst.comp measurable_fst).prodMk
      (((measurable_pi_apply c).comp (measurable_fst.comp measurable_fst)).add measurable_snd))
  · exact measurable_update'.comp ((measurable_snd.comp measurable_fst).prodMk
      (((measurable_pi_apply c).comp (measurable_snd.comp measurable_fst)).sub
        measurable_const))

/-- The generator of a pass applied to a measurable `F` is measurable. -/
private theorem pg_passGen_meas (χ : ℝ → ℝ) (M τ : ℝ) (n : ℕ) (B : Finset (Site N))
    {F : Sample N → ℝ} (hFm : Measurable F) : Measurable (passGen χ M τ n B F) := by
  have : IsFiniteMeasure (copyLaw χ (shiftCut M) (markProb M) τ n 0) := pg_shiftLaw_finite _ _ _
  unfold passGen
  refine Finset.measurable_sum _ fun c _ => ?_
  have hO : Measurable fun w : Sample N =>
      ((min (passOpen τ n (w.2 c / markProb M)) n : ℕ) : ℝ) := by
    have h1 : Measurable fun w : Sample N => passOpen τ n (w.2 c / markProb M) := by
      unfold passOpen
      exact Measurable.nat_floor (by fun_prop)
    exact (measurable_from_nat (f := fun k : ℕ => ((min k n : ℕ) : ℝ))).comp h1
  have hI : Measurable fun w : Sample N =>
      ∫ y, (F (copyClose M τ n c y w) - F w) ∂copyLaw χ (shiftCut M) (markProb M) τ n 0 := by
    have hj : StronglyMeasurable fun p : Sample N × ℝ => F (copyClose M τ n c p.2 p.1) - F p.1 :=
      ((hFm.comp (pg_copyClose_meas M τ n c)).sub (hFm.comp measurable_fst)).stronglyMeasurable
    exact hj.integral_prod_right'.measurable
  exact Measurable.ite (measurableSet_lt measurable_const
    ((measurable_pi_apply c).comp measurable_snd)) (hO.mul hI) measurable_const

/-- The generator of a pass applied to `F` with `|F| ≤ K` is bounded by `2 n |B| K`. -/
private theorem pg_passGen_bound {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {M : ℝ} (hM : 0 < M)
    (τ : ℝ) (n : ℕ) (B : Finset (Site N)) {F : Sample N → ℝ} {K : ℝ} (hFb : ∀ w, |F w| ≤ K)
    (w : Sample N) : |passGen χ M τ n B F w| ≤ B.card * (n * (2 * K)) := by
  have hA : 0 < shiftCut M := Real.rpow_pos_of_pos hM _
  have : IsProbabilityMeasure (copyLaw χ (shiftCut M) (markProb M) τ n 0) :=
    pg_shiftLaw_prob hχ hA _
  have hK : 0 ≤ K := (abs_nonneg _).trans (hFb w)
  unfold passGen
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun c _ => ?_
  split_ifs
  · rw [abs_mul]
    have h1 : |((min (passOpen τ n (w.2 c / markProb M)) n : ℕ) : ℝ)| ≤ n := by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast min_le_right _ _
    have h2 : |∫ y, (F (copyClose M τ n c y w) - F w)
        ∂copyLaw χ (shiftCut M) (markProb M) τ n 0| ≤ 2 * K := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (C := 2 * K) (ae_of_all _ fun y => ?_)).trans ?_
      · rw [Real.norm_eq_abs]
        have := abs_sub (F (copyClose M τ n c y w)) (F w)
        linarith [hFb (copyClose M τ n c y w), hFb w]
      · simp
    exact mul_le_mul h1 h2 (abs_nonneg _) (Nat.cast_nonneg _)
  · simp only [abs_zero]
    positivity

/-- The generator of the clock mixture of a function of the sample along a pass is the generator
of the pass at that sample (§46.1.5, the sum of (46.11) [eq:SD4] over the active copies). -/
private theorem pg_gen {χ : ℝ → ℝ} {M : ℝ} (hσ : 0 < markProb M) {τ : ℝ} (hτ0 : 0 < τ)
    (hτ1 : τ < 1) {n : ℕ} (hn : 1 ≤ n) (B : Finset (Site N)) {m : ℕ} (e : B × Fin n ≃ Fin m)
    (w₀ : Sample N) (H : Sample N → ℝ) (A' : Finset (Fin m)) (y : Fin m → ℝ) :
    clockGen (fun _ : Fin m => copyLaw χ (shiftCut M) (markProb M) τ n 0)
        (fun A y _ => H (passGrowth_state M τ n B e w₀ A y)) A' y 0 =
      passGen χ M τ n B H (passGrowth_state M τ n B e w₀ A' y) := by
  classical
  set ν := copyLaw χ (shiftCut M) (markProb M) τ n 0 with hν
  set st := passGrowth_state M τ n B e w₀ A' y with hst
  set I : Site N → ℝ := fun c => ∫ z, (H (copyClose M τ n c z st) - H st) ∂ν with hI
  unfold clockGen
  simp only
  -- reindex the open copies by the cells and their copy numbers
  have hsum : ∑ a ∈ A'ᶜ, ∫ z, (H (passGrowth_state M τ n B e w₀ (insert a A')
      (Function.update y a z)) - H (passGrowth_state M τ n B e w₀ A' y)) ∂ν =
      ∑ a : Fin m, if a ∉ A' then ∫ z, (H (passGrowth_state M τ n B e w₀ (insert a A')
        (Function.update y a z)) - H st) ∂ν else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext a; simp
  rw [hsum, ← Fintype.sum_equiv e (fun p => if e p ∉ A' then
    ∫ z, (H (passGrowth_state M τ n B e w₀ (insert (e p) A') (Function.update y (e p) z)) -
      H st) ∂ν else 0) _ fun p => rfl, Fintype.sum_prod_type]
  unfold passGen
  rw [← Finset.sum_coe_sort B]
  refine Finset.sum_congr rfl fun b _ => ?_
  -- one cell `b`
  have hterm : ∀ k : Fin n, (if e (b, k) ∉ A' then ∫ z, (H (passGrowth_state M τ n B e w₀
      (insert (e (b, k)) A') (Function.update y (e (b, k)) z)) - H st) ∂ν else 0) =
      if 0 < w₀.2 b ∧ k.val < min (passOpen τ n (w₀.2 b / markProb M)) n ∧ e (b, k) ∉ A' then
        I b else 0 := by
    intro k
    by_cases hA : e (b, k) ∉ A'
    · by_cases hd : 0 < w₀.2 b ∧ k.val < min (passOpen τ n (w₀.2 b / markProb M)) n
      · rw [ite_eq_left hA, ite_eq_left ⟨hd.1, hd.2, hA⟩, hI]
        simp only
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        simp only
        rw [pg_state_close hσ hτ0 hτ1 B e w₀ A' y b k hA hd.1 hd.2 z]
      · rw [ite_eq_left hA, ite_eq_right (fun h => hd ⟨h.1, h.2.1⟩)]
        simp only [pg_state_dummy M τ B e w₀ A' y b k hd, hst, sub_self, integral_zero]
    · rw [ite_eq_right hA, ite_eq_right (fun h => hA h.2.2)]
  simp_rw [hterm]
  have hold := pg_status_self M τ n B e w₀ A' y b
  by_cases hpos : 0 < w₀.2 b
  · rw [ite_eq_left hpos] at hold
    set kb := min (passOpen τ n (w₀.2 b / markProb M)) n with hkb
    set Ab := Finset.univ.filter fun j => e (b, j) ∈ A' with hAb
    set o := (Finset.univ.filter fun j : Fin n => j.val < kb ∧ j ∉ Ab).card with ho
    have hon : o ≤ n := by
      simpa using Finset.card_le_univ (Finset.univ.filter fun j : Fin n => j.val < kb ∧ j ∉ Ab)
    have hstb : st.2 b = markProb M * (τ + (1 - τ) / n * (o : ℝ)) := by
      simp only [hst, passGrowth_state, hold, passGrowth_cell, ho]
    have hstpos : 0 < st.2 b := by
      rw [hstb]
      refine mul_pos hσ (add_pos_of_pos_of_nonneg hτ0 ?_)
      exact mul_nonneg (div_nonneg (by linarith) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have hopen : min (passOpen τ n (st.2 b / markProb M)) n = o := by
      rw [hstb, mul_div_cancel_left₀ _ hσ.ne', pg_passOpen_cnt hτ1 hn hon]
      exact min_eq_left hon
    rw [ite_eq_left hstpos, hopen]
    simp only [hpos, true_and]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 2
    rw [ho, hAb]
    congr 1
    ext j
    simp
  · rw [ite_eq_right hpos] at hold
    have hstb : st.2 b = w₀.2 b := by
      simp only [hst, passGrowth_state, hold]
      field_simp
    rw [ite_eq_right (by rw [hstb]; exact hpos)]
    simp [hpos]

end Generator

/-! ### Finiteness of the cell law and measurability of the pass -/

section Finite

/-- The bump law has finite mass for every width. -/
private theorem pg_bumpLaw_finite (w : ℝ) : IsFiniteMeasure (bumpLaw w) := by
  obtain ⟨h1, h2, -, -⟩ := bumpF_spec
  rcases lt_or_ge 0 w with hw | hw
  · have hi : Integrable bumpF := Integrable.of_integral_ne_zero (by rw [h1]; exact one_ne_zero)
    have hi' : Integrable fun y : ℝ => bumpF (y / w) / w := (hi.comp_div hw.ne').div_const w
    refine ⟨?_⟩
    rw [bumpLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hi'.2.lt_top.trans_le' (lintegral_mono fun y => by
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _))
  · have h0 : (fun y => ENNReal.ofReal (bumpF (y / w) / w)) = 0 := by
      funext y
      simp only [Pi.zero_apply]
      exact ENNReal.ofReal_eq_zero.2 (div_nonpos_of_nonneg_of_nonpos (h2 _) hw)
    rw [bumpLaw, h0, withDensity_zero]
    infer_instance

/-- The product law of the marked variables has finite mass. -/
private theorem pg_markedPrior_finite (L : ℕ) (D₁ D₂ Db ε : ℝ) :
    IsFiniteMeasure (markedPrior L D₁ D₂ Db ε) := by
  have : ∀ w, IsFiniteMeasure (bumpLaw w) := pg_bumpLaw_finite
  have : ∀ r, IsFiniteMeasure (unifLaw r) := fun r => by unfold unifLaw; infer_instance
  unfold markedPrior boundaryLaw
  infer_instance

/-- The marked law in cell coordinates has finite mass. -/
private theorem pg_cellMarked_finite (L : ℕ) (D₁ D₂ Db : ℝ) (cc : CellChoice L) :
    IsFiniteMeasure (cellMarked L D₁ D₂ Db cc) := by
  have := pg_markedPrior_finite L D₁ D₂ Db (shellResp L cc.v₀ cc.E)
  unfold cellMarked markedLaw
  infer_instance

/-- The cell law of Lemma 24 has finite mass. -/
private theorem pg_stdCell_finite (χ : ℝ → ℝ) (M D₁ D₂ Db : ℝ)
    (cc : CellChoice (cellSide M)) : IsFiniteMeasure (stdCellLaw χ M D₁ D₂ Db cc) := by
  have := pg_cellMarked_finite (cellSide M) D₁ D₂ Db cc
  have hgi : Integrable (gaussDens (ι := CellSlot (cellSide M)) M) :=
    show Integrable _ (volume : Measure (CellSlot (cellSide M) → ℝ)) from
      Integrable.fintype_prod fun _ => integrable_gaussianPDFReal 0 _
  have hg : IsFiniteMeasure (volume.withDensity fun y : CellCoord (cellSide M) =>
      ENNReal.ofReal (gaussDens M y)) := isFiniteMeasure_withDensity_ofReal hgi.2
  have hle : volume.withDensity (fun y : CellCoord (cellSide M) => ENNReal.ofReal
      (gaussDens M y - markProb M * completedDens (cellSide M) χ M D₁ D₂ Db cc y)) ≤
      volume.withDensity fun y => ENNReal.ofReal (gaussDens M y) :=
    withDensity_mono (ae_of_all _ fun y => ENNReal.ofReal_le_ofReal (by
      have : 0 ≤ markProb M * completedDens (cellSide M) χ M D₁ D₂ Db cc y :=
        mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg
      linarith))
  have h2 := isFiniteMeasure_of_le _ hle
  have h1 : IsFiniteMeasure (volume.withDensity fun y : CellCoord (cellSide M) =>
      ENNReal.ofReal (markProb M * markedDens (cellSide M) D₁ D₂ Db cc y)) := by
    refine isFiniteMeasure_withDensity (ne_top_of_le_ne_top (b := ENNReal.ofReal (markProb M) *
      cellMarked (cellSide M) D₁ D₂ Db cc Set.univ)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) ?_)
    calc ∫⁻ y, ENNReal.ofReal (markProb M * markedDens (cellSide M) D₁ D₂ Db cc y)
        ≤ ∫⁻ y, ENNReal.ofReal (markProb M) *
            (cellMarked (cellSide M) D₁ D₂ Db cc).rnDeriv volume y := by
          refine lintegral_mono fun y => ?_
          rw [ENNReal.ofReal_mul (show 0 ≤ markProb M from (Real.exp_pos _).le)]
          gcongr
          exact ENNReal.ofReal_toReal_le
      _ = ENNReal.ofReal (markProb M) *
            ∫⁻ y, (cellMarked (cellSide M) D₁ D₂ Db cc).rnDeriv volume y :=
          lintegral_const_mul _ (Measure.measurable_rnDeriv _ _)
      _ ≤ _ := by gcongr; exact Measure.lintegral_rnDeriv_le
  unfold stdCellLaw cellLaw
  infer_instance

variable {N : ℕ} [NeZero N]

/-- The exposed law at the statuses of a stage is a finite measure. -/
private theorem pg_stageLaw_finite {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {M : ℝ} (hM : 0 < M)
    (D₁ D₂ Db : ℝ) (cc : CellChoice (cellSide M)) (c₀ : Site N) {τ T : ℝ} (hτ0 : 0 < τ)
    (hτ1 : τ < 1) {n : ℕ} (hn : 1 ≤ n) (hT : 0 ≤ T) (A B : Finset (Site N)) {s : ℝ}
    (hs : 0 ≤ s) : IsFiniteMeasure (stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B s) := by
  have := pg_stdCell_finite χ M D₁ D₂ Db cc
  have hst : ∀ c, IsProbabilityMeasure (stageStatus χ M τ T n A B s c) := fun c =>
    (stageStatus_prob hχ hM hτ0.le hτ1 hn hT A B hs c).1
  have : ∀ c : candSet N (candPeriod M) c₀, IsFiniteMeasure
      (cellStateLaw (stdCellLaw χ M D₁ D₂ Db cc) (stageStatus χ M τ T n A B s c)) := fun c => by
    unfold cellStateLaw
    infer_instance
  unfold stageLaw stdExposed exposedLaw
  infer_instance

/-- The law of `S(P')` is a finite measure. -/
private theorem pg_maskLaw_finite {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {M : ℝ} (hM : 0 < M)
    (D₁ D₂ Db : ℝ) (cc : CellChoice (cellSide M)) (c₀ : Site N) {τ T : ℝ} (hτ0 : 0 < τ)
    (hτ1 : τ < 1) {n : ℕ} (hn : 1 ≤ n) (hT : 0 ≤ T) (P' : Finset (Site N)) :
    IsFiniteMeasure (maskLaw χ M D₁ D₂ Db cc N c₀ τ T n P') :=
  pg_stageLaw_finite hχ hM D₁ D₂ Db cc c₀ hτ0 hτ1 hn hT P' ∅ le_rfl

/-- The stage at length `0` is the law of `S(A ∪ B)`. -/
private theorem pg_stage_zero (χ : ℝ → ℝ) (M D₁ D₂ Db : ℝ) (cc : CellChoice (cellSide M))
    (c₀ : Site N) (τ T : ℝ) (n : ℕ) (A B : Finset (Site N)) :
    stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B 0 = maskLaw χ M D₁ D₂ Db cc N c₀ τ T n (A ∪ B) := by
  unfold stageLaw maskLaw maskStatus
  congr 1
  funext c
  unfold stageStatus
  by_cases ha : c ∈ A
  · simp [ha]
  · by_cases hb : c ∈ B
    · simp [ha, hb]
    · simp [ha, hb]

/-- The image of a measurable family of measures under a jointly measurable map. -/
private theorem pg_measurable_map_kernel {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] (η : α → Measure β) (hη : Measurable η)
    [hp : ∀ a, IsProbabilityMeasure (η a)] {g : α × β → γ} (hg : Measurable g) :
    Measurable fun a => (η a).map fun b => g (a, b) := by
  let κ : Kernel α β := ⟨η, hη⟩
  have : IsMarkovKernel κ := ⟨hp⟩
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  have : ∀ a, ((η a).map fun b => g (a, b)) S = κ a (Prod.mk a ⁻¹' (g ⁻¹' S)) := fun a => by
    have hm : Measurable fun b => g (a, b) := hg.comp measurable_prodMk_left
    rw [Measure.map_apply hm hS]; rfl
  simp_rw [this]
  exact Kernel.measurable_kernel_prodMk_left (hg hS)

/-- The image of a finite measure under the sections of a jointly measurable map. -/
private theorem pg_measurable_map {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (ρ : Measure β) [SFinite ρ] {g : α × β → γ} (hg : Measurable g) :
    Measurable fun a => ρ.map fun b => g (a, b) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  have : ∀ a, (ρ.map fun b => g (a, b)) S = ρ (Prod.mk a ⁻¹' (g ⁻¹' S)) := fun a => by
    have hm : Measurable fun b => g (a, b) := hg.comp measurable_prodMk_left
    rw [Measure.map_apply hm hS]; rfl
  simp_rw [this]
  exact measurable_measure_prodMk_left (hg hS)

/-- A finite combination of measurable families of measures is measurable. -/
private theorem pg_measurable_sum_smul {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (s : Finset ι) (c : ι → ℝ≥0∞) {K : ι → α → Measure β} (hK : ∀ j, Measurable (K j)) :
    Measurable fun a => ∑ j ∈ s, c j • K j a := by
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  simp only [_root_.sum_apply, smul_apply, smul_eq_mul]
  exact Finset.measurable_sum _ fun j _ =>
    ((Measure.measurable_coe hS).comp (hK j)).const_mul _

/-- A product of measurable families of finite measures is measurable. -/
private theorem pg_measurable_pi {β : Type*} [MeasurableSpace β] {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)] (κ : ∀ i, β → Measure (α i))
    [∀ i b, IsFiniteMeasure (κ i b)] (hκ : ∀ i, Measurable (κ i)) :
    Measurable fun b => Measure.pi fun i => κ i b := by
  refine Measurable.measure_of_isPiSystem generateFrom_pi.symm isPiSystem_pi ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    simp_rw [Measure.pi_pi]
    exact Finset.measurable_prod _ fun i _ =>
      (Measure.measurable_coe (hs i (Set.mem_univ _))).comp (hκ i)
  · have : (Set.univ : Set (∀ i, α i)) = Set.pi Set.univ fun _ => Set.univ := by simp
    simp_rw [this, Measure.pi_pi]
    exact Finset.measurable_prod _ fun i _ =>
      (Measure.measurable_coe MeasurableSet.univ).comp (hκ i)

/-- The integral against a bind of a measurable family of measures of bounded mass. -/
private theorem pg_integral_bind {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (R : Measure α) [IsFiniteMeasure R] (Kf : α → Measure β) (hK : Measurable Kf) {c : ℝ≥0∞}
    (hc : c ≠ ⊤) (hb : ∀ a, Kf a Set.univ ≤ c) {f : β → ℝ} (hf : Integrable f (R.bind Kf)) :
    ∫ x, f x ∂R.bind Kf = ∫ a, ∫ x, f x ∂Kf a ∂R := by
  let κ : Kernel Unit α := Kernel.const Unit R
  let η : Kernel α β := ⟨Kf, hK⟩
  have : IsFiniteKernel η := ⟨⟨c, hc.lt_top, hb⟩⟩
  have h : (η ∘ₖ κ) () = R.bind Kf := by
    rw [Kernel.comp_apply]
    rfl
  rw [← h] at hf ⊢
  exact Kernel.integral_comp hf

/-- The pass kernel on one cell is measurable in the status. -/
private theorem pg_passKernel_measurable (χ : ℝ → ℝ) (Astar σ τ : ℝ) (n : ℕ) (s : ℝ) :
    Measurable (passKernel χ Astar σ τ n s) := by
  set ν := copyLaw χ Astar σ τ n 0
  have : IsFiniteMeasure ν := pg_shiftLaw_finite _ _ _
  let F : ℝ × ℕ → Measure (ℝ × ℝ) := fun q => ∑ j ∈ Finset.range (q.2 + 1),
      ENNReal.ofReal ((q.2.choose j : ℝ) * Real.exp (-s) ^ j * (1 - Real.exp (-s)) ^ (q.2 - j)) •
      (pass_sumLaw ν (q.2 - j)).map (fun z => (τ + (1 - τ) / n * j, q.1 + z))
  have hF : Measurable F := by
    refine measurable_from_prod_countable_left fun k => ?_
    refine pg_measurable_sum_smul (Finset.range (k + 1)) (fun j => ENNReal.ofReal
      ((k.choose j : ℝ) * Real.exp (-s) ^ j * (1 - Real.exp (-s)) ^ (k - j))) fun j => ?_
    have : IsFiniteMeasure (pass_sumLaw ν (k - j)) := by
      unfold pass_sumLaw
      infer_instance
    exact pg_measurable_map (pass_sumLaw ν (k - j)) (g := fun q : ℝ × ℝ => (τ + (1 - τ) / n * j,
        q.1 + q.2)) (by fun_prop)
  have hO : Measurable fun t : ℝ => passOpen τ n t := by
    unfold passOpen
    exact Measurable.nat_floor (by fun_prop)
  have : passKernel χ Astar σ τ n s = F ∘ fun p => (p.2, passOpen τ n p.1) := by
    funext p
    exact pg_passKernel_eq χ Astar σ τ n s p
  rw [this]
  exact hF.comp (measurable_snd.prodMk (hO.comp measurable_fst))

/-- A pass of length `u ≥ 0` from any start is a probability measure. -/
private theorem pg_passSample_prob {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {M : ℝ} (hM : 0 < M)
    (τ : ℝ) (n : ℕ) {u : ℝ} (hu : 0 ≤ u) (B : Finset (Site N)) (w : Sample N) :
    IsProbabilityMeasure (passSample χ M τ n u B w) := by
  have hA : 0 < shiftCut M := Real.rpow_pos_of_pos hM _
  have : ∀ c, IsProbabilityMeasure (if c ∈ B ∧ 0 < w.2 c then
      passKernel χ (shiftCut M) (markProb M) τ n u (w.2 c / markProb M, 0)
      else Measure.dirac (w.2 c / markProb M, 0)) := fun c => by
    split_ifs
    · exact pg_passKernel_prob hχ hA _ _ _ hu _
    · infer_instance
  unfold passSample
  infer_instance

/-- A pass of length `u ≥ 0` is measurable in the start. -/
private theorem pg_passSample_meas {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {M : ℝ} (hM : 0 < M)
    (τ : ℝ) (n : ℕ) {u : ℝ} (hu : 0 ≤ u) (B : Finset (Site N)) :
    Measurable (passSample χ M τ n u B) := by
  classical
  have hA : 0 < shiftCut M := Real.rpow_pos_of_pos hM _
  set κ : Site N → Sample N → Measure (ℝ × ℝ) := fun c w => if c ∈ B ∧ 0 < w.2 c then
      passKernel χ (shiftCut M) (markProb M) τ n u (w.2 c / markProb M, 0)
      else Measure.dirac (w.2 c / markProb M, 0) with hκ
  have hprob : ∀ c w, IsProbabilityMeasure (κ c w) := fun c w => by
    simp only [hκ]
    split_ifs
    · exact pg_passKernel_prob hχ hA _ _ _ hu _
    · infer_instance
  have hκm : ∀ c, Measurable (κ c) := fun c => by
    have h1 : Measurable fun w : Sample N => ((w.2 c / markProb M, (0 : ℝ)) : ℝ × ℝ) :=
      (((measurable_pi_apply c).comp measurable_snd).div_const _).prodMk measurable_const
    refine Measurable.ite ?_ ((pg_passKernel_measurable χ _ _ τ n u).comp h1)
      (Measure.measurable_dirac.comp h1)
    exact (MeasurableSet.const _).inter
      (measurableSet_lt measurable_const ((measurable_pi_apply c).comp measurable_snd))
  have hη : Measurable fun w => Measure.pi fun c => κ c w := pg_measurable_pi κ hκm
  have hp : ∀ w, IsProbabilityMeasure (Measure.pi fun c => κ c w) := fun w => inferInstance
  have hg : Measurable fun p : Sample N × (Site N → ℝ × ℝ) =>
      ((fun c => p.1.1 c + (p.2 c).2, fun c => markProb M * (p.2 c).1) : Sample N) := by
    refine Measurable.prodMk (measurable_pi_iff.2 fun c => ?_)
      (measurable_pi_iff.2 fun c => ?_)
    · exact ((measurable_pi_apply c).comp (measurable_fst.comp measurable_fst)).add
        (measurable_snd.comp ((measurable_pi_apply c).comp measurable_snd))
    · exact measurable_const.mul
        (measurable_fst.comp ((measurable_pi_apply c).comp measurable_snd))
  exact pg_measurable_map_kernel (fun w => Measure.pi fun c => κ c w) hη hg

end Finite

/-! ### The stage expectation as a mixture over the copies -/

section StageMix

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- The sample along a pass is jointly measurable in the start and the shifts. -/
private theorem pg_state_joint (M τ : ℝ) (n : ℕ) (B : Finset (Site N)) {m : ℕ}
    (e : B × Fin n ≃ Fin m) (A' : Finset (Fin m)) :
    Measurable fun p : Sample N × (Fin m → ℝ) => passGrowth_state M τ n B e p.1 A' p.2 := by
  have hst : ∀ c, Measurable fun p : Sample N × (Fin m → ℝ) =>
      passGrowth_status M τ n B e p.1 A' p.2 c := by
    intro c
    have hw : Measurable fun p : Sample N × (Fin m → ℝ) => p.1.2 c :=
      (measurable_pi_apply c).comp (measurable_snd.comp measurable_fst)
    have h0 : Measurable fun p : Sample N × (Fin m → ℝ) =>
        ((p.1.2 c / markProb M, (0 : ℝ)) : ℝ × ℝ) := (hw.div_const _).prodMk measurable_const
    unfold passGrowth_status
    by_cases hc : c ∈ B
    · simp only [hc, ↓reduceDIte]
      have hcell : Measurable fun q : (Fin n → ℝ) × ℕ => passGrowth_cell τ n q.2
          (Finset.univ.filter fun k => e (⟨c, hc⟩, k) ∈ A') q.1 :=
        measurable_from_prod_countable_left fun k => pg_cell_meas τ n k _
      have hO : Measurable fun t : ℝ => passOpen τ n t := by
        unfold passOpen
        exact Measurable.nat_floor (by fun_prop)
      have hk : Measurable fun p : Sample N × (Fin m → ℝ) =>
          min (passOpen τ n (p.1.2 c / markProb M)) n :=
        (measurable_from_nat (f := fun k : ℕ => min k n)).comp (hO.comp (hw.div_const _))
      have hy : Measurable fun p : Sample N × (Fin m → ℝ) =>
          fun k : Fin n => p.2 (e (⟨c, hc⟩, k)) :=
        measurable_pi_iff.2 fun k => (measurable_pi_apply _).comp measurable_snd
      have hf : Measurable fun p : Sample N × (Fin m → ℝ) =>
          passGrowth_cell τ n (min (passOpen τ n (p.1.2 c / markProb M)) n)
            (Finset.univ.filter fun k => e (⟨c, hc⟩, k) ∈ A') (fun k => p.2 (e (⟨c, hc⟩, k))) := by
        have h := hcell.comp (hy.prodMk hk)
        simp only [Function.comp_def] at h
        exact h
      refine Measurable.ite (p := fun p : Sample N × (Fin m → ℝ) => 0 < p.1.2 c) ?_ hf h0
      exact measurableSet_lt measurable_const hw
    · simp only [hc, ↓reduceDIte]
      exact h0
  unfold passGrowth_state
  refine Measurable.prodMk (measurable_pi_iff.2 fun c => ?_) (measurable_pi_iff.2 fun c => ?_)
  · exact ((measurable_pi_apply c).comp (measurable_fst.comp measurable_fst)).add
      (measurable_snd.comp (hst c))
  · exact measurable_const.mul (measurable_fst.comp (hst c))

omit [NeZero N] in
/-- The mixture along a pass is measurable in the start. -/
private theorem pg_mix_meas {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {M : ℝ} (hM : 0 < M) (τ : ℝ)
    (n : ℕ) (B : Finset (Site N)) {m : ℕ} (e : B × Fin n ≃ Fin m) {H : Sample N → ℝ}
    (hHm : Measurable H) (u : ℝ) :
    Measurable fun w₀ : Sample N =>
      clockMix (fun _ : Fin m => copyLaw χ (shiftCut M) (markProb M) τ n 0)
        (fun A' y => H (passGrowth_state M τ n B e w₀ A' y)) u := by
  have : IsProbabilityMeasure (copyLaw χ (shiftCut M) (markProb M) τ n 0) :=
    pg_shiftLaw_prob hχ (Real.rpow_pos_of_pos hM _) _
  unfold clockMix
  refine Finset.measurable_sum _ fun A' _ => Measurable.const_mul ?_ _
  have h := (hHm.comp (pg_state_joint M τ n B e A')).stronglyMeasurable
  exact h.integral_prod_right'.measurable

omit [NeZero N] in
/-- The mixture along a pass of a function bounded by `K` is bounded by `K` at `u ≥ 0`. -/
private theorem pg_mix_bound {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {M : ℝ} (hM : 0 < M) (τ : ℝ)
    (n : ℕ) (B : Finset (Site N)) {m : ℕ} (e : B × Fin n ≃ Fin m) {H : Sample N → ℝ} {K : ℝ}
    (hHb : ∀ w, |H w| ≤ K) (w₀ : Sample N) {u : ℝ} (hu : 0 ≤ u) :
    |clockMix (fun _ : Fin m => copyLaw χ (shiftCut M) (markProb M) τ n 0)
        (fun A' y => H (passGrowth_state M τ n B e w₀ A' y)) u| ≤ K := by
  have : IsProbabilityMeasure (copyLaw χ (shiftCut M) (markProb M) τ n 0) :=
    pg_shiftLaw_prob hχ (Real.rpow_pos_of_pos hM _) _
  have hsum : ∑ A' : Finset (Fin m), clockWeight m u A' = 1 := by
    have := Fin.sum_pow_mul_eq_add_pow (n := m) (1 - Real.exp (-u)) (Real.exp (-u))
    simpa [clockWeight] using this
  unfold clockMix
  calc |∑ A', clockWeight m u A' * ∫ y, H (passGrowth_state M τ n B e w₀ A' y)
        ∂stateLaw (fun _ : Fin m => copyLaw χ (shiftCut M) (markProb M) τ n 0) A'|
      ≤ ∑ A', |clockWeight m u A' * ∫ y, H (passGrowth_state M τ n B e w₀ A' y)
        ∂stateLaw (fun _ : Fin m => copyLaw χ (shiftCut M) (markProb M) τ n 0) A'| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ A' : Finset (Fin m), clockWeight m u A' * K := Finset.sum_le_sum fun A' _ => by
        rw [abs_mul, abs_of_nonneg (pg_weight_nonneg m hu A')]
        refine mul_le_mul_of_nonneg_left ?_ (pg_weight_nonneg m hu A')
        rw [← Real.norm_eq_abs]
        refine (norm_integral_le_of_norm_le_const (C := K) (ae_of_all _ fun y => ?_)).trans ?_
        · rw [Real.norm_eq_abs]; exact hHb _
        · simp
    _ = K := by rw [← Finset.sum_mul, hsum, one_mul]

/-- Under `S(A ∪ B)`, the pass expectation at `u ≥ 0` is a.e. the mixture along the pass. -/
private theorem pg_mask_ae {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {M : ℝ} (hM : 0 < M)
    (D₁ D₂ Db : ℝ) (cc : CellChoice (cellSide M)) (c₀ : Site N) {τ T : ℝ} (hτ0 : 0 < τ)
    (hτ1 : τ < 1) {n : ℕ} (hn : 1 ≤ n) (hT : 0 ≤ T) (A B : Finset (Site N)) {m : ℕ}
    (e : B × Fin n ≃ Fin m) {H : Sample N → ℝ} (hHm : Measurable H) {K : ℝ}
    (hHb : ∀ w, |H w| ≤ K) {u : ℝ} (hu : 0 ≤ u) :
    ∀ᵐ w₀ ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n (A ∪ B),
      ∫ w, H w ∂passSample χ M τ n u B w₀ =
        clockMix (fun _ : Fin m => copyLaw χ (shiftCut M) (markProb M) τ n 0)
          (fun A' y => H (passGrowth_state M τ n B e w₀ A' y)) u := by
  have hg : ∀ᵐ w ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n (A ∪ B), (∀ x, 0 ≤ w.2 x) ∧
      (∀ c, 0 < w.2 c → ∃ a : ℕ, a ≤ n ∧
        w.2 c = markProb M * (τ + (1 - τ) / n * ((n : ℝ) - a))) ∧
      IsUnit (scatArg (torusHam N w.1) (w.2 + 0) 0 0).det :=
    stage_good hχ hM D₁ D₂ Db cc c₀ hτ0 hτ1 hn hT (A ∪ B) ∅ le_rfl 0 0
  filter_upwards [hg] with w₀ hw₀
  exact pg_pass_integral hχ hM hτ1 hn B e w₀ (fun c _ hc => hw₀.2.1 c hc) hu hHm hHb

/-- The stage expectation at `u ≥ 0` is the `S(A ∪ B)`-expectation of the mixture along the
pass (Lemma 28 with the pass from each start). -/
private theorem pg_stage_value {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {M : ℝ} (hM : 0 < M)
    (hP : candPeriod M ∣ N) (D₁ D₂ Db : ℝ) (cc : CellChoice (cellSide M)) (c₀ : Site N)
    {τ T : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) {n : ℕ} (hn : 1 ≤ n) (hT : 0 ≤ T)
    (A B : Finset (Site N)) (hAB : Disjoint A B) {m : ℕ} (e : B × Fin n ≃ Fin m)
    {H : Sample N → ℝ} (hHm : Measurable H) {K : ℝ} (hHb : ∀ w, |H w| ≤ K) {u : ℝ}
    (hu : 0 ≤ u) :
    ∫ w, H w ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B u =
      ∫ w₀, clockMix (fun _ : Fin m => copyLaw χ (shiftCut M) (markProb M) τ n 0)
          (fun A' y => H (passGrowth_state M τ n B e w₀ A' y)) u
        ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n (A ∪ B) := by
  have hmask := pg_maskLaw_finite hχ hM D₁ D₂ Db cc c₀ hτ0 hτ1 hn hT (A ∪ B)
  have hstage := pg_stageLaw_finite hχ hM D₁ D₂ Db cc c₀ hτ0 hτ1 hn hT A B hu
  have hpl := (passes_law hχ hM hP D₁ D₂ Db cc c₀ hτ0 hτ1 hn hT A B hAB hu).1
  have hint : Integrable H ((maskLaw χ M D₁ D₂ Db cc N c₀ τ T n (A ∪ B)).bind
      (passSample χ M τ n u B)) := by
    rw [hpl]
    exact Integrable.of_bound hHm.aestronglyMeasurable K
      (ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact hHb w)
  rw [← hpl, pg_integral_bind _ _ (pg_passSample_meas hχ hM τ n hu B) ENNReal.one_ne_top
    (fun w => (pg_passSample_prob hχ hM τ n hu B w).measure_univ.le) hint]
  exact integral_congr_ae (pg_mask_ae hχ hM D₁ D₂ Db cc c₀ hτ0 hτ1 hn hT A B e hHm hHb hu)

/-- The weights `w_{A'}(u)` are differentiable in `u`. -/
private theorem pg_weight_hasDeriv (m : ℕ) (A' : Finset (Fin m)) (u : ℝ) :
    HasDerivAt (fun u => clockWeight m u A') (deriv (fun u => clockWeight m u A') u) u := by
  have : DifferentiableAt ℝ (fun u => clockWeight m u A') u := by
    unfold clockWeight
    fun_prop
  exact this.hasDerivAt

/-- Exchanging an integral with a finite combination. -/
private theorem pg_int_sum {α : Type*} [MeasurableSpace α] {μ : Measure α} {m : ℕ}
    (a : Finset (Fin m) → ℝ) (g : α → ℝ) (c : Finset (Fin m) → α → ℝ)
    (hi : ∀ A', Integrable (fun w => g w * c A' w) μ) :
    ∫ w, g w * ∑ A', a A' * c A' w ∂μ = ∑ A', a A' * ∫ w, g w * c A' w ∂μ := by
  have : (fun w => g w * ∑ A', a A' * c A' w) = fun w => ∑ A', a A' * (g w * c A' w) := by
    funext w
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun A' _ => by ring
  rw [this, integral_finsetSum _ fun A' _ => (hi A').const_mul _]
  exact Finset.sum_congr rfl fun A' _ => integral_const_mul _ _

omit [NeZero N] in
/-- The derivative of the mixture along a pass from one start is the mixture of the generator
of the pass (§46.1.5). -/
private theorem pg_mix_gen {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {M : ℝ} (hM : 0 < M) {τ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) {n : ℕ} (hn : 1 ≤ n) (B : Finset (Site N)) {m : ℕ}
    (e : B × Fin n ≃ Fin m) {F : Sample N → ℝ} (hFm : Measurable F) {K : ℝ}
    (hFb : ∀ w, |F w| ≤ K) (w₀ : Sample N) (u : ℝ) :
    ∑ A', deriv (fun u => clockWeight m u A') u *
        ∫ y, F (passGrowth_state M τ n B e w₀ A' y)
          ∂stateLaw (fun _ : Fin m => copyLaw χ (shiftCut M) (markProb M) τ n 0) A' =
      clockMix (fun _ : Fin m => copyLaw χ (shiftCut M) (markProb M) τ n 0)
        (fun A' y => passGen χ M τ n B F (passGrowth_state M τ n B e w₀ A' y)) u := by
  have : IsProbabilityMeasure (copyLaw χ (shiftCut M) (markProb M) τ n 0) :=
    pg_shiftLaw_prob hχ (Real.rpow_pos_of_pos hM _) _
  have h1 := hasDerivAt_clockMix (fun _ : Fin m => copyLaw χ (shiftCut M) (markProb M) τ n 0)
    (G := fun A' y => F (passGrowth_state M τ n B e w₀ A' y))
    (fun A' => hFm.comp (pg_state_meas M τ n B e w₀ A')) (fun A' y => hFb _) u
  have h2 : HasDerivAt (clockMix (fun _ : Fin m => copyLaw χ (shiftCut M) (markProb M) τ n 0)
      (fun A' y => F (passGrowth_state M τ n B e w₀ A' y)))
      (∑ A', deriv (fun u => clockWeight m u A') u *
        ∫ y, F (passGrowth_state M τ n B e w₀ A' y)
          ∂stateLaw (fun _ : Fin m => copyLaw χ (shiftCut M) (markProb M) τ n 0) A') u :=
    HasDerivAt.fun_sum fun A' _ => (pg_weight_hasDeriv m A' u).mul_const _
  rw [h2.unique h1]
  unfold clockMix
  refine Finset.sum_congr rfl fun A' _ => ?_
  congr 1
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  exact pg_gen (Real.exp_pos _) hτ0 hτ1 hn B e w₀ F A' y

/-- The `S(A ∪ B)`-expectation of `g` times the mixture along the pass has at every `u` the
derivative the same expectation of the mixture of the generator (§46.1.5). -/
private theorem pg_mask_deriv {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {M : ℝ} (hM : 0 < M)
    (D₁ D₂ Db : ℝ) (cc : CellChoice (cellSide M)) (c₀ : Site N) {τ T : ℝ} (hτ0 : 0 < τ)
    (hτ1 : τ < 1) {n : ℕ} (hn : 1 ≤ n) (hT : 0 ≤ T) (A B : Finset (Site N)) {m : ℕ}
    (e : B × Fin n ≃ Fin m) {F : Sample N → ℝ} (hFm : Measurable F) {K : ℝ}
    (hFb : ∀ w, |F w| ≤ K) {g : Sample N → ℝ} (hgm : Measurable g) (hgb : ∀ w, |g w| ≤ 1)
    (u : ℝ) :
    HasDerivAt (fun u => ∫ w₀, g w₀ *
        clockMix (fun _ : Fin m => copyLaw χ (shiftCut M) (markProb M) τ n 0)
          (fun A' y => F (passGrowth_state M τ n B e w₀ A' y)) u
        ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n (A ∪ B))
      (∫ w₀, g w₀ * clockMix (fun _ : Fin m => copyLaw χ (shiftCut M) (markProb M) τ n 0)
          (fun A' y => passGen χ M τ n B F (passGrowth_state M τ n B e w₀ A' y)) u
        ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n (A ∪ B)) u := by
  have hmask := pg_maskLaw_finite hχ hM D₁ D₂ Db cc c₀ hτ0 hτ1 hn hT (A ∪ B)
  have : IsProbabilityMeasure (copyLaw χ (shiftCut M) (markProb M) τ n 0) :=
    pg_shiftLaw_prob hχ (Real.rpow_pos_of_pos hM _) _
  set c : Finset (Fin m) → Sample N → ℝ := fun A' w₀ => ∫ y, F (passGrowth_state M τ n B e w₀ A' y)
    ∂stateLaw (fun _ : Fin m => copyLaw χ (shiftCut M) (markProb M) τ n 0) A' with hc
  have hcm : ∀ A', Measurable (c A') := fun A' =>
    ((hFm.comp (pg_state_joint M τ n B e A')).stronglyMeasurable.integral_prod_right').measurable
  have hcb : ∀ A' w₀, |c A' w₀| ≤ K := fun A' w₀ => by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := K) (ae_of_all _ fun y => ?_)).trans ?_
    · rw [Real.norm_eq_abs]; exact hFb _
    · simp
  have hi : ∀ A', Integrable (fun w₀ => g w₀ * c A' w₀)
      (maskLaw χ M D₁ D₂ Db cc N c₀ τ T n (A ∪ B)) := fun A' =>
    Integrable.of_bound (hgm.mul (hcm A')).aestronglyMeasurable K (ae_of_all _ fun w₀ => by
      rw [Real.norm_eq_abs, abs_mul]
      have hK : 0 ≤ K := (abs_nonneg _).trans (hcb A' w₀)
      nlinarith [hgb w₀, hcb A' w₀, abs_nonneg (g w₀), abs_nonneg (c A' w₀)])
  have hfun : (fun u => ∫ w₀, g w₀ *
      clockMix (fun _ : Fin m => copyLaw χ (shiftCut M) (markProb M) τ n 0)
        (fun A' y => F (passGrowth_state M τ n B e w₀ A' y)) u
      ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n (A ∪ B)) = fun u => ∑ A', clockWeight m u A' *
        ∫ w₀, g w₀ * c A' w₀ ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n (A ∪ B) :=
    funext fun u => pg_int_sum (fun A' => clockWeight m u A') g c hi
  rw [hfun]
  have hd := HasDerivAt.fun_sum (u := Finset.univ) (x := u) fun A' _ =>
    (pg_weight_hasDeriv m A' u).mul_const
      (∫ w₀, g w₀ * c A' w₀ ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n (A ∪ B))
  convert hd using 1
  rw [← pg_int_sum (fun A' => deriv (fun u => clockWeight m u A') u) g c hi]
  refine integral_congr_ae (ae_of_all _ fun w₀ => ?_)
  simp only [hc]
  rw [pg_mix_gen hχ hM hτ0 hτ1 hn B e hFm hFb w₀ u]

end StageMix

/-! ### The start of a pass and selections fixed by the copy closures -/

section Start

variable {N : ℕ}

/-- With no copy closed, the sample along a pass from a start on the grid is the start. -/
private theorem pg_state_empty {M τ : ℝ} (hσ : 0 < markProb M) (hτ1 : τ < 1) {n : ℕ}
    (hn : 1 ≤ n) (B : Finset (Site N)) {m : ℕ} (e : B × Fin n ≃ Fin m) (w₀ : Sample N)
    (hw₀ : ∀ c ∈ B, 0 < w₀.2 c → ∃ a : ℕ, a ≤ n ∧
      w₀.2 c = markProb M * (τ + (1 - τ) / n * ((n : ℝ) - a))) (y : Fin m → ℝ) :
    passGrowth_state M τ n B e w₀ ∅ y = w₀ := by
  have hst : ∀ c, passGrowth_status M τ n B e w₀ ∅ y c = (w₀.2 c / markProb M, 0) := by
    intro c
    unfold passGrowth_status
    by_cases hc : c ∈ B
    · simp only [hc, ↓reduceDIte]
      by_cases hpos : 0 < w₀.2 c
      · obtain ⟨a, ha, hwa⟩ := hw₀ c hc hpos
        have ht : w₀.2 c / markProb M = τ + (1 - τ) / n * ((n : ℝ) - a) := by
          rw [hwa, mul_div_cancel_left₀ _ hσ.ne']
        have hk : min (passOpen τ n (w₀.2 c / markProb M)) n = n - a := by
          rw [ht, pg_passOpen_grid hτ1 hn ha]
          exact min_eq_left (Nat.sub_le n a)
        rw [ite_eq_left hpos, hk]
        unfold passGrowth_cell
        refine Prod.ext ?_ ?_
        · have hf : (Finset.univ.filter fun j : Fin n => j.val < n - a ∧
              j ∉ (Finset.univ.filter fun k => e (⟨c, hc⟩, k) ∈ (∅ : Finset (Fin m)))) =
              Finset.univ.filter fun j : Fin n => j.val < n - a := by
            ext j
            simp
          simp only
          rw [hf, pg_card_lt (Nat.sub_le n a), ht, Nat.cast_sub ha]
        · simp
      · rw [ite_eq_right hpos]
    · simp only [hc, ↓reduceDIte]
  have hσ' : markProb M ≠ 0 := hσ.ne'
  refine Prod.ext (funext fun c => ?_) (funext fun c => ?_)
  · simp only [passGrowth_state, hst, add_zero]
  · simp only [passGrowth_state, hst]
    field_simp

/-- At length `0` the mixture along a pass from a start on the grid is the value at the start. -/
private theorem pg_mix_zero {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {M : ℝ} (hM : 0 < M) {τ : ℝ}
    (hτ1 : τ < 1) {n : ℕ} (hn : 1 ≤ n) (B : Finset (Site N)) {m : ℕ} (e : B × Fin n ≃ Fin m)
    (H : Sample N → ℝ) (w₀ : Sample N)
    (hw₀ : ∀ c ∈ B, 0 < w₀.2 c → ∃ a : ℕ, a ≤ n ∧
      w₀.2 c = markProb M * (τ + (1 - τ) / n * ((n : ℝ) - a))) :
    clockMix (fun _ : Fin m => copyLaw χ (shiftCut M) (markProb M) τ n 0)
      (fun A' y => H (passGrowth_state M τ n B e w₀ A' y)) 0 = H w₀ := by
  have : IsProbabilityMeasure (copyLaw χ (shiftCut M) (markProb M) τ n 0) :=
    pg_shiftLaw_prob hχ (Real.rpow_pos_of_pos hM _) _
  unfold clockMix
  rw [Finset.sum_eq_single (∅ : Finset (Fin m))]
  · simp only [clockWeight, Finset.card_empty, pow_zero, neg_zero, Real.exp_zero, one_pow,
      Nat.sub_zero, one_mul]
    rw [integral_congr_ae (ae_of_all _ fun y =>
      congrArg H (pg_state_empty (Real.exp_pos _) hτ1 hn B e w₀ hw₀ y))]
    simp
  · intro A' _ hA'
    have hpos : 0 < A'.card := Finset.card_pos.2 (Finset.ne_empty_iff_nonempty.1 hA')
    simp only [clockWeight, neg_zero, Real.exp_zero, sub_self, zero_pow hpos.ne', zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The generator of a pass applied to `g F`, for a selection `g` fixed by the copy closures of
`B`, is `g` times the generator applied to `F`. -/
private theorem pg_passGen_mul (χ : ℝ → ℝ) (M τ : ℝ) (n : ℕ) (B : Finset (Site N))
    (F g : Sample N → ℝ) (hgc : ∀ c ∈ B, ∀ y w, g (copyClose M τ n c y w) = g w)
    (w : Sample N) :
    passGen χ M τ n B (fun w => g w * F w) w = g w * passGen χ M τ n B F w := by
  unfold passGen
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  split_ifs
  · have : (fun y => g (copyClose M τ n c y w) * F (copyClose M τ n c y w) - g w * F w) =
        fun y => g w * (F (copyClose M τ n c y w) - F w) := by
      funext y
      rw [hgc c hc y w]
      ring
    rw [this, integral_const_mul]
    ring
  · rw [mul_zero]

end Start

/-! ### The total shift law -/

section TotalShift

/-- The conditioned total shift of (37.3) is a probability measure for `A_* > 0` and `d_* > 0`:
the sum of the shifts has positive mass on `|d| ≤ d_*`. -/
private theorem pg_totalShift_prob {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {A d : ℝ} (hA : 0 < A)
    (hd : 0 < d) {n : ℕ} (b : Fin n → ℝ≥0) : IsProbabilityMeasure (totalShiftLaw χ A d b) := by
  have := fun k => pg_shiftLaw_prob hχ hA (b k)
  have hmeas : Measurable fun y : Fin n → ℝ => ∑ k, y k :=
    Finset.measurable_sum _ fun k _ => measurable_pi_apply k
  set ν := (Measure.pi fun k => shiftLaw χ A (b k)).map fun y => ∑ k, y k with hν
  have hSm : MeasurableSet {x : ℝ | |x| ≤ d} :=
    measurableSet_le continuous_abs.measurable measurable_const
  set t : ℝ := d / (n + 1) with ht
  have htpos : 0 < t := div_pos hd (by positivity)
  have hnt : (n : ℝ) * t ≤ d := by
    rw [ht, mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < n + 1)]
    nlinarith
  have hbox : Set.univ.pi (fun _ : Fin n => Set.Icc (-t) t) ⊆
      (fun y : Fin n → ℝ => ∑ k, y k) ⁻¹' {x : ℝ | |x| ≤ d} := by
    intro y hy
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc] at hy
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    calc |∑ k, y k| ≤ ∑ k, |y k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin n, t := Finset.sum_le_sum fun k _ => abs_le.2 (hy k)
      _ = n * t := by simp
      _ ≤ d := hnt
  have hpos : ν {x : ℝ | |x| ≤ d} ≠ 0 := by
    rw [hν, Measure.map_apply hmeas hSm]
    refine (lt_of_lt_of_le ?_ (measure_mono hbox)).ne'
    rw [Measure.pi_pi, pos_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.2 fun k _ => (pg_shiftLaw_Icc_pos hχ hA (b k) htpos).ne'
  unfold totalShiftLaw
  exact cond_isProbabilityMeasure_of_finite hpos (measure_ne_top _ _)

end TotalShift

/-! ### Measurability and bounds for the energies of §46.1.5 -/

section Energies

/-- The mean `μ` of a copy closure is measurable in the reflection. -/
private theorem pg_closeMean_meas (ν : Measure ℝ) [SFinite ν] (β : ℝ) :
    Measurable (closeMean ν β) := by
  unfold closeMean
  refine Measurable.ite (measurableSet_eq_fun measurable_norm measurable_const)
    measurable_const ?_
  have : Measurable fun p : ℂ × ℝ => closeGamma p.1 (closePhase β p.2) := by
    unfold closeGamma closePhase
    fun_prop
  exact this.stronglyMeasurable.integral_prod_right'.measurable

/-- The mean update coefficient `μ_o` is jointly measurable in the strength and the
reflection. -/
private theorem pg_aggCopyMean_meas (χ : ℝ → ℝ) (Astar σ τ : ℝ) (n : ℕ) :
    Measurable fun p : ℝ × ℂ => aggCopyMean χ Astar σ τ n p.1 p.2 := by
  have : IsFiniteMeasure (copyLaw χ Astar σ τ n 0) := pg_shiftLaw_finite _ _ _
  unfold aggCopyMean
  exact (pg_closeMean_meas _ _).comp (by fun_prop)

/-- The determinant of a measurably varying matrix is measurable. -/
private theorem pg_meas_det {α n : Type*} [MeasurableSpace α] [Fintype n] [DecidableEq n]
    {A : α → Matrix n n ℂ} (hA : ∀ i j, Measurable fun a => A a i j) :
    Measurable fun a => (A a).det := by
  simp_rw [Matrix.det_apply']
  exact Finset.measurable_sum _ fun σ _ =>
    (Finset.measurable_prod _ fun i _ => hA _ _).const_mul _

/-- The entries of the inverse of a measurably varying matrix are measurable. -/
private theorem pg_meas_inv {α n : Type*} [MeasurableSpace α] [Fintype n] [DecidableEq n]
    {A : α → Matrix n n ℂ} (hA : ∀ i j, Measurable fun a => A a i j) (i j : n) :
    Measurable fun a => (A a)⁻¹ i j := by
  simp_rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, Ring.inverse_eq_inv',
    smul_eq_mul]
  refine (pg_meas_det hA).inv.mul (pg_meas_det fun k l => ?_)
  simp only [Matrix.updateRow_apply]
  by_cases h : k = j
  · simp only [h, ite_true]; exact measurable_const
  · simp only [h, ite_false]; exact hA _ _

/-- The Redheffer step of a measurable matrix has measurable entries. -/
private theorem pg_redheffer_meas {ι α : Type*} [DecidableEq ι] [MeasurableSpace α]
    {S : α → Matrix ι ι ℂ} (hS : ∀ i j, Measurable fun w => S w i j) (a : ι) (z : ℂ)
    (i j : ι) : Measurable fun w => redheffer (S w) a z i j := by
  simp only [redheffer]
  split_ifs
  · exact ((hS a a).sub measurable_const).div (measurable_const.sub (measurable_const.mul (hS a a)))
  · exact (measurable_const.mul (hS a j)).div
      (measurable_const.sub (measurable_const.mul (hS a a)))
  · exact (measurable_const.mul (hS i a)).div
      (measurable_const.sub (measurable_const.mul (hS a a)))
  · exact (hS i j).add (((measurable_const.mul (hS i a)).mul (hS a j)).div
      (measurable_const.sub (measurable_const.mul (hS a a))))

/-- Each row of a unitary matrix has `Σ_m |S_km|² = 1`. -/
private theorem pg_row_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ}
    (hS : S ∈ unitaryGroup ι ℂ) (k : ι) : ∑ m, ‖S k m‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hS) k) k
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h
  have h1 : ∀ m, S k m * star (S k m) = ((‖S k m‖ ^ 2 : ℝ) : ℂ) := fun m => by
    rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  simp only [h1] at h
  exact_mod_cast h

/-- The data energy is nonnegative. -/
private theorem pg_dataEnergy_nonneg {ι : Type*} [Fintype ι] (S : Matrix ι ι ℂ) (x : ι → ℝ) :
    0 ≤ dataEnergy S x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

/-- Under a unitary matrix, data of diameter at most `1` has energy at most the number of
sites. -/
private theorem pg_dataEnergy_le_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (x : ι → ℝ) (hx : ∀ u v, |x u - x v| ≤ 1) :
    dataEnergy S x ≤ Fintype.card ι := by
  unfold dataEnergy
  calc ∑ u, ∑ v, ‖S u v‖ ^ 2 * (x u - x v) ^ 2 ≤ ∑ u : ι, ∑ v, ‖S u v‖ ^ 2 :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => by
          have h1 : (x u - x v) ^ 2 ≤ 1 := by
            rw [sq_le_one_iff_abs_le_one]; exact hx u v
          nlinarith [sq_nonneg ‖S u v‖]
    _ = ∑ _u : ι, (1 : ℝ) := Finset.sum_congr rfl fun u _ => pg_row_sum hS u
    _ = Fintype.card ι := by simp

/-- The indicator of a set has diameter at most `1`. -/
private theorem pg_indicator_diam {ι : Type*} [DecidableEq ι] (R : Finset ι) (u v : ι) :
    |(fun x => if x ∈ R then (1 : ℝ) else 0) u -
      (fun x => if x ∈ R then (1 : ℝ) else 0) v| ≤ 1 := by
  simp only
  split_ifs <;> norm_num

/-- The real integral is at most the integral of the positive part. -/
private theorem pg_ofReal_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {P : α → ℝ} (hPi : Integrable P μ) :
    ENNReal.ofReal (∫ w, P w ∂μ) ≤ ∫⁻ w, ENNReal.ofReal (P w) ∂μ := by
  calc ENNReal.ofReal (∫ w, P w ∂μ) ≤ ENNReal.ofReal (∫ w, max (P w) 0 ∂μ) :=
        ENNReal.ofReal_le_ofReal (integral_mono hPi hPi.pos_part fun w => le_max_left _ _)
    _ = ∫⁻ w, ENNReal.ofReal (max (P w) 0) ∂μ :=
        ofReal_integral_eq_lintegral_ofReal hPi.pos_part (ae_of_all _ fun w => le_max_right _ _)
    _ = ∫⁻ w, ENNReal.ofReal (P w) ∂μ := lintegral_congr fun w => by
        rcases le_total (P w) 0 with h | h
        · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
        · rw [max_eq_left h]

/-- The incident estimate in integrated form: if `P ≤ κ₀ Σ_o t_o` a.e., the summed
`∫⁻ t_o` are at most `ε ∫⁻ D` and `κ₀ D = 4 F` a.e., then `∫ P ≤ 4 ε ∫ F`. -/
private theorem pg_inc_core {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {P F D : α → ℝ} (t : ι → α → ℝ) (s : Finset ι) {κ₀ ε : ℝ} (hκ₀ : 0 ≤ κ₀) (hε : 0 ≤ ε)
    (hPi : Integrable P μ) (hFi : Integrable F μ) (hF0 : ∀ w, 0 ≤ F w)
    (ht0 : ∀ i w, 0 ≤ t i w) (htm : ∀ i, Measurable (t i))
    (hgen : ∀ᵐ w ∂μ, P w ≤ κ₀ * ∑ i ∈ s, t i w)
    (htor : ∑ i ∈ s, ∫⁻ w, ENNReal.ofReal (t i w) ∂μ ≤
      ENNReal.ofReal ε * ∫⁻ w, ENNReal.ofReal (D w) ∂μ)
    (hD : ∀ᵐ w ∂μ, κ₀ * D w = 4 * F w) :
    ∫ w, P w ∂μ ≤ 4 * ε * ∫ w, F w ∂μ := by
  have hFint : 0 ≤ ∫ w, F w ∂μ := integral_nonneg hF0
  have hkey : ENNReal.ofReal (∫ w, P w ∂μ) ≤ ENNReal.ofReal (4 * ε * ∫ w, F w ∂μ) := by
    calc ENNReal.ofReal (∫ w, P w ∂μ) ≤ ∫⁻ w, ENNReal.ofReal (P w) ∂μ :=
          pg_ofReal_integral_le hPi
      _ ≤ ∫⁻ w, ENNReal.ofReal κ₀ * ∑ i ∈ s, ENNReal.ofReal (t i w) ∂μ := by
          refine lintegral_mono_ae (hgen.mono fun w hw => ?_)
          rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => ht0 i w,
            ← ENNReal.ofReal_mul hκ₀]
          exact ENNReal.ofReal_le_ofReal hw
      _ = ENNReal.ofReal κ₀ * ∑ i ∈ s, ∫⁻ w, ENNReal.ofReal (t i w) ∂μ := by
          rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ =>
            (htm i).ennreal_ofReal), lintegral_finsetSum _ fun i _ => (htm i).ennreal_ofReal]
      _ ≤ ENNReal.ofReal κ₀ * (ENNReal.ofReal ε * ∫⁻ w, ENNReal.ofReal (D w) ∂μ) := by
          gcongr
      _ = ENNReal.ofReal ε * ∫⁻ w, ENNReal.ofReal (κ₀ * D w) ∂μ := by
          simp_rw [ENNReal.ofReal_mul hκ₀]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          ring
      _ = ENNReal.ofReal ε * ∫⁻ w, ENNReal.ofReal (4 * F w) ∂μ := by
          rw [lintegral_congr_ae (hD.mono fun w hw => by rw [hw])]
      _ = ENNReal.ofReal (4 * ε * ∫ w, F w ∂μ) := by
          rw [← ofReal_integral_eq_lintegral_ofReal (hFi.const_mul 4)
            (ae_of_all _ fun w => by have := hF0 w; positivity),
            ← ENNReal.ofReal_mul hε, integral_const_mul]
          ring_nf
  rcases le_or_gt (∫ w, P w ∂μ) 0 with h | h
  · exact h.trans (by positivity)
  · exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hkey

/-- The rows of (46.12): if `8 M² e^{-c₁ M^{1/50}}` is small, so is `8 ε s` for `s ≤ M²` and
`ε = e^{-c₁ L^{1/10}}` with `L ≥ M^{1/5}`. -/
private theorem pg_rate_eventually {c₁ δ : ℝ} (hc₁ : 0 < c₁) (hδ : 0 < δ) :
    ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → 1 ≤ M ∧
      8 * M ^ 2 * Real.exp (-(c₁ * M ^ (1 / 50 : ℝ))) ≤ δ := by
  have h1 : Tendsto (fun M : ℝ => c₁ * M ^ (1 / 50 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).const_mul_atTop hc₁
  have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 100).comp h1
  have hpos : 0 < δ * c₁ ^ 100 / 8 := by positivity
  have h3 := (h2.eventually (gt_mem_nhds hpos)).and (eventually_ge_atTop (1 : ℝ))
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 h3
  refine ⟨M₀, fun M hM => ⟨(hM₀ M hM).2, ?_⟩⟩
  have hM1 := (hM₀ M hM).2
  have hlt := (hM₀ M hM).1
  simp only [Function.comp_apply] at hlt
  have hpow : (c₁ * M ^ (1 / 50 : ℝ)) ^ 100 = c₁ ^ 100 * M ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast (M ^ (1 / 50 : ℝ)), ← Real.rpow_mul (by linarith)]
    norm_num
  rw [hpow] at hlt
  have hc : 0 < c₁ ^ 100 := by positivity
  have : c₁ ^ 100 * (8 * M ^ 2 * Real.exp (-(c₁ * M ^ (1 / 50 : ℝ)))) < c₁ ^ 100 * δ := by
    nlinarith
  exact (lt_of_mul_lt_mul_left this hc.le).le

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- The exposed law reads the statuses only at the candidates. -/
private theorem pg_stdExposed_congr (χ : ℝ → ℝ) (M D₁ D₂ Db : ℝ) (cc : CellChoice (cellSide M))
    [NeZero N] (c₀ : Site N) {st st' : Site N → Measure (ℝ × ℝ)}
    (h : ∀ c ∈ candSet N (candPeriod M) c₀, st c = st' c) :
    stdExposed χ M D₁ D₂ Db cc N c₀ st = stdExposed χ M D₁ D₂ Db cc N c₀ st' := by
  unfold stdExposed exposedLaw
  have : (fun c : candSet N (candPeriod M) c₀ => cellStateLaw (stdCellLaw χ M D₁ D₂ Db cc)
      (st c)) = fun c : candSet N (candPeriod M) c₀ =>
        cellStateLaw (stdCellLaw χ M D₁ D₂ Db cc) (st' c) :=
    funext fun c => by rw [h c c.property]
  rw [this]

/-- Under the exposed law every strength off the candidates vanishes. -/
private theorem pg_stdExposed_off (χ : ℝ → ℝ) (M D₁ D₂ Db : ℝ) (cc : CellChoice (cellSide M))
    (c₀ : Site N) (st : Site N → Measure (ℝ × ℝ)) :
    ∀ᵐ w ∂stdExposed χ M D₁ D₂ Db cc N c₀ st, ∀ c, c ∉ candSet N (candPeriod M) c₀ → w.2 c = 0 := by
  have hm : MeasurableSet {w : Sample N | ∀ c, c ∉ candSet N (candPeriod M) c₀ → w.2 c = 0} := by
    have : {w : Sample N | ∀ c, c ∉ candSet N (candPeriod M) c₀ → w.2 c = 0} =
        ⋂ c, {w : Sample N | c ∉ candSet N (candPeriod M) c₀ → w.2 c = 0} := by
      ext w; simp
    rw [this]
    refine MeasurableSet.iInter fun c => ?_
    by_cases hc : c ∈ candSet N (candPeriod M) c₀
    · simp [hc]
    · simp only [hc, not_false_eq_true, true_implies]
      exact measurableSet_eq_fun ((measurable_pi_apply c).comp measurable_snd) measurable_const
  unfold stdExposed exposedLaw
  rw [ae_map_iff (exposedMap_measurable _ _ _ _ _).aemeasurable hm]
  refine ae_of_all _ fun x c hc => ?_
  simp [exposedMap, hc]

end Energies

/-! ### The torus Hamiltonian and the scattering matrix -/

section Scat

variable {N : ℕ} [NeZero N]

/-- The torus Hamiltonian is symmetric. -/
private theorem pg_torusHam_transpose (v : Site N → ℝ) : (torusHam N v)ᵀ = torusHam N v := by
  have hop : ((hopping N).map Complex.re)ᵀ = (hopping N).map Complex.re := by
    ext x y
    have h₁ : ∀ e : Site N, (x = y + e) ↔ (y = x - e) := fun e => by
      constructor <;> rintro rfl <;> abel
    have h₂ : ∀ e : Site N, (x = y - e) ↔ (y = x + e) := fun e => by
      constructor <;> rintro rfl <;> abel
    simp only [Matrix.transpose_apply, Matrix.map_apply, hopping, Matrix.of_apply, h₁, h₂]
    ring_nf
  simp only [torusHam, Matrix.transpose_add, hop, Matrix.diagonal_transpose]

/-- The entries `S_{uv} = δ_{uv} + 2i √a_u G_{uv} √a_v` of the scattering matrix. -/
private theorem pg_scat_apply (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ) (E : ℝ)
    (u v : Site N) :
    scatMatrix H a E 0 u v = (if u = v then 1 else 0) +
      2 * Complex.I * (((Real.sqrt (a u) : ℝ) : ℂ) * (scatArg H a E 0)⁻¹ u v *
        ((Real.sqrt (a v) : ℝ) : ℂ)) := by
  simp only [scatMatrix, scatResolvent_eq, Matrix.add_apply, Matrix.smul_apply,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.one_apply, smul_eq_mul]

/-- The entries of the scattering matrix of a sample with extra strengths `P` are measurable. -/
private theorem pg_scat_meas (E : ℝ) (P : Site N → ℝ) (u v : Site N) :
    Measurable fun w : Sample N => scatMatrix (torusHam N w.1) (w.2 + P) E 0 u v := by
  simp_rw [pg_scat_apply]
  have hA : ∀ k l, Measurable fun w : Sample N => scatArg (torusHam N w.1) (w.2 + P) E 0 k l := by
    intro k l
    simp only [scatArg, torusHam, Matrix.sub_apply, Matrix.map_apply, Matrix.add_apply,
      Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, Pi.add_apply]
    split_ifs <;> fun_prop
  have hG := pg_meas_inv hA u v
  have hsq : ∀ x, Measurable fun w : Sample N => (((Real.sqrt ((w.2 + P) x)) : ℝ) : ℂ) :=
    fun x => Complex.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp (by fun_prop))
  exact measurable_const.add (measurable_const.mul (((hsq u).mul hG).mul (hsq v)))

end Scat

section Stage

variable {N : ℕ} [NeZero N]

/-! ### The pass as a function of its length -/

/-- The stage expectation along a pass (§46.1.5): `u ↦ clockMix(frozenMean F)(T + u)`
equals the stage expectation of `F` at every `u ≥ 0` and has there the derivative the stage
expectation of the generator. -/
theorem stage_deriv {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {M : ℝ} (hM : 0 < M)
    (hP : candPeriod M ∣ N) (D₁ D₂ Db : ℝ) (cc : CellChoice (cellSide M)) (c₀ : Site N)
    {τ T : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) {n : ℕ} (hn : 1 ≤ n) (hT : 0 ≤ T)
    (A B : Finset (Site N)) (hAB : Disjoint A B) {m : ℕ} (e : B × Fin n ≃ Fin m)
    {F : Sample N → ℝ} (hFm : Measurable F) {K : ℝ} (hFb : ∀ w, |F w| ≤ K) :
    ∀ u : ℝ, 0 ≤ u →
      clockMix (fun _ : Fin m => copyLaw χ (shiftCut M) (markProb M) τ n 0)
          (frozenMean χ M D₁ D₂ Db cc c₀ τ T n m A B e F) (T + u) =
        ∫ w, F w ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B u ∧
      HasDerivAt (fun u' => clockMix (fun _ : Fin m => copyLaw χ (shiftCut M) (markProb M) τ n 0)
          (frozenMean χ M D₁ D₂ Db cc c₀ τ T n m A B e F) (T + u'))
        (∫ w, passGen χ M τ n B F w ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B u) u := by
  intro u hu
  have hA : 0 < shiftCut M := Real.rpow_pos_of_pos hM _
  have : IsProbabilityMeasure (copyLaw χ (shiftCut M) (markProb M) τ n 0) :=
    pg_shiftLaw_prob hχ hA _
  obtain ⟨hGm, ⟨Kb, hGb⟩, hval⟩ :=
    stage_clockMix hχ hM D₁ D₂ Db cc c₀ hτ0 hτ1 hn A B hAB e hFm hFb
  refine ⟨(hval u (by linarith)).symm, ?_⟩
  have h1 := (hasDerivAt_clockMix (fun _ : Fin m => copyLaw χ (shiftCut M) (markProb M) τ n 0)
    hGm hGb (T + u)).comp_const_add T u
  have h2 := pg_mask_deriv hχ hM D₁ D₂ Db cc c₀ hτ0 hτ1 hn hT A B e hFm hFb
    (g := fun _ => 1) measurable_const (fun _ => by simp) u
  have heq : ∀ u' ∈ Set.Ici u,
      clockMix (fun _ : Fin m => copyLaw χ (shiftCut M) (markProb M) τ n 0)
        (frozenMean χ M D₁ D₂ Db cc c₀ τ T n m A B e F) (T + u') =
      ∫ w₀, 1 * clockMix (fun _ : Fin m => copyLaw χ (shiftCut M) (markProb M) τ n 0)
          (fun A' y => F (passGrowth_state M τ n B e w₀ A' y)) u'
        ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n (A ∪ B) := by
    intro u' hu'
    have hu'0 : 0 ≤ u' := le_trans hu hu'
    rw [← hval u' (by linarith),
      pg_stage_value hχ hM hP D₁ D₂ Db cc c₀ hτ0 hτ1 hn hT A B hAB e hFm hFb hu'0]
    simp only [one_mul]
  have h3 := (h2.hasDerivWithinAt (s := Set.Ici u)).congr_of_mem heq (Set.mem_Ici.2 le_rfl)
  have hd := (uniqueDiffWithinAt_Ici u).eq_deriv _ h1.hasDerivWithinAt h3
  rw [hd] at h1
  convert h1 using 1
  rw [pg_stage_value hχ hM hP D₁ D₂ Db cc c₀ hτ0 hτ1 hn hT A B hAB e
    (pg_passGen_meas χ M τ n B hFm) (pg_passGen_bound hχ hM τ n B hFb) hu]
  simp only [one_mul]

/-- The Grönwall bound along a pass (§46.1.5): with a selection `g ∈ [0, 1]` fixed
by the copy closures of `B` and the incident estimate `E g 𝓛F ≤ 4ε E g F` on `[0, s]`, the
selected expectation grows at most by `e^{4εs}` from `S(A ∪ B)`. -/
theorem pass_growth {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {M : ℝ} (hM : 0 < M)
    (hP : candPeriod M ∣ N) (D₁ D₂ Db : ℝ) (cc : CellChoice (cellSide M)) (c₀ : Site N)
    {τ T : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) {n : ℕ} (hn : 1 ≤ n) (hT : 0 ≤ T)
    (A B : Finset (Site N)) (hAB : Disjoint A B) {F : Sample N → ℝ} (hFm : Measurable F)
    {K : ℝ} (hFb : ∀ w, |F w| ≤ K) {g : Sample N → ℝ} (hgm : Measurable g)
    (hg0 : ∀ w, 0 ≤ g w) (hg1 : ∀ w, g w ≤ 1)
    (hgc : ∀ c ∈ B, ∀ y w, g (copyClose M τ n c y w) = g w) {ε s : ℝ} (hs : 0 ≤ s)
    (hinc : ∀ u ∈ Set.Icc 0 s,
      ∫ w, g w * passGen χ M τ n B F w ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B u ≤
        4 * ε * ∫ w, g w * F w ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B u) :
    ∫ w, g w * F w ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B s ≤
      Real.exp (4 * ε * s) * ∫ w, g w * F w ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n (A ∪ B) := by
  have hgF : Measurable fun w => g w * F w := hgm.mul hFm
  have hgFb : ∀ w, |g w * F w| ≤ K := fun w => by
    rw [abs_mul, abs_of_nonneg (hg0 w)]
    nlinarith [hg0 w, hg1 w, hFb w, abs_nonneg (F w)]
  have hd := stage_deriv hχ hM hP D₁ D₂ Db cc c₀ hτ0 hτ1 hn hT A B hAB
    (Fintype.equivFin (B × Fin n)) hgF hgFb
  have hle : ∀ u ∈ Set.Icc 0 s,
      ∫ w, passGen χ M τ n B (fun w => g w * F w) w
          ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B u ≤
        4 * ε * clockMix (fun _ : Fin (Fintype.card (B × Fin n)) =>
            copyLaw χ (shiftCut M) (markProb M) τ n 0)
          (frozenMean χ M D₁ D₂ Db cc c₀ τ T n (Fintype.card (B × Fin n)) A B
            (Fintype.equivFin (B × Fin n)) fun w => g w * F w) (T + u) := by
    intro u hu
    rw [(hd u hu.1).1, integral_congr_ae (ae_of_all _ fun w =>
      pg_passGen_mul χ M τ n B F g hgc w)]
    exact hinc u hu
  have h := drift_of_deriv (fun u hu => (hd u hu.1).2) hle s ⟨hs, le_rfl⟩
  beta_reduce at h
  rw [(hd s hs).1, (hd 0 le_rfl).1, pg_stage_zero] at h
  exact h

/-- The start-selected drift along a pass (§46.1.5, an event known at the start):
if the positive part of the generator has stage expectation at most `D` on `[0, s]`, a selection
`ĝ ∈ [0, 1]` of the start raises the selected expectation by at most `sD`. -/
theorem pass_growth_start {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {M : ℝ} (hM : 0 < M)
    (hP : candPeriod M ∣ N) (D₁ D₂ Db : ℝ) (cc : CellChoice (cellSide M)) (c₀ : Site N)
    {τ T : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) {n : ℕ} (hn : 1 ≤ n) (hT : 0 ≤ T)
    (A B : Finset (Site N)) (hAB : Disjoint A B) {F : Sample N → ℝ} (hFm : Measurable F)
    {K : ℝ} (hFb : ∀ w, |F w| ≤ K) {g : Sample N → ℝ} (hgm : Measurable g)
    (hg0 : ∀ w, 0 ≤ g w) (hg1 : ∀ w, g w ≤ 1) {s D : ℝ} (hs : 0 ≤ s)
    (hD : ∀ u ∈ Set.Icc 0 s,
      ∫ w, max 0 (passGen χ M τ n B F w) ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B u ≤ D) :
    ∫ w₀, g w₀ * ∫ w, F w ∂passSample χ M τ n s B w₀
        ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n (A ∪ B) ≤
      ∫ w, g w * F w ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n (A ∪ B) + s * D := by
  have hA : 0 < shiftCut M := Real.rpow_pos_of_pos hM _
  have : IsProbabilityMeasure (copyLaw χ (shiftCut M) (markProb M) τ n 0) :=
    pg_shiftLaw_prob hχ hA _
  have hmask := pg_maskLaw_finite hχ hM D₁ D₂ Db cc c₀ hτ0 hτ1 hn hT (A ∪ B)
  set e := Fintype.equivFin (B × Fin n) with he
  have hgb : ∀ w, |g w| ≤ 1 := fun w => by rw [abs_of_nonneg (hg0 w)]; exact hg1 w
  have hgrid : ∀ᵐ w ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n (A ∪ B), ∀ c, 0 < w.2 c →
      ∃ a : ℕ, a ≤ n ∧ w.2 c = markProb M * (τ + (1 - τ) / n * ((n : ℝ) - a)) :=
    (stage_good hχ hM D₁ D₂ Db cc c₀ hτ0 hτ1 hn hT (A ∪ B) ∅ le_rfl 0 0).mono
      fun w hw => hw.2.1
  set Φ : ℝ → ℝ := fun u => ∫ w₀, g w₀ *
      clockMix (fun _ : Fin (Fintype.card (B × Fin n)) => copyLaw χ (shiftCut M) (markProb M) τ n 0)
        (fun A' y => F (passGrowth_state M τ n B e w₀ A' y)) u
      ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n (A ∪ B) with hΦ
  set Φ' : ℝ → ℝ := fun u => ∫ w₀, g w₀ *
      clockMix (fun _ : Fin (Fintype.card (B × Fin n)) => copyLaw χ (shiftCut M) (markProb M) τ n 0)
        (fun A' y => passGen χ M τ n B F (passGrowth_state M τ n B e w₀ A' y)) u
      ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n (A ∪ B) with hΦ'
  have hder : ∀ u, HasDerivAt Φ (Φ' u) u := fun u =>
    pg_mask_deriv hχ hM D₁ D₂ Db cc c₀ hτ0 hτ1 hn hT A B e hFm hFb hgm hgb u
  have hPb := pg_passGen_bound hχ hM τ n B hFb
  have hPm := pg_passGen_meas χ M τ n B hFm
  have hbd : ∀ u ∈ Set.Icc 0 s, Φ' u ≤ D := by
    intro u hu
    set Q : Sample N → ℝ := fun w => max 0 (passGen χ M τ n B F w) with hQ
    have hQm : Measurable Q := measurable_const.max hPm
    have hQb : ∀ w, |Q w| ≤ B.card * (n * (2 * K)) := fun w => by
      simp only [hQ]
      rw [abs_of_nonneg (le_max_left _ _)]
      exact max_le ((abs_nonneg _).trans (hPb w)) ((le_abs_self _).trans (hPb w))
    refine le_trans ?_ (hD u hu)
    rw [pg_stage_value hχ hM hP D₁ D₂ Db cc c₀ hτ0 hτ1 hn hT A B hAB e hQm hQb hu.1]
    refine integral_mono ?_ ?_ fun w₀ => ?_
    · refine Integrable.of_bound (hgm.mul (pg_mix_meas hχ hM τ n B e hPm u)).aestronglyMeasurable
        (B.card * (n * (2 * K))) (ae_of_all _ fun w₀ => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have h1 := pg_mix_bound hχ hM τ n B e hPb w₀ hu.1
      nlinarith [hgb w₀, abs_nonneg (g w₀), abs_nonneg (clockMix
        (fun _ : Fin (Fintype.card (B × Fin n)) => copyLaw χ (shiftCut M) (markProb M) τ n 0)
        (fun A' y => passGen χ M τ n B F (passGrowth_state M τ n B e w₀ A' y)) u)]
    · exact Integrable.of_bound (pg_mix_meas hχ hM τ n B e hQm u).aestronglyMeasurable
        (B.card * (n * (2 * K))) (ae_of_all _ fun w₀ => by
          rw [Real.norm_eq_abs]; exact pg_mix_bound hχ hM τ n B e hQb w₀ hu.1)
    · have hint : ∀ (H : Sample N → ℝ), Measurable H → (∀ w, |H w| ≤ B.card * (n * (2 * K))) →
          ∀ A', Integrable (fun y => H (passGrowth_state M τ n B e w₀ A' y))
            (stateLaw (fun _ : Fin (Fintype.card (B × Fin n)) =>
              copyLaw χ (shiftCut M) (markProb M) τ n 0) A') := fun H hHm hHb A' =>
        Integrable.of_bound (hHm.comp (pg_state_meas M τ n B e w₀ A')).aestronglyMeasurable _
          (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hHb _)
      have hXY : clockMix (fun _ : Fin (Fintype.card (B × Fin n)) =>
            copyLaw χ (shiftCut M) (markProb M) τ n 0)
          (fun A' y => passGen χ M τ n B F (passGrowth_state M τ n B e w₀ A' y)) u ≤
          clockMix (fun _ : Fin (Fintype.card (B × Fin n)) =>
            copyLaw χ (shiftCut M) (markProb M) τ n 0)
          (fun A' y => Q (passGrowth_state M τ n B e w₀ A' y)) u := by
        unfold clockMix
        refine Finset.sum_le_sum fun A' _ => mul_le_mul_of_nonneg_left ?_
          (pg_weight_nonneg _ hu.1 _)
        exact integral_mono (hint _ hPm hPb A') (hint _ hQm hQb A') fun y => le_max_right _ _
      have hY0 : 0 ≤ clockMix (fun _ : Fin (Fintype.card (B × Fin n)) =>
            copyLaw χ (shiftCut M) (markProb M) τ n 0)
          (fun A' y => Q (passGrowth_state M τ n B e w₀ A' y)) u := by
        unfold clockMix
        exact Finset.sum_nonneg fun A' _ => mul_nonneg (pg_weight_nonneg _ hu.1 _)
          (integral_nonneg fun y => le_max_left _ _)
      rcases le_or_gt 0 (clockMix (fun _ : Fin (Fintype.card (B × Fin n)) =>
            copyLaw χ (shiftCut M) (markProb M) τ n 0)
          (fun A' y => passGen χ M τ n B F (passGrowth_state M τ n B e w₀ A' y)) u) with hX | hX
      · nlinarith [hg1 w₀]
      · nlinarith [hg0 w₀]
  have hd2 : ∀ u, HasDerivAt (fun u => Φ u - D * u) (Φ' u - D) u := fun u => by
    have h2 : HasDerivAt (fun u => D * u) D u := by
      simpa using (hasDerivAt_id u).const_mul D
    exact (hder u).sub h2
  have hanti : AntitoneOn (fun u => Φ u - D * u) (Set.Icc 0 s) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 s)
    · exact fun u _ => (hd2 u).continuousAt.continuousWithinAt
    · exact fun u _ => (hd2 u).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [(hd2 u).deriv]
      have := hbd u (interior_subset hu)
      linarith
  have hfin := hanti ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩ hs
  beta_reduce at hfin
  have hΦs : Φ s = ∫ w₀, g w₀ * ∫ w, F w ∂passSample χ M τ n s B w₀
      ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n (A ∪ B) := by
    refine integral_congr_ae ?_
    filter_upwards [pg_mask_ae hχ hM D₁ D₂ Db cc c₀ hτ0 hτ1 hn hT A B e hFm hFb hs] with w₀ hw
    rw [hw]
  have hΦ0 : Φ 0 = ∫ w, g w * F w ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n (A ∪ B) := by
    refine integral_congr_ae ?_
    filter_upwards [hgrid] with w₀ hw
    rw [pg_mix_zero hχ hM hτ1 hn B e F w₀ (fun c _ hc => hw c hc)]
  rw [← hΦs, ← hΦ0]
  linarith

end Stage

/-! ### The assembled growth bounds -/

/-- The cell law is a probability measure for all large `M` (§37.1, Lemma 24). -/
theorem stdCellLaw_isProb {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (κ C₀ C c D₁ D₂ Db : ℝ)
    (hκ : 0 < κ) (hC₀ : 0 ≤ C₀) (hC : 0 < C) (hc : 0 < c) (hD₁ : C₀ + 5 < D₁)
    (hD₂ : 2 * C₀ + 5 ≤ D₂) (hDb : 4 ≤ Db) :
    ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∀ cc : CellChoice (cellSide M),
      CellAdmissible κ C₀ C c M cc → IsProbabilityMeasure (stdCellLaw χ M D₁ D₂ Db cc) := by
  obtain ⟨M₁, h₁⟩ := density_bounds hχ κ C₀ C c D₁ D₂ Db hκ hC₀ hC hc hD₁ hD₂ hDb 1 one_pos
  obtain ⟨M₂, h₂⟩ := completion_recovers hχ κ C₀ C c D₁ D₂ Db hκ hC₀ hC hc hD₁ hD₂ hDb
  refine ⟨max 1 (max M₁ M₂), fun M hM cc hadm => ?_⟩
  have hM0 : 0 < M := by linarith [le_max_left 1 (max M₁ M₂)]
  obtain ⟨hac, -, -⟩ := h₁ M ((le_max_left _ _).trans ((le_max_right _ _).trans hM)) cc hadm
  have hrec := h₂ M ((le_max_right _ _).trans ((le_max_right _ _).trans hM)) cc hadm
  have hσ0 : 0 ≤ markProb M := (Real.exp_pos _).le
  have hcmf := pg_cellMarked_finite (cellSide M) D₁ D₂ Db cc
  have hs1 : SigmaFinite (cellMarked (cellSide M) D₁ D₂ Db cc) := inferInstance
  have hs2 : SigmaFinite (volume : Measure (CellCoord (cellSide M))) := inferInstance
  have hld : (cellMarked (cellSide M) D₁ D₂ Db cc).HaveLebesgueDecomposition volume :=
    inferInstance
  have hTp : IsProbabilityMeasure (totalShiftLaw χ (shiftCut M) (totalCut M) cc.b) :=
    pg_totalShift_prob hχ (Real.rpow_pos_of_pos hM0 _) (Real.rpow_pos_of_pos hM0 _) cc.b
  have hcm : cellCompleted (cellSide M) χ M D₁ D₂ Db cc Set.univ =
      cellMarked (cellSide M) D₁ D₂ Db cc Set.univ := by
    rw [cellCompleted, Measure.map_apply (density_rootShift_meas _) MeasurableSet.univ,
      Set.preimage_univ, ← Set.univ_prod_univ, Measure.prod_prod,
      measure_univ (μ := totalShiftLaw χ (shiftCut M) (totalCut M) cc.b), mul_one]
  have h1 : volume.withDensity (fun y => ENNReal.ofReal
      (markProb M * markedDens (cellSide M) D₁ D₂ Db cc y)) Set.univ =
      ENNReal.ofReal (markProb M) * cellMarked (cellSide M) D₁ D₂ Db cc Set.univ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    simp only [ENNReal.ofReal_mul hσ0]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    unfold markedDens
    rw [lintegral_congr_ae ((Measure.rnDeriv_lt_top _ _).mono fun y hy =>
      ENNReal.ofReal_toReal hy.ne), Measure.lintegral_rnDeriv hac]
  have hG : volume.withDensity (fun y : CellCoord (cellSide M) =>
      ENNReal.ofReal (gaussDens M y)) Set.univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hv : Real.toNNReal M⁻¹ ≠ 0 := by simpa using inv_pos.2 hM0
    unfold gaussDens
    rw [lintegral_congr fun y => ENNReal.ofReal_prod_of_nonneg fun i _ =>
      gaussianPDFReal_nonneg _ _ _, volume_pi, pg_lintegral_pi_prod (fun _ => volume)
      (fun _ y => ENNReal.ofReal (gaussianPDFReal 0 (Real.toNNReal M⁻¹) y))
      (fun _ => (measurable_gaussianPDFReal 0 _).ennreal_ofReal)]
    exact Finset.prod_eq_one fun i _ => lintegral_gaussianPDF_eq_one 0 hv
  have h2 := congrArg (fun m : Measure (CellCoord (cellSide M)) => m Set.univ) hrec
  simp only [add_apply, smul_apply, smul_eq_mul, hcm, hG] at h2
  refine ⟨?_⟩
  rw [stdCellLaw, cellLaw, add_apply, ← Set.univ_prod_univ, Measure.prod_prod,
    Measure.prod_prod]
  simp only [measure_univ, one_mul]
  rw [h1]
  exact h2

/-- The growth along one pass in the setting of §46 (§46.1.5, (46.12)):
with `ε = e^{-c₁ L_c^{1/10}}` of (38.28), `e^{4εs_*} ≤ 2` and
`8εs_* e^{8εs_*} ≤ η`; and along a pass of length `s ≤ s_*` on `B` after `A`, the clipped data
energy and the clipped block energy of `R` disjoint from `B` of the probed matrix after the port
transform grow at most by `e^{4εs}`. -/
theorem pass_growth_eventually {χ : ℝ → ℝ} {κ C₀ C c D₁ Db C₀' C₁' : ℝ} {L₁ : ℕ}
    (hK : CompConsts χ κ C₀ C c D₁ Db C₀' C₁' L₁) :
    ∃ D₂₀ c₁ : ℝ, 0 < c₁ ∧ ∀ D₂ : ℝ, D₂₀ ≤ D₂ → ∀ CT CN cκ Cκ η : ℝ, 1 ≤ CT →
      100 * (4 + CT) ≤ CN → 0 < cκ → 0 < Cκ → 0 < η → ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M →
      ∀ Y : ℝ, cκ ≤ Y → Y ≤ Cκ * Real.log M →
      ∀ (cc : CellChoice (cellSide M)) (τ T : ℝ) (n N : ℕ) [NeZero N],
      CompSetting κ C₀ C c M Y CT CN τ T cc n N →
      Real.exp (4 * Real.exp (-(c₁ * (cellSide M : ℝ) ^ (1 / 10 : ℝ))) *
          passTime M CT CN (trialMass M / Y)) ≤ 2 ∧
      8 * Real.exp (-(c₁ * (cellSide M : ℝ) ^ (1 / 10 : ℝ))) *
          passTime M CT CN (trialMass M / Y) *
          Real.exp (8 * Real.exp (-(c₁ * (cellSide M : ℝ) ^ (1 / 10 : ℝ))) *
            passTime M CT CN (trialMass M / Y)) ≤ η ∧
      ∀ c₀ i j : Site N, probeFree (cellSide M) (candPeriod M) c₀ i j →
      ∀ A B : Finset (Site N), Disjoint A B → ∀ s : ℝ, 0 ≤ s →
      s ≤ passTime M CT CN (trialMass M / Y) → ∀ z : ℂ, ‖z‖ < 1 →
      (∀ f : Site N → ℝ, (∀ u v, |f u - f v| ≤ 1) →
        ∫ w, min ((N : ℝ) ^ 2) (dataEnergy
            (redheffer (probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w) j z) f)
            ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B s ≤
          Real.exp (4 * Real.exp (-(c₁ * (cellSide M : ℝ) ^ (1 / 10 : ℝ))) * s) *
            ∫ w, min ((N : ℝ) ^ 2) (dataEnergy
              (redheffer (probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w) j z) f)
              ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n (A ∪ B)) ∧
      ∀ R : Finset (Site N), Disjoint R B →
        ∫ w, min ((N : ℝ) ^ 2) (blockEnergy
            (redheffer (probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w) j z) R)
            ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B s ≤
          Real.exp (4 * Real.exp (-(c₁ * (cellSide M : ℝ) ^ (1 / 10 : ℝ))) * s) *
            ∫ w, min ((N : ℝ) ^ 2) (blockEnergy
              (redheffer (probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w) j z) R)
              ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n (A ∪ B) := by
  have hχ : IsShiftCutoff χ := by obtain ⟨h, -⟩ := hK; exact h
  obtain ⟨D₂₀, c₁, hc₁, hTI⟩ := torus_incident hK
  refine ⟨D₂₀, c₁, hc₁, fun D₂ hD₂ CT CN cκ Cκ η hCT hCN hcκ hCκ hη => ?_⟩
  obtain ⟨M₁, hM₁⟩ := hTI D₂ hD₂ CT CN cκ Cκ hCT hCN hcκ hCκ
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.1 (comparison_scales_eventually hcκ hCκ hCT hCN)
  obtain ⟨M₃, hM₃⟩ := pg_rate_eventually hc₁ (show 0 < min (1 / 2 : ℝ) (η / 2) by positivity)
  refine ⟨max M₁ (max M₂ (max M₃ 3)), fun M hM Y hY₁ hY₂ cc τ T n N _ hset => ?_⟩
  have hM1 : M₁ ≤ M := (le_max_left _ _).trans hM
  have hM2 : M₂ ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans hM
  have hM3 : M₃ ≤ M :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hM
  have hM4 : (3 : ℝ) ≤ M :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hM
  have hM0 : 0 < M := by linarith
  have htor := hM₁ M hM1 Y hY₁ hY₂ cc τ T n N hset
  obtain ⟨-, -, -, hsM, -, -, -, -, -⟩ := hM₂ M hM2 Y hY₁ hY₂
  obtain ⟨-, hrate⟩ := hM₃ M hM3
  obtain ⟨-, hn, -, hN, hT, hτ⟩ := hset
  -- the rates
  have hε0 : 0 ≤ Real.exp (-(c₁ * (cellSide M : ℝ) ^ (1 / 10 : ℝ))) := (Real.exp_pos _).le
  have hLM : M ^ (1 / 5 : ℝ) ≤ (cellSide M : ℝ) := Nat.le_ceil _
  have hεM : Real.exp (-(c₁ * (cellSide M : ℝ) ^ (1 / 10 : ℝ))) ≤
      Real.exp (-(c₁ * M ^ (1 / 50 : ℝ))) := by
    rw [Real.exp_le_exp, neg_le_neg_iff]
    refine mul_le_mul_of_nonneg_left ?_ hc₁.le
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hM0.le _) hLM
      (show (0 : ℝ) ≤ 1 / 10 by norm_num)
    rwa [← Real.rpow_mul hM0.le, show (1 / 5 : ℝ) * (1 / 10) = 1 / 50 by norm_num] at h
  have hx : 8 * Real.exp (-(c₁ * (cellSide M : ℝ) ^ (1 / 10 : ℝ))) *
      passTime M CT CN (trialMass M / Y) ≤ min (1 / 2 : ℝ) (η / 2) := by
    calc 8 * Real.exp (-(c₁ * (cellSide M : ℝ) ^ (1 / 10 : ℝ))) *
          passTime M CT CN (trialMass M / Y)
        ≤ 8 * Real.exp (-(c₁ * (cellSide M : ℝ) ^ (1 / 10 : ℝ))) * M ^ 2 :=
          mul_le_mul_of_nonneg_left hsM (by positivity)
      _ ≤ 8 * Real.exp (-(c₁ * M ^ (1 / 50 : ℝ))) * M ^ 2 := by gcongr
      _ = 8 * M ^ 2 * Real.exp (-(c₁ * M ^ (1 / 50 : ℝ))) := by ring
      _ ≤ _ := hrate
  have hm1 := min_le_left (1 / 2 : ℝ) (η / 2)
  have hm2 := min_le_right (1 / 2 : ℝ) (η / 2)
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have he8 : Real.exp (8 * Real.exp (-(c₁ * (cellSide M : ℝ) ^ (1 / 10 : ℝ))) *
      passTime M CT CN (trialMass M / Y)) ≤ 2 := by
    calc _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 (by linarith)
      _ = 2 := Real.exp_log (by norm_num)
  have hrow1 : Real.exp (4 * Real.exp (-(c₁ * (cellSide M : ℝ) ^ (1 / 10 : ℝ))) *
      passTime M CT CN (trialMass M / Y)) ≤ 2 := by
    calc _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 (by linarith)
      _ = 2 := Real.exp_log (by norm_num)
  have hrow2 : 8 * Real.exp (-(c₁ * (cellSide M : ℝ) ^ (1 / 10 : ℝ))) *
      passTime M CT CN (trialMass M / Y) *
      Real.exp (8 * Real.exp (-(c₁ * (cellSide M : ℝ) ^ (1 / 10 : ℝ))) *
        passTime M CT CN (trialMass M / Y)) ≤ η := by
    have hp := Real.exp_pos (8 * Real.exp (-(c₁ * (cellSide M : ℝ) ^ (1 / 10 : ℝ))) *
      passTime M CT CN (trialMass M / Y))
    rcases le_or_gt (8 * Real.exp (-(c₁ * (cellSide M : ℝ) ^ (1 / 10 : ℝ))) *
      passTime M CT CN (trialMass M / Y)) 0 with h | h
    · nlinarith
    · nlinarith
  refine ⟨hrow1, hrow2, fun c₀ i j hpf A B hAB s hs hss z hz => ?_⟩
  -- the setting
  have hY : 0 < Y := lt_of_lt_of_le hcκ hY₁
  have hm : 0 < trialMass M := inv_pos.2 (add_pos (inv_pos.2 hM0) (Real.exp_pos _))
  have hT0 : 0 ≤ T := by rw [hT]; exact mul_nonneg (by linarith) (div_pos hm hY).le
  have hpass : 0 < passTime M CT CN (trialMass M / Y) := by
    have hlog : 0 ≤ Real.log (10 * (refSide M CN (trialMass M / Y) : ℝ) ^ 2) := by
      refine Real.log_nonneg ?_
      rw [← hN]
      have : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
      nlinarith
    have : 0 < CT * (trialMass M / Y) := mul_pos (by linarith) (div_pos hm hY)
    unfold passTime
    positivity
  have hτ0 : 0 < τ := by rw [hτ]; exact Real.exp_pos _
  have hτ1 : τ < 1 := by rw [hτ]; exact Real.exp_lt_one_iff.2 (by linarith)
  have hP : candPeriod M ∣ N := by rw [hN]; exact Dvd.intro _ rfl
  have hγ0 : 0 ≤ (N : ℝ) ^ (-(2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hiO : i ∉ candSet N (candPeriod M) c₀ := fun h => by
    have := (hpf i h).1
    have h0 : torusDist i i = 0 := by simp [torusDist, cyclicDist]
    rw [h0] at this
    omega
  have hjO : j ∉ candSet N (candPeriod M) c₀ := fun h => by
    have := (hpf j h).2
    have h0 : torusDist j j = 0 := by simp [torusDist, cyclicDist]
    rw [h0] at this
    omega
  set B' := B.filter (· ∈ candSet N (candPeriod M) c₀) with hB'
  have hB'O : ∀ c ∈ B', c ∈ candSet N (candPeriod M) c₀ := fun c hc => (Finset.mem_filter.1 hc).2
  have hiB' : i ∉ B' := fun h => hiO (hB'O i h)
  have hjB' : j ∉ B' := fun h => hjO (hB'O j h)
  have hstage : ∀ u, stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B u =
      stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B' u := fun u =>
    pg_stdExposed_congr χ M D₁ D₂ Db cc c₀ fun c hc => by
      have h : c ∈ B ↔ c ∈ B' := by simp [hB', hc]
      unfold stageStatus
      simp only [h]
  have hgenEq : ∀ (u : ℝ) (G : Sample N → ℝ),
      ∀ᵐ w ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B' u,
        passGen χ M τ n B G w = passGen χ M τ n B' G w := fun u G => by
    have hoff : ∀ᵐ w ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B' u,
        ∀ c, c ∉ candSet N (candPeriod M) c₀ → w.2 c = 0 :=
      pg_stdExposed_off χ M D₁ D₂ Db cc c₀ _
    filter_upwards [hoff] with w hw
    unfold passGen
    rw [hB', Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : c ∈ candSet N (candPeriod M) c₀
    · simp only [hc, ↓reduceIte]
    · simp only [hc, ↓reduceIte, hw c hc, lt_self_iff_false]
  have hunit : ∀ u, 0 ≤ u → ∀ᵐ w ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B' u,
      redheffer (probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w) j z ∈
        unitaryGroup (Site N) ℂ := by
    intro u hu
    filter_upwards [stage_good hχ hM0 D₁ D₂ Db cc c₀ hτ0 hτ1 hn hT0 A B' hu cc.E
      (probeVec i j ((N : ℝ) ^ (-(2 : ℝ))))] with w hw
    obtain ⟨hw0, -, hinv⟩ := hw
    have hP0 : ∀ x, 0 ≤ (w.2 + probeVec i j ((N : ℝ) ^ (-(2 : ℝ)))) x := fun x => by
      simp only [Pi.add_apply, probeVec]
      split_ifs <;> linarith [hw0 x]
    exact redheffer_mem_unitaryGroup
      (scatMatrix_mem_unitaryGroup (pg_torusHam_transpose w.1) hP0 cc.E hinv) j hz
  have hcard : (Fintype.card (Site N) : ℝ) = (N : ℝ) ^ 2 := by
    simp [Fintype.card_prod, ZMod.card, sq]
  have hSm : ∀ u v, Measurable fun w : Sample N =>
      redheffer (probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w) j z u v :=
    pg_redheffer_meas (S := fun w : Sample N => probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w)
      (fun u v => pg_scat_meas cc.E _ u v) j z
  have htm0 : ∀ (f : Site N → ℝ) (o : Site N) (w : Sample N),
      0 ≤ max 0 (1 - markProb M * τ / w.2 o) *
        ‖aggCopyMean χ (shiftCut M) (markProb M) τ n (w.2 o)
          (redheffer (probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w) j z o o)‖ *
        rowEnergy (redheffer (probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w) j z) f o := by
    intro f o w
    have h1 : 0 ≤ rowEnergy (redheffer (probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w) j z) f o :=
      Finset.sum_nonneg fun _ _ => by positivity
    have h2 := le_max_left 0 (1 - markProb M * τ / w.2 o)
    positivity
  have htmm : ∀ (f : Site N → ℝ) (o : Site N), Measurable fun w : Sample N =>
      max 0 (1 - markProb M * τ / w.2 o) *
        ‖aggCopyMean χ (shiftCut M) (markProb M) τ n (w.2 o)
          (redheffer (probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w) j z o o)‖ *
        rowEnergy (redheffer (probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w) j z) f o := by
    intro f o
    have h1 : Measurable fun w : Sample N => w.2 o := (measurable_pi_apply o).comp measurable_snd
    have h2 := (pg_aggCopyMean_meas χ (shiftCut M) (markProb M) τ n).comp (h1.prodMk (hSm o o))
    have h3 : Measurable fun w : Sample N =>
        rowEnergy (redheffer (probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w) j z) f o := by
      unfold rowEnergy
      exact Finset.measurable_sum _ fun v _ => (((hSm o v).norm).pow_const 2).mul measurable_const
    exact ((measurable_const.max (measurable_const.sub (measurable_const.div h1))).mul
      h2.norm).mul h3
  have htor' : ∀ u, 0 ≤ u → ∀ f : Site N → ℝ, (∀ a b, |f a - f b| ≤ 1) →
      ∑ o ∈ candSet N (candPeriod M) c₀, ∫⁻ w, ENNReal.ofReal
          (max 0 (1 - markProb M * τ / w.2 o) *
            ‖aggCopyMean χ (shiftCut M) (markProb M) τ n (w.2 o)
              (redheffer (probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w) j z o o)‖ *
            rowEnergy (redheffer (probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w) j z) f o)
          ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B' u ≤
        ENNReal.ofReal (Real.exp (-(c₁ * (cellSide M : ℝ) ^ (1 / 10 : ℝ)))) *
          ∫⁻ w, ENNReal.ofReal (dataEnergy
            (redheffer (probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w) j z) f)
            ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B' u := by
    intro u hu f hf
    refine htor c₀ (stageStatus χ M τ T n A B' u) (fun x => ?_)
      (probeVec i j ((N : ℝ) ^ (-(2 : ℝ)))) (fun x => ?_) (fun x hx o ho => ?_) j z hz
      (fun o ho => (hpf o ho).2) f hf
    · unfold stageStatus
      split_ifs
      · exact Or.inr ⟨T, hT0, rfl⟩
      · exact Or.inr ⟨T + u, by linarith, rfl⟩
      · exact Or.inl rfl
    · unfold probeVec
      split_ifs <;> linarith
    · unfold probeVec at hx
      split_ifs at hx with h
      · rcases h with rfl | rfl
        · exact (hpf o ho).1
        · exact (hpf o ho).2
      · exact absurd rfl hx
  refine ⟨fun f hf => ?_, fun R hRB => ?_⟩
  · -- the data form
    have hFm := (probedPort_measurable cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j z f ∅).1
    have hF0 : ∀ w : Sample N, 0 ≤ min ((N : ℝ) ^ 2)
        (dataEnergy (redheffer (probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w) j z) f) :=
      fun w => le_min (by positivity) (pg_dataEnergy_nonneg _ _)
    have hFb : ∀ w : Sample N, |min ((N : ℝ) ^ 2)
        (dataEnergy (redheffer (probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w) j z) f)| ≤
        (N : ℝ) ^ 2 := fun w => by
      rw [abs_of_nonneg (hF0 w)]
      exact min_le_left _ _
    have h := pass_growth hχ hM0 hP D₁ D₂ Db cc c₀ hτ0 hτ1 hn hT0 A B hAB hFm hFb
      (g := fun _ => 1) measurable_const (fun _ => zero_le_one) (fun _ => le_rfl)
      (fun _ _ _ _ => rfl) (ε := Real.exp (-(c₁ * (cellSide M : ℝ) ^ (1 / 10 : ℝ)))) hs
      (fun u hu => by
        have hfin := pg_stageLaw_finite hχ hM0 D₁ D₂ Db cc c₀ hτ0 hτ1 hn hT0 A B' hu.1
        simp only [one_mul]
        rw [hstage u]
        refine pg_inc_core (κ₀ := 4) (D := fun w => dataEnergy
            (redheffer (probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w) j z) f)
          (fun o w => max 0 (1 - markProb M * τ / w.2 o) *
            ‖aggCopyMean χ (shiftCut M) (markProb M) τ n (w.2 o)
              (redheffer (probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w) j z o o)‖ *
            rowEnergy (redheffer (probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w) j z) f o)
          (candSet N (candPeriod M) c₀) (by norm_num) hε0 ?_ ?_ hF0 (htm0 f) (htmm f) ?_
          (htor' u hu.1 f hf) ?_
        · exact Integrable.of_bound (pg_passGen_meas χ M τ n B hFm).aestronglyMeasurable _
            (ae_of_all _ fun w => by
              rw [Real.norm_eq_abs]; exact pg_passGen_bound hχ hM0 τ n B hFb w)
        · exact Integrable.of_bound hFm.aestronglyMeasurable _
            (ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact hFb w)
        · filter_upwards [hgenEq u _, passGen_energy_le hχ hM0 D₁ D₂ Db cc c₀ hτ0 hτ1 hn hT0 A B'
            hu.1 cc.E ((N : ℝ) ^ (-(2 : ℝ))) hγ0 i j hiB' hjB' hz f] with w h1 h2
          rw [h1]
          refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
          exact Finset.sum_le_sum_of_subset_of_nonneg (fun c hc => hB'O c hc)
            fun o _ _ => htm0 f o w
        · filter_upwards [hunit u hu.1] with w hw
          have hle := pg_dataEnergy_le_card hw f hf
          rw [hcard] at hle
          rw [min_eq_right hle])
    simpa only [one_mul] using h
  · -- the block form
    have hRB' : Disjoint R B' := Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hRB
    have hFm := (probedPort_measurable cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j z (fun _ => 0) R).2
    have hF0 : ∀ w : Sample N, 0 ≤ min ((N : ℝ) ^ 2)
        (blockEnergy (redheffer (probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w) j z) R) :=
      fun w => by
        refine le_min (by positivity) ?_
        unfold blockEnergy
        have := pg_dataEnergy_nonneg
          (redheffer (probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w) j z)
          (fun x => if x ∈ R then (1 : ℝ) else 0)
        positivity
    have hFb : ∀ w : Sample N, |min ((N : ℝ) ^ 2)
        (blockEnergy (redheffer (probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w) j z) R)| ≤
        (N : ℝ) ^ 2 := fun w => by
      rw [abs_of_nonneg (hF0 w)]
      exact min_le_left _ _
    have h := pass_growth hχ hM0 hP D₁ D₂ Db cc c₀ hτ0 hτ1 hn hT0 A B hAB hFm hFb
      (g := fun _ => 1) measurable_const (fun _ => zero_le_one) (fun _ => le_rfl)
      (fun _ _ _ _ => rfl) (ε := Real.exp (-(c₁ * (cellSide M : ℝ) ^ (1 / 10 : ℝ)))) hs
      (fun u hu => by
        have hfin := pg_stageLaw_finite hχ hM0 D₁ D₂ Db cc c₀ hτ0 hτ1 hn hT0 A B' hu.1
        simp only [one_mul]
        rw [hstage u]
        refine pg_inc_core (κ₀ := 2) (D := fun w => dataEnergy
            (redheffer (probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w) j z)
            (fun x => if x ∈ R then 1 else 0))
          (fun o w => max 0 (1 - markProb M * τ / w.2 o) *
            ‖aggCopyMean χ (shiftCut M) (markProb M) τ n (w.2 o)
              (redheffer (probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w) j z o o)‖ *
            rowEnergy (redheffer (probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w) j z)
              (fun x => if x ∈ R then 1 else 0) o)
          (candSet N (candPeriod M) c₀) (by norm_num) hε0 ?_ ?_ hF0 (htm0 _) (htmm _) ?_
          (htor' u hu.1 _ (pg_indicator_diam R)) ?_
        · exact Integrable.of_bound (pg_passGen_meas χ M τ n B hFm).aestronglyMeasurable _
            (ae_of_all _ fun w => by
              rw [Real.norm_eq_abs]; exact pg_passGen_bound hχ hM0 τ n B hFb w)
        · exact Integrable.of_bound hFm.aestronglyMeasurable _
            (ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact hFb w)
        · filter_upwards [hgenEq u _, passGen_block_le hχ hM0 D₁ D₂ Db cc c₀ hτ0 hτ1 hn hT0 A B'
            hu.1 cc.E ((N : ℝ) ^ (-(2 : ℝ))) hγ0 i j hiB' hjB' hz R hRB'] with w h1 h2
          rw [h1]
          refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
          exact Finset.sum_le_sum_of_subset_of_nonneg (fun c hc => hB'O c hc)
            fun o _ _ => htm0 _ o w
        · filter_upwards [hunit u hu.1] with w hw
          have hle := pg_dataEnergy_le_card hw _ (pg_indicator_diam R)
          rw [hcard] at hle
          unfold blockEnergy
          have hn0 := pg_dataEnergy_nonneg
            (redheffer (probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w) j z)
            (fun x => if x ∈ R then (1 : ℝ) else 0)
          rw [min_eq_right (by linarith)]
          ring)
    simpa only [one_mul] using h

/-! ### A weight fixed inside the cells of `B` along a pass -/

section Weight

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- A weight fixed inside the cells of `B` is fixed by every copy closure at `c ∈ B`. -/
theorem cellFixed_copyClose {Lc : ℕ} {B : Finset (Site N)} {g : Sample N → ℝ}
    (hg : CellFixed Lc B g) (M τ : ℝ) (n : ℕ) :
    ∀ c ∈ B, ∀ y w, g (copyClose M τ n c y w) = g w := by
  intro c hc y w
  unfold copyClose
  split_ifs with h
  · refine hg c hc _ _ (fun v hv => ?_) (fun v hv => ?_)
    · have hvc : v ≠ c := by
        rintro rfl
        simp [torusDist, cyclicDist] at hv
      simp [Function.update_of_ne hvc]
    · simp [Function.update_of_ne hv]
  · rfl

end Weight

/-- The selected growth along one pass in the setting of §46, (46.13):
with `ε = e^{-c₁ L_c^{1/10}}`, `e^{4εs_*} ≤ 2` and `8εs_* e^{8εs_*} ≤ η`; and for a
weight `g ∈ [0, 1]` fixed inside the cells of `B` and `F = min(V, A_R(z))` of the probed matrix,
`R` disjoint from `B`: `E g (𝓛F)₊ ≤ 4ε E g F` at every stage of the pass on `B` after `A`, and
`E g F` grows at most by `e^{4εs}` along a pass of length `s ≤ s_*`. -/
theorem pass_growth_weighted {χ : ℝ → ℝ} {κ C₀ C c D₁ Db C₀' C₁' : ℝ} {L₁ : ℕ}
    (hK : CompConsts χ κ C₀ C c D₁ Db C₀' C₁' L₁) :
    ∃ D₂₀ c₁ : ℝ, 0 < c₁ ∧ ∀ D₂ : ℝ, D₂₀ ≤ D₂ → ∀ CT CN cκ Cκ η : ℝ, 1 ≤ CT →
      100 * (4 + CT) ≤ CN → 0 < cκ → 0 < Cκ → 0 < η → ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M →
      ∀ Y : ℝ, cκ ≤ Y → Y ≤ Cκ * Real.log M →
      ∀ (cc : CellChoice (cellSide M)) (τ T : ℝ) (n N : ℕ) [NeZero N],
      CompSetting κ C₀ C c M Y CT CN τ T cc n N →
      Real.exp (4 * Real.exp (-(c₁ * (cellSide M : ℝ) ^ (1 / 10 : ℝ))) *
          passTime M CT CN (trialMass M / Y)) ≤ 2 ∧
      8 * Real.exp (-(c₁ * (cellSide M : ℝ) ^ (1 / 10 : ℝ))) *
          passTime M CT CN (trialMass M / Y) *
          Real.exp (8 * Real.exp (-(c₁ * (cellSide M : ℝ) ^ (1 / 10 : ℝ))) *
            passTime M CT CN (trialMass M / Y)) ≤ η ∧
      ∀ c₀ i j : Site N, probeFree (cellSide M) (candPeriod M) c₀ i j →
      ∀ A B : Finset (Site N), Disjoint A B → ∀ z : ℂ, ‖z‖ < 1 →
      ∀ R : Finset (Site N), Disjoint R B →
      ∀ g : Sample N → ℝ, Measurable g → (∀ w, 0 ≤ g w) → (∀ w, g w ≤ 1) →
      CellFixed (cellSide M) B g →
        (∀ u : ℝ, 0 ≤ u →
          ∫ w, g w * max 0 (passGen χ M τ n B (fun v => min ((N : ℝ) ^ 2) (blockEnergy
              (redheffer (probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j v) j z) R)) w)
              ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B u ≤
            4 * Real.exp (-(c₁ * (cellSide M : ℝ) ^ (1 / 10 : ℝ))) *
              ∫ w, g w * min ((N : ℝ) ^ 2) (blockEnergy
                (redheffer (probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w) j z) R)
                ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B u) ∧
        ∀ s : ℝ, 0 ≤ s → s ≤ passTime M CT CN (trialMass M / Y) →
          ∫ w, g w * min ((N : ℝ) ^ 2) (blockEnergy
              (redheffer (probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w) j z) R)
              ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B s ≤
            Real.exp (4 * Real.exp (-(c₁ * (cellSide M : ℝ) ^ (1 / 10 : ℝ))) * s) *
              ∫ w, g w * min ((N : ℝ) ^ 2) (blockEnergy
                (redheffer (probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w) j z) R)
                ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n (A ∪ B) := by
  have hχ : IsShiftCutoff χ := by obtain ⟨h, -⟩ := hK; exact h
  obtain ⟨D₂₀, c₁, hc₁, hTI⟩ := torus_incident_weighted hK
  refine ⟨D₂₀, c₁, hc₁, fun D₂ hD₂ CT CN cκ Cκ η hCT hCN hcκ hCκ hη => ?_⟩
  obtain ⟨M₁, hM₁⟩ := hTI D₂ hD₂ CT CN cκ Cκ hCT hCN hcκ hCκ
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.1 (comparison_scales_eventually hcκ hCκ hCT hCN)
  obtain ⟨M₃, hM₃⟩ := pg_rate_eventually hc₁ (show 0 < min (1 / 2 : ℝ) (η / 2) by positivity)
  refine ⟨max M₁ (max M₂ (max M₃ 3)), fun M hM Y hY₁ hY₂ cc τ T n N _ hset => ?_⟩
  have hM1 : M₁ ≤ M := (le_max_left _ _).trans hM
  have hM2 : M₂ ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans hM
  have hM3 : M₃ ≤ M :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hM
  have hM4 : (3 : ℝ) ≤ M :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hM
  have hM0 : 0 < M := by linarith
  have htor := hM₁ M hM1 Y hY₁ hY₂ cc τ T n N hset
  obtain ⟨-, -, -, hsM, -, -, -, -, -⟩ := hM₂ M hM2 Y hY₁ hY₂
  obtain ⟨-, hrate⟩ := hM₃ M hM3
  obtain ⟨-, hn, -, hN, hT, hτ⟩ := hset
  -- the rates
  have hε0 : 0 ≤ Real.exp (-(c₁ * (cellSide M : ℝ) ^ (1 / 10 : ℝ))) := (Real.exp_pos _).le
  have hLM : M ^ (1 / 5 : ℝ) ≤ (cellSide M : ℝ) := Nat.le_ceil _
  have hεM : Real.exp (-(c₁ * (cellSide M : ℝ) ^ (1 / 10 : ℝ))) ≤
      Real.exp (-(c₁ * M ^ (1 / 50 : ℝ))) := by
    rw [Real.exp_le_exp, neg_le_neg_iff]
    refine mul_le_mul_of_nonneg_left ?_ hc₁.le
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hM0.le _) hLM
      (show (0 : ℝ) ≤ 1 / 10 by norm_num)
    rwa [← Real.rpow_mul hM0.le, show (1 / 5 : ℝ) * (1 / 10) = 1 / 50 by norm_num] at h
  have hx : 8 * Real.exp (-(c₁ * (cellSide M : ℝ) ^ (1 / 10 : ℝ))) *
      passTime M CT CN (trialMass M / Y) ≤ min (1 / 2 : ℝ) (η / 2) := by
    calc 8 * Real.exp (-(c₁ * (cellSide M : ℝ) ^ (1 / 10 : ℝ))) *
          passTime M CT CN (trialMass M / Y)
        ≤ 8 * Real.exp (-(c₁ * (cellSide M : ℝ) ^ (1 / 10 : ℝ))) * M ^ 2 :=
          mul_le_mul_of_nonneg_left hsM (by positivity)
      _ ≤ 8 * Real.exp (-(c₁ * M ^ (1 / 50 : ℝ))) * M ^ 2 := by gcongr
      _ = 8 * M ^ 2 * Real.exp (-(c₁ * M ^ (1 / 50 : ℝ))) := by ring
      _ ≤ _ := hrate
  have hm1 := min_le_left (1 / 2 : ℝ) (η / 2)
  have hm2 := min_le_right (1 / 2 : ℝ) (η / 2)
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hrow1 : Real.exp (4 * Real.exp (-(c₁ * (cellSide M : ℝ) ^ (1 / 10 : ℝ))) *
      passTime M CT CN (trialMass M / Y)) ≤ 2 := by
    calc _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 (by linarith)
      _ = 2 := Real.exp_log (by norm_num)
  have hrow2 : 8 * Real.exp (-(c₁ * (cellSide M : ℝ) ^ (1 / 10 : ℝ))) *
      passTime M CT CN (trialMass M / Y) *
      Real.exp (8 * Real.exp (-(c₁ * (cellSide M : ℝ) ^ (1 / 10 : ℝ))) *
        passTime M CT CN (trialMass M / Y)) ≤ η := by
    have he8 : Real.exp (8 * Real.exp (-(c₁ * (cellSide M : ℝ) ^ (1 / 10 : ℝ))) *
        passTime M CT CN (trialMass M / Y)) ≤ 2 := by
      calc _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 (by linarith)
        _ = 2 := Real.exp_log (by norm_num)
    have hp := Real.exp_pos (8 * Real.exp (-(c₁ * (cellSide M : ℝ) ^ (1 / 10 : ℝ))) *
      passTime M CT CN (trialMass M / Y))
    rcases le_or_gt (8 * Real.exp (-(c₁ * (cellSide M : ℝ) ^ (1 / 10 : ℝ))) *
      passTime M CT CN (trialMass M / Y)) 0 with h | h
    · nlinarith
    · nlinarith
  refine ⟨hrow1, hrow2, fun c₀ i j hpf A B hAB z hz R hRB g hgm hg0 hg1 hgf => ?_⟩
  -- the setting
  have hY : 0 < Y := lt_of_lt_of_le hcκ hY₁
  have hm : 0 < trialMass M := inv_pos.2 (add_pos (inv_pos.2 hM0) (Real.exp_pos _))
  have hT0 : 0 ≤ T := by rw [hT]; exact mul_nonneg (by linarith) (div_pos hm hY).le
  have hpass : 0 < passTime M CT CN (trialMass M / Y) := by
    have hlog : 0 ≤ Real.log (10 * (refSide M CN (trialMass M / Y) : ℝ) ^ 2) := by
      refine Real.log_nonneg ?_
      rw [← hN]
      have : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
      nlinarith
    have : 0 < CT * (trialMass M / Y) := mul_pos (by linarith) (div_pos hm hY)
    unfold passTime
    positivity
  have hτ0 : 0 < τ := by rw [hτ]; exact Real.exp_pos _
  have hτ1 : τ < 1 := by rw [hτ]; exact Real.exp_lt_one_iff.2 (by linarith)
  have hP : candPeriod M ∣ N := by rw [hN]; exact Dvd.intro _ rfl
  have hγ0 : 0 ≤ (N : ℝ) ^ (-(2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hiO : i ∉ candSet N (candPeriod M) c₀ := fun h => by
    have := (hpf i h).1
    have h0 : torusDist i i = 0 := by simp [torusDist, cyclicDist]
    rw [h0] at this
    omega
  have hjO : j ∉ candSet N (candPeriod M) c₀ := fun h => by
    have := (hpf j h).2
    have h0 : torusDist j j = 0 := by simp [torusDist, cyclicDist]
    rw [h0] at this
    omega
  set B' := B.filter (· ∈ candSet N (candPeriod M) c₀) with hB'
  have hB'O : ∀ c ∈ B', c ∈ candSet N (candPeriod M) c₀ := fun c hc => (Finset.mem_filter.1 hc).2
  have hiB' : i ∉ B' := fun h => hiO (hB'O i h)
  have hjB' : j ∉ B' := fun h => hjO (hB'O j h)
  have hgf' : CellFixed (cellSide M) B' g := fun c hc =>
    hgf c (Finset.mem_of_mem_filter c hc)
  have hstage : ∀ u, stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B u =
      stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B' u := fun u =>
    pg_stdExposed_congr χ M D₁ D₂ Db cc c₀ fun c hc => by
      have h : c ∈ B ↔ c ∈ B' := by simp [hB', hc]
      unfold stageStatus
      simp only [h]
  have hgenEq : ∀ (u : ℝ) (G : Sample N → ℝ),
      ∀ᵐ w ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B' u,
        passGen χ M τ n B G w = passGen χ M τ n B' G w := fun u G => by
    have hoff : ∀ᵐ w ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B' u,
        ∀ c, c ∉ candSet N (candPeriod M) c₀ → w.2 c = 0 :=
      pg_stdExposed_off χ M D₁ D₂ Db cc c₀ _
    filter_upwards [hoff] with w hw
    unfold passGen
    rw [hB', Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : c ∈ candSet N (candPeriod M) c₀
    · simp only [hc, ↓reduceIte]
    · simp only [hc, ↓reduceIte, hw c hc, lt_self_iff_false]
  have hunit : ∀ u, 0 ≤ u → ∀ᵐ w ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B' u,
      redheffer (probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w) j z ∈
        unitaryGroup (Site N) ℂ := by
    intro u hu
    filter_upwards [stage_good hχ hM0 D₁ D₂ Db cc c₀ hτ0 hτ1 hn hT0 A B' hu cc.E
      (probeVec i j ((N : ℝ) ^ (-(2 : ℝ))))] with w hw
    obtain ⟨hw0, -, hinv⟩ := hw
    have hP0 : ∀ x, 0 ≤ (w.2 + probeVec i j ((N : ℝ) ^ (-(2 : ℝ)))) x := fun x => by
      simp only [Pi.add_apply, probeVec]
      split_ifs <;> linarith [hw0 x]
    exact redheffer_mem_unitaryGroup
      (scatMatrix_mem_unitaryGroup (pg_torusHam_transpose w.1) hP0 cc.E hinv) j hz
  have hcard : (Fintype.card (Site N) : ℝ) = (N : ℝ) ^ 2 := by
    simp [Fintype.card_prod, ZMod.card, sq]
  have hSm : ∀ u v, Measurable fun w : Sample N =>
      redheffer (probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w) j z u v :=
    pg_redheffer_meas (S := fun w : Sample N => probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w)
      (fun u v => pg_scat_meas cc.E _ u v) j z
  have htm0 : ∀ (f : Site N → ℝ) (o : Site N) (w : Sample N),
      0 ≤ max 0 (1 - markProb M * τ / w.2 o) *
        ‖aggCopyMean χ (shiftCut M) (markProb M) τ n (w.2 o)
          (redheffer (probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w) j z o o)‖ *
        rowEnergy (redheffer (probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w) j z) f o := by
    intro f o w
    have h1 : 0 ≤ rowEnergy (redheffer (probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w) j z) f o :=
      Finset.sum_nonneg fun _ _ => by positivity
    have h2 := le_max_left 0 (1 - markProb M * τ / w.2 o)
    positivity
  have htmm : ∀ (f : Site N → ℝ) (o : Site N), Measurable fun w : Sample N =>
      max 0 (1 - markProb M * τ / w.2 o) *
        ‖aggCopyMean χ (shiftCut M) (markProb M) τ n (w.2 o)
          (redheffer (probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w) j z o o)‖ *
        rowEnergy (redheffer (probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w) j z) f o := by
    intro f o
    have h1 : Measurable fun w : Sample N => w.2 o := (measurable_pi_apply o).comp measurable_snd
    have h2 := (pg_aggCopyMean_meas χ (shiftCut M) (markProb M) τ n).comp (h1.prodMk (hSm o o))
    have h3 : Measurable fun w : Sample N =>
        rowEnergy (redheffer (probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w) j z) f o := by
      unfold rowEnergy
      exact Finset.measurable_sum _ fun v _ => (((hSm o v).norm).pow_const 2).mul measurable_const
    exact ((measurable_const.max (measurable_const.sub (measurable_const.div h1))).mul
      h2.norm).mul h3
  -- the incident estimate with the weight, at the candidates of `B`
  have htorw : ∀ u, 0 ≤ u → ∀ f : Site N → ℝ, (∀ a b, |f a - f b| ≤ 1) →
      ∑ o ∈ B', ∫⁻ w, ENNReal.ofReal (g w *
          (max 0 (1 - markProb M * τ / w.2 o) *
            ‖aggCopyMean χ (shiftCut M) (markProb M) τ n (w.2 o)
              (redheffer (probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w) j z o o)‖ *
            rowEnergy (redheffer (probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w) j z) f o))
          ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B' u ≤
        ENNReal.ofReal (Real.exp (-(c₁ * (cellSide M : ℝ) ^ (1 / 10 : ℝ)))) *
          ∫⁻ w, ENNReal.ofReal (g w * dataEnergy
            (redheffer (probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w) j z) f)
            ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B' u := by
    intro u hu f hf
    have hst : ∀ x, stageStatus χ M τ T n A B' u x =
        completeStatus χ (shiftCut M) (markProb M) τ n ∨
      ∃ s : ℝ, 0 ≤ s ∧ stageStatus χ M τ T n A B' u x =
        clockStatus χ (shiftCut M) (markProb M) τ n s := fun x => by
      unfold stageStatus
      split_ifs
      · exact Or.inr ⟨T, hT0, rfl⟩
      · exact Or.inr ⟨T + u, by linarith, rfl⟩
      · exact Or.inl rfl
    have hγ : ∀ x, 0 ≤ probeVec i j ((N : ℝ) ^ (-(2 : ℝ))) x := fun x => by
      unfold probeVec
      split_ifs <;> linarith
    have hγd : ∀ x, probeVec i j ((N : ℝ) ^ (-(2 : ℝ))) x ≠ 0 →
        ∀ o ∈ candSet N (candPeriod M) c₀, 10 * cellSide M + 1 < torusDist x o := by
      intro x hx o ho
      unfold probeVec at hx
      split_ifs at hx with h
      · rcases h with rfl | rfl
        · exact (hpf o ho).1
        · exact (hpf o ho).2
      · exact absurd rfl hx
    have h := htor c₀ (stageStatus χ M τ T n A B' u) hst
      (probeVec i j ((N : ℝ) ^ (-(2 : ℝ)))) hγ hγd j z hz (fun o ho => (hpf o ho).2) f hf
      B' g hgm hg0 hgf'
    rwa [Finset.inter_eq_left.2 fun c hc => hB'O c hc] at h
  -- the clipped block energy
  have hFm := (probedPort_measurable cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j z (fun _ => 0) R).2
  have hF0 : ∀ w : Sample N, 0 ≤ min ((N : ℝ) ^ 2)
      (blockEnergy (redheffer (probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w) j z) R) :=
    fun w => by
      refine le_min (by positivity) ?_
      unfold blockEnergy
      have := pg_dataEnergy_nonneg
        (redheffer (probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w) j z)
        (fun x => if x ∈ R then (1 : ℝ) else 0)
      positivity
  have hFb : ∀ w : Sample N, |min ((N : ℝ) ^ 2)
      (blockEnergy (redheffer (probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w) j z) R)| ≤
      (N : ℝ) ^ 2 := fun w => by
    rw [abs_of_nonneg (hF0 w)]
    exact min_le_left _ _
  have hRB' : Disjoint R B' := Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hRB
  have hPm := pg_passGen_meas χ M τ n B hFm
  have hPb := pg_passGen_bound hχ hM0 τ n B hFb
  have hgint : ∀ (μ : Measure (Sample N)) [IsFiniteMeasure μ] {H : Sample N → ℝ} {C : ℝ},
      Measurable H → (∀ w, |H w| ≤ C) → Integrable (fun w => g w * H w) μ := by
    intro μ _ H C hHm hHb
    refine Integrable.of_bound (hgm.mul hHm).aestronglyMeasurable C (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg0 w)]
    nlinarith [hg0 w, hg1 w, hHb w, abs_nonneg (H w)]
  have hmaxb : ∀ w, |max 0 (passGen χ M τ n B (fun v => min ((N : ℝ) ^ 2) (blockEnergy
      (redheffer (probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j v) j z) R)) w)| ≤
      B.card * (n * (2 * (N : ℝ) ^ 2)) := fun w => by
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le ((abs_nonneg _).trans (hPb w)) ((le_abs_self _).trans (hPb w))
  -- the growth of the selected generator, at every stage of the pass
  have hi : ∀ u : ℝ, 0 ≤ u →
      ∫ w, g w * max 0 (passGen χ M τ n B (fun v => min ((N : ℝ) ^ 2) (blockEnergy
          (redheffer (probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j v) j z) R)) w)
          ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B u ≤
        4 * Real.exp (-(c₁ * (cellSide M : ℝ) ^ (1 / 10 : ℝ))) *
          ∫ w, g w * min ((N : ℝ) ^ 2) (blockEnergy
            (redheffer (probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w) j z) R)
            ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B u := by
    intro u hu
    have hfin := pg_stageLaw_finite hχ hM0 D₁ D₂ Db cc c₀ hτ0 hτ1 hn hT0 A B' hu
    rw [hstage u]
    refine pg_inc_core (κ₀ := 2) (D := fun w => g w * dataEnergy
        (redheffer (probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w) j z)
        (fun x => if x ∈ R then 1 else 0))
      (fun o w => g w * (max 0 (1 - markProb M * τ / w.2 o) *
        ‖aggCopyMean χ (shiftCut M) (markProb M) τ n (w.2 o)
          (redheffer (probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w) j z o o)‖ *
        rowEnergy (redheffer (probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w) j z)
          (fun x => if x ∈ R then 1 else 0) o))
      B' (by norm_num) hε0 ?_ ?_ (fun w => mul_nonneg (hg0 w) (hF0 w))
      (fun o w => mul_nonneg (hg0 w) (htm0 _ o w)) (fun o => hgm.mul (htmm _ o)) ?_
      (htorw u hu _ (pg_indicator_diam R)) ?_
    · exact hgint _ (measurable_const.max hPm) hmaxb
    · exact hgint _ hFm hFb
    · filter_upwards [hgenEq u _, passGen_block_le hχ hM0 D₁ D₂ Db cc c₀ hτ0 hτ1 hn hT0 A B'
        hu cc.E ((N : ℝ) ^ (-(2 : ℝ))) hγ0 i j hiB' hjB' hz R hRB'] with w h1 h2
      rw [h1, ← Finset.mul_sum]
      have hS : 0 ≤ ∑ c ∈ B', max 0 (1 - markProb M * τ / w.2 c) *
          ‖aggCopyMean χ (shiftCut M) (markProb M) τ n (w.2 c)
            (redheffer (probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w) j z c c)‖ *
          rowEnergy (redheffer (probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w) j z)
            (fun x => if x ∈ R then 1 else 0) c :=
        Finset.sum_nonneg fun o _ => htm0 _ o w
      have := mul_le_mul_of_nonneg_left (max_le (by positivity) h2) (hg0 w)
      linarith
    · filter_upwards [hunit u hu] with w hw
      have hle := pg_dataEnergy_le_card hw _ (pg_indicator_diam R)
      rw [hcard] at hle
      unfold blockEnergy
      have hn0 := pg_dataEnergy_nonneg
        (redheffer (probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w) j z)
        (fun x => if x ∈ R then (1 : ℝ) else 0)
      rw [min_eq_right (by linarith)]
      ring
  refine ⟨hi, fun s hs _ => ?_⟩
  refine pass_growth hχ hM0 hP D₁ D₂ Db cc c₀ hτ0 hτ1 hn hT0 A B hAB hFm hFb hgm hg0 hg1
    (fun c hc y w => cellFixed_copyClose hgf M τ n c hc y w)
    (ε := Real.exp (-(c₁ * (cellSide M : ℝ) ^ (1 / 10 : ℝ)))) hs fun u hu => ?_
  have hfin := pg_stageLaw_finite hχ hM0 D₁ D₂ Db cc c₀ hτ0 hτ1 hn hT0 A B hu.1
  refine le_trans (integral_mono (hgint _ hPm hPb) (hgint _ (measurable_const.max hPm) hmaxb)
    fun w => ?_) (hi u hu.1)
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) (hg0 w)

end Anderson2D.Comparison
