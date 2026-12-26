module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Independence.Basic

/-!
# The choice of the auxiliary charts

The number of failing candidates in one cell, the fraction of good choices, and the comparison of a
law with an average of its restrictions, §51.2 [sub:screen-2].
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge.Screen

/-- At least `j` of `m` independent events of probability at most `p`. -/
theorem binomial_fail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : ℕ} {A : Fin m → Set Ω} (hA : ∀ i, MeasurableSet (A i))
    (hi : ProbabilityTheory.iIndepSet A μ) {p : ℝ} (hp : 0 ≤ p)
    (h : ∀ i, μ (A i) ≤ ENNReal.ofReal p) {j : ℕ} (hj : 1 ≤ j) :
    μ {ω | ∃ s : Finset (Fin m), s.card = j ∧ ∀ i ∈ s, ω ∈ A i} ≤
      ENNReal.ofReal ((Real.exp 1 * m * p / j) ^ j) := by
  have hsub : {ω | ∃ s : Finset (Fin m), s.card = j ∧ ∀ i ∈ s, ω ∈ A i} =
      ⋃ s ∈ Finset.powersetCard j (Finset.univ : Finset (Fin m)), ⋂ i ∈ s, A i := by
    ext ω
    simp [Finset.mem_powersetCard]
  have hone : ∀ s ∈ Finset.powersetCard j (Finset.univ : Finset (Fin m)),
      μ (⋂ i ∈ s, A i) ≤ ENNReal.ofReal p ^ j := fun s hs => by
    rw [(ProbabilityTheory.iIndepSet_iff_meas_biInter hA).1 hi s]
    refine (Finset.prod_le_prod fun i _ => h i).trans_eq ?_
    rw [Finset.prod_const, (Finset.mem_powersetCard.1 hs).2]
  have hcount : (m.choose j : ℝ) * p ^ j ≤ (Real.exp 1 * m * p / j) ^ j := by
    have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
    have h1 : (m.choose j : ℝ) ≤ (m : ℝ) ^ j / j.factorial := Nat.choose_le_pow_div j m
    have h2 : (j : ℝ) ^ j / j.factorial ≤ Real.exp j :=
      Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg j) j
    have h3 : (1 : ℝ) / j.factorial ≤ Real.exp 1 ^ j / (j : ℝ) ^ j := by
      rw [Real.exp_one_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      exact (div_le_iff₀ (by positivity)).1 h2
    calc (m.choose j : ℝ) * p ^ j ≤ (m : ℝ) ^ j / j.factorial * p ^ j :=
          mul_le_mul_of_nonneg_right h1 (pow_nonneg hp j)
      _ = ((m : ℝ) * p) ^ j * (1 / j.factorial) := by rw [mul_pow]; ring
      _ ≤ ((m : ℝ) * p) ^ j * (Real.exp 1 ^ j / (j : ℝ) ^ j) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (Real.exp 1 * m * p / j) ^ j := by
          rw [div_pow, mul_pow, mul_pow, mul_pow]; ring
  rw [hsub]
  refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hone).trans ?_)
  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_pow hp, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hcount

/-- When in each cell at most the fraction `θ` of the `m` candidates is bad, at least the fraction
`(1 - θ)^n` of the choices is good in all `n` cells. -/
theorem good_fraction {κ : Type*} [Fintype κ] [DecidableEq κ] {m : ℕ} {θ : ℝ} (hθ : 0 ≤ θ)
    (hθ1 : θ ≤ 1) (bad : κ → Finset (Fin m)) (h : ∀ j, ((bad j).card : ℝ) ≤ θ * m) :
    (1 - θ) ^ Fintype.card κ * (m : ℝ) ^ Fintype.card κ ≤
      ((Finset.univ.filter fun s : κ → Fin m => ∀ j, s j ∉ bad j).card : ℝ) := by
  have hfilter : (Finset.univ.filter fun s : κ → Fin m => ∀ j, s j ∉ bad j) =
      Fintype.piFinset fun j => (bad j)ᶜ := by
    ext s
    simp
  rw [hfilter, Fintype.card_piFinset, Nat.cast_prod, ← Finset.card_univ, ← Finset.prod_const,
    ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (sub_nonneg.2 hθ1) (Nat.cast_nonneg m))
    fun j _ => ?_
  have hc : (bad j).card ≤ m := by simpa using (bad j).card_le_univ
  rw [Finset.card_compl, Fintype.card_fin, Nat.cast_sub hc]
  linarith [h j]

/-- The lower comparison, §51.2 [sub:screen-2]: the restriction of `γ` to `G s` is at most `K` times
the law `ν s`, and outside `Ex` at least three quarters of the choices `s` are good. -/
theorem mixture_lower {X ι : Type*} [MeasurableSpace X] [Fintype ι] [Nonempty ι] {γ : Measure X}
    [IsProbabilityMeasure γ] {G : ι → Set X} (hG : ∀ s, MeasurableSet (G s)) {ν : ι → Measure X}
    {K : ℝ} (hK : 0 ≤ K) (hK1 : K ≤ 3 / 2)
    (hν : ∀ s, γ.restrict (G s) ≤ ENNReal.ofReal K • ν s) {Ex : Set X} (hE : MeasurableSet Ex)
    (h : ∀ x ∉ Ex, ∃ S : Finset ι, (∀ s ∈ S, x ∈ G s) ∧ (3 / 4 : ℝ) * Fintype.card ι ≤ S.card)
    {f : X → ℝ≥0∞} (hf : Measurable f) {B : ℝ≥0∞} (hB : ∀ x, f x ≤ B) :
    ∫⁻ x, f x ∂γ ≤ 2 * ((Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ s, ∫⁻ x, f x ∂ν s) + B * γ Ex := by
  set n : ℝ≥0∞ := (Fintype.card ι : ℝ≥0∞) with hn
  have hn0 : n ≠ 0 := by simp [hn]
  have hnt : n ≠ ∞ := by simp [hn]
  set c : ℝ≥0∞ := ENNReal.ofReal (4 / 3) * n⁻¹ with hc
  have hpoint : ∀ x ∈ Exᶜ, f x ≤ c * ∑ s, (G s).indicator f x := fun x hx => by
    obtain ⟨S, hS, hcard⟩ := h x hx
    have h34 : ENNReal.ofReal (3 / 4) * n ≤ (S.card : ℝ≥0∞) := by
      rw [hn, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast S.card,
        ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal hcard
    have hone : c * (ENNReal.ofReal (3 / 4) * n) = 1 := by
      rw [hc, mul_mul_mul_comm, ← ENNReal.ofReal_mul (by norm_num),
        ENNReal.inv_mul_cancel hn0 hnt]
      norm_num
    have hsum : (S.card : ℝ≥0∞) * f x ≤ ∑ s, (G s).indicator f x := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine (Finset.sum_le_sum fun s hs => ?_).trans
        (Finset.sum_le_sum_of_subset (Finset.subset_univ S))
      rw [Set.indicator_of_mem (hS s hs)]
    calc f x = c * (ENNReal.ofReal (3 / 4) * n) * f x := by rw [hone, one_mul]
      _ ≤ c * (S.card * f x) := by rw [mul_assoc]; gcongr
      _ ≤ c * ∑ s, (G s).indicator f x := by gcongr
  have hgood : ∫⁻ x in Exᶜ, f x ∂γ ≤ 2 * (n⁻¹ * ∑ s, ∫⁻ x, f x ∂ν s) := by
    calc ∫⁻ x in Exᶜ, f x ∂γ ≤ ∫⁻ x in Exᶜ, c * ∑ s, (G s).indicator f x ∂γ :=
          setLIntegral_mono' hE.compl hpoint
      _ ≤ ∫⁻ x, c * ∑ s, (G s).indicator f x ∂γ := setLIntegral_le_lintegral _ _
      _ = c * ∑ s, ∫⁻ x, f x ∂γ.restrict (G s) := by
          rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ fun s _ => hf.indicator (hG s)),
            lintegral_finsetSum _ fun s _ => hf.indicator (hG s)]
          simp_rw [lintegral_indicator (hG _)]
      _ ≤ c * ∑ s, ENNReal.ofReal K * ∫⁻ x, f x ∂ν s := by
          gcongr with s
          refine (lintegral_mono' (hν s) le_rfl).trans_eq ?_
          rw [lintegral_smul_measure, smul_eq_mul]
      _ = ENNReal.ofReal (4 / 3) * ENNReal.ofReal K * (n⁻¹ * ∑ s, ∫⁻ x, f x ∂ν s) := by
          rw [← Finset.mul_sum, hc]; ring
      _ ≤ 2 * (n⁻¹ * ∑ s, ∫⁻ x, f x ∂ν s) := by
          gcongr
          rw [← ENNReal.ofReal_mul' hK, ← ENNReal.ofReal_ofNat 2]
          exact ENNReal.ofReal_le_ofReal (by linarith)
  have hbad : ∫⁻ x in Ex, f x ∂γ ≤ B * γ Ex :=
    (setLIntegral_mono measurable_const fun x _ => hB x).trans_eq (setLIntegral_const _ _)
  rw [← lintegral_add_compl f hE, add_comm]
  exact add_le_add hgood hbad

/-- The numbers of §51.2 [sub:screen-2]: `u^{120}` candidates, failure `u^{-200}` for one, a
fraction `u^{-60}` in one cell, and at most `u^{42}` cells. -/
theorem selection_row : ∀ D : ℝ, ∃ u₀ : ℝ, 2 ≤ u₀ ∧ ∀ u : ℝ, u₀ ≤ u → ∀ n : ℕ,
    (n : ℝ) ≤ u ^ (42 : ℝ) → let m := ⌈u ^ (120 : ℝ)⌉₊
    let j := ⌊u ^ (-60 : ℝ) * m⌋₊ + 1
    n * (Real.exp 1 * m * u ^ (-200 : ℝ) / j) ^ j ≤ Real.exp (-(D * u)) ∧
      3 / 4 ≤ (1 - u ^ (-60 : ℝ)) ^ n := by
  intro D
  refine ⟨max 2 (|D| + 42), le_max_left _ _, fun u hu n hn => ?_⟩
  intro m j
  have h2 : (2 : ℝ) ≤ u := (le_max_left _ _).trans hu
  have hD : |D| + 42 ≤ u := (le_max_right _ _).trans hu
  have hu0 : (0 : ℝ) < u := by linarith
  have hu1 : (1 : ℝ) ≤ u := by linarith
  have e42 : u ^ (42 : ℝ) = u ^ 42 := Real.rpow_ofNat u 42
  have e120 : u ^ (120 : ℝ) = u ^ 120 := Real.rpow_ofNat u 120
  have e60 : u ^ (-60 : ℝ) = (u ^ 60)⁻¹ := by
    rw [Real.rpow_neg hu0.le, Real.rpow_ofNat]
  have e200 : u ^ (-200 : ℝ) = (u ^ 200)⁻¹ := by
    rw [Real.rpow_neg hu0.le, Real.rpow_ofNat]
  rw [e42] at hn
  have hpow : ∀ k : ℕ, (2 : ℝ) ^ k ≤ u ^ k := fun k => pow_le_pow_left₀ two_pos.le h2 k
  have h60 : (0 : ℝ) < u ^ 60 := pow_pos hu0 60
  constructor
  · have hm : (u : ℝ) ^ 120 ≤ (m : ℝ) := by rw [← e120]; exact Nat.le_ceil _
    have hj : (u ^ 60)⁻¹ * (m : ℝ) ≤ (j : ℝ) := by
      rw [← e60]
      simpa only [j, Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one _).le
    have hmj : (m : ℝ) ≤ u ^ 60 * j := (inv_mul_le_iff₀ h60).1 hj
    have hj60 : u ^ 60 ≤ (j : ℝ) := by
      refine le_trans ?_ hj
      rw [le_inv_mul_iff₀ h60, ← pow_add]
      exact hm
    have hj0 : (0 : ℝ) < j := h60.trans_le hj60
    have hbase : Real.exp 1 * m * u ^ (-200 : ℝ) / j ≤ Real.exp (-1) := by
      have h140 : Real.exp 1 * Real.exp 1 ≤ u ^ 140 := by
        have hhalf : Real.exp (1 / 2) ≤ 2 :=
          (Real.exp_bound_div_one_sub_of_interval (x := 1 / 2) (by norm_num) (by norm_num)).trans
            (by norm_num)
        have he : Real.exp 1 ≤ 2 ^ 2 := by
          rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add, pow_two]
          exact mul_le_mul hhalf hhalf (Real.exp_pos _).le two_pos.le
        have h4 : (2 : ℝ) ^ 2 * 2 ^ 2 ≤ 2 ^ 140 := by
          rw [← pow_add]; exact pow_le_pow_right₀ one_le_two (by norm_num)
        exact ((mul_le_mul he he (Real.exp_pos 1).le (by positivity)).trans h4).trans (hpow 140)
      have h200 : u ^ 200 = u ^ 140 * u ^ 60 := by rw [← pow_add]
      rw [e200, Real.exp_neg, div_le_iff₀ hj0, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hu0 200),
        inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ (Real.exp_pos 1)]
      calc Real.exp 1 * m * Real.exp 1 = Real.exp 1 * Real.exp 1 * m := by ring
        _ ≤ u ^ 140 * (u ^ 60 * j) := mul_le_mul h140 hmj (Nat.cast_nonneg m) (by positivity)
        _ = j * u ^ 200 := by rw [h200]; ring
    have hb0 : 0 ≤ Real.exp 1 * m * u ^ (-200 : ℝ) / j := by
      rw [e200]; positivity
    have hpowj : (Real.exp 1 * m * u ^ (-200 : ℝ) / j) ^ j ≤ Real.exp (-(u ^ 60)) := by
      refine (pow_le_pow_left₀ hb0 hbase j).trans ?_
      rw [← Real.exp_natCast_mul]
      exact Real.exp_le_exp.2 (by linarith)
    have hlog : Real.log u ≤ u := by
      linarith [Real.log_le_sub_one_of_pos hu0]
    have hsq : (|D| + 42) * u ≤ u ^ 60 := by
      refine le_trans ?_ (pow_le_pow_right₀ hu1 (show 2 ≤ 60 by norm_num))
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right hD hu0.le
    have hDu : D * u ≤ |D| * u := mul_le_mul_of_nonneg_right (le_abs_self D) hu0.le
    have h42 : u ^ 42 = Real.exp (42 * Real.log u) := by
      rw [show (42 : ℝ) * Real.log u = ((42 : ℕ) : ℝ) * Real.log u by norm_num,
        Real.exp_natCast_mul, Real.exp_log hu0]
    calc (n : ℝ) * (Real.exp 1 * m * u ^ (-200 : ℝ) / j) ^ j
        ≤ u ^ 42 * Real.exp (-(u ^ 60)) :=
          mul_le_mul hn hpowj (pow_nonneg hb0 j) (pow_nonneg hu0.le 42)
      _ = Real.exp (42 * Real.log u + -(u ^ 60)) := by rw [h42, ← Real.exp_add]
      _ ≤ Real.exp (-(D * u)) := Real.exp_le_exp.2 (by linarith)
  · rw [e60]
    have hinv1 : (u ^ 60)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hu1)
    have hbern := one_add_mul_le_pow (a := -(u ^ 60)⁻¹) (by linarith) n
    rw [← sub_eq_add_neg] at hbern
    refine le_trans ?_ hbern
    have h18 : (4 : ℝ) ≤ u ^ 18 := by
      have h4 : (4 : ℝ) ≤ 2 ^ 18 := by norm_num
      exact h4.trans (hpow 18)
    have hsmall : (n : ℝ) * (u ^ 60)⁻¹ ≤ 1 / 4 := by
      rw [← div_eq_mul_inv, div_le_iff₀ h60]
      have h4n : 4 * (n : ℝ) ≤ u ^ 18 * u ^ 42 := mul_le_mul h18 hn (Nat.cast_nonneg n)
        (pow_nonneg hu0.le 18)
      rw [← pow_add] at h4n
      norm_num only at h4n
      linarith
    linarith

end AndersonEdge.Screen
