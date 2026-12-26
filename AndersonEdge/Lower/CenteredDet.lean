module

public import Anderson2D.TwoGauss.Extrapolation
public import AndersonEdge.Lower.ChainLaw
public import AndersonEdge.Lower.CenteredBudget
public import AndersonEdge.Lower.EntireLine

/-!
# Lower bounds of the normalized determinants (§40.1)

(40.4) [eq:D15] for one list and for the unbordered determinant, with the uniform law of (39.3)
[eq:D10], `σ ≤ a ≤ 2σ`. The constant `ε₀` is absolute.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator
open Anderson2D.TwoGauss

noncomputable section

namespace AndersonEdge.Lower

/-! ### Elementary bounds -/

/-- `x ≤ e^{log⁺ x}`. -/
private theorem centeredDet_le_exp_posLog (x : ℝ) : x ≤ Real.exp (Real.posLog x) := by
  rcases le_or_gt x 0 with h | h
  · exact h.trans (Real.exp_pos _).le
  · calc x = Real.exp (Real.log x) := (Real.exp_log h).symm
      _ ≤ _ := Real.exp_le_exp.2 (le_max_right _ _)

/-- An entry of a nonnegative diagonal is at most the norm of the diagonal matrix. -/
private theorem centeredDet_le_norm_rdiag {n : ℕ} (w : Fin n → ℝ) (i : Fin n) :
    w i ≤ ‖rdiag w‖ := by
  rw [rdiag, l2_opNorm_diagonal]
  have h := norm_le_pi_norm (fun i => (w i : ℂ)) i
  rw [Complex.norm_real, Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

/-- `‖W^{1/2}‖ ≤ ‖W‖^{1/2}` for a diagonal matrix `W`. -/
private theorem centeredDet_norm_rdiag_sqrt_le {n : ℕ} (w : Fin n → ℝ) :
    ‖rdiag fun i => √(w i)‖ ≤ √‖rdiag w‖ := by
  have h : ‖fun i => ((√(w i) : ℝ) : ℂ)‖ ≤ √‖rdiag w‖ := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (centeredDet_le_norm_rdiag w i)
  rwa [← l2_opNorm_diagonal] at h

/-- The cost per column of the conjugation by `W^{1/2}` in §40.1:
`‖BW^{1/2}‖‖W^{−1/2}‖ ≤ e^{log⁺(‖B‖(‖W‖‖W^{−1}‖)^{1/2})}`. -/
private theorem centeredDet_column_le {n m : ℕ} (B : Matrix (Fin m) (Fin n) ℂ) (w : Fin n → ℝ) :
    ‖B * rdiag (fun i => √(w i))‖ * ‖rdiag (fun i => (√(w i))⁻¹)‖ ≤
      Real.exp (Real.posLog (‖B‖ * √(‖rdiag w‖ * ‖rdiag w⁻¹‖))) := by
  have h1 := centeredDet_norm_rdiag_sqrt_le w
  have h2 := centeredDet_norm_rdiag_sqrt_le w⁻¹
  have e : (fun i => √(w⁻¹ i)) = fun i => (√(w i))⁻¹ :=
    funext fun i => by rw [Pi.inv_apply, Real.sqrt_inv]
  rw [e] at h2
  refine le_trans ?_ (centeredDet_le_exp_posLog _)
  calc ‖B * rdiag (fun i => √(w i))‖ * ‖rdiag (fun i => (√(w i))⁻¹)‖
      ≤ (‖B‖ * √‖rdiag w‖) * √‖rdiag w⁻¹‖ :=
        mul_le_mul ((l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))) h2
          (norm_nonneg _) (by positivity)
    _ = _ := by rw [Real.sqrt_mul (norm_nonneg _), mul_assoc]

/-- `Q ≥ 1`. -/
private theorem centeredDet_one_le_Q {n : ℕ} (σ : ℝ) (w : Fin n → ℝ) (g : ℝ) :
    1 ≤ centeredQ σ w g := by
  unfold centeredQ
  have h1 := Real.posLog_nonneg (x := ‖rdiag w‖ / σ)
  have h2 := Real.posLog_nonneg (x := |g| * ∑ i, w i)
  have h3 : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg _
  linarith

/-- The base of the power in the retained terms is at most `e^{5Q}` (§40.1). -/
private theorem centeredDet_base_le {n : ℕ} (hn : 1 ≤ n) {σ a : ℝ} (g : ℝ) (w : Fin n → ℝ)
    (hσ : 0 < σ) (hσa : σ ≤ a) :
    1 + 16 * (n : ℝ) ^ 4 / a * (∑ i, w i) + |g| * ∑ i, w i ≤
      Real.exp (5 * centeredQ σ w g) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : 0 < a := hσ.trans_le hσa
  set L := Real.log (n : ℝ) with hL
  set p := Real.posLog (‖rdiag w‖ / σ) with hp
  set s := Real.posLog (|g| * ∑ i, w i) with hs
  have hL0 : 0 ≤ L := Real.log_natCast_nonneg _
  have hp0 : 0 ≤ p := Real.posLog_nonneg
  have hs0 : 0 ≤ s := Real.posLog_nonneg
  have hnL : (n : ℝ) = Real.exp L := (Real.exp_log hn0).symm
  have hsum : ∑ i, w i ≤ n * ‖rdiag w‖ := by
    have h := Finset.sum_le_sum fun (i : Fin n) (_ : i ∈ Finset.univ) =>
      centeredDet_le_norm_rdiag w i
    rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have hSa : (∑ i, w i) / a ≤ n * Real.exp p := by
    calc (∑ i, w i) / a ≤ n * ‖rdiag w‖ / σ :=
          div_le_div₀ (by positivity) hsum hσ hσa
      _ = n * (‖rdiag w‖ / σ) := mul_div_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (centeredDet_le_exp_posLog _) hn0.le
  have h1 : 16 * (n : ℝ) ^ 4 / a * (∑ i, w i) ≤ 16 * Real.exp (5 * L + p + s) := by
    calc 16 * (n : ℝ) ^ 4 / a * (∑ i, w i) = 16 * (n : ℝ) ^ 4 * ((∑ i, w i) / a) := by ring
      _ ≤ 16 * (n : ℝ) ^ 4 * (n * Real.exp p) := mul_le_mul_of_nonneg_left hSa (by positivity)
      _ = 16 * (Real.exp L ^ 5 * Real.exp p) := by rw [← hnL]; ring
      _ = 16 * Real.exp (5 * L + p) := by
          rw [← Real.exp_natCast_mul, ← Real.exp_add]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by norm_num)
  have h2 : |g| * ∑ i, w i ≤ Real.exp (5 * L + p + s) :=
    (centeredDet_le_exp_posLog _).trans (Real.exp_le_exp.2 (by linarith))
  have h3 : 1 ≤ Real.exp (5 * L + p + s) := Real.one_le_exp (by positivity)
  have h4 : (18 : ℝ) ≤ Real.exp 5 := by
    have h : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_natCast_mul]; norm_num
    have h' : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [h]
    exact (by norm_num : (18 : ℝ) ≤ 2 ^ 5).trans (pow_le_pow_left₀ (by norm_num) h' 5)
  calc 1 + 16 * (n : ℝ) ^ 4 / a * (∑ i, w i) + |g| * ∑ i, w i
      ≤ 18 * Real.exp (5 * L + p + s) := by linarith
    _ ≤ Real.exp 5 * Real.exp (5 * L + p + s) :=
        mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
    _ ≤ _ := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        unfold centeredQ
        linarith

/-- The retained terms of the Taylor expansion of §40.1: with `N = ⌈10(1 + H + k𝓛)⌉` the factor in
`centered_line_lower` is at most `e^{kR/400 − kR/500}`, if `(H + 1)Q` and `𝓛Q` are small. -/
theorem retained_terms_le : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (R 𝓛 H σ a g : ℝ) (k n : ℕ) (w : Fin n → ℝ),
    1 ≤ R → 1 ≤ k → 1 ≤ n → 0 ≤ H → 0 ≤ 𝓛 → 0 < σ → σ ≤ a → (∀ i, a ≤ w i) →
    (H + 1) * centeredQ σ w g ≤ ε₀ * k * R → (𝓛 + 1) * centeredQ σ w g ≤ ε₀ * R →
    let N := ⌈10 * (1 + H + k * 𝓛)⌉₊
    2 * (N + 1) * (1 + 16 * n ^ 4 / a * (∑ i, w i) + |g| * ∑ i, w i) ^ N * Real.exp (k * 𝓛) ≤
      Real.exp (k * R / 400 - k * R / 500) := by
  refine ⟨1 / 1000000, by norm_num, ?_⟩
  intro R 𝓛 H σ a g k n w hR hk hn hH h𝓛 hσ hσa hw h1 h2 N
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hQ := centeredDet_one_le_Q σ w g
  have hb := centeredDet_base_le hn g w hσ hσa
  set Q := centeredQ σ w g with hQdef
  set M := 1 + H + k * 𝓛 with hM
  have hk𝓛 : 0 ≤ (k : ℝ) * 𝓛 := by positivity
  have hM1 : 1 ≤ M := by linarith
  have hN : (N : ℝ) ≤ 11 * M := by
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 10 * M)).le
    linarith
  have hMQ : M ≤ M * Q := le_mul_of_one_le_right (by linarith) hQ
  have hMQ' : M * Q ≤ 2 / 1000000 * (k * R) := by
    have h3 : k * ((𝓛 + 1) * Q) ≤ k * (1 / 1000000 * R) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : 0 ≤ (k : ℝ) * Q := by positivity
    calc M * Q = (H + 1) * Q + k * ((𝓛 + 1) * Q) - k * Q := by rw [hM]; ring
      _ ≤ 1 / 1000000 * k * R + k * (1 / 1000000 * R) := by linarith
      _ = _ := by ring
  have hNQ : (N : ℝ) * (5 * Q) ≤ 55 * (M * Q) := by
    calc (N : ℝ) * (5 * Q) ≤ 11 * M * (5 * Q) := mul_le_mul_of_nonneg_right hN (by linarith)
      _ = _ := by ring
  have hbase0 : 0 ≤ 1 + 16 * (n : ℝ) ^ 4 / a * (∑ i, w i) + |g| * ∑ i, w i := by
    have ha : 0 < a := hσ.trans_le hσa
    have : 0 ≤ ∑ i, w i := Finset.sum_nonneg fun i _ => ha.le.trans (hw i)
    positivity
  have hpow : (1 + 16 * (n : ℝ) ^ 4 / a * (∑ i, w i) + |g| * ∑ i, w i) ^ N ≤
      Real.exp (N * (5 * Q)) := by
    rw [Real.exp_natCast_mul]
    exact pow_le_pow_left₀ hbase0 hb N
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hN1 : 2 * ((N : ℝ) + 1) ≤ Real.exp (1 + N) := by
    rw [Real.exp_add]
    exact mul_le_mul h2e (Real.add_one_le_exp _) (by positivity) (Real.exp_pos _).le
  calc 2 * ((N : ℝ) + 1) * (1 + 16 * (n : ℝ) ^ 4 / a * (∑ i, w i) + |g| * ∑ i, w i) ^ N *
        Real.exp (k * 𝓛)
      ≤ Real.exp (1 + N) * Real.exp (N * (5 * Q)) * Real.exp (k * 𝓛) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hN1 hpow (pow_nonneg hbase0 N) (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = Real.exp (1 + N + N * (5 * Q) + k * 𝓛) := by rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ _ := by
        refine Real.exp_le_exp.2 ?_
        have h0 : 0 ≤ (k : ℝ) * R := by positivity
        linarith


/-! ### Derivatives of a shifted polynomial -/

/-- The coefficients of a multiaffine polynomial are determined by its values. -/
private theorem centeredDet_coeff_unique {n : ℕ} {a b : Finset (Fin n) → ℂ}
    (h : ∀ z, multiaffine a z = multiaffine b z) : a = b := by
  funext S
  induction S using Finset.strongInduction with
  | H S ih =>
    have hv : ∀ c : Finset (Fin n) → ℂ, multiaffine c (fun i => if i ∈ S then 1 else 0) =
        c S + ∑ T ∈ S.ssubsets, c T := by
      intro c
      have h1 : ∀ T : Finset (Fin n), c T * ∏ i ∈ T, (if i ∈ S then (1 : ℂ) else 0) =
          if T ⊆ S then c T else 0 := by
        intro T
        by_cases hT : T ⊆ S
        · rw [ite_eq_left hT, Finset.prod_congr rfl fun i hi => ite_eq_left (hT hi),
            Finset.prod_const_one, mul_one]
        · obtain ⟨i, hi, hiS⟩ := Finset.not_subset.1 hT
          rw [ite_eq_right hT, Finset.prod_eq_zero hi (ite_eq_right hiS), mul_zero]
      have h2 : (Finset.univ.filter fun T : Finset (Fin n) => T ⊆ S) = S.powerset := by
        ext T
        simp
      rw [multiaffine, Finset.sum_congr rfl fun T _ => h1 T, ← Finset.sum_filter, h2,
        ← Finset.insert_erase (Finset.mem_powerset_self S),
        Finset.sum_insert (Finset.notMem_erase _ _)]
      rfl
    have h3 := h fun i => if i ∈ S then 1 else 0
    rw [hv, hv, Finset.sum_congr rfl fun T hT => ih T (Finset.mem_ssubsets.1 hT)] at h3
    exact add_right_cancel h3

/-- The derivatives of `x ↦ F(d + x)` at `x` are the derivatives of `F` at `d + x` (§40.1). -/
private theorem centeredDet_partialS_shift {n : ℕ} (a : Finset (Fin n) → ℂ) (d x : Fin n → ℂ)
    (S : Finset (Fin n)) :
    partialS (fun T => partialS a T d) S x = partialS a S (d + x) := by
  have h : (fun S => partialS (fun T => partialS a T d) S x) = fun S => partialS a S (d + x) :=
    centeredDet_coeff_unique fun y => by
      rw [multiaffine_shift, multiaffine_shift, multiaffine_shift, add_assoc]
  exact congrFun h S

/-! ### The law of one list -/

/-- Under the uniform law of (39.3) [eq:D10] every coordinate is at most `a` in modulus. -/
private theorem centeredDet_ae_le {n : ℕ} {a : ℝ} (ha : 0 < a) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n => intervalLaw a), ∀ i, |x i| ≤ a := by
  have := (halfMoment_interval ha).1
  refine ae_all_iff.2 fun i => ?_
  have h1 : ∀ᵐ t ∂(intervalLaw a), |t| ≤ a := by
    unfold intervalLaw
    refine Measure.ae_smul_measure ?_ _
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact abs_le.2 ht
  exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => intervalLaw a) i).ae h1

/-- §40.1 for one multiaffine polynomial `F`: from the bound `e^{M₀}` of the normalized polynomial
on the polydisk `|v_i| ≤ 4w_i`, the value at zero and a bound of the retained terms, the lower
bound `β` holds at `d + x` outside probability `1/t`. -/
private theorem centeredDet_event {n : ℕ} (c : Finset (Fin n) → ℂ) (d w : Fin n → ℝ)
    (a g M₀ a₀ t β : ℝ) (N : ℕ) (ha : 0 < a) (hdw : ∀ i, |d i| + a ≤ w i) (ht : 1 ≤ t)
    (hdisk : ∀ v : Fin n → ℂ, (∀ i, ‖v i‖ ≤ 4 * w i) →
      Real.exp (-(g * ∑ i, (v i).re)) * ‖multiaffine c v‖ ≤ Real.exp M₀)
    (h₀ : 2 * Real.exp M₀ * (2 : ℝ)⁻¹ ^ N ≤ a₀) (h₁ : a₀ ≤ ‖multiaffine c 0‖)
    (hret : 2 * t ^ 2 * (N + 1) *
      (1 + 16 * (n : ℝ) ^ 4 / a * (∑ i, w i) + |g| * ∑ i, w i) ^ N * β ≤ a₀) :
    (Measure.pi fun _ : Fin n => intervalLaw a)
        {x | Real.exp (-(g * ∑ i, (d i + x i))) *
          ‖multiaffine c (fun i => ((d i + x i : ℝ) : ℂ))‖ < β} ≤ ENNReal.ofReal (1 / t) := by
  obtain ⟨hprob, hhalf⟩ := halfMoment_interval ha
  have ht0 : 0 < t := one_pos.trans_le ht
  set c' : Finset (Fin n) → ℂ := fun T => partialS c T (fun i => (d i : ℂ)) with hc'
  have ha₀ : 0 < a₀ := lt_of_lt_of_le (by positivity) h₀
  have hc0 : c' ≠ 0 := by
    intro h
    have h2 := multiaffine_shift c (fun i => (d i : ℂ)) (-fun i => (d i : ℂ))
    rw [← hc', h, add_neg_cancel] at h2
    have h3 : multiaffine (0 : Finset (Fin n) → ℂ) (-fun i => (d i : ℂ)) = 0 := by
      simp [multiaffine]
    rw [← h2, h3, norm_zero] at h₁
    exact absurd h₁ (not_le.2 ha₀)
  have hq : 4 * (n : ℝ) ^ 4 * (2 / √a) ^ 2 = 16 * (n : ℝ) ^ 4 / a := by
    rw [div_pow, Real.sq_sqrt ha.le]
    ring
  have hlaw := derivative_union_law (fun _ : Fin n => intervalLaw a) (A := 2 / √a)
    (by positivity) (fun _ => hhalf) c' hc0 ht0
  rw [hq] at hlaw
  refine le_trans (measure_mono_ae ?_) hlaw
  filter_upwards [centeredDet_ae_le (n := n) ha] with x hx hlt
  by_contra hgood
  have hadd : ((fun i => (d i : ℂ)) + fun i => (x i : ℂ)) = fun i => ((d i + x i : ℝ) : ℂ) :=
    funext fun i => (Complex.ofReal_add _ _).symm
  have hF : multiaffine c' (fun i => (x i : ℂ)) =
      multiaffine c (fun i => ((d i + x i : ℝ) : ℂ)) := by
    rw [hc', multiaffine_shift, hadd]
  have hP : ∀ S, partialS c' S (fun i => (x i : ℂ)) =
      partialS c S (fun i => ((d i + x i : ℝ) : ℂ)) := fun S => by
    rw [hc', centeredDet_partialS_shift, hadd]
  have hder : ∀ S : Finset (Fin n), ‖partialS c S (fun i => ((d i + x i : ℝ) : ℂ))‖ ≤
      ‖multiaffine c (fun i => ((d i + x i : ℝ) : ℂ))‖ * t ^ 2 *
        (16 * (n : ℝ) ^ 4 / a) ^ S.card := by
    intro S
    rcases S.eq_empty_or_nonempty with rfl | hS
    · have e : partialS c ∅ (fun i => ((d i + x i : ℝ) : ℂ)) =
          multiaffine c (fun i => ((d i + x i : ℝ) : ℂ)) := by
        simp [partialS, multiaffine]
      rw [e, Finset.card_empty, pow_zero, mul_one]
      exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ ht)
    · by_contra h
      refine hgood ⟨S, hS, ?_⟩
      rw [hF, hP]
      exact not_le.1 h
  have hvw : ∀ i, |d i + x i| ≤ w i := fun i =>
    (abs_add_le _ _).trans ((add_le_add_right (hx i) _).trans (hdw i))
  have hw0 : ∀ i, 0 ≤ w i := fun i => (abs_nonneg _).trans (hvw i)
  have hdisk' : ∀ z : ℂ, ‖z‖ ≤ 2 →
      Real.exp (-(g * ((1 - z).re * ∑ i, (d i + x i)))) *
        ‖multiaffine c ((1 - z) • fun i => ((d i + x i : ℝ) : ℂ))‖ ≤ Real.exp M₀ := by
    intro z hz
    have h3 : ‖1 - z‖ ≤ 3 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
    have h := hdisk ((1 - z) • fun i => ((d i + x i : ℝ) : ℂ)) fun i => by
      rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc ‖1 - z‖ * |d i + x i| ≤ 3 * w i :=
            mul_le_mul h3 (hvw i) (abs_nonneg _) (by norm_num)
        _ ≤ 4 * w i := by linarith [hw0 i]
    have hre : ∑ i, (((1 - z) • fun i => ((d i + x i : ℝ) : ℂ)) i).re =
        (1 - z).re * ∑ i, (d i + x i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, Complex.re_mul_ofReal]
    rwa [hre] at h
  have key := centered_line_lower c (fun i => d i + x i) g M₀ a₀ (t ^ 2)
    (16 * (n : ℝ) ^ 4 / a) N (by positivity) (by positivity) hdisk' h₀ h₁ hder
  set F := Real.exp (-(g * ∑ i, (d i + x i))) *
    ‖multiaffine c (fun i => ((d i + x i : ℝ) : ℂ))‖ with hFdef
  have hF0 : 0 ≤ F := by positivity
  have hsum : ∑ i, |d i + x i| ≤ ∑ i, w i := Finset.sum_le_sum fun i _ => hvw i
  have hs0 : 0 ≤ ∑ i, |d i + x i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hW0 : 0 ≤ ∑ i, w i := hs0.trans hsum
  set b := 1 + 16 * (n : ℝ) ^ 4 / a * (∑ i, w i) + |g| * ∑ i, w i with hb
  have hb0 : 0 < b := by positivity
  have hbase : (1 + 16 * (n : ℝ) ^ 4 / a * (∑ i, |d i + x i|) + |g| * ∑ i, |d i + x i|) ^ N ≤
      b ^ N := by
    refine pow_le_pow_left₀ (by positivity) ?_ N
    have h5 := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 16 * (n : ℝ) ^ 4 / a)
    have h6 := mul_le_mul_of_nonneg_left hsum (abs_nonneg g)
    linarith
  have hK0 : 0 < 2 * t ^ 2 * ((N : ℝ) + 1) * b ^ N := by positivity
  have h7 : a₀ ≤ 2 * t ^ 2 * ((N : ℝ) + 1) * b ^ N * F :=
    key.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hbase (by positivity)) hF0)
  have h8 : β ≤ F := le_of_mul_le_mul_left (hret.trans h7) hK0
  exact absurd hlt (not_lt.2 h8)

/-- The tail of the Taylor expansion of §40.1 at `N ≥ 10(1 + H + k𝓛)`:
`2e^{H + k𝓛}2^{−N} ≤ e^{−kℓ}` if `ℓ ≤ 𝓛`; here `y = k𝓛` and `z = kℓ`. -/
private theorem centeredDet_tail_le {H y z : ℝ} (hH : 0 ≤ H) (hy : 0 ≤ y) (hz : z ≤ y) :
    2 * Real.exp (H + y) * (2 : ℝ)⁻¹ ^ ⌈10 * (1 + H + y)⌉₊ ≤ Real.exp (-z) := by
  have hN := Nat.le_ceil (10 * (1 + H + y))
  set N := ⌈10 * (1 + H + y)⌉₊
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h2 : (2 : ℝ)⁻¹ ≤ Real.exp (-(1 / 2)) := by
    rw [Real.exp_neg]
    refine inv_anti₀ (Real.exp_pos _) ?_
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [← Real.exp_natCast_mul]
    norm_num
    linarith [Real.exp_one_lt_d9]
  have h3 : (2 : ℝ)⁻¹ ^ N ≤ Real.exp (N * (-(1 / 2))) := by
    rw [Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by norm_num) h2 N
  calc 2 * Real.exp (H + y) * (2 : ℝ)⁻¹ ^ N
      ≤ Real.exp 1 * Real.exp (H + y) * Real.exp (N * (-(1 / 2))) :=
        mul_le_mul (mul_le_mul_of_nonneg_right h2e (Real.exp_pos _).le) h3 (by positivity)
          (by positivity)
    _ = Real.exp (1 + (H + y) + N * (-(1 / 2))) := by rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)

/-- The bound of the retained terms, solved for the lower bound at the point: the premise on them in
`centeredDet_event` at `t = e^{x/1000}`, `β = e^{−x/400}`, `x = kR` (§40.1). -/
private theorem centeredDet_retained {x y z b : ℝ} {N : ℕ} (hz : z ≤ y)
    (h : 2 * ((N : ℝ) + 1) * b ^ N * Real.exp y ≤ Real.exp (x / 400 - x / 500)) :
    2 * Real.exp (x / 1000) ^ 2 * ((N : ℝ) + 1) * b ^ N * Real.exp (-(x / 400)) ≤
      Real.exp (-z) := by
  have e1 : Real.exp (x / 1000) ^ 2 * Real.exp (-(x / 400)) =
      Real.exp (-(x / 400 - x / 500)) := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    exact congrArg Real.exp (by push_cast; ring)
  have e2 : Real.exp y * Real.exp (-y) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc 2 * Real.exp (x / 1000) ^ 2 * ((N : ℝ) + 1) * b ^ N * Real.exp (-(x / 400))
      = 2 * ((N : ℝ) + 1) * b ^ N * (Real.exp (x / 1000) ^ 2 * Real.exp (-(x / 400))) := by ring
    _ = 2 * ((N : ℝ) + 1) * b ^ N * Real.exp y *
          (Real.exp (-(x / 400 - x / 500)) * Real.exp (-y)) := by
        rw [e1]
        linear_combination (-(2 * ((N : ℝ) + 1) * b ^ N * Real.exp (-(x / 400 - x / 500)))) * e2
    _ ≤ Real.exp (x / 400 - x / 500) * (Real.exp (-(x / 400 - x / 500)) * Real.exp (-y)) :=
        mul_le_mul_of_nonneg_right h (by positivity)
    _ = Real.exp (-y) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ _ := Real.exp_le_exp.2 (neg_le_neg hz)

/-- `1/e^{x/1000} = e^{−x/1000}`, the probability in (40.4) [eq:D15]. -/
private theorem centeredDet_prob (x : ℝ) :
    1 / Real.exp (x / 1000) = Real.exp (-(x / 1000)) := by
  rw [one_div, Real.exp_neg]

/-! ### The two events -/

/-- (40.4) [eq:D15], bordered: `|F̃_D(d + X^{(1)})| ≥ e^{−kR/100}` outside probability
`e^{−kR/1000}`. -/
theorem centered_bordered_event : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    ∀ R : ℝ, 600 ≤ R → ∀ k : ℕ, 9 ≤ k → ∀ n : ℕ, k ≤ n → ∀ m : ℕ,
    ∀ (C : Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin m) (Fin n) ℂ) (U : Matrix (Fin n) (Fin k) ℂ)
      (V : Matrix (Fin m) (Fin k) ℂ) (d : Fin n → ℝ) (σ a : ℝ) (w : Fin n → ℝ) (g H ℓ : ℝ),
    0 < σ → σ ≤ a → a ≤ 2 * σ → Uᴴ * U = 1 → Vᴴ * V = 1 → V * Vᴴ * (B * U) = B * U →
    (∀ i, |d i| + a ≤ w i) → (H + 1) * centeredQ σ w g ≤ ε * k * R → 0 ≤ ℓ →
    Real.exp (-ℓ) ≤ sv (B * U) (k - 1) →
    (1 + Real.posLog (‖B‖ * √(‖rdiag w‖ * ‖rdiag w⁻¹‖)) + ℓ) * centeredQ σ w g ≤ ε * R →
    CenteredBudget k C w g H →
    (Measure.pi fun _ : Fin n => intervalLaw a)
        {x | Real.exp (-(g * ∑ i, (d i + x i))) *
          ‖(bordered (1 + rdiag (d + x) * C) U (Vᴴ * B)).det‖ < Real.exp (-(k * R / 100))} ≤
      ENNReal.ofReal (Real.exp (-(k * R / 1000))) := by
  obtain ⟨ε₀, hε₀, hret⟩ := retained_terms_le
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hεε R hR k hk n hkn m C B U V d σ a w g H ℓ hσ hσa ha2 hU hV hVU hdw hHQ hℓ hgram
    hcol hbud
  have ha : 0 < a := hσ.trans_le hσa
  have hw : ∀ i, a ≤ w i := fun i => (le_add_of_nonneg_left (abs_nonneg _)).trans (hdw i)
  have hw0 : ∀ i, 0 < w i := fun i => ha.trans_le (hw i)
  have hH : 0 ≤ H := (centeredBudget_zero C w H).2 g hbud
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hR0 : 0 < R := by linarith
  set 𝓛₀ := Real.posLog (‖B‖ * √(‖rdiag w‖ * ‖rdiag w⁻¹‖)) with h𝓛₀
  have h𝓛₀0 : 0 ≤ 𝓛₀ := Real.posLog_nonneg
  have h𝓛 : 0 ≤ 𝓛₀ + ℓ := add_nonneg h𝓛₀0 hℓ
  have hret' := hret R (𝓛₀ + ℓ) H σ a g k n w (by linarith) (by omega) (by omega) hH h𝓛 hσ hσa hw
    (hHQ.trans (by gcongr))
    (by
      have e : 𝓛₀ + ℓ + 1 = 1 + 𝓛₀ + ℓ := by ring
      rw [e]
      exact hcol.trans (by gcongr))
  obtain ⟨c, hc⟩ := det_bordered_multiaffine C U (Vᴴ * B)
  have hy : 0 ≤ (k : ℝ) * (𝓛₀ + ℓ) := by positivity
  have hz : (k : ℝ) * ℓ ≤ k * (𝓛₀ + ℓ) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left h𝓛₀0) hk0.le
  have hmain := centeredDet_event c d w a g (H + k * (𝓛₀ + ℓ)) (Real.exp (-(k * ℓ)))
    (Real.exp (k * R / 1000)) (Real.exp (-(k * R / 400))) ⌈10 * (1 + H + k * (𝓛₀ + ℓ))⌉₊ ha hdw
    (Real.one_le_exp (by positivity))
    (fun v hv => by
      rw [← hc]
      refine (bordered_centered_le C B w g H hw0 hbud le_rfl v hv U V hU hV).trans ?_
      calc _ ≤ Real.exp H * Real.exp 𝓛₀ ^ k :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
              (centeredDet_column_le B w) k) (Real.exp_pos _).le
        _ = Real.exp (H + k * 𝓛₀) := by rw [← Real.exp_natCast_mul, ← Real.exp_add]
        _ ≤ _ := Real.exp_le_exp.2 (by
            have := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hℓ : 𝓛₀ ≤ 𝓛₀ + ℓ) hk0.le
            linarith))
    (centeredDet_tail_le hH hy hz)
    (by
      have e : (1 : Matrix (Fin n) (Fin n) ℂ) + diagonal (0 : Fin n → ℂ) * C = 1 := by
        rw [Matrix.diagonal_zero', Matrix.zero_mul, add_zero]
      have h := bordered_one_det_ge B U V hV hVU
      rw [← hc, e]
      refine le_trans ?_ h
      calc Real.exp (-(k * ℓ)) = Real.exp (-ℓ) ^ k := by
            rw [← Real.exp_natCast_mul]
            exact congrArg Real.exp (by ring)
        _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le hgram k)
    (centeredDet_retained hz hret')
  rw [centeredDet_prob] at hmain
  refine le_trans (measure_mono fun x hx => ?_) hmain
  have hle : Real.exp (-(k * R / 100)) ≤ Real.exp (-(k * R / 400)) := by
    refine Real.exp_le_exp.2 ?_
    have : 0 ≤ (k : ℝ) * R := by positivity
    linarith
  rw [Set.mem_ofPred_eq, ← hc]
  exact lt_of_lt_of_le hx hle

/-- (40.4) [eq:D15], unbordered: `|F̃_∅(d + X^{(1)})| ≥ e^{−kR/400}` outside probability
`e^{−kR/1000}`. -/
theorem centered_det_event : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    ∀ R : ℝ, 600 ≤ R → ∀ k : ℕ, 9 ≤ k → ∀ n : ℕ, k ≤ n →
    ∀ (C : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℝ) (σ a : ℝ) (w : Fin n → ℝ) (g H : ℝ),
    0 < σ → σ ≤ a → a ≤ 2 * σ → (∀ i, |d i| + a ≤ w i) →
    (H + 1) * centeredQ σ w g ≤ ε * k * R → CenteredBudget k C w g H →
    (Measure.pi fun _ : Fin n => intervalLaw a)
        {x | Real.exp (-(g * ∑ i, (d i + x i))) * ‖(1 + rdiag (d + x) * C).det‖ <
          Real.exp (-(k * R / 400))} ≤
      ENNReal.ofReal (Real.exp (-(k * R / 1000))) := by
  obtain ⟨ε₀, hε₀, hret⟩ := retained_terms_le
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hεε R hR k hk n hkn C d σ a w g H hσ hσa ha2 hdw hHQ hbud
  have ha : 0 < a := hσ.trans_le hσa
  have hw : ∀ i, a ≤ w i := fun i => (le_add_of_nonneg_left (abs_nonneg _)).trans (hdw i)
  have hw0 : ∀ i, 0 < w i := fun i => ha.trans_le (hw i)
  have hH : 0 ≤ H := (centeredBudget_zero C w H).2 g hbud
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hR0 : 0 < R := by linarith
  have hkR : 1 ≤ (k : ℝ) * R := by nlinarith
  have hQ := centeredDet_one_le_Q σ w g
  have hHQ' : (H + 1) * centeredQ σ w g ≤ ε₀ * (k * R) := by
    rw [← mul_assoc]
    exact hHQ.trans (by gcongr)
  have hret' := hret (k * R) 0 H σ a g 1 n w hkR le_rfl (by omega) hH le_rfl hσ hσa hw
    (by rwa [Nat.cast_one, mul_one])
    (le_trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) hHQ')
  simp only [Nat.cast_one, one_mul] at hret'
  obtain ⟨c, hc⟩ := det_bordered_multiaffine C (0 : Matrix (Fin n) (Fin 0) ℂ)
    (0 : Matrix (Fin 0) (Fin n) ℂ)
  have hc' : ∀ z : Fin n → ℂ, (1 + diagonal z * C).det = multiaffine c z := by
    intro z
    rw [← hc, bordered, neg_zero, det_fromBlocks_zero₂₁, det_isEmpty (n := Fin 0), mul_one]
  have hmain := centeredDet_event c d w a g (H + 0) (Real.exp (-0))
    (Real.exp (k * R / 1000)) (Real.exp (-(k * R / 400))) ⌈10 * (1 + H + 0)⌉₊ ha hdw
    (Real.one_le_exp (by positivity))
    (fun v hv => by
      rw [← hc', add_zero]
      exact det_centered_le C w g H hw0 hbud v hv)
    (centeredDet_tail_le hH le_rfl le_rfl)
    (by
      have e : (1 : Matrix (Fin n) (Fin n) ℂ) + diagonal (0 : Fin n → ℂ) * C = 1 := by
        rw [Matrix.diagonal_zero', Matrix.zero_mul, add_zero]
      rw [← hc', e, det_one, norm_one, neg_zero, Real.exp_zero])
    (centeredDet_retained le_rfl hret')
  rw [centeredDet_prob] at hmain
  refine le_trans (measure_mono fun x hx => ?_) hmain
  rw [Set.mem_ofPred_eq, ← hc']
  exact hx

end AndersonEdge.Lower
