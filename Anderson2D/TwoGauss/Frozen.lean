module

public import Anderson2D.TwoGauss.Truncation
public import Anderson2D.TwoGauss.Witness
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog

/-!
# The frozen two-Gaussian estimate

The section bound of §31.4 for a first draw in the truncation event, and the estimate (31.4)
of the exceptional set under the two-Gaussian law, with the exterior budget as a hypothesis
and with the budget given by the sum of (31.2).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Anderson2D.TwoGauss

/-- `3 e^{R/100} / e^{-40R} ≤ e^{41R}` for `R ≥ 600`. -/
private theorem frozen_net_ratio_le (R : ℝ) (hR : 600 ≤ R) :
    3 * Real.exp (R / 100) / Real.exp (-(40 * R)) ≤ Real.exp (41 * R) := by
  have h3 : (3 : ℝ) ≤ Real.exp 2 := by
    have := Real.add_one_le_exp (2 : ℝ)
    linarith
  rw [div_eq_mul_inv, ← Real.exp_neg, neg_neg]
  calc 3 * Real.exp (R / 100) * Real.exp (40 * R)
      ≤ Real.exp 2 * Real.exp (R / 100) * Real.exp (40 * R) := by gcongr
    _ = Real.exp (2 + R / 100 + 40 * R) := by rw [Real.exp_add, Real.exp_add]
    _ ≤ Real.exp (41 * R) := Real.exp_le_exp.2 (by linarith)

/-- The two nets of §31.4 [low:H:s4] against one small-ball bound: if `300 a ≤ k`,
`300 b < k`, `#N_f ≤ (3e^{R/100}/e^{-40R})^{2a}` and `#N_v ≤ (3e^{R/100}/e^{-40R})^{2b}`, then
`#N_f · #N_v · e^{-4kR} ≤ e^{-3kR}`. -/
private theorem frozen_card_mul_le (R : ℝ) (k a b : ℕ) (x y : ℝ) (hR : 600 ≤ R)
    (ha : 300 * a ≤ k) (hb : 300 * b < k) (hy0 : 0 ≤ y)
    (hx : x ≤ (3 * Real.exp (R / 100) / Real.exp (-(40 * R))) ^ (2 * a))
    (hy : y ≤ (3 * Real.exp (R / 100) / Real.exp (-(40 * R))) ^ (2 * b)) :
    x * y * Real.exp (-(4 * k * R)) ≤ Real.exp (-(3 * k * R)) := by
  have hq := frozen_net_ratio_le R hR
  have hq0 : 0 ≤ 3 * Real.exp (R / 100) / Real.exp (-(40 * R)) := by positivity
  have hx' : x ≤ Real.exp (((2 * a : ℕ) : ℝ) * (41 * R)) := by
    rw [Real.exp_natCast_mul]
    exact hx.trans (pow_le_pow_left₀ hq0 hq _)
  have hy' : y ≤ Real.exp (((2 * b : ℕ) : ℝ) * (41 * R)) := by
    rw [Real.exp_natCast_mul]
    exact hy.trans (pow_le_pow_left₀ hq0 hq _)
  have hab : (300 : ℝ) * (a + b) ≤ 2 * k := by
    have : 300 * (a + b) ≤ 2 * k := by omega
    exact_mod_cast this
  have hR0 : 0 < R := by linarith
  have hexp : ((2 * a : ℕ) : ℝ) * (41 * R) + ((2 * b : ℕ) : ℝ) * (41 * R) + -(4 * k * R) ≤
      -(3 * k * R) := by
    push_cast
    nlinarith
  calc x * y * Real.exp (-(4 * k * R))
      ≤ Real.exp (((2 * a : ℕ) : ℝ) * (41 * R)) * Real.exp (((2 * b : ℕ) : ℝ) * (41 * R)) *
          Real.exp (-(4 * k * R)) := by gcongr
    _ = Real.exp (((2 * a : ℕ) : ℝ) * (41 * R) + ((2 * b : ℕ) : ℝ) * (41 * R) +
          -(4 * k * R)) := by rw [Real.exp_add, Real.exp_add]
    _ ≤ Real.exp (-(3 * k * R)) := Real.exp_le_exp.2 hexp

/-- §31.4: for every first draw `x` in the good event of (31.7), the
section at `x` of the exceptional set of (31.4) has probability at most
`2 n e^{-(Rn)²/2} + e^{-3kR}` under the law of `Z`. -/
theorem witness_section_le {n m k : ℕ} (R ε σ : ℝ) (C : Matrix (Fin n) (Fin n) ℂ)
    (B : Matrix (Fin m) (Fin n) ℂ) (𝒟 : Finset (Finset (Fin n))) (d x : Fin n → ℝ)
    (𝒰 : Submodule ℂ (EuclideanSpace ℂ (Fin n)))
    (hR : 600 ≤ R) (hk : 9 ≤ k) (hkn : k ≤ n) (hε : 0 < ε) (hε' : ε ≤ 1 / 1000000)
    (h1 : Real.log n ≤ ε * R) (h1' : Real.posLog (‖C‖ + ‖B‖) ≤ ε * R)
    (h2 : Real.log 𝒟.card ≤ ε * k * R) (h8 : 300 * Module.finrank ℂ 𝒰 ≤ k)
    (hx : TruncGood k R σ C B 𝒟 d x) :
    (Measure.pi fun _ : Fin n => gaussianReal 0 (Real.exp (-(40 * R))).toNNReal)
        {z | (x, z) ∈ witnessSet R C B 𝒟 d 𝒰} ≤
      ENNReal.ofReal (2 * n * Real.exp (-((R * n) ^ 2 / 2)) + Real.exp (-(3 * k * R))) := by
  classical
  obtain ⟨-, J, hJ, hJh, hJi, hker, hsv⟩ := hx
  have hRpos : 0 < R := by linarith
  have hδr : Real.exp (-(40 * R)) ≤ Real.exp (R / 100) := Real.exp_le_exp.mpr (by linarith)
  obtain ⟨Nf, hNfc, hNf⟩ :=
    exists_subspace_net 𝒰 (Real.exp (R / 100)) (Real.exp (-(40 * R))) (Real.exp_pos _) hδr
  obtain ⟨Nv, hNvc, hNv⟩ :=
    exists_subspace_net (LinearMap.ker (toEuclideanLin (J * (1 + rdiag (d + x) * C))))
      (Real.exp (R / 100)) (Real.exp (-(40 * R))) (Real.exp_pos _) hδr
  set ν := Measure.pi fun _ : Fin n => gaussianReal 0 (Real.exp (-(40 * R))).toNNReal
    with hν
  -- the small ball of one pair of net points
  set ω : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) → Fin n → ℂ :=
    fun f v i => toEuclideanLin C (toEuclideanLin J f + v) i with hω
  set T : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) → Set (Fin n → ℝ) := fun f v =>
    {z | (∃ D ∈ 𝒟, ∀ i ∈ D, Real.exp (-R) / 2 ≤ ‖ω f v i‖) ∧
      ‖toEuclideanLin B (toEuclideanLin J f + v) -
          toEuclideanLin (B * J * diagonal (ω f v)) (WithLp.toLp 2 fun i => (z i : ℂ))‖ ≤
        Real.exp (-(34 * R))} with hT
  have hTle : ∀ f v, ν (T f v) ≤ ENNReal.ofReal (Real.exp (-(4 * k * R))) := by
    intro f v
    by_cases h : ∃ D ∈ 𝒟, ∀ i ∈ D, Real.exp (-R) / 2 ≤ ‖ω f v i‖
    · obtain ⟨D, hD, hωD⟩ := h
      refine (measure_mono fun z hz => ?_).trans
        (smallBall_net_point R k B J D (ω f v) (toEuclideanLin B (toEuclideanLin J f + v))
          hR hk (hsv D hD) hωD)
      exact hz.2
    · have he : T f v = ∅ := Set.eq_empty_of_forall_notMem fun z hz => h hz.1
      rw [he, measure_empty]
      exact bot_le
  -- the cutoff of `Z`
  have htail := coord_tail n (Real.exp (-(20 * R))) (R * n) (Real.exp_pos _) (by positivity)
  have hsq : Real.exp (-(20 * R)) ^ 2 = Real.exp (-(40 * R)) := by
    rw [← Real.exp_natCast_mul]
    ring_nf
  rw [hsq] at htail
  -- every point of the section is cut off or caught by a pair of net points
  have hcover : {z | (x, z) ∈ witnessSet R C B 𝒟 d 𝒰} ⊆
      {z | ¬ ∀ i, |z i| ≤ Real.exp (-(20 * R)) * (R * n)} ∪ ⋃ f ∈ Nf, ⋃ v ∈ Nv, T f v := by
    intro z hz
    by_cases hcut : ∀ i, |z i| ≤ Real.exp (-(20 * R)) * (R * n)
    · right
      obtain ⟨f, hf, v, hv, D, hD, hmin, hres⟩ :=
        witness_net_reduction R ε C B 𝒟 d 𝒰 J Nf Nv x z hR hε hε' h1 h1' hJ hJh hJi hcut hNf
          hNv hz
      simp only [Set.mem_iUnion]
      exact ⟨f, hf, v, hv, ⟨D, hD, hmin⟩, hres⟩
    · exact Or.inl hcut
  -- the union over the nets
  have hunion : ν (⋃ f ∈ Nf, ⋃ v ∈ Nv, T f v) ≤
      ENNReal.ofReal ((Nf.card : ℝ) * Nv.card * Real.exp (-(4 * k * R))) := by
    calc ν (⋃ f ∈ Nf, ⋃ v ∈ Nv, T f v) ≤ ∑ f ∈ Nf, ν (⋃ v ∈ Nv, T f v) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ f ∈ Nf, ∑ v ∈ Nv, ν (T f v) :=
          Finset.sum_le_sum fun f _ => measure_biUnion_finset_le _ _
      _ ≤ ∑ _f ∈ Nf, ∑ _v ∈ Nv, ENNReal.ofReal (Real.exp (-(4 * k * R))) :=
          Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun v _ => hTle f v
      _ = ENNReal.ofReal ((Nf.card : ℝ) * Nv.card * Real.exp (-(4 * k * R))) := by
          rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
          ring
  have hcard := frozen_card_mul_le R k _ _ (Nf.card : ℝ) (Nv.card : ℝ) hR h8 hker
    (Nat.cast_nonneg _) hNfc hNvc
  calc ν {z | (x, z) ∈ witnessSet R C B 𝒟 d 𝒰}
      ≤ ν ({z | ¬ ∀ i, |z i| ≤ Real.exp (-(20 * R)) * (R * n)} ∪
          ⋃ f ∈ Nf, ⋃ v ∈ Nv, T f v) := measure_mono hcover
    _ ≤ ν {z | ¬ ∀ i, |z i| ≤ Real.exp (-(20 * R)) * (R * n)} +
          ν (⋃ f ∈ Nf, ⋃ v ∈ Nv, T f v) := measure_union_le _ _
    _ ≤ ENNReal.ofReal (2 * n * Real.exp (-((R * n) ^ 2 / 2))) +
          ENNReal.ofReal (Real.exp (-(3 * k * R))) :=
        add_le_add htail (hunion.trans (ENNReal.ofReal_le_ofReal hcard))
    _ = ENNReal.ofReal (2 * n * Real.exp (-((R * n) ^ 2 / 2)) + Real.exp (-(3 * k * R))) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm

/-- The closing inequality of (31.4) [low:H:4]: with `c' ≤ c_T`, `c' ≤ 1`, `c' R ≥ 3`,
`R ≥ 600` and `9 ≤ k ≤ n`, `e^{-c_T kR} + 2n e^{-(Rn)²/2} + e^{-3kR} ≤ e^{-c'kR/2}`. -/
private theorem frozen_final_arith (R cT c' : ℝ) (k n : ℕ) (hR : 600 ≤ R) (hk : 9 ≤ k)
    (hkn : k ≤ n) (hc' : 0 < c') (hcT : c' ≤ cT) (hc1 : c' ≤ 1) (hcR : 3 ≤ c' * R) :
    Real.exp (-(cT * k * R)) +
        (2 * n * Real.exp (-((R * n) ^ 2 / 2)) + Real.exp (-(3 * k * R))) ≤
      Real.exp (-(c' / 2 * k * R)) := by
  have hk' : (9 : ℝ) ≤ k := by exact_mod_cast hk
  have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hR0 : 0 < R := by linarith
  have hkR : 0 ≤ (k : ℝ) * R := by positivity
  set y := c' * k * R with hy
  have hE1 : Real.exp (-(cT * k * R)) ≤ Real.exp (-y) := Real.exp_le_exp.2 (by
    rw [hy]
    have := mul_le_mul_of_nonneg_right hcT hkR
    nlinarith)
  have hE3 : Real.exp (-(3 * k * R)) ≤ Real.exp (-y) := Real.exp_le_exp.2 (by
    rw [hy]
    have := mul_le_mul_of_nonneg_right (hc1.trans (by norm_num : (1 : ℝ) ≤ 3)) hkR
    nlinarith)
  have hE2 : 2 * n * Real.exp (-((R * n) ^ 2 / 2)) ≤ Real.exp (-y) := by
    have h2n : (2 * n : ℝ) ≤ Real.exp (2 * n) := by
      have := Real.add_one_le_exp (2 * n : ℝ)
      linarith
    have hn1 : (1 : ℝ) ≤ n := by linarith
    have hRn : 600 ≤ R * n := by nlinarith
    have hyn : y ≤ R * n := by
      rw [hy]
      have h1 : c' * k ≤ 1 * n := mul_le_mul hc1 hkn' (by positivity) zero_le_one
      nlinarith
    have hexp : 2 * (n : ℝ) + -((R * n) ^ 2 / 2) ≤ -y := by nlinarith
    calc 2 * n * Real.exp (-((R * n) ^ 2 / 2))
        ≤ Real.exp (2 * n) * Real.exp (-((R * n) ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_right h2n (Real.exp_pos _).le
      _ = Real.exp (2 * n + -((R * n) ^ 2 / 2)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-y) := Real.exp_le_exp.2 hexp
  have hy27 : 27 ≤ y := by
    rw [hy]
    have := mul_le_mul_of_nonneg_left hk' (show 0 ≤ c' * R by positivity)
    nlinarith
  have h3 : 3 ≤ Real.exp (y / 2) := by
    have := Real.add_one_le_exp (y / 2)
    linarith
  have hsplit : Real.exp (-(c' / 2 * k * R)) = Real.exp (-y) * Real.exp (y / 2) := by
    rw [← Real.exp_add, hy]
    ring_nf
  rw [hsplit]
  have hEy := Real.exp_pos (-y)
  nlinarith

/-- (31.4) in the variant of §31.5, with (31.8) as the
hypothesis `ExteriorBudget` (supplied by (32.3), gate R-RESP): the
exceptional set has two-Gaussian outer measure at most `e^{-ckR}`. -/
theorem twoGauss_frozen :
    ∃ c : ℝ, 0 < c ∧ ∃ ε : ℝ, 0 < ε ∧ ∃ R₀ : ℝ, ∃ k₀ : ℕ,
      ∀ R : ℝ, R₀ ≤ R → ∀ k : ℕ, k₀ ≤ k → ∀ n : ℕ, k ≤ n → ∀ m : ℕ,
      ∀ (C : Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin m) (Fin n) ℂ)
        (𝒟 : Finset (Finset (Fin n))) (U : Finset (Fin n) → Matrix (Fin n) (Fin k) ℂ)
        (d : Fin n → ℝ) (σ : ℝ) (w : Fin n → ℝ) (H ℓ : ℝ)
        (𝒰 : Submodule ℂ (EuclideanSpace ℂ (Fin n))),
      0 < σ →
      Real.log n ≤ ε * R →
      Real.posLog (‖C‖ + ‖B‖) ≤ ε * R →
      Real.log 𝒟.card ≤ ε * k * R →
      (∀ D ∈ 𝒟, IsFrame (U D) D) →
      (∀ i, |d i| + σ * R * n ≤ w i) →
      Real.posLog (‖rdiag w‖ + ‖rdiag w⁻¹‖) ≤ ε * R →
      0 ≤ H →
      (H + 1) * logQ σ w ≤ ε * k * R →
      0 ≤ ℓ →
      (∀ D ∈ 𝒟, Real.exp (-ℓ) ≤ sv (B * U D) (k - 1)) →
      k * (1 + Real.posLog (‖B‖ * √(‖rdiag w‖ * ‖rdiag w⁻¹‖)) + ℓ) * logQ σ w ≤
        ε * k * R →
      ExteriorBudget k C w H →
      300 * Module.finrank ℂ 𝒰 ≤ k →
      twoGaussLaw n σ R (witnessSet R C B 𝒟 d 𝒰) ≤
        ENNReal.ofReal (Real.exp (-(c * k * R))) := by
  obtain ⟨cT, hcT, εT, hεT, RT, kT, hT⟩ := truncation_good
  have hc1 : 0 < min cT 1 := lt_min hcT one_pos
  refine ⟨min cT 1 / 2, half_pos hc1, min εT (1 / 1000000), lt_min hεT (by norm_num),
    max RT 600 + 3 / min cT 1, max kT 9, ?_⟩
  intro R hR k hk n hkn m C B 𝒟 U d σ w H ℓ 𝒰 hσ h1 h1' h2 hU hw h4 hH h5 hℓ hℓ' h6 h7 h8
  have hR' : max RT 600 ≤ R :=
    (le_add_of_nonneg_right (div_pos (by norm_num) hc1).le).trans hR
  have hRT : RT ≤ R := (le_max_left _ _).trans hR'
  have hR6 : 600 ≤ R := (le_max_right _ _).trans hR'
  have hR0 : 0 ≤ R := by linarith
  have hkT : kT ≤ k := (le_max_left _ _).trans hk
  have hk9 : 9 ≤ k := (le_max_right _ _).trans hk
  have hε : 0 < min εT (1 / 1000000 : ℝ) := lt_min hεT (by norm_num)
  have hε6 : min εT (1 / 1000000 : ℝ) ≤ 1 / 1000000 := min_le_right _ _
  have hm1 : min εT (1 / 1000000 : ℝ) * R ≤ εT * R :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) hR0
  have hm2 : min εT (1 / 1000000 : ℝ) * k * R ≤ εT * k * R :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
      hR0
  -- the first draw is bad with probability at most `e^{-cT kR}`
  have hbad := hT R hRT k hkT n hkn m C B 𝒟 U d σ w H ℓ hσ (h1.trans hm1) (h1'.trans hm1)
    (h2.trans hm2) hU hw (h4.trans hm1) hH (h5.trans hm2) hℓ hℓ' (h6.trans hm2) h7
  -- for a good first draw, the section is small
  have hsec := fun (x : Fin n → ℝ) (hx : TruncGood k R σ C B 𝒟 d x) =>
    witness_section_le R _ σ C B 𝒟 d x 𝒰 hR6 hk9 hkn hε hε6 h1 h1' h2 h8 hx
  -- the exceptional set is measurable, so the product measure is the integral of sections
  have hmeas : MeasurableSet (witnessSet R C B 𝒟 d 𝒰) :=
    (witnessSet_isClosed R C B 𝒟 d 𝒰).measurableSet
  set μ := Measure.pi fun _ : Fin n => gaussianReal 0 (σ ^ 2).toNNReal with hμ
  set ν := Measure.pi fun _ : Fin n => gaussianReal 0 (Real.exp (-(40 * R))).toNNReal
    with hν
  set M := toMeasurable μ {x | ¬ TruncGood k R σ C B 𝒟 d x} with hM
  have hMm : MeasurableSet M := measurableSet_toMeasurable _ _
  set b := 2 * n * Real.exp (-((R * n) ^ 2 / 2)) + Real.exp (-(3 * k * R)) with hb
  have hpt : ∀ x, ν (Prod.mk x ⁻¹' witnessSet R C B 𝒟 d 𝒰) ≤
      M.indicator 1 x + ENNReal.ofReal b := by
    intro x
    by_cases hx : x ∈ M
    · rw [Set.indicator_of_mem hx, Pi.one_apply]
      exact prob_le_one.trans le_self_add
    · have hg : TruncGood k R σ C B 𝒟 d x := by
        by_contra h
        exact hx (subset_toMeasurable μ _ h)
      exact (hsec x hg).trans le_add_self
  have hint : twoGaussLaw n σ R (witnessSet R C B 𝒟 d 𝒰) ≤ μ M + ENNReal.ofReal b := by
    calc twoGaussLaw n σ R (witnessSet R C B 𝒟 d 𝒰)
        = ∫⁻ x, ν (Prod.mk x ⁻¹' witnessSet R C B 𝒟 d 𝒰) ∂μ := Measure.prod_apply hmeas
      _ ≤ ∫⁻ x, (M.indicator 1 x + ENNReal.ofReal b) ∂μ := lintegral_mono hpt
      _ = μ M + ENNReal.ofReal b := by
          rw [lintegral_add_left (measurable_one.indicator hMm), lintegral_indicator_one hMm,
            lintegral_const, measure_univ, mul_one]
  have hμM : μ M ≤ ENNReal.ofReal (Real.exp (-(cT * k * R))) := by
    rw [hM, measure_toMeasurable]
    exact hbad
  have hcR : 3 ≤ min cT 1 * R := by
    have h := mul_le_mul_of_nonneg_left hR hc1.le
    have h' : min cT 1 * (max RT 600 + 3 / min cT 1) =
        min cT 1 * max RT 600 + 3 := by
      field_simp
    have h600 : 0 ≤ min cT 1 * max RT 600 :=
      mul_nonneg hc1.le ((by norm_num : (0 : ℝ) ≤ 600).trans (le_max_right _ _))
    linarith
  have harith := frozen_final_arith R cT (min cT 1) k n hR6 hk9 hkn hc1 (min_le_left _ _)
    (min_le_right _ _) hcR
  calc twoGaussLaw n σ R (witnessSet R C B 𝒟 d 𝒰) ≤ μ M + ENNReal.ofReal b := hint
    _ ≤ ENNReal.ofReal (Real.exp (-(cT * k * R))) + ENNReal.ofReal b := add_le_add_left hμM _
    _ = ENNReal.ofReal (Real.exp (-(cT * k * R)) + b) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ ≤ ENNReal.ofReal (Real.exp (-(min cT 1 / 2 * k * R))) := ENNReal.ofReal_le_ofReal harith

/-- (31.4) with `H` the sum of (31.2), line 3. -/
theorem twoGauss_frozen_sum :
    ∃ c : ℝ, 0 < c ∧ ∃ ε : ℝ, 0 < ε ∧ ∃ R₀ : ℝ, ∃ k₀ : ℕ,
      ∀ R : ℝ, R₀ ≤ R → ∀ k : ℕ, k₀ ≤ k → ∀ n : ℕ, k ≤ n → ∀ m : ℕ,
      ∀ (C : Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin m) (Fin n) ℂ)
        (𝒟 : Finset (Finset (Fin n))) (U : Finset (Fin n) → Matrix (Fin n) (Fin k) ℂ)
        (d : Fin n → ℝ) (σ : ℝ) (w : Fin n → ℝ) (ℓ : ℝ)
        (𝒰 : Submodule ℂ (EuclideanSpace ℂ (Fin n))),
      0 < σ →
      Real.log n ≤ ε * R →
      Real.posLog (‖C‖ + ‖B‖) ≤ ε * R →
      Real.log 𝒟.card ≤ ε * k * R →
      (∀ D ∈ 𝒟, IsFrame (U D) D) →
      (∀ i, |d i| + σ * R * n ≤ w i) →
      Real.posLog (‖rdiag w‖ + ‖rdiag w⁻¹‖) ≤ ε * R →
      ((∑ i : Fin n, Real.log (1 + 4 * sv (weightA w C) i)) + 1) * logQ σ w ≤ ε * k * R →
      0 ≤ ℓ →
      (∀ D ∈ 𝒟, Real.exp (-ℓ) ≤ sv (B * U D) (k - 1)) →
      k * (1 + Real.posLog (‖B‖ * √(‖rdiag w‖ * ‖rdiag w⁻¹‖)) + ℓ) * logQ σ w ≤
        ε * k * R →
      300 * Module.finrank ℂ 𝒰 ≤ k →
      twoGaussLaw n σ R (witnessSet R C B 𝒟 d 𝒰) ≤
        ENNReal.ofReal (Real.exp (-(c * k * R))) := by
  obtain ⟨c, hc, ε, hε, R₀, k₀, h⟩ := twoGauss_frozen
  refine ⟨c, hc, ε, hε, R₀, k₀, ?_⟩
  intro R hR k hk n hkn m C B 𝒟 U d σ w ℓ 𝒰 hσ h1 h1' h2 hU hw h4 h5 hℓ hℓ' h6 h8
  have hH : 0 ≤ ∑ i : Fin n, Real.log (1 + 4 * sv (weightA w C) i) :=
    Finset.sum_nonneg fun i _ => Real.log_nonneg (by
      have := (toEuclideanLin (weightA w C)).singularValues_nonneg i
      simp only [sv]
      linarith)
  exact h R hR k hk n hkn m C B 𝒟 U d σ w _ ℓ 𝒰 hσ h1 h1' h2 hU hw h4 hH h5 hℓ hℓ' h6
    (exteriorBudget_of_sumLog k C w) h8

end Anderson2D.TwoGauss
