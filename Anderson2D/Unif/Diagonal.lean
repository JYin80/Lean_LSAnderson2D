module

public import Anderson2D.Unif.Extraction
public import Mathlib.Probability.Independence.InfinitePi

/-!
# The diagonal square sums of Section 18.5

For independent centred Gaussian variables of variance at most `1/M`, outside a small event
every partial chain of forward moves carries a square sum of order `(p + n(h+1)²)/M`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Lists

noncomputable section

namespace Anderson2D.Unif

/-- The exponential moment of a Gaussian square: for `X ~ N(0, v)`, `0 ≤ t` and `4tv ≤ 1`,
`exp (t X²)` is integrable and `E exp (t X²) = (1 − 2tv)^{−1/2} ≤ exp (2tv)`. -/
private lemma gaussianReal_exp_sq {v : NNReal} {t : ℝ} (ht : 0 ≤ t) (htv : 4 * t * v ≤ 1) :
    Integrable (fun x : ℝ => Real.exp (t * x ^ 2)) (gaussianReal 0 v) ∧
      ∫ x, Real.exp (t * x ^ 2) ∂gaussianReal 0 v ≤ Real.exp (2 * t * v) := by
  by_cases hv : v = 0
  · subst hv
    rw [gaussianReal_zero_var]
    refine ⟨?_, ?_⟩
    · exact integrable_dirac (by simp)
    · rw [integral_dirac' _ _ (by fun_prop)]
      simp
  · have hvpos : (0 : ℝ) < v := by positivity
    set x : ℝ := 2 * t * v with hx
    have hx0 : 0 ≤ x := by positivity
    have hx1 : x ≤ 1 / 2 := by rw [hx]; linarith
    have hb : 0 < 1 / (2 * (v : ℝ)) - t := by
      have : t < 1 / (2 * (v : ℝ)) := by
        rw [lt_div_iff₀ (by positivity)]; nlinarith
      linarith
    set b : ℝ := 1 / (2 * (v : ℝ)) - t with hbdef
    have hpt : ∀ y : ℝ, gaussianPDFReal 0 v y * Real.exp (t * y ^ 2) =
        (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-b * y ^ 2) := by
      intro y
      rw [gaussianPDFReal_def, mul_assoc, ← Real.exp_add]
      congr 2
      rw [hbdef]
      field_simp
      ring
    have hint : Integrable (fun y : ℝ => (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-b * y ^ 2)) :=
      (integrable_exp_neg_mul_sq hb).const_mul _
    refine ⟨?_, ?_⟩
    · rw [gaussianReal_of_var_ne_zero _ hv,
        integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
          (ae_of_all _ fun _ => gaussianPDF_lt_top)]
      refine hint.congr (ae_of_all _ fun y => ?_)
      simp only [toReal_gaussianPDF, smul_eq_mul]
      exact (hpt y).symm
    · rw [integral_gaussianReal_eq_integral_smul hv]
      simp only [smul_eq_mul]
      rw [integral_congr_ae (ae_of_all _ fun y => hpt y), integral_const_mul, integral_gaussian]
      have hb' : b = (1 - x) / (2 * v) := by
        rw [hbdef, hx]; field_simp
      have h1x : 0 < 1 - x := by linarith
      have hval : (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.sqrt (Real.pi / b) =
          Real.sqrt (1 / (1 - x)) := by
        rw [hb', ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
        congr 1
        field_simp
      rw [hval, Real.sqrt_le_left (Real.exp_pos x).le, div_le_iff₀ h1x,
        show Real.exp x ^ 2 = Real.exp (2 * x) by rw [← Real.exp_natCast_mul]; norm_num]
      have hq := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 2 * x by positivity)
      nlinarith [mul_nonneg hx0 (sq_nonneg x), mul_nonneg hx0 (show 0 ≤ 1 - 2 * x ^ 2 by nlinarith)]

/-- A finite set of points whose doubled characteristic coordinates `x₁ ± x₂` lie in
`[0, 2h + 1]` has at most `(2h + 2)²` elements. -/
private lemma card_le_of_doubled (h : ℕ) {A : Finset (ℤ × ℤ)}
    (hA : ∀ x ∈ A, 0 ≤ x.1 + x.2 ∧ x.1 + x.2 ≤ 2 * (h : ℤ) + 1 ∧ 0 ≤ x.1 - x.2 ∧
      x.1 - x.2 ≤ 2 * (h : ℤ) + 1) :
    A.card ≤ (2 * h + 2) ^ 2 := by
  have hmap : A.card ≤
      (Finset.Icc (0 : ℤ) (2 * h + 1) ×ˢ Finset.Icc (0 : ℤ) (2 * h + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun x => (x.1 + x.2, x.1 - x.2)) ?_ ?_
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
      have := hA x hx
      omega
    · intro x _ y _ hxy
      simp only [Prod.mk.injEq] at hxy
      ext <;> omega
  have hc : (Finset.Icc (0 : ℤ) (2 * h + 1)).card = 2 * h + 2 := by
    rw [Int.card_Icc]; omega
  rwa [Finset.card_product, hc, ← sq] at hmap

/-- The forward square has at most `4 (h+1)²` sites. -/
private lemma card_fwdSq_le (h : ℕ) (σ : ℤ) (c : ℤ × ℤ) :
    (fwdSq h σ c).card ≤ 4 * ((h : ℕ) + 1) ^ 2 := by
  refine Finset.card_image_le.trans ?_
  refine (card_le_of_doubled h ?_).trans (by nlinarith)
  intro x hx
  simp only [Finset.mem_filter] at hx
  exact hx.2

/-- A finite set of the forward steps, with at most `4 (h+1)²` elements. -/
private lemma exists_forwardSteps (h : ℕ) :
    ∃ Sh : Finset (ℤ × ℤ), (∀ x, x ∈ Sh ↔ ForwardStep h x) ∧ Sh.card ≤ 4 * ((h : ℕ) + 1) ^ 2 := by
  classical
  refine ⟨(Finset.Icc (-(2 * h + 1 : ℤ)) (2 * h + 1) ×ˢ
      Finset.Icc (-(2 * h + 1 : ℤ)) (2 * h + 1)).filter (fun x => ForwardStep h x), ?_, ?_⟩
  · intro x
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    constructor
    · exact fun hx => hx.2
    · intro hx
      unfold ForwardStep at hx
      exact ⟨by omega, hx⟩
  · refine (card_le_of_doubled h ?_).trans (by nlinarith)
    intro x hx
    simp only [Finset.mem_filter] at hx
    have := hx.2
    unfold ForwardStep at this
    omega

/-- The first-coordinate partial sums of a chain. -/
def diagonal_psum {m : ℕ} (step : Fin m → ℤ × ℤ) (b : Fin m) : ℤ :=
  ∑ i : Fin m, if i < b then (step i).1 else 0

private lemma chainPt_fst (root : ℤ × ℤ) (σ : ℤ) {m : ℕ} (step : Fin m → ℤ × ℤ) (b : Fin m) :
    (chainPt root σ step b).1 = root.1 + σ * diagonal_psum step b := by
  simp [chainPt, diagonal_psum, Prod.fst_sum, apply_ite]

/-- Between two moves of a chain of forward steps the first coordinate advances by at least
`h/2` per move. -/
private lemma psum_gap {h m : ℕ} {step : Fin m → ℤ × ℤ} (hstep : ∀ i, ForwardStep h (step i))
    {b b' : Fin m} (hbb : b ≤ b') :
    (((b' : ℕ) - (b : ℕ) : ℕ) : ℤ) * h ≤ 2 * (diagonal_psum step b' - diagonal_psum step b) := by
  have hdiff : diagonal_psum step b' - diagonal_psum step b =
      ∑ i ∈ Finset.Ico b b', (step i).1 := by
    unfold diagonal_psum
    rw [← Finset.sum_sub_distrib]
    have : ∀ i : Fin m, ((if i < b' then (step i).1 else 0) - (if i < b then (step i).1 else 0)) =
        if i ∈ Finset.Ico b b' then (step i).1 else 0 := by
      intro i
      by_cases h1 : i < b
      · have h2 : i < b' := lt_of_lt_of_le h1 hbb
        simp [h1, h2, Finset.mem_Ico]
      · by_cases h2 : i < b'
        · simp [h1, h2, Finset.mem_Ico, not_lt.1 h1]
        · simp [h1, h2, Finset.mem_Ico]
    simp_rw [this]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hdiff, Finset.mul_sum]
  calc (((b' : ℕ) - (b : ℕ) : ℕ) : ℤ) * h = ∑ _i ∈ Finset.Ico b b', (h : ℤ) := by
        rw [Finset.sum_const, Fin.card_Ico, nsmul_eq_mul]
    _ ≤ ∑ i ∈ Finset.Ico b b', 2 * (step i).1 :=
        Finset.sum_le_sum fun i _ => (hstep i).2.2.2.2

/-- Every site lies in the forward squares of at most seven moves of a chain. -/
private lemma card_mult_le {h : ℕ} (hh : 1 ≤ h) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (root : ℤ × ℤ) {m : ℕ} {step : Fin m → ℤ × ℤ} (hstep : ∀ i, ForwardStep h (step i))
    (z : ℤ × ℤ) :
    (Finset.univ.filter fun b : Fin m => z ∈ fwdSq h σ (chainPt root σ step b)).card ≤ 7 := by
  set B := Finset.univ.filter fun b : Fin m => z ∈ fwdSq h σ (chainPt root σ step b) with hB
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hwin : ∀ b ∈ B, diagonal_psum step b ≤ σ * (z.1 - root.1) ∧
      σ * (z.1 - root.1) ≤ diagonal_psum step b + (2 * (h : ℤ) + 1) := by
    intro b hb
    simp only [hB, Finset.mem_filter, Finset.mem_univ, true_and] at hb
    simp only [fwdSq, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc] at hb
    obtain ⟨e, ⟨_, he1, he2, he3, he4⟩, hez⟩ := hb
    have hz1 : z.1 = root.1 + σ * diagonal_psum step b + σ * e.1 := by
      have := congrArg Prod.fst hez
      rw [← this]
      simp only [chainPt_fst]
    have hW : σ * (z.1 - root.1) = diagonal_psum step b + e.1 := by
      linear_combination σ * hz1 + (diagonal_psum step b + e.1) * hσσ
    rw [hW]
    omega
  have hgap : ∀ b ∈ B, ∀ b' ∈ B, b ≤ b' → (b' : ℕ) ≤ (b : ℕ) + 6 := by
    intro b hb b' hb' hbb
    have h1 := psum_gap hstep hbb
    have h2 := hwin b hb
    have h3 := hwin b' hb'
    by_contra hcon
    have h7 : (7 : ℤ) ≤ (((b' : ℕ) - (b : ℕ) : ℕ) : ℤ) := by
      have : 7 ≤ (b' : ℕ) - (b : ℕ) := by omega
      exact_mod_cast this
    have h8 : (1 : ℤ) ≤ h := by exact_mod_cast hh
    nlinarith
  rcases B.eq_empty_or_nonempty with hempty | hne
  · rw [hempty]; simp
  · obtain ⟨b0, hb0, hmin⟩ := Finset.exists_min_image B (fun b : Fin m => (b : ℕ)) hne
    have hle : B.card ≤ (Finset.range 7).card := by
      refine Finset.card_le_card_of_injOn (fun b : Fin m => (b : ℕ) - (b0 : ℕ)) ?_ ?_
      · intro b hb
        have h1 := hmin b hb
        have h2 := hgap b0 hb0 b hb (Fin.le_def.2 h1)
        simp only [Finset.coe_range, Set.mem_Iio]
        omega
      · intro b hb b' hb' hbb'
        have h1 := hmin b hb
        have h2 := hmin b' hb'
        simp only at hbb'
        exact Fin.ext (by omega)
    simpa using hle

/-- The tail of the square sum `Σ_b Σ_{z∈Q_b} V_z²` along one chain of forward steps, for a
measurable independent centred Gaussian family of variance at most `1/M`. -/
private lemma chain_tail {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {M : ℝ} (hM : 0 < M) {h : ℕ} (hh : 1 ≤ h) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (root : ℤ × ℤ) {m : ℕ} {step : Fin m → ℤ × ℤ} (hstep : ∀ i, ForwardStep h (step i))
    (V : ℤ × ℤ → Ω → ℝ) (v : ℤ × ℤ → NNReal) (hVm : ∀ z, Measurable (V z))
    (hind : iIndepFun V μ) (hlaw : ∀ z, μ.map (V z) = gaussianReal 0 (v z))
    (hv : ∀ z, (v z : ℝ) ≤ 1 / M) (a : ℝ) :
    μ {ω | a < ∑ b, ∑ z ∈ fwdSq h σ (chainPt root σ step b), V z ω ^ 2} ≤
      ENNReal.ofReal (Real.exp (-(M / 28) * a + 2 * m * ((h : ℝ) + 1) ^ 2 / 7)) := by
  classical
  set Q : Fin m → Finset (ℤ × ℤ) := fun b => fwdSq h σ (chainPt root σ step b) with hQ
  set U : Finset (ℤ × ℤ) := Finset.univ.biUnion Q with hU
  set mult : ℤ × ℤ → ℝ :=
    fun z => ((Finset.univ.filter fun b : Fin m => z ∈ Q b).card : ℝ) with hmult
  have hswap : ∀ f : ℤ × ℤ → ℝ, ∑ b, ∑ z ∈ Q b, f z = ∑ z ∈ U, mult z * f z := by
    intro f
    rw [Finset.sum_comm' (t' := U) (s' := fun z => Finset.univ.filter fun b => z ∈ Q b)
      (by intro b z; simp only [hU, Finset.mem_univ, true_and, Finset.mem_filter,
        Finset.mem_biUnion, iff_self_and]; exact fun hz => ⟨b, hz⟩)]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  have hmult_nn : ∀ z, 0 ≤ mult z := fun z => Nat.cast_nonneg _
  have hmult7 : ∀ z, mult z ≤ 7 := fun z => by
    change ((Finset.univ.filter fun b : Fin m =>
      z ∈ fwdSq h σ (chainPt root σ step b)).card : ℝ) ≤ 7
    exact_mod_cast card_mult_le hh hσ root hstep z
  have hsum_mult : ∑ z ∈ U, mult z ≤ m * (4 * ((h : ℝ) + 1) ^ 2) := by
    have h1 := hswap (fun _ => (1 : ℝ))
    simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at h1
    rw [← h1]
    calc ∑ b : Fin m, ((Q b).card : ℝ) ≤ ∑ _b : Fin m, (4 * ((h : ℝ) + 1) ^ 2) := by
          refine Finset.sum_le_sum fun b _ => ?_
          have := card_fwdSq_le h σ (chainPt root σ step b)
          exact_mod_cast this
      _ = m * (4 * ((h : ℝ) + 1) ^ 2) := by simp
  set t : ℝ := M / 28 with ht
  have ht0 : 0 ≤ t := by positivity
  set X : ℤ × ℤ → Ω → ℝ := fun z ω => mult z * V z ω ^ 2 with hX
  have hVae : ∀ z, AEMeasurable (V z) μ := fun z => (hVm z).aemeasurable
  have hXm : ∀ z, Measurable (X z) := fun z => by simp only [hX]; fun_prop
  have hXind : iIndepFun X μ :=
    hind.comp (fun z x => mult z * x ^ 2) (fun z => by fun_prop)
  have hcond : ∀ z, 0 ≤ t * mult z ∧ 4 * (t * mult z) * (v z : ℝ) ≤ 1 := by
    intro z
    have h1 : t * mult z ≤ M / 4 := by
      calc t * mult z ≤ t * 7 := by gcongr; exact hmult7 z
        _ = M / 4 := by rw [ht]; ring
    refine ⟨mul_nonneg ht0 (hmult_nn z), ?_⟩
    have hvz := hv z
    have hv0 : (0 : ℝ) ≤ v z := (v z).property
    calc 4 * (t * mult z) * (v z : ℝ) ≤ 4 * (M / 4) * (v z : ℝ) := by gcongr
      _ = M * v z := by ring
      _ ≤ M * (1 / M) := by gcongr
      _ = 1 := by field_simp
  have hXint : ∀ z, Integrable (fun ω => Real.exp (t * X z ω)) μ := by
    intro z
    obtain ⟨hi, _⟩ := gaussianReal_exp_sq (v := v z) (hcond z).1 (hcond z).2
    have hi' : Integrable (fun x : ℝ => Real.exp ((t * mult z) * x ^ 2)) (μ.map (V z)) := by
      rw [hlaw z]; exact hi
    rw [integrable_map_measure (by fun_prop) (hVae z)] at hi'
    refine hi'.congr (ae_of_all _ fun ω => ?_)
    simp only [Function.comp, hX]
    rw [← mul_assoc]
  have hmgf : ∀ z, mgf (X z) μ t ≤ Real.exp (2 * (t * mult z) * v z) := by
    intro z
    obtain ⟨_, hle⟩ := gaussianReal_exp_sq (v := v z) (hcond z).1 (hcond z).2
    rw [← hlaw z, integral_map (hVae z) (by fun_prop)] at hle
    refine le_trans (le_of_eq ?_) hle
    unfold mgf
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [hX]
    rw [← mul_assoc]
  have hprod : mgf (∑ z ∈ U, X z) μ t ≤ Real.exp (2 * m * ((h : ℝ) + 1) ^ 2 / 7) := by
    rw [hXind.mgf_sum hXm U]
    calc ∏ z ∈ U, mgf (X z) μ t ≤ ∏ z ∈ U, Real.exp (2 * (t * mult z) * v z) :=
          Finset.prod_le_prod₀ (fun z _ => mgf_nonneg) (fun z _ => hmgf z)
      _ = Real.exp (∑ z ∈ U, 2 * (t * mult z) * (v z : ℝ)) := (Real.exp_sum _ _).symm
      _ ≤ _ := by
          apply Real.exp_le_exp.2
          calc ∑ z ∈ U, 2 * (t * mult z) * (v z : ℝ)
              ≤ ∑ z ∈ U, (1 / 14) * mult z := by
                refine Finset.sum_le_sum fun z _ => ?_
                have h1 := hv z
                have h2 := hmult_nn z
                have h3 : 2 * (t * mult z) * (v z : ℝ) ≤ 2 * (t * mult z) * (1 / M) := by gcongr
                refine h3.trans (le_of_eq ?_)
                rw [ht]; field_simp; ring
            _ = (1 / 14) * ∑ z ∈ U, mult z := by rw [Finset.mul_sum]
            _ ≤ (1 / 14) * (m * (4 * ((h : ℝ) + 1) ^ 2)) := by gcongr
            _ = 2 * m * ((h : ℝ) + 1) ^ 2 / 7 := by ring
  have hS : ∀ ω, ∑ b, ∑ z ∈ fwdSq h σ (chainPt root σ step b), V z ω ^ 2 =
      (∑ z ∈ U, X z) ω := by
    intro ω
    rw [Finset.sum_apply]
    exact hswap (fun z => V z ω ^ 2)
  have hint : Integrable (fun ω => Real.exp (t * (∑ z ∈ U, X z) ω)) μ :=
    hXind.integrable_exp_mul_sum hXm (fun z _ => hXint z)
  calc μ {ω | a < ∑ b, ∑ z ∈ fwdSq h σ (chainPt root σ step b), V z ω ^ 2}
      ≤ μ {ω | a ≤ (∑ z ∈ U, X z) ω} := by
        refine measure_mono fun ω hω => ?_
        simp only [Set.mem_ofPred_eq] at hω ⊢
        rw [← hS]
        exact hω.le
    _ = ENNReal.ofReal (μ.real {ω | a ≤ (∑ z ∈ U, X z) ω}) := (ofReal_measureReal).symm
    _ ≤ ENNReal.ofReal (Real.exp (-t * a) * mgf (∑ z ∈ U, X z) μ t) :=
        ENNReal.ofReal_le_ofReal (measure_ge_le_exp_mul_mgf a ht0 hint)
    _ ≤ ENNReal.ofReal (Real.exp (-(M / 28) * a + 2 * m * ((h : ℝ) + 1) ^ 2 / 7)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.exp_add]
        gcongr

/-- The real series closing the union bound over chains. -/
private lemma sum_bound (n h : ℕ) (p Kc : ℝ) (hp : 0 ≤ p) (hK0 : 0 ≤ Kc)
    (hK : Kc ≤ 4 * ((h : ℝ) + 1) ^ 2) :
    ∑ m ∈ Finset.range (n + 1), Kc ^ m *
        Real.exp (-(200 * (p + n * ((h : ℝ) + 1) ^ 2) / 28) + 2 * m * ((h : ℝ) + 1) ^ 2 / 7) ≤
      Real.exp (-p) := by
  set k : ℝ := ((h : ℝ) + 1) ^ 2 with hk
  have hk1 : 1 ≤ k := by
    rw [hk]; nlinarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h)]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hterm : ∀ m ∈ Finset.range (n + 1), Kc ^ m *
      Real.exp (-(200 * (p + n * k) / 28) + 2 * m * k / 7) ≤
        Real.exp (-(200 * p / 28) - 80 * n * k / 28) := by
    intro m hm
    have hmn : (m : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
    have h1 : Kc ^ m ≤ Real.exp (4 * k * m) := by
      calc Kc ^ m ≤ (Real.exp Kc) ^ m := by
            gcongr
            linarith [Real.add_one_le_exp Kc]
        _ = Real.exp (Kc * m) := by rw [← Real.exp_natCast_mul]; ring_nf
        _ ≤ Real.exp (4 * k * m) := by
            apply Real.exp_le_exp.2
            nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    calc Kc ^ m * Real.exp (-(200 * (p + n * k) / 28) + 2 * m * k / 7)
        ≤ Real.exp (4 * k * m) * Real.exp (-(200 * (p + n * k) / 28) + 2 * m * k / 7) := by
          gcongr
      _ = Real.exp (4 * k * m + (-(200 * (p + n * k) / 28) + 2 * m * k / 7)) :=
          (Real.exp_add _ _).symm
      _ ≤ Real.exp (-(200 * p / 28) - 80 * n * k / 28) := by
          apply Real.exp_le_exp.2
          nlinarith [mul_le_mul_of_nonneg_left hmn (show 0 ≤ k by linarith)]
  calc ∑ m ∈ Finset.range (n + 1), Kc ^ m *
        Real.exp (-(200 * (p + n * k) / 28) + 2 * m * k / 7)
      ≤ ∑ _m ∈ Finset.range (n + 1), Real.exp (-(200 * p / 28) - 80 * n * k / 28) :=
        Finset.sum_le_sum hterm
    _ = (n + 1) * Real.exp (-(200 * p / 28) - 80 * n * k / 28) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ Real.exp n * Real.exp (-(200 * p / 28) - 80 * n * k / 28) := by
        gcongr
        exact Real.add_one_le_exp _
    _ = Real.exp (n + (-(200 * p / 28) - 80 * n * k / 28)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-p) := by
        apply Real.exp_le_exp.2
        nlinarith [mul_le_mul_of_nonneg_left hk1 hn0]

/-- The square-sum tail for a family of measurable random variables, with the constant `200`. -/
private lemma diagonal_sq_meas {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (M p : ℝ) (n h : ℕ) (σ : ℤ) (roots : Finset (ℤ × ℤ))
    (V : ℤ × ℤ → Ω → ℝ) (v : ℤ × ℤ → NNReal) (hVm : ∀ z, Measurable (V z))
    (hM : 1 < M) (hp : 1 ≤ p) (hh : 1 ≤ h) (hσ : σ = 1 ∨ σ = -1) (hind : iIndepFun V μ)
    (hlaw : ∀ z, μ.map (V z) = gaussianReal 0 (v z)) (hv : ∀ z, (v z : ℝ) ≤ 1 / M) :
    μ {ω | ∃ root ∈ roots, ∃ m ≤ n, ∃ step : Fin m → ℤ × ℤ, (∀ i, ForwardStep h (step i)) ∧
      200 * (p + n * ((h : ℝ) + 1) ^ 2) / M <
        ∑ b, ∑ z ∈ fwdSq h σ (chainPt root σ step b), V z ω ^ 2} ≤
      ENNReal.ofReal (roots.card * Real.exp (-p)) := by
  classical
  obtain ⟨Sh, hSh, hcard⟩ := exists_forwardSteps h
  have hM0 : 0 < M := by linarith
  set k : ℝ := ((h : ℝ) + 1) ^ 2 with hk
  set T : ℝ := 200 * (p + n * k) / M with hT
  have hMT : -(M / 28) * T = -(200 * (p + n * k) / 28) := by
    rw [hT]; field_simp
  have hmstep : ∀ root m, m ≤ n →
      μ (⋃ step ∈ Fintype.piFinset (fun _ : Fin m => Sh),
        {ω | T < ∑ b, ∑ z ∈ fwdSq h σ (chainPt root σ step b), V z ω ^ 2}) ≤
      ENNReal.ofReal ((Sh.card : ℝ) ^ m *
        Real.exp (-(200 * (p + n * k) / 28) + 2 * m * k / 7)) := by
    intro root m _
    refine (measure_biUnion_finset_le _ _).trans ?_
    calc ∑ step ∈ Fintype.piFinset (fun _ : Fin m => Sh),
          μ {ω | T < ∑ b, ∑ z ∈ fwdSq h σ (chainPt root σ step b), V z ω ^ 2}
        ≤ ∑ _step ∈ Fintype.piFinset (fun _ : Fin m => Sh),
          ENNReal.ofReal (Real.exp (-(200 * (p + n * k) / 28) + 2 * m * k / 7)) := by
          refine Finset.sum_le_sum fun step hs => ?_
          have hst : ∀ i, ForwardStep h (step i) := fun i =>
            (hSh _).1 (Fintype.mem_piFinset.1 hs i)
          rw [← hMT]
          exact chain_tail μ hM0 hh hσ root hst V v hVm hind hlaw hv T
      _ = ENNReal.ofReal ((Sh.card : ℝ) ^ m *
            Real.exp (-(200 * (p + n * k) / 28) + 2 * m * k / 7)) := by
          rw [Finset.sum_const, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]
          push_cast
          rfl
  have hsub : {ω | ∃ root ∈ roots, ∃ m ≤ n, ∃ step : Fin m → ℤ × ℤ,
        (∀ i, ForwardStep h (step i)) ∧
        200 * (p + n * ((h : ℝ) + 1) ^ 2) / M <
          ∑ b, ∑ z ∈ fwdSq h σ (chainPt root σ step b), V z ω ^ 2} ⊆
      ⋃ root ∈ roots, ⋃ m ∈ Finset.range (n + 1), ⋃ step ∈ Fintype.piFinset (fun _ : Fin m => Sh),
        {ω | T < ∑ b, ∑ z ∈ fwdSq h σ (chainPt root σ step b), V z ω ^ 2} := by
    intro ω hω
    obtain ⟨root, hroot, m, hm, step, hst, hlt⟩ := hω
    simp only [Set.mem_iUnion]
    exact ⟨root, hroot, m, Finset.mem_range.2 (Nat.lt_succ_of_le hm), step,
      Fintype.mem_piFinset.2 fun i => (hSh _).2 (hst i), hlt⟩
  calc μ _ ≤ μ (⋃ root ∈ roots, ⋃ m ∈ Finset.range (n + 1),
          ⋃ step ∈ Fintype.piFinset (fun _ : Fin m => Sh),
        {ω | T < ∑ b, ∑ z ∈ fwdSq h σ (chainPt root σ step b), V z ω ^ 2}) := measure_mono hsub
    _ ≤ ∑ root ∈ roots, μ (⋃ m ∈ Finset.range (n + 1),
          ⋃ step ∈ Fintype.piFinset (fun _ : Fin m => Sh),
        {ω | T < ∑ b, ∑ z ∈ fwdSq h σ (chainPt root σ step b), V z ω ^ 2}) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ root ∈ roots, ∑ m ∈ Finset.range (n + 1), ENNReal.ofReal ((Sh.card : ℝ) ^ m *
          Real.exp (-(200 * (p + n * k) / 28) + 2 * m * k / 7)) := by
        refine Finset.sum_le_sum fun root _ => ?_
        refine (measure_biUnion_finset_le _ _).trans ?_
        exact Finset.sum_le_sum fun m hm =>
          hmstep root m (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))
    _ = ∑ _root ∈ roots, ENNReal.ofReal (∑ m ∈ Finset.range (n + 1), (Sh.card : ℝ) ^ m *
          Real.exp (-(200 * (p + n * k) / 28) + 2 * m * k / 7)) := by
        refine Finset.sum_congr rfl fun root _ => ?_
        rw [ENNReal.ofReal_sum_of_nonneg]
        intro m _
        positivity
    _ ≤ ∑ _root ∈ roots, ENNReal.ofReal (Real.exp (-p)) := by
        refine Finset.sum_le_sum fun root _ => ENNReal.ofReal_le_ofReal ?_
        exact sum_bound n h p (Sh.card : ℝ) (by linarith) (Nat.cast_nonneg _)
          (by exact_mod_cast hcard)
    _ = ENNReal.ofReal (roots.card * Real.exp (-p)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]

/-- (18.9) [re:diagonal], square-sum part: for independent centred Gaussians of variance
`≤ 1/M`, outside probability `|roots| e^{−p}` every partial chain of at most `n` moves has
`Σ_b Σ_{z∈Q_b} V_z² ≤ C_*(p + n(h+1)²)/M`. -/
theorem diagonal_sq : ∃ Cs : ℝ, 0 < Cs ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (M p : ℝ) (n h : ℕ) (σ : ℤ) (roots : Finset (ℤ × ℤ))
    (V : ℤ × ℤ → Ω → ℝ) (v : ℤ × ℤ → NNReal), 1 < M → 1 ≤ p → 1 ≤ h →
    (σ = 1 ∨ σ = -1) → iIndepFun V μ →
    (∀ z, HasLaw (V z) (gaussianReal 0 (v z)) μ) → (∀ z, (v z : ℝ) ≤ 1 / M) →
    μ {ω | ∃ root ∈ roots, ∃ m ≤ n, ∃ step : Fin m → ℤ × ℤ, (∀ i, ForwardStep h (step i)) ∧
      Cs * (p + n * ((h : ℝ) + 1) ^ 2) / M <
        ∑ b, ∑ z ∈ fwdSq h σ (chainPt root σ step b), V z ω ^ 2} ≤
      ENNReal.ofReal (roots.card * Real.exp (-p)) := by
  refine ⟨200, by norm_num, ?_⟩
  intro Ω _ μ _ M p n h σ roots V v hM hp hh hσ hind hlaw hv
  have hae : ∀ z, AEMeasurable (V z) μ := fun z => (hlaw z).aemeasurable
  set W : ℤ × ℤ → Ω → ℝ := fun z => (hae z).mk (V z) with hW
  have hWm : ∀ z, Measurable (W z) := fun z => (hae z).measurable_mk
  have hVW : ∀ z, V z =ᵐ[μ] W z := fun z => (hae z).ae_eq_mk
  have hindW : iIndepFun W μ := (iIndepFun_congr hVW).1 hind
  have hlawW : ∀ z, μ.map (W z) = gaussianReal 0 (v z) := fun z => by
    rw [← (hlaw z).map_eq]; exact Measure.map_congr (hVW z).symm
  have hall : ∀ᵐ ω ∂μ, ∀ z, V z ω = W z ω := ae_all_iff.2 hVW
  refine le_trans (measure_mono_ae ?_)
    (diagonal_sq_meas μ M p n h σ roots W v hWm hM hp hh hσ hindW hlawW hv)
  filter_upwards [hall] with ω hω hmem
  obtain ⟨root, hroot, m, hm, step, hst, hlt⟩ := hmem
  refine ⟨root, hroot, m, hm, step, hst, ?_⟩
  refine lt_of_lt_of_eq hlt ?_
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun z _ => ?_
  rw [hω z]

end Anderson2D.Unif
