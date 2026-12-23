module

public import Anderson2D.Free.Oscillatory
public import Mathlib.Analysis.Calculus.ImplicitFunction.Bivariate
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Fourier decay of a chart near a curved level set

The level curvature of a function of two variables, and the bound (12.5) on the Fourier
transform of `χ/(f − λ − i/𝓡)` over the square when the level curvature of `f` is bounded below
near the level `λ`.
-/

@[expose] public section

open scoped Real
open Filter Topology MeasureTheory

noncomputable section

namespace Anderson2D.Free


/-- The level curvature `f_XX f_Z² − 2 f_XZ f_X f_Z + f_ZZ f_X²` of a function of `(X, Z)` in
the proof of Lemma 4 [fr:kernel]. -/
def levelCurvature (f : ℝ × ℝ → ℝ) (P : ℝ × ℝ) : ℝ :=
  let d1 : ℝ × ℝ → ℝ := fun v => fderiv ℝ f P v
  let d2 : ℝ × ℝ → ℝ × ℝ → ℝ := fun v w => fderiv ℝ (fun Q => fderiv ℝ f Q v) P w
  d2 (1, 0) (1, 0) * d1 (0, 1) ^ 2 - 2 * d2 (1, 0) (0, 1) * d1 (1, 0) * d1 (0, 1) +
    d2 (0, 1) (0, 1) * d1 (1, 0) ^ 2

/-! ### One-dimensional tools -/

/-- `‖e^{iθ}‖ = 1` for real `θ`. -/
private theorem chart_norm_exp (θ : ℝ) : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ

/-- An integral over `ℝ` of a function vanishing off `[p, q]` is the integral over `[p, q]`. -/
private theorem chart_integral_eq_interval {g : ℝ → ℂ} {p q : ℝ} (hpq : p ≤ q)
    (hg : ∀ x ∉ Set.Icc p q, g x = 0) : ∫ x, g x = ∫ x in p..q, g x := by
  rw [intervalIntegral.integral_of_le hpq, ← integral_Icc_eq_integral_Ioc,
    setIntegral_eq_integral_of_forall_compl_eq_zero hg]

/-- `4^{−1/2} = 1/2`. -/
private theorem chart_four_rpow : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
  rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

/-- The second-derivative test together with the trivial bound: an amplitude `A` vanishing off
`[p, q]` with `|A|, |A'| ≤ m` there gives `|∫ e^{iφ} A| ≤ C (1 + q − p) m (1 + κ)^{−1/2}`
when `|φ''| ≥ κ ≥ 0` on `[p, q]`. -/
private theorem chart_osc : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (φ : ℝ → ℝ) (A A' : ℝ → ℂ) (p q κ m : ℝ),
    p ≤ q → 0 ≤ κ → ContDiff ℝ 2 φ → ContDiff ℝ 1 A →
    (∀ x ∈ Set.Icc p q, κ ≤ |deriv (deriv φ) x|) → (∀ x ∉ Set.Icc p q, A x = 0) →
    (∀ x ∈ Set.Icc p q, HasDerivAt A (A' x) x ∧ ‖A x‖ ≤ m ∧ ‖A' x‖ ≤ m) →
    ‖∫ x, Complex.exp (Complex.I * (φ x : ℂ)) * A x‖ ≤
      C₀ * (1 + (q - p)) * m * (1 + κ) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨C, hC, hsdt⟩ := oscillatory_second_deriv_le
  refine ⟨2 * (C + 1), by positivity, fun φ A A' p q κ m hpq hκ hφ hA h2 h0 hb => ?_⟩
  have hm : 0 ≤ m := (norm_nonneg _).trans (hb p ⟨le_rfl, hpq⟩).2.1
  rw [chart_integral_eq_interval hpq (fun x hx => by simp [h0 x hx])]
  have hder : ∀ x ∈ Set.Icc p q, deriv A x = A' x := fun x hx => (hb x hx).1.deriv
  have hint : ∫ x in p..q, ‖deriv A x‖ ≤ (q - p) * m := by
    calc ∫ x in p..q, ‖deriv A x‖ ≤ ∫ x in p..q, m := by
          refine intervalIntegral.integral_mono_on hpq ?_ ?_ (fun x hx => ?_)
          · exact (hA.continuous_deriv le_rfl).norm.intervalIntegrable _ _
          · exact intervalIntegrable_const
          · rw [hder x hx]; exact (hb x hx).2.2
      _ = (q - p) * m := by simp
  have h1 : ‖∫ x in p..q, Complex.exp (Complex.I * (φ x : ℂ)) * A x‖ ≤ (q - p) * m := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := p) (b := q) (C := m)
      (f := fun x => Complex.exp (Complex.I * (φ x : ℂ)) * A x) (fun x hx => by
        rw [Set.uIoc_of_le hpq] at hx
        rw [norm_mul, chart_norm_exp, one_mul]; exact (hb x (Set.Ioc_subset_Icc_self hx)).2.1)
    rwa [abs_of_nonneg (sub_nonneg.mpr hpq), mul_comm] at this
  have hqp : 0 ≤ q - p := sub_nonneg.mpr hpq
  have hpos : 0 < (1 + κ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
  rcases le_or_gt κ 1 with hle | hlt
  · have hhalf : 1 / 2 ≤ (1 + κ) ^ (-(1 / 2 : ℝ)) := by
      calc (1 / 2 : ℝ) = (4 : ℝ) ^ (-(1 / 2 : ℝ)) := chart_four_rpow.symm
        _ ≤ _ := Real.rpow_le_rpow_of_nonpos (z := -(1 / 2 : ℝ)) (by linarith) (by linarith)
          (by norm_num)
    refine h1.trans ?_
    have : (q - p) * m ≤ (1 + (q - p)) * m := by nlinarith
    have h2 : (1 + (q - p)) * m * 1 ≤ (1 + (q - p)) * m * (2 * (1 + κ) ^ (-(1 / 2 : ℝ))) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + (q - p)) hm) hpos.le]
  · have hκ0 : 0 < κ := by linarith
    have hκp : 0 ≤ κ ^ (-(1 / 2 : ℝ)) := (Real.rpow_pos_of_pos hκ0 _).le
    have hcmp : κ ^ (-(1 / 2 : ℝ)) ≤ 2 * (1 + κ) ^ (-(1 / 2 : ℝ)) := by
      have e : (4 * κ) ^ (-(1 / 2 : ℝ)) = 1 / 2 * κ ^ (-(1 / 2 : ℝ)) := by
        rw [Real.mul_rpow (by norm_num) hκ0.le, chart_four_rpow]
      have : (4 * κ) ^ (-(1 / 2 : ℝ)) ≤ (1 + κ) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (z := -(1 / 2 : ℝ)) (by linarith) (by linarith)
          (by norm_num)
      linarith
    have h2' := hsdt φ A p q κ hpq hκ0 hφ hA h2
    calc _ ≤ C * κ ^ (-(1 / 2 : ℝ)) * (‖A q‖ + ∫ x in p..q, ‖deriv A x‖) := h2'
      _ ≤ C * κ ^ (-(1 / 2 : ℝ)) * (m + (q - p) * m) := by
          gcongr; exact (hb q ⟨hpq, le_rfl⟩).2.1
      _ ≤ C * (2 * (1 + κ) ^ (-(1 / 2 : ℝ))) * (m + (q - p) * m) := by gcongr
      _ ≤ 2 * (C + 1) * (1 + (q - p)) * m * (1 + κ) ^ (-(1 / 2 : ℝ)) := by
          have : 0 ≤ (1 + κ) ^ (-(1 / 2 : ℝ)) * (m + (q - p) * m) := by positivity
          nlinarith

/-! ### Derivative bounds along a fibre -/

/-- Product rule with bounds `|g|, |g'| ≤ A T^k` and `|u|, |u'| ≤ A' T^l` on a set. -/
private theorem chart_sym_mul {s : Set ℝ} {k l : ℕ} {A A' T : ℝ} {g u : ℝ → ℂ}
    (hg : ∃ g' : ℝ → ℂ, ∀ x ∈ s, HasDerivAt g (g' x) x ∧ ‖g x‖ ≤ A * T ^ k ∧
      ‖g' x‖ ≤ A * T ^ k)
    (hu : ∃ u' : ℝ → ℂ, ∀ x ∈ s, HasDerivAt u (u' x) x ∧ ‖u x‖ ≤ A' * T ^ l ∧
      ‖u' x‖ ≤ A' * T ^ l) :
    ∃ h' : ℝ → ℂ, ∀ x ∈ s, HasDerivAt (fun y => g y * u y) (h' x) x ∧
      ‖g x * u x‖ ≤ 2 * A * A' * T ^ (k + l) ∧ ‖h' x‖ ≤ 2 * A * A' * T ^ (k + l) := by
  obtain ⟨g', hg⟩ := hg
  obtain ⟨u', hu⟩ := hu
  refine ⟨fun x => g' x * u x + g x * u' x, fun x hx => ⟨(hg x hx).1.mul (hu x hx).1, ?_, ?_⟩⟩
  · obtain ⟨-, a1, a2⟩ := hg x hx
    obtain ⟨-, b1, b2⟩ := hu x hx
    have hA : 0 ≤ A * T ^ k := (norm_nonneg _).trans a1
    have hA' : 0 ≤ A' * T ^ l := (norm_nonneg _).trans b1
    rw [norm_mul, pow_add]
    have := mul_le_mul a1 b1 (norm_nonneg _) hA
    nlinarith
  · obtain ⟨-, a1, a2⟩ := hg x hx
    obtain ⟨-, b1, b2⟩ := hu x hx
    have hA : 0 ≤ A * T ^ k := (norm_nonneg _).trans a1
    have hA' : 0 ≤ A' * T ^ l := (norm_nonneg _).trans b1
    rw [pow_add]
    calc ‖g' x * u x + g x * u' x‖ ≤ ‖g' x‖ * ‖u x‖ + ‖g x‖ * ‖u' x‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
      _ ≤ (A * T ^ k) * (A' * T ^ l) + (A * T ^ k) * (A' * T ^ l) := by
          gcongr
      _ = 2 * A * A' * (T ^ k * T ^ l) := by ring

/-- Sum rule with bounds of the same order. -/
private theorem chart_sym_add {s : Set ℝ} {k : ℕ} {A A' T : ℝ} {g u : ℝ → ℂ}
    (hg : ∃ g' : ℝ → ℂ, ∀ x ∈ s, HasDerivAt g (g' x) x ∧ ‖g x‖ ≤ A * T ^ k ∧
      ‖g' x‖ ≤ A * T ^ k)
    (hu : ∃ u' : ℝ → ℂ, ∀ x ∈ s, HasDerivAt u (u' x) x ∧ ‖u x‖ ≤ A' * T ^ k ∧
      ‖u' x‖ ≤ A' * T ^ k) :
    ∃ h' : ℝ → ℂ, ∀ x ∈ s, HasDerivAt (fun y => g y + u y) (h' x) x ∧
      ‖g x + u x‖ ≤ (A + A') * T ^ k ∧ ‖h' x‖ ≤ (A + A') * T ^ k := by
  obtain ⟨g', hg⟩ := hg
  obtain ⟨u', hu⟩ := hu
  refine ⟨fun x => g' x + u' x, fun x hx => ⟨(hg x hx).1.add (hu x hx).1, ?_, ?_⟩⟩
  · rw [add_mul]; exact (norm_add_le _ _).trans (add_le_add (hg x hx).2.1 (hu x hx).2.1)
  · rw [add_mul]; exact (norm_add_le _ _).trans (add_le_add (hg x hx).2.2 (hu x hx).2.2)

/-- Multiplication by a constant. -/
private theorem chart_sym_const {s : Set ℝ} {k : ℕ} {A T : ℝ} {g : ℝ → ℂ} (a : ℂ)
    (hg : ∃ g' : ℝ → ℂ, ∀ x ∈ s, HasDerivAt g (g' x) x ∧ ‖g x‖ ≤ A * T ^ k ∧
      ‖g' x‖ ≤ A * T ^ k) :
    ∃ h' : ℝ → ℂ, ∀ x ∈ s, HasDerivAt (fun y => a * g y) (h' x) x ∧
      ‖a * g x‖ ≤ (‖a‖ * A) * T ^ k ∧ ‖h' x‖ ≤ (‖a‖ * A) * T ^ k := by
  obtain ⟨g', hg⟩ := hg
  refine ⟨fun x => a * g' x, fun x hx => ⟨(hg x hx).1.const_mul a, ?_, ?_⟩⟩
  · rw [norm_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hg x hx).2.1 (norm_nonneg _)
  · rw [norm_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hg x hx).2.2 (norm_nonneg _)

/-- Raising the order: `A T^k ≤ (A L) T^{k+1}` when `1 ≤ L T` and `A ≥ 0`. -/
private theorem chart_sym_lift {s : Set ℝ} {k : ℕ} {A T L : ℝ} {g : ℝ → ℂ}
    (hA : 0 ≤ A) (hT : 0 ≤ T) (hL : 1 ≤ L * T)
    (hg : ∃ g' : ℝ → ℂ, ∀ x ∈ s, HasDerivAt g (g' x) x ∧ ‖g x‖ ≤ A * T ^ k ∧
      ‖g' x‖ ≤ A * T ^ k) :
    ∃ g' : ℝ → ℂ, ∀ x ∈ s, HasDerivAt g (g' x) x ∧ ‖g x‖ ≤ (A * L) * T ^ (k + 1) ∧
      ‖g' x‖ ≤ (A * L) * T ^ (k + 1) := by
  obtain ⟨g', hg⟩ := hg
  have h : A * T ^ k ≤ (A * L) * T ^ (k + 1) := by
    have : A * T ^ k * 1 ≤ A * T ^ k * (L * T) :=
      mul_le_mul_of_nonneg_left hL (by positivity)
    calc A * T ^ k = A * T ^ k * 1 := (mul_one _).symm
      _ ≤ A * T ^ k * (L * T) := this
      _ = (A * L) * T ^ (k + 1) := by ring
  exact ⟨g', fun x hx => ⟨(hg x hx).1, (hg x hx).2.1.trans h, (hg x hx).2.2.trans h⟩⟩

/-- A real `C¹` function of `(X, σ)`, restricted to the fibre `σ` and viewed in `ℂ`, with its
value and gradient bounded by `M` on a set of `X`. -/
private theorem chart_sym_fun {s : Set ℝ} {M T σ : ℝ} {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 u)
    (hb : ∀ x ∈ s, |u (x, σ)| ≤ M ∧ ‖fderiv ℝ u (x, σ)‖ ≤ M) :
    ∃ g' : ℝ → ℂ, ∀ x ∈ s, HasDerivAt (fun y => (u (y, σ) : ℂ)) (g' x) x ∧
      ‖(u (x, σ) : ℂ)‖ ≤ M * T ^ 0 ∧ ‖g' x‖ ≤ M * T ^ 0 := by
  have hd : Differentiable ℝ u := hu.differentiable one_ne_zero
  refine ⟨fun x => ((fderiv ℝ u (x, σ) (1, 0) : ℝ) : ℂ), fun x hx => ⟨?_, ?_, ?_⟩⟩
  · have h1 : HasDerivAt (fun y : ℝ => (y, σ)) ((1 : ℝ), (0 : ℝ)) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x σ)
    exact ((hd (x, σ)).hasFDerivAt.comp_hasDerivAt x h1).ofReal_comp
  · rw [pow_zero, mul_one, Complex.norm_real, Real.norm_eq_abs]; exact (hb x hx).1
  · rw [pow_zero, mul_one, Complex.norm_real, Real.norm_eq_abs]
    refine ((fderiv ℝ u (x, σ)).le_opNorm ((1 : ℝ), (0 : ℝ))).trans ?_
    have : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
    rw [this, mul_one]; exact (hb x hx).2

/-- `|z − iε| ≥ min(γ, 1)(|σ| + ε)/√2` when `|z| ≥ γ|σ|`, `ε > 0`. -/
private theorem chart_denom_ge {z σ γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε) (hz : γ * |σ| ≤ |z|) :
    min γ 1 * (|σ| + ε) ≤ √2 * ‖(z : ℂ) - Complex.I * ε‖ := by
  have hm : 0 < min γ 1 := lt_min hγ one_pos
  have hm1 : min γ 1 ≤ 1 := min_le_right _ _
  have hmγ : min γ 1 ≤ γ := min_le_left _ _
  have hn : ‖(z : ℂ) - Complex.I * ε‖ = √(z ^ 2 + ε ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]; congr 1; simp; ring
  rw [hn, ← Real.sqrt_mul (by norm_num)]
  apply Real.le_sqrt_of_sq_le
  have h1 : (min γ 1 * |σ|) ^ 2 ≤ z ^ 2 := by
    have : min γ 1 * |σ| ≤ |z| := (mul_le_mul_of_nonneg_right hmγ (abs_nonneg _)).trans hz
    nlinarith [abs_nonneg σ, sq_abs z, mul_nonneg hm.le (abs_nonneg σ)]
  have h2 : (min γ 1 * ε) ^ 2 ≤ ε ^ 2 := by
    have : min γ 1 * ε ≤ ε := by nlinarith
    nlinarith [mul_nonneg hm.le hε.le]
  nlinarith [sq_nonneg (min γ 1 * |σ| - min γ 1 * ε)]

/-- `z − iε ≠ 0` for real `z` and `ε > 0`. -/
private theorem chart_sub_I_ne {z ε : ℝ} (hε : 0 < ε) : (z : ℂ) - Complex.I * ε ≠ 0 := by
  intro h; have := congrArg Complex.im h; simp at this; exact hε.ne' this

/-- The inverse `(G − iε)^{−1}` of a real function with `|G| ≥ γ|σ|` and `|G'| ≤ M|σ|` has value
and derivative at most `A (|σ| + ε)^{−1}`. -/
private theorem chart_sym_inv {s : Set ℝ} {G G' : ℝ → ℝ} {γ ε σ M : ℝ}
    (_hne : ∀ x ∈ s, (G x : ℂ) - Complex.I * ε ≠ 0) (hγ : 0 < γ) (hε : 0 < ε) (hM : 0 ≤ M)
    (hG : ∀ x ∈ s, HasDerivAt G (G' x) x ∧ γ * |σ| ≤ |G x| ∧ |G' x| ≤ M * |σ|) :
    ∃ g' : ℝ → ℂ, ∀ x ∈ s, HasDerivAt (fun y => ((G y : ℂ) - Complex.I * ε)⁻¹) (g' x) x ∧
      ‖((G x : ℂ) - Complex.I * ε)⁻¹‖ ≤
        (√2 / min γ 1 + M * (√2 / min γ 1) ^ 2) * (|σ| + ε)⁻¹ ^ 1 ∧
      ‖g' x‖ ≤ (√2 / min γ 1 + M * (√2 / min γ 1) ^ 2) * (|σ| + ε)⁻¹ ^ 1 := by
  have hm : 0 < min γ 1 := lt_min hγ one_pos
  set K := √2 / min γ 1 with hK
  have hK0 : 0 ≤ K := by positivity
  have hT : 0 < |σ| + ε := by positivity
  set T := (|σ| + ε)⁻¹ with hT_def
  have hT0 : 0 < T := inv_pos.mpr hT
  have hσT : |σ| * T ≤ 1 := by
    rw [hT_def, ← div_eq_mul_inv, div_le_one hT]; linarith
  refine ⟨fun x => -((G' x : ℂ)) / ((G x : ℂ) - Complex.I * ε) ^ 2, fun x hx => ?_⟩
  obtain ⟨hd, hlow, hup⟩ := hG x hx
  have hz : (G x : ℂ) - Complex.I * ε ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    exact hε.ne' this
  have hzn : 0 < ‖(G x : ℂ) - Complex.I * ε‖ := norm_pos_iff.mpr hz
  have hge := chart_denom_ge hγ hε hlow
  have hinv : ‖(G x : ℂ) - Complex.I * ε‖⁻¹ ≤ K * T := by
    have hKT : K * T = √2 / (min γ 1 * (|σ| + ε)) := by rw [hK, hT_def]; field_simp
    rw [hKT, le_div_iff₀ (by positivity)]
    calc ‖(G x : ℂ) - Complex.I * ε‖⁻¹ * (min γ 1 * (|σ| + ε))
        ≤ ‖(G x : ℂ) - Complex.I * ε‖⁻¹ * (√2 * ‖(G x : ℂ) - Complex.I * ε‖) :=
          mul_le_mul_of_nonneg_left hge (by positivity)
      _ = √2 := by field_simp
  have hA : K * T ≤ (K + M * K ^ 2) * T := by
    have : 0 ≤ M * K ^ 2 * T := by positivity
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · have h1 : HasDerivAt (fun y => (G y : ℂ) - Complex.I * ε) (G' x : ℂ) x := by
      simpa using hd.ofReal_comp.sub_const (Complex.I * ε)
    exact h1.inv hz
  · rw [norm_inv, pow_one]; exact hinv.trans hA
  · rw [norm_div, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_inv,
      ← inv_pow, pow_one]
    have h2 : (‖(G x : ℂ) - Complex.I * ε‖⁻¹) ^ 2 ≤ (K * T) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hinv 2
    calc |G' x| * (‖(G x : ℂ) - Complex.I * ε‖⁻¹) ^ 2 ≤ (M * |σ|) * (K * T) ^ 2 := by
          gcongr
      _ = M * K ^ 2 * T * (|σ| * T) := by ring
      _ ≤ M * K ^ 2 * T * 1 := by gcongr
      _ ≤ (K + M * K ^ 2) * T := by nlinarith

/-- One integration by parts against `e^{iζt}`, `ζ ≠ 0`, for a `C¹` function vanishing for
`|t| ≥ L`. -/
private theorem chart_ibp {g g' : ℝ → ℂ} {L ζ : ℝ} (hL : 0 < L) (hζ : ζ ≠ 0)
    (hg : ∀ t, HasDerivAt g (g' t) t) (hg' : Continuous g') (h0 : ∀ t, L ≤ |t| → g t = 0) :
    ∫ t, Complex.exp (Complex.I * ((ζ * t : ℝ) : ℂ)) * g t =
      -(Complex.I * ζ)⁻¹ * ∫ t, Complex.exp (Complex.I * ((ζ * t : ℝ) : ℂ)) * g' t := by
  have hIζ : Complex.I * (ζ : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hζ)
  have hg'0 : ∀ t ∉ Set.Icc (-L) L, g' t = 0 := by
    intro t ht
    have hlt : L < |t| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with ht | ht
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have hev : g =ᶠ[𝓝 t] fun _ => (0 : ℂ) := by
      have : {y : ℝ | L < |y|} ∈ 𝓝 t :=
        (isOpen_lt continuous_const continuous_abs).mem_nhds hlt
      filter_upwards [this] with y hy using h0 y hy.le
    have h1 : HasDerivAt g 0 t := by
      have := (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq hev
      exact this
    exact (hg t).unique h1
  have hgL : ∀ t ∉ Set.Icc (-L) L, g t = 0 := by
    intro t ht
    apply h0
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with ht | ht
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have hLL : -L ≤ L := by linarith
  rw [chart_integral_eq_interval hLL (fun t ht => by simp [hgL t ht]),
    chart_integral_eq_interval hLL (fun t ht => by simp [hg'0 t ht])]
  set e : ℝ → ℂ := fun t => Complex.exp (Complex.I * ((ζ * t : ℝ) : ℂ)) with he
  have hed : ∀ t, HasDerivAt e (e t * (Complex.I * (ζ : ℂ))) t := by
    intro t
    have h1 : HasDerivAt (fun y : ℝ => ζ * y) ζ t := by
      simpa using (hasDerivAt_id t).const_mul ζ
    exact (h1.ofReal_comp.const_mul Complex.I).cexp.congr_deriv (by simp [e])
  have hec : Continuous e := by simp only [e]; fun_prop
  set v : ℝ → ℂ := fun t => (Complex.I * (ζ : ℂ))⁻¹ * e t with hv
  have hζc : (ζ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hζ
  have hvd : ∀ t, HasDerivAt v (e t) t := fun t => by
    have := (hed t).const_mul (Complex.I * (ζ : ℂ))⁻¹
    convert this using 1
    field_simp
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := -L) (b := L) (fun t _ => hg t) (fun t _ => hvd t)
    (hg'.intervalIntegrable _ _) (hec.intervalIntegrable (-L) L)
  have h1 : g L = 0 := h0 L (by rw [abs_of_pos hL])
  have hm1 : g (-L) = 0 := h0 (-L) (by rw [abs_neg, abs_of_pos hL])
  calc ∫ t in (-L)..L, e t * g t = ∫ t in (-L)..L, g t * e t := by
        congr 1; funext t; ring
    _ = -∫ t in (-L)..L, g' t * v t := by
        rw [hibp, h1, hm1]; ring
    _ = -(Complex.I * ζ)⁻¹ * ∫ t in (-L)..L, e t * g' t := by
        rw [neg_mul, ← intervalIntegral.integral_const_mul]
        congr 2; funext t; simp only [v]; ring

/-- `∫_{−ρ}^{ρ} (|σ| + ε)^{−3} dσ ≤ ε^{−2}`. -/
private theorem chart_integral_cube {ρ ε : ℝ} (hρ : 0 ≤ ρ) (hε : 0 < ε) :
    ∫ σ in (-ρ)..ρ, (|σ| + ε)⁻¹ ^ 3 ≤ ε⁻¹ ^ 2 := by
  have hc : Continuous fun σ : ℝ => (|σ| + ε)⁻¹ ^ 3 := by
    have : ∀ σ : ℝ, |σ| + ε ≠ 0 := fun σ => by positivity
    fun_prop (disch := exact this _)
  have hsplit : ∫ σ in (-ρ)..ρ, (|σ| + ε)⁻¹ ^ 3 =
      (∫ σ in (-ρ)..0, (|σ| + ε)⁻¹ ^ 3) + ∫ σ in (0 : ℝ)..ρ, (|σ| + ε)⁻¹ ^ 3 :=
    (intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)).symm
  have hneg : ∫ σ in (-ρ)..0, (|σ| + ε)⁻¹ ^ 3 = ∫ σ in (0 : ℝ)..ρ, (|σ| + ε)⁻¹ ^ 3 := by
    have := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := ρ)
      (fun σ : ℝ => (|σ| + ε)⁻¹ ^ 3)
    simp only [abs_neg, neg_zero] at this
    exact this.symm
  have hpos : ∫ σ in (0 : ℝ)..ρ, (|σ| + ε)⁻¹ ^ 3 = (ε⁻¹ ^ 2 - (ρ + ε)⁻¹ ^ 2) / 2 := by
    have hd : ∀ σ ∈ Set.uIcc (0 : ℝ) ρ,
        HasDerivAt (fun y : ℝ => -((y + ε)⁻¹ ^ 2) / 2) ((|σ| + ε)⁻¹ ^ 3) σ := by
      intro σ hσ
      rw [Set.uIcc_of_le hρ] at hσ
      have hne : σ + ε ≠ 0 := by linarith [hσ.1]
      have h1 : HasDerivAt (fun y : ℝ => (y + ε)⁻¹) (-1 / (σ + ε) ^ 2) σ :=
        ((hasDerivAt_id' σ).add_const ε).inv hne
      have h2 := ((h1.pow 2).neg).div_const 2
      convert h2 using 1
      rw [abs_of_nonneg hσ.1]
      norm_num
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
    simp only [zero_add]
    ring
  rw [hsplit, hneg, hpos]
  have : 0 ≤ (ρ + ε)⁻¹ ^ 2 := by positivity
  linarith

/-- The frozen fraction against a Gaussian:
`∫ e^{iζσ} e^{−σ²} (σβ − iε)^{−1} dσ = (i√π/β) ∫_0^∞ e^{−εs/β} e^{−(s − ζ)²/4} ds`. -/
private theorem chart_frozen_inner {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) (ζ : ℝ) :
    ∫ σ : ℝ, Complex.exp (Complex.I * ((ζ * σ : ℝ) : ℂ)) * (Real.exp (-σ ^ 2) : ℂ) *
        (((σ * β : ℝ) : ℂ) - Complex.I * ε)⁻¹ =
      Complex.I * ((√π / β : ℝ) : ℂ) * ∫ s in Set.Ioi (0 : ℝ),
        ((Real.exp (-(ε / β) * s) * Real.exp (-(s - ζ) ^ 2 / 4) : ℝ) : ℂ) := by
  have hεβ : 0 < ε / β := div_pos hε hβ
  -- the Laplace representation of the fraction
  have hlap : ∀ σ : ℝ, (((σ * β : ℝ) : ℂ) - Complex.I * ε)⁻¹ =
      Complex.I * ((β : ℂ))⁻¹ * ∫ s in Set.Ioi (0 : ℝ),
        Complex.exp (-((ε / β : ℝ) + Complex.I * σ) * s) := by
    intro σ
    have hre : (-((ε / β : ℝ) + Complex.I * σ)).re < 0 := by simp; exact hεβ
    have hne : ((ε / β : ℝ) : ℂ) + Complex.I * σ ≠ 0 := by
      have hre' : (((ε / β : ℝ) : ℂ) + Complex.I * σ).re = ε / β := by
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          Complex.I_im, Complex.ofReal_im, zero_mul, one_mul, sub_zero, add_zero]
      intro h; rw [h, Complex.zero_re] at hre'; exact hεβ.ne' hre'.symm
    have hne2 : ((σ * β : ℝ) : ℂ) - Complex.I * ε ≠ 0 := by
      intro h; have := congrArg Complex.im h; simp at this; exact hε.ne' this
    have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
    have hint : ∫ s in Set.Ioi (0 : ℝ), Complex.exp (-(((ε / β : ℝ) : ℂ) + Complex.I * σ) * s) =
        (((ε / β : ℝ) : ℂ) + Complex.I * σ)⁻¹ := by
      rw [integral_exp_mul_complex_Ioi hre 0]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      field_simp
    have hx : (β : ℂ) * (((ε / β : ℝ) : ℂ) + Complex.I * σ) =
        Complex.I * (((σ * β : ℝ) : ℂ) - Complex.I * ε) := by
      push_cast
      field_simp
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hint, mul_assoc, ← mul_inv, hx, mul_inv, ← mul_assoc, mul_inv_cancel₀ Complex.I_ne_zero,
      one_mul]
  -- integrability on the product
  set H : ℝ → ℝ → ℂ := fun σ s => Complex.exp (Complex.I * ((ζ * σ : ℝ) : ℂ)) *
    (Real.exp (-σ ^ 2) : ℂ) * Complex.exp (-((ε / β : ℝ) + Complex.I * σ) * s) with hH
  have hHint : Integrable (Function.uncurry H) (volume.prod (volume.restrict (Set.Ioi 0))) := by
    have h1 : Integrable (fun σ : ℝ => Real.exp (-1 * σ ^ 2)) :=
      integrable_exp_neg_mul_sq one_pos
    have h2 : Integrable (fun s : ℝ => Real.exp (-(ε / β) * s))
        (volume.restrict (Set.Ioi 0)) := exp_neg_integrableOn_Ioi 0 hεβ
    refine (h1.mul_prod h2).mono' ?_ ?_
    · exact (by simp only [H]; fun_prop :
        Continuous (Function.uncurry H)).aestronglyMeasurable
    · filter_upwards with z
      obtain ⟨σ, s⟩ := z
      have hre2 : (-(((ε / β : ℝ) : ℂ) + Complex.I * σ) * (s : ℂ)).re = -(ε / β) * s := by
        simp [Complex.mul_re]
      simp only [Function.uncurry, H]
      rw [norm_mul, norm_mul, chart_norm_exp, one_mul, Complex.norm_exp, hre2, Complex.norm_real,
        Real.norm_eq_abs, Real.abs_exp, neg_one_mul]
  -- the Gaussian
  have hgauss : ∀ s : ℝ, ∫ σ : ℝ, Complex.exp (-1 * (σ : ℂ) ^ 2 +
      (Complex.I * ((ζ - s : ℝ) : ℂ)) * σ + 0) = ((√π * Real.exp (-(s - ζ) ^ 2 / 4) : ℝ) : ℂ) := by
    intro s
    rw [integral_cexp_quadratic (by simp) _ _]
    have hpi : ((π : ℂ) / -(-1 : ℂ)) ^ (1 / 2 : ℂ) = ((√π : ℝ) : ℂ) := by
      rw [neg_neg, div_one, Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
      push_cast; ring_nf
    rw [hpi]
    push_cast
    congr 1
    congr 1
    ring_nf
    simp only [Complex.I_sq]
    ring
  calc ∫ σ : ℝ, Complex.exp (Complex.I * ((ζ * σ : ℝ) : ℂ)) * (Real.exp (-σ ^ 2) : ℂ) *
        (((σ * β : ℝ) : ℂ) - Complex.I * ε)⁻¹
      = ∫ σ : ℝ, Complex.I * ((β : ℂ))⁻¹ * ∫ s in Set.Ioi (0 : ℝ), H σ s := by
        congr 1; funext σ
        rw [hlap σ, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
        congr 1; funext s; simp only [H]; ring
    _ = Complex.I * ((β : ℂ))⁻¹ * ∫ s in Set.Ioi (0 : ℝ), ∫ σ : ℝ, H σ s := by
        rw [integral_const_mul, integral_integral_swap hHint]
    _ = Complex.I * ((β : ℂ))⁻¹ * ∫ s in Set.Ioi (0 : ℝ),
          ((Real.exp (-(ε / β) * s) : ℝ) : ℂ) * ((√π * Real.exp (-(s - ζ) ^ 2 / 4) : ℝ) : ℂ) := by
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioi (fun s _ => ?_)
        rw [← hgauss s, ← integral_const_mul]
        congr 1; funext σ
        simp only [H]
        rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add,
          ← Complex.exp_add]
        congr 1
        push_cast
        ring
    _ = Complex.I * ((√π / β : ℝ) : ℂ) * ∫ s in Set.Ioi (0 : ℝ),
        ((Real.exp (-(ε / β) * s) * Real.exp (-(s - ζ) ^ 2 / 4) : ℝ) : ℂ) := by
        have : ∀ s : ℝ, ((Real.exp (-(ε / β) * s) : ℝ) : ℂ) *
            ((√π * Real.exp (-(s - ζ) ^ 2 / 4) : ℝ) : ℂ) =
            (√π : ℂ) * ((Real.exp (-(ε / β) * s) * Real.exp (-(s - ζ) ^ 2 / 4) : ℝ) : ℂ) := by
          intro s; push_cast; ring
        simp_rw [this, integral_const_mul]
        push_cast
        ring

/-- A real function with value and derivative at most `A` on a set, viewed in `ℂ`. -/
private theorem chart_sym_real {s : Set ℝ} {A T : ℝ} {G G' : ℝ → ℝ}
    (hG : ∀ x ∈ s, HasDerivAt G (G' x) x ∧ |G x| ≤ A ∧ |G' x| ≤ A) :
    ∃ g' : ℝ → ℂ, ∀ x ∈ s, HasDerivAt (fun y => (G y : ℂ)) (g' x) x ∧
      ‖(G x : ℂ)‖ ≤ A * T ^ 0 ∧ ‖g' x‖ ≤ A * T ^ 0 :=
  ⟨fun x => (G' x : ℂ), fun x hx => ⟨(hG x hx).1.ofReal_comp,
    by simpa using (hG x hx).2.1, by simpa using (hG x hx).2.2⟩⟩

/-- The derivative of `X ↦ u(X, σ)` for a differentiable `u` of two variables. -/
private theorem chart_hasDerivAt_fst {u : ℝ × ℝ → ℝ} (hu : Differentiable ℝ u) (x σ : ℝ) :
    HasDerivAt (fun y => u (y, σ)) (fderiv ℝ u (x, σ) (1, 0)) x := by
  have h1 : HasDerivAt (fun y : ℝ => (y, σ)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x σ)
  exact (hu (x, σ)).hasFDerivAt.comp_hasDerivAt x h1

/-- `|L (1, 0)| ≤ ‖L‖` for a linear form on `ℝ × ℝ`. -/
private theorem chart_apply_le (L : ℝ × ℝ →L[ℝ] ℝ) (v : ℝ × ℝ) (hv : ‖v‖ ≤ 1) :
    |L v| ≤ ‖L‖ := by
  rw [← Real.norm_eq_abs]
  exact (L.le_opNorm v).trans (by nlinarith [norm_nonneg L, norm_nonneg v])

/-- The second `σ`-derivative of `c/(F − iε)` along the fibre `σ` has value and `X`-derivative
at most `A (|σ| + ε)^{−3}`. -/
private theorem chart_core_h2 (M γ ρ : ℝ) (hM : 0 ≤ M) (hγ : 0 < γ) (hρ : 0 ≤ ρ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (s : Set ℝ) (c cσ cσσ F Fσ Fσσ : ℝ × ℝ → ℝ) (ε σ : ℝ) (H : ℝ → ℂ),
    0 < ε → ε ≤ 1 → |σ| ≤ ρ → ContDiff ℝ 1 c → ContDiff ℝ 1 cσ → ContDiff ℝ 1 cσσ →
    ContDiff ℝ 1 F → ContDiff ℝ 1 Fσ → ContDiff ℝ 1 Fσσ →
    (∀ x ∈ s, γ * |σ| ≤ |F (x, σ)| ∧ |fderiv ℝ F (x, σ) (1, 0)| ≤ M * |σ| ∧
      |c (x, σ)| ≤ M ∧ ‖fderiv ℝ c (x, σ)‖ ≤ M ∧ |cσ (x, σ)| ≤ M ∧ ‖fderiv ℝ cσ (x, σ)‖ ≤ M ∧
      |cσσ (x, σ)| ≤ M ∧ ‖fderiv ℝ cσσ (x, σ)‖ ≤ M ∧ |Fσ (x, σ)| ≤ M ∧
      ‖fderiv ℝ Fσ (x, σ)‖ ≤ M ∧ |Fσσ (x, σ)| ≤ M ∧ ‖fderiv ℝ Fσσ (x, σ)‖ ≤ M) →
    (∀ y, H y = (cσσ (y, σ) : ℂ) * ((F (y, σ) : ℂ) - Complex.I * ε)⁻¹ +
        (-2 : ℂ) * ((cσ (y, σ) : ℂ) * ((Fσ (y, σ) : ℂ) * (((F (y, σ) : ℂ) - Complex.I * ε)⁻¹ *
          ((F (y, σ) : ℂ) - Complex.I * ε)⁻¹))) +
        (-1 : ℂ) * ((c (y, σ) : ℂ) * ((Fσσ (y, σ) : ℂ) * (((F (y, σ) : ℂ) - Complex.I * ε)⁻¹ *
          ((F (y, σ) : ℂ) - Complex.I * ε)⁻¹))) +
        (2 : ℂ) * ((c (y, σ) : ℂ) * ((Fσ (y, σ) : ℂ) * ((Fσ (y, σ) : ℂ) *
          (((F (y, σ) : ℂ) - Complex.I * ε)⁻¹ * (((F (y, σ) : ℂ) - Complex.I * ε)⁻¹ *
            ((F (y, σ) : ℂ) - Complex.I * ε)⁻¹)))))) →
    ∃ g' : ℝ → ℂ, ∀ x ∈ s, HasDerivAt H (g' x) x ∧ ‖H x‖ ≤ A * (|σ| + ε)⁻¹ ^ 3 ∧
      ‖g' x‖ ≤ A * (|σ| + ε)⁻¹ ^ 3 := by
  refine ⟨?A, ?hA, fun s c cσ cσσ F Fσ Fσσ ε σ H hε hε1 hσ hc hcσ hcσσ hF hFσ hFσσ hb hH => ?main⟩
  case main =>
    have hT : 0 ≤ (|σ| + ε)⁻¹ := by positivity
    have hL : 1 ≤ (ρ + 1) * (|σ| + ε)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]; linarith
    have bF := chart_sym_inv (s := s) (G := fun y => F (y, σ))
      (G' := fun y => fderiv ℝ F (y, σ) (1, 0)) (fun _ _ => chart_sub_I_ne hε) hγ hε hM
      (fun x hx => ⟨chart_hasDerivAt_fst (hF.differentiable one_ne_zero) x σ, (hb x hx).1,
        (hb x hx).2.1⟩)
    have bc := chart_sym_fun (T := (|σ| + ε)⁻¹) (s := s) (σ := σ) hc
      (fun x hx => ⟨(hb x hx).2.2.1, (hb x hx).2.2.2.1⟩)
    have bcσ := chart_sym_fun (T := (|σ| + ε)⁻¹) (s := s) (σ := σ) hcσ
      (fun x hx => ⟨(hb x hx).2.2.2.2.1, (hb x hx).2.2.2.2.2.1⟩)
    have bcσσ := chart_sym_fun (T := (|σ| + ε)⁻¹) (s := s) (σ := σ) hcσσ
      (fun x hx => ⟨(hb x hx).2.2.2.2.2.2.1, (hb x hx).2.2.2.2.2.2.2.1⟩)
    have bFσ := chart_sym_fun (T := (|σ| + ε)⁻¹) (s := s) (σ := σ) hFσ
      (fun x hx => ⟨(hb x hx).2.2.2.2.2.2.2.2.1, (hb x hx).2.2.2.2.2.2.2.2.2.1⟩)
    have bFσσ := chart_sym_fun (T := (|σ| + ε)⁻¹) (s := s) (σ := σ) hFσσ
      (fun x hx => ⟨(hb x hx).2.2.2.2.2.2.2.2.2.2.1, (hb x hx).2.2.2.2.2.2.2.2.2.2.2⟩)
    have bWW := chart_sym_mul bF bF
    have bWWW := chart_sym_mul bF bWW
    have g1 := chart_sym_lift (by positivity) hT hL
      (chart_sym_lift (by positivity) hT hL (chart_sym_mul bcσσ bF))
    have g2 := chart_sym_lift (by positivity) hT hL
      (chart_sym_const (-2 : ℂ) (chart_sym_mul bcσ (chart_sym_mul bFσ bWW)))
    have g3 := chart_sym_lift (by positivity) hT hL
      (chart_sym_const (-1 : ℂ) (chart_sym_mul bc (chart_sym_mul bFσσ bWW)))
    have g4 := chart_sym_const (2 : ℂ) (chart_sym_mul bc (chart_sym_mul bFσ
      (chart_sym_mul bFσ bWWW)))
    have hfun : H = fun y => (cσσ (y, σ) : ℂ) * ((F (y, σ) : ℂ) - Complex.I * ε)⁻¹ +
        (-2 : ℂ) * ((cσ (y, σ) : ℂ) * ((Fσ (y, σ) : ℂ) * (((F (y, σ) : ℂ) - Complex.I * ε)⁻¹ *
          ((F (y, σ) : ℂ) - Complex.I * ε)⁻¹))) +
        (-1 : ℂ) * ((c (y, σ) : ℂ) * ((Fσσ (y, σ) : ℂ) * (((F (y, σ) : ℂ) - Complex.I * ε)⁻¹ *
          ((F (y, σ) : ℂ) - Complex.I * ε)⁻¹))) +
        (2 : ℂ) * ((c (y, σ) : ℂ) * ((Fσ (y, σ) : ℂ) * ((Fσ (y, σ) : ℂ) *
          (((F (y, σ) : ℂ) - Complex.I * ε)⁻¹ * (((F (y, σ) : ℂ) - Complex.I * ε)⁻¹ *
            ((F (y, σ) : ℂ) - Complex.I * ε)⁻¹))))) := funext hH
    rw [hfun]
    exact chart_sym_add (chart_sym_add (chart_sym_add g1 g2) g3) g4
  case hA => positivity

/-- The remainder `c/(F − iε) − c(·, 0) e^{−σ²}/(σβ − iε)` along the fibre `σ` has value and
`X`-derivative at most `A (1_{|σ| ≤ ρ} + e^{−σ²})`. -/
private theorem chart_core_rem (M γ ρ : ℝ) (hM : 0 ≤ M) (hγ : 0 < γ) (hρ : 0 < ρ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (s : Set ℝ) (c F : ℝ × ℝ → ℝ) (β : ℝ → ℝ) (ε σ : ℝ) (H : ℝ → ℂ),
    0 < ε → ε ≤ 1 → ContDiff ℝ 1 c → ContDiff ℝ 1 F → ContDiff ℝ 1 β → (∀ x, γ ≤ β x) →
    (∀ x ∈ s, |c (x, 0)| ≤ M ∧ |fderiv ℝ c (x, 0) (1, 0)| ≤ M ∧ |deriv β x| ≤ M) →
    (|σ| ≤ ρ → ∀ x ∈ s, γ * |σ| ≤ |F (x, σ)| ∧ |fderiv ℝ F (x, σ) (1, 0)| ≤ M * |σ| ∧
      |c (x, σ) - c (x, 0)| ≤ M * |σ| ∧
      |fderiv ℝ c (x, σ) (1, 0) - fderiv ℝ c (x, 0) (1, 0)| ≤ M * |σ| ∧
      |σ * β x - F (x, σ)| ≤ M * σ ^ 2 ∧
      |σ * deriv β x - fderiv ℝ F (x, σ) (1, 0)| ≤ M * σ ^ 2) →
    (ρ < |σ| → ∀ x, c (x, σ) = 0) →
    (∀ y, H y = (c (y, σ) : ℂ) * ((F (y, σ) : ℂ) - Complex.I * ε)⁻¹ -
      (c (y, 0) : ℂ) * (Real.exp (-σ ^ 2) : ℂ) * (((σ * β y : ℝ) : ℂ) - Complex.I * ε)⁻¹) →
    ∃ g' : ℝ → ℂ, ∀ x ∈ s, HasDerivAt H (g' x) x ∧
      ‖H x‖ ≤ A * (Set.indicator (Set.Icc (-ρ) ρ) (fun _ => (1 : ℝ)) σ + Real.exp (-σ ^ 2)) ∧
      ‖g' x‖ ≤ A * (Set.indicator (Set.Icc (-ρ) ρ) (fun _ => (1 : ℝ)) σ + Real.exp (-σ ^ 2)) := by
  set Aw := √2 / min γ 1 + M * (√2 / min γ 1) ^ 2 with hAw
  have hAw0 : 0 ≤ Aw := by positivity
  refine ⟨2 * (M * (1 + ρ)) * Aw + 2 * M * (2 * M * (2 * Aw * Aw)) + 2 * M * Aw / ρ,
    by positivity, fun s c F β ε σ H hε hε1 hc hF hβ hβγ hb0 hb1 hout hH => ?_⟩
  set T := (|σ| + ε)⁻¹ with hT
  have hT0 : 0 ≤ T := by positivity
  have hσT : |σ| * T ≤ 1 := by
    rw [hT, ← div_eq_mul_inv, div_le_one (by positivity)]; linarith
  set ψ := Real.exp (-σ ^ 2) with hψ
  have hψ0 : 0 < ψ := Real.exp_pos _
  have hψ1 : ψ ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg σ])
  have hψ2 : 1 - ψ ≤ σ ^ 2 := by linarith [Real.add_one_le_exp (-σ ^ 2)]
  have hcd : Differentiable ℝ c := hc.differentiable one_ne_zero
  have hFd : Differentiable ℝ F := hF.differentiable one_ne_zero
  have hβd : Differentiable ℝ β := hβ.differentiable one_ne_zero
  have hβ0 : ∀ x, 0 < β x := fun x => hγ.trans_le (hβγ x)
  have bW0 := chart_sym_inv (s := s) (G := fun y => σ * β y) (G' := fun y => σ * deriv β y)
    (fun _ _ => chart_sub_I_ne hε) hγ hε hM (fun x hx => ⟨(hβd x).hasDerivAt.const_mul σ, by
      show γ * |σ| ≤ |σ * β x|
      rw [abs_mul σ (β x), abs_of_pos (hβ0 x)]
      nlinarith [hβγ x, abs_nonneg σ], by
      show |σ * deriv β x| ≤ M * |σ|
      rw [abs_mul σ (deriv β x)]
      nlinarith [(hb0 x hx).2.2, abs_nonneg σ, abs_nonneg (deriv β x)]⟩)
  have hind1 : |σ| ≤ ρ → Set.indicator (Set.Icc (-ρ) ρ) (fun _ => (1 : ℝ)) σ = 1 := by
    intro h; rw [Set.indicator_of_mem]; exact abs_le.mp h
  have hind0 : 0 ≤ Set.indicator (Set.Icc (-ρ) ρ) (fun _ => (1 : ℝ)) σ :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) _
  by_cases hσρ : |σ| ≤ ρ
  · have hb := hb1 hσρ
    have bC0 := chart_sym_real (T := T) (s := s) (G := fun y => c (y, 0) * ψ)
      (G' := fun y => fderiv ℝ c (y, 0) (1, 0) * ψ) (A := M)
      (fun x hx => ⟨(chart_hasDerivAt_fst hcd x 0).mul_const ψ, by
        rw [abs_mul, abs_of_pos hψ0]
        nlinarith [(hb0 x hx).1, abs_nonneg (c (x, 0))], by
        rw [abs_mul, abs_of_pos hψ0]
        nlinarith [(hb0 x hx).2.1, abs_nonneg (fderiv ℝ c (x, 0) (1, 0))]⟩)
    have bW := chart_sym_inv (s := s) (G := fun y => F (y, σ))
      (G' := fun y => fderiv ℝ F (y, σ) (1, 0)) (fun _ _ => chart_sub_I_ne hε) hγ hε hM
      (fun x hx => ⟨chart_hasDerivAt_fst hFd x σ, (hb x hx).1, (hb x hx).2.1⟩)
    have hσ2 : σ ^ 2 ≤ ρ * |σ| := by
      rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right hσρ (abs_nonneg _)
    have bD := chart_sym_real (T := T) (s := s) (G := fun y => c (y, σ) - c (y, 0) * ψ)
      (G' := fun y => fderiv ℝ c (y, σ) (1, 0) - fderiv ℝ c (y, 0) (1, 0) * ψ)
      (A := M * (1 + ρ) * |σ|)
      (fun x hx => ⟨(chart_hasDerivAt_fst hcd x σ).sub
          ((chart_hasDerivAt_fst hcd x 0).mul_const ψ), by
        have e1 : c (x, σ) - c (x, 0) * ψ = (c (x, σ) - c (x, 0)) + c (x, 0) * (1 - ψ) := by
          ring
        rw [e1]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - ψ)]
        have := (hb x hx).2.2.1
        have := (hb0 x hx).1
        nlinarith [abs_nonneg (c (x, 0)), abs_nonneg σ], by
        have e1 : fderiv ℝ c (x, σ) (1, 0) - fderiv ℝ c (x, 0) (1, 0) * ψ =
            (fderiv ℝ c (x, σ) (1, 0) - fderiv ℝ c (x, 0) (1, 0)) +
              fderiv ℝ c (x, 0) (1, 0) * (1 - ψ) := by ring
        rw [e1]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - ψ)]
        have := (hb x hx).2.2.2.1
        have := (hb0 x hx).2.1
        nlinarith [abs_nonneg (fderiv ℝ c (x, 0) (1, 0)), abs_nonneg σ]⟩)
    have bE := chart_sym_real (T := T) (s := s) (G := fun y => σ * β y - F (y, σ))
      (G' := fun y => σ * deriv β y - fderiv ℝ F (y, σ) (1, 0)) (A := M * σ ^ 2)
      (fun x hx => ⟨((hβd x).hasDerivAt.const_mul σ).sub (chart_hasDerivAt_fst hFd x σ),
        (hb x hx).2.2.2.2.1, (hb x hx).2.2.2.2.2⟩)
    obtain ⟨g1, hg1⟩ := chart_sym_mul bD bW
    obtain ⟨g2, hg2⟩ := chart_sym_mul bC0 (chart_sym_mul bE (chart_sym_mul bW bW0))
    have hfun : H = fun y => ((c (y, σ) - c (y, 0) * ψ : ℝ) : ℂ) *
        ((F (y, σ) : ℂ) - Complex.I * ε)⁻¹ + ((c (y, 0) * ψ : ℝ) : ℂ) *
        (((σ * β y - F (y, σ) : ℝ) : ℂ) * (((F (y, σ) : ℂ) - Complex.I * ε)⁻¹ *
          (((σ * β y : ℝ) : ℂ) - Complex.I * ε)⁻¹)) := by
      funext y
      rw [hH y]
      have hz : (F (y, σ) : ℂ) - Complex.I * ε ≠ 0 := by
        intro h; have := congrArg Complex.im h; simp at this; exact hε.ne' this
      have hz0 : ((σ * β y : ℝ) : ℂ) - Complex.I * ε ≠ 0 := by
        intro h; have := congrArg Complex.im h; simp at this; exact hε.ne' this
      field_simp
      push_cast
      ring
    rw [hfun]
    refine ⟨fun x => g1 x + g2 x, fun x hx => ⟨(hg1 x hx).1.add (hg2 x hx).1, ?_, ?_⟩⟩
    · rw [hind1 hσρ]
      refine (norm_add_le _ _).trans ?_
      have a1 := (hg1 x hx).2.1
      have a2 := (hg2 x hx).2.1
      have e1 : 2 * (M * (1 + ρ) * |σ|) * Aw * T ^ (0 + 1) =
          2 * (M * (1 + ρ)) * Aw * (|σ| * T) := by ring
      have e2 : 2 * M * (2 * (M * σ ^ 2) * (2 * Aw * Aw)) * T ^ (0 + (0 + (1 + 1))) =
          2 * M * (2 * M * (2 * Aw * Aw)) * (|σ| * T) ^ 2 := by rw [← sq_abs σ]; ring
      rw [e1] at a1
      rw [e2] at a2
      have h1 : (|σ| * T) ^ 2 ≤ 1 := by
        have : 0 ≤ |σ| * T := by positivity
        nlinarith
      have k1 : 0 ≤ 2 * (M * (1 + ρ)) * Aw := by positivity
      have k2 : 0 ≤ 2 * M * (2 * M * (2 * Aw * Aw)) := by positivity
      have k3 : 0 ≤ 2 * M * Aw / ρ := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hσT k1, mul_le_mul_of_nonneg_left h1 k2]
    · rw [hind1 hσρ]
      refine (norm_add_le _ _).trans ?_
      have a1 := (hg1 x hx).2.2
      have a2 := (hg2 x hx).2.2
      have e1 : 2 * (M * (1 + ρ) * |σ|) * Aw * T ^ (0 + 1) =
          2 * (M * (1 + ρ)) * Aw * (|σ| * T) := by ring
      have e2 : 2 * M * (2 * (M * σ ^ 2) * (2 * Aw * Aw)) * T ^ (0 + (0 + (1 + 1))) =
          2 * M * (2 * M * (2 * Aw * Aw)) * (|σ| * T) ^ 2 := by rw [← sq_abs σ]; ring
      rw [e1] at a1
      rw [e2] at a2
      have h1 : (|σ| * T) ^ 2 ≤ 1 := by
        have : 0 ≤ |σ| * T := by positivity
        nlinarith
      have k1 : 0 ≤ 2 * (M * (1 + ρ)) * Aw := by positivity
      have k2 : 0 ≤ 2 * M * (2 * M * (2 * Aw * Aw)) := by positivity
      have k3 : 0 ≤ 2 * M * Aw / ρ := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hσT k1, mul_le_mul_of_nonneg_left h1 k2]
  · push Not at hσρ
    have hc0 := hout hσρ
    have bC0 := chart_sym_real (T := T) (s := s) (G := fun y => c (y, 0) * ψ)
      (G' := fun y => fderiv ℝ c (y, 0) (1, 0) * ψ) (A := M * ψ)
      (fun x hx => ⟨(chart_hasDerivAt_fst hcd x 0).mul_const ψ, by
        rw [abs_mul, abs_of_pos hψ0]
        exact mul_le_mul_of_nonneg_right (hb0 x hx).1 hψ0.le, by
        rw [abs_mul, abs_of_pos hψ0]
        exact mul_le_mul_of_nonneg_right (hb0 x hx).2.1 hψ0.le⟩)
    obtain ⟨g1, hg1⟩ := chart_sym_const (-1 : ℂ) (chart_sym_mul bC0 bW0)
    have hfun : H = fun y => (-1 : ℂ) * (((c (y, 0) * ψ : ℝ) : ℂ) *
        (((σ * β y : ℝ) : ℂ) - Complex.I * ε)⁻¹) := by
      funext y
      rw [hH y, hc0 y]
      push_cast
      ring
    rw [hfun]
    have hTρ : T ≤ 1 / ρ := by
      rw [hT, ← one_div]
      exact one_div_le_one_div_of_le hρ (by linarith)
    have hb : 2 * (M * ψ) * Aw * T ≤ (2 * M * Aw / ρ) * ψ := by
      have : 0 ≤ 2 * (M * ψ) * Aw := by positivity
      calc 2 * (M * ψ) * Aw * T ≤ 2 * (M * ψ) * Aw * (1 / ρ) :=
            mul_le_mul_of_nonneg_left hTρ this
        _ = (2 * M * Aw / ρ) * ψ := by ring
    have k1 : 0 ≤ 2 * (M * (1 + ρ)) * Aw := by positivity
    have k2 : 0 ≤ 2 * M * (2 * M * (2 * Aw * Aw)) := by positivity
    have k3 : 0 ≤ 2 * M * Aw / ρ := by positivity
    have hfin : (2 * M * Aw / ρ) * ψ ≤ (2 * (M * (1 + ρ)) * Aw + 2 * M * (2 * M * (2 * Aw * Aw)) +
        2 * M * Aw / ρ) * (Set.indicator (Set.Icc (-ρ) ρ) (fun _ => (1 : ℝ)) σ + ψ) := by
      nlinarith [mul_nonneg (add_nonneg k1 k2) hψ0.le,
        mul_nonneg (add_nonneg (add_nonneg k1 k2) k3) hind0]
    refine ⟨g1, fun x hx => ⟨(hg1 x hx).1, ?_, ?_⟩⟩
    · have a1 := (hg1 x hx).2.1
      rw [norm_neg, norm_one, one_mul, pow_one] at a1
      exact a1.trans (hb.trans hfin)
    · have a1 := (hg1 x hx).2.2
      rw [norm_neg, norm_one, one_mul, pow_one] at a1
      exact a1.trans (hb.trans hfin)

/-- The frozen amplitude `c(X, 0) β(X)^{−1} e^{−εt/β(X)}`, `t ≥ 0`, has value and derivative at
most `M/γ + 2M²/γ²` where `|c(·, 0)|, |∂_X c(·, 0)|, |β'| ≤ M` and `β ≥ γ`. -/
private theorem chart_core_frozen {M γ : ℝ} (hM : 0 ≤ M) (hγ : 0 < γ) {s : Set ℝ}
    {c : ℝ × ℝ → ℝ} {β : ℝ → ℝ} {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) (hc : ContDiff ℝ 1 c)
    (hβ : ContDiff ℝ 1 β) (hβγ : ∀ x, γ ≤ β x)
    (hb : ∀ x ∈ s, |c (x, 0)| ≤ M ∧ |fderiv ℝ c (x, 0) (1, 0)| ≤ M ∧ |deriv β x| ≤ M) :
    ∃ g' : ℝ → ℂ, ∀ x ∈ s,
      HasDerivAt (fun y => ((c (y, 0) / β y * Real.exp (-(ε / β y) * t) : ℝ) : ℂ)) (g' x) x ∧
      ‖((c (x, 0) / β x * Real.exp (-(ε / β x) * t) : ℝ) : ℂ)‖ ≤ M / γ + 2 * M ^ 2 / γ ^ 2 ∧
      ‖g' x‖ ≤ M / γ + 2 * M ^ 2 / γ ^ 2 := by
  have hcd : Differentiable ℝ c := hc.differentiable one_ne_zero
  have hβd : Differentiable ℝ β := hβ.differentiable one_ne_zero
  have hβ0 : ∀ x, 0 < β x := fun x => hγ.trans_le (hβγ x)
  refine ⟨fun x => ((((fderiv ℝ c (x, 0) (1, 0) * β x - c (x, 0) * deriv β x) / β x ^ 2) *
      Real.exp (-(ε / β x) * t) + c (x, 0) / β x * (Real.exp (-(ε / β x) * t) *
        (ε * t * deriv β x / β x ^ 2)) : ℝ) : ℂ), fun x hx => ⟨?_, ?_, ?_⟩⟩
  · have h1 := (chart_hasDerivAt_fst hcd x 0).div (hβd x).hasDerivAt (hβ0 x).ne'
    have h2 : HasDerivAt (fun y => -(ε / β y) * t) (ε * t * deriv β x / β x ^ 2) x := by
      have := (((hasDerivAt_const x ε).div (hβd x).hasDerivAt (hβ0 x).ne').neg).mul_const t
      convert this using 1
      field_simp
      ring
    exact (h1.mul h2.exp).ofReal_comp
  · obtain ⟨b1, -, -⟩ := hb x hx
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (hβ0 x),
      abs_of_pos (Real.exp_pos _)]
    have he : Real.exp (-(ε / β x) * t) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ ε / β x * t := mul_nonneg (div_pos hε (hβ0 x)).le ht
      linarith
    have h1 : |c (x, 0)| / β x ≤ M / γ := by
      rw [div_le_div_iff₀ (hβ0 x) hγ]
      nlinarith [hβγ x, abs_nonneg (c (x, 0))]
    have : 0 ≤ 2 * M ^ 2 / γ ^ 2 := by positivity
    have : 0 ≤ |c (x, 0)| / β x := div_nonneg (abs_nonneg _) (hβ0 x).le
    nlinarith [Real.exp_pos (-(ε / β x) * t)]
  · obtain ⟨b1, b2, b3⟩ := hb x hx
    set E := Real.exp (-(ε / β x) * t) with hE
    have hE0 : 0 < E := Real.exp_pos _
    have hE1 : E ≤ 1 := by
      rw [hE, Real.exp_le_one_iff]
      have : 0 ≤ ε / β x * t := mul_nonneg (div_pos hε (hβ0 x)).le ht
      linarith
    have hxe : ε * t / β x * E ≤ 1 := by
      have h := Real.add_one_le_exp (ε / β x * t)
      have : E * Real.exp (ε / β x * t) = 1 := by
        rw [hE, ← Real.exp_add]; simp
      have hpos : 0 ≤ ε * t / β x := by have := hβ0 x; positivity
      have : ε * t / β x = ε / β x * t := by ring
      nlinarith [Real.exp_pos (ε / β x * t)]
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hβx := hβ0 x
    have hγβ := hβγ x
    have k1 : |(fderiv ℝ c (x, 0) (1, 0) * β x - c (x, 0) * deriv β x) / β x ^ 2 * E| ≤
        M / γ + M ^ 2 / γ ^ 2 := by
      rw [abs_mul, abs_div, abs_of_pos hE0, abs_of_pos (by positivity : (0 : ℝ) < β x ^ 2)]
      have : |fderiv ℝ c (x, 0) (1, 0) * β x - c (x, 0) * deriv β x| ≤ M * β x + M * M := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos hβx]
        gcongr
      have hq : (M * β x + M * M) / β x ^ 2 ≤ M / γ + M ^ 2 / γ ^ 2 := by
        have e1 : (M * β x + M * M) / β x ^ 2 = M / β x + M ^ 2 / β x ^ 2 := by
          field_simp
        rw [e1]
        gcongr
      calc |fderiv ℝ c (x, 0) (1, 0) * β x - c (x, 0) * deriv β x| / β x ^ 2 * E
          ≤ (M * β x + M * M) / β x ^ 2 * 1 := by gcongr
        _ ≤ M / γ + M ^ 2 / γ ^ 2 := by rw [mul_one]; exact hq
    have k2 : |c (x, 0) / β x * (E * (ε * t * deriv β x / β x ^ 2))| ≤ M ^ 2 / γ ^ 2 := by
      have e1 : c (x, 0) / β x * (E * (ε * t * deriv β x / β x ^ 2)) =
          (c (x, 0) * deriv β x / β x ^ 2) * (ε * t / β x * E) := by
        field_simp
      rw [e1, abs_mul, abs_of_nonneg (by have := hβ0 x; positivity : 0 ≤ ε * t / β x * E),
        abs_div, abs_of_pos (by positivity : (0 : ℝ) < β x ^ 2), abs_mul]
      have hm : |c (x, 0)| * |deriv β x| ≤ M ^ 2 := by
        rw [sq]; exact mul_le_mul b1 b3 (abs_nonneg _) hM
      have hq : |c (x, 0)| * |deriv β x| / β x ^ 2 ≤ M ^ 2 / γ ^ 2 := by
        calc |c (x, 0)| * |deriv β x| / β x ^ 2 ≤ M ^ 2 / β x ^ 2 := by gcongr
          _ ≤ M ^ 2 / γ ^ 2 := by gcongr
      have h0 : 0 ≤ |c (x, 0)| * |deriv β x| / β x ^ 2 := by positivity
      calc |c (x, 0)| * |deriv β x| / β x ^ 2 * (ε * t / β x * E)
          ≤ |c (x, 0)| * |deriv β x| / β x ^ 2 * 1 := mul_le_mul_of_nonneg_left hxe h0
        _ ≤ M ^ 2 / γ ^ 2 := by rw [mul_one]; exact hq
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ (M / γ + M ^ 2 / γ ^ 2) + M ^ 2 / γ ^ 2 := add_le_add k1 k2
      _ = M / γ + 2 * M ^ 2 / γ ^ 2 := by ring

/-- A derivative of a function vanishing near the point vanishes. -/
private theorem chart_deriv_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {g' : E} {σ : ℝ} (hg : HasDerivAt g g' σ) (h0 : ∀ᶠ t in 𝓝 σ, g t = 0) :
    g' = 0 :=
  hg.unique ((hasDerivAt_const σ (0 : E)).congr_of_eventuallyEq h0)

/-- `γ|σ| ≤ |g(σ)|` when `g(0) = 0` and `g' ≥ γ` on `[−ρ, ρ] ∋ σ`. -/
private theorem chart_lower_of_deriv {g g' : ℝ → ℝ} {γ ρ σ : ℝ}
    (hg : ∀ t, HasDerivAt g (g' t) t) (hg0 : g 0 = 0) (hγ : ∀ t, |t| ≤ ρ → γ ≤ g' t)
    (hσ : |σ| ≤ ρ) : γ * |σ| ≤ |g σ| := by
  have hρ : 0 ≤ ρ := (abs_nonneg σ).trans hσ
  have hD : Convex ℝ (Set.Icc (-ρ) ρ) := convex_Icc _ _
  have hmono := hD.mul_sub_le_image_sub_of_le_deriv (f := g) (C := γ)
    (fun t _ => (hg t).continuousAt.continuousWithinAt)
    (fun t _ => (hg t).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [(hg t).deriv]
      apply hγ
      have := interior_subset ht
      exact abs_le.mpr this)
  have h0 : (0 : ℝ) ∈ Set.Icc (-ρ) ρ := ⟨by linarith, hρ⟩
  have hσD : σ ∈ Set.Icc (-ρ) ρ := abs_le.mp hσ
  rcases le_total 0 σ with h | h
  · have := hmono 0 h0 σ hσD h
    rw [hg0, sub_zero, sub_zero] at this
    rw [abs_of_nonneg h]
    exact this.trans (le_abs_self _)
  · have := hmono σ hσD 0 h0 h
    rw [hg0, zero_sub, zero_sub] at this
    rw [abs_of_nonpos h]
    exact this.trans (neg_le_abs _)

/-- The mean value bound `|g(σ) − g(0)| ≤ L|σ|` when `|g'| ≤ L` between `0` and `σ`. -/
private theorem chart_abs_sub_le {g g' : ℝ → ℝ} {L σ : ℝ} (hg : ∀ t, HasDerivAt g (g' t) t)
    (hL : ∀ t ∈ Set.uIcc 0 σ, |g' t| ≤ L) : |g σ - g 0| ≤ L * |σ| := by
  have := (convex_uIcc (0 : ℝ) σ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (f' := g') (fun t _ => (hg t).hasDerivWithinAt)
    (fun t ht => by rw [Real.norm_eq_abs]; exact hL t ht) Set.left_mem_uIcc Set.right_mem_uIcc
  simpa [Real.norm_eq_abs] using this

/-- The shifted Gaussian `e^{−(t − ζ)²/4}` is integrable with integral `2√π`. -/
private theorem chart_gauss_shift (ζ : ℝ) :
    Integrable (fun t : ℝ => Real.exp (-(t - ζ) ^ 2 / 4)) ∧
      ∫ t, Real.exp (-(t - ζ) ^ 2 / 4) = 2 * √π := by
  have hf : (fun t : ℝ => Real.exp (-(t - ζ) ^ 2 / 4)) =
      fun t => (fun x : ℝ => Real.exp (-(1 / 4 : ℝ) * x ^ 2)) (t - ζ) := by
    funext t; congr 1; ring
  rw [hf]
  refine ⟨(integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).comp_sub_right ζ, ?_⟩
  rw [integral_sub_right_eq_self (fun x : ℝ => Real.exp (-(1 / 4 : ℝ) * x ^ 2)) ζ,
    integral_gaussian]
  have : π / (1 / 4) = 2 ^ 2 * π := by ring
  rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

/-- `∫ 1_{[−ρ, ρ]}(σ) (|σ| + ε)^{−3} dσ ≤ ε^{−2}`. -/
private theorem chart_cube_indicator {ρ ε : ℝ} (hρ : 0 ≤ ρ) (hε : 0 < ε) :
    Integrable (Set.indicator (Set.Icc (-ρ) ρ) (fun σ : ℝ => (|σ| + ε)⁻¹ ^ 3)) ∧
      ∫ σ, Set.indicator (Set.Icc (-ρ) ρ) (fun σ : ℝ => (|σ| + ε)⁻¹ ^ 3) σ ≤ ε⁻¹ ^ 2 := by
  have hc : Continuous fun σ : ℝ => (|σ| + ε)⁻¹ ^ 3 := by
    have : ∀ σ : ℝ, |σ| + ε ≠ 0 := fun σ => by positivity
    fun_prop (disch := exact this _)
  refine ⟨(hc.integrableOn_Icc).integrable_indicator measurableSet_Icc, ?_⟩
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith)]
  exact chart_integral_cube hρ hε

/-- `∫ (1_{[−ρ, ρ]} + e^{−σ²}) ≤ 2ρ + √π`. -/
private theorem chart_tail_integral {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Integrable (fun σ : ℝ => Set.indicator (Set.Icc (-ρ) ρ) (fun _ => (1 : ℝ)) σ +
      Real.exp (-σ ^ 2)) ∧
      ∫ σ, (Set.indicator (Set.Icc (-ρ) ρ) (fun _ => (1 : ℝ)) σ + Real.exp (-σ ^ 2)) ≤
        2 * ρ + √π := by
  have h1 : Integrable (Set.indicator (Set.Icc (-ρ) ρ) (fun _ : ℝ => (1 : ℝ))) :=
    (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have h2 : Integrable (fun σ : ℝ => Real.exp (-σ ^ 2)) := by
    simpa using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
  refine ⟨h1.add h2, ?_⟩
  rw [integral_add h1 h2, integral_indicator measurableSet_Icc]
  have e2 : ∫ σ : ℝ, Real.exp (-σ ^ 2) = √π := by
    simpa using integral_gaussian 1
  rw [e2, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc]
  rw [max_eq_left (by linarith)]
  linarith

/-! ### The model integral in fibre coordinates -/

/-- The embedding `ℝ → ℂ` is smooth. -/
@[fun_prop] private theorem chart_contDiff_ofReal {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun x : ℝ => (x : ℂ)) :=
  Complex.ofRealCLM.contDiff

/-- `‖(z − iε)^{−1}‖ ≤ ε^{−1}` for real `z` and `ε > 0`. -/
private theorem chart_norm_inv_le {z ε : ℝ} (hε : 0 < ε) (_hne : (z : ℂ) - Complex.I * ε ≠ 0) :
    ‖((z : ℂ) - Complex.I * ε)⁻¹‖ ≤ ε⁻¹ := by
  rw [norm_inv]
  refine inv_anti₀ hε ?_
  have := Complex.abs_im_le_norm ((z : ℂ) - Complex.I * ε)
  simp at this
  rwa [abs_of_pos hε] at this

/-- `|t| ≤ |σ|` for `t` between `0` and `σ`. -/
private theorem chart_abs_le_of_mem_uIcc {t σ : ℝ} (ht : t ∈ Set.uIcc 0 σ) : |t| ≤ |σ| := by
  rcases Set.mem_uIcc.mp ht with h | h
  · rw [abs_of_nonneg h.1, abs_of_nonneg (h.1.trans h.2)]; exact h.2
  · rw [abs_of_nonpos h.2, abs_of_nonpos (h.1.trans h.2)]; linarith [h.1]

/-- Fubini and the triangle inequality: `|∫ K| ≤ ∫ b` when `|∫ K(x, σ) dx| ≤ b(σ)`. -/
private theorem chart_swap_bound {K : ℝ × ℝ → ℂ} {b : ℝ → ℝ} (hK : Integrable K)
    (hb : Integrable b) (h : ∀ σ, ‖∫ x, K (x, σ)‖ ≤ b σ) : ‖∫ P, K P‖ ≤ ∫ σ, b σ := by
  have hK' : Integrable K (volume.prod volume) := hK
  have e : ∫ P, K P = ∫ P, K P ∂(volume.prod volume) := rfl
  rw [e, integral_prod_symm _ hK']
  exact norm_integral_le_of_norm_le hb (Eventually.of_forall h)

/-- A continuous function vanishing off `[p, q] × [−ρ, ρ]` is integrable. -/
private theorem chart_integrable_box {K : ℝ × ℝ → ℂ} {p q ρ : ℝ} (hK : Continuous K)
    (h0 : ∀ x σ, (x ∉ Set.Icc p q ∨ σ ∉ Set.Icc (-ρ) ρ) → K (x, σ) = 0) : Integrable K := by
  refine hK.integrable_of_hasCompactSupport (HasCompactSupport.intro
    ((isCompact_Icc (a := p) (b := q)).prod (isCompact_Icc (a := -ρ) (b := ρ)))
    (fun P hP => ?_))
  obtain ⟨x, σ⟩ := P
  rw [Set.mem_prod, not_and_or] at hP
  exact h0 x σ hP

/-- A function of `(X, σ)` vanishing off `[p, q] × [−ρ, ρ]` has vanishing first and second
`σ`-derivatives there. -/
private theorem chart_core_vanish {c cσ cσσ : ℝ × ℝ → ℝ} {p q ρ : ℝ}
    (hd : ∀ x σ, HasDerivAt (fun t => c (x, t)) (cσ (x, σ)) σ ∧
      HasDerivAt (fun t => cσ (x, t)) (cσσ (x, σ)) σ)
    (hs : ∀ x σ, (x ∉ Set.Icc p q ∨ σ ∉ Set.Icc (-ρ) ρ) → c (x, σ) = 0) :
    ∀ x σ, (x ∉ Set.Icc p q ∨ σ ∉ Set.Icc (-ρ) ρ) →
      c (x, σ) = 0 ∧ cσ (x, σ) = 0 ∧ cσσ (x, σ) = 0 := by
  have key : ∀ x, ∀ V : Set ℝ, IsOpen V → (∀ t ∈ V, c (x, t) = 0) →
      ∀ t ∈ V, cσ (x, t) = 0 ∧ cσσ (x, t) = 0 := by
    intro x V hV h0 t ht
    have h1 : ∀ t ∈ V, cσ (x, t) = 0 := fun t ht =>
      chart_deriv_zero (hd x t).1 (Filter.eventually_of_mem (hV.mem_nhds ht) h0)
    exact ⟨h1 t ht, chart_deriv_zero (hd x t).2 (Filter.eventually_of_mem (hV.mem_nhds ht) h1)⟩
  intro x σ h
  refine ⟨hs x σ h, ?_⟩
  rcases h with h | h
  · exact key x Set.univ isOpen_univ (fun t _ => hs x t (Or.inl h)) σ trivial
  · exact key x (Set.Icc (-ρ) ρ)ᶜ isClosed_Icc.isOpen_compl (fun t ht => hs x t (Or.inr ht)) σ h

/-- The model estimate in fibre coordinates `(X, σ)`: for an amplitude `c` supported in
`[p, q] × [−ρ, ρ]`, a level function `F` with `F(X, 0) = 0` and `∂_σ F ≥ γ` there, and a phase
`φ` with `|φ''| ≥ κ ≥ 0`,
`|∫ e^{i(φ(X) + ζσ)} c/(F − iε)| ≤ C (1 + κ)^{−1/2} (1 + ε|ζ|)^{−2}`. -/
private theorem chart_core (M γ ρ ℓ : ℝ) (hM : 0 ≤ M) (hγ : 0 < γ) (hρ : 0 < ρ)
    (hℓ : 0 ≤ ℓ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p q : ℝ) (c cσ cσσ F Fσ Fσσ : ℝ × ℝ → ℝ) (β φ : ℝ → ℝ) (ε ζ κ : ℝ),
    q = p + ℓ → 0 < ε → ε ≤ 1 → 0 ≤ κ → ContDiff ℝ 1 c → ContDiff ℝ 1 cσ → ContDiff ℝ 1 cσσ →
    ContDiff ℝ 1 F → ContDiff ℝ 1 Fσ → ContDiff ℝ 1 Fσσ → ContDiff ℝ 1 β → ContDiff ℝ 2 φ →
    (∀ x ∈ Set.Icc p q, κ ≤ |deriv (deriv φ) x|) →
    (∀ x σ, HasDerivAt (fun t => c (x, t)) (cσ (x, σ)) σ ∧
      HasDerivAt (fun t => cσ (x, t)) (cσσ (x, σ)) σ ∧
      HasDerivAt (fun t => F (x, t)) (Fσ (x, σ)) σ ∧
      HasDerivAt (fun t => Fσ (x, t)) (Fσσ (x, σ)) σ) →
    (∀ x σ, (x ∉ Set.Icc p q ∨ σ ∉ Set.Icc (-ρ) ρ) → c (x, σ) = 0) →
    (∀ x, γ ≤ β x) →
    (∀ x ∈ Set.Icc p q, F (x, 0) = 0 ∧ β x = Fσ (x, 0) ∧
      deriv β x = fderiv ℝ Fσ (x, 0) (1, 0)) →
    (∀ x ∈ Set.Icc p q, ∀ σ ∈ Set.Icc (-ρ) ρ, γ ≤ Fσ (x, σ) ∧
      |c (x, σ)| ≤ M ∧ ‖fderiv ℝ c (x, σ)‖ ≤ M ∧ |cσ (x, σ)| ≤ M ∧
      ‖fderiv ℝ cσ (x, σ)‖ ≤ M ∧ |cσσ (x, σ)| ≤ M ∧ ‖fderiv ℝ cσσ (x, σ)‖ ≤ M ∧
      |Fσ (x, σ)| ≤ M ∧ ‖fderiv ℝ Fσ (x, σ)‖ ≤ M ∧ |Fσσ (x, σ)| ≤ M ∧
      ‖fderiv ℝ Fσσ (x, σ)‖ ≤ M ∧ |fderiv ℝ F (x, σ) (1, 0)| ≤ M * |σ| ∧
      |fderiv ℝ F (x, σ) (1, 0) - σ * fderiv ℝ Fσ (x, 0) (1, 0)| ≤ M * σ ^ 2 ∧
      |fderiv ℝ c (x, σ) (1, 0) - fderiv ℝ c (x, 0) (1, 0)| ≤ M * |σ|) →
    ‖∫ P : ℝ × ℝ, Complex.exp (Complex.I * ((φ P.1 + ζ * P.2 : ℝ) : ℂ)) * (c P : ℂ) /
        ((F P : ℂ) - Complex.I * ε)‖ ≤
      C * (1 + κ) ^ (-(1 / 2 : ℝ)) / (1 + ε * |ζ|) ^ 2 := by
  obtain ⟨C₀, hC₀, hosc⟩ := chart_osc
  obtain ⟨A₂, hA₂, h2⟩ := chart_core_h2 M γ ρ hM hγ hρ.le
  obtain ⟨A₃, hA₃, h3⟩ := chart_core_rem M γ ρ hM hγ hρ
  set K₁ := C₀ * (1 + ℓ) * A₂ with hK₁
  set K₂ := C₀ * (1 + ℓ) * (A₃ * (2 * ρ + √π) + 2 * π * (M / γ + 2 * M ^ 2 / γ ^ 2))
    with hK₂
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hK₂0 : 0 ≤ K₂ := by positivity
  refine ⟨4 * (K₁ + K₂) + 1, by positivity, ?_⟩
  intro p q c cσ cσσ F Fσ Fσσ β φ ε ζ κ hqℓ hε hε1 hκ hc hcσ hcσσ hF hFσ hFσσ hβ hφ hφκ hd hs
    hβγ hβF hreg
  have hqp : q - p = ℓ := by rw [hqℓ]; ring
  have hpq : p ≤ q := by linarith
  set mn := (1 + κ) ^ (-(1 / 2 : ℝ)) with hmn
  have hmn0 : 0 ≤ mn := (Real.rpow_pos_of_pos (by linarith) _).le
  have hvan := chart_core_vanish (fun x σ => ⟨(hd x σ).1, (hd x σ).2.1⟩) hs
  have hne : ∀ z : ℝ, (z : ℂ) - Complex.I * ε ≠ 0 := fun z => chart_sub_I_ne hε
  have hβ0 : ∀ x, 0 < β x := fun x => hγ.trans_le (hβγ x)
  have h0ρ : (0 : ℝ) ∈ Set.Icc (-ρ) ρ := ⟨by linarith, hρ.le⟩
  have hv10 : ‖((1 : ℝ), (0 : ℝ))‖ ≤ 1 := by simp
  have hFlow : ∀ x ∈ Set.Icc p q, ∀ σ ∈ Set.Icc (-ρ) ρ, γ * |σ| ≤ |F (x, σ)| := by
    intro x hx σ hσ
    exact chart_lower_of_deriv (g := fun t => F (x, t)) (g' := fun t => Fσ (x, t)) (ρ := ρ)
      (fun t => (hd x t).2.2.1) (hβF x hx).1 (fun t ht => (hreg x hx t (abs_le.mp ht)).1)
      (abs_le.mpr hσ)
  have hmemσ : ∀ {σ t : ℝ}, σ ∈ Set.Icc (-ρ) ρ → t ∈ Set.uIcc 0 σ → t ∈ Set.Icc (-ρ) ρ :=
    fun hσ ht => abs_le.mp ((chart_abs_le_of_mem_uIcc ht).trans (abs_le.mpr hσ))
  set Ifun : ℝ × ℝ → ℂ := fun P => Complex.exp (Complex.I * ((φ P.1 + ζ * P.2 : ℝ) : ℂ)) *
    (c P : ℂ) / ((F P : ℂ) - Complex.I * ε) with hIfun
  have hφc : Continuous φ := hφ.continuous
  have hIint : Integrable Ifun := chart_integrable_box (p := p) (q := q) (ρ := ρ)
    (by
      have := hc.continuous; have := hF.continuous
      simp only [Ifun, div_eq_mul_inv]
      fun_prop (disch := first | exact hne _ | exact fun _ => hne _))
    (fun x σ h => by simp [Ifun, (hvan x σ h).1])
  have hsplit : ∀ x σ : ℝ, Complex.exp (Complex.I * ((φ x + ζ * σ : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (φ x : ℂ)) * Complex.exp (Complex.I * ((ζ * σ : ℝ) : ℂ)) := by
    intro x σ
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rcases le_or_gt 1 (ε * |ζ|) with hbig | hsmall
  · -- large `ε|ζ|`: two integrations by parts in `σ`
    have hζ : ζ ≠ 0 := by intro h; rw [h, abs_zero, mul_zero] at hbig; linarith
    set H : ℝ × ℝ → ℂ := fun P => (cσσ P : ℂ) * ((F P : ℂ) - Complex.I * ε)⁻¹ +
        (-2 : ℂ) * ((cσ P : ℂ) * ((Fσ P : ℂ) * (((F P : ℂ) - Complex.I * ε)⁻¹ *
          ((F P : ℂ) - Complex.I * ε)⁻¹))) +
        (-1 : ℂ) * ((c P : ℂ) * ((Fσσ P : ℂ) * (((F P : ℂ) - Complex.I * ε)⁻¹ *
          ((F P : ℂ) - Complex.I * ε)⁻¹))) +
        (2 : ℂ) * ((c P : ℂ) * ((Fσ P : ℂ) * ((Fσ P : ℂ) *
          (((F P : ℂ) - Complex.I * ε)⁻¹ * (((F P : ℂ) - Complex.I * ε)⁻¹ *
            ((F P : ℂ) - Complex.I * ε)⁻¹))))) with hH
    set G1 : ℝ × ℝ → ℂ := fun P => (cσ P : ℂ) * ((F P : ℂ) - Complex.I * ε)⁻¹ -
        (c P : ℂ) * ((Fσ P : ℂ) * (((F P : ℂ) - Complex.I * ε)⁻¹ *
          ((F P : ℂ) - Complex.I * ε)⁻¹)) with hG1
    have hHc : Continuous H := by
      have := hc.continuous; have := hF.continuous; have := hcσ.continuous
      have := hcσσ.continuous; have := hFσ.continuous; have := hFσσ.continuous
      simp only [H]; fun_prop (disch := first | exact hne _ | exact fun _ => hne _)
    have hG1c : Continuous G1 := by
      have := hc.continuous; have := hF.continuous; have := hcσ.continuous
      have := hFσ.continuous
      simp only [G1]; fun_prop (disch := first | exact hne _ | exact fun _ => hne _)
    have hwd : ∀ x t, HasDerivAt (fun t => ((F (x, t) : ℂ) - Complex.I * ε)⁻¹)
        (-(Fσ (x, t) : ℂ) * (((F (x, t) : ℂ) - Complex.I * ε)⁻¹ *
          ((F (x, t) : ℂ) - Complex.I * ε)⁻¹)) t := by
      intro x t
      have := (((hd x t).2.2.1.ofReal_comp).sub_const (Complex.I * ε)).inv (hne _)
      convert this using 1
      field_simp
    have hder0 : ∀ x t, HasDerivAt (fun t => (c (x, t) : ℂ) * ((F (x, t) : ℂ) -
        Complex.I * ε)⁻¹) (G1 (x, t)) t := by
      intro x t
      convert ((hd x t).1.ofReal_comp).mul (hwd x t) using 1
      simp only [G1]; ring
    have hder1 : ∀ x t, HasDerivAt (fun t => G1 (x, t)) (H (x, t)) t := by
      intro x t
      have h1 := ((hd x t).2.1.ofReal_comp).mul (hwd x t)
      have h2 := ((hd x t).1.ofReal_comp).mul (((hd x t).2.2.2.ofReal_comp).mul
        ((hwd x t).mul (hwd x t)))
      convert h1.sub h2 using 1
      simp only [H, Pi.mul_apply]; ring
    have hHvan : ∀ x σ, (x ∉ Set.Icc p q ∨ σ ∉ Set.Icc (-ρ) ρ) → H (x, σ) = 0 := by
      intro x σ h
      obtain ⟨e1, e2, e3⟩ := hvan x σ h
      simp [H, e1, e2, e3]
    have hG1van : ∀ x σ, (x ∉ Set.Icc p q ∨ σ ∉ Set.Icc (-ρ) ρ) → G1 (x, σ) = 0 := by
      intro x σ h
      obtain ⟨e1, e2, e3⟩ := hvan x σ h
      simp [G1, e1, e2]
    have hout : ∀ t : ℝ, ρ + 1 ≤ |t| → t ∉ Set.Icc (-ρ) ρ := by
      intro t ht hmem
      have := abs_le.mpr hmem
      linarith
    set Kfun : ℝ × ℝ → ℂ := fun P => Complex.exp (Complex.I * ((φ P.1 + ζ * P.2 : ℝ) : ℂ)) *
      H P with hKfun
    have hKint : Integrable Kfun := chart_integrable_box (p := p) (q := q) (ρ := ρ)
      (by simp only [Kfun]; fun_prop) (fun x σ h => by simp [Kfun, hHvan x σ h])
    have hinner : ∀ x, ∫ σ, Ifun (x, σ) = (-(Complex.I * ζ)⁻¹) * (-(Complex.I * ζ)⁻¹) *
        ∫ σ, Kfun (x, σ) := by
      intro x
      have e1 : ∀ σ, Ifun (x, σ) = Complex.exp (Complex.I * (φ x : ℂ)) *
          (Complex.exp (Complex.I * ((ζ * σ : ℝ) : ℂ)) *
            ((c (x, σ) : ℂ) * ((F (x, σ) : ℂ) - Complex.I * ε)⁻¹)) := by
        intro σ; simp only [Ifun]; rw [hsplit, div_eq_mul_inv]; ring
      have e2 : ∀ σ, Kfun (x, σ) = Complex.exp (Complex.I * (φ x : ℂ)) *
          (Complex.exp (Complex.I * ((ζ * σ : ℝ) : ℂ)) * H (x, σ)) := by
        intro σ; simp only [Kfun]; rw [hsplit]; ring
      simp_rw [e1, e2, integral_const_mul]
      rw [chart_ibp (L := ρ + 1) (by linarith) hζ (hder0 x)
          (hG1c.comp (by fun_prop)) (fun t ht => by simp [(hvan x t (Or.inr (hout t ht))).1]),
        chart_ibp (L := ρ + 1) (by linarith) hζ (hder1 x) (hHc.comp (by fun_prop))
          (fun t ht => hG1van x t (Or.inr (hout t ht)))]
      ring
    have hmain : ∫ P, Ifun P = (-(Complex.I * ζ)⁻¹) * (-(Complex.I * ζ)⁻¹) * ∫ P, Kfun P := by
      have eI : ∫ P, Ifun P = ∫ P, Ifun P ∂(volume.prod volume) := rfl
      have eK : ∫ P, Kfun P = ∫ P, Kfun P ∂(volume.prod volume) := rfl
      rw [eI, eK, integral_prod _ hIint, integral_prod _ hKint, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall hinner)
    have hbound : ‖∫ P, Kfun P‖ ≤ K₁ * mn * ε⁻¹ ^ 2 := by
      obtain ⟨hint, hle⟩ := chart_cube_indicator hρ.le hε
      calc ‖∫ P, Kfun P‖ ≤ ∫ σ, (K₁ * mn) *
            Set.indicator (Set.Icc (-ρ) ρ) (fun σ : ℝ => (|σ| + ε)⁻¹ ^ 3) σ := by
            refine chart_swap_bound hKint (hint.const_mul _) (fun σ => ?_)
            by_cases hσ : σ ∈ Set.Icc (-ρ) ρ
            · rw [Set.indicator_of_mem hσ]
              have e : ∫ x, Kfun (x, σ) = Complex.exp (Complex.I * ((ζ * σ : ℝ) : ℂ)) *
                  ∫ x, Complex.exp (Complex.I * (φ x : ℂ)) * H (x, σ) := by
                rw [← integral_const_mul]
                congr 1; funext x; simp only [Kfun]; rw [hsplit]; ring
              rw [e, norm_mul, chart_norm_exp, one_mul]
              obtain ⟨g', hg'⟩ := h2 (Set.Icc p q) c cσ cσσ F Fσ Fσσ ε σ (fun y => H (y, σ))
                hε hε1 (abs_le.mpr hσ) hc hcσ hcσσ hF hFσ hFσσ (fun x hx => by
                  obtain ⟨-, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, -, -⟩ := hreg x hx σ hσ
                  exact ⟨hFlow x hx σ hσ, b11, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩)
                (fun y => rfl)
              have hHd : ContDiff ℝ 1 (fun y => H (y, σ)) := by
                simp only [H]; fun_prop (disch := first | exact hne _ | exact fun _ => hne _)
              have := hosc φ (fun y => H (y, σ)) g' p q κ (A₂ * (|σ| + ε)⁻¹ ^ 3) hpq hκ hφ hHd
                hφκ (fun x hx => hHvan x σ (Or.inl hx)) hg'
              calc _ ≤ C₀ * (1 + (q - p)) * (A₂ * (|σ| + ε)⁻¹ ^ 3) * mn := this
                _ = K₁ * mn * (|σ| + ε)⁻¹ ^ 3 := by rw [hK₁, ← hqp]; ring
            · rw [Set.indicator_of_notMem hσ, mul_zero]
              have : ∀ x, Kfun (x, σ) = 0 := fun x => by
                simp [Kfun, hHvan x σ (Or.inr hσ)]
              simp [this]
        _ = (K₁ * mn) * ∫ σ, Set.indicator (Set.Icc (-ρ) ρ)
              (fun σ : ℝ => (|σ| + ε)⁻¹ ^ 3) σ := integral_const_mul _ _
        _ ≤ K₁ * mn * ε⁻¹ ^ 2 := mul_le_mul_of_nonneg_left hle (by positivity)
    have hnorm : ‖(-(Complex.I * ζ)⁻¹) * (-(Complex.I * ζ)⁻¹)‖ = |ζ|⁻¹ ^ 2 := by
      rw [norm_mul, norm_neg, norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, sq]
    have hu : (|ζ|⁻¹ ^ 2) * (ε⁻¹ ^ 2) ≤ 4 / (1 + ε * |ζ|) ^ 2 := by
      rw [← mul_pow, ← mul_inv, mul_comm |ζ| ε, inv_pow, ← one_div,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    calc ‖∫ P, Ifun P‖ = |ζ|⁻¹ ^ 2 * ‖∫ P, Kfun P‖ := by rw [hmain, norm_mul, hnorm]
      _ ≤ |ζ|⁻¹ ^ 2 * (K₁ * mn * ε⁻¹ ^ 2) := mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = (K₁ * mn) * ((|ζ|⁻¹ ^ 2) * (ε⁻¹ ^ 2)) := by ring
      _ ≤ (K₁ * mn) * (4 / (1 + ε * |ζ|) ^ 2) := mul_le_mul_of_nonneg_left hu (by positivity)
      _ ≤ (4 * (K₁ + K₂) + 1) * mn / (1 + ε * |ζ|) ^ 2 := by
          rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
          nlinarith
  · -- small `ε|ζ|`: the frozen fraction and a remainder
    set J1 : ℝ × ℝ → ℂ := fun P => Complex.exp (Complex.I * ((φ P.1 + ζ * P.2 : ℝ) : ℂ)) *
      ((c (P.1, 0) : ℂ) * (Real.exp (-P.2 ^ 2) : ℂ) *
        (((P.2 * β P.1 : ℝ) : ℂ) - Complex.I * ε)⁻¹) with hJ1
    set Rem : ℝ × ℝ → ℂ := fun P => (c P : ℂ) * ((F P : ℂ) - Complex.I * ε)⁻¹ -
      (c (P.1, 0) : ℂ) * (Real.exp (-P.2 ^ 2) : ℂ) *
        (((P.2 * β P.1 : ℝ) : ℂ) - Complex.I * ε)⁻¹ with hRem
    set J2 : ℝ × ℝ → ℂ := fun P => Complex.exp (Complex.I * ((φ P.1 + ζ * P.2 : ℝ) : ℂ)) *
      Rem P with hJ2
    have hsum : ∀ P, Ifun P = J1 P + J2 P := by
      intro P; simp only [Ifun, J1, J2, Rem]; rw [div_eq_mul_inv]; ring
    have hcc := hc.continuous
    have hβc := hβ.continuous
    have hFc := hF.continuous
    have hJ1c : Continuous J1 := by
      simp only [J1]; fun_prop (disch := first | exact hne _ | exact fun _ => hne _)
    have hJ1int : Integrable J1 := by
      have hi1 : Integrable (Set.indicator (Set.Icc p q) (fun _ : ℝ => M * ε⁻¹)) :=
        (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
      have hi2 : Integrable (fun σ : ℝ => Real.exp (-σ ^ 2)) := by
        simpa using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
      refine (hi1.mul_prod hi2).mono' hJ1c.aestronglyMeasurable
        (Eventually.of_forall fun P => ?_)
      obtain ⟨x, σ⟩ := P
      show ‖J1 (x, σ)‖ ≤ Set.indicator (Set.Icc p q) (fun _ => M * ε⁻¹) x * Real.exp (-σ ^ 2)
      simp only [J1]
      rw [norm_mul, chart_norm_exp, one_mul, norm_mul, norm_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp]
      by_cases hx : x ∈ Set.Icc p q
      · rw [Set.indicator_of_mem hx]
        have b1 := (hreg x hx 0 h0ρ).2.1
        have b2 := chart_norm_inv_le (z := σ * β x) hε (chart_sub_I_ne hε)
        have : 0 ≤ Real.exp (-σ ^ 2) := (Real.exp_pos _).le
        calc |c (x, 0)| * Real.exp (-σ ^ 2) * ‖(((σ * β x : ℝ) : ℂ) - Complex.I * ε)⁻¹‖
            ≤ M * Real.exp (-σ ^ 2) * ε⁻¹ := by gcongr
          _ = M * ε⁻¹ * Real.exp (-σ ^ 2) := by ring
      · rw [Set.indicator_of_notMem hx, (hvan x 0 (Or.inl hx)).1]; simp
    have hJ2int : Integrable J2 :=
      (hIint.sub hJ1int).congr (Eventually.of_forall fun P => by
        simp only [Pi.sub_apply, hsum P]; ring)
    have hIeq : ∫ P, Ifun P = (∫ P, J1 P) + ∫ P, J2 P := by
      rw [integral_congr_ae (Eventually.of_forall hsum)]; exact integral_add hJ1int hJ2int
    -- the remainder
    obtain ⟨hTint, hTle⟩ := chart_tail_integral hρ.le
    have hJ2b : ‖∫ P, J2 P‖ ≤ C₀ * (1 + (q - p)) * A₃ * mn * (2 * ρ + √π) := by
      calc ‖∫ P, J2 P‖ ≤ ∫ σ, (C₀ * (1 + (q - p)) * A₃ * mn) *
            (Set.indicator (Set.Icc (-ρ) ρ) (fun _ => (1 : ℝ)) σ + Real.exp (-σ ^ 2)) := by
            refine chart_swap_bound hJ2int (hTint.const_mul _) (fun σ => ?_)
            have e : ∫ x, J2 (x, σ) = Complex.exp (Complex.I * ((ζ * σ : ℝ) : ℂ)) *
                ∫ x, Complex.exp (Complex.I * (φ x : ℂ)) * Rem (x, σ) := by
              rw [← integral_const_mul]
              congr 1; funext x; simp only [J2]; rw [hsplit]; ring
            rw [e, norm_mul, chart_norm_exp, one_mul]
            obtain ⟨g', hg'⟩ := h3 (Set.Icc p q) c F β ε σ (fun y => Rem (y, σ)) hε hε1 hc hF hβ
              hβγ (fun x hx => by
                obtain ⟨-, b1, b2, -, -, -, -, -, b8, -⟩ := hreg x hx 0 h0ρ
                refine ⟨b1, (chart_apply_le _ _ hv10).trans b2, ?_⟩
                rw [(hβF x hx).2.2]
                exact (chart_apply_le _ _ hv10).trans b8)
              (fun hσ' x hx => by
                have hσ : σ ∈ Set.Icc (-ρ) ρ := abs_le.mp hσ'
                obtain ⟨-, -, -, -, -, -, -, -, -, -, -, b11, b12, b13⟩ := hreg x hx σ hσ
                refine ⟨hFlow x hx σ hσ, b11, ?_, b13, ?_, ?_⟩
                · exact chart_abs_sub_le (g := fun t => c (x, t)) (g' := fun t => cσ (x, t))
                    (fun t => (hd x t).1) (fun t ht => (hreg x hx t (hmemσ hσ ht)).2.2.2.1)
                · have hT := chart_abs_sub_le (g := fun t => F (x, t) - t * Fσ (x, 0))
                    (g' := fun t => Fσ (x, t) - Fσ (x, 0)) (L := M * |σ|) (σ := σ)
                    (fun t => by
                      have := (hd x t).2.2.1.sub ((hasDerivAt_id' t).mul_const (Fσ (x, 0)))
                      convert this using 1; ring)
                    (fun t ht => by
                      have := chart_abs_sub_le (g := fun u => Fσ (x, u))
                        (g' := fun u => Fσσ (x, u)) (σ := t) (L := M) (fun u => (hd x u).2.2.2)
                        (fun u hu =>
                          (hreg x hx u (hmemσ (hmemσ hσ ht) hu)).2.2.2.2.2.2.2.2.2.1)
                      calc |Fσ (x, t) - Fσ (x, 0)| ≤ M * |t| := this
                        _ ≤ M * |σ| := mul_le_mul_of_nonneg_left (chart_abs_le_of_mem_uIcc ht) hM)
                  beta_reduce at hT
                  have e : σ * β x - F (x, σ) =
                      -((F (x, σ) - σ * Fσ (x, 0)) - (F (x, 0) - 0 * Fσ (x, 0))) := by
                    rw [(hβF x hx).1, (hβF x hx).2.1]; ring
                  rw [e, abs_neg]
                  calc _ ≤ M * |σ| * |σ| := hT
                    _ = M * σ ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
                · rw [(hβF x hx).2.2, abs_sub_comm]; exact b12)
              (fun hσ x => (hvan x σ (Or.inr (fun hm => by
                have := abs_le.mpr hm; linarith))).1)
              (fun y => rfl)
            have hRd : ContDiff ℝ 1 (fun y => Rem (y, σ)) := by
              simp only [Rem]; fun_prop (disch := first | exact hne _ | exact fun _ => hne _)
            have := hosc φ (fun y => Rem (y, σ)) g' p q κ
              (A₃ * (Set.indicator (Set.Icc (-ρ) ρ) (fun _ => (1 : ℝ)) σ + Real.exp (-σ ^ 2)))
              hpq hκ hφ hRd hφκ (fun x hx => by
                simp [Rem, (hvan x σ (Or.inl hx)).1, (hvan x 0 (Or.inl hx)).1]) hg'
            calc _ ≤ C₀ * (1 + (q - p)) * (A₃ * (Set.indicator (Set.Icc (-ρ) ρ)
                  (fun _ => (1 : ℝ)) σ + Real.exp (-σ ^ 2))) * mn := this
              _ = _ := by ring
        _ = (C₀ * (1 + (q - p)) * A₃ * mn) * ∫ σ, (Set.indicator (Set.Icc (-ρ) ρ)
              (fun _ => (1 : ℝ)) σ + Real.exp (-σ ^ 2)) := integral_const_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hTle (by positivity)
    -- the frozen part
    set Lf : ℝ → ℝ → ℂ := fun x s => Complex.exp (Complex.I * (φ x : ℂ)) *
      ((c (x, 0) / β x * Real.exp (-(ε / β x) * s) : ℝ) : ℂ) *
        ((Real.exp (-(s - ζ) ^ 2 / 4) : ℝ) : ℂ) with hLf
    obtain ⟨hGi, hGe⟩ := chart_gauss_shift ζ
    have hLint : Integrable (Function.uncurry Lf)
        ((volume : Measure ℝ).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
      have hi1 : Integrable (Set.indicator (Set.Icc p q) (fun _ : ℝ => M / γ)) :=
        (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
      have hi2 : Integrable (fun s : ℝ => Real.exp (-(s - ζ) ^ 2 / 4))
          (volume.restrict (Set.Ioi 0)) := hGi.restrict
      have hLc : Continuous (fun z : ℝ × ℝ => Lf z.1 z.2) := by
        simp only [Lf]
        fun_prop (disch := first | exact hne _ | exact fun _ => hne _ | exact (hβ0 _).ne' |
          exact fun _ => (hβ0 _).ne')
      refine (hi1.mul_prod hi2).mono' hLc.aestronglyMeasurable ?_
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)]
        with z hz
      obtain ⟨x, s⟩ := z
      have hs : 0 < s := hz
      show ‖Lf x s‖ ≤ Set.indicator (Set.Icc p q) (fun _ => M / γ) x *
        Real.exp (-(s - ζ) ^ 2 / 4)
      simp only [Lf]
      rw [norm_mul, norm_mul, chart_norm_exp, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos (-(s - ζ) ^ 2 / 4))]
      by_cases hx : x ∈ Set.Icc p q
      · rw [Set.indicator_of_mem hx]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        rw [abs_mul, abs_div, abs_of_pos (hβ0 x), abs_of_pos (Real.exp_pos _)]
        have he : Real.exp (-(ε / β x) * s) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have : 0 ≤ ε / β x * s := mul_nonneg (div_pos hε (hβ0 x)).le hs.le
          linarith
        have h1 : |c (x, 0)| / β x ≤ M / γ := by
          rw [div_le_div_iff₀ (hβ0 x) hγ]
          nlinarith [hβγ x, abs_nonneg (c (x, 0)), (hreg x hx 0 h0ρ).2.1]
        have : 0 ≤ |c (x, 0)| / β x := div_nonneg (abs_nonneg _) (hβ0 x).le
        nlinarith [Real.exp_pos (-(ε / β x) * s)]
      · rw [Set.indicator_of_notMem hx, (hvan x 0 (Or.inl hx)).1]; simp
    have hJ1eq : ∫ P, J1 P = Complex.I * ((√π : ℝ) : ℂ) *
        ∫ s in Set.Ioi (0 : ℝ), ∫ x, Lf x s := by
      have eJ : ∫ P, J1 P = ∫ P, J1 P ∂((volume : Measure ℝ).prod volume) := rfl
      rw [eJ, integral_prod _ hJ1int]
      have e : ∀ x, ∫ σ, J1 (x, σ) = Complex.I * ((√π : ℝ) : ℂ) *
          ∫ s in Set.Ioi (0 : ℝ), Lf x s := by
        intro x
        have e1 : ∀ σ, J1 (x, σ) = (Complex.exp (Complex.I * (φ x : ℂ)) * (c (x, 0) : ℂ)) *
            (Complex.exp (Complex.I * ((ζ * σ : ℝ) : ℂ)) * (Real.exp (-σ ^ 2) : ℂ) *
              (((σ * β x : ℝ) : ℂ) - Complex.I * ε)⁻¹) := by
          intro σ; simp only [J1]; rw [hsplit]; ring
        simp_rw [e1]
        rw [integral_const_mul, chart_frozen_inner (hβ0 x) hε ζ]
        have e2 : ∀ s, Lf x s = (Complex.exp (Complex.I * (φ x : ℂ)) *
            ((c (x, 0) / β x : ℝ) : ℂ)) *
            ((Real.exp (-(ε / β x) * s) * Real.exp (-(s - ζ) ^ 2 / 4) : ℝ) : ℂ) := by
          intro s; simp only [Lf]; push_cast; ring
        simp_rw [e2]
        rw [integral_const_mul]
        push_cast
        ring
      rw [integral_congr_ae (Eventually.of_forall e), integral_const_mul,
        integral_integral_swap hLint]
    have hJ1b : ‖∫ P, J1 P‖ ≤
        2 * π * (C₀ * (1 + (q - p)) * (M / γ + 2 * M ^ 2 / γ ^ 2)) * mn := by
      set Kf := C₀ * (1 + (q - p)) * (M / γ + 2 * M ^ 2 / γ ^ 2) * mn with hKf
      have hin : ∀ s, 0 < s → ‖∫ x, Lf x s‖ ≤ Kf * Real.exp (-(s - ζ) ^ 2 / 4) := by
        intro s hs
        have e : ∫ x, Lf x s = ((Real.exp (-(s - ζ) ^ 2 / 4) : ℝ) : ℂ) *
            ∫ x, Complex.exp (Complex.I * (φ x : ℂ)) *
              ((c (x, 0) / β x * Real.exp (-(ε / β x) * s) : ℝ) : ℂ) := by
          rw [← integral_const_mul]; congr 1; funext x; simp only [Lf]; ring
        rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        obtain ⟨g', hg'⟩ := chart_core_frozen hM hγ (s := Set.Icc p q) hε hs.le hc hβ hβγ
          (fun x hx => by
            obtain ⟨-, b1, b2, -, -, -, -, -, b8, -⟩ := hreg x hx 0 h0ρ
            refine ⟨b1, (chart_apply_le _ _ hv10).trans b2, ?_⟩
            rw [(hβF x hx).2.2]
            exact (chart_apply_le _ _ hv10).trans b8)
        have hAd : ContDiff ℝ 1
            (fun y => ((c (y, 0) / β y * Real.exp (-(ε / β y) * s) : ℝ) : ℂ)) := by
          fun_prop (disch := first | exact (hβ0 _).ne' | exact fun _ => (hβ0 _).ne')
        have := hosc φ _ g' p q κ (M / γ + 2 * M ^ 2 / γ ^ 2) hpq hκ hφ hAd hφκ
          (fun x hx => by simp [(hvan x 0 (Or.inl hx)).1]) hg'
        calc Real.exp (-(s - ζ) ^ 2 / 4) * ‖∫ x, Complex.exp (Complex.I * (φ x : ℂ)) *
              ((c (x, 0) / β x * Real.exp (-(ε / β x) * s) : ℝ) : ℂ)‖
            ≤ Real.exp (-(s - ζ) ^ 2 / 4) *
              (C₀ * (1 + (q - p)) * (M / γ + 2 * M ^ 2 / γ ^ 2) * mn) :=
              mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
          _ = Kf * Real.exp (-(s - ζ) ^ 2 / 4) := by rw [hKf]; ring
      rw [hJ1eq, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      have h1 : ‖∫ s in Set.Ioi (0 : ℝ), ∫ x, Lf x s‖ ≤
          ∫ s in Set.Ioi (0 : ℝ), Kf * Real.exp (-(s - ζ) ^ 2 / 4) :=
        norm_integral_le_of_norm_le (hGi.const_mul Kf).integrableOn
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs; exact hin s hs)
      have hKf0 : 0 ≤ Kf := by rw [hKf, hqp]; positivity
      have h2 : ∫ s in Set.Ioi (0 : ℝ), Kf * Real.exp (-(s - ζ) ^ 2 / 4) ≤
          ∫ s, Kf * Real.exp (-(s - ζ) ^ 2 / 4) :=
        setIntegral_le_integral (hGi.const_mul Kf)
          (Eventually.of_forall fun s => mul_nonneg hKf0 (Real.exp_pos _).le)
      have h2' : ∫ s, Kf * Real.exp (-(s - ζ) ^ 2 / 4) = Kf * (2 * √π) := by
        rw [integral_const_mul, hGe]
      rw [h2'] at h2
      have hpi : √π * √π = π := Real.mul_self_sqrt Real.pi_pos.le
      calc √π * ‖∫ s in Set.Ioi (0 : ℝ), ∫ x, Lf x s‖ ≤ √π * (Kf * (2 * √π)) :=
            mul_le_mul_of_nonneg_left (h1.trans h2) (Real.sqrt_nonneg _)
        _ = 2 * Kf * (√π * √π) := by ring
        _ = _ := by rw [hpi, hKf]; ring
    have hsm : (1 + ε * |ζ|) ^ 2 ≤ 4 := by nlinarith [mul_nonneg hε.le (abs_nonneg ζ)]
    have hKm : 0 ≤ K₂ * mn := mul_nonneg hK₂0 hmn0
    calc ‖∫ P, Ifun P‖ ≤ ‖∫ P, J1 P‖ + ‖∫ P, J2 P‖ := by rw [hIeq]; exact norm_add_le _ _
      _ ≤ 2 * π * (C₀ * (1 + (q - p)) * (M / γ + 2 * M ^ 2 / γ ^ 2)) * mn +
          C₀ * (1 + (q - p)) * A₃ * mn * (2 * ρ + √π) := add_le_add hJ1b hJ2b
      _ = K₂ * mn := by rw [hK₂, ← hqp]; ring
      _ ≤ (4 * (K₁ + K₂) + 1) * mn / (1 + ε * |ζ|) ^ 2 := by
          rw [le_div_iff₀ (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_left hsm hKm, mul_nonneg hK₁0 hmn0]

/-! ### The level curve as a graph -/

/-- A linear form on `ℝ × ℝ` in coordinates. -/
private theorem chart_lin2 (L : ℝ × ℝ →L[ℝ] ℝ) (a b : ℝ) :
    L (a, b) = a * L (1, 0) + b * L (0, 1) := by
  have : ((a, b) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- The derivative of `Z ↦ u(X, Z)`. -/
private theorem chart_hasDerivAt_snd {u : ℝ × ℝ → ℝ} {x z : ℝ} (hu : DifferentiableAt ℝ u (x, z)) :
    HasDerivAt (fun t => u (x, t)) (fderiv ℝ u (x, z) (0, 1)) z := by
  have h1 : HasDerivAt (fun t : ℝ => (x, t)) ((0 : ℝ), (1 : ℝ)) z :=
    (hasDerivAt_const z x).prodMk (hasDerivAt_id z)
  exact hu.hasFDerivAt.comp_hasDerivAt z h1

/-- The derivative of `y ↦ u(y, S(y))`. -/
private theorem chart_hasDerivAt_curve {u : ℝ × ℝ → ℝ} {S : ℝ → ℝ} {x d : ℝ}
    (hu : DifferentiableAt ℝ u (x, S x)) (hS : HasDerivAt S d x) :
    HasDerivAt (fun y => u (y, S y)) (fderiv ℝ u (x, S x) (1, d)) x := by
  have h1 : HasDerivAt (fun y : ℝ => (y, S y)) ((1 : ℝ), d) x := (hasDerivAt_id x).prodMk hS
  exact hu.hasFDerivAt.comp_hasDerivAt x h1

/-- The root `S(X)` of `g(X, ·) = λ` in a rectangle where `∂_Z g ≥ γ > 0` and `g − λ` changes
sign: it is `C³`, lies inside the rectangle, and `S' = −∂_X g/∂_Z g` along the curve. -/
private theorem chart_root {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 3 g) {x₀ z₀ w h γ lev : ℝ}
    (hh : 0 < h) (hγ : 0 < γ)
    (hZ : ∀ x ∈ Set.Icc (x₀ - w) (x₀ + w), ∀ z ∈ Set.Icc (z₀ - h) (z₀ + h),
      γ ≤ fderiv ℝ g (x, z) (0, 1))
    (hlo : ∀ x ∈ Set.Icc (x₀ - w) (x₀ + w), g (x, z₀ - h) < lev)
    (hhi : ∀ x ∈ Set.Icc (x₀ - w) (x₀ + w), lev < g (x, z₀ + h)) :
    ∃ S : ℝ → ℝ, ∀ x ∈ Set.Ioo (x₀ - w) (x₀ + w), S x ∈ Set.Ioo (z₀ - h) (z₀ + h) ∧
      g (x, S x) = lev ∧ ContDiffAt ℝ 3 S x ∧
      HasDerivAt S (-(fderiv ℝ g (x, S x) (1, 0)) / fderiv ℝ g (x, S x) (0, 1)) x := by
  have hgd : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hgc : Continuous g := hg.continuous
  have hJ : z₀ - h ≤ z₀ + h := by linarith
  -- strict monotonicity in `Z`
  have hmono : ∀ x ∈ Set.Icc (x₀ - w) (x₀ + w),
      StrictMonoOn (fun z => g (x, z)) (Set.Icc (z₀ - h) (z₀ + h)) := by
    intro x hx
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      ((hgc.comp (by fun_prop : Continuous fun z : ℝ => (x, z))).continuousOn) (fun z hz => ?_)
    rw [interior_Icc] at hz
    rw [(chart_hasDerivAt_snd (hgd (x, z))).deriv]
    exact hγ.trans_le (hZ x hx z (Set.Ioo_subset_Icc_self hz))
  -- existence of a root
  have hex : ∀ x, ∃ z, x ∈ Set.Icc (x₀ - w) (x₀ + w) →
      z ∈ Set.Ioo (z₀ - h) (z₀ + h) ∧ g (x, z) = lev := by
    intro x
    by_cases hx : x ∈ Set.Icc (x₀ - w) (x₀ + w)
    · have hiv := intermediate_value_Icc hJ
        ((hgc.comp (by fun_prop : Continuous fun z : ℝ => (x, z))).continuousOn)
        (⟨(hlo x hx).le, (hhi x hx).le⟩ : lev ∈ Set.Icc (g (x, z₀ - h)) (g (x, z₀ + h)))
      obtain ⟨z, hz, hgz⟩ := hiv
      refine ⟨z, fun _ => ⟨⟨?_, ?_⟩, hgz⟩⟩
      · rcases eq_or_lt_of_le hz.1 with e | e
        · exfalso; have := hlo x hx; rw [e] at this; simp only [Function.comp] at hgz
          linarith
        · exact e
      · rcases eq_or_lt_of_le hz.2 with e | e
        · exfalso; have := hhi x hx; rw [← e] at this; simp only [Function.comp] at hgz
          linarith
        · exact e
    · exact ⟨z₀, fun h' => absurd h' hx⟩
  choose S hS using hex
  have huniq : ∀ x ∈ Set.Icc (x₀ - w) (x₀ + w), ∀ z ∈ Set.Icc (z₀ - h) (z₀ + h),
      g (x, z) = lev → z = S x := by
    intro x hx z hz hgz
    exact (hmono x hx).injOn hz (Set.Ioo_subset_Icc_self (hS x hx).1) (hgz.trans (hS x hx).2.symm)
  have hsmooth : ∀ x₁ ∈ Set.Ioo (x₀ - w) (x₀ + w), ContDiffAt ℝ 3 S x₁ := by
    intro x₁ hx₁
    have hx₁' := Set.Ioo_subset_Icc_self hx₁
    set u : ℝ × ℝ := (x₁, S x₁) with hu
    have hcd : ContDiffAt ℝ 3 g u := hg.contDiffAt
    have hne : fderiv ℝ g u (0, 1) ≠ 0 :=
      (hγ.trans_le (hZ x₁ hx₁' (S x₁) (Set.Ioo_subset_Icc_self (hS x₁ hx₁').1))).ne'
    have hinv : (fderiv ℝ g u ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
      refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hne), ?_⟩
      ext
      simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.unitsEquivAut_apply,
        Units.val_mk0, ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearMap.inr_apply, one_mul]
    have pn : (3 : WithTop ℕ∞) ≠ 0 := by decide
    set ψ := hcd.implicitFunction pn hinv with hψ
    have hψ0 : ψ x₁ = S x₁ := hcd.implicitFunction_apply_self pn hinv
    have hψc : ContDiffAt ℝ 3 ψ x₁ := hcd.contDiffAt_implicitFunction pn hinv
    have hψe : ∀ᶠ x in 𝓝 x₁, g (x, ψ x) = g u := hcd.eventually_apply_implicitFunction pn hinv
    have hψt : ∀ᶠ x in 𝓝 x₁, ψ x ∈ Set.Ioo (z₀ - h) (z₀ + h) := by
      have := hψc.continuousAt.preimage_mem_nhds (Ioo_mem_nhds
        (hψ0 ▸ (hS x₁ hx₁').1.1) (hψ0 ▸ (hS x₁ hx₁').1.2))
      exact this
    have hxt : ∀ᶠ x in 𝓝 x₁, x ∈ Set.Ioo (x₀ - w) (x₀ + w) := Ioo_mem_nhds hx₁.1 hx₁.2
    have heq : S =ᶠ[𝓝 x₁] ψ := by
      filter_upwards [hψe, hψt, hxt] with x h1 h2 h3
      have hgu : g u = lev := (hS x₁ hx₁').2
      exact (huniq x (Set.Ioo_subset_Icc_self h3) (ψ x) (Set.Ioo_subset_Icc_self h2)
        (h1.trans hgu)).symm
    exact hψc.congr_of_eventuallyEq heq
  refine ⟨S, fun x hx => ⟨(hS x (Set.Ioo_subset_Icc_self hx)).1,
    (hS x (Set.Ioo_subset_Icc_self hx)).2, hsmooth x hx, ?_⟩⟩
  have hSd : HasDerivAt S (deriv S x) x :=
    ((hsmooth x hx).differentiableAt (by norm_num)).hasDerivAt
  have hcur := chart_hasDerivAt_curve (hgd (x, S x)) hSd
  have hconst : (fun y => g (y, S y)) =ᶠ[𝓝 x] fun _ => lev := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact (hS y (Set.Ioo_subset_Icc_self hy)).2
  have h0 : fderiv ℝ g (x, S x) (1, deriv S x) = 0 :=
    hcur.unique ((hasDerivAt_const x lev).congr_of_eventuallyEq hconst)
  rw [chart_lin2] at h0
  have hne : fderiv ℝ g (x, S x) (0, 1) ≠ 0 :=
    (hγ.trans_le (hZ x (Set.Ioo_subset_Icc_self hx) (S x)
      (Set.Ioo_subset_Icc_self (hS x (Set.Ioo_subset_Icc_self hx)).1))).ne'
  have : deriv S x = -(fderiv ℝ g (x, S x) (1, 0)) / fderiv ℝ g (x, S x) (0, 1) := by
    field_simp; linarith
  rwa [this] at hSd

/-- The derivative of a directional derivative: `∂_w (∂_v u) = D²u(w, v)`. -/
private theorem chart_d2 {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 2 u) (P v w : ℝ × ℝ) :
    fderiv ℝ (fun Q => fderiv ℝ u Q v) P w = fderiv ℝ (fderiv ℝ u) P w v := by
  have hc : Differentiable ℝ (fderiv ℝ u) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  rw [fderiv_clm_apply (hc P) (differentiableAt_const v)]
  simp

/-- Symmetry of the second derivative of a `C²` function. -/
private theorem chart_symm {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 2 u) (P v w : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ u) P v w = fderiv ℝ (fderiv ℝ u) P w v :=
  (hu.contDiffAt.isSymmSndFDerivAt (by simp)) v w

/-- The second derivative of the root: `S'' = −K(g)/(∂_Z g)³` along the curve, `K` the level
curvature. -/
private theorem chart_root_deriv2 {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 3 g) {S : ℝ → ℝ}
    {U : Set ℝ} (hU : IsOpen U)
    (hS : ∀ y ∈ U, HasDerivAt S (-(fderiv ℝ g (y, S y) (1, 0)) / fderiv ℝ g (y, S y) (0, 1)) y ∧
      fderiv ℝ g (y, S y) (0, 1) ≠ 0) {x : ℝ} (hx : x ∈ U) :
    deriv (deriv S) x = -(levelCurvature g (x, S x)) / fderiv ℝ g (x, S x) (0, 1) ^ 3 := by
  have hg2 : ContDiff ℝ 2 g := hg.of_le (by norm_num)
  have hd1 : ∀ v : ℝ × ℝ, Differentiable ℝ (fun Q => fderiv ℝ g Q v) := by
    intro v
    have : ContDiff ℝ 1 (fun Q => fderiv ℝ g Q v) :=
      (hg.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const |>.of_le (by norm_num)
    exact this.differentiable (by norm_num)
  have heq : deriv S =ᶠ[𝓝 x] fun y =>
      -(fderiv ℝ g (y, S y) (1, 0)) / fderiv ℝ g (y, S y) (0, 1) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (hS y hy).1.deriv
  obtain ⟨hSx, hne⟩ := hS x hx
  set d := -(fderiv ℝ g (x, S x) (1, 0)) / fderiv ℝ g (x, S x) (0, 1) with hd
  have hX := chart_hasDerivAt_curve (u := fun Q => fderiv ℝ g Q (1, 0)) (hd1 _ _) hSx
  have hZ := chart_hasDerivAt_curve (u := fun Q => fderiv ℝ g Q (0, 1)) (hd1 _ _) hSx
  have hT : HasDerivAt (fun y => -(fderiv ℝ g (y, S y) (1, 0)) / fderiv ℝ g (y, S y) (0, 1))
      ((-(fderiv ℝ (fun Q => fderiv ℝ g Q (1, 0)) (x, S x) (1, d)) *
          fderiv ℝ g (x, S x) (0, 1) -
        -(fderiv ℝ g (x, S x) (1, 0)) * fderiv ℝ (fun Q => fderiv ℝ g Q (0, 1)) (x, S x) (1, d)) /
        fderiv ℝ g (x, S x) (0, 1) ^ 2) x := (hX.neg).div hZ hne
  rw [heq.deriv_eq, hT.deriv]
  rw [chart_lin2 (fderiv ℝ (fun Q => fderiv ℝ g Q (1, 0)) (x, S x)),
    chart_lin2 (fderiv ℝ (fun Q => fderiv ℝ g Q (0, 1)) (x, S x))]
  simp only [levelCurvature]
  rw [chart_d2 hg2, chart_d2 hg2, chart_d2 hg2, chart_d2 hg2]
  rw [chart_symm hg2 (x, S x) (1, 0) (0, 1)]
  rw [hd]
  field_simp
  ring

/-- The third derivative through two directional derivatives:
`∂_y (D²u(v, w)) = D³u(y, v, w)`. -/
private theorem chart_d3 {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 3 u) (P v w y : ℝ × ℝ) :
    fderiv ℝ (fun Q => fderiv ℝ (fderiv ℝ u) Q v w) P y =
      fderiv ℝ (fderiv ℝ (fderiv ℝ u)) P y v w := by
  have hc : Differentiable ℝ (fderiv ℝ (fderiv ℝ u)) := by
    have h1 : ContDiff ℝ 2 (fderiv ℝ u) := hu.fderiv_right (m := 2) (by norm_num)
    exact (h1.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hc1 : Differentiable ℝ (fun Q => fderiv ℝ (fderiv ℝ u) Q v) := fun Q =>
    (hc Q).clm_apply (differentiableAt_const v)
  rw [fderiv_clm_apply (hc1 P) (differentiableAt_const w)]
  rw [fderiv_clm_apply (hc P) (differentiableAt_const v)]
  simp

/-- `‖(a, b)‖ = max |a| |b|` on `ℝ × ℝ`. -/
private theorem chart_norm_pair (a b : ℝ) : ‖((a, b) : ℝ × ℝ)‖ = max |a| |b| := by
  simp [Real.norm_eq_abs]

/-- The shear `(X, σ) ↦ (X, S(X) + σ)` and its derivative. -/
private theorem chart_shear_hasFDerivAt {u : ℝ × ℝ → ℝ} {S : ℝ → ℝ} {x σ d : ℝ}
    (hu : DifferentiableAt ℝ u (x, S x + σ)) (hS : HasDerivAt S d x) :
    HasFDerivAt (fun P : ℝ × ℝ => u (P.1, S P.1 + P.2))
      ((fderiv ℝ u (x, S x + σ)).comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (d • ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ))) (x, σ) := by
  have hS' : HasFDerivAt (fun P : ℝ × ℝ => S P.1) (d • ContinuousLinearMap.fst ℝ ℝ ℝ) (x, σ) := by
    have h1 : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) (x, σ) :=
      hasFDerivAt_fst
    have := HasFDerivAt.comp (x, σ) hS.hasFDerivAt h1
    have e : d • ContinuousLinearMap.fst ℝ ℝ ℝ =
        (ContinuousLinearMap.toSpanSingleton ℝ d).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) := by
      ext <;> simp [mul_comm]
    rw [e]; exact this
  have hΦ : HasFDerivAt (fun P : ℝ × ℝ => (P.1, S P.1 + P.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (d • ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)) (x, σ) :=
    hasFDerivAt_fst.prodMk (hS'.add hasFDerivAt_snd)
  exact hu.hasFDerivAt.comp (x, σ) hΦ

/-- The norm of the derivative of `u` after the shear: at most `‖Du‖ (1 + |S'|)`. -/
private theorem chart_shear_norm (L : ℝ × ℝ →L[ℝ] ℝ) (d : ℝ) :
    ‖L.comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (d • ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ))‖ ≤
      ‖L‖ * (1 + |d|) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => ?_)
  obtain ⟨v1, v2⟩ := v
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', add_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, ContinuousLinearMap.coe_snd']
  refine (L.le_opNorm _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [chart_norm_pair, chart_norm_pair]
  have h1 : |v1| ≤ max |v1| |v2| := le_max_left _ _
  have h2 : |v2| ≤ max |v1| |v2| := le_max_right _ _
  have h3 : |d * v1 + v2| ≤ |d| * |v1| + |v2| := by
    rw [← abs_mul]; exact abs_add_le _ _
  have h0 : 0 ≤ max |v1| |v2| := le_max_of_le_left (abs_nonneg _)
  refine max_le (by nlinarith [abs_nonneg d]) ?_
  nlinarith [abs_nonneg d, abs_nonneg v1]

/-- A smooth cutoff equal to `1` on `|X − x₀| ≤ 3r/2` and to `0` on `|X − x₀| ≥ 7r/4`. -/
private theorem chart_cutoff1 (x₀ r : ℝ) (hr : 0 < r) : ∃ θ : ℝ → ℝ, ContDiff ℝ 3 θ ∧
    (∀ x, 0 ≤ θ x ∧ θ x ≤ 1) ∧ (∀ x, |x - x₀| ≤ 3 * r / 2 → θ x = 1) ∧
    (∀ x, 7 * r / 4 ≤ |x - x₀| → θ x = 0) := by
  refine ⟨fun x => Real.smoothTransition (4 * (x - x₀ + 7 * r / 4) / r) *
    Real.smoothTransition (4 * (x₀ + 7 * r / 4 - x) / r), ?_, fun x => ⟨?_, ?_⟩,
    fun x hx => ?_, fun x hx => ?_⟩
  · have := (Real.smoothTransition.contDiff (n := 3))
    fun_prop
  · exact mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  · have := Real.smoothTransition.le_one (4 * (x - x₀ + 7 * r / 4) / r)
    have := Real.smoothTransition.le_one (4 * (x₀ + 7 * r / 4 - x) / r)
    have := Real.smoothTransition.nonneg (4 * (x - x₀ + 7 * r / 4) / r)
    have := Real.smoothTransition.nonneg (4 * (x₀ + 7 * r / 4 - x) / r)
    nlinarith
  · have h := abs_le.mp hx
    dsimp only
    rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, mul_one]
    · rw [le_div_iff₀ hr]; linarith
    · rw [le_div_iff₀ hr]; linarith
  · dsimp only
    rcases le_abs'.mp hx with h | h
    · rw [Real.smoothTransition.zero_of_nonpos, zero_mul]
      apply div_nonpos_of_nonpos_of_nonneg _ hr.le; linarith
    · rw [Real.smoothTransition.zero_of_nonpos (x := 4 * (x₀ + 7 * r / 4 - x) / r), mul_zero]
      apply div_nonpos_of_nonpos_of_nonneg _ hr.le; linarith

/-- A cutoff times a function smooth on an open set containing its support is smooth. -/
private theorem chart_cutoff_mul {θ S : ℝ → ℝ} {U : Set ℝ} (hθ : ContDiff ℝ 3 θ)
    (hS : ∀ x ∈ U, ContDiffAt ℝ 3 S x) (h0 : ∀ x ∉ U, ∀ᶠ y in 𝓝 x, θ y = 0) :
    ContDiff ℝ 3 (fun x => θ x * S x) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x ∈ U
  · exact hθ.contDiffAt.mul (hS x hx)
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [h0 x hx] with y hy
    rw [hy, zero_mul]

/-- The shear derivative applied to `(1, 0)` and `(0, 1)`. -/
private theorem chart_shear_apply (L : ℝ × ℝ →L[ℝ] ℝ) (d : ℝ) :
    (L.comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (d • ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ))) (1, 0) = L (1, d) ∧
    (L.comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (d • ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ))) (0, 1) =
        L (0, 1) := by
  constructor <;> simp

/-- The derivative of `t ↦ u(X, s + t)`. -/
private theorem chart_hasDerivAt_shift {u : ℝ × ℝ → ℝ} {x s σ : ℝ}
    (hu : DifferentiableAt ℝ u (x, s + σ)) :
    HasDerivAt (fun t => u (x, s + t)) (fderiv ℝ u (x, s + σ) (0, 1)) σ := by
  have h1 : HasDerivAt (fun t : ℝ => (x, s + t)) ((0 : ℝ), (1 : ℝ)) σ :=
    (hasDerivAt_const σ x).prodMk ((hasDerivAt_id σ).const_add s)
  exact hu.hasFDerivAt.comp_hasDerivAt σ h1

/-- A `C¹` directional derivative of a `C³` function. -/
private theorem chart_cd1 {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 3 u) (v : ℝ × ℝ) :
    ContDiff ℝ 2 (fun Q => fderiv ℝ u Q v) :=
  (hu.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const

/-- A `C¹` second directional derivative of a `C³` function. -/
private theorem chart_cd2 {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 3 u) (v w : ℝ × ℝ) :
    ContDiff ℝ 1 (fun Q => fderiv ℝ (fderiv ℝ u) Q v w) :=
  (((hu.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).clm_apply
    contDiff_const).clm_apply contDiff_const

/-- `|D²u(v, w)| ≤ ‖D²u‖ ‖v‖ ‖w‖`. -/
private theorem chart_le2 (T : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ) (v w : ℝ × ℝ) :
    |T v w| ≤ ‖T‖ * ‖v‖ * ‖w‖ := by
  rw [← Real.norm_eq_abs]; exact T.le_opNorm₂ v w

/-- `|D³u(y, v, w)| ≤ ‖D³u‖ ‖y‖ ‖v‖ ‖w‖`. -/
private theorem chart_le3 (u : ℝ × ℝ → ℝ) (P y v w : ℝ × ℝ) :
    |fderiv ℝ (fderiv ℝ (fderiv ℝ u)) P y v w| ≤
      ‖iteratedFDeriv ℝ 3 u P‖ * ‖y‖ * ‖v‖ * ‖w‖ := by
  have h1 : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) P y‖ ≤ ‖iteratedFDeriv ℝ 3 u P‖ * ‖y‖ := by
    have e : fderiv ℝ (fderiv ℝ (fderiv ℝ u)) P y =
        iteratedFDeriv ℝ 1 (fderiv ℝ (fderiv ℝ u)) P (fun _ => y) := by
      rw [iteratedFDeriv_one_apply]
    rw [e]
    calc _ ≤ ‖iteratedFDeriv ℝ 1 (fderiv ℝ (fderiv ℝ u)) P‖ * ∏ _ : Fin 1, ‖y‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ 3 u P‖ * ‖y‖ := by
          rw [norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]; simp
  calc |fderiv ℝ (fderiv ℝ (fderiv ℝ u)) P y v w|
      ≤ ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) P y‖ * ‖v‖ * ‖w‖ := chart_le2 _ _ _
    _ ≤ ‖iteratedFDeriv ℝ 3 u P‖ * ‖y‖ * ‖v‖ * ‖w‖ := by gcongr

/-- `‖(1, d)‖ ≤ 1 + |d|` and `‖(0, 1)‖ = 1`. -/
private theorem chart_norm_vec (d : ℝ) :
    ‖((1 : ℝ), d)‖ ≤ 1 + |d| ∧ ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by
  refine ⟨?_, by simp⟩
  rw [chart_norm_pair, abs_one]
  exact max_le (by linarith [abs_nonneg d]) (by linarith)

/-- The norm of the derivative of a directional derivative: `‖D(∂_v u)‖ ≤ ‖D²u‖ ‖v‖`. -/
private theorem chart_norm_d2 {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 2 u) (P v : ℝ × ℝ) :
    ‖fderiv ℝ (fun Q => fderiv ℝ u Q v) P‖ ≤ ‖fderiv ℝ (fderiv ℝ u) P‖ * ‖v‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun w => ?_)
  rw [chart_d2 hu, Real.norm_eq_abs]
  calc _ ≤ ‖fderiv ℝ (fderiv ℝ u) P‖ * ‖w‖ * ‖v‖ := chart_le2 _ _ _
    _ = _ := by ring

/-- The norm of the derivative of a second directional derivative:
`‖D(D²u(v, w))‖ ≤ ‖D³u‖ ‖v‖ ‖w‖`. -/
private theorem chart_norm_d3 {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 3 u) (P v w : ℝ × ℝ) :
    ‖fderiv ℝ (fun Q => fderiv ℝ (fderiv ℝ u) Q v w) P‖ ≤
      ‖iteratedFDeriv ℝ 3 u P‖ * ‖v‖ * ‖w‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun y => ?_)
  rw [chart_d3 hu, Real.norm_eq_abs]
  calc _ ≤ ‖iteratedFDeriv ℝ 3 u P‖ * ‖y‖ * ‖v‖ * ‖w‖ := chart_le3 _ _ _ _ _
    _ = _ := by ring

/-- Lipschitz bound in `σ` of a directional derivative:
`|∂_v u(X, s + σ) − ∂_v u(X, s)| ≤ L|σ|` when `‖D²u‖ ‖v‖ ≤ L` on the segment. -/
private theorem chart_dir_lip {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 2 u) {x s σ L : ℝ}
    {v : ℝ × ℝ}
    (hL : ∀ t ∈ Set.uIcc 0 σ, ‖fderiv ℝ (fderiv ℝ u) (x, s + t)‖ * ‖v‖ ≤ L) :
    |fderiv ℝ u (x, s + σ) v - fderiv ℝ u (x, s) v| ≤ L * |σ| := by
  have hd : Differentiable ℝ (fun Q => fderiv ℝ u Q v) :=
    ((hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable
      (by norm_num)
  have := chart_abs_sub_le (g := fun t => fderiv ℝ u (x, s + t) v)
    (g' := fun t => fderiv ℝ (fderiv ℝ u) (x, s + t) (0, 1) v) (L := L) (σ := σ)
    (fun t => by
      have h := chart_hasDerivAt_shift (u := fun Q => fderiv ℝ u Q v) (x := x) (s := s)
        (σ := t) (hd _)
      rwa [chart_d2 hu] at h)
    (fun t ht => by
      refine le_trans ?_ (hL t ht)
      have := chart_le2 (fderiv ℝ (fderiv ℝ u) (x, s + t)) (0, 1) v
      rw [(chart_norm_vec 0).2, mul_one] at this
      exact this)
  simpa using this

/-- Second-order bound in `σ` of a directional derivative vanishing at `σ = 0`:
`|∂_v u(X, s + σ) − σ D²u(X, s)((0, 1), v)| ≤ L σ²` when `‖D³u‖ ‖v‖ ≤ L` on the segment. -/
private theorem chart_dir_quad {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 3 u) {x s σ L : ℝ}
    {v : ℝ × ℝ} (hv0 : fderiv ℝ u (x, s) v = 0)
    (hL : ∀ t ∈ Set.uIcc 0 σ, ‖iteratedFDeriv ℝ 3 u (x, s + t)‖ * ‖v‖ ≤ L) :
    |fderiv ℝ u (x, s + σ) v - σ * fderiv ℝ (fderiv ℝ u) (x, s) (0, 1) v| ≤ L * σ ^ 2 := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hd : Differentiable ℝ (fun Q => fderiv ℝ u Q v) :=
    ((hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable
      (by norm_num)
  have hd2 : Differentiable ℝ (fun Q => fderiv ℝ (fderiv ℝ u) Q (0, 1) v) :=
    (chart_cd2 hu _ _).differentiable (by norm_num)
  have hL0 : 0 ≤ L := (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans
    (hL 0 Set.left_mem_uIcc)
  have := chart_abs_sub_le (g := fun t => fderiv ℝ u (x, s + t) v -
      t * fderiv ℝ (fderiv ℝ u) (x, s) (0, 1) v)
    (g' := fun t => fderiv ℝ (fderiv ℝ u) (x, s + t) (0, 1) v -
      fderiv ℝ (fderiv ℝ u) (x, s) (0, 1) v) (L := L * |σ|) (σ := σ)
    (fun t => by
      have h := chart_hasDerivAt_shift (u := fun Q => fderiv ℝ u Q v) (x := x) (s := s)
        (σ := t) (hd _)
      rw [chart_d2 hu2] at h
      have := h.sub ((hasDerivAt_id' t).mul_const (fderiv ℝ (fderiv ℝ u) (x, s) (0, 1) v))
      convert this using 1; ring)
    (fun t ht => by
      have h := chart_abs_sub_le (g := fun t' => fderiv ℝ (fderiv ℝ u) (x, s + t') (0, 1) v)
        (g' := fun t' => fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (x, s + t') (0, 1) (0, 1) v)
        (L := L) (σ := t)
        (fun t' => by
          have h := chart_hasDerivAt_shift
            (u := fun Q => fderiv ℝ (fderiv ℝ u) Q (0, 1) v) (x := x) (s := s) (σ := t')
            (hd2 _)
          rwa [chart_d3 hu] at h)
        (fun t' ht' => by
          have hmem : t' ∈ Set.uIcc 0 σ := by
            rcases Set.mem_uIcc.mp ht with h1 | h1 <;> rcases Set.mem_uIcc.mp ht' with h2 | h2 <;>
              exact Set.mem_uIcc.mpr (by first | (left; constructor <;> linarith) |
                (right; constructor <;> linarith))
          refine le_trans ?_ (hL t' hmem)
          have := chart_le3 u (x, s + t') (0, 1) (0, 1) v
          rw [(chart_norm_vec 0).2, mul_one, mul_one] at this
          exact this)
      simp only [add_zero] at h
      calc _ ≤ L * |t| := h
        _ ≤ L * |σ| := mul_le_mul_of_nonneg_left (chart_abs_le_of_mem_uIcc ht) hL0)
  simp only [add_zero, zero_mul, sub_zero, hv0] at this
  calc _ ≤ L * |σ| * |σ| := this
    _ = L * σ ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

/-- `g'` at least `γ` on `[a, b]` gives `g(b) − g(a) ≥ γ (b − a)`. -/
private theorem chart_mono_lower {g g' : ℝ → ℝ} {γ a b : ℝ} (hab : a ≤ b)
    (hg : ∀ t, HasDerivAt g (g' t) t) (hγ : ∀ t ∈ Set.Icc a b, γ ≤ g' t) :
    γ * (b - a) ≤ g b - g a :=
  (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv
    (fun t _ => (hg t).continuousAt.continuousWithinAt)
    (fun t _ => (hg t).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [(hg t).deriv]; exact hγ t (interior_subset ht))
    a ⟨le_rfl, hab⟩ b ⟨hab, le_rfl⟩ hab

/-- Shearing the variable of integration: `∫ K(X, S(X) + σ) = ∫ K`. -/
private theorem chart_shear_integral {K : ℝ × ℝ → ℂ} (S : ℝ → ℝ) (hK : Integrable K)
    (hK' : Integrable (fun P : ℝ × ℝ => K (P.1, S P.1 + P.2))) :
    ∫ P : ℝ × ℝ, K (P.1, S P.1 + P.2) = ∫ P, K P := by
  have e1 : ∫ P : ℝ × ℝ, K (P.1, S P.1 + P.2) =
      ∫ P : ℝ × ℝ, K (P.1, S P.1 + P.2) ∂((volume : Measure ℝ).prod volume) := rfl
  have e2 : ∫ P, K P = ∫ P, K P ∂((volume : Measure ℝ).prod volume) := rfl
  rw [e1, e2, integral_prod _ hK', integral_prod _ hK]
  congr 1; funext x
  exact integral_add_left_eq_self (fun z => K (x, z)) (S x)

/-- A continuous function vanishing off `[p, q] × [p', q']` is integrable. -/
private theorem chart_integrable_rect {K : ℝ × ℝ → ℂ} {p q p' q' : ℝ} (hK : Continuous K)
    (h0 : ∀ x z, (x ∉ Set.Icc p q ∨ z ∉ Set.Icc p' q') → K (x, z) = 0) : Integrable K := by
  refine hK.integrable_of_hasCompactSupport (HasCompactSupport.intro
    ((isCompact_Icc (a := p) (b := q)).prod (isCompact_Icc (a := p') (b := q')))
    (fun P hP => ?_))
  obtain ⟨x, z⟩ := P
  rw [Set.mem_prod, not_and_or] at hP
  exact h0 x z hP

/-- The estimate for one box near the level set, in coordinates where `∂_Z g ≥ γ`: an amplitude
`a` supported in the box of radius `r` around a point where `|g − λ| ≤ γr`, with derivative
bounds `B₁` and level curvature at least `c₁` on the level set in a window around the box, gives
`|∫ e^{i(ξX + ζZ)} a/(g − λ − iε)| ≤ C (1 + |ζ| c₁/B₁³)^{−1/2} (1 + ε|ζ|)^{−2}`. -/
private theorem chart_box (B₁ γ c₁ r : ℝ) (hB₁ : 0 < B₁) (hγ : 0 < γ) (hc₁ : 0 ≤ c₁)
    (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g a : ℝ × ℝ → ℝ) (x₀ z₀ lev ε ξ ζ : ℝ),
    ContDiff ℝ 3 g → ContDiff ℝ 3 a → 0 < ε → ε ≤ 1 → |g (x₀, z₀) - lev| ≤ γ * r →
    (∀ P : ℝ × ℝ, a P ≠ 0 → |P.1 - x₀| ≤ r ∧ |P.2 - z₀| ≤ r) →
    (∀ P : ℝ × ℝ, |P.1 - x₀| ≤ 2 * r → |P.2 - z₀| ≤ 3 * (r * (2 + 4 * B₁ / γ)) →
      γ ≤ fderiv ℝ g P (0, 1) ∧ ‖fderiv ℝ g P‖ ≤ B₁ ∧ ‖fderiv ℝ (fderiv ℝ g) P‖ ≤ B₁ ∧
      ‖iteratedFDeriv ℝ 3 g P‖ ≤ B₁ ∧ |a P| ≤ B₁ ∧ ‖fderiv ℝ a P‖ ≤ B₁ ∧
      ‖fderiv ℝ (fderiv ℝ a) P‖ ≤ B₁ ∧ ‖iteratedFDeriv ℝ 3 a P‖ ≤ B₁ ∧
      (g P = lev → c₁ ≤ |levelCurvature g P|)) →
    ‖∫ P : ℝ × ℝ, Complex.exp (Complex.I * ((ξ * P.1 + ζ * P.2 : ℝ) : ℂ)) * (a P : ℂ) /
        (((g P - lev : ℝ) : ℂ) - Complex.I * ε)‖ ≤
      C * (1 + |ζ| * c₁ / B₁ ^ 3) ^ (-(1 / 2 : ℝ)) / (1 + ε * |ζ|) ^ 2 := by
  set Hh := r * (2 + 4 * B₁ / γ) with hHh
  have hBγ : 0 ≤ B₁ / γ := by positivity
  have hrH : 2 * r ≤ Hh := by
    have : 0 ≤ r * (4 * B₁ / γ) := by positivity
    rw [hHh]; nlinarith
  set M := B₁ * (1 + B₁ / γ) with hMdef
  have hM0 : 0 ≤ M := by positivity
  have hBM : B₁ ≤ M := by rw [hMdef]; nlinarith
  obtain ⟨C, hC, hcore⟩ := chart_core M γ (r + Hh) (2 * r) hM0 hγ (by linarith) (by linarith)
  refine ⟨C, hC, ?_⟩
  intro g a x₀ z₀ lev ε ξ ζ hg ha hε hε1 hlev hsupp hwin
  have hgd : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hg2 : ContDiff ℝ 2 g := hg.of_le (by norm_num)
  have ha2 : ContDiff ℝ 2 a := ha.of_le (by norm_num)
  have had : Differentiable ℝ a := ha.differentiable (by norm_num)
  have hW : ∀ x z : ℝ, |x - x₀| ≤ 2 * r → |z - z₀| ≤ 3 * Hh → _ := fun x z hx hz =>
    hwin (x, z) hx hz
  -- `g − λ` changes sign along vertical segments
  have hside : ∀ x ∈ Set.Icc (x₀ - 2 * r) (x₀ + 2 * r),
      g (x, z₀ - Hh) < lev ∧ lev < g (x, z₀ + Hh) := by
    intro x hx
    have hx' : |x - x₀| ≤ 2 * r := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h1 : |g (x, z₀) - g (x₀, z₀)| ≤ B₁ * |x - x₀| := by
      have := chart_abs_sub_le (g := fun t => g (x₀ + t, z₀))
        (g' := fun t => fderiv ℝ g (x₀ + t, z₀) (1, 0)) (L := B₁) (σ := x - x₀)
        (fun t => by
          have hc : HasDerivAt (fun t : ℝ => (x₀ + t, z₀)) ((1 : ℝ), (0 : ℝ)) t :=
            ((hasDerivAt_id t).const_add x₀).prodMk (hasDerivAt_const t z₀)
          exact (hgd _).hasFDerivAt.comp_hasDerivAt t hc)
        (fun t ht => by
          have hm := chart_abs_le_of_mem_uIcc ht
          have hw := hW (x₀ + t) z₀ (by rw [add_sub_cancel_left]; linarith)
            (by rw [sub_self, abs_zero]; positivity)
          exact (chart_apply_le _ _ (by simp)).trans hw.2.1)
      simpa using this
    have h2 : γ * (z₀ + Hh - z₀) ≤ g (x, z₀ + Hh) - g (x, z₀) :=
      chart_mono_lower (g := fun t => g (x, t)) (g' := fun t => fderiv ℝ g (x, t) (0, 1))
        (by linarith) (fun t => chart_hasDerivAt_snd (hgd _))
        (fun t ht => (hW x t hx' (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)).1)
    have h3 : γ * (z₀ - (z₀ - Hh)) ≤ g (x, z₀) - g (x, z₀ - Hh) :=
      chart_mono_lower (g := fun t => g (x, t)) (g' := fun t => fderiv ℝ g (x, t) (0, 1))
        (by linarith) (fun t => chart_hasDerivAt_snd (hgd _))
        (fun t ht => (hW x t hx' (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)).1)
    have hlev' := abs_le.mp hlev
    have h1' := abs_le.mp h1
    have h4 : B₁ * |x - x₀| ≤ B₁ * (2 * r) := mul_le_mul_of_nonneg_left hx' hB₁.le
    have hγH : γ * Hh = 2 * γ * r + 4 * B₁ * r := by rw [hHh]; field_simp
    constructor <;> nlinarith
  -- the level curve
  obtain ⟨S, hS⟩ := chart_root hg (x₀ := x₀) (z₀ := z₀) (w := 2 * r) (h := Hh) (lev := lev)
    (by linarith) hγ
    (fun x hx z hz => (hW x z (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      (abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩)).1)
    (fun x hx => (hside x hx).1) (fun x hx => (hside x hx).2)
  have hU : ∀ x, |x - x₀| < 2 * r → x ∈ Set.Ioo (x₀ - 2 * r) (x₀ + 2 * r) := fun x hx =>
    ⟨by linarith [(abs_lt.mp hx).1], by linarith [(abs_lt.mp hx).2]⟩
  obtain ⟨θ, hθc, hθ01, hθ1, hθ0⟩ := chart_cutoff1 x₀ r hr
  set St : ℝ → ℝ := fun x => θ x * S x + (1 - θ x) * z₀ with hSt
  have hθS : ContDiff ℝ 3 (fun x => θ x * S x) :=
    chart_cutoff_mul hθc (U := Set.Ioo (x₀ - 2 * r) (x₀ + 2 * r)) (fun x hx => (hS x hx).2.2.1)
      (fun x hx => by
        have h2r : 2 * r ≤ |x - x₀| := by
          by_contra hcon; push Not at hcon; exact hx (hU x hcon)
        have hopen : IsOpen {y : ℝ | 7 * r / 4 < |y - x₀|} :=
          isOpen_lt continuous_const (by fun_prop)
        filter_upwards [hopen.mem_nhds (show 7 * r / 4 < |x - x₀| by linarith)] with y hy
        exact hθ0 y hy.le)
  have hStc : ContDiff ℝ 3 St := hθS.add ((contDiff_const.sub hθc).mul contDiff_const)
  have hStd : Differentiable ℝ St := hStc.differentiable (by norm_num)
  have hnear : ∀ x, |x - x₀| < 3 * r / 2 → St =ᶠ[𝓝 x] S := by
    intro x hx
    have hopen : IsOpen {y : ℝ | |y - x₀| < 3 * r / 2} := isOpen_lt (by fun_prop) continuous_const
    filter_upwards [hopen.mem_nhds hx] with y hy
    simp only [St, hθ1 y (le_of_lt hy)]; ring
  have hStr : ∀ x, |St x - z₀| ≤ Hh := by
    intro x
    have e : St x - z₀ = θ x * (S x - z₀) := by simp only [St]; ring
    rw [e, abs_mul, abs_of_nonneg (hθ01 x).1]
    by_cases hx : |x - x₀| < 2 * r
    · have := (hS x (hU x hx)).1
      have h' : |S x - z₀| ≤ Hh := abs_le.mpr ⟨by linarith [this.1], by linarith [this.2]⟩
      calc θ x * |S x - z₀| ≤ 1 * Hh := mul_le_mul (hθ01 x).2 h' (abs_nonneg _) zero_le_one
        _ = Hh := one_mul _
    · push Not at hx
      rw [hθ0 x (by linarith), zero_mul]; linarith
  -- the data on `[x₀ − r, x₀ + r]`
  have hpq : ∀ x ∈ Set.Icc (x₀ - r) (x₀ + r), |x - x₀| ≤ r := fun x hx =>
    abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hθx : ∀ x, |x - x₀| ≤ r → θ x = 1 := fun x hx => hθ1 x (by linarith)
  have hStS : ∀ x, |x - x₀| ≤ r → St x = S x := fun x hx => by
    simp only [St, hθx x hx]; ring
  have hxU : ∀ x, |x - x₀| ≤ r → x ∈ Set.Ioo (x₀ - 2 * r) (x₀ + 2 * r) := fun x hx =>
    hU x (by linarith)
  have hSz : ∀ x, |x - x₀| ≤ r → |S x - z₀| < Hh := fun x hx => by
    have := (hS x (hxU x hx)).1
    exact abs_lt.mpr ⟨by linarith [this.1], by linarith [this.2]⟩
  set dS : ℝ → ℝ := fun x => -(fderiv ℝ g (x, S x) (1, 0)) / fderiv ℝ g (x, S x) (0, 1)
    with hdS
  have hStD : ∀ x, |x - x₀| ≤ r → HasDerivAt St (dS x) x := fun x hx =>
    (hS x (hxU x hx)).2.2.2.congr_of_eventuallyEq (hnear x (by linarith))
  have hwinS : ∀ x, |x - x₀| ≤ r → ∀ t, |t| ≤ r + Hh → _ := fun x hx t ht =>
    hW x (S x + t) (by linarith) (by
      have := hSz x hx
      calc |S x + t - z₀| = |(S x - z₀) + t| := by ring_nf
        _ ≤ |S x - z₀| + |t| := abs_add_le _ _
        _ ≤ 3 * Hh := by linarith)
  have hdSb : ∀ x, |x - x₀| ≤ r → |dS x| ≤ B₁ / γ := by
    intro x hx
    have hw := hwinS x hx 0 (by rw [abs_zero]; linarith)
    rw [add_zero] at hw
    have hZ : γ ≤ fderiv ℝ g (x, S x) (0, 1) := hw.1
    have hX : |fderiv ℝ g (x, S x) (1, 0)| ≤ B₁ := (chart_apply_le _ _ (by simp)).trans hw.2.1
    simp only [dS]
    rw [abs_div, abs_neg, abs_of_pos (hγ.trans_le hZ), div_le_div_iff₀ (hγ.trans_le hZ) hγ]
    nlinarith [abs_nonneg (fderiv ℝ g (x, S x) (1, 0))]
  have hv1 : ∀ x, |x - x₀| ≤ r → ‖((1 : ℝ), dS x)‖ ≤ 1 + B₁ / γ := fun x hx =>
    (chart_norm_vec _).1.trans (by linarith [hdSb x hx])
  have hv01 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := (chart_norm_vec 0).2
  -- the functions in fibre coordinates
  set c : ℝ × ℝ → ℝ := fun P => a (P.1, St P.1 + P.2) with hcdef
  set cσ : ℝ × ℝ → ℝ := fun P => fderiv ℝ a (P.1, St P.1 + P.2) (0, 1) with hcσdef
  set cσσ : ℝ × ℝ → ℝ := fun P => fderiv ℝ (fderiv ℝ a) (P.1, St P.1 + P.2) (0, 1) (0, 1)
    with hcσσdef
  set F : ℝ × ℝ → ℝ := fun P => g (P.1, St P.1 + P.2) - lev with hFdef
  set Fσ : ℝ × ℝ → ℝ := fun P => fderiv ℝ g (P.1, St P.1 + P.2) (0, 1) with hFσdef
  set Fσσ : ℝ × ℝ → ℝ := fun P => fderiv ℝ (fderiv ℝ g) (P.1, St P.1 + P.2) (0, 1) (0, 1)
    with hFσσdef
  set β : ℝ → ℝ := fun x => θ x * fderiv ℝ g (x, St x) (0, 1) + (1 - θ x) * γ with hβdef
  set φ : ℝ → ℝ := fun x => ξ * x + ζ * St x with hφdef
  have hΦc : ContDiff ℝ 3 (fun P : ℝ × ℝ => (P.1, St P.1 + P.2)) :=
    contDiff_fst.prodMk ((hStc.comp contDiff_fst).add contDiff_snd)
  have hΦc2 : ContDiff ℝ 2 (fun P : ℝ × ℝ => (P.1, St P.1 + P.2)) := hΦc.of_le (by norm_num)
  have hΦc1 : ContDiff ℝ 1 (fun P : ℝ × ℝ => (P.1, St P.1 + P.2)) := hΦc.of_le (by norm_num)
  have hcc : ContDiff ℝ 1 c := (ha.comp hΦc).of_le (by norm_num)
  have hcσc : ContDiff ℝ 1 cσ := ((chart_cd1 ha (0, 1)).comp hΦc2).of_le (by norm_num)
  have hcσσc : ContDiff ℝ 1 cσσ := (chart_cd2 ha (0, 1) (0, 1)).comp hΦc1
  have hFc : ContDiff ℝ 1 F := ((hg.comp hΦc).sub contDiff_const).of_le (by norm_num)
  have hFσc : ContDiff ℝ 1 Fσ := ((chart_cd1 hg (0, 1)).comp hΦc2).of_le (by norm_num)
  have hFσσc : ContDiff ℝ 1 Fσσ := (chart_cd2 hg (0, 1) (0, 1)).comp hΦc1
  have hβc : ContDiff ℝ 1 β := by
    have h1 : ContDiff ℝ 2 (fun x => fderiv ℝ g (x, St x) (0, 1)) :=
      (chart_cd1 hg (0, 1)).comp (contDiff_id.prodMk (hStc.of_le (by norm_num)))
    exact (((hθc.of_le (by norm_num)).mul h1).add
      ((contDiff_const.sub hθc).mul contDiff_const |>.of_le (by norm_num))).of_le (by norm_num)
  have hφc : ContDiff ℝ 2 φ :=
    (contDiff_const.mul contDiff_id).add (contDiff_const.mul (hStc.of_le (by norm_num)))
  have hFσd : Differentiable ℝ Fσ := hFσc.differentiable (by norm_num)
  -- σ-derivatives
  have hd : ∀ x σ, HasDerivAt (fun t => c (x, t)) (cσ (x, σ)) σ ∧
      HasDerivAt (fun t => cσ (x, t)) (cσσ (x, σ)) σ ∧
      HasDerivAt (fun t => F (x, t)) (Fσ (x, σ)) σ ∧
      HasDerivAt (fun t => Fσ (x, t)) (Fσσ (x, σ)) σ := by
    intro x σ
    refine ⟨chart_hasDerivAt_shift (u := a) (x := x) (s := St x) (σ := σ) (had _), ?_,
      (chart_hasDerivAt_shift (u := g) (x := x) (s := St x) (σ := σ) (hgd _)).sub_const lev, ?_⟩
    · have h := chart_hasDerivAt_shift (u := fun Q => fderiv ℝ a Q (0, 1)) (x := x) (s := St x)
        (σ := σ) ((chart_cd1 ha (0, 1)).differentiable (by norm_num) _)
      rwa [chart_d2 ha2] at h
    · have h := chart_hasDerivAt_shift (u := fun Q => fderiv ℝ g Q (0, 1)) (x := x) (s := St x)
        (σ := σ) ((chart_cd1 hg (0, 1)).differentiable (by norm_num) _)
      rwa [chart_d2 hg2] at h
  -- support
  have hsupp' : ∀ x σ, (x ∉ Set.Icc (x₀ - r) (x₀ + r) ∨ σ ∉ Set.Icc (-(r + Hh)) (r + Hh)) →
      c (x, σ) = 0 := by
    intro x σ h
    by_contra hne
    obtain ⟨h1, h2⟩ := hsupp _ hne
    simp only at h1 h2
    have h3 := hStr x
    rcases h with h | h
    · exact h ⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h1).2]⟩
    · exact h ⟨by linarith [(abs_le.mp h2).1, (abs_le.mp h3).2],
        by linarith [(abs_le.mp h2).2, (abs_le.mp h3).1]⟩
  have hβγ : ∀ x, γ ≤ β x := by
    intro x
    simp only [β]
    by_cases hx : |x - x₀| ≤ 2 * r
    · have hw := (hW x (St x) hx (by linarith [hStr x])).1
      nlinarith [hθ01 x]
    · push Not at hx
      rw [hθ0 x (by linarith)]; simp
  have hβF : ∀ x ∈ Set.Icc (x₀ - r) (x₀ + r), F (x, 0) = 0 ∧ β x = Fσ (x, 0) ∧
      deriv β x = fderiv ℝ Fσ (x, 0) (1, 0) := by
    intro x hx
    have hx' := hpq x hx
    refine ⟨?_, ?_, ?_⟩
    · show g (x, St x + 0) - lev = 0
      rw [add_zero, hStS x hx', (hS x (hxU x hx')).2.1, sub_self]
    · show θ x * fderiv ℝ g (x, St x) (0, 1) + (1 - θ x) * γ = fderiv ℝ g (x, St x + 0) (0, 1)
      rw [hθx x hx', add_zero]; ring
    · have heq : β =ᶠ[𝓝 x] fun y => Fσ (y, 0) := by
        have hopen : IsOpen {y : ℝ | |y - x₀| < 3 * r / 2} :=
          isOpen_lt (by fun_prop) continuous_const
        filter_upwards [hopen.mem_nhds (show |x - x₀| < 3 * r / 2 by linarith)] with y hy
        show θ y * fderiv ℝ g (y, St y) (0, 1) + (1 - θ y) * γ = fderiv ℝ g (y, St y + 0) (0, 1)
        rw [hθ1 y hy.le, add_zero]; ring
      rw [heq.deriv_eq]
      exact (chart_hasDerivAt_fst hFσd x 0).deriv
  -- the phase
  have hφκ : ∀ x ∈ Set.Icc (x₀ - r) (x₀ + r), |ζ| * c₁ / B₁ ^ 3 ≤ |deriv (deriv φ) x| := by
    intro x hx
    have hx' := hpq x hx
    have hdφ : deriv φ = fun y => ξ + ζ * deriv St y := by
      funext y
      have h := ((hasDerivAt_id y).const_mul ξ).add ((hStd y).hasDerivAt.const_mul ζ)
      rw [mul_one] at h
      exact h.deriv
    have hStd2 : Differentiable ℝ (deriv St) := by
      have h3 : ContDiff ℝ (2 + 1) St := hStc
      exact ((contDiff_succ_iff_deriv.mp h3).2.2).differentiable (by norm_num)
    have h2 : deriv (deriv φ) x = ζ * deriv (deriv St) x := by
      rw [hdφ]
      exact (((hStd2 x).hasDerivAt.const_mul ζ).const_add ξ).deriv
    have h3 : deriv (deriv St) x = deriv (deriv S) x :=
      ((hnear x (by linarith)).deriv).deriv_eq
    have hne : ∀ y ∈ Set.Ioo (x₀ - 2 * r) (x₀ + 2 * r),
        HasDerivAt S (-(fderiv ℝ g (y, S y) (1, 0)) / fderiv ℝ g (y, S y) (0, 1)) y ∧
          fderiv ℝ g (y, S y) (0, 1) ≠ 0 := by
      intro y hy
      refine ⟨(hS y hy).2.2.2, ?_⟩
      have := (hS y hy).1
      have hw := hW y (S y) (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)
        (abs_le.mpr ⟨by linarith [this.1], by linarith [this.2]⟩)
      exact (hγ.trans_le hw.1).ne'
    have h4 := chart_root_deriv2 hg isOpen_Ioo hne (hxU x hx')
    rw [h2, h3, h4]
    have hw := hwinS x hx' 0 (by rw [abs_zero]; linarith)
    rw [add_zero] at hw
    have hZ : γ ≤ fderiv ℝ g (x, S x) (0, 1) := hw.1
    have hZB : fderiv ℝ g (x, S x) (0, 1) ≤ B₁ :=
      (le_abs_self _).trans ((chart_apply_le _ _ (by simp)).trans hw.2.1)
    have hK : c₁ ≤ |levelCurvature g (x, S x)| := hw.2.2.2.2.2.2.2.2 (hS x (hxU x hx')).2.1
    have hZ0 : 0 < fderiv ℝ g (x, S x) (0, 1) := hγ.trans_le hZ
    rw [abs_mul, abs_div, abs_neg, abs_pow, abs_of_pos hZ0, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact div_le_div₀ (abs_nonneg _) hK (by positivity) (pow_le_pow_left₀ hZ0.le hZB 3)
  -- the bounds on the region
  have hreg : ∀ x ∈ Set.Icc (x₀ - r) (x₀ + r), ∀ σ ∈ Set.Icc (-(r + Hh)) (r + Hh),
      γ ≤ Fσ (x, σ) ∧
      |c (x, σ)| ≤ M ∧ ‖fderiv ℝ c (x, σ)‖ ≤ M ∧ |cσ (x, σ)| ≤ M ∧
      ‖fderiv ℝ cσ (x, σ)‖ ≤ M ∧ |cσσ (x, σ)| ≤ M ∧ ‖fderiv ℝ cσσ (x, σ)‖ ≤ M ∧
      |Fσ (x, σ)| ≤ M ∧ ‖fderiv ℝ Fσ (x, σ)‖ ≤ M ∧ |Fσσ (x, σ)| ≤ M ∧
      ‖fderiv ℝ Fσσ (x, σ)‖ ≤ M ∧ |fderiv ℝ F (x, σ) (1, 0)| ≤ M * |σ| ∧
      |fderiv ℝ F (x, σ) (1, 0) - σ * fderiv ℝ Fσ (x, 0) (1, 0)| ≤ M * σ ^ 2 ∧
      |fderiv ℝ c (x, σ) (1, 0) - fderiv ℝ c (x, 0) (1, 0)| ≤ M * |σ| := by
    intro x hx σ hσ
    have hx' := hpq x hx
    have hσ' : |σ| ≤ r + Hh := abs_le.mpr hσ
    have hSt := hStS x hx'
    have hD := hStD x hx'
    have hwt : ∀ t, |t| ≤ r + Hh → γ ≤ fderiv ℝ g (x, St x + t) (0, 1) ∧
        ‖fderiv ℝ g (x, St x + t)‖ ≤ B₁ ∧ ‖fderiv ℝ (fderiv ℝ g) (x, St x + t)‖ ≤ B₁ ∧
        ‖iteratedFDeriv ℝ 3 g (x, St x + t)‖ ≤ B₁ ∧ |a (x, St x + t)| ≤ B₁ ∧
        ‖fderiv ℝ a (x, St x + t)‖ ≤ B₁ ∧ ‖fderiv ℝ (fderiv ℝ a) (x, St x + t)‖ ≤ B₁ ∧
        ‖iteratedFDeriv ℝ 3 a (x, St x + t)‖ ≤ B₁ := by
      intro t ht
      have h := hwinS x hx' t ht
      rw [hSt]
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
        h.2.2.2.2.2.2.2.1⟩
    have hwu : ∀ t ∈ Set.uIcc 0 σ, |t| ≤ r + Hh := fun t ht =>
      (chart_abs_le_of_mem_uIcc ht).trans hσ'
    obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8⟩ := hwt σ hσ'
    have hdb : |dS x| ≤ B₁ / γ := hdSb x hx'
    have hv : ‖((1 : ℝ), dS x)‖ ≤ 1 + B₁ / γ := hv1 x hx'
    have hMul : ∀ b : ℝ, 0 ≤ b → b ≤ B₁ → b * (1 + |dS x|) ≤ M := fun b hb0 hb => by
      rw [hMdef]; exact mul_le_mul hb (by linarith) (by positivity) hB₁.le
    have hMul' : ∀ b : ℝ, 0 ≤ b → b ≤ B₁ → b * ‖((1 : ℝ), dS x)‖ ≤ M := fun b hb0 hb => by
      rw [hMdef]; exact mul_le_mul hb hv (norm_nonneg _) hB₁.le
    have hdu : ∀ (u : ℝ × ℝ → ℝ) (σ' : ℝ), Differentiable ℝ u →
        HasFDerivAt (fun P : ℝ × ℝ => u (P.1, St P.1 + P.2))
          ((fderiv ℝ u (x, St x + σ')).comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
            (dS x • ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ))) (x, σ') :=
      fun u σ' hu => chart_shear_hasFDerivAt (hu _) hD
    have hd1a : Differentiable ℝ (fun Q => fderiv ℝ a Q (0, 1)) :=
      (chart_cd1 ha (0, 1)).differentiable (by norm_num)
    have hd2a : Differentiable ℝ (fun Q => fderiv ℝ (fderiv ℝ a) Q (0, 1) (0, 1)) :=
      (chart_cd2 ha (0, 1) (0, 1)).differentiable one_ne_zero
    have hd1g : Differentiable ℝ (fun Q => fderiv ℝ g Q (0, 1)) :=
      (chart_cd1 hg (0, 1)).differentiable (by norm_num)
    have hd2g : Differentiable ℝ (fun Q => fderiv ℝ (fderiv ℝ g) Q (0, 1) (0, 1)) :=
      (chart_cd2 hg (0, 1) (0, 1)).differentiable one_ne_zero
    have hcD : HasFDerivAt c _ (x, σ) := hdu a σ had
    have hcD0 : HasFDerivAt c _ (x, 0) := hdu a 0 had
    have hcσD : HasFDerivAt cσ _ (x, σ) := hdu _ σ hd1a
    have hcσσD : HasFDerivAt cσσ _ (x, σ) := hdu _ σ hd2a
    have hFσD : HasFDerivAt Fσ _ (x, σ) := hdu _ σ hd1g
    have hFσD0 : HasFDerivAt Fσ _ (x, 0) := hdu _ 0 hd1g
    have hFσσD : HasFDerivAt Fσσ _ (x, σ) := hdu _ σ hd2g
    have hFD : HasFDerivAt F _ (x, σ) := (hdu g σ hgd).sub_const lev
    have h0 : fderiv ℝ g (x, St x) (1, dS x) = 0 := by
      have hZ := (hwt 0 (by rw [abs_zero]; linarith)).1
      rw [add_zero] at hZ
      rw [chart_lin2, hSt]
      rw [hSt] at hZ
      have hZ0 : fderiv ℝ g (x, S x) (0, 1) ≠ 0 := (hγ.trans_le hZ).ne'
      simp only [dS]
      field_simp
      ring
    refine ⟨w1, w5.trans hBM, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hcD.fderiv]; exact (chart_shear_norm _ _).trans (hMul _ (norm_nonneg _) w6)
    · exact ((chart_apply_le _ _ hv01.le).trans w6).trans hBM
    · rw [hcσD.fderiv]
      refine (chart_shear_norm _ _).trans (hMul _ (norm_nonneg _) ?_)
      exact (chart_norm_d2 ha2 _ _).trans (by rw [hv01, mul_one]; exact w7)
    · have := chart_le2 (fderiv ℝ (fderiv ℝ a) (x, St x + σ)) (0, 1) (0, 1)
      rw [hv01, mul_one, mul_one] at this
      exact (this.trans w7).trans hBM
    · rw [hcσσD.fderiv]
      refine (chart_shear_norm _ _).trans (hMul _ (norm_nonneg _) ?_)
      exact (chart_norm_d3 ha _ _ _).trans (by rw [hv01, mul_one, mul_one]; exact w8)
    · exact ((chart_apply_le _ _ hv01.le).trans w2).trans hBM
    · rw [hFσD.fderiv]
      refine (chart_shear_norm _ _).trans (hMul _ (norm_nonneg _) ?_)
      exact (chart_norm_d2 hg2 _ _).trans (by rw [hv01, mul_one]; exact w3)
    · have := chart_le2 (fderiv ℝ (fderiv ℝ g) (x, St x + σ)) (0, 1) (0, 1)
      rw [hv01, mul_one, mul_one] at this
      exact (this.trans w3).trans hBM
    · rw [hFσσD.fderiv]
      refine (chart_shear_norm _ _).trans (hMul _ (norm_nonneg _) ?_)
      exact (chart_norm_d3 hg _ _ _).trans (by rw [hv01, mul_one, mul_one]; exact w4)
    · rw [hFD.fderiv, (chart_shear_apply _ _).1]
      have := chart_dir_lip hg2 (x := x) (s := St x) (σ := σ) (v := ((1 : ℝ), dS x)) (L := M)
        (fun t ht => hMul' _ (by positivity) (hwt t (hwu t ht)).2.2.1)
      rwa [h0, sub_zero] at this
    · rw [hFD.fderiv, (chart_shear_apply _ _).1, hFσD0.fderiv, (chart_shear_apply _ _).1,
        add_zero, chart_d2 hg2, chart_symm hg2 _ ((1 : ℝ), dS x) ((0 : ℝ), (1 : ℝ))]
      exact chart_dir_quad hg (x := x) (s := St x) (σ := σ) (v := ((1 : ℝ), dS x)) h0
        (fun t ht => hMul' _ (norm_nonneg _) (hwt t (hwu t ht)).2.2.2.1)
    · rw [hcD.fderiv, (chart_shear_apply _ _).1, hcD0.fderiv, (chart_shear_apply _ _).1,
        add_zero]
      exact chart_dir_lip ha2 (x := x) (s := St x) (σ := σ) (v := ((1 : ℝ), dS x))
        (fun t ht => hMul' _ (by positivity) (hwt t (hwu t ht)).2.2.2.2.2.2.1)
  -- apply the model estimate
  have key := hcore (x₀ - r) (x₀ + r) c cσ cσσ F Fσ Fσσ β φ ε ζ (|ζ| * c₁ / B₁ ^ 3) (by ring)
    hε hε1 (by positivity) hcc hcσc hcσσc hFc hFσc hFσσc hβc hφc hφκ hd hsupp' hβγ hβF hreg
  set K : ℝ × ℝ → ℂ := fun P => Complex.exp (Complex.I * ((ξ * P.1 + ζ * P.2 : ℝ) : ℂ)) *
    (a P : ℂ) / (((g P - lev : ℝ) : ℂ) - Complex.I * ε) with hK
  have hne : ∀ z : ℝ, (z : ℂ) - Complex.I * ε ≠ 0 := fun z => chart_sub_I_ne hε
  have hKc : Continuous K := by
    have := hg.continuous; have := ha.continuous
    simp only [K, div_eq_mul_inv]
    fun_prop (disch := first | exact hne _ | exact fun _ => hne _)
  have hKint : Integrable K := chart_integrable_rect (p := x₀ - r) (q := x₀ + r)
    (p' := z₀ - r) (q' := z₀ + r) hKc (fun x z h => by
      by_contra hne'
      have ha0 : a (x, z) ≠ 0 := by intro h0; apply hne'; simp [K, h0]
      obtain ⟨h1, h2⟩ := hsupp _ ha0
      simp only at h1 h2
      rcases h with h | h
      · exact h ⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h1).2]⟩
      · exact h ⟨by linarith [(abs_le.mp h2).1], by linarith [(abs_le.mp h2).2]⟩)
  have hpt : ∀ P : ℝ × ℝ, K (P.1, St P.1 + P.2) =
      Complex.exp (Complex.I * ((φ P.1 + ζ * P.2 : ℝ) : ℂ)) * (c P : ℂ) /
        ((F P : ℂ) - Complex.I * ε) := by
    intro P
    have e : ξ * P.1 + ζ * (St P.1 + P.2) = ξ * P.1 + ζ * St P.1 + ζ * P.2 := by ring
    simp only [K, φ, c, F]
    rw [e]
  have hK'int : Integrable (fun P : ℝ × ℝ => K (P.1, St P.1 + P.2)) :=
    chart_integrable_box (p := x₀ - r) (q := x₀ + r) (ρ := r + Hh)
      (hKc.comp hΦc.continuous) (fun x σ h => by
        have e := hpt (x, σ)
        simp only at e ⊢
        rw [e, show c (x, σ) = 0 from hsupp' x σ h]
        simp)
  have heq := chart_shear_integral St hKint hK'int
  rw [← heq, integral_congr_ae (Eventually.of_forall hpt)]
  exact key

/-! ### Extension beyond the square -/

/-- Gluing across a line: a `Cⁿ` function whose derivatives of order at most `n` vanish on the
line `{ℓ = a}`, cut off to the half-plane `{ℓ > a}`, is `Cⁿ`, and its derivatives are the cut-off
derivatives. -/
private theorem chart_glue (ℓ : ℝ × ℝ →L[ℝ] ℝ) (a : ℝ) (n : ℕ) :
    ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (h : ℝ × ℝ → F), ContDiff ℝ n h →
      (∀ P, ℓ P = a → ∀ k ≤ n, iteratedFDeriv ℝ k h P = 0) →
      ContDiff ℝ n (fun P => if a < ℓ P then h P else 0) ∧
      ∀ k ≤ n, ∀ P, iteratedFDeriv ℝ k (fun P => if a < ℓ P then h P else 0) P =
        if a < ℓ P then iteratedFDeriv ℝ k h P else 0 := by
  have hopen1 : IsOpen {P : ℝ × ℝ | a < ℓ P} := isOpen_lt continuous_const ℓ.continuous
  have hopen2 : IsOpen {P : ℝ × ℝ | ℓ P < a} := isOpen_lt ℓ.continuous continuous_const
  induction n with
  | zero =>
    intro F _ _ h hh h0
    refine ⟨?_, fun k hk P => ?_⟩
    swap
    · obtain rfl : k = 0 := by omega
      ext m
      simp only [iteratedFDeriv_zero_apply]
      split_ifs <;> simp [iteratedFDeriv_zero_apply]
    rw [Nat.cast_zero, contDiff_zero] at hh ⊢
    refine continuous_iff_continuousAt.mpr fun P => ?_
    rcases lt_trichotomy (ℓ P) a with hP | hP | hP
    · refine (continuousAt_const (y := (0 : F))).congr ?_
      filter_upwards [hopen2.mem_nhds hP] with Q hQ
      simp [not_lt.mpr (show ℓ Q < a from hQ).le]
    · have hP0 : h P = 0 := by
        rw [← norm_eq_zero, ← norm_iteratedFDeriv_zero (𝕜 := ℝ), h0 P hP 0 le_rfl, norm_zero]
      have hval : (if a < ℓ P then h P else 0) = 0 := by simp [hP]
      rw [ContinuousAt, hval]
      refine squeeze_zero_norm (a := fun Q => ‖h Q‖) (fun Q => ?_) ?_
      · split_ifs <;> simp
      · have := hh.continuousAt (x := P)
        rw [ContinuousAt, hP0] at this
        exact tendsto_norm_zero.comp this
    · refine hh.continuousAt.congr ?_
      filter_upwards [hopen1.mem_nhds hP] with Q hQ
      simp [show a < ℓ Q from hQ]
  | succ n ih =>
    intro F _ _ h hh h0
    have hfd : ContDiff ℝ n (fderiv ℝ h) := hh.fderiv_right (m := n) (by norm_cast)
    have h0' : ∀ P, ℓ P = a → ∀ k ≤ n, iteratedFDeriv ℝ k (fderiv ℝ h) P = 0 := by
      intro P hP k hk
      rw [← norm_eq_zero, norm_iteratedFDeriv_fderiv, h0 P hP (k + 1) (by omega), norm_zero]
    have hdiff : Differentiable ℝ h := hh.differentiable (by norm_cast)
    have hder : ∀ P, HasFDerivAt (fun P => if a < ℓ P then h P else 0)
        (if a < ℓ P then fderiv ℝ h P else 0) P := by
      intro P
      rcases lt_trichotomy (ℓ P) a with hP | hP | hP
      · have : (if a < ℓ P then fderiv ℝ h P else 0) = 0 := by simp [not_lt.mpr hP.le]
        rw [this]
        refine (hasFDerivAt_const (0 : F) P).congr_of_eventuallyEq ?_
        filter_upwards [hopen2.mem_nhds hP] with Q hQ
        simp [not_lt.mpr (show ℓ Q < a from hQ).le]
      · have hP0 : h P = 0 := by
          rw [← norm_eq_zero, ← norm_iteratedFDeriv_zero (𝕜 := ℝ), h0 P hP 0 (by omega),
            norm_zero]
        have hD0 : fderiv ℝ h P = 0 := by
          rw [← norm_eq_zero, ← norm_iteratedFDeriv_one (𝕜 := ℝ), h0 P hP 1 (by omega),
            norm_zero]
        have : (if a < ℓ P then fderiv ℝ h P else 0) = 0 := by simp [hP]
        rw [this]
        have hh' : HasFDerivAt h (0 : ℝ × ℝ →L[ℝ] F) P := hD0 ▸ (hdiff P).hasFDerivAt
        refine HasFDerivAt.of_isLittleO ?_
        have hlo := hh'.isLittleO
        refine Asymptotics.IsBigO.trans_isLittleO ?_ hlo
        refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun Q => ?_)
        simp only [hP, lt_irrefl, ite_false, sub_zero, zero_apply, hP0,
          one_mul]
        split_ifs <;> simp
      · have : (if a < ℓ P then fderiv ℝ h P else 0) = fderiv ℝ h P := by simp [hP]
        rw [this]
        refine (hdiff P).hasFDerivAt.congr_of_eventuallyEq ?_
        filter_upwards [hopen1.mem_nhds hP] with Q hQ
        simp [show a < ℓ Q from hQ]
    have hfeq : fderiv ℝ (fun P => if a < ℓ P then h P else 0) =
        fun P => if a < ℓ P then fderiv ℝ h P else 0 := funext fun P => (hder P).fderiv
    obtain ⟨ihc, ihd⟩ := ih (fderiv ℝ h) hfd h0'
    refine ⟨?_, fun k hk P => ?_⟩
    · rw [Nat.cast_succ, contDiff_succ_iff_hasFDerivAt]
      exact ⟨_, ihc, hder⟩
    · rcases k with _ | k
      · ext m
        simp only [iteratedFDeriv_zero_apply]
        split_ifs <;> simp [iteratedFDeriv_zero_apply]
      · rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right]
        simp only [Function.comp_apply]
        rw [hfeq, ihd k (by omega) P]
        split_ifs
        · rfl
        · exact LinearIsometryEquiv.map_zero _

/-- Iterated derivatives of `Q ↦ u(c + MQ)`, `M` linear. -/
private theorem chart_ifd_affine {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {u : G → ℝ} (hu : ContDiff ℝ 3 u) (c : G)
    (M : E →L[ℝ] G) (P : E) {k : ℕ} (hk : k ≤ 3) :
    iteratedFDeriv ℝ k (fun Q => u (c + M Q)) P =
      (iteratedFDeriv ℝ k u (c + M P)).compContinuousLinearMap (fun _ => M) := by
  have hu' : ContDiff ℝ 3 (fun y => u (c + y)) := hu.comp (contDiff_const.add contDiff_id)
  have e : (fun Q => u (c + M Q)) = (fun y => u (c + y)) ∘ M := rfl
  rw [e, M.iteratedFDeriv_comp_right hu' P (by exact_mod_cast hk),
    iteratedFDeriv_comp_add_left]

/-- The reflection coefficients `(10, −20, 15, −4)` satisfy `∑ a_j (−j)^m = 1`, `m ≤ 3`. -/
private theorem chart_hestenes_coeff (m : ℕ) (hm : m ≤ 3) :
    (10 : ℝ) * (-1) ^ m + (-20) * (-2) ^ m + 15 * (-3) ^ m + (-4) * (-4) ^ m = 1 := by
  interval_cases m <;> norm_num

/-- The reflection identity for multilinear maps of order at most `3`:
`∑ a_j T((p − jq)m) = T(m)` when `p + q = id`. -/
private theorem chart_reflect_multilinear {k : ℕ} (hk : k ≤ 3)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × ℝ) ℝ) (p q : ℝ × ℝ →L[ℝ] ℝ × ℝ)
    (hpq : ∀ v, p v + q v = v) (m : Fin k → ℝ × ℝ) :
    10 * T (fun i => p (m i) + (-1 : ℝ) • q (m i)) +
      (-20) * T (fun i => p (m i) + (-2 : ℝ) • q (m i)) +
      15 * T (fun i => p (m i) + (-3 : ℝ) • q (m i)) +
      (-4) * T (fun i => p (m i) + (-4 : ℝ) • q (m i)) = T m := by
  classical
  have hexp : ∀ c : ℝ, T (fun i => p (m i) + c • q (m i)) = ∑ s : Finset (Fin k),
      c ^ s.card * T (s.piecewise (fun i => q (m i)) (fun i => p (m i))) := by
    intro c
    have e : (fun i => p (m i) + c • q (m i)) = (fun i => c • q (m i)) + (fun i => p (m i)) := by
      funext i; simp [add_comm]
    rw [e, T.map_add_univ]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    have e2 : s.piecewise (fun i => c • q (m i)) (fun i => p (m i)) =
        s.piecewise (fun i => c • (s.piecewise (fun i => q (m i)) (fun i => p (m i))) i)
          (s.piecewise (fun i => q (m i)) (fun i => p (m i))) := by
      funext i; by_cases hi : i ∈ s <;> simp [hi]
    rw [e2, T.map_piecewise_smul, Finset.prod_const, smul_eq_mul]
  have hT : T m = ∑ s : Finset (Fin k),
      T (s.piecewise (fun i => q (m i)) (fun i => p (m i))) := by
    have := hexp 1
    simp only [one_smul, one_pow, one_mul] at this
    rw [← this]
    congr 1; funext i; exact (hpq (m i)).symm
  rw [hexp, hexp, hexp, hexp, hT, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  have hs : s.card ≤ 3 := (Finset.card_le_univ s).trans (by simp [hk])
  have hc := chart_hestenes_coeff s.card hs
  linear_combination (T (s.piecewise (fun i => q (m i)) (fun i => p (m i)))) * hc

/-- One reflection step across the line `{ℓ = b}` along `e`: a `C³` function `v`
equal to `u` (with its derivatives) on `{ℓ ≤ b}`, whose derivatives beyond the line are
controlled by those of `u` at the reflected points `P + s(b − ℓ P)e`, `2 ≤ s ≤ 5`. -/
private theorem chart_ext_step (ℓ : ℝ × ℝ →L[ℝ] ℝ) (e : ℝ × ℝ) (b : ℝ) (hℓ : ‖ℓ‖ ≤ 1)
    (he : ‖e‖ ≤ 1) (u : ℝ × ℝ → ℝ) (hu : ContDiff ℝ 3 u) :
    ∃ v : ℝ × ℝ → ℝ, ContDiff ℝ 3 v ∧ (∀ P, ℓ P ≤ b → v P = u P) ∧ ∀ k : ℕ, k ≤ 3 → ∀ P,
      (ℓ P ≤ b → iteratedFDeriv ℝ k v P = iteratedFDeriv ℝ k u P) ∧
      (b < ℓ P → ∀ K, (∀ s : ℝ, 2 ≤ s → s ≤ 5 →
          ‖iteratedFDeriv ℝ k u (P + (s * (b - ℓ P)) • e)‖ ≤ K) →
        ‖iteratedFDeriv ℝ k v P‖ ≤ 10584 * K) := by
  set L : ℝ × ℝ →L[ℝ] ℝ × ℝ := ℓ.smulRight e with hL
  set M : ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ := fun s => ContinuousLinearMap.id ℝ (ℝ × ℝ) - s • L with hM
  set c : ℝ → ℝ × ℝ := fun s => (s * b) • e with hc
  have hpt : ∀ s P, c s + M s P = P + (s * (b - ℓ P)) • e := by
    intro s P
    simp only [hc, hM, hL, sub_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, smul_smul]
    rw [mul_sub, sub_smul]; abel
  set r : ℝ → ℝ × ℝ → ℝ := fun s P => u (c s + M s P) with hr
  have hrC : ∀ s, ContDiff ℝ 3 (r s) := fun s =>
    hu.comp (contDiff_const.add (M s).contDiff)
  set h : ℝ × ℝ → ℝ := fun P => (((10 : ℝ) • r 2 P + (-20 : ℝ) • r 3 P) + (15 : ℝ) • r 4 P +
      (-4 : ℝ) • r 5 P) - u P with hh
  have hhC : ContDiff ℝ 3 h := by
    simp only [hh]
    exact ((((hrC 2).const_smul _).add ((hrC 3).const_smul _)).add
      ((hrC 4).const_smul _) |>.add ((hrC 5).const_smul _)).sub hu
  have hjet : ∀ k : ℕ, k ≤ 3 → ∀ P, iteratedFDeriv ℝ k h P =
      (((10 : ℝ) • (iteratedFDeriv ℝ k u (c 2 + M 2 P)).compContinuousLinearMap (fun _ => M 2) +
        (-20 : ℝ) • (iteratedFDeriv ℝ k u (c 3 + M 3 P)).compContinuousLinearMap
          (fun _ => M 3)) +
        (15 : ℝ) • (iteratedFDeriv ℝ k u (c 4 + M 4 P)).compContinuousLinearMap (fun _ => M 4) +
        (-4 : ℝ) • (iteratedFDeriv ℝ k u (c 5 + M 5 P)).compContinuousLinearMap (fun _ => M 5))
        - iteratedFDeriv ℝ k u P := by
    intro k hk P
    have hk' : ((k : ℕ) : ℕ∞) ≤ 3 := by exact_mod_cast hk
    have hA : ∀ s, ContDiffAt ℝ k (r s) P := fun s =>
      ((hrC s).of_le (by exact_mod_cast hk)).contDiffAt
    have hS : ∀ s (a : ℝ), ContDiffAt ℝ k (fun P => a • r s P) P := fun s a => (hA s).const_smul a
    simp only [hh]
    rw [fun_iteratedFDeriv_sub_apply (((hS 2 _).add (hS 3 _)).add (hS 4 _) |>.add (hS 5 _))
        (hu.of_le (by exact_mod_cast hk)).contDiffAt,
      fun_iteratedFDeriv_add_apply (((hS 2 _).add (hS 3 _)).add (hS 4 _)) (hS 5 _),
      fun_iteratedFDeriv_add_apply ((hS 2 _).add (hS 3 _)) (hS 4 _),
      fun_iteratedFDeriv_add_apply (hS 2 _) (hS 3 _),
      iteratedFDeriv_const_smul_apply' (hA 2), iteratedFDeriv_const_smul_apply' (hA 3),
      iteratedFDeriv_const_smul_apply' (hA 4), iteratedFDeriv_const_smul_apply' (hA 5)]
    simp only [hr]
    rw [chart_ifd_affine hu _ _ P hk, chart_ifd_affine hu _ _ P hk, chart_ifd_affine hu _ _ P hk,
      chart_ifd_affine hu _ _ P hk]
  have hzero : ∀ P, ℓ P = b → ∀ k : ℕ, k ≤ 3 → iteratedFDeriv ℝ k h P = 0 := by
    intro P hP k hk
    rw [hjet k hk P]
    have hfix : ∀ s, c s + M s P = P := fun s => by rw [hpt, hP, sub_self, mul_zero, zero_smul,
      add_zero]
    simp only [hfix]
    ext m
    simp only [sub_apply, add_apply,
      smul_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply,
      zero_apply, smul_eq_mul]
    have key := chart_reflect_multilinear hk (iteratedFDeriv ℝ k u P)
      (ContinuousLinearMap.id ℝ (ℝ × ℝ) - L) L (fun v => by simp) m
    have hMj : ∀ s j : ℝ, s = 1 + j → (fun i => M s (m i)) =
        fun i => (ContinuousLinearMap.id ℝ (ℝ × ℝ) - L) (m i) + (-j) • L (m i) := by
      intro s j hs; funext i
      simp only [hM, sub_apply, smul_apply,
        ContinuousLinearMap.id_apply, hs]
      rw [neg_smul, add_smul, one_smul]; abel
    have e2 := hMj 2 1 (by norm_num); have e3 := hMj 3 2 (by norm_num)
    have e4 := hMj 4 3 (by norm_num); have e5 := hMj 5 4 (by norm_num)
    rw [e2, e3, e4, e5]
    linarith
  obtain ⟨hgC, hgD⟩ := chart_glue ℓ b 3 h hhC hzero
  refine ⟨fun P => u P + (if b < ℓ P then h P else 0), hu.add hgC, fun P hP => ?_,
    fun k hk P => ?_⟩
  · simp [not_lt.mpr hP]
  have hsplit : iteratedFDeriv ℝ k (fun P => u P + (if b < ℓ P then h P else 0)) P =
      iteratedFDeriv ℝ k u P + (if b < ℓ P then iteratedFDeriv ℝ k h P else 0) := by
    rw [fun_iteratedFDeriv_add_apply (hu.of_le (by exact_mod_cast hk)).contDiffAt
      (hgC.of_le (by exact_mod_cast hk)).contDiffAt, hgD k hk P]
  refine ⟨fun hP => by rw [hsplit]; simp [not_lt.mpr hP], fun hP K hK => ?_⟩
  rw [hsplit]
  simp only [hP, ↓reduceIte]
  rw [hjet k hk P, add_sub_cancel]
  have hMn : ∀ s, 0 ≤ s → s ≤ 5 → ‖M s‖ ≤ 6 := by
    intro s hs0 hs5
    have hLn : ‖L‖ ≤ 1 := by
      rw [hL, ContinuousLinearMap.norm_smulRight_apply]
      calc ‖ℓ‖ * ‖e‖ ≤ 1 * 1 := mul_le_mul hℓ he (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    calc ‖M s‖ ≤ ‖ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ + ‖s • L‖ := norm_sub_le _ _
      _ ≤ 1 + s * 1 := by
          gcongr
          · exact ContinuousLinearMap.norm_id_le
          · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]; gcongr
      _ ≤ 6 := by linarith
  have hterm : ∀ s, 2 ≤ s → s ≤ 5 →
      ‖(iteratedFDeriv ℝ k u (c s + M s P)).compContinuousLinearMap (fun _ => M s)‖ ≤ 216 * K := by
    intro s hs2 hs5
    have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK s hs2 hs5)
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hpt]
    have h6 : ‖M s‖ ^ k ≤ 216 := by
      calc ‖M s‖ ^ k ≤ 6 ^ k := pow_le_pow_left₀ (norm_nonneg _) (hMn s (by linarith) hs5) k
        _ ≤ 6 ^ 3 := pow_le_pow_right₀ (by norm_num) hk
        _ = 216 := by norm_num
    calc ‖iteratedFDeriv ℝ k u (P + (s * (b - ℓ P)) • e)‖ * ‖M s‖ ^ k ≤ K * 216 :=
          mul_le_mul (hK s hs2 hs5) h6 (by positivity) hK0
      _ = 216 * K := by ring
  have t2 := hterm 2 (by norm_num) (by norm_num)
  have t3 := hterm 3 (by norm_num) (by norm_num)
  have t4 := hterm 4 (by norm_num) (by norm_num)
  have t5 := hterm 5 (by norm_num) (by norm_num)
  refine norm_add₄_le.trans ?_
  simp only [norm_smul, Real.norm_eq_abs]
  norm_num
  linarith

/-- A `C³` extension of `u` from `[−1, 1]²` to `[−1 − η, 1 + η]²`, `η ≤ 1/4`: equal to `u` with
its derivatives on the square, with derivatives of order at most `3` bounded by `10584⁴ B`. -/
private theorem chart_extend (u : ℝ × ℝ → ℝ) (hu : ContDiff ℝ 3 u) (B η : ℝ) (hB : 0 ≤ B)
    (hη : η ≤ 1 / 4)
    (hbd : ∀ k : ℕ, k ≤ 3 → ∀ P : ℝ × ℝ, |P.1| ≤ 1 → |P.2| ≤ 1 → ‖iteratedFDeriv ℝ k u P‖ ≤ B) :
    ∃ v : ℝ × ℝ → ℝ, ContDiff ℝ 3 v ∧
      (∀ P : ℝ × ℝ, |P.1| ≤ 1 → |P.2| ≤ 1 →
        v P = u P ∧ ∀ k : ℕ, k ≤ 3 → iteratedFDeriv ℝ k v P = iteratedFDeriv ℝ k u P) ∧
      ∀ k : ℕ, k ≤ 3 → ∀ P : ℝ × ℝ, |P.1| ≤ 1 + η → |P.2| ≤ 1 + η →
        ‖iteratedFDeriv ℝ k v P‖ ≤ 10584 ^ 4 * B := by
  have hn1 : ‖((1 : ℝ), (0 : ℝ))‖ ≤ 1 := by simp
  have hn2 : ‖((-1 : ℝ), (0 : ℝ))‖ ≤ 1 := by simp
  have hn3 : ‖((0 : ℝ), (1 : ℝ))‖ ≤ 1 := by simp
  have hn4 : ‖((0 : ℝ), (-1 : ℝ))‖ ≤ 1 := by simp
  have hf1 : ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    simpa using norm_fst_le x
  have hf2 : ‖-ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 := by rw [norm_neg]; exact hf1
  have hs1 : ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    simpa using norm_snd_le x
  have hs2 : ‖-ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 := by rw [norm_neg]; exact hs1
  have hc : (0 : ℝ) ≤ 10584 := by norm_num
  -- right side `X = 1`
  obtain ⟨v1, hv1C, hv1v, hv1⟩ := chart_ext_step (ContinuousLinearMap.fst ℝ ℝ ℝ) (1, 0) 1 hf1
    hn1 u hu
  have b1 : ∀ k : ℕ, k ≤ 3 → ∀ P : ℝ × ℝ, -1 ≤ P.1 → P.1 ≤ 1 + η → |P.2| ≤ 1 →
      ‖iteratedFDeriv ℝ k v1 P‖ ≤ 10584 * B := by
    intro k hk P hP1 hP2 hP3
    by_cases hx : P.1 ≤ 1
    · rw [(hv1 k hk P).1 hx]
      exact (hbd k hk P (abs_le.mpr ⟨hP1, hx⟩) hP3).trans (by nlinarith)
    · refine (hv1 k hk P).2 (by simpa using lt_of_not_ge hx) B fun s hs2 hs5 => hbd k hk _ ?_ ?_
      · simp only [ContinuousLinearMap.coe_fst', Prod.fst_add, Prod.smul_fst, smul_eq_mul,
          mul_one]
        rw [abs_le]; constructor <;> nlinarith
      · simpa using hP3
  -- left side `X = −1`
  obtain ⟨v2, hv2C, hv2v, hv2⟩ := chart_ext_step (-ContinuousLinearMap.fst ℝ ℝ ℝ) (-1, 0) 1 hf2
    hn2 v1 hv1C
  have b2 : ∀ k : ℕ, k ≤ 3 → ∀ P : ℝ × ℝ, |P.1| ≤ 1 + η → |P.2| ≤ 1 →
      ‖iteratedFDeriv ℝ k v2 P‖ ≤ 10584 ^ 2 * B := by
    intro k hk P hP1 hP3
    rw [abs_le] at hP1
    by_cases hx : -1 ≤ P.1
    · rw [(hv2 k hk P).1 (by simp; linarith)]
      exact (b1 k hk P hx hP1.2 hP3).trans (by nlinarith)
    · refine ((hv2 k hk P).2 (by simp; linarith) (10584 * B)
        fun s hs2 hs5 => b1 k hk _ ?_ ?_ ?_).trans (by nlinarith)
      · simp only [neg_apply, ContinuousLinearMap.coe_fst', Prod.fst_add,
          Prod.smul_fst, smul_eq_mul]
        nlinarith
      · simp only [neg_apply, ContinuousLinearMap.coe_fst', Prod.fst_add,
          Prod.smul_fst, smul_eq_mul]
        nlinarith
      · simpa using hP3
  -- top side `Z = 1`
  obtain ⟨v3, hv3C, hv3v, hv3⟩ := chart_ext_step (ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 1) 1 hs1
    hn3 v2 hv2C
  have b3 : ∀ k : ℕ, k ≤ 3 → ∀ P : ℝ × ℝ, |P.1| ≤ 1 + η → -1 ≤ P.2 → P.2 ≤ 1 + η →
      ‖iteratedFDeriv ℝ k v3 P‖ ≤ 10584 ^ 3 * B := by
    intro k hk P hP1 hP2 hP3
    by_cases hz : P.2 ≤ 1
    · rw [(hv3 k hk P).1 hz]
      exact (b2 k hk P hP1 (abs_le.mpr ⟨hP2, hz⟩)).trans (by nlinarith)
    · refine ((hv3 k hk P).2 (by simpa using lt_of_not_ge hz) (10584 ^ 2 * B)
        fun s hs2 hs5 => b2 k hk _ ?_ ?_).trans (by nlinarith)
      · simpa using hP1
      · simp only [ContinuousLinearMap.coe_snd', Prod.snd_add, Prod.smul_snd, smul_eq_mul,
          mul_one]
        rw [abs_le]; constructor <;> nlinarith
  -- bottom side `Z = −1`
  obtain ⟨v4, hv4C, hv4v, hv4⟩ := chart_ext_step (-ContinuousLinearMap.snd ℝ ℝ ℝ) (0, -1) 1 hs2
    hn4 v3 hv3C
  refine ⟨v4, hv4C, fun P hP1 hP3 => ?_, fun k hk P hP1 hP3 => ?_⟩
  · rw [abs_le] at hP1 hP3
    have l4 : (-ContinuousLinearMap.snd ℝ ℝ ℝ) P ≤ 1 := by simp; linarith
    have l3 : (ContinuousLinearMap.snd ℝ ℝ ℝ) P ≤ 1 := by simp; linarith
    have l2 : (-ContinuousLinearMap.fst ℝ ℝ ℝ) P ≤ 1 := by simp; linarith
    have l1 : (ContinuousLinearMap.fst ℝ ℝ ℝ) P ≤ 1 := by simp; linarith
    refine ⟨by rw [hv4v P l4, hv3v P l3, hv2v P l2, hv1v P l1], fun k hk => ?_⟩
    rw [(hv4 k hk P).1 l4, (hv3 k hk P).1 l3, (hv2 k hk P).1 l2, (hv1 k hk P).1 l1]
  · rw [abs_le] at hP3
    by_cases hz : -1 ≤ P.2
    · rw [(hv4 k hk P).1 (by simp; linarith)]
      exact (b3 k hk P hP1 hz hP3.2).trans (by nlinarith)
    · refine ((hv4 k hk P).2 (by simp; linarith) (10584 ^ 3 * B)
        fun s hs2 hs5 => b3 k hk _ ?_ ?_ ?_).trans (by nlinarith)
      · simpa using hP1
      · simp only [neg_apply, ContinuousLinearMap.coe_snd', Prod.snd_add,
          Prod.smul_snd, smul_eq_mul]
        nlinarith
      · simp only [neg_apply, ContinuousLinearMap.coe_snd', Prod.snd_add,
          Prod.smul_snd, smul_eq_mul]
        nlinarith

/-! ### Level curvature under changes of frame -/

/-- The level curvature through the first and second iterated derivatives. -/
private theorem chart_K_iter {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 2 u) (P : ℝ × ℝ) :
    levelCurvature u P =
      iteratedFDeriv ℝ 2 u P ![(1, 0), (1, 0)] * iteratedFDeriv ℝ 1 u P ![(0, 1)] ^ 2 -
        2 * iteratedFDeriv ℝ 2 u P ![(0, 1), (1, 0)] * iteratedFDeriv ℝ 1 u P ![(1, 0)] *
          iteratedFDeriv ℝ 1 u P ![(0, 1)] +
        iteratedFDeriv ℝ 2 u P ![(0, 1), (0, 1)] * iteratedFDeriv ℝ 1 u P ![(1, 0)] ^ 2 := by
  simp only [levelCurvature, chart_d2 hu, iteratedFDeriv_two_apply, iteratedFDeriv_one_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]

/-- The shear `(u, v) ↦ (u + tv, v)`. -/
private theorem chart_shear_apply' (t : ℝ) (Q : ℝ × ℝ) :
    ((ContinuousLinearMap.fst ℝ ℝ ℝ + t • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ)) Q = (Q.1 + t * Q.2, Q.2) := by
  simp

/-- Iterated derivatives of `Q ↦ σ u(AQ)`, `A` linear. -/
private theorem chart_ifd_lin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 3 u) (σ : ℝ) (A : E →L[ℝ] ℝ × ℝ) (P : E) {k : ℕ}
    (hk : k ≤ 3) :
    iteratedFDeriv ℝ k (fun Q => σ * u (A Q)) P =
      σ • (iteratedFDeriv ℝ k u (A P)).compContinuousLinearMap (fun _ => A) := by
  have hc : ContDiff ℝ 3 (fun Q => u (A Q)) := hu.comp A.contDiff
  have e := chart_ifd_affine hu 0 A P hk
  simp only [zero_add] at e
  rw [← e]
  exact iteratedFDeriv_const_smul_apply' (a := σ) ((hc.of_le (by exact_mod_cast hk)).contDiffAt)

/-- The level curvature of `σ u ∘ A_t`, `A_t(u, v) = (u + tv, v)`, is `σ³ K(u) ∘ A_t`. -/
private theorem chart_K_shear {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 3 u) (σ t : ℝ) (Q : ℝ × ℝ) :
    levelCurvature (fun Q => σ * u (((ContinuousLinearMap.fst ℝ ℝ ℝ +
      t • ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) Q)) Q =
      σ ^ 3 * levelCurvature u (((ContinuousLinearMap.fst ℝ ℝ ℝ +
        t • ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) Q) := by
  set A : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ +
      t • ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ) with hA
  have hg : ContDiff ℝ 3 (fun Q => σ * u (A Q)) := contDiff_const.mul (hu.comp A.contDiff)
  rw [chart_K_iter (hg.of_le (by norm_num)), chart_K_iter (hu.of_le (by norm_num)),
    chart_ifd_lin hu σ A Q (by norm_num), chart_ifd_lin hu σ A Q (by norm_num)]
  simp only [smul_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_two_apply,
    iteratedFDeriv_one_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_eq_mul]
  have e1 : A (1, 0) = (1, 0) := by simp [hA]
  have e2 : A (0, 1) = t • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by
    simp [hA]
  rw [e1, e2]
  simp only [map_add, map_smul, add_apply, smul_apply,
    smul_eq_mul]
  have hs := chart_symm (hu.of_le (by norm_num)) (A Q) (1, 0) (0, 1)
  rw [hs]
  ring

/-- `|abc − a'b'c'| ≤ 3M²d` for factors bounded by `M` and differences bounded by `d`. -/
private theorem chart_prod3 {a b c a' b' c' M d : ℝ} (ha' : |a'| ≤ M) (hb : |b| ≤ M)
    (hb' : |b'| ≤ M) (hc : |c| ≤ M) (hda : |a - a'| ≤ d) (hdb : |b - b'| ≤ d)
    (hdc : |c - c'| ≤ d) : |a * b * c - a' * b' * c'| ≤ 3 * M ^ 2 * d := by
  have e : a * b * c - a' * b' * c' =
      (a - a') * b * c + a' * (b - b') * c + a' * b' * (c - c') := by
    ring
  rw [e]
  calc _ ≤ |(a - a') * b * c| + |a' * (b - b') * c| + |a' * b' * (c - c')| := abs_add_three _ _ _
    _ = |a - a'| * |b| * |c| + |a'| * |b - b'| * |c| + |a'| * |b'| * |c - c'| := by
        simp only [abs_mul]
    _ ≤ d * M * M + M * d * M + M * M * d := by
        have hM0 : 0 ≤ M := (abs_nonneg _).trans hb
        have hd0 : 0 ≤ d := (abs_nonneg _).trans hda
        have t1 := mul_le_mul (mul_le_mul hda hb (abs_nonneg _) hd0) hc (abs_nonneg _)
          (mul_nonneg hd0 hM0)
        have t2 := mul_le_mul (mul_le_mul ha' hdb (abs_nonneg _) hM0) hc (abs_nonneg _)
          (mul_nonneg hM0 hd0)
        have t3 := mul_le_mul (mul_le_mul ha' hb' (abs_nonneg _) hM0) hdc (abs_nonneg _)
          (mul_nonneg hM0 hM0)
        linarith
    _ = 3 * M ^ 2 * d := by ring

/-- A multilinear map evaluated at vectors of norm at most `1`. -/
private theorem chart_app_le {k : ℕ} (T : ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × ℝ) ℝ)
    (m : Fin k → ℝ × ℝ) (hm : ∀ i, ‖m i‖ ≤ 1) : |T m| ≤ ‖T‖ := by
  rw [← Real.norm_eq_abs]
  refine (T.le_opNorm m).trans ?_
  calc ‖T‖ * ∏ i, ‖m i‖ ≤ ‖T‖ * 1 := by
        gcongr
        exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) (fun i _ => hm i)
    _ = ‖T‖ := mul_one _

/-- Lipschitz bound for an iterated derivative on the convex square `[−1 − η, 1 + η]²`. -/
private theorem chart_ifd_lip {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 3 u) {M η : ℝ} {k : ℕ} (hk : k < 3)
    (hbd : ∀ Q : ℝ × ℝ, |Q.1| ≤ 1 + η → |Q.2| ≤ 1 + η → ‖iteratedFDeriv ℝ (k + 1) u Q‖ ≤ M)
    {P P' : ℝ × ℝ} (hP1 : |P.1| ≤ 1 + η) (hP2 : |P.2| ≤ 1 + η) (hP1' : |P'.1| ≤ 1 + η)
    (hP2' : |P'.2| ≤ 1 + η) :
    ‖iteratedFDeriv ℝ k u P - iteratedFDeriv ℝ k u P'‖ ≤ M * ‖P - P'‖ := by
  have hS : Convex ℝ (Set.Icc (-(1 + η)) (1 + η) ×ˢ Set.Icc (-(1 + η)) (1 + η)) :=
    (convex_Icc _ _).prod (convex_Icc _ _)
  have mem : ∀ Q : ℝ × ℝ, |Q.1| ≤ 1 + η → |Q.2| ≤ 1 + η →
      Q ∈ Set.Icc (-(1 + η)) (1 + η) ×ˢ Set.Icc (-(1 + η)) (1 + η) := by
    intro Q h1 h2
    exact ⟨abs_le.mp h1, abs_le.mp h2⟩
  refine hS.norm_image_sub_le_of_norm_fderiv_le
    (fun Q _ => (hu.differentiable_iteratedFDeriv (by exact_mod_cast hk)) Q)
    (fun Q hQ => ?_) (mem P' hP1' hP2') (mem P hP1 hP2)
  rw [norm_fderiv_iteratedFDeriv]
  exact hbd Q (abs_le.mpr hQ.1) (abs_le.mpr hQ.2)

/-- Transfer of the curvature lower bound from the square to its `ρ`-neighbourhood: if
`|K(u)| ≥ c` where `|u − λ| ≤ δ` on `[−1, 1]²` and the derivatives of order at most `3` are
bounded by `M` on `[−1 − η, 1 + η]²`, then `|K(u)| ≥ c/2` where `|u − λ| ≤ δ/2` on
`[−1 − ρ, 1 + ρ]²`, for `ρ ≤ η`, `Mρ ≤ δ/2`, `12M³ρ ≤ c/2`. -/
private theorem chart_K_transfer {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 3 u) {M η ρ δ c lev : ℝ}
    (hρ0 : 0 ≤ ρ) (hρη : ρ ≤ η) (hρδ : M * ρ ≤ δ / 2) (hρc : 12 * M ^ 3 * ρ ≤ c / 2)
    (hbd : ∀ k : ℕ, k ≤ 3 → ∀ Q : ℝ × ℝ, |Q.1| ≤ 1 + η → |Q.2| ≤ 1 + η → ‖iteratedFDeriv ℝ k u Q‖ ≤ M)
    (hK : ∀ Q : ℝ × ℝ, |Q.1| ≤ 1 → |Q.2| ≤ 1 → |u Q - lev| ≤ δ → c ≤ |levelCurvature u Q|)
    (P : ℝ × ℝ) (hP1 : |P.1| ≤ 1 + ρ) (hP2 : |P.2| ≤ 1 + ρ) (hPl : |u P - lev| ≤ δ / 2) :
    c / 2 ≤ |levelCurvature u P| := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hbd 0 (by norm_num) P (by linarith) (by linarith))
  set P' : ℝ × ℝ := (max (-1) (min 1 P.1), max (-1) (min 1 P.2)) with hP'
  have cl : ∀ x : ℝ, |x| ≤ 1 + ρ → |max (-1) (min 1 x)| ≤ 1 ∧ |x - max (-1) (min 1 x)| ≤ ρ := by
    intro x hx
    rw [abs_le] at hx
    constructor
    · rw [abs_le]; constructor
      · exact le_max_left _ _
      · exact max_le (by norm_num) (min_le_left _ _)
    · rw [abs_le]
      rcases le_total x 1 with h1 | h1 <;> rcases le_total x (-1) with h2 | h2
      · rw [min_eq_right h1, max_eq_left h2]; constructor <;> linarith
      · rw [min_eq_right h1, max_eq_right h2]; constructor <;> linarith
      · rw [min_eq_left h1, max_eq_right (by norm_num)]; constructor <;> linarith
      · rw [min_eq_left h1, max_eq_right (by norm_num)]; constructor <;> linarith
  obtain ⟨hq1, hd1⟩ := cl P.1 hP1
  obtain ⟨hq2, hd2⟩ := cl P.2 hP2
  have hd : ‖P - P'‖ ≤ ρ := by
    rw [Prod.norm_def]
    exact max_le (by simpa [Real.norm_eq_abs] using hd1) (by simpa [Real.norm_eq_abs] using hd2)
  have hPa : |P.1| ≤ 1 + η := by linarith
  have hPb : |P.2| ≤ 1 + η := by linarith
  have hP'a : |P'.1| ≤ 1 + η := by linarith
  have hP'b : |P'.2| ≤ 1 + η := by linarith
  have lip : ∀ k : ℕ, k < 3 → ‖iteratedFDeriv ℝ k u P - iteratedFDeriv ℝ k u P'‖ ≤ M * ρ := fun k hk =>
    (chart_ifd_lip hu hk (fun Q h1 h2 => hbd (k + 1) (by omega) Q h1 h2) hPa hPb hP'a hP'b).trans
      (by gcongr)
  have hval : |u P - u P'| ≤ M * ρ := by
    have h := chart_app_le (iteratedFDeriv ℝ 0 u P - iteratedFDeriv ℝ 0 u P') ![]
      (fun i => Fin.elim0 i)
    simp only [sub_apply, iteratedFDeriv_zero_apply] at h
    exact h.trans (lip 0 (by norm_num))
  have hK' : c ≤ |levelCurvature u P'| := hK P' hq1 hq2 (by
    calc |u P' - lev| ≤ |u P - lev| + |u P - u P'| := by
          rw [abs_sub_comm (u P) (u P')]
          exact abs_sub_le _ _ _ |>.trans_eq (add_comm _ _)
      _ ≤ δ / 2 + δ / 2 := add_le_add hPl (hval.trans hρδ)
      _ = δ := by ring)
  have n10 : ‖((1 : ℝ), (0 : ℝ))‖ ≤ 1 := by simp
  have n01 : ‖((0 : ℝ), (1 : ℝ))‖ ≤ 1 := by simp
  have v2 : ∀ (v w : ℝ × ℝ), ‖v‖ ≤ 1 → ‖w‖ ≤ 1 → ∀ Q : ℝ × ℝ, |Q.1| ≤ 1 + η → |Q.2| ≤ 1 + η →
      |iteratedFDeriv ℝ 2 u Q ![v, w]| ≤ M := fun v w hv hw Q h1 h2 =>
    (chart_app_le _ _ (fun i => by fin_cases i <;> simpa)).trans (hbd 2 (by norm_num) Q h1 h2)
  have v1 : ∀ (v : ℝ × ℝ), ‖v‖ ≤ 1 → ∀ Q : ℝ × ℝ, |Q.1| ≤ 1 + η → |Q.2| ≤ 1 + η →
      |iteratedFDeriv ℝ 1 u Q ![v]| ≤ M := fun v hv Q h1 h2 =>
    (chart_app_le _ _ (fun i => by fin_cases i; simpa)).trans (hbd 1 (by norm_num) Q h1 h2)
  have d2 : ∀ (v w : ℝ × ℝ), ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
      |iteratedFDeriv ℝ 2 u P ![v, w] - iteratedFDeriv ℝ 2 u P' ![v, w]| ≤ M * ρ := by
    intro v w hv hw
    rw [← sub_apply]
    exact (chart_app_le _ _ (fun i => by fin_cases i <;> simpa)).trans (lip 2 (by norm_num))
  have d1 : ∀ (v : ℝ × ℝ), ‖v‖ ≤ 1 →
      |iteratedFDeriv ℝ 1 u P ![v] - iteratedFDeriv ℝ 1 u P' ![v]| ≤ M * ρ := by
    intro v hv
    rw [← sub_apply]
    exact (chart_app_le _ _ (fun i => by fin_cases i; simpa)).trans (lip 1 (by norm_num))
  have t1 := chart_prod3 (v2 _ _ n10 n10 P' hP'a hP'b) (v1 _ n01 P hPa hPb)
    (v1 _ n01 P' hP'a hP'b) (v1 _ n01 P hPa hPb) (d2 _ _ n10 n10) (d1 _ n01) (d1 _ n01)
  have t2 := chart_prod3 (v2 _ _ n01 n10 P' hP'a hP'b) (v1 _ n10 P hPa hPb)
    (v1 _ n10 P' hP'a hP'b) (v1 _ n01 P hPa hPb) (d2 _ _ n01 n10) (d1 _ n10) (d1 _ n01)
  have t3 := chart_prod3 (v2 _ _ n01 n01 P' hP'a hP'b) (v1 _ n10 P hPa hPb)
    (v1 _ n10 P' hP'a hP'b) (v1 _ n10 P hPa hPb) (d2 _ _ n01 n01) (d1 _ n10) (d1 _ n10)
  have hdiff : |levelCurvature u P - levelCurvature u P'| ≤ 12 * M ^ 3 * ρ := by
    rw [chart_K_iter (hu.of_le (by norm_num)), chart_K_iter (hu.of_le (by norm_num))]
    set a := iteratedFDeriv ℝ 2 u P ![(1, 0), (1, 0)]
    set b := iteratedFDeriv ℝ 2 u P ![(0, 1), (1, 0)]
    set e := iteratedFDeriv ℝ 2 u P ![(0, 1), (0, 1)]
    set p := iteratedFDeriv ℝ 1 u P ![(1, 0)]
    set q := iteratedFDeriv ℝ 1 u P ![(0, 1)]
    set a' := iteratedFDeriv ℝ 2 u P' ![(1, 0), (1, 0)]
    set b' := iteratedFDeriv ℝ 2 u P' ![(0, 1), (1, 0)]
    set e' := iteratedFDeriv ℝ 2 u P' ![(0, 1), (0, 1)]
    set p' := iteratedFDeriv ℝ 1 u P' ![(1, 0)]
    set q' := iteratedFDeriv ℝ 1 u P' ![(0, 1)]
    have ex : a * q ^ 2 - 2 * b * p * q + e * p ^ 2 - (a' * q' ^ 2 - 2 * b' * p' * q' + e' * p' ^ 2)
        = (a * q * q - a' * q' * q') - 2 * (b * p * q - b' * p' * q') +
          (e * p * p - e' * p' * p') := by ring
    rw [ex]
    calc _ ≤ |a * q * q - a' * q' * q'| + |2 * (b * p * q - b' * p' * q')| +
          |e * p * p - e' * p' * p'| := by
          exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ ≤ 3 * M ^ 2 * (M * ρ) + 2 * (3 * M ^ 2 * (M * ρ)) + 3 * M ^ 2 * (M * ρ) := by
          rw [abs_mul, abs_two]
          gcongr
      _ = 12 * M ^ 3 * ρ := by ring
  have := abs_sub_abs_le_abs_sub (levelCurvature u P') (levelCurvature u P)
  rw [abs_sub_comm] at this
  linarith

/-! ### Choice of frame -/

/-- Of two slopes `a ≠ b`, `|a| ≤ 1`, at least one has `|ap + q| ≥ m/4` when
`max(|p|, |q|) ≥ m`. -/
private theorem chart_two_bad {p q m a b : ℝ} (hm : m ≤ max |p| |q|) (ha : |a| ≤ 1)
    (hab : 1 ≤ |a - b|) : m / 4 ≤ |a * p + q| ∨ m / 4 ≤ |b * p + q| := by
  by_contra H
  rw [not_or, not_le, not_le] at H
  obtain ⟨h1, h2⟩ := H
  have hp : |p| < m / 2 := by
    have e : (a - b) * p = (a * p + q) - (b * p + q) := by ring
    have : |a - b| * |p| < m / 2 := by
      rw [← abs_mul, e]
      exact (abs_sub _ _).trans_lt (by linarith)
    nlinarith [abs_nonneg p]
  have hq : m ≤ |q| := by
    rcases le_max_iff.mp hm with h | h
    · nlinarith [abs_nonneg p]
    · exact h
  have : |q| - |a| * |p| ≤ |a * p + q| := by
    have := abs_sub_abs_le_abs_sub q (-(a * p))
    rw [sub_neg_eq_add, add_comm, abs_neg, abs_mul] at this
    linarith
  nlinarith [abs_nonneg p, abs_nonneg a]

/-- A frame: a slope `t ∈ {−1, 0, 1}` and a sign `σ = ±1` with `σ(tp + q) ≥ m/4` and
`|tξ + ζ| ≥ max(|ξ|, |ζ|)/4`. -/
private theorem chart_frame {p q m ξ ζ : ℝ} (hm : m ≤ max |p| |q|) :
    ∃ t σ : ℝ, |t| ≤ 1 ∧ (σ = 1 ∨ σ = -1) ∧ m / 4 ≤ σ * (t * p + q) ∧
      max |ξ| |ζ| / 4 ≤ |t * ξ + ζ| := by
  have hD : max |ξ| |ζ| ≤ max |ξ| |ζ| := le_rfl
  have n1 : |(-1 : ℝ)| ≤ 1 := by norm_num
  have n0 : |(0 : ℝ)| ≤ 1 := by norm_num
  have p1 : |(1 : ℝ)| ≤ 1 := by norm_num
  have key : ∃ t : ℝ, |t| ≤ 1 ∧ m / 4 ≤ |t * p + q| ∧ max |ξ| |ζ| / 4 ≤ |t * ξ + ζ| := by
    have g01 := chart_two_bad (b := 0) hm n1 (by norm_num)
    have g02 := chart_two_bad (b := 1) hm n1 (by norm_num)
    have g12 := chart_two_bad (b := 1) hm n0 (by norm_num)
    have f01 := chart_two_bad (b := 0) hD n1 (by norm_num)
    have f02 := chart_two_bad (b := 1) hD n1 (by norm_num)
    have f12 := chart_two_bad (b := 1) hD n0 (by norm_num)
    by_contra H
    have H1 := fun h1 h2 => H ⟨-1, n1, h1, h2⟩
    have H0 := fun h1 h2 => H ⟨0, n0, h1, h2⟩
    have H2 := fun h1 h2 => H ⟨1, p1, h1, h2⟩
    tauto
  obtain ⟨t, ht, h1, h2⟩ := key
  rcases le_total 0 (t * p + q) with h | h
  · exact ⟨t, 1, ht, Or.inl rfl, by rw [abs_of_nonneg h] at h1; linarith, h2⟩
  · exact ⟨t, -1, ht, Or.inr rfl, by rw [abs_of_nonpos h] at h1; linarith, h2⟩

/-- Change of variables under the shear `(u, v) ↦ (u + tv, v)` for a continuous function
vanishing off `[−L, L]²`. -/
private theorem chart_shear_int (t L : ℝ) (ht : |t| ≤ 1) {K : ℝ × ℝ → ℂ} (hK : Continuous K)
    (h0 : ∀ P : ℝ × ℝ, (L < |P.1| ∨ L < |P.2|) → K P = 0) :
    ∫ Q : ℝ × ℝ, K (Q.1 + t * Q.2, Q.2) = ∫ P, K P := by
  set K' : ℝ × ℝ → ℂ := fun P => K (P.2, P.1) with hK'
  have hK'c : Continuous K' := hK.comp continuous_swap
  have hK'i : Integrable K' := by
    refine chart_integrable_rect (p := -L) (q := L) (p' := -L) (q' := L) hK'c (fun x z h => ?_)
    refine h0 _ ?_
    simp only [Set.mem_Icc, not_and_or, not_le] at h
    rcases h with (h | h) | (h | h)
    · exact Or.inr (lt_of_lt_of_le (by linarith) (neg_le_abs x))
    · exact Or.inr (lt_of_lt_of_le h (le_abs_self x))
    · exact Or.inl (lt_of_lt_of_le (by linarith) (neg_le_abs z))
    · exact Or.inl (lt_of_lt_of_le h (le_abs_self z))
  have hSi : Integrable (fun P : ℝ × ℝ => K' (P.1, t * P.1 + P.2)) := by
    refine chart_integrable_rect (p := -L) (q := L) (p' := -(2 * L)) (q' := 2 * L)
      (hK'c.comp (by fun_prop)) (fun x z h => ?_)
    simp only [hK']
    refine h0 _ ?_
    simp only [Set.mem_Icc, not_and_or, not_le] at h
    by_cases hx : L < |x|
    · exact Or.inr hx
    · left
      push Not at hx
      have hz : 2 * L < |z| := by
        rcases h with (h | h) | (h | h)
        · exact absurd hx (not_le.mpr (lt_of_lt_of_le (by linarith) (neg_le_abs x)))
        · exact absurd hx (not_le.mpr (lt_of_lt_of_le h (le_abs_self x)))
        · exact lt_of_lt_of_le (by linarith) (neg_le_abs z)
        · exact lt_of_lt_of_le h (le_abs_self z)
      have : |z| - |t| * |x| ≤ |t * x + z| := by
        have := abs_sub_abs_le_abs_sub z (-(t * x))
        rw [sub_neg_eq_add, add_comm, abs_neg, abs_mul] at this
        linarith
      have : |t| * |x| ≤ L := by nlinarith [abs_nonneg t, abs_nonneg x]
      simp only
      linarith
  have e1 : ∫ Q : ℝ × ℝ, K (Q.1 + t * Q.2, Q.2) = ∫ P : ℝ × ℝ, K' (P.1, t * P.1 + P.2) := by
    have := integral_prod_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (fun P : ℝ × ℝ => K' (P.1, t * P.1 + P.2))
    simp only [Prod.fst_swap, Prod.snd_swap, hK'] at this
    have e : ∀ Q : ℝ × ℝ, K (Q.1 + t * Q.2, Q.2) = K (t * Q.2 + Q.1, Q.2) := fun Q => by
      rw [add_comm]
    simp only [e]
    exact this
  rw [e1, chart_shear_integral (fun x => t * x) hK'i hSi]
  have := integral_prod_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) K
  exact this

/-- Sign normalization of one integrand: for `σ = 1` it is unchanged, for `σ = −1` it is the
conjugate of the integrand with `θ, α, β` replaced by `−θ, −α, −β` (amplitudes scaled by
`1/s`). -/
private theorem chart_flip_pt (σ θ α β s ε θ' α' β' : ℝ) (hσ : σ = 1 ∨ σ = -1) (hs : s ≠ 0)
    (hθ : θ' = σ * θ) (hα : α' = σ / s * α) (hβ : β' = σ * β) :
    Complex.exp (Complex.I * (θ : ℂ)) * (α : ℂ) / ((β : ℂ) - Complex.I * ε) =
      s * (if σ = 1 then
        Complex.exp (Complex.I * (θ' : ℂ)) * (α' : ℂ) / ((β' : ℂ) - Complex.I * ε)
      else starRingEnd ℂ (Complex.exp (Complex.I * (θ' : ℂ)) *
          (α' : ℂ) / ((β' : ℂ) - Complex.I * ε))) := by
  subst hθ hα hβ
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  rcases hσ with rfl | rfl
  · simp only [ite_true, one_mul, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one]
    field_simp
  · simp only [show ((-1 : ℝ) = 1) ↔ False by norm_num, ite_false, map_div₀, map_mul,
      Complex.conj_ofReal, map_sub, Complex.conj_I]
    rw [← Complex.exp_conj]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_mul,
      Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one, map_neg, map_one]
    have e1 : -Complex.I * (-1 * (θ : ℂ)) = Complex.I * θ := by ring
    have e2 : (-1 * (β : ℂ) - -Complex.I * ε) = -((β : ℂ) - Complex.I * ε) := by ring
    rw [e1, e2]
    field_simp

/-- Norms of integrals under the sign normalization. -/
private theorem chart_flip_int {F G : ℝ × ℝ → ℂ} {σ s : ℝ} (hσ : σ = 1 ∨ σ = -1) (hs : 0 < s)
    (h : ∀ Q, F Q = s * (if σ = 1 then G Q else starRingEnd ℂ (G Q))) :
    ‖∫ Q, F Q‖ = s * ‖∫ Q, G Q‖ := by
  simp only [h]
  rcases hσ with rfl | rfl
  · simp only [ite_true]
    rw [integral_const_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  · simp only [show ((-1 : ℝ) = 1) ↔ False by norm_num, ite_false]
    rw [integral_const_mul, integral_conj, norm_mul, Complex.norm_conj, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hs]

/-- Derivative bounds for `Q ↦ σ u(TQ)` with `‖T‖ ≤ 2`. -/
private theorem chart_lin_norm {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 3 u) (σ : ℝ)
    (T : ℝ × ℝ →L[ℝ] ℝ × ℝ) (hT : ‖T‖ ≤ 2) {k : ℕ} (hk : k ≤ 3) (Q : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ k (fun Q => σ * u (T Q)) Q‖ ≤ |σ| * 8 * ‖iteratedFDeriv ℝ k u (T Q)‖ := by
  rw [chart_ifd_lin hu σ T Q hk, norm_smul, Real.norm_eq_abs, mul_assoc |σ|]
  gcongr
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]
  gcongr
  calc ‖T‖ ^ k ≤ 2 ^ k := pow_le_pow_left₀ (norm_nonneg _) hT k
    _ ≤ 2 ^ 3 := pow_le_pow_right₀ (by norm_num) hk
    _ = 8 := by norm_num

/-- First derivative of `Q ↦ σ u(TQ)`. -/
private theorem chart_fderiv_lin {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 3 u) (σ : ℝ)
    (T : ℝ × ℝ →L[ℝ] ℝ × ℝ) (Q v : ℝ × ℝ) :
    fderiv ℝ (fun Q => σ * u (T Q)) Q v = σ * fderiv ℝ u (T Q) (T v) := by
  have h := congrArg (fun L => L ![v]) (chart_ifd_lin hu σ T Q (k := 1) (by norm_num))
  simpa [iteratedFDeriv_one_apply] using h

/-- The shear has norm at most `2` for `|t| ≤ 1`. -/
private theorem chart_shear_norm' {t : ℝ} (ht : |t| ≤ 1) :
    ‖(ContinuousLinearMap.fst ℝ ℝ ℝ + t • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ)‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun Q => ?_)
  rw [chart_shear_apply', Prod.norm_def, Prod.norm_def]
  simp only [Real.norm_eq_abs]
  have h1 : |Q.1| ≤ max |Q.1| |Q.2| := le_max_left _ _
  have h2 : |Q.2| ≤ max |Q.1| |Q.2| := le_max_right _ _
  have h3 : |t * Q.2| ≤ max |Q.1| |Q.2| := by
    rw [abs_mul]; nlinarith [abs_nonneg t, abs_nonneg Q.2]
  refine max_le ?_ (by linarith [abs_nonneg Q.1])
  calc |Q.1 + t * Q.2| ≤ |Q.1| + |t * Q.2| := abs_add_le _ _
    _ ≤ 2 * max |Q.1| |Q.2| := by linarith

/-- One box in the original coordinates: an amplitude supported in the box of radius `2w`
around a point `P₀` of `[−1, 1]²` near the level set, with level curvature at least `c` at
`P₀` and at least `c/2` on the level set near the square, gives the bound
`C(1 + D)^{−1/2}(1 + εD)^{−2}`, `D = max(|ξ|, |ζ|)`. The radius `w` depends only on
`M, c, ρ₀`. -/
private theorem chart_box_frame (M c ρ₀ : ℝ) (hM : 1 ≤ M) (hc : 0 < c)
    (hρ₀ : 0 < ρ₀) (hρ₀' : ρ₀ ≤ 1 / 4) :
    ∃ w : ℝ, 0 < w ∧ ∀ Aa : ℝ, 0 < Aa → ∃ C : ℝ, 0 < C ∧
      ∀ (u a : ℝ × ℝ → ℝ) (P₀ : ℝ × ℝ) (lev ε ξ ζ : ℝ),
      ContDiff ℝ 3 u → ContDiff ℝ 3 a → 0 < ε → ε ≤ 1 →
      (∀ k : ℕ, k ≤ 3 → ∀ Q : ℝ × ℝ, |Q.1| ≤ 1 + ρ₀ → |Q.2| ≤ 1 + ρ₀ →
        ‖iteratedFDeriv ℝ k u Q‖ ≤ M) →
      (∀ k : ℕ, k ≤ 3 → ∀ Q : ℝ × ℝ, ‖iteratedFDeriv ℝ k a Q‖ ≤ Aa) →
      (∀ Q : ℝ × ℝ, a Q ≠ 0 → |Q.1 - P₀.1| ≤ 2 * w ∧ |Q.2 - P₀.2| ≤ 2 * w) →
      |P₀.1| ≤ 1 → |P₀.2| ≤ 1 → |u P₀ - lev| ≤ w * Real.sqrt (c / (4 * M)) / 2 →
      c ≤ |levelCurvature u P₀| →
      (∀ Q : ℝ × ℝ, |Q.1| ≤ 1 + ρ₀ → |Q.2| ≤ 1 + ρ₀ → u Q = lev →
        c / 2 ≤ |levelCurvature u Q|) →
      ‖∫ P : ℝ × ℝ, Complex.exp (Complex.I * ((ξ * P.1 + ζ * P.2 : ℝ) : ℂ)) * (a P : ℂ) /
          (((u P - lev : ℝ) : ℂ) - Complex.I * ε)‖ ≤
        C * (1 + max |ξ| |ζ|) ^ (-(1 / 2 : ℝ)) / (1 + ε * max |ξ| |ζ|) ^ 2 := by
  have hM0 : 0 < M := by linarith
  set m₀ := Real.sqrt (c / (4 * M)) with hm₀
  have hm₀p : 0 < m₀ := Real.sqrt_pos.mpr (by positivity)
  set γ := m₀ / 8 with hγ
  have hγp : 0 < γ := by positivity
  set B₁ := 8 * M with hB₁
  have hB₁p : 0 < B₁ := by positivity
  set c₁ := c / 2 with hc₁
  set ρw := min ρ₀ (γ / M) with hρw
  have hρwp : 0 < ρw := lt_min hρ₀ (by positivity)
  have hρw1 : ρw ≤ ρ₀ := min_le_left _ _
  have hρw2 : M * ρw ≤ γ := by
    have := min_le_right ρ₀ (γ / M)
    calc M * ρw ≤ M * (γ / M) := by gcongr
      _ = γ := by field_simp
  set den := 8 + 3 * (4 * (2 + 4 * B₁ / γ)) with hden
  have hdenp : 0 < den := by positivity
  set w := ρw / den with hw
  have hwp : 0 < w := div_pos hρwp hdenp
  set r := 4 * w with hr
  have hrp : 0 < r := by positivity
  have hwin : 2 * r + 3 * (r * (2 + 4 * B₁ / γ)) = ρw := by
    rw [hr, hw, hden]; field_simp; ring
  have hW0 : 0 ≤ 3 * (r * (2 + 4 * B₁ / γ)) := by positivity
  have hw8 : 8 * w ≤ ρw := by
    have h8 : 0 ≤ 3 * (4 * (2 + 4 * B₁ / γ)) := by positivity
    have : 8 ≤ den := by rw [hden]; linarith
    calc 8 * w = 8 * ρw / den := by rw [hw]; ring
      _ ≤ den * ρw / den := by gcongr
      _ = ρw := by field_simp
  obtain ⟨Cb, hCb, hbox⟩ := chart_box B₁ γ c₁ r hB₁p hγp (by positivity) hrp
  set κ := min 1 (c₁ / (4 * B₁ ^ 3)) with hκ
  have hκp : 0 < κ := lt_min one_pos (by positivity)
  refine ⟨w, hwp, fun Aa hA => ⟨Aa / M * Cb * κ ^ (-(1 / 2 : ℝ)) * 16, by positivity, ?_⟩⟩
  intro u a P₀ lev ε ξ ζ hu ha hε hε1 hub hab hsupp hP1 hP2 hlev hK0 hKn
  -- gradient at `P₀`
  set p := fderiv ℝ u P₀ (1, 0) with hp
  set q := fderiv ℝ u P₀ (0, 1) with hq
  have hP₀a : |P₀.1| ≤ 1 + ρ₀ := by linarith
  have hP₀b : |P₀.2| ≤ 1 + ρ₀ := by linarith
  have hD2 : ‖fderiv ℝ (fderiv ℝ u) P₀‖ ≤ M := by
    have := hub 2 (by norm_num) P₀ hP₀a hP₀b
    rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at this
  have hd2 : ∀ v w' : ℝ × ℝ, ‖v‖ ≤ 1 → ‖w'‖ ≤ 1 →
      |fderiv ℝ (fun Q => fderiv ℝ u Q v) P₀ w'| ≤ M := by
    intro v w' hv hw'
    refine (chart_apply_le _ _ hw').trans ?_
    refine (chart_norm_d2 (hu.of_le (by norm_num)) P₀ v).trans ?_
    calc ‖fderiv ℝ (fderiv ℝ u) P₀‖ * ‖v‖ ≤ M * 1 := by gcongr
      _ = M := mul_one M
  have n10 : ‖((1 : ℝ), (0 : ℝ))‖ ≤ 1 := by simp
  have n01 : ‖((0 : ℝ), (1 : ℝ))‖ ≤ 1 := by simp
  have hKb : |levelCurvature u P₀| ≤ 4 * M * (max |p| |q|) ^ 2 := by
    simp only [levelCurvature]
    have ha1 := hd2 _ _ n10 n10
    have hb1 := hd2 _ _ n10 n01
    have he1 := hd2 _ _ n01 n01
    set A1 := fderiv ℝ (fun Q => fderiv ℝ u Q (1, 0)) P₀ (1, 0)
    set B1 := fderiv ℝ (fun Q => fderiv ℝ u Q (1, 0)) P₀ (0, 1)
    set E1 := fderiv ℝ (fun Q => fderiv ℝ u Q (0, 1)) P₀ (0, 1)
    set m := max |p| |q|
    have hpm : |p| ≤ m := le_max_left _ _
    have hqm : |q| ≤ m := le_max_right _ _
    have hm0 : 0 ≤ m := (abs_nonneg p).trans hpm
    calc |A1 * q ^ 2 - 2 * B1 * p * q + E1 * p ^ 2| ≤
          |A1 * q ^ 2| + |2 * B1 * p * q| + |E1 * p ^ 2| :=
          (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ = |A1| * |q| ^ 2 + 2 * |B1| * |p| * |q| + |E1| * |p| ^ 2 := by
          simp only [abs_mul, abs_pow, abs_two]
      _ ≤ M * m ^ 2 + 2 * M * m * m + M * m ^ 2 := by gcongr
      _ = 4 * M * m ^ 2 := by ring
  have hm : m₀ ≤ max |p| |q| := by
    have hm0 : 0 ≤ max |p| |q| := (abs_nonneg p).trans (le_max_left _ _)
    rw [hm₀, ← Real.sqrt_sq hm0]
    refine Real.sqrt_le_sqrt ?_
    rw [div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨t, σ, ht, hσ, hgrad, hfreq⟩ := chart_frame (ξ := ξ) (ζ := ζ) hm
  have hσa : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  set T : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ +
      t • ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ) with hT
  have hTQ : ∀ Q : ℝ × ℝ, T Q = (Q.1 + t * Q.2, Q.2) := chart_shear_apply' t
  have hTn : ‖T‖ ≤ 2 := chart_shear_norm' ht
  set s := Aa / M with hs
  have hsp : 0 < s := by positivity
  set x₀ := P₀.1 - t * P₀.2 with hx₀
  set z₀ := P₀.2 with hz₀
  have hT0 : T (x₀, z₀) = P₀ := by rw [hTQ]; ext <;> simp [hx₀, hz₀]
  -- the window
  have hwinQ : ∀ Q : ℝ × ℝ, |Q.1 - x₀| ≤ 2 * r → |Q.2 - z₀| ≤ 3 * (r * (2 + 4 * B₁ / γ)) →
      |(T Q).1 - P₀.1| ≤ ρw ∧ |(T Q).2 - P₀.2| ≤ ρw := by
    intro Q h1 h2
    rw [hTQ]
    have e : Q.1 + t * Q.2 - P₀.1 = (Q.1 - x₀) + t * (Q.2 - z₀) := by rw [hx₀, hz₀]; ring
    constructor
    · simp only
      rw [e]
      calc |(Q.1 - x₀) + t * (Q.2 - z₀)| ≤ |Q.1 - x₀| + |t| * |Q.2 - z₀| := by
            rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ 2 * r + 1 * (3 * (r * (2 + 4 * B₁ / γ))) := by gcongr
        _ = ρw := by rw [one_mul, hwin]
    · simp only
      linarith
  have hin : ∀ X : ℝ × ℝ, |X.1 - P₀.1| ≤ ρw → |X.2 - P₀.2| ≤ ρw →
      |X.1| ≤ 1 + ρ₀ ∧ |X.2| ≤ 1 + ρ₀ := by
    intro X h1 h2
    constructor
    · calc |X.1| = |(X.1 - P₀.1) + P₀.1| := by ring_nf
        _ ≤ |X.1 - P₀.1| + |P₀.1| := abs_add_le _ _
        _ ≤ 1 + ρ₀ := by linarith
    · calc |X.2| = |(X.2 - P₀.2) + P₀.2| := by ring_nf
        _ ≤ |X.2 - P₀.2| + |P₀.2| := abs_add_le _ _
        _ ≤ 1 + ρ₀ := by linarith
  have hgC : ContDiff ℝ 3 (fun Q => σ * u (T Q)) := contDiff_const.mul (hu.comp T.contDiff)
  have haC : ContDiff ℝ 3 (fun Q => σ / s * a (T Q)) := contDiff_const.mul (ha.comp T.contDiff)
  have hJ := hbox (fun Q => σ * u (T Q)) (fun Q => σ / s * a (T Q)) x₀ z₀ (σ * lev) ε (σ * ξ)
    (σ * (t * ξ + ζ)) hgC haC hε hε1 ?_ ?_ ?_
  rotate_left
  · -- the level at the centre
    show |σ * u (T (x₀, z₀)) - σ * lev| ≤ γ * r
    rw [hT0, ← mul_sub, abs_mul, hσa, one_mul]
    calc |u P₀ - lev| ≤ w * m₀ / 2 := hlev
      _ = γ * r := by rw [hγ, hr]; ring
  · -- the support
    intro Q hQ
    have haQ : a (T Q) ≠ 0 := by
      intro h0; apply hQ; simp only [h0, mul_zero]
    obtain ⟨h1, h2⟩ := hsupp _ haQ
    rw [hTQ] at h1 h2
    simp only at h1 h2
    have e : Q.1 - x₀ = (Q.1 + t * Q.2 - P₀.1) - t * (Q.2 - P₀.2) := by rw [hx₀]; ring
    constructor
    · rw [e]
      calc |(Q.1 + t * Q.2 - P₀.1) - t * (Q.2 - P₀.2)| ≤
            |Q.1 + t * Q.2 - P₀.1| + |t| * |Q.2 - P₀.2| := by
            rw [← abs_mul]; exact abs_sub _ _
        _ ≤ 2 * w + 1 * (2 * w) := by gcongr
        _ = r := by rw [hr]; ring
    · rw [hz₀]; linarith
  · -- the window
    intro Q h1 h2
    obtain ⟨hw1, hw2⟩ := hwinQ Q h1 h2
    obtain ⟨hi1, hi2⟩ := hin (T Q) hw1 hw2
    have hub' := fun k hk => hub k hk (T Q) hi1 hi2
    have gI : ∀ k : ℕ, k ≤ 3 → ‖iteratedFDeriv ℝ k (fun Q => σ * u (T Q)) Q‖ ≤ B₁ := fun k hk =>
      (chart_lin_norm hu σ T hTn hk Q).trans (by rw [hσa, hB₁]; nlinarith [hub' k hk])
    have aI : ∀ k : ℕ, k ≤ 3 → ‖iteratedFDeriv ℝ k (fun Q => σ / s * a (T Q)) Q‖ ≤ B₁ := by
      intro k hk
      refine (chart_lin_norm ha (σ / s) T hTn hk Q).trans ?_
      rw [abs_div, hσa, abs_of_pos hsp, hB₁, hs]
      have := hab k hk (T Q)
      calc 1 / (Aa / M) * 8 * ‖iteratedFDeriv ℝ k a (T Q)‖ ≤ 1 / (Aa / M) * 8 * Aa := by gcongr
        _ = 8 * M := by field_simp
    have hTQP : ‖T Q - P₀‖ ≤ ρw := by
      rw [Prod.norm_def]
      exact max_le (by simpa [Real.norm_eq_abs] using hw1) (by simpa [Real.norm_eq_abs] using hw2)
    refine ⟨?_, ?_, ?_, gI 3 le_rfl, ?_, ?_, ?_, aI 3 le_rfl, ?_⟩
    · -- the lower bound on `∂_v g`
      rw [chart_fderiv_lin hu σ T Q (0, 1)]
      have hT01 : T (0, 1) = (t, 1) := by rw [hTQ]; simp
      rw [hT01]
      have hlin : fderiv ℝ u P₀ (t, 1) = t * p + q := by rw [chart_lin2, hp, hq, one_mul]
      have hdiff : |fderiv ℝ u (T Q) (t, 1) - fderiv ℝ u P₀ (t, 1)| ≤ γ := by
        have hv : ‖((t : ℝ), (1 : ℝ))‖ ≤ 1 := by
          rw [Prod.norm_def]; simp [ht]
        have h := chart_app_le (iteratedFDeriv ℝ 1 u (T Q) - iteratedFDeriv ℝ 1 u P₀) ![(t, 1)]
          (fun i => by fin_cases i; simpa using hv)
        simp only [sub_apply, iteratedFDeriv_one_apply,
          Matrix.cons_val_zero] at h
        refine h.trans ?_
        refine (chart_ifd_lip hu (k := 1) (by norm_num)
          (fun Q' h1 h2 => hub 2 (by norm_num) Q' h1 h2) hi1 hi2 hP₀a hP₀b).trans ?_
        calc M * ‖T Q - P₀‖ ≤ M * ρw := by gcongr
          _ ≤ γ := hρw2
      rw [hlin] at hdiff
      have h2γ : 2 * γ ≤ σ * (t * p + q) := by rw [hγ]; linarith
      have : |σ * fderiv ℝ u (T Q) (t, 1) - σ * (t * p + q)| ≤ γ := by
        rw [← mul_sub, abs_mul, hσa, one_mul]; exact hdiff
      have := (abs_le.mp this).1
      linarith
    · have := gI 1 (by norm_num); rwa [norm_iteratedFDeriv_one] at this
    · have := gI 2 (by norm_num)
      rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at this
    · have := aI 0 (by norm_num); rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
    · have := aI 1 (by norm_num); rwa [norm_iteratedFDeriv_one] at this
    · have := aI 2 (by norm_num)
      rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at this
    · intro hgl
      have hl : u (T Q) = lev := by
        have : σ * u (T Q) = σ * lev := hgl
        exact mul_left_cancel₀ hσ0 this
      have hKs : levelCurvature (fun Q => σ * u (T Q)) Q = σ ^ 3 * levelCurvature u (T Q) :=
        chart_K_shear hu σ t Q
      rw [hKs, abs_mul, abs_pow, hσa, one_pow, one_mul]
      exact hKn (T Q) hi1 hi2 hl
  -- the integral identity
  set Kf : ℝ × ℝ → ℂ := fun P => Complex.exp (Complex.I * ((ξ * P.1 + ζ * P.2 : ℝ) : ℂ)) *
      (a P : ℂ) / (((u P - lev : ℝ) : ℂ) - Complex.I * ε) with hKf
  have hKfc : Continuous Kf := by
    refine Continuous.div (by fun_prop) (by fun_prop) (fun P => chart_sub_I_ne hε)
  have hw2 : 2 * w ≤ 1 := by
    have : ρw ≤ 1 / 4 := hρw1.trans hρ₀'
    linarith
  have hK0' : ∀ P : ℝ × ℝ, (2 < |P.1| ∨ 2 < |P.2|) → Kf P = 0 := by
    intro P hP
    have : a P = 0 := by
      by_contra h0
      obtain ⟨h1, h2⟩ := hsupp P h0
      have e1 : |P.1| ≤ 2 := by
        calc |P.1| = |(P.1 - P₀.1) + P₀.1| := by ring_nf
          _ ≤ |P.1 - P₀.1| + |P₀.1| := abs_add_le _ _
          _ ≤ 2 := by linarith
      have e2 : |P.2| ≤ 2 := by
        calc |P.2| = |(P.2 - P₀.2) + P₀.2| := by ring_nf
          _ ≤ |P.2 - P₀.2| + |P₀.2| := abs_add_le _ _
          _ ≤ 2 := by linarith
      rcases hP with h | h <;> linarith
    simp [hKf, this]
  have hI : ‖∫ P : ℝ × ℝ, Kf P‖ = s * ‖∫ Q : ℝ × ℝ,
      Complex.exp (Complex.I * ((σ * ξ * Q.1 + σ * (t * ξ + ζ) * Q.2 : ℝ) : ℂ)) *
        ((σ / s * a (T Q) : ℝ) : ℂ) / (((σ * u (T Q) - σ * lev : ℝ) : ℂ) - Complex.I * ε)‖ := by
    rw [← chart_shear_int t 2 ht hKfc hK0']
    refine chart_flip_int hσ hsp (fun Q => ?_)
    simp only [hKf]
    exact chart_flip_pt σ _ _ _ s ε _ _ _ hσ hsp.ne' (by ring) (by rw [hTQ])
      (by rw [hTQ]; ring)
  show ‖∫ P : ℝ × ℝ, Kf P‖ ≤ _
  rw [hI]
  refine (mul_le_mul_of_nonneg_left hJ hsp.le).trans ?_
  -- the final inequality
  set D := max |ξ| |ζ| with hD
  have hD0 : 0 ≤ D := (abs_nonneg ξ).trans (le_max_left _ _)
  set Z := |σ * (t * ξ + ζ)| with hZ
  have hZD : D ≤ 4 * Z := by
    rw [hZ, abs_mul, hσa, one_mul]; linarith
  have hZ0 : 0 ≤ Z := abs_nonneg _
  have hX : (1 + Z * c₁ / B₁ ^ 3) ^ (-(1 / 2 : ℝ)) ≤
      κ ^ (-(1 / 2 : ℝ)) * (1 + D) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.mul_rpow hκp.le (by positivity)]
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)
    have hk1 : κ ≤ 1 := min_le_left _ _
    have hk2 : κ ≤ c₁ / (4 * B₁ ^ 3) := min_le_right _ _
    have : κ * D ≤ Z * c₁ / B₁ ^ 3 := by
      calc κ * D ≤ c₁ / (4 * B₁ ^ 3) * D := by gcongr
        _ ≤ c₁ / (4 * B₁ ^ 3) * (4 * Z) := by gcongr
        _ = Z * c₁ / B₁ ^ 3 := by field_simp
    calc κ * (1 + D) = κ + κ * D := by ring
      _ ≤ 1 + Z * c₁ / B₁ ^ 3 := add_le_add hk1 this
  have hY : 1 / (1 + ε * Z) ^ 2 ≤ 16 / (1 + ε * D) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : ε * D ≤ ε * (4 * Z) := mul_le_mul_of_nonneg_left hZD hε.le
    have h2 : 1 + ε * D ≤ 4 * (1 + ε * Z) := by linarith
    have h3 := pow_le_pow_left₀ (by positivity) h2 2
    calc 1 * (1 + ε * D) ^ 2 = (1 + ε * D) ^ 2 := one_mul _
      _ ≤ (4 * (1 + ε * Z)) ^ 2 := h3
      _ = 16 * (1 + ε * Z) ^ 2 := by ring
  calc s * (Cb * (1 + Z * c₁ / B₁ ^ 3) ^ (-(1 / 2 : ℝ)) / (1 + ε * Z) ^ 2) =
        s * Cb * ((1 + Z * c₁ / B₁ ^ 3) ^ (-(1 / 2 : ℝ)) * (1 / (1 + ε * Z) ^ 2)) := by ring
    _ ≤ s * Cb * ((κ ^ (-(1 / 2 : ℝ)) * (1 + D) ^ (-(1 / 2 : ℝ))) * (16 / (1 + ε * D) ^ 2)) := by
        gcongr
    _ = Aa / M * Cb * κ ^ (-(1 / 2 : ℝ)) * 16 * (1 + D) ^ (-(1 / 2 : ℝ)) / (1 + ε * D) ^ 2 := by
        rw [hs]; ring

/-! ### Derivative bounds for amplitudes -/

/-- A `C³` function with compact support has bounded derivatives of order at most `3`. -/
private theorem chart_cs_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : E → F} (hφ : ContDiff ℝ 3 φ)
    (hcs : HasCompactSupport φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i : ℕ, i ≤ 3 → ∀ x, ‖iteratedFDeriv ℝ i φ x‖ ≤ C := by
  have hb : ∀ i : ℕ, i ≤ 3 → ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ i φ x‖ ≤ C := fun i hi =>
    (hφ.continuous_iteratedFDeriv (by exact_mod_cast hi)).bounded_above_of_compact_support
      (hcs.iteratedFDeriv i)
  obtain ⟨C0, h0⟩ := hb 0 (by norm_num)
  obtain ⟨C1, h1⟩ := hb 1 (by norm_num)
  obtain ⟨C2, h2⟩ := hb 2 (by norm_num)
  obtain ⟨C3, h3⟩ := hb 3 le_rfl
  refine ⟨|C0| + |C1| + |C2| + |C3|, by positivity, fun i hi x => ?_⟩
  have a0 := le_abs_self C0; have a1 := le_abs_self C1
  have a2 := le_abs_self C2; have a3 := le_abs_self C3
  have b0 := abs_nonneg C0; have b1 := abs_nonneg C1
  have b2 := abs_nonneg C2; have b3 := abs_nonneg C3
  interval_cases i
  · linarith [h0 x]
  · linarith [h1 x]
  · linarith [h2 x]
  · linarith [h3 x]

/-- Leibniz bound: derivatives of order at most `3` of a product. -/
private theorem chart_mul_bound {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing A] [NormedAlgebra ℝ A] {u v : E → A} (hu : ContDiff ℝ 3 u) (hv : ContDiff ℝ 3 v)
    (x : E) {U V : ℝ} (hU : ∀ i : ℕ, i ≤ 3 → ‖iteratedFDeriv ℝ i u x‖ ≤ U)
    (hV : ∀ i : ℕ, i ≤ 3 → ‖iteratedFDeriv ℝ i v x‖ ≤ V) {n : ℕ} (hn : n ≤ 3) :
    ‖iteratedFDeriv ℝ n (fun y => u y * v y) x‖ ≤ 8 * U * V := by
  have hU0 : 0 ≤ U := (norm_nonneg _).trans (hU 0 (by norm_num))
  have hV0 : 0 ≤ V := (norm_nonneg _).trans (hV 0 (by norm_num))
  refine (norm_iteratedFDeriv_mul_le hu hv x (by exact_mod_cast hn)).trans ?_
  calc ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i u x‖ *
        ‖iteratedFDeriv ℝ (n - i) v x‖ ≤
        ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * U * V := by
        refine Finset.sum_le_sum (fun i hi => ?_)
        have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        gcongr
        · exact hU i (by omega)
        · exact hV (n - i) (by omega)
    _ = 2 ^ n * U * V := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        congr 2
        exact_mod_cast Nat.sum_range_choose n
    _ ≤ 8 * U * V := by
        have : (2 : ℝ) ^ n ≤ 8 := by
          calc (2 : ℝ) ^ n ≤ 2 ^ 3 := pow_le_pow_right₀ (by norm_num) hn
            _ = 8 := by norm_num
        gcongr

/-- Chain rule bound: `‖Dⁿ(g ∘ f)(x)‖ ≤ 6 C B³` when the derivatives of `g` are bounded by `C`
and those of `f` of order `1` to `3` at `x` by `B ≥ 1`. -/
private theorem chart_comp_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ℝ → F} {f : E → ℝ} (hg : ContDiff ℝ 3 g)
    (hf : ContDiff ℝ 3 f) {Cg Bf : ℝ} (hgb : ∀ i : ℕ, i ≤ 3 → ∀ s, ‖iteratedFDeriv ℝ i g s‖ ≤ Cg)
    (hB : 1 ≤ Bf) (x : E) (hfb : ∀ i, 1 ≤ i → i ≤ 3 → ‖iteratedFDeriv ℝ i f x‖ ≤ Bf)
    {n : ℕ} (hn : n ≤ 3) :
    ‖iteratedFDeriv ℝ n (fun y => g (f y)) x‖ ≤ 6 * Cg * Bf ^ 3 := by
  have hC0 : 0 ≤ Cg := (norm_nonneg _).trans (hgb 0 (by norm_num) 0)
  have h := norm_iteratedFDeriv_comp_le hg hf (n := n) (by exact_mod_cast hn) x (C := Cg) (D := Bf)
    (fun i hi => hgb i (by omega) _)
    (fun i hi1 hi2 => (hfb i hi1 (by omega)).trans (le_self_pow₀ hB (by omega)))
  refine h.trans ?_
  have h1 : (n.factorial : ℝ) ≤ 6 := by
    have : n.factorial ≤ (3 : ℕ).factorial := Nat.factorial_le hn
    have h6 : (3 : ℕ).factorial = 6 := rfl
    exact_mod_cast this.trans h6.le
  have h2 : Bf ^ n ≤ Bf ^ 3 := pow_le_pow_right₀ hB hn
  have h3 : 0 ≤ Bf ^ n := by positivity
  calc (n.factorial : ℝ) * Cg * Bf ^ n ≤ 6 * Cg * Bf ^ n := by gcongr
    _ ≤ 6 * Cg * Bf ^ 3 := by gcongr

/-- Membership in the square `[−1, 1]²`. -/
private theorem chart_mem_sq (P : ℝ × ℝ) :
    P ∈ Set.Icc ((-1 : ℝ), (-1 : ℝ)) (1, 1) ↔ |P.1| ≤ 1 ∧ |P.2| ≤ 1 := by
  rw [Set.mem_Icc, Prod.mk_le_mk, Prod.mk_le_mk, abs_le, abs_le]
  tauto

/-- A function vanishing off the closed square has vanishing derivatives off the square. -/
private theorem chart_out_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : ℝ × ℝ → F} (h0 : ∀ P : ℝ × ℝ, P ∉ Set.Icc ((-1 : ℝ), (-1 : ℝ)) (1, 1) → φ P = 0)
    (i : ℕ) (P : ℝ × ℝ) (hP : P ∉ Set.Icc ((-1 : ℝ), (-1 : ℝ)) (1, 1)) :
    iteratedFDeriv ℝ i φ P = 0 := by
  have hev : φ =ᶠ[𝓝 P] fun _ => 0 := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hP] with Q hQ
    exact h0 Q hQ
  rw [(hev.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_fun_zero]
  rfl

/-- Iterated derivatives of `s ↦ (s − iε)^{−1}` on the real line. -/
private theorem chart_hinv_iter {ε : ℝ} (hε : 0 < ε) (j : ℕ) :
    iteratedDeriv j (fun s : ℝ => ((s : ℂ) - Complex.I * ε)⁻¹) =
      fun s : ℝ => (-1) ^ j * (j.factorial : ℂ) * ((s : ℂ) - Complex.I * ε) ^ (-((j : ℤ) + 1)) := by
  induction j with
  | zero =>
    funext s
    simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext s
    have hne : ((s : ℂ) - Complex.I * ε) ≠ 0 := chart_sub_I_ne hε
    have h1 : HasDerivAt (fun z : ℂ => z - Complex.I * ε) 1 (s : ℂ) :=
      (hasDerivAt_id _).sub_const _
    have h2 := (hasDerivAt_zpow (-((j : ℤ) + 1)) ((s : ℂ) - Complex.I * ε) (Or.inl hne)).comp
      (s : ℂ) h1
    have h3 := (h2.comp_ofReal).const_mul ((-1) ^ j * (j.factorial : ℂ))
    have h4 : deriv (fun s : ℝ => (-1) ^ j * (j.factorial : ℂ) *
        ((s : ℂ) - Complex.I * ε) ^ (-((j : ℤ) + 1))) s = _ := h3.deriv
    rw [h4]
    simp only [mul_one, Nat.factorial_succ]
    push_cast
    have e : (-((j : ℤ) + 1) - 1) = -(((j : ℤ) + 1) + 1) := by ring
    rw [e]
    ring

/-- `‖Dʲ (s − iε)^{−1}‖ ≤ j! |s|^{−(j+1)}`. -/
private theorem chart_hinv_bound {ε : ℝ} (hε : 0 < ε) (j : ℕ) (s : ℝ) (hs : s ≠ 0) :
    ‖iteratedFDeriv ℝ j (fun s : ℝ => ((s : ℂ) - Complex.I * ε)⁻¹) s‖ ≤
      j.factorial * (1 / |s|) ^ (j + 1) := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, chart_hinv_iter hε j]
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast]
  gcongr
  rw [norm_zpow, zpow_neg, ← one_div, show ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) by push_cast; ring,
    zpow_natCast, one_div_pow]
  have h0 : 0 < |s| := abs_pos.mpr hs
  have hle : |s| ≤ ‖(s : ℂ) - Complex.I * ε‖ := by
    have := Complex.abs_re_le_norm ((s : ℂ) - Complex.I * ε)
    simpa using this
  gcongr

/-- Uniform derivative bounds, for `ε > 0`, for `s ↦ (1 − ψ(s))/(s − iε)` when `ψ = 1` on
`[−d, d]` and the derivatives of `ψ` are bounded. -/
private theorem chart_G_bound {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ) {Cψ d : ℝ} (hd : 0 < d)
    (hψb : ∀ i : ℕ, i ≤ 3 → ∀ s, ‖iteratedFDeriv ℝ i ψ s‖ ≤ Cψ) (hψ1 : ∀ s, |s| ≤ d → ψ s = 1) :
    ∃ CG : ℝ, 0 ≤ CG ∧ ∀ ε : ℝ, 0 < ε → ∀ i : ℕ, i ≤ 3 → ∀ s : ℝ,
      ‖iteratedFDeriv ℝ i (fun s : ℝ => ((1 - ψ s : ℝ) : ℂ) * ((s : ℂ) - Complex.I * ε)⁻¹) s‖
        ≤ CG := by
  have hC0 : 0 ≤ Cψ := (norm_nonneg _).trans (hψb 0 (by norm_num) 0)
  set Hb := 6 * (max 1 (1 / d)) ^ 4 with hHb
  have hHb0 : 0 ≤ Hb := by positivity
  refine ⟨Hb + 8 * Cψ * Hb, by positivity, fun ε hε i hi s => ?_⟩
  by_cases hs : |s| < d
  · have hev : (fun s : ℝ => ((1 - ψ s : ℝ) : ℂ) * ((s : ℂ) - Complex.I * ε)⁻¹) =ᶠ[𝓝 s]
        fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hs] with y hy
      rw [hψ1 y (le_of_lt hy), sub_self, Complex.ofReal_zero, zero_mul]
    rw [(hev.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_fun_zero]
    simp only [Pi.zero_apply, norm_zero]
    positivity
  push Not at hs
  have hs0 : s ≠ 0 := by
    intro h; rw [h, abs_zero] at hs; linarith
  have hhC : ContDiff ℝ 3 (fun s : ℝ => ((s : ℂ) - Complex.I * ε)⁻¹) :=
    ContDiff.inv (by fun_prop) (fun s => chart_sub_I_ne hε)
  have hψC : ContDiff ℝ 3 (fun s : ℝ => (ψ s : ℂ)) := by
    have := chart_contDiff_ofReal (n := 3); exact this.comp hψ
  have hhb : ∀ j : ℕ, j ≤ 3 → ‖iteratedFDeriv ℝ j (fun s : ℝ => ((s : ℂ) - Complex.I * ε)⁻¹) s‖ ≤ Hb := by
    intro j hj
    refine (chart_hinv_bound hε j s hs0).trans ?_
    have hf : (j.factorial : ℝ) ≤ 6 := by
      have : j.factorial ≤ (3 : ℕ).factorial := Nat.factorial_le hj
      have h6 : (3 : ℕ).factorial = 6 := rfl
      exact_mod_cast this.trans h6.le
    have h1 : 1 / |s| ≤ max 1 (1 / d) := (one_div_le_one_div_of_le hd hs).trans (le_max_right _ _)
    have h2 : (1 / |s|) ^ (j + 1) ≤ (max 1 (1 / d)) ^ 4 := by
      calc (1 / |s|) ^ (j + 1) ≤ (max 1 (1 / d)) ^ (j + 1) :=
            pow_le_pow_left₀ (by positivity) h1 _
        _ ≤ (max 1 (1 / d)) ^ 4 := pow_le_pow_right₀ (le_max_left _ _) (by omega)
    rw [hHb]
    gcongr
  have hψcb : ∀ j : ℕ, j ≤ 3 → ‖iteratedFDeriv ℝ j (fun s : ℝ => (ψ s : ℂ)) s‖ ≤ Cψ := by
    intro j hj
    have e : (fun s : ℝ => (ψ s : ℂ)) = Complex.ofRealLI ∘ ψ := rfl
    rw [e, LinearIsometry.norm_iteratedFDeriv_comp_left _ hψ.contDiffAt (by exact_mod_cast hj)]
    exact hψb j hj s
  have e : (fun s : ℝ => ((1 - ψ s : ℝ) : ℂ) * ((s : ℂ) - Complex.I * ε)⁻¹) =
      fun s : ℝ => ((s : ℂ) - Complex.I * ε)⁻¹ - (ψ s : ℂ) * ((s : ℂ) - Complex.I * ε)⁻¹ := by
    funext y; push_cast; ring
  rw [e, fun_iteratedFDeriv_sub_apply (hhC.of_le (by exact_mod_cast hi)).contDiffAt
    ((hψC.mul hhC).of_le (by exact_mod_cast hi)).contDiffAt]
  refine (norm_sub_le _ _).trans (add_le_add (hhb i hi) ?_)
  exact chart_mul_bound hψC hhC s hψcb hhb hi

/-- `(1 + D)^{−3} ≤ (1 + D)^{−1/2}(1 + εD)^{−2}` for `D ≥ 0`, `0 ≤ ε ≤ 1`. -/
private theorem chart_rpow3 {D ε : ℝ} (hD : 0 ≤ D) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (1 + D) ^ (-(3 : ℝ)) ≤ (1 + D) ^ (-(1 / 2 : ℝ)) / (1 + ε * D) ^ 2 := by
  have h1 : 1 ≤ 1 + D := by linarith
  have h0 : 0 < 1 + D := by linarith
  have e : (1 + D) ^ (-(3 : ℝ)) = (1 + D) ^ (-(1 / 2 : ℝ)) * (1 + D) ^ (-(5 / 2 : ℝ)) := by
    rw [← Real.rpow_add h0]; norm_num
  have hY : (1 + D) ^ (-(5 / 2 : ℝ)) ≤ ((1 + ε * D) ^ 2)⁻¹ := by
    calc (1 + D) ^ (-(5 / 2 : ℝ)) ≤ (1 + D) ^ (-(2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
      _ = ((1 + D) ^ 2)⁻¹ := by
          rw [Real.rpow_neg h0.le]; norm_cast
      _ ≤ ((1 + ε * D) ^ 2)⁻¹ := by
          have : ε * D ≤ D := by nlinarith
          gcongr
  rw [e]
  calc (1 + D) ^ (-(1 / 2 : ℝ)) * (1 + D) ^ (-(5 / 2 : ℝ)) ≤
        (1 + D) ^ (-(1 / 2 : ℝ)) * ((1 + ε * D) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left hY (by positivity)
    _ = _ := (div_eq_mul_inv _ _).symm

/-- The part away from the level set: with `ψ = 1` on `[−d, d]`, the amplitude
`χ(1 − ψ(f − λ))/(f − λ − iε)` gives `C(1 + D)^{−1/2}(1 + εD)^{−2}`, uniformly in `λ` and
`ε ∈ (0, 1]`. -/
private theorem chart_far (Bf : ℝ) (hB : 1 ≤ Bf) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ) {Cψ d : ℝ}
    (hd : 0 < d) (hψb : ∀ i : ℕ, i ≤ 3 → ∀ s, ‖iteratedFDeriv ℝ i ψ s‖ ≤ Cψ)
    (hψ1 : ∀ s, |s| ≤ d → ψ s = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ f χ : ℝ × ℝ → ℝ, ContDiff ℝ 3 f → ContDiff ℝ 3 χ →
      (∀ P : ℝ × ℝ, P ∉ Set.Icc ((-1 : ℝ), (-1 : ℝ)) (1, 1) → χ P = 0) →
      (∀ k : ℕ, k ≤ 3 → ∀ P ∈ Set.Icc ((-1 : ℝ), (-1 : ℝ)) (1, 1),
        ‖iteratedFDeriv ℝ k f P‖ ≤ Bf ∧ ‖iteratedFDeriv ℝ k χ P‖ ≤ Bf) →
      ∀ lev ε ξ ζ : ℝ, 0 < ε → ε ≤ 1 →
      (∀ P : ℝ × ℝ, ((f P - lev : ℝ) : ℂ) - Complex.I * ε ≠ 0) →
      ‖∫ P : ℝ × ℝ, Complex.exp (Complex.I * ((ξ * P.1 + ζ * P.2 : ℝ) : ℂ)) *
          ((χ P : ℂ) * (((1 - ψ (f P - lev) : ℝ) : ℂ) *
            (((f P - lev : ℝ) : ℂ) - Complex.I * ε)⁻¹))‖ ≤
        C * (1 + max |ξ| |ζ|) ^ (-(1 / 2 : ℝ)) / (1 + ε * max |ξ| |ζ|) ^ 2 := by
  obtain ⟨CG, hCG0, hCG⟩ := chart_G_bound hψ hd hψb hψ1
  obtain ⟨C₃, hC₃, h3⟩ := chart_fourier_smooth_le 3 (8 * Bf * (6 * CG * Bf ^ 3))
  refine ⟨C₃, hC₃, fun f χ hf hχ hχ0 hbd lev ε ξ ζ hε hε1 _ => ?_⟩
  set G : ℝ → ℂ := fun s => ((1 - ψ s : ℝ) : ℂ) * ((s : ℂ) - Complex.I * ε)⁻¹ with hG
  have hGC : ContDiff ℝ 3 G := by
    have h1 : ContDiff ℝ 3 (fun s : ℝ => ((1 - ψ s : ℝ) : ℂ)) :=
      (chart_contDiff_ofReal (n := 3)).comp (contDiff_const.sub hψ)
    exact h1.mul (ContDiff.inv (by fun_prop) (fun s => chart_sub_I_ne hε))
  have hGl : ContDiff ℝ 3 (fun s => G (s - lev)) := hGC.comp (contDiff_id.sub contDiff_const)
  have hχC : ContDiff ℝ 3 (fun P => (χ P : ℂ)) := (chart_contDiff_ofReal (n := 3)).comp hχ
  set g : ℝ × ℝ → ℂ := fun P => (χ P : ℂ) * G (f P - lev) with hg
  have hgC : ContDiff ℝ 3 g := hχC.mul (hGl.comp hf)
  have hg0 : ∀ P : ℝ × ℝ, P ∉ Set.Icc ((-1 : ℝ), (-1 : ℝ)) (1, 1) → g P = 0 := by
    intro P hP; simp [hg, hχ0 P hP]
  have hgb : ∀ k : ℕ, k ≤ 3 → ∀ P : ℝ × ℝ, ‖iteratedFDeriv ℝ k g P‖ ≤
      8 * Bf * (6 * CG * Bf ^ 3) := by
    intro k hk P
    by_cases hP : P ∈ Set.Icc ((-1 : ℝ), (-1 : ℝ)) (1, 1)
    · refine chart_mul_bound hχC (hGl.comp hf) P (fun i hi => ?_) (fun i hi => ?_) hk
      · have e : (fun P => (χ P : ℂ)) = Complex.ofRealLI ∘ χ := rfl
        rw [e, LinearIsometry.norm_iteratedFDeriv_comp_left _ hχ.contDiffAt
          (by exact_mod_cast hi)]
        exact (hbd i hi P hP).2
      · refine chart_comp_bound hGl hf (fun j hj s => ?_) hB P
          (fun j h1 h2 => (hbd j h2 P hP).1) hi
        rw [iteratedFDeriv_comp_sub]
        exact hCG ε hε j hj _
    · rw [chart_out_zero hg0 k P hP, norm_zero]
      have : 0 ≤ CG * Bf ^ 3 := by positivity
      positivity
  have key := h3 g hgC hg0 hgb ξ ζ
  have hD0 : 0 ≤ max |ξ| |ζ| := (abs_nonneg ξ).trans (le_max_left _ _)
  calc _ = ‖∫ P : ℝ × ℝ, Complex.exp (Complex.I * ((ξ * P.1 + ζ * P.2 : ℝ) : ℂ)) * g P‖ := rfl
    _ ≤ C₃ * (1 + max |ξ| |ζ|) ^ (-((3 : ℕ) : ℝ)) := key
    _ ≤ C₃ * ((1 + max |ξ| |ζ|) ^ (-(1 / 2 : ℝ)) / (1 + ε * max |ξ| |ζ|) ^ 2) := by
        gcongr
        exact_mod_cast chart_rpow3 hD0 hε.le hε1
    _ = _ := by ring

/-! ### Partition into boxes -/

/-- A one-dimensional partition: `θ` is `C³`, vanishes off `(0, 2w)`, and its translates by
`−1 − w + jw`, `j < N`, sum to `1` on `[−1, 1]` when `Nw ≥ 2 + w`. -/
private theorem chart_partition (w : ℝ) (hw : 0 < w) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ 3 θ ∧ (∀ x, θ x ≠ 0 → 0 < x ∧ x < 2 * w) ∧
      ∀ N : ℕ, 2 + w ≤ N * w → ∀ x : ℝ, |x| ≤ 1 →
        ∑ j ∈ Finset.range N, θ (x - (-1 - w + j * w)) = 1 := by
  set H := Real.smoothTransition
  refine ⟨fun x => H (x / w) - H (x / w - 1), ?_, fun x hx => ?_, fun N hN x hx => ?_⟩
  · have := (Real.smoothTransition.contDiff (n := 3))
    fun_prop
  · by_contra h
    rw [not_and_or, not_lt, not_lt] at h
    apply hx
    rcases h with h | h
    · have h1 : x / w ≤ 0 := div_nonpos_of_nonpos_of_nonneg h hw.le
      simp only [H]
      rw [Real.smoothTransition.zero_of_nonpos h1,
        Real.smoothTransition.zero_of_nonpos (by linarith),
        sub_self]
    · have h1 : 2 ≤ x / w := by rw [le_div_iff₀ hw]; linarith
      simp only [H]
      rw [Real.smoothTransition.one_of_one_le (by linarith),
        Real.smoothTransition.one_of_one_le (by linarith), sub_self]
  · set t := (x + 1 + w) / w with ht
    have e : ∀ j : ℕ, (x - (-1 - w + j * w)) / w = t - j := by
      intro j; rw [ht]; field_simp; ring
    simp only [e]
    have e2 : ∀ j : ℕ, H (t - j) - H (t - j - 1) = H (t - j) - H (t - ((j + 1 : ℕ) : ℝ)) := by
      intro j; push_cast; ring_nf
    simp only [e2]
    rw [Finset.sum_range_sub' (fun j : ℕ => H (t - j)) N]
    rw [abs_le] at hx
    have h1 : 1 ≤ t := by rw [ht, le_div_iff₀ hw]; linarith
    have h2 : t - N ≤ 0 := by
      rw [ht, sub_nonpos, div_le_iff₀ hw]; linarith
    simp only [Nat.cast_zero, sub_zero, H]
    rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.zero_of_nonpos h2, sub_zero]

/-- An integrable function: continuous and vanishing off the square. -/
private theorem chart_int_sq {K : ℝ × ℝ → ℂ} (hK : Continuous K)
    (h0 : ∀ P : ℝ × ℝ, P ∉ Set.Icc ((-1 : ℝ), (-1 : ℝ)) (1, 1) → K P = 0) : Integrable K := by
  refine chart_integrable_rect (p := -1) (q := 1) (p' := -1) (q' := 1) hK (fun x z h => h0 _ ?_)
  rw [chart_mem_sq]
  simp only [Set.mem_Icc, ← abs_le] at h
  tauto


/-- (12.5) [fr:chart]: a cutoff `χ` on `[−1, 1]²` and a level function `f`, both `C⁸` with
derivatives at most `B`, whose level curvature is at least `c` where `|f − λ| ≤ δ`, give
`|∫ e^{i(ξX + ζZ)} χ/(f − λ − i/𝓡)| ≤ C(1 + D)^{−1/2}(1 + D/𝓡)^{−2}`, `D = max(|ξ|, |ζ|)`,
`𝓡 ≥ 1`, with `C` depending only on `B, c, δ`. -/
theorem chart_fourier_le (B c δ : ℝ) (hc : 0 < c) (hδ : 0 < δ) : ∃ C : ℝ, 0 < C ∧
    ∀ f χ : ℝ × ℝ → ℝ, ContDiff ℝ 8 f → ContDiff ℝ 8 χ →
    (∀ P : ℝ × ℝ, P ∉ Set.Icc ((-1 : ℝ), (-1 : ℝ)) (1, 1) → χ P = 0) →
    (∀ k : ℕ, k ≤ 8 → ∀ P ∈ Set.Icc ((-1 : ℝ), (-1 : ℝ)) (1, 1),
      ‖iteratedFDeriv ℝ k f P‖ ≤ B ∧ ‖iteratedFDeriv ℝ k χ P‖ ≤ B) →
    ∀ lev R : ℝ, 1 ≤ R →
    (∀ P ∈ Set.Icc ((-1 : ℝ), (-1 : ℝ)) (1, 1), |f P - lev| ≤ δ → c ≤ |levelCurvature f P|) →
    ∀ ξ ζ : ℝ, ‖∫ P : ℝ × ℝ, Complex.exp (Complex.I * ((ξ * P.1 + ζ * P.2 : ℝ) : ℂ)) *
        (χ P : ℂ) / ((f P : ℂ) - lev - Complex.I / R)‖ ≤
      C * (1 + max |ξ| |ζ|) ^ (-(1 / 2 : ℝ)) * (1 + max |ξ| |ζ| / R) ^ (-(2 : ℝ)) := by
  -- constants depending on `B, c, δ` only
  set B' := max B 1 with hB'
  have hB'1 : 1 ≤ B' := le_max_right _ _
  have hBB' : B ≤ B' := le_max_left _ _
  set M := 10584 ^ 4 * B' with hMdef
  have hM1 : 1 ≤ M := by rw [hMdef]; nlinarith
  have hM0 : 0 < M := by linarith
  set ρ₀ := min (1 / 4) (min (δ / (2 * M)) (c / (24 * M ^ 3))) with hρ₀
  have hρ₀p : 0 < ρ₀ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hρ₀4 : ρ₀ ≤ 1 / 4 := min_le_left _ _
  have hρδ : M * ρ₀ ≤ δ / 2 := by
    have : ρ₀ ≤ δ / (2 * M) := (min_le_right _ _).trans (min_le_left _ _)
    calc M * ρ₀ ≤ M * (δ / (2 * M)) := by gcongr
      _ = δ / 2 := by field_simp
  have hρc : 12 * M ^ 3 * ρ₀ ≤ c / 2 := by
    have : ρ₀ ≤ c / (24 * M ^ 3) := (min_le_right _ _).trans (min_le_right _ _)
    calc 12 * M ^ 3 * ρ₀ ≤ 12 * M ^ 3 * (c / (24 * M ^ 3)) := by gcongr
      _ = c / 2 := by field_simp; ring
  obtain ⟨w, hw, hboxA⟩ := chart_box_frame M c ρ₀ hM1 hc hρ₀p hρ₀4
  set m₀ := Real.sqrt (c / (4 * M)) with hm₀
  have hm₀p : 0 < m₀ := Real.sqrt_pos.mpr (by positivity)
  set δ' := min (w * m₀ / 2) δ with hδ'
  have hδ'p : 0 < δ' := lt_min (by positivity) hδ
  have hδ'1 : δ' ≤ w * m₀ / 2 := min_le_left _ _
  have hδ'2 : δ' ≤ δ := min_le_right _ _
  obtain ⟨ψ, hψC, -, hψ1, hψ0⟩ := chart_cutoff1 0 (4 * δ' / 7) (by positivity)
  have hψ0' : ∀ s : ℝ, ψ s ≠ 0 → |s| < δ' := by
    intro s hs
    by_contra h
    exact hs (hψ0 s (by rw [sub_zero]; linarith [not_lt.mp h]))
  have hψcs : HasCompactSupport ψ := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -δ') (b := δ')) (fun s hs => ?_)
    by_contra h
    exact hs (abs_le.mp (hψ0' s h).le)
  obtain ⟨Cψ, hCψ0, hCψ⟩ := chart_cs_bound hψC hψcs
  obtain ⟨θ, hθC, hθ0, hθsum⟩ := chart_partition w hw
  set Θ : ℝ × ℝ → ℝ := fun P => θ P.1 * θ P.2 with hΘ
  have hΘC : ContDiff ℝ 3 Θ := (hθC.comp contDiff_fst).mul (hθC.comp contDiff_snd)
  have hΘcs : HasCompactSupport Θ := by
    refine HasCompactSupport.intro
      ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * w)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 2 * w)))
      (fun P hP => ?_)
    by_contra h
    apply hP
    have h1 : θ P.1 ≠ 0 := fun h0 => h (by simp [hΘ, h0])
    have h2 : θ P.2 ≠ 0 := fun h0 => h (by simp [hΘ, h0])
    obtain ⟨a1, b1⟩ := hθ0 _ h1
    obtain ⟨a2, b2⟩ := hθ0 _ h2
    exact ⟨⟨a1.le, b1.le⟩, ⟨a2.le, b2.le⟩⟩
  obtain ⟨CΘ, hCΘ0, hCΘ⟩ := chart_cs_bound hΘC hΘcs
  set U := 8 * B' * (6 * Cψ * B' ^ 3) with hU
  have hU0 : 0 ≤ U := by positivity
  set Aa := 8 * U * CΘ + 1 with hAa
  obtain ⟨C₁, hC₁, hbox⟩ := hboxA Aa (by positivity)
  obtain ⟨Cf, hCf, hfar⟩ := chart_far B' hB'1 hψC (d := 6 * δ' / 7) (by positivity) hCψ
    (fun s hs => hψ1 s (by rw [sub_zero]; linarith))
  set N : ℕ := ⌈2 / w⌉₊ + 1 with hN
  have hNw : 2 + w ≤ (N : ℝ) * w := by
    have h := Nat.le_ceil (2 / w)
    rw [hN]; push_cast
    have : 2 / w * w = 2 := by field_simp
    nlinarith
  refine ⟨(N : ℝ) ^ 2 * C₁ + Cf, by positivity, ?_⟩
  intro f χ hf8 hχ8 hχ0 hbd lev R hR hK ξ ζ
  have hf : ContDiff ℝ 3 f := hf8.of_le (by norm_num)
  have hχ : ContDiff ℝ 3 χ := hχ8.of_le (by norm_num)
  have hbd3 : ∀ k : ℕ, k ≤ 3 → ∀ P ∈ Set.Icc ((-1 : ℝ), (-1 : ℝ)) (1, 1),
      ‖iteratedFDeriv ℝ k f P‖ ≤ B' ∧ ‖iteratedFDeriv ℝ k χ P‖ ≤ B' := fun k hk P hP =>
    ⟨(hbd k (by omega) P hP).1.trans hBB', (hbd k (by omega) P hP).2.trans hBB'⟩
  set ε := 1 / R with hεdef
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by rw [hεdef, div_le_one (by linarith)]; exact hR
  -- the extension of `f` beyond the square
  obtain ⟨u, huC, hueq, hub⟩ := chart_extend f hf B' (1 / 4) (by linarith) (by norm_num)
    (fun k hk P h1 h2 => (hbd3 k hk P ((chart_mem_sq P).mpr ⟨h1, h2⟩)).1)
  have hKu : ∀ Q : ℝ × ℝ, |Q.1| ≤ 1 → |Q.2| ≤ 1 →
      levelCurvature u Q = levelCurvature f Q := by
    intro Q h1 h2
    obtain ⟨-, hd⟩ := hueq Q h1 h2
    rw [chart_K_iter (huC.of_le (by norm_num)), chart_K_iter (hf.of_le (by norm_num)),
      hd 1 (by norm_num), hd 2 (by norm_num)]
  have hubρ : ∀ k : ℕ, k ≤ 3 → ∀ Q : ℝ × ℝ, |Q.1| ≤ 1 + ρ₀ → |Q.2| ≤ 1 + ρ₀ →
      ‖iteratedFDeriv ℝ k u Q‖ ≤ M := fun k hk Q h1 h2 =>
    hub k hk Q (by linarith) (by linarith)
  have hKn : ∀ Q : ℝ × ℝ, |Q.1| ≤ 1 + ρ₀ → |Q.2| ≤ 1 + ρ₀ → u Q = lev →
      c / 2 ≤ |levelCurvature u Q| := by
    intro Q h1 h2 hQ
    refine chart_K_transfer (η := 1 / 4) huC hρ₀p.le hρ₀4 hρδ hρc
      (fun k hk P h1 h2 => hub k hk P h1 h2) (fun P h1 h2 hP => ?_) Q h1 h2
      (by rw [hQ, sub_self, abs_zero]; positivity)
    obtain ⟨hv, -⟩ := hueq P h1 h2
    rw [hKu P h1 h2]
    exact hK P ((chart_mem_sq P).mpr ⟨h1, h2⟩) (by rwa [← hv])
  -- the pieces
  set y : ℕ → ℝ := fun j => -1 - w + j * w with hy
  set a : ℕ → ℕ → ℝ × ℝ → ℝ := fun j k P => χ P * ψ (f P - lev) * Θ (P - (y j, y k)) with ha
  set den : ℝ × ℝ → ℂ := fun P => ((f P - lev : ℝ) : ℂ) - Complex.I * ε with hden
  have hden0 : ∀ P, den P ≠ 0 := fun P => chart_sub_I_ne hε
  set e : ℝ × ℝ → ℂ := fun P => Complex.exp (Complex.I * ((ξ * P.1 + ζ * P.2 : ℝ) : ℂ)) with he
  set Bx : ℕ → ℕ → ℝ × ℝ → ℂ := fun j k P => e P * (a j k P : ℂ) / den P with hBx
  set Fr : ℝ × ℝ → ℂ := fun P => e P * ((χ P : ℂ) * (((1 - ψ (f P - lev) : ℝ) : ℂ) *
    (den P)⁻¹)) with hFr
  have hsq : ∀ P : ℝ × ℝ, P ∈ Set.Icc ((-1 : ℝ), (-1 : ℝ)) (1, 1) →
      ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, Θ (P - (y j, y k)) = 1 := by
    intro P hP
    obtain ⟨h1, h2⟩ := (chart_mem_sq P).mp hP
    have e1 : ∀ j k, Θ (P - (y j, y k)) = θ (P.1 - y j) * θ (P.2 - y k) := fun j k => rfl
    simp only [e1]
    rw [← Finset.sum_mul_sum, hθsum N hNw P.1 h1, hθsum N hNw P.2 h2, one_mul]
  have hpt : ∀ P : ℝ × ℝ, e P * (χ P : ℂ) / ((f P : ℂ) - lev - Complex.I / R) =
      (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, Bx j k P) + Fr P := by
    intro P
    have hd : (f P : ℂ) - lev - Complex.I / R = den P := by
      simp only [hden, hεdef]; push_cast; ring
    rw [hd]
    by_cases hP : P ∈ Set.Icc ((-1 : ℝ), (-1 : ℝ)) (1, 1)
    · have hs : ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, Bx j k P =
          e P * ((χ P * ψ (f P - lev) : ℝ) : ℂ) / den P := by
        have : ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, a j k P = χ P * ψ (f P - lev) := by
          simp only [ha, ← Finset.mul_sum]
          rw [hsq P hP, mul_one]
        rw [← this]
        simp only [hBx]
        push_cast
        simp only [← Finset.sum_div, ← Finset.mul_sum]
      rw [hs]
      simp only [hFr]
      have := hden0 P
      field_simp
      push_cast
      ring
    · have h0 := hχ0 P hP
      simp [hBx, hFr, ha, h0]
  -- integrability
  have hfc : Continuous f := hf.continuous
  have hec : Continuous e := by simp only [he]; fun_prop
  have hdenc : Continuous den := by simp only [hden]; fun_prop
  have hac : ∀ j k, Continuous (a j k) := by
    intro j k
    simp only [ha]
    exact ((hχ.continuous.mul (hψC.continuous.comp (hfc.sub continuous_const))).mul
      (hΘC.continuous.comp (continuous_id.sub continuous_const)))
  have hBxc : ∀ j k, Continuous (Bx j k) := fun j k =>
    Continuous.div (hec.mul (Complex.continuous_ofReal.comp (hac j k))) hdenc hden0
  have hFrc : Continuous Fr := by
    simp only [hFr]
    refine hec.mul ((Complex.continuous_ofReal.comp hχ.continuous).mul
      ((Complex.continuous_ofReal.comp (continuous_const.sub
        (hψC.continuous.comp (hfc.sub continuous_const)))).mul (hdenc.inv₀ hden0)))
  have hBxi : ∀ j k, Integrable (Bx j k) := fun j k => chart_int_sq (hBxc j k) (fun P hP => by
    simp [hBx, ha, hχ0 P hP])
  have hFri : Integrable Fr := chart_int_sq hFrc (fun P hP => by simp [hFr, hχ0 P hP])
  -- the amplitude bounds
  have hχΨC : ContDiff ℝ 3 (fun P => χ P * ψ (f P - lev)) :=
    hχ.mul (hψC.comp (hf.sub contDiff_const))
  have hΘs : ∀ j k, ContDiff ℝ 3 (fun z : ℝ × ℝ => Θ (z - (y j, y k))) := fun j k =>
    hΘC.comp (contDiff_id.sub contDiff_const)
  have hΨb : ∀ P ∈ Set.Icc ((-1 : ℝ), (-1 : ℝ)) (1, 1), ∀ i : ℕ, i ≤ 3 →
      ‖iteratedFDeriv ℝ i (fun P => ψ (f P - lev)) P‖ ≤ 6 * Cψ * B' ^ 3 := by
    intro P hP i hi
    have hψl : ContDiff ℝ 3 (fun s => ψ (s - lev)) := hψC.comp (contDiff_id.sub contDiff_const)
    refine chart_comp_bound hψl hf (fun j hj s => ?_) hB'1 P
      (fun j h1 h2 => (hbd3 j h2 P hP).1) hi
    rw [iteratedFDeriv_comp_sub]
    exact hCψ j hj _
  have hχΨb : ∀ i : ℕ, i ≤ 3 → ∀ P,
      ‖iteratedFDeriv ℝ i (fun P => χ P * ψ (f P - lev)) P‖ ≤ U := by
    intro i hi P
    by_cases hP : P ∈ Set.Icc ((-1 : ℝ), (-1 : ℝ)) (1, 1)
    · exact chart_mul_bound hχ (hψC.comp (hf.sub contDiff_const)) P
        (fun j hj => (hbd3 j hj P hP).2) (hΨb P hP) hi
    · rw [chart_out_zero (fun P hP => by simp [hχ0 P hP]) i P hP, norm_zero]
      exact hU0
  have haC : ∀ j k, ContDiff ℝ 3 (a j k) := fun j k => hχΨC.mul (hΘs j k)
  have haB : ∀ j k, ∀ i : ℕ, i ≤ 3 → ∀ Q : ℝ × ℝ, ‖iteratedFDeriv ℝ i (a j k) Q‖ ≤ Aa := by
    intro j k i hi Q
    have h := chart_mul_bound hχΨC (hΘs j k) Q (fun i hi => hχΨb i hi Q) (fun i hi => by
      rw [iteratedFDeriv_comp_sub]; exact hCΘ i hi _) hi
    exact h.trans (by rw [hAa]; linarith)
  have hprops : ∀ j k Q, a j k Q ≠ 0 → Q ∈ Set.Icc ((-1 : ℝ), (-1 : ℝ)) (1, 1) ∧
      |f Q - lev| < δ' ∧ (0 < Q.1 - y j ∧ Q.1 - y j < 2 * w) ∧
      (0 < Q.2 - y k ∧ Q.2 - y k < 2 * w) := by
    intro j k Q hQ
    have h1 : χ Q ≠ 0 := fun h => hQ (by simp only [ha, h, zero_mul])
    have h2 : ψ (f Q - lev) ≠ 0 := fun h => hQ (by simp only [ha, h, mul_zero, zero_mul])
    have h3 : Θ (Q - (y j, y k)) ≠ 0 := fun h => hQ (by simp only [ha, h, mul_zero])
    have h31 : θ (Q.1 - y j) ≠ 0 := fun h => h3 (by simp only [hΘ, Prod.fst_sub, h, zero_mul])
    have h32 : θ (Q.2 - y k) ≠ 0 := fun h => h3 (by simp only [hΘ, Prod.snd_sub, h, mul_zero])
    refine ⟨?_, hψ0' _ h2, hθ0 _ h31, hθ0 _ h32⟩
    by_contra hQs
    exact h1 (hχ0 Q hQs)
  -- one box
  have hbx : ∀ j k, ‖∫ P, Bx j k P‖ ≤
      C₁ * (1 + max |ξ| |ζ|) ^ (-(1 / 2 : ℝ)) / (1 + ε * max |ξ| |ζ|) ^ 2 := by
    intro j k
    by_cases hz : ∃ P₀, a j k P₀ ≠ 0
    · obtain ⟨P₀, hP₀⟩ := hz
      obtain ⟨hPs, hPl, hPx, hPz⟩ := hprops j k P₀ hP₀
      obtain ⟨hP1, hP2⟩ := (chart_mem_sq P₀).mp hPs
      have hup := (hueq P₀ hP1 hP2).1
      have key := hbox u (a j k) P₀ lev ε ξ ζ huC (haC j k) hε hε1 hubρ (haB j k)
        (fun Q hQ => ?_) hP1 hP2 ?_ ?_ hKn
      · have heq : ∫ P, Bx j k P = ∫ P : ℝ × ℝ,
            Complex.exp (Complex.I * ((ξ * P.1 + ζ * P.2 : ℝ) : ℂ)) * (a j k P : ℂ) /
              (((u P - lev : ℝ) : ℂ) - Complex.I * ε) := by
          congr 1
          funext P
          by_cases hP : a j k P = 0
          · simp [hBx, hP]
          · obtain ⟨hPs', -⟩ := hprops j k P hP
            obtain ⟨h1, h2⟩ := (chart_mem_sq P).mp hPs'
            simp only [hBx, he, hden, (hueq P h1 h2).1]
        rw [heq]
        exact key
      · obtain ⟨-, -, hQx, hQz⟩ := hprops j k Q hQ
        constructor
        · rw [abs_le]; constructor <;> linarith [hQx.1, hQx.2, hPx.1, hPx.2]
        · rw [abs_le]; constructor <;> linarith [hQz.1, hQz.2, hPz.1, hPz.2]
      · rw [hup]
        exact (le_of_lt hPl).trans hδ'1
      · rw [hKu P₀ hP1 hP2]
        exact hK P₀ hPs ((le_of_lt hPl).trans hδ'2)
    · push Not at hz
      have h0 : ∀ P, Bx j k P = 0 := fun P => by simp [hBx, hz P]
      simp only [h0, integral_zero, norm_zero]
      positivity
  have hfr := hfar f χ hf hχ hχ0 hbd3 lev ε ξ ζ hε hε1 (fun P => chart_sub_I_ne hε)
  -- the sum
  have hint : (∫ P : ℝ × ℝ, Complex.exp (Complex.I * ((ξ * P.1 + ζ * P.2 : ℝ) : ℂ)) *
      (χ P : ℂ) / ((f P : ℂ) - lev - Complex.I / R)) =
      (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, ∫ P, Bx j k P) + ∫ P, Fr P := by
    have hfun : (fun P : ℝ × ℝ => Complex.exp (Complex.I * ((ξ * P.1 + ζ * P.2 : ℝ) : ℂ)) *
        (χ P : ℂ) / ((f P : ℂ) - lev - Complex.I / R)) =
        fun P => (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, Bx j k P) + Fr P := funext hpt
    rw [hfun, integral_add (integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun k _ => hBxi j k) hFri,
      integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun k _ => hBxi j k)]
    congr 1
    exact Finset.sum_congr rfl (fun j _ => integral_finsetSum _ (fun k _ => hBxi j k))
  have hrp : (1 + max |ξ| |ζ| / R) ^ (-(2 : ℝ)) = ((1 + ε * max |ξ| |ζ|) ^ 2)⁻¹ := by
    have e1 : max |ξ| |ζ| / R = ε * max |ξ| |ζ| := by rw [hεdef]; ring
    have hD0 : 0 ≤ max |ξ| |ζ| := (abs_nonneg ξ).trans (le_max_left _ _)
    rw [e1, Real.rpow_neg (by positivity), Real.rpow_two]
  rw [hint, hrp]
  calc ‖(∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, ∫ P, Bx j k P) + ∫ P, Fr P‖ ≤
        (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, ‖∫ P, Bx j k P‖) + ‖∫ P, Fr P‖ :=
        (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans
          (Finset.sum_le_sum fun j _ => norm_sum_le _ _)) le_rfl)
    _ ≤ (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
          C₁ * (1 + max |ξ| |ζ|) ^ (-(1 / 2 : ℝ)) / (1 + ε * max |ξ| |ζ|) ^ 2) +
        Cf * (1 + max |ξ| |ζ|) ^ (-(1 / 2 : ℝ)) / (1 + ε * max |ξ| |ζ|) ^ 2 :=
        add_le_add (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hbx j k) hfr
    _ = ((N : ℝ) ^ 2 * C₁ + Cf) * (1 + max |ξ| |ζ|) ^ (-(1 / 2 : ℝ)) *
          ((1 + ε * max |ξ| |ζ|) ^ 2)⁻¹ := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

end Anderson2D.Free
