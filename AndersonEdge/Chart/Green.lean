module

public import AndersonEdge.Chart.Energy
public import AndersonEdge.Chart.Symbol
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Reading the upper blocks, §28.1

The Green function `Γ_q` of the block `B_q`, its reading of the normalized powers
(28.3) [eq:P21], and the readings (28.2) [eq:P20] of a localized pair.
-/

@[expose] public section

open MeasureTheory Anderson2D.Fourier

noncomputable section

namespace AndersonEdge.Chart

/-- The Green function `Γ_q = B_q⁻¹ (δ⁻² 1_{0})` of (28.1) [eq:P19], as a Fourier integral. -/
def greenQ (δ : ℝ) (a : ℝ × ℝ) (n : Plane) : ℝ :=
  ((2 * Real.pi) ^ 2)⁻¹ * ∫ θ in Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi,
    Real.cos (n.1 * θ.1 + n.2 * θ.2) /
      (2 * ((1 - Real.cos (δ * a.1) * Real.cos θ.1) + (1 - Real.cos (δ * a.2) * Real.cos θ.2)))

/-- `𝒯_q(p, H) = δ² Σ_b Γ_q(b) exp (i p · b) H(b)`, (28.1) [eq:P19]. -/
def readT (δ : ℝ) (a p : ℝ × ℝ) (H : ℂ → ℂ) : ℂ :=
  (δ : ℂ) ^ 2 * ∑' n : Plane, (greenQ δ a n : ℂ) *
    Complex.exp (Complex.I * ((δ * (p.1 * n.1 + p.2 * n.2) : ℝ) : ℂ)) * H (latPt δ n)

section Pair

variable {N : ℕ} [NeZero N]

/-- The thin annulus `Λ`, (28.1) [eq:P19]. -/
def annulus (N : ℕ) [NeZero N] (u δ : ℝ) : Finset (Site N) :=
  Finset.univ.filter fun κ =>
    2 ≤ u * (lenR (scaledFreq δ κ) - 1) ∧ u * (lenR (scaledFreq δ κ) - 1) ≤ 3

/-- `Z_l = h Σ_x X_x exp (-i l · x)` at an integer frequency, (28.2) [eq:P20]. -/
def dft (X : Site N → ℝ) (p : Plane) : ℂ :=
  (N : ℂ)⁻¹ * ∑ x, (X x : ℂ) * star (phase N (toSite p) x)

/-- The parenthesis in (28.2) [eq:P20]: the reading at `q` of the family `P_k` and of the scaled
profile `Q / ε`. -/
def rowRead (δ u B : ℝ) (J : ℕ) (X : Site N → ℝ) (c : Site N → ℤ → ℂ) (q : ℤ → ℂ)
    (κ : Site N) : ℂ :=
  let a := scaledFreq δ κ
  (∑ k ∈ lowSet N u B,
    dft X (lift κ - lift k) * readT δ a (a - scaledFreq δ k) (harmPoly J (c k))) +
    readT δ a (-a) (harmPoly J q)

end Pair

/-! ### The Green function as a sum over walks -/

/-- The Fourier coefficients of `((c₁ cos θ₁ + c₂ cos θ₂) / 2) ^ k`, §28.1 [sub:signal-1]. -/
def green_walk (c₁ c₂ : ℝ) : ℕ → Plane → ℝ
  | 0, n => if n = 0 then 1 else 0
  | k + 1, n => c₁ / 4 * (green_walk c₁ c₂ k (n + (1, 0)) + green_walk c₁ c₂ k (n - (1, 0))) +
      c₂ / 4 * (green_walk c₁ c₂ k (n + (0, 1)) + green_walk c₁ c₂ k (n - (0, 1)))

private lemma green_walk_nonneg {c₁ c₂ : ℝ} (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) (k : ℕ) (n : Plane) :
    0 ≤ green_walk c₁ c₂ k n := by
  induction k generalizing n with
  | zero => unfold green_walk; split_ifs <;> norm_num
  | succ k ih =>
    unfold green_walk
    have := ih (n + (1, 0)); have := ih (n - (1, 0))
    have := ih (n + (0, 1)); have := ih (n - (0, 1))
    positivity

/-- The sum of the coefficients against a character with complex arguments. -/
private lemma green_walk_hasSum (c₁ c₂ : ℝ) (ζ : ℂ × ℂ) (k : ℕ) :
    HasSum (fun n : Plane => (green_walk c₁ c₂ k n : ℂ) * Complex.exp (ζ.1 * n.1 + ζ.2 * n.2))
      (((c₁ * Complex.cosh ζ.1 + c₂ * Complex.cosh ζ.2) / 2) ^ k) := by
  induction k with
  | zero =>
    have h := hasSum_ite_eq (0 : Plane) (1 : ℂ)
    refine (by simpa using h : HasSum _ _).congr_fun fun n => ?_
    by_cases hn : n = 0
    · simp [green_walk, hn]
    · simp [green_walk, hn]
  | succ k ih =>
    have hs : ∀ e : Plane, HasSum (fun n : Plane => (green_walk c₁ c₂ k (n + e) : ℂ) *
        Complex.exp (ζ.1 * n.1 + ζ.2 * n.2))
        (Complex.exp (-(ζ.1 * e.1 + ζ.2 * e.2)) *
          ((c₁ * Complex.cosh ζ.1 + c₂ * Complex.cosh ζ.2) / 2) ^ k) := by
      intro e
      have h := ((Equiv.addRight e).hasSum_iff.2 ih).mul_left
        (Complex.exp (-(ζ.1 * e.1 + ζ.2 * e.2)))
      refine h.congr_fun fun n => ?_
      simp only [Function.comp_apply, Equiv.coe_addRight]
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2
      simp only [Prod.fst_add, Prod.snd_add]
      push_cast
      ring
    have h := (((hs (1, 0)).add (hs (-(1, 0)))).mul_left ((c₁ / 4 : ℝ) : ℂ)).add
      (((hs (0, 1)).add (hs (-(0, 1)))).mul_left ((c₂ / 4 : ℝ) : ℂ))
    convert h using 1
    · funext n
      simp only [green_walk, sub_eq_add_neg]
      push_cast
      ring
    · rw [Complex.cosh, Complex.cosh, pow_succ]
      simp only [Prod.fst_neg, Prod.snd_neg]
      push_cast
      simp only [mul_one, mul_zero, add_zero, zero_add, mul_neg, neg_neg]
      ring

private lemma green_int_cos (m : ℤ) :
    ∫ θ in Set.Icc (-Real.pi) Real.pi, Real.cos (m * θ) = if m = 0 then 2 * Real.pi else 0 := by
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  split_ifs with h
  · subst h
    simp
    ring
  · have hm : (m : ℝ) ≠ 0 := by exact_mod_cast h
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hm, integral_cos, mul_neg,
      Real.sin_neg, Real.sin_int_mul_pi]
    simp

private lemma green_int_sin (m : ℤ) :
    ∫ θ in Set.Icc (-Real.pi) Real.pi, Real.sin (m * θ) = 0 := by
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  by_cases h : m = 0
  · subst h
    simp
  · have hm : (m : ℝ) ≠ 0 := by exact_mod_cast h
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.sin x) hm, integral_sin, mul_neg,
      Real.cos_neg]
    simp

private lemma green_integrable {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn f (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi) :=
  hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

private lemma green_int_zero (n : Plane) :
    ∫ θ in Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi,
      Real.cos (n.1 * θ.1 + n.2 * θ.2) = if n = 0 then (2 * Real.pi) ^ 2 else 0 := by
  have e : ∀ θ : ℝ × ℝ, Real.cos (n.1 * θ.1 + n.2 * θ.2) =
      Real.cos (n.1 * θ.1) * Real.cos (n.2 * θ.2) -
        Real.sin (n.1 * θ.1) * Real.sin (n.2 * θ.2) := fun θ => Real.cos_add _ _
  simp only [e]
  rw [integral_sub (green_integrable (by fun_prop)) (green_integrable (by fun_prop)),
    Measure.volume_eq_prod,
    setIntegral_prod_mul (fun x : ℝ => Real.cos (n.1 * x)) (fun x : ℝ => Real.cos (n.2 * x)),
    setIntegral_prod_mul (fun x : ℝ => Real.sin (n.1 * x)) (fun x : ℝ => Real.sin (n.2 * x)),
    green_int_cos, green_int_cos, green_int_sin, green_int_sin]
  by_cases h1 : n.1 = 0 <;> by_cases h2 : n.2 = 0 <;> simp [h1, h2, Prod.ext_iff, sq]

/-- The coefficients as Fourier integrals. -/
private lemma green_walk_int (c₁ c₂ : ℝ) (k : ℕ) (n : Plane) :
    ∫ θ in Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi,
      Real.cos (n.1 * θ.1 + n.2 * θ.2) *
        ((c₁ * Real.cos θ.1 + c₂ * Real.cos θ.2) / 2) ^ k =
      (2 * Real.pi) ^ 2 * green_walk c₁ c₂ k n := by
  induction k generalizing n with
  | zero =>
    simp only [pow_zero, mul_one, green_walk]
    rw [green_int_zero]
    split_ifs <;> simp
  | succ k ih =>
    have e : ∀ θ : ℝ × ℝ, Real.cos (n.1 * θ.1 + n.2 * θ.2) *
        ((c₁ * Real.cos θ.1 + c₂ * Real.cos θ.2) / 2) ^ (k + 1) =
        c₁ / 4 * (Real.cos ((n + (1, 0)).1 * θ.1 + (n + (1, 0)).2 * θ.2) *
            ((c₁ * Real.cos θ.1 + c₂ * Real.cos θ.2) / 2) ^ k +
          Real.cos ((n - (1, 0)).1 * θ.1 + (n - (1, 0)).2 * θ.2) *
            ((c₁ * Real.cos θ.1 + c₂ * Real.cos θ.2) / 2) ^ k) +
        c₂ / 4 * (Real.cos ((n + (0, 1)).1 * θ.1 + (n + (0, 1)).2 * θ.2) *
            ((c₁ * Real.cos θ.1 + c₂ * Real.cos θ.2) / 2) ^ k +
          Real.cos ((n - (0, 1)).1 * θ.1 + (n - (0, 1)).2 * θ.2) *
            ((c₁ * Real.cos θ.1 + c₂ * Real.cos θ.2) / 2) ^ k) := by
      intro θ
      have a1 : ((n + (1, 0)).1 : ℝ) * θ.1 + (n + (1, 0)).2 * θ.2 =
          (n.1 * θ.1 + n.2 * θ.2) + θ.1 := by simp; ring
      have a2 : ((n - (1, 0)).1 : ℝ) * θ.1 + (n - (1, 0)).2 * θ.2 =
          (n.1 * θ.1 + n.2 * θ.2) - θ.1 := by simp; ring
      have a3 : ((n + (0, 1)).1 : ℝ) * θ.1 + (n + (0, 1)).2 * θ.2 =
          (n.1 * θ.1 + n.2 * θ.2) + θ.2 := by simp; ring
      have a4 : ((n - (0, 1)).1 : ℝ) * θ.1 + (n - (0, 1)).2 * θ.2 =
          (n.1 * θ.1 + n.2 * θ.2) - θ.2 := by simp; ring
      rw [a1, a2, a3, a4]
      generalize (n.1 * θ.1 + n.2 * θ.2 : ℝ) = φ
      rw [Real.cos_add φ, Real.cos_sub φ, Real.cos_add φ, Real.cos_sub φ]
      ring
    simp only [e]
    have hi : ∀ m : Plane, IntegrableOn (fun θ : ℝ × ℝ => Real.cos (m.1 * θ.1 + m.2 * θ.2) *
        ((c₁ * Real.cos θ.1 + c₂ * Real.cos θ.2) / 2) ^ k)
        (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi) := fun m =>
      green_integrable (by fun_prop)
    have hs : ∀ (m m' : Plane) (c : ℝ), IntegrableOn (fun θ : ℝ × ℝ =>
        c * (Real.cos (m.1 * θ.1 + m.2 * θ.2) *
            ((c₁ * Real.cos θ.1 + c₂ * Real.cos θ.2) / 2) ^ k +
          Real.cos (m'.1 * θ.1 + m'.2 * θ.2) *
            ((c₁ * Real.cos θ.1 + c₂ * Real.cos θ.2) / 2) ^ k))
        (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi) := fun m m' c =>
      green_integrable (by fun_prop)
    rw [integral_add (hs _ _ _) (hs _ _ _), integral_const_mul, integral_const_mul,
      integral_add (hi _) (hi _), integral_add (hi _) (hi _), ih, ih, ih, ih, green_walk]
    ring

/-- The Green function is the sum of the coefficients. -/
private lemma green_series {δ : ℝ} {a : ℝ × ℝ} (h₁ : 0 ≤ Real.cos (δ * a.1))
    (h₂ : 0 ≤ Real.cos (δ * a.2)) (h : Real.cos (δ * a.1) + Real.cos (δ * a.2) < 2) (n : Plane) :
    HasSum (fun k => green_walk (Real.cos (δ * a.1)) (Real.cos (δ * a.2)) k n / 4)
      (greenQ δ a n) := by
  obtain ⟨c₁, hc₁⟩ : ∃ c, c = Real.cos (δ * a.1) := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c, c = Real.cos (δ * a.2) := ⟨_, rfl⟩
  unfold greenQ
  simp only [← hc₁, ← hc₂] at h h₁ h₂ ⊢
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi := ⟨_, rfl⟩
  have hA : ∀ θ : ℝ × ℝ, |(c₁ * Real.cos θ.1 + c₂ * Real.cos θ.2) / 2| ≤ (c₁ + c₂) / 2 := by
    intro θ
    have g1 := abs_le.1 (Real.abs_cos_le_one θ.1)
    have g2 := abs_le.1 (Real.abs_cos_le_one θ.2)
    rw [abs_le]
    constructor <;> nlinarith
  have hr0 : 0 ≤ (c₁ + c₂) / 2 := by linarith
  have hr1 : (c₁ + c₂) / 2 < 1 := by linarith
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℝ × ℝ → ℝ, F = fun k θ => Real.cos (n.1 * θ.1 + n.2 * θ.2) *
      ((c₁ * Real.cos θ.1 + c₂ * Real.cos θ.2) / 2) ^ k := ⟨_, rfl⟩
  have hFc : ∀ k, Continuous (F k) := fun k => by rw [hF]; fun_prop
  have hFi : ∀ k, IntegrableOn (F k) Q := fun k => by rw [hQ]; exact green_integrable (hFc k)
  have hFb : ∀ k θ, ‖F k θ‖ ≤ ((c₁ + c₂) / 2) ^ k := by
    intro k θ
    rw [hF]
    dsimp only
    rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (by positivity) (Real.abs_cos_le_one _)).trans
      (pow_le_pow_left₀ (abs_nonneg _) (hA θ) k)
  have hgeo := summable_geometric_of_lt_one hr0 hr1
  have hQf : volume Q ≠ ⊤ := by
    rw [hQ]; exact (isCompact_Icc.prod isCompact_Icc).measure_ne_top
  have hsum : Summable fun k => ∫ θ in Q, ‖F k θ‖ := by
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun θ => norm_nonneg _)
      (fun k => ?_) (hgeo.mul_right (volume.real Q))
    have := norm_setIntegral_le_of_norm_le_const (f := fun θ => ‖F k θ‖) (μ := volume) (s := Q)
      (C := ((c₁ + c₂) / 2) ^ k) hQf.lt_top (fun θ _ => by rw [norm_norm]; exact hFb k θ)
    exact (le_abs_self _).trans this
  have h1 := hasSum_integral_of_summable_integral_norm hFi hsum
  have e : ∀ θ : ℝ × ℝ, ∑' k, F k θ = 4 * (Real.cos (n.1 * θ.1 + n.2 * θ.2) /
      (2 * ((1 - c₁ * Real.cos θ.1) + (1 - c₂ * Real.cos θ.2)))) := by
    intro θ
    have hlt := (hA θ).trans_lt hr1
    rw [hF]
    dsimp only
    rw [tsum_mul_left, tsum_geometric_of_abs_lt_one hlt]
    have h2 := (abs_lt.1 hlt).2
    have h3 : (1 - (c₁ * Real.cos θ.1 + c₂ * Real.cos θ.2) / 2) ≠ 0 := by linarith
    have h4 : 2 * ((1 - c₁ * Real.cos θ.1) + (1 - c₂ * Real.cos θ.2)) =
        4 * (1 - (c₁ * Real.cos θ.1 + c₂ * Real.cos θ.2) / 2) := by ring
    rw [h4]
    field_simp
  simp only [e] at h1
  rw [integral_const_mul] at h1
  have h5 := h1.mul_left (((2 * Real.pi) ^ 2)⁻¹ / 4)
  have hpi : (2 * Real.pi) ^ 2 ≠ 0 := by positivity
  rw [hQ] at h5
  convert h5 using 1
  · funext k
    rw [hF]
    dsimp only
    rw [green_walk_int]
    field_simp
  · ring

/-- The generating function of the Green function: absolute convergence and value. -/
private lemma green_gen {δ : ℝ} {a : ℝ × ℝ} (h₁ : 0 ≤ Real.cos (δ * a.1))
    (h₂ : 0 ≤ Real.cos (δ * a.2)) (h : Real.cos (δ * a.1) + Real.cos (δ * a.2) < 2) (ζ : ℂ × ℂ)
    (hζ : Real.cos (δ * a.1) * Real.cosh ζ.1.re + Real.cos (δ * a.2) * Real.cosh ζ.2.re < 2) :
    HasSum (fun n : Plane => (greenQ δ a n : ℂ) * Complex.exp (ζ.1 * n.1 + ζ.2 * n.2))
      ((4 - 2 * (Real.cos (δ * a.1) * Complex.cosh ζ.1 +
        Real.cos (δ * a.2) * Complex.cosh ζ.2))⁻¹) := by
  have hser := green_series h₁ h₂ h
  obtain ⟨c₁, hc₁⟩ : ∃ c, c = Real.cos (δ * a.1) := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c, c = Real.cos (δ * a.2) := ⟨_, rfl⟩
  simp only [← hc₁, ← hc₂] at h h₁ h₂ hζ hser ⊢
  obtain ⟨r, hr⟩ : ∃ r, r = (c₁ * Real.cosh ζ.1.re + c₂ * Real.cosh ζ.2.re) / 2 := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by
    have := Real.cosh_pos ζ.1.re
    have := Real.cosh_pos ζ.2.re
    rw [hr]; positivity
  have hr1 : r < 1 := by rw [hr]; linarith
  have hreal : ∀ k, HasSum (fun n : Plane =>
      ‖(green_walk c₁ c₂ k n : ℂ) * Complex.exp (ζ.1 * n.1 + ζ.2 * n.2)‖) (r ^ k) := by
    intro k
    have g := green_walk_hasSum c₁ c₂ ((ζ.1.re : ℂ), (ζ.2.re : ℂ)) k
    rw [← Complex.hasSum_ofReal]
    convert g using 1
    · funext n
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (green_walk_nonneg h₁ h₂ k n),
        Complex.norm_exp]
      push_cast
      congr 2
      simp
    · rw [hr]
      push_cast
      ring
  have hsp : Summable fun p : ℕ × Plane =>
      (green_walk c₁ c₂ p.1 p.2 : ℂ) * Complex.exp (ζ.1 * p.2.1 + ζ.2 * p.2.2) := by
    refine Summable.of_norm ((summable_prod_of_nonneg fun p => norm_nonneg _).2 ⟨fun k =>
      (hreal k).summable, ?_⟩)
    simp only [(hreal _).tsum_eq]
    exact summable_geometric_of_lt_one hr0 hr1
  have hz : ‖(c₁ * Complex.cosh ζ.1 + c₂ * Complex.cosh ζ.2) / 2‖ < 1 := by
    have g := norm_tsum_le_tsum_norm (hreal 1).summable
    rw [(hreal 1).tsum_eq, (green_walk_hasSum c₁ c₂ ζ 1).tsum_eq, pow_one, pow_one] at g
    exact g.trans_lt hr1
  have htot : HasSum (fun p : ℕ × Plane =>
      (green_walk c₁ c₂ p.1 p.2 : ℂ) * Complex.exp (ζ.1 * p.2.1 + ζ.2 * p.2.2))
      (1 - (c₁ * Complex.cosh ζ.1 + c₂ * Complex.cosh ζ.2) / 2)⁻¹ := by
    have g := hsp.hasSum.prod_fiberwise fun k => green_walk_hasSum c₁ c₂ ζ k
    rw [(hasSum_geometric_of_norm_lt_one hz).unique g]
    exact hsp.hasSum
  have hswap := ((Equiv.prodComm Plane ℕ).hasSum_iff.2 htot).prod_fiberwise (g := fun n =>
    ((4 * greenQ δ a n : ℝ) : ℂ) * Complex.exp (ζ.1 * n.1 + ζ.2 * n.2)) fun n => by
      have g := (Complex.hasSum_ofReal.2 ((hser n).mul_left 4)).mul_right
        (Complex.exp (ζ.1 * n.1 + ζ.2 * n.2))
      refine g.congr_fun fun k => ?_
      simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk]
      push_cast
      ring
  have g := hswap.mul_left (1 / 4 : ℂ)
  have hne : 1 - (c₁ * Complex.cosh ζ.1 + c₂ * Complex.cosh ζ.2) / 2 ≠ 0 := by
    intro h0
    rw [← sub_eq_zero.1 h0, norm_one] at hz
    exact lt_irrefl _ hz
  convert g using 1
  · funext n
    push_cast
    ring
  · have e : 4 - 2 * (c₁ * Complex.cosh ζ.1 + c₂ * Complex.cosh ζ.2) =
        4 * (1 - (c₁ * Complex.cosh ζ.1 + c₂ * Complex.cosh ζ.2) / 2) := by ring
    rw [e, mul_inv]
    ring

private lemma green_cos {δ : ℝ} (hδ : 0 < δ) {a : ℝ × ℝ} (ha : a ≠ 0)
    (h₁ : δ * |a.1| ≤ Real.pi / 2) (h₂ : δ * |a.2| ≤ Real.pi / 2) :
    0 ≤ Real.cos (δ * a.1) ∧ 0 ≤ Real.cos (δ * a.2) ∧
      Real.cos (δ * a.1) + Real.cos (δ * a.2) < 2 := by
  have hpi := Real.pi_pos
  have key : ∀ t : ℝ, δ * |t| ≤ Real.pi / 2 →
      0 ≤ Real.cos (δ * t) ∧ (t ≠ 0 → Real.cos (δ * t) < 1) := by
    intro t ht
    have h : |δ * t| ≤ Real.pi / 2 := by rwa [abs_mul, abs_of_pos hδ]
    have h' := abs_le.1 h
    refine ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith, h'.2⟩, fun h0 => ?_⟩
    refine lt_of_le_of_ne (Real.cos_le_one _) fun h1 => ?_
    have h2 := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)).1 h1
    exact h0 ((mul_eq_zero.1 h2).resolve_left hδ.ne')
  obtain ⟨g1, g2⟩ := key a.1 h₁
  obtain ⟨g3, g4⟩ := key a.2 h₂
  refine ⟨g1, g3, ?_⟩
  by_cases h : a.1 = 0
  · have h' : a.2 ≠ 0 := fun h0 => ha (Prod.ext h h0)
    linarith [g4 h', Real.cos_le_one (δ * a.1)]
  · linarith [g2 h, Real.cos_le_one (δ * a.2)]

private lemma green_nonneg {δ : ℝ} (hδ : 0 < δ) {a : ℝ × ℝ} (ha : a ≠ 0)
    (h₁ : δ * |a.1| ≤ Real.pi / 2) (h₂ : δ * |a.2| ≤ Real.pi / 2) (n : Plane) :
    0 ≤ greenQ δ a n := by
  obtain ⟨g1, g2, g3⟩ := green_cos hδ ha h₁ h₂
  exact (green_series g1 g2 g3 n).nonneg fun k =>
    div_nonneg (green_walk_nonneg g1 g2 k n) (by norm_num)

/-- `Γ_q` is even and inverts the block `B_q`, (28.1) [eq:P19]. -/
theorem greenQ_solves {δ : ℝ} (hδ : 0 < δ) {a : ℝ × ℝ} (ha : a ≠ 0) (h₁ : δ * |a.1| ≤ Real.pi / 2)
    (h₂ : δ * |a.2| ≤ Real.pi / 2) (n : Plane) :
    greenQ δ a (-n) = greenQ δ a n ∧
      blkB δ a (fun m => (greenQ δ a m : ℂ)) n = if n = 0 then ((1 / δ ^ 2 : ℝ) : ℂ) else 0 := by
  constructor
  · unfold greenQ
    congr 2
    funext θ
    have e : ((-n).1 : ℝ) * θ.1 + (-n).2 * θ.2 = -(n.1 * θ.1 + n.2 * θ.2) := by
      simp only [Prod.fst_neg, Prod.snd_neg]
      push_cast
      ring
    rw [e, Real.cos_neg]
  · obtain ⟨g1, g2, g3⟩ := green_cos hδ ha h₁ h₂
    have hs := green_series g1 g2 g3
    have k1 := (hasSum_nat_add_iff' 1).2 (hs n)
    have k2 := (((hs (n + (1, 0))).add (hs (n - (1, 0)))).mul_left (Real.cos (δ * a.1) / 4)).add
      (((hs (n + (0, 1))).add (hs (n - (0, 1)))).mul_left (Real.cos (δ * a.2) / 4))
    have k3 := k1.unique (k2.congr_fun fun k => by rw [green_walk]; ring)
    rw [Finset.sum_range_one, green_walk] at k3
    unfold blkB
    split_ifs with h
    · rw [ite_eq_left h] at k3
      have k4 := congrArg (fun r : ℝ => (r : ℂ)) k3
      push_cast at k4 ⊢
      linear_combination (4 / (δ : ℂ) ^ 2) * k4
    · rw [ite_eq_right h] at k3
      have k4 := congrArg (fun r : ℝ => (r : ℂ)) k3
      push_cast at k4 ⊢
      linear_combination (4 / (δ : ℂ) ^ 2) * k4

/-- The value at zero read by `Γ_q`, §28.1 [sub:signal-1]. -/
theorem greenQ_read_zero {δ : ℝ} (hδ : 0 < δ) {a : ℝ × ℝ} (ha : a ≠ 0)
    (h₁ : δ * |a.1| ≤ Real.pi / 2) (h₂ : δ * |a.2| ≤ Real.pi / 2) {f : Plane → ℂ}
    (hf : f.support.Finite) :
    (δ : ℂ) ^ 2 * ∑' n, (greenQ δ a n : ℂ) * blkB δ a f n = f 0 := by
  obtain ⟨G, hG⟩ : ∃ G : Plane → ℂ, G = fun m => (greenQ δ a m : ℂ) := ⟨_, rfl⟩
  have hs : ∀ e e' : Plane, Summable fun n => G (n + e) * f (n + e') := fun e e' =>
    summable_of_hasFiniteSupport ((hf.preimage (add_left_injective e').injOn).subset
      fun n hn h => hn (by
        have h0 : f (n + e') = 0 := h
        simp [h0]))
  have h0 : ∀ e : Plane, ∑' n, G (n + 0) * f (n + e) = ∑' n, G (n + -e) * f (n + 0) := by
    intro e
    rw [← (Equiv.addRight e).tsum_eq fun n => G (n + -e) * f (n + 0)]
    exact tsum_congr fun n => by
      simp only [Equiv.coe_addRight, add_zero, add_neg_cancel_right]
  obtain ⟨c₁, hc₁⟩ : ∃ c : ℂ, c = Real.cos (δ * a.1) := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c : ℂ, c = Real.cos (δ * a.2) := ⟨_, rfl⟩
  have e1 : ∀ n, (greenQ δ a n : ℂ) * blkB δ a f n = ((1 / δ ^ 2 : ℝ) : ℂ) *
      (4 * (G (n + 0) * f (n + 0)) - c₁ * (G (n + 0) * f (n + (1, 0))) -
        c₁ * (G (n + 0) * f (n + -(1, 0))) - c₂ * (G (n + 0) * f (n + (0, 1))) -
        c₂ * (G (n + 0) * f (n + -(0, 1)))) := by
    intro n
    simp only [hG, blkB, hc₁, hc₂, add_zero, sub_eq_add_neg]
    push_cast
    ring
  have e2 : ∀ n, G n * 0 + blkB δ a G n * f n = ((1 / δ ^ 2 : ℝ) : ℂ) *
      (4 * (G (n + 0) * f (n + 0)) - c₁ * (G (n + -(1, 0)) * f (n + 0)) -
        c₁ * (G (n + (1, 0)) * f (n + 0)) - c₂ * (G (n + -(0, 1)) * f (n + 0)) -
        c₂ * (G (n + (0, 1)) * f (n + 0))) := by
    intro n
    simp only [blkB, hc₁, hc₂, add_zero, sub_eq_add_neg]
    push_cast
    ring
  have split : ∀ (F₀ F₁ F₂ F₃ F₄ : Plane → ℂ), Summable F₀ → Summable F₁ → Summable F₂ →
      Summable F₃ → Summable F₄ → ∑' n, ((1 / δ ^ 2 : ℝ) : ℂ) *
        (4 * F₀ n - c₁ * F₁ n - c₁ * F₂ n - c₂ * F₃ n - c₂ * F₄ n) = ((1 / δ ^ 2 : ℝ) : ℂ) *
        (4 * (∑' n, F₀ n) - c₁ * (∑' n, F₁ n) - c₁ * (∑' n, F₂ n) - c₂ * (∑' n, F₃ n) -
          c₂ * (∑' n, F₄ n)) := by
    intro F₀ F₁ F₂ F₃ F₄ s0 s1 s2 s3 s4
    exact (((((s0.hasSum.mul_left 4).sub (s1.hasSum.mul_left c₁)).sub
      (s2.hasSum.mul_left c₁)).sub (s3.hasSum.mul_left c₂)).sub
      (s4.hasSum.mul_left c₂)).mul_left _ |>.tsum_eq
  have key : ∑' n, (greenQ δ a n : ℂ) * blkB δ a f n = ∑' n, blkB δ a G n * f n := by
    have e3 : ∀ n, blkB δ a G n * f n = G n * 0 + blkB δ a G n * f n := fun n => by ring
    rw [tsum_congr e1, tsum_congr e3, tsum_congr e2,
      split _ _ _ _ _ (hs 0 0) (hs 0 (1, 0)) (hs 0 (-(1, 0))) (hs 0 (0, 1)) (hs 0 (-(0, 1))),
      split _ _ _ _ _ (hs 0 0) (hs (-(1, 0)) 0) (hs (1, 0) 0) (hs (-(0, 1)) 0) (hs (0, 1) 0)]
    rw [h0 (1, 0), h0 (-(1, 0)), h0 (0, 1), h0 (-(0, 1)), neg_neg, neg_neg]
  rw [key, hG]
  have e4 : ∀ n, blkB δ a (fun m => (greenQ δ a m : ℂ)) n * f n =
      if n = 0 then ((1 / δ ^ 2 : ℝ) : ℂ) * f 0 else 0 := by
    intro n
    rw [(greenQ_solves hδ ha h₁ h₂ n).2]
    split_ifs with h
    · rw [h]
    · rw [zero_mul]
  rw [tsum_congr e4, tsum_ite_eq]
  have hδ' : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  push_cast
  field_simp

/-! ### Exponential decay -/

private lemma green_lenZ_eq (n : Plane) : lenZ n = ‖(⟨n.1, n.2⟩ : ℂ)‖ := by
  rw [lenZ, Complex.norm_def, Complex.normSq_mk]
  congr 1
  ring

private lemma green_lenZ_add (a b : Plane) : lenZ (a + b) ≤ lenZ a + lenZ b := by
  have h : (⟨(a + b).1, (a + b).2⟩ : ℂ) = ⟨a.1, a.2⟩ + ⟨b.1, b.2⟩ := by
    apply Complex.ext <;> simp
  rw [green_lenZ_eq, green_lenZ_eq, green_lenZ_eq, h]
  exact norm_add_le _ _

private lemma green_lenZ_sq (n : Plane) : lenZ n ^ 2 = (n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2 :=
  Real.sq_sqrt (by positivity)

private lemma green_lenZ_nonneg (n : Plane) : 0 ≤ lenZ n := Real.sqrt_nonneg _

private lemma green_abs_le (n : Plane) : |(n.1 : ℝ)| ≤ lenZ n ∧ |(n.2 : ℝ)| ≤ lenZ n :=
  ⟨Real.abs_le_sqrt (by nlinarith [sq_nonneg (n.2 : ℝ)]),
    Real.abs_le_sqrt (by nlinarith [sq_nonneg (n.1 : ℝ)])⟩

private lemma green_wgt_pos (δ : ℝ) (n : Plane) : 0 < wgt δ n := Real.exp_pos _

private lemma green_wgt_le {δ : ℝ} (hδ : 0 < δ) (n : Plane) :
    wgt δ n ≤ Real.exp (-(δ * lenZ n)) ∧ (wgt δ n)⁻¹ ≤ Real.exp (1 + δ * lenZ n) := by
  have h0 : 0 ≤ δ * lenZ n := mul_nonneg hδ.le (green_lenZ_nonneg n)
  unfold wgt
  rw [← Real.exp_neg, neg_neg]
  refine ⟨Real.exp_le_exp.2 (neg_le_neg (Real.le_sqrt_of_sq_le (by linarith))),
    Real.exp_le_exp.2 (Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩)⟩

private lemma green_summable_int {c : ℝ} (hc : 0 < c) :
    Summable fun m : ℤ => Real.exp (-(c * |(m : ℝ)|)) := by
  have h : Summable fun k : ℕ => Real.exp (-(c * |((k : ℤ) : ℝ)|)) := by
    have g := summable_geometric_of_lt_one (Real.exp_pos (-c)).le
      (Real.exp_lt_one_iff.2 (by linarith))
    refine g.congr fun k => ?_
    rw [← Real.exp_natCast_mul]
    congr 1
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg k)]
    ring
  refine summable_int_iff_summable_nat_and_neg.2 ⟨h, h.congr fun k => ?_⟩
  rw [Int.cast_neg, abs_neg]

private lemma green_summable_exp {c : ℝ} (hc : 0 < c) :
    Summable fun n : Plane => Real.exp (-(c * lenZ n)) := by
  have h := green_summable_int (half_pos hc)
  refine Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) (fun n => ?_)
    (h.mul_of_nonneg h (fun _ => (Real.exp_pos _).le) fun _ => (Real.exp_pos _).le)
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 := green_abs_le n
  nlinarith

private lemma green_pow_le (j : ℕ) {s : ℝ} (hs : 0 < s) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 0 ≤ x → x ^ j ≤ K * Real.exp (s * x) := by
  refine ⟨j.factorial / s ^ j, by positivity, fun x hx => ?_⟩
  have h := Real.pow_div_factorial_le_exp (s * x) (by positivity) j
  rw [div_le_iff₀ (by positivity), mul_pow] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

/-- Exponential decay at the rate at which the symbol stays positive. -/
private lemma green_decay {δ : ℝ} (hδ : 0 < δ) {a : ℝ × ℝ} (ha : a ≠ 0)
    (h₁ : δ * |a.1| ≤ Real.pi / 2) (h₂ : δ * |a.2| ≤ Real.pi / 2) {r k : ℝ} (hk : 0 < k)
    (H : ∀ ρ : ℝ × ℝ, ρ.1 ^ 2 + ρ.2 ^ 2 ≤ r ^ 2 → Real.cos (δ * a.1) * Real.cosh ρ.1 +
      Real.cos (δ * a.2) * Real.cosh ρ.2 ≤ 2 - k) (n : Plane) :
    greenQ δ a n ≤ (2 * k)⁻¹ * Real.exp (-(r * lenZ n)) := by
  obtain ⟨g1, g2, g3⟩ := green_cos hδ ha h₁ h₂
  obtain ⟨L, hL⟩ : ∃ L, L = lenZ n := ⟨_, rfl⟩
  have hL2 : L ^ 2 = (n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2 := by rw [hL, green_lenZ_sq]
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ × ℝ, ρ = (r * n.1 / L, r * n.2 / L) := ⟨_, rfl⟩
  have hρ1 : ρ.1 ^ 2 + ρ.2 ^ 2 ≤ r ^ 2 := by
    rw [hρ]
    dsimp only
    rw [div_pow, div_pow, ← add_div]
    refine div_le_of_le_mul₀ (sq_nonneg _) (sq_nonneg _) (le_of_eq ?_)
    rw [hL2]
    ring
  have hρ2 : ρ.1 * n.1 + ρ.2 * n.2 = r * L := by
    rw [hρ]
    dsimp only
    by_cases h0 : L = 0
    · rw [h0]; simp
    · field_simp
      rw [hL2]
  have hH := H ρ hρ1
  have h := green_gen g1 g2 g3 ((ρ.1 : ℂ), (ρ.2 : ℂ)) (by simp only [Complex.ofReal_re]; linarith)
  have h' : HasSum (fun n : Plane => greenQ δ a n * Real.exp (ρ.1 * n.1 + ρ.2 * n.2))
      ((4 - 2 * (Real.cos (δ * a.1) * Real.cosh ρ.1 +
        Real.cos (δ * a.2) * Real.cosh ρ.2))⁻¹) := by
    rw [← Complex.hasSum_ofReal]
    push_cast at h ⊢
    exact h
  have h3 := le_hasSum h' n fun m _ =>
    mul_nonneg (green_nonneg hδ ha h₁ h₂ m) (Real.exp_pos _).le
  have h4 : (4 - 2 * (Real.cos (δ * a.1) * Real.cosh ρ.1 +
      Real.cos (δ * a.2) * Real.cosh ρ.2))⁻¹ ≤ (2 * k)⁻¹ :=
    inv_anti₀ (by positivity) (by linarith)
  rw [hρ2] at h3
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), ← hL]
  exact h3.trans h4

/-- Some positive rate, for every nonzero frequency in the window. -/
private lemma green_rate {δ : ℝ} (hδ : 0 < δ) {a : ℝ × ℝ} (ha : a ≠ 0)
    (h₁ : δ * |a.1| ≤ Real.pi / 2) (h₂ : δ * |a.2| ≤ Real.pi / 2) :
    ∃ r k : ℝ, 0 < r ∧ 0 < k ∧ ∀ ρ : ℝ × ℝ, ρ.1 ^ 2 + ρ.2 ^ 2 ≤ r ^ 2 →
      Real.cos (δ * a.1) * Real.cosh ρ.1 + Real.cos (δ * a.2) * Real.cosh ρ.2 ≤ 2 - k := by
  obtain ⟨g1, g2, g3⟩ := green_cos hδ ha h₁ h₂
  obtain ⟨s, hs⟩ : ∃ s, s = Real.cos (δ * a.1) + Real.cos (δ * a.2) := ⟨_, rfl⟩
  rw [← hs] at g3
  have hc : Filter.Tendsto (fun r : ℝ => s * Real.cosh r) (nhds 0) (nhds (s * Real.cosh 0)) :=
    (Real.continuous_cosh.const_mul s).tendsto 0
  rw [Real.cosh_zero, mul_one] at hc
  have he := hc.eventually (gt_mem_nhds (show s < 1 + s / 2 by linarith))
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 he
  refine ⟨ε / 2, 1 - s / 2, half_pos hε, by linarith, fun ρ hρ => ?_⟩
  have h5 := hb (y := ε / 2) (by rw [Real.dist_0_eq_abs, abs_of_pos (half_pos hε)]; linarith)
  have hj : ∀ t : ℝ, t ^ 2 ≤ (ε / 2) ^ 2 → Real.cosh t ≤ Real.cosh (ε / 2) := fun t ht =>
    Real.cosh_le_cosh.2 (sq_le_sq.1 ht)
  have h6 := mul_le_mul_of_nonneg_left (hj ρ.1 (by nlinarith [sq_nonneg ρ.2])) g1
  have h7 := mul_le_mul_of_nonneg_left (hj ρ.2 (by nlinarith [sq_nonneg ρ.1])) g2
  have h8 : s * Real.cosh (ε / 2) = Real.cos (δ * a.1) * Real.cosh (ε / 2) +
      Real.cos (δ * a.2) * Real.cosh (ε / 2) := by rw [hs]; ring
  linarith

private lemma green_cos_cosh {X R : ℝ} {x ρ t : ℝ} (hX : X = x ^ 2) (hR : R = ρ ^ 2)
    (hx0 : 0 ≤ x) (hX1 : X ≤ 1) (hR1 : R ≤ 1) (hxt : x ≤ |t|) (ht : |t| ≤ Real.pi / 2)
    (hc : 0 ≤ Real.cos t) : Real.cos t * Real.cosh ρ ≤ 1 + (R - X) / 2 + X ^ 2 + R ^ 2 := by
  have hpi := Real.pi_pos
  have hX0 : 0 ≤ X := hX ▸ sq_nonneg _
  have hR0 : 0 ≤ R := hR ▸ sq_nonneg _
  have hx1 : x ≤ 1 := by nlinarith
  have h1 : Real.cos t ≤ 1 - X / 2 + X ^ 2 / 16 := by
    have g1 : Real.cos |t| ≤ Real.cos x :=
      Real.cos_le_cos_of_nonneg_of_le_pi hx0 (by linarith) hxt
    rw [Real.cos_abs] at g1
    have g2 := (abs_le.1 (Real.cos_bound (by rwa [abs_of_nonneg hx0]))).2
    have g3 : |x| ^ 4 = X ^ 2 := by rw [hX, abs_of_nonneg hx0]; ring
    rw [g3, ← hX] at g2
    nlinarith [sq_nonneg X]
  have h2 : Real.cosh ρ ≤ 1 + R / 2 + R ^ 2 / 4 := by
    have g1 := Real.cosh_le_exp_half_sq ρ
    rw [← hR] at g1
    have g2 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := R / 2)
      (by rw [abs_of_nonneg (by positivity)]; linarith))).2
    nlinarith
  have h3 := mul_le_mul h1 h2 (Real.cosh_pos ρ).le (hc.trans h1)
  refine h3.trans ?_
  have k1 : 0 ≤ X * R := mul_nonneg hX0 hR0
  have k2 : X ^ 2 * R ≤ X ^ 2 := mul_le_of_le_one_right (sq_nonneg _) hR1
  have k3 : X ^ 2 * R ^ 2 ≤ X ^ 2 :=
    mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hR0 hR1)
  have k4 : 0 ≤ X * R ^ 2 := by positivity
  nlinarith [sq_nonneg X, sq_nonneg R]

private lemma green_sq_add {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y ≤ z) :
    x ^ 2 + y ^ 2 ≤ z ^ 2 := by
  have h1 := pow_le_pow_left₀ (add_nonneg hx hy) h 2
  have h2 := mul_nonneg hx hy
  linarith [add_sq x y]

private lemma green_ratio {v D : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hD : 0 ≤ D) :
    D * (1 + v) ^ 2 ≤ 4 * D ∧ D * (1 + v / 4) ^ 2 ≤ 4 * D ∧
      D * (1 + v / 4) ^ 2 - D * (1 + v) ^ 2 ≤ -(3 / 2 * (D * v)) := by
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [mul_nonneg hD (show 0 ≤ 4 - (1 + v) ^ 2 by nlinarith)]
  · nlinarith [mul_nonneg hD (show 0 ≤ 4 - (1 + v / 4) ^ 2 by nlinarith)]
  · nlinarith [mul_nonneg hD (sq_nonneg v)]

/-- Above the unit circle the symbol stays positive at a rate larger than the one of the weight. -/
private lemma green_margin {u δ : ℝ} {a : ℝ × ℝ} (hu : 1 ≤ u) (hδ : 0 < δ) (hδ1 : 128 * u * δ ≤ 1)
    (ha : 1 + 1 / u ≤ lenR a) (h₁ : δ * |a.1| ≤ Real.pi / 2) (h₂ : δ * |a.2| ≤ Real.pi / 2)
    (ρ : ℝ × ℝ) (hρ : ρ.1 ^ 2 + ρ.2 ^ 2 ≤ (δ * (1 + 1 / (4 * u))) ^ 2) :
    Real.cos (δ * a.1) * Real.cosh ρ.1 + Real.cos (δ * a.2) * Real.cosh ρ.2 ≤
      2 - δ ^ 2 / (2 * u) := by
  have hu0 : 0 < u := by linarith
  obtain ⟨v, hv⟩ : ∃ v, v = 1 / u := ⟨_, rfl⟩
  have hv0 : 0 < v := by rw [hv]; positivity
  have hv1 : v ≤ 1 := by rw [hv, div_le_one hu0]; exact hu
  have hv4 : 1 / (4 * u) = v / 4 := by rw [hv]; field_simp
  have hv2 : δ ^ 2 / (2 * u) = δ ^ 2 * v / 2 := by rw [hv]; field_simp
  have hδv : 128 * δ ≤ v := by
    rw [hv, le_div_iff₀ hu0]
    linarith
  rw [hv4] at hρ
  rw [hv2]
  rw [← hv] at ha
  have hα0 : 0 < lenR a := by linarith
  have hα2 : lenR a ^ 2 = a.1 ^ 2 + a.2 ^ 2 := Real.sq_sqrt (by positivity)
  obtain ⟨s, hs⟩ : ∃ s, s = (1 + v) / lenR a := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hs1 : s ≤ 1 := by rw [hs, div_le_one hα0]; exact ha
  have hsα : s ^ 2 * (a.1 ^ 2 + a.2 ^ 2) = (1 + v) ^ 2 := by
    rw [← hα2, hs]
    field_simp
  obtain ⟨X₁, hX₁⟩ : ∃ X, X = (δ * s * |a.1|) ^ 2 := ⟨_, rfl⟩
  obtain ⟨X₂, hX₂⟩ : ∃ X, X = (δ * s * |a.2|) ^ 2 := ⟨_, rfl⟩
  obtain ⟨R₁, hR₁⟩ : ∃ X, X = ρ.1 ^ 2 := ⟨_, rfl⟩
  obtain ⟨R₂, hR₂⟩ : ∃ X, X = ρ.2 ^ 2 := ⟨_, rfl⟩
  have hX : X₁ + X₂ = δ ^ 2 * (1 + v) ^ 2 := by
    rw [hX₁, hX₂, mul_pow, mul_pow _ |a.2|, sq_abs, sq_abs, ← hsα]
    ring
  rw [← hR₁, ← hR₂] at hρ
  have hX₁0 : 0 ≤ X₁ := hX₁ ▸ sq_nonneg _
  have hX₂0 : 0 ≤ X₂ := hX₂ ▸ sq_nonneg _
  have hR₁0 : 0 ≤ R₁ := hR₁ ▸ sq_nonneg _
  have hR₂0 : 0 ≤ R₂ := hR₂ ▸ sq_nonneg _
  have hδ128 : δ ≤ 1 / 128 := by linarith
  have hδ2 : δ ^ 2 ≤ δ / 128 := by nlinarith
  obtain ⟨r1, r2, r3⟩ := green_ratio hv0.le hv1 (sq_nonneg δ)
  rw [mul_pow] at hρ
  have hXs : X₁ + X₂ ≤ 4 * δ ^ 2 := by
    rw [hX]
    exact r1
  have hRs : R₁ + R₂ ≤ 4 * δ ^ 2 := hρ.trans r2
  have h41 : 4 * δ ^ 2 ≤ 1 := by linarith
  have hj : ∀ t : ℝ, δ * |t| ≤ Real.pi / 2 →
      0 ≤ Real.cos (δ * t) ∧ |δ * t| ≤ Real.pi / 2 ∧ δ * s * |t| ≤ |δ * t| := by
    intro t ht
    have h : |δ * t| = δ * |t| := by rw [abs_mul, abs_of_pos hδ]
    have h' := abs_le.1 (h.trans_le ht)
    refine ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith, h'.2⟩, h.trans_le ht, ?_⟩
    rw [h, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg t) hs1) hδ.le
  obtain ⟨p1, p2, p3⟩ := hj a.1 h₁
  obtain ⟨q1, q2, q3⟩ := hj a.2 h₂
  have g1 := green_cos_cosh hX₁ hR₁ (by positivity) (by linarith) (by linarith) p3 p2 p1
  have g2 := green_cos_cosh hX₂ hR₂ (by positivity) (by linarith) (by linarith) q3 q2 q1
  have k1 : X₁ ^ 2 + X₂ ^ 2 ≤ (4 * δ ^ 2) ^ 2 := green_sq_add hX₁0 hX₂0 hXs
  have k2 : R₁ ^ 2 + R₂ ^ 2 ≤ (4 * δ ^ 2) ^ 2 := green_sq_add hR₁0 hR₂0 hRs
  have k3 : (4 * δ ^ 2) ^ 2 ≤ δ ^ 2 * v / 512 := by
    have e : (4 * δ ^ 2) ^ 2 = δ ^ 2 * (16 * δ ^ 2) := by ring
    rw [e, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg δ)
    linarith
  have k4 : (R₁ + R₂) - (X₁ + X₂) ≤ -(3 / 2 * (δ ^ 2 * v)) := by
    rw [hX]
    linarith
  have k5 := mul_nonneg (sq_nonneg δ) hv0.le
  linarith

/-! ### The Green function in the reciprocal weight -/

private lemma green_l2_nonneg (δ : ℝ) (s : ℤ) (f : Plane → ℂ) : 0 ≤ l2Sq δ s f :=
  mul_nonneg (sq_nonneg _) (tsum_nonneg fun _ => sq_nonneg _)

private lemma green_l2_le_h1 (δ : ℝ) (s : ℤ) (α : ℝ) (f : Plane → ℂ) :
    l2Sq δ s f ≤ h1Sq δ s α f := by
  unfold h1Sq
  have h1 := mul_nonneg (sq_nonneg α) (green_l2_nonneg δ s f)
  have h2 : (0 : ℝ) ≤ ∑' n, ∑ j, ‖(wgt δ (n + fwd j) ^ s : ℝ) * f (n + fwd j) -
      (wgt δ n ^ s : ℝ) * f n‖ ^ 2 :=
    tsum_nonneg fun n => Finset.sum_nonneg fun j _ => sq_nonneg _
  linarith

private lemma green_h1_nonneg (δ : ℝ) (s : ℤ) (α : ℝ) (f : Plane → ℂ) : 0 ≤ h1Sq δ s α f :=
  (green_l2_nonneg δ s f).trans (green_l2_le_h1 δ s α f)

private lemma green_summable {α E : Type*} [NormedAddCommGroup E] {F : α → E}
    (hF : F.support.Finite) : Summable F :=
  summable_of_hasFiniteSupport hF

private lemma green_cs (s : ℤ) (δ : ℝ) (g f : Plane → ℂ) (hg : g.support.Finite)
    (hf : f.support.Finite) :
    ‖∑' n, star (g n) * f n‖ ≤ Real.sqrt (∑' n, (wgt δ n ^ s * ‖g n‖) ^ 2) *
      Real.sqrt (∑' n, (wgt δ n ^ (-s) * ‖f n‖) ^ 2) := by
  classical
  obtain ⟨T, hT⟩ : ∃ T, T = hg.toFinset ∪ hf.toFinset := ⟨_, rfl⟩
  have h1 : ∀ n ∉ T, g n = 0 ∧ f n = 0 := by
    intro n hn
    simp only [hT, Finset.mem_union, Set.Finite.mem_toFinset, Function.mem_support, not_or,
      not_not] at hn
    exact hn
  rw [tsum_eq_sum (s := T) fun n hn => by simp [h1 n hn],
    tsum_eq_sum (s := T) fun n hn => by simp [h1 n hn],
    tsum_eq_sum (s := T) fun n hn => by simp [h1 n hn]]
  refine (norm_sum_le _ _).trans (le_trans (le_of_eq ?_) (Real.sum_mul_le_sqrt_mul_sqrt T _ _))
  refine Finset.sum_congr rfl fun n _ => ?_
  have hw := green_wgt_pos δ n
  rw [norm_mul, norm_star, _root_.zpow_neg]
  field_simp

private lemma green_dual_finite (δ α : ℝ) (s : ℤ) (g : Plane → ℂ) (hg : g.support.Finite) :
    DualLe δ s α g (Real.sqrt (l2Sq δ s g)) := by
  refine ⟨Real.sqrt_nonneg _, fun f hf => ?_⟩
  have h := green_cs s δ g f hg hf
  calc ‖(δ : ℂ) ^ 2 * ∑' n, star (g n) * f n‖ = δ ^ 2 * ‖∑' n, star (g n) * f n‖ := by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    _ ≤ δ ^ 2 * (Real.sqrt (∑' n, (wgt δ n ^ s * ‖g n‖) ^ 2) *
          Real.sqrt (∑' n, (wgt δ n ^ (-s) * ‖f n‖) ^ 2)) := by gcongr
    _ = Real.sqrt (l2Sq δ s g) * Real.sqrt (l2Sq δ (-s) f) := by
        unfold l2Sq
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
          ← sq_abs δ]
        ring
    _ ≤ Real.sqrt (l2Sq δ s g) * Real.sqrt (h1Sq δ (-s) α f) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (green_l2_le_h1 _ _ _ _))
          (Real.sqrt_nonneg _)

private lemma green_dual_add {δ α t₁ t₂ : ℝ} {s : ℤ} {g₁ g₂ : Plane → ℂ}
    (h₁ : DualLe δ s α g₁ t₁) (h₂ : DualLe δ s α g₂ t₂) :
    DualLe δ s α (fun n => g₁ n + g₂ n) (t₁ + t₂) := by
  refine ⟨add_nonneg h₁.1 h₂.1, fun f hf => ?_⟩
  have s1 : ∀ g : Plane → ℂ, Summable fun n => star (g n) * f n := fun g =>
    green_summable (hf.subset fun n hn h => hn (by simp [h]))
  have e : ∑' n, star (g₁ n + g₂ n) * f n =
      (∑' n, star (g₁ n) * f n) + ∑' n, star (g₂ n) * f n := by
    rw [← (s1 g₁).tsum_add (s1 g₂)]
    exact tsum_congr fun n => by rw [star_add, add_mul]
  rw [e, mul_add, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h₁.2 f hf) (h₂.2 f hf))

private lemma green_blkB_finite (δ : ℝ) (a : ℝ × ℝ) {f : Plane → ℂ} (hf : f.support.Finite) :
    (blkB δ a f).support.Finite := by
  have hs : ∀ e : Plane, (fun n => f (n + e)).support.Finite := fun e =>
    hf.preimage (add_left_injective e).injOn
  have hm : ∀ e : Plane, (fun n => f (n - e)).support.Finite := fun e =>
    hf.preimage sub_left_injective.injOn
  refine ((((hf.union (hs (1, 0))).union (hm (1, 0))).union (hs (0, 1))).union
    (hm (0, 1))).subset fun n hn => ?_
  by_contra h
  simp only [Set.mem_union, not_or, Function.mem_support, not_not] at h
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := h
  exact hn (by simp only [blkB, h0, h1, h2, h3, h4, mul_zero, sub_zero, add_zero])

/-- The point source in the dual norm of the reciprocal weight. -/
private lemma green_source : ∃ C : ℝ, 0 < C ∧ ∀ δ α : ℝ, 0 < δ → δ ≤ 1 →
    DualLe δ (-1) α (fun n => if n = 0 then ((1 / δ ^ 2 : ℝ) : ℂ) else 0)
      (C * Real.sqrt (1 + Real.log (1 / δ))) := by
  obtain ⟨C, hC, h⟩ := point_le
  refine ⟨C * Real.exp 1, by positivity, fun δ α hδ hδ1 => ⟨by positivity, fun f hf => ?_⟩⟩
  rw [neg_neg]
  obtain ⟨F, hF⟩ : ∃ F : Plane → ℂ, F = fun n => ((wgt δ n ^ (1 : ℤ) : ℝ) : ℂ) * f n := ⟨_, rfl⟩
  have hFf : F.support.Finite := hf.subset fun n hn h0 => hn (by rw [hF]; simp [h0])
  have h1 := h δ hδ hδ1 F hFf 0
  have hn : ∀ n, wgt δ n ^ (1 : ℤ) * ‖f n‖ = ‖F n‖ := fun n => by
    rw [hF]
    dsimp only
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zpow_nonneg (green_wgt_pos δ n).le _)]
  have h2 : h1Sq δ 0 0 F ≤ h1Sq δ 1 α f := by
    have e1 : l2Sq δ 0 F = l2Sq δ 1 f := by
      simp only [l2Sq, hn, zpow_zero, one_mul]
    have e2 : h1Sq δ 0 0 F = l2Sq δ 1 f + ∑' n, ∑ j,
        ‖(wgt δ (n + fwd j) ^ (1 : ℤ) : ℝ) * f (n + fwd j) -
          (wgt δ n ^ (1 : ℤ) : ℝ) * f n‖ ^ 2 := by
      unfold h1Sq
      rw [e1, hF]
      simp only [zpow_zero, Complex.ofReal_one, one_mul]
      ring
    rw [e2]
    unfold h1Sq
    have := mul_nonneg (sq_nonneg α) (green_l2_nonneg δ 1 f)
    linarith
  have hw0 : wgt δ 0 = Real.exp (-1) := by simp [wgt, lenZ]
  have h3 : ‖f 0‖ = Real.exp 1 * ‖F 0‖ := by
    rw [← hn, hw0, zpow_one, ← mul_assoc, ← Real.exp_add]
    simp
  have h4 : (δ : ℂ) ^ 2 * ∑' n : Plane,
      star (if n = 0 then ((1 / δ ^ 2 : ℝ) : ℂ) else 0) * f n = f 0 := by
    have e : ∀ n : Plane, star (if n = 0 then ((1 / δ ^ 2 : ℝ) : ℂ) else 0) * f n =
        if n = 0 then ((1 / δ ^ 2 : ℝ) : ℂ) * f 0 else 0 := by
      intro n
      split_ifs with h
      · rw [h, Complex.star_def, Complex.conj_ofReal]
      · rw [star_zero, zero_mul]
    have hδ' : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
    rw [tsum_congr e, tsum_ite_eq]
    push_cast
    field_simp
  rw [h4, h3]
  calc Real.exp 1 * ‖F 0‖ ≤ Real.exp 1 *
        (C * Real.sqrt (1 + Real.log (1 / δ)) * Real.sqrt (h1Sq δ 1 α f)) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt h2) (by positivity))) (Real.exp_pos _).le
    _ = _ := by ring

/-- Truncation of a function to a finite set. -/
private lemma green_trunc_finite (g : Plane → ℂ) (S : Finset Plane) :
    (fun n => if n ∈ S then g n else 0).support.Finite :=
  S.finite_toSet.subset fun n hn => by
    by_contra h
    exact hn (ite_eq_right h)

private lemma green_trunc_eventually (g : Plane → ℂ) (n : Plane) :
    ∀ᶠ S : Finset Plane in Filter.atTop, (if n ∈ S then g n else 0) = g n := by
  filter_upwards [Filter.eventually_ge_atTop ({n} : Finset Plane)] with S hS
  exact ite_eq_left (hS (Finset.mem_singleton_self n))

private lemma green_trunc_norm (g : Plane → ℂ) (S : Finset Plane) (n : Plane) :
    ‖(if n ∈ S then g n else 0)‖ ≤ ‖g n‖ := by
  split_ifs
  · exact le_rfl
  · rw [norm_zero]; exact norm_nonneg _

private lemma green_trunc_h1 (δ : ℝ) (s : ℤ) (α : ℝ) {g : Plane → ℂ}
    (hg : Summable fun n => (wgt δ n ^ s * ‖g n‖) ^ 2) :
    Filter.Tendsto (fun S : Finset Plane => h1Sq δ s α fun n => if n ∈ S then g n else 0)
      Filter.atTop (nhds (h1Sq δ s α g)) := by
  have hw : ∀ n, 0 ≤ wgt δ n ^ s := fun n => zpow_nonneg (green_wgt_pos δ n).le _
  have hle : ∀ (S : Finset Plane) n,
      ‖((wgt δ n ^ s : ℝ) : ℂ) * (if n ∈ S then g n else 0)‖ ≤ wgt δ n ^ s * ‖g n‖ := by
    intro S n
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw n)]
    exact mul_le_mul_of_nonneg_left (green_trunc_norm g S n) (hw n)
  unfold h1Sq l2Sq
  refine Filter.Tendsto.add (Filter.Tendsto.const_mul _ (Filter.Tendsto.const_mul _ ?_)) ?_
  · refine tendsto_tsum_of_dominated_convergence hg (fun n => ?_)
      (Filter.Eventually.of_forall fun S n => ?_)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [green_trunc_eventually g n] with S hS
      rw [hS]
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (mul_nonneg (hw n) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (green_trunc_norm g S n) (hw n)) 2
  · have hb : Summable fun n : Plane => ∑ j : Fin 2,
        (2 * (wgt δ (n + fwd j) ^ s * ‖g (n + fwd j)‖) ^ 2 +
          2 * (wgt δ n ^ s * ‖g n‖) ^ 2) :=
      summable_sum fun j _ => ((((Equiv.addRight (fwd j)).summable_iff
        (f := fun n => (wgt δ n ^ s * ‖g n‖) ^ 2)).2 hg).mul_left 2).add (hg.mul_left 2)
    refine tendsto_tsum_of_dominated_convergence hb (fun n => ?_)
      (Filter.Eventually.of_forall fun S n => ?_)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [green_trunc_eventually g n, green_trunc_eventually g (n + fwd 0),
        green_trunc_eventually g (n + fwd 1)] with S h1 h2 h3
      rw [Fin.sum_univ_two, Fin.sum_univ_two, h1, h2, h3]
    · rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      refine Finset.sum_le_sum fun j _ => ?_
      have h1 := (norm_sub_le _ _).trans (add_le_add (hle S (n + fwd j)) (hle S n))
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      refine h2.trans ?_
      nlinarith [sq_nonneg (wgt δ (n + fwd j) ^ s * ‖g (n + fwd j)‖ - wgt δ n ^ s * ‖g n‖)]

private lemma green_blkB_norm (δ : ℝ) (a : ℝ × ℝ) (f : Plane → ℂ) (n : Plane) :
    ‖blkB δ a f n‖ ≤ 1 / δ ^ 2 * (4 * ‖f n‖ + ‖f (n + (1, 0))‖ + ‖f (n - (1, 0))‖ +
      ‖f (n + (0, 1))‖ + ‖f (n - (0, 1))‖) := by
  have hc : ∀ (t : ℝ) (z : ℂ), ‖(Real.cos t : ℂ) * z‖ ≤ ‖z‖ := fun t z => by
    rw [norm_mul, Complex.norm_real]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one t)
  have e : blkB δ a f n = ((1 / δ ^ 2 : ℝ) : ℂ) * (4 * f n -
      (Real.cos (δ * a.1) : ℂ) * f (n + (1, 0)) - (Real.cos (δ * a.1) : ℂ) * f (n - (1, 0)) -
      (Real.cos (δ * a.2) : ℂ) * f (n + (0, 1)) - (Real.cos (δ * a.2) : ℂ) * f (n - (0, 1))) := by
    unfold blkB
    push_cast
    ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h4 : ‖4 * f n‖ = 4 * ‖f n‖ := by rw [norm_mul]; norm_num
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h4.le
    (hc _ _))) (hc _ _))) (hc _ _))) (hc _ _))

private lemma green_shift_exp {r : ℝ} (hr : 0 ≤ r) {n m : Plane} (h : lenZ (n - m) ≤ 1) :
    Real.exp (-(r * lenZ m)) ≤ Real.exp r * Real.exp (-(r * lenZ n)) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 := green_lenZ_add (n - m) m
  rw [sub_add_cancel] at h1
  nlinarith

private lemma green_wgt_neg_one (δ : ℝ) (n : Plane) : wgt δ n ^ (-1 : ℤ) = (wgt δ n)⁻¹ :=
  zpow_neg_one _

/-- The products with the reciprocal weight of a function which decays faster than the weight. -/
private lemma green_wgt_decay {δ r K : ℝ} (hδ : 0 < δ) (hr : δ < r) {F : Plane → ℝ}
    (hF0 : ∀ n, 0 ≤ F n) (hF : ∀ n, F n ≤ K * Real.exp (-(r * lenZ n))) :
    Summable (fun n => ((wgt δ n)⁻¹ * F n) ^ 2) := by
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_left ((hF0 0).trans (hF 0)) (Real.exp_pos _)
  refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_)
    ((green_summable_exp (show 0 < 2 * (r - δ) by linarith)).mul_left ((Real.exp 1 * K) ^ 2))
  have h1 := mul_le_mul (green_wgt_le hδ n).2 (hF n) (hF0 n) (Real.exp_pos _).le
  have h2 := pow_le_pow_left₀ (mul_nonneg (inv_nonneg.2 (green_wgt_pos δ n).le) (hF0 n)) h1 2
  refine h2.trans (le_of_eq ?_)
  have e : Real.exp (-(2 * (r - δ) * lenZ n)) =
      (Real.exp (δ * lenZ n) * Real.exp (-(r * lenZ n))) ^ 2 := by
    rw [← Real.exp_add, ← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [e, Real.exp_add]
  ring

/-- Cauchy–Schwarz between the two weights. -/
private lemma green_mul_summable {δ : ℝ} {G : Plane → ℝ} (hG0 : ∀ n, 0 ≤ G n)
    (hG : Summable fun n => ((wgt δ n)⁻¹ * G n) ^ 2) {g : Plane → ℂ}
    (hg : Summable fun n => (wgt δ n * ‖g n‖) ^ 2) : Summable fun n => G n * ‖g n‖ := by
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (hG0 n) (norm_nonneg _)) (fun n => ?_)
    (hG.add hg)
  have hw := (green_wgt_pos δ n).ne'
  have e : G n * ‖g n‖ = ((wgt δ n)⁻¹ * G n) * (wgt δ n * ‖g n‖) := by field_simp
  rw [e]
  nlinarith [sq_nonneg ((wgt δ n)⁻¹ * G n - wgt δ n * ‖g n‖),
    sq_nonneg ((wgt δ n)⁻¹ * G n), sq_nonneg (wgt δ n * ‖g n‖)]

set_option maxHeartbeats 400000 in
-- the three claims share the truncations of the Green function
/-- `Γ_q` in the first norm with the reciprocal weight, and its pairing with a function of finite
weighted norm, §28.1 [sub:signal-1]. -/
theorem greenQ_weighted : ∃ C : ℝ, 0 < C ∧ ∀ (u δ : ℝ) (a : ℝ × ℝ), 1 ≤ u → 0 < δ → δ ≤ 1 →
    C * u * δ ≤ 1 → 1 + 1 / u ≤ lenR a → δ * |a.1| ≤ Real.pi / 2 → δ * |a.2| ≤ Real.pi / 2 →
    Summable (fun n => ((wgt δ n)⁻¹ * |greenQ δ a n|) ^ 2) ∧
    Real.sqrt (h1Sq δ (-1) (lenR a) fun n => (greenQ δ a n : ℂ)) ≤
      C * u * Real.sqrt (1 + Real.log (1 / δ)) ∧
    ∀ (g : Plane → ℂ) (t : ℝ), Summable (fun n => (wgt δ n * ‖g n‖) ^ 2) →
      DualLe δ 1 (lenR a) g t →
      ‖(δ : ℂ) ^ 2 * ∑' n, (greenQ δ a n : ℂ) * g n‖ ≤
        C * u * Real.sqrt (1 + Real.log (1 / δ)) * t := by
  obtain ⟨Cu, hCu, hup⟩ := upper_le
  obtain ⟨Cs, hCs, hsrc⟩ := green_source
  refine ⟨Cu * Cs + Cu + 128, by positivity, fun u δ a hu hδ hδ1 hC ha h₁ h₂ => ?_⟩
  have hu0 : 0 < u := by linarith
  have huδ : 0 < u * δ := mul_pos hu0 hδ
  have hCsu : 0 < Cu * Cs := mul_pos hCu hCs
  have hC1 : Cu * u * δ ≤ 1 := by nlinarith
  have hC2 : 128 * u * δ ≤ 1 := by nlinarith
  have hα0 : 0 < lenR a := by
    have : 0 < 1 / u := by positivity
    linarith
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp [lenR] at hα0
  obtain ⟨r, hr⟩ : ∃ r, r = δ * (1 + 1 / (4 * u)) := ⟨_, rfl⟩
  have hrδ : δ < r := by
    rw [hr]
    have : 0 < δ * (1 / (4 * u)) := by positivity
    linarith
  have hr0 : 0 < r := hδ.trans hrδ
  have hdec := green_decay hδ ha0 h₁ h₂ (r := r) (k := δ ^ 2 / (2 * u)) (by positivity)
    fun ρ hρ => green_margin hu hδ hC2 ha h₁ h₂ ρ (by rw [← hr]; exact hρ)
  obtain ⟨K, hK⟩ : ∃ K, K = (2 * (δ ^ 2 / (2 * u)))⁻¹ := ⟨_, rfl⟩
  rw [← hK] at hdec
  have hK0 : 0 < K := by rw [hK]; positivity
  have hG0 := green_nonneg hδ ha0 h₁ h₂
  have hS1 := green_wgt_decay hδ hrδ hG0 hdec
  obtain ⟨G, hG⟩ : ∃ G : Plane → ℂ, G = fun n => (greenQ δ a n : ℂ) := ⟨_, rfl⟩
  have hGn : ∀ n, ‖G n‖ = greenQ δ a n := fun n => by
    rw [hG, Complex.norm_real, Real.norm_of_nonneg (hG0 n)]
  have hGs : Summable fun n => (wgt δ n ^ (-1 : ℤ) * ‖G n‖) ^ 2 := by
    simp only [hGn, green_wgt_neg_one]
    exact hS1
  obtain ⟨T, hT⟩ : ∃ T : Finset Plane → Plane → ℂ, T = fun S n => if n ∈ S then G n else 0 :=
    ⟨_, rfl⟩
  have hTf : ∀ S, (T S).support.Finite := fun S => by rw [hT]; exact green_trunc_finite G S
  have hTe : ∀ n, ∀ᶠ S in Filter.atTop, T S n = G n := fun n => by
    rw [hT]; exact green_trunc_eventually G n
  have hTn : ∀ S n, ‖T S n‖ ≤ K * Real.exp (-(r * lenZ n)) := fun S n => by
    rw [hT]
    exact ((green_trunc_norm G S n).trans_eq (hGn n)).trans (hdec n)
  have hlim : Filter.Tendsto (fun S => Real.sqrt (h1Sq δ (-1) (lenR a) (T S))) Filter.atTop
      (nhds (Real.sqrt (h1Sq δ (-1) (lenR a) G))) := by
    rw [hT]
    exact (green_trunc_h1 δ (-1) (lenR a) hGs).sqrt
  obtain ⟨src, hsr⟩ : ∃ src : Plane → ℂ,
      src = fun n => if n = 0 then ((1 / δ ^ 2 : ℝ) : ℂ) else 0 := ⟨_, rfl⟩
  have hsrf : src.support.Finite := (Set.finite_singleton (0 : Plane)).subset fun n hn => by
    by_contra h
    exact hn (by rw [hsr]; exact ite_eq_right h)
  -- the defect of the truncations
  obtain ⟨R, hR⟩ : ∃ R : Finset Plane → Plane → ℂ, R = fun S n => blkB δ a (T S) n - src n :=
    ⟨_, rfl⟩
  have hRf : ∀ S, (R S).support.Finite := fun S => by
    rw [hR]
    exact ((green_blkB_finite δ a (hTf S)).union hsrf).subset (Function.support_sub _ _)
  have hRe : ∀ n, ∀ᶠ S in Filter.atTop, R S n = 0 := by
    intro n
    filter_upwards [hTe n, hTe (n + (1, 0)), hTe (n - (1, 0)), hTe (n + (0, 1)),
      hTe (n - (0, 1))] with S g0 g1 g2 g3 g4
    have g5 : blkB δ a (T S) n = blkB δ a G n := by simp only [blkB, g0, g1, g2, g3, g4]
    rw [hR]
    dsimp only
    rw [g5, hG, (greenQ_solves hδ ha0 h₁ h₂ n).2, hsr, sub_self]
  have hlen : ∀ n : Plane, lenZ (n - (n + (1, 0))) ≤ 1 ∧ lenZ (n - (n - (1, 0))) ≤ 1 ∧
      lenZ (n - (n + (0, 1))) ≤ 1 ∧ lenZ (n - (n - (0, 1))) ≤ 1 := fun n => by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [lenZ]
  have hRb : ∀ S n, ‖R S n‖ ≤
      1 / δ ^ 2 * (4 * K + 4 * (K * Real.exp r) + 1) * Real.exp (-(r * lenZ n)) := by
    intro S n
    have g : ∀ m : Plane, lenZ (n - m) ≤ 1 →
        ‖T S m‖ ≤ K * Real.exp r * Real.exp (-(r * lenZ n)) := fun m hm => by
      refine (hTn S m).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (green_shift_exp hr0.le hm) hK0.le
    have g1 := g _ (hlen n).1
    have g2 := g _ (hlen n).2.1
    have g3 := g _ (hlen n).2.2.1
    have g4 := g _ (hlen n).2.2.2
    have g5 : ‖src n‖ ≤ 1 / δ ^ 2 * Real.exp (-(r * lenZ n)) := by
      rw [hsr]
      dsimp only
      split_ifs with h
      · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), h]
        simp [lenZ]
      · rw [norm_zero]; positivity
    have g6 := green_blkB_norm δ a (T S) n
    rw [hR]
    refine (norm_sub_le _ _).trans ((add_le_add (g6.trans (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hTn S n)
      (by norm_num)) g1) g2) g3) g4) (by positivity))) g5).trans (le_of_eq ?_))
    ring
  have hRlim : Filter.Tendsto (fun S => Real.sqrt (l2Sq δ (-1) (R S))) Filter.atTop (nhds 0) := by
    have hb := green_wgt_decay hδ hrδ (F := fun n =>
      1 / δ ^ 2 * (4 * K + 4 * (K * Real.exp r) + 1) * Real.exp (-(r * lenZ n)))
      (fun n => by positivity) (fun n => le_rfl)
    have h1 : Filter.Tendsto (fun S => ∑' n, (wgt δ n ^ (-1 : ℤ) * ‖R S n‖) ^ 2) Filter.atTop
        (nhds (∑' _ : Plane, (0 : ℝ))) := by
      refine tendsto_tsum_of_dominated_convergence hb (fun n => ?_)
        (Filter.Eventually.of_forall fun S n => ?_)
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [hRe n] with S hS
        rw [hS, norm_zero, mul_zero]
        norm_num
      · rw [Real.norm_of_nonneg (sq_nonneg _), green_wgt_neg_one]
        have hw := inv_nonneg.2 (green_wgt_pos δ n).le
        exact pow_le_pow_left₀ (mul_nonneg hw (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (hRb S n) hw) 2
    have h2 := (h1.const_mul (δ ^ 2)).sqrt
    rw [tsum_zero, mul_zero, Real.sqrt_zero] at h2
    exact h2
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = Real.sqrt (1 + Real.log (1 / δ)) := ⟨_, rfl⟩
  have hs := hsrc δ (lenR a) hδ hδ1
  rw [← hsr, ← hΛ] at hs
  have hΛ0 : 0 ≤ Λ := hΛ ▸ Real.sqrt_nonneg _
  have hstep : ∀ S, Real.sqrt (h1Sq δ (-1) (lenR a) (T S)) ≤
      Cu * u * (Cs * Λ + Real.sqrt (l2Sq δ (-1) (R S))) := by
    intro S
    have hd := green_dual_add hs (green_dual_finite δ (lenR a) (-1) _ (hRf S))
    have e : (fun n => src n + R S n) = blkB δ a (T S) := by
      funext n
      rw [hR]
      dsimp only
      ring
    rw [e] at hd
    exact hup u δ _ a (-1) hu hδ hC1 ha h₁ h₂ (Or.inr rfl) (T S) (hTf S) hd
  have hmain : Real.sqrt (h1Sq δ (-1) (lenR a) G) ≤ (Cu * Cs + Cu + 128) * u * Λ := by
    have h1 := le_of_tendsto_of_tendsto' hlim ((hRlim.const_add (Cs * Λ)).const_mul (Cu * u))
      hstep
    rw [add_zero] at h1
    refine h1.trans ?_
    have h2 : 0 ≤ (Cu + 128) * (u * Λ) := by positivity
    linarith
  rw [← hΛ]
  refine ⟨?_, ?_, fun g t hg hd => ?_⟩
  · simp only [abs_of_nonneg (hG0 _)]
    exact hS1
  · rw [← hG]
    exact hmain
  · have hsum := green_mul_summable hG0 hS1 hg
    have h1 : Filter.Tendsto (fun S => ‖(δ : ℂ) ^ 2 * ∑' n, star (g n) * T S n‖) Filter.atTop
        (nhds ‖(δ : ℂ) ^ 2 * ∑' n, star (g n) * G n‖) := by
      refine (Filter.Tendsto.const_mul _ ?_).norm
      refine tendsto_tsum_of_dominated_convergence hsum (fun n => ?_)
        (Filter.Eventually.of_forall fun S n => ?_)
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [hTe n] with S hS
        rw [hS]
      · rw [norm_mul, norm_star, mul_comm, ← hGn]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [hT]
        exact green_trunc_norm G S n
    have h2 := le_of_tendsto_of_tendsto' h1 (hlim.const_mul t) fun S => hd.2 (T S) (hTf S)
    have e : ‖(δ : ℂ) ^ 2 * ∑' n, (greenQ δ a n : ℂ) * g n‖ =
        ‖(δ : ℂ) ^ 2 * ∑' n, star (g n) * G n‖ := by
      have e1 : ∑' n, star (g n) * G n = star (∑' n, (greenQ δ a n : ℂ) * g n) := by
        rw [tsum_star]
        refine tsum_congr fun n => ?_
        rw [hG, star_mul', Complex.star_def, Complex.conj_ofReal, mul_comm]
      rw [e1, norm_mul, norm_mul, norm_star]
    rw [e]
    refine h2.trans ((mul_le_mul_of_nonneg_left hmain hd.1).trans (le_of_eq ?_))
    ring

/-! ### The normalized powers -/

/-- The linear form `n₁ ± i n₂` of the order `l`. -/
private lemma green_hpow (δ : ℝ) (l : ℤ) (n : Plane) :
    hpow l (latPt δ n) =
        ((δ : ℂ) * (n.1 + dirSign l * n.2)) ^ l.natAbs / (powNorm l.natAbs : ℂ) ∧
      ‖(n.1 : ℂ) + dirSign l * n.2‖ = lenZ n := by
  have e : (if 0 ≤ l then latPt δ n else star (latPt δ n)) =
      (δ : ℂ) * (n.1 + dirSign l * n.2) := by
    unfold dirSign latPt
    split_ifs <;> apply Complex.ext <;> simp
  refine ⟨by rw [hpow, e], ?_⟩
  rw [green_lenZ_eq]
  unfold dirSign
  split_ifs
  · congr 1
    apply Complex.ext <;> simp
  · rw [← Complex.norm_conj]
    congr 1
    apply Complex.ext <;> simp

private lemma green_powNorm_pos (j : ℕ) : 0 < powNorm j := by
  unfold powNorm
  positivity

private lemma green_norm_hpow {δ : ℝ} (hδ : 0 < δ) (l : ℤ) (n : Plane) :
    ‖hpow l (latPt δ n)‖ = (δ * lenZ n) ^ l.natAbs / powNorm l.natAbs := by
  obtain ⟨h1, h2⟩ := green_hpow δ l n
  rw [h1, norm_div, norm_pow, norm_mul, h2, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hδ.le, Real.norm_of_nonneg (green_powNorm_pos _).le]

private lemma green_exp_norm (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma green_hasSum_exp (w : ℂ) :
    HasSum (fun j : ℕ => w ^ j / (j.factorial : ℂ)) (Complex.exp w) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp w

/-- The identity (28.3) [eq:P21]. -/
theorem readT_hpow {δ : ℝ} (hδ : 0 < δ) {a : ℝ × ℝ} (ha : a ≠ 0) (h₁ : δ * |a.1| ≤ Real.pi / 2)
    (h₂ : δ * |a.2| ≤ Real.pi / 2) (p : ℝ × ℝ) (l : ℤ) :
    Summable (fun n : Plane => greenQ δ a n * ‖hpow l (latPt δ n)‖) ∧
      readT δ a p (hpow l) = symRead δ a p l := by
  obtain ⟨g1, g2, g3⟩ := green_cos hδ ha h₁ h₂
  have hG0 := green_nonneg hδ ha h₁ h₂
  obtain ⟨r, k, hr, hk, H⟩ := green_rate hδ ha h₁ h₂
  have hdec := green_decay hδ ha h₁ h₂ hk H
  obtain ⟨K, hK⟩ : ∃ K, K = (2 * k)⁻¹ := ⟨_, rfl⟩
  rw [← hK] at hdec
  have hK0 : 0 < K := by rw [hK]; positivity
  constructor
  · obtain ⟨K', hK', hpw⟩ := green_pow_le l.natAbs (show 0 < r / (2 * δ) by positivity)
    have hd := green_powNorm_pos l.natAbs
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (hG0 n) (norm_nonneg _)) (fun n => ?_)
      ((green_summable_exp (half_pos hr)).mul_left (K * (K' / powNorm l.natAbs)))
    rw [green_norm_hpow hδ]
    have hL := green_lenZ_nonneg n
    have h3 := div_le_div_of_nonneg_right (hpw (δ * lenZ n) (by positivity)) hd.le
    refine (mul_le_mul (hdec n) h3 (by positivity) (by positivity)).trans (le_of_eq ?_)
    have e1 : r / (2 * δ) * (δ * lenZ n) = r / 2 * lenZ n := by field_simp
    have e2 : Real.exp (-(r / 2 * lenZ n)) =
        Real.exp (-(r * lenZ n)) * Real.exp (r / 2 * lenZ n) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [e1, e2]
    ring
  obtain ⟨s, hs⟩ : ∃ s, s = dirSign l := ⟨_, rfl⟩
  have hs1 : ‖s‖ = 1 := by rw [hs]; unfold dirSign; split_ifs <;> simp
  obtain ⟨z, hz⟩ : ∃ z : Plane → ℂ, z = fun n => (n.1 : ℂ) + s * n.2 := ⟨_, rfl⟩
  have hzn : ∀ n, ‖z n‖ = lenZ n := fun n => by rw [hz, hs]; exact (green_hpow δ l n).2
  obtain ⟨c, hc⟩ : ∃ c : Plane → ℂ, c = fun n => (δ : ℂ) ^ 2 * ((greenQ δ a n : ℂ) *
      Complex.exp (Complex.I * ((δ * (p.1 * n.1 + p.2 * n.2) : ℝ) : ℂ))) := ⟨_, rfl⟩
  have hcn : ∀ n, ‖c n‖ ≤ δ ^ 2 * K * Real.exp (-(r * lenZ n)) := fun n => by
    rw [hc]
    dsimp only
    rw [norm_mul, norm_mul, green_exp_norm, mul_one, norm_pow, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg hδ.le, Real.norm_of_nonneg (hG0 n), mul_assoc]
    exact mul_le_mul_of_nonneg_left (hdec n) (sq_nonneg δ)
  obtain ⟨F, hF⟩ : ∃ F : ℂ → ℂ, F = fun t => (symD δ a (p.1 + t, p.2 + s * t))⁻¹ := ⟨_, rfl⟩
  -- the generating function at a small complex argument
  have hgen : ∀ t : ℂ, δ * ‖t‖ ≤ r / 2 →
      HasSum (fun n => c n * Complex.exp (Complex.I * δ * z n * t)) (F t) := by
    intro t ht
    have hre : ∀ w : ℂ, (Complex.I * δ * w).re = -(δ * w.im) := fun w => by
      simp [Complex.mul_re, Complex.mul_im]
    have ht0 : 0 ≤ δ * ‖t‖ := by positivity
    have him : ∀ w : ℂ, ‖w‖ ≤ ‖t‖ → (-(δ * w.im)) ^ 2 ≤ (r / 2) ^ 2 := fun w hw => by
      rw [neg_sq, ← sq_abs, abs_mul, abs_of_pos hδ]
      exact pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left
        ((Complex.abs_im_le_norm w).trans hw) hδ.le).trans ht) 2
    have b1 : (Complex.I * δ * (p.1 + t)).re = -(δ * t.im) := by rw [hre]; simp
    have b2 : (Complex.I * δ * (p.2 + s * t)).re = -(δ * (s * t).im) := by rw [hre]; simp
    have hsum : (Complex.I * δ * (p.1 + t)).re ^ 2 + (Complex.I * δ * (p.2 + s * t)).re ^ 2 ≤
        r ^ 2 := by
      rw [b1, b2]
      have k1 := him t le_rfl
      have k2 := him (s * t) (by rw [norm_mul, hs1, one_mul])
      nlinarith [sq_nonneg r]
    have h := (green_gen g1 g2 g3 (Complex.I * δ * (p.1 + t), Complex.I * δ * (p.2 + s * t))
      (lt_of_le_of_lt (H ((Complex.I * δ * (p.1 + t)).re, (Complex.I * δ * (p.2 + s * t)).re)
        hsum) (by linarith))).mul_left ((δ : ℂ) ^ 2)
    convert h using 1
    · funext n
      rw [hc, hz]
      dsimp only
      rw [mul_assoc, mul_assoc, ← Complex.exp_add]
      congr 3
      push_cast
      ring
    · rw [hF]
      dsimp only
      have hcosh : ∀ w : ℂ, Complex.cosh (Complex.I * δ * w) = Complex.cos (δ * w) := fun w => by
        rw [← Complex.cosh_mul_I]
        congr 1
        ring
      have hδ' : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
      have e : symD δ a (p.1 + t, p.2 + s * t) = ((δ : ℂ) ^ 2)⁻¹ *
          (4 - 2 * ((Real.cos (δ * a.1) : ℂ) * Complex.cos (δ * (p.1 + t)) +
            (Real.cos (δ * a.2) : ℂ) * Complex.cos (δ * (p.2 + s * t)))) := by
        unfold symD
        dsimp only
        push_cast
        ring
      rw [e, mul_inv, inv_inv, hcosh, hcosh]
  -- the expansion in powers of `t`
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℂ,
      b = fun j => ∑' n, c n * ((Complex.I * δ * z n) ^ j / (j.factorial : ℂ)) := ⟨_, rfl⟩
  have hdbl : ∀ t : ℂ, δ * ‖t‖ ≤ r / 2 → Summable fun q : Plane × ℕ =>
      c q.1 * ((Complex.I * δ * z q.1 * t) ^ q.2 / (q.2.factorial : ℂ)) := by
    intro t ht
    have hq : ∀ n, HasSum (fun j : ℕ =>
        ‖c n * ((Complex.I * δ * z n * t) ^ j / (j.factorial : ℂ))‖)
        (‖c n‖ * Real.exp (δ * lenZ n * ‖t‖)) := by
      intro n
      have h := (NormedSpace.expSeries_div_hasSum_exp (δ * lenZ n * ‖t‖)).mul_left ‖c n‖
      rw [← Real.exp_eq_exp_ℝ] at h
      refine h.congr_fun fun j => ?_
      rw [norm_mul, norm_div, norm_pow, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
        hzn, Complex.norm_real, Real.norm_of_nonneg hδ.le, Complex.norm_natCast]
    refine Summable.of_norm ((summable_prod_of_nonneg fun q => norm_nonneg _).2
      ⟨fun n => (hq n).summable, ?_⟩)
    simp only [(hq _).tsum_eq]
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      ((green_summable_exp (half_pos hr)).mul_left (δ ^ 2 * K))
    refine (mul_le_mul_of_nonneg_right (hcn n) (Real.exp_pos _).le).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have hL := green_lenZ_nonneg n
    nlinarith
  have hexpand : ∀ t : ℂ, δ * ‖t‖ ≤ r / 2 → HasSum (fun j => t ^ j • b j) (F t) := by
    intro t ht
    have hsq := hdbl t ht
    have e1 : ∑' q : Plane × ℕ, c q.1 * ((Complex.I * δ * z q.1 * t) ^ q.2 /
        (q.2.factorial : ℂ)) = F t := by
      have h := hsq.hasSum.prod_fiberwise (g := fun n =>
        c n * Complex.exp (Complex.I * δ * z n * t)) fun n =>
          (green_hasSum_exp _).mul_left (c n)
      exact h.unique (hgen t ht)
    have h2 := hsq.hasSum
    rw [e1] at h2
    refine ((Equiv.prodComm ℕ Plane).hasSum_iff.2 h2).prod_fiberwise fun j => ?_
    have hj : Summable fun n => c n * ((Complex.I * δ * z n * t) ^ j / (j.factorial : ℂ)) :=
      ((Equiv.prodComm ℕ Plane).summable_iff.2 hsq).prod_factor j
    have e2 : t ^ j • b j =
        ∑' n, c n * ((Complex.I * δ * z n * t) ^ j / (j.factorial : ℂ)) := by
      rw [hb, smul_eq_mul, ← tsum_mul_left]
      refine tsum_congr fun n => ?_
      rw [mul_pow _ t]
      ring
    rw [e2]
    exact hj.hasSum
  have hser : HasFPowerSeriesAt F (FormalMultilinearSeries.ofScalars ℂ b) 0 := by
    rw [hasFPowerSeriesAt_iff]
    have hnhds : ∀ᶠ t : ℂ in nhds 0, δ * ‖t‖ < r / 2 := by
      have hcont : Filter.Tendsto (fun t : ℂ => δ * ‖t‖) (nhds 0) (nhds (δ * ‖(0 : ℂ)‖)) :=
        (continuous_const.mul continuous_norm).tendsto 0
      rw [norm_zero, mul_zero] at hcont
      exact hcont.eventually (gt_mem_nhds (half_pos hr))
    filter_upwards [hnhds] with t ht
    simp only [FormalMultilinearSeries.coeff_ofScalars, zero_add]
    exact hexpand t ht.le
  have hcoef : b l.natAbs = iteratedDeriv l.natAbs F 0 / (l.natAbs.factorial : ℂ) := by
    have h := hser.eq_formalMultilinearSeries hser.analyticAt.hasFPowerSeriesAt
    have h' := congrArg (fun q : FormalMultilinearSeries ℂ ℂ ℂ => q.coeff l.natAbs) h
    simpa only [FormalMultilinearSeries.coeff_ofScalars] using h'
  have hfac : (l.natAbs.factorial : ℂ) ≠ 0 := by exact_mod_cast l.natAbs.factorial_ne_zero
  have hread : readT δ a p (hpow l) =
      (-Complex.I) ^ l.natAbs / (powNorm l.natAbs : ℂ) * (b l.natAbs * l.natAbs.factorial) := by
    rw [hb]
    dsimp only
    rw [← tsum_mul_right, ← tsum_mul_left, readT, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    have hI : (-Complex.I) ^ l.natAbs * Complex.I ^ l.natAbs = 1 := by
      rw [← mul_pow]
      simp
    rw [(green_hpow δ l n).1, hc, hz, hs]
    dsimp only
    have e : (Complex.I * δ * ((n.1 : ℂ) + dirSign l * n.2)) ^ l.natAbs =
        Complex.I ^ l.natAbs * ((δ : ℂ) * (n.1 + dirSign l * n.2)) ^ l.natAbs := by
      rw [← mul_pow]
      congr 1
      ring
    have e3 : ∀ x y : ℂ, x * (y / (l.natAbs.factorial : ℂ)) * (l.natAbs.factorial : ℂ) =
        x * y := fun x y => by rw [mul_assoc, div_mul_cancel₀ _ hfac]
    rw [e, e3]
    linear_combination (-(δ : ℂ) ^ 2 * (greenQ δ a n : ℂ) *
      Complex.exp (Complex.I * ((δ * (p.1 * n.1 + p.2 * n.2) : ℝ) : ℂ)) *
      (((δ : ℂ) * (n.1 + dirSign l * n.2)) ^ l.natAbs / (powNorm l.natAbs : ℂ))) * hI
  rw [hread, hcoef, div_mul_cancel₀ _ hfac, symRead, hF, hs]

/-! ### Functions of finite weighted norm -/

private lemma green_w_bound {δ K : ℝ} {f g : Plane → ℂ}
    (hf : Summable fun n => (wgt δ n * ‖f n‖) ^ 2) (h : ∀ n, ‖g n‖ ≤ K * ‖f n‖) :
    Summable fun n => (wgt δ n * ‖g n‖) ^ 2 := by
  refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_) (hf.mul_left (K ^ 2))
  have hw := (green_wgt_pos δ n).le
  have h1 := pow_le_pow_left₀ (mul_nonneg hw (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (h n) hw) 2
  refine h1.trans (le_of_eq ?_)
  ring

private lemma green_w_add {δ : ℝ} {f g : Plane → ℂ}
    (hf : Summable fun n => (wgt δ n * ‖f n‖) ^ 2)
    (hg : Summable fun n => (wgt δ n * ‖g n‖) ^ 2) :
    Summable fun n => (wgt δ n * ‖f n + g n‖) ^ 2 := by
  refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_)
    ((hf.mul_left 2).add (hg.mul_left 2))
  have hw := (green_wgt_pos δ n).le
  have h1 := pow_le_pow_left₀ (mul_nonneg hw (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (norm_add_le (f n) (g n)) hw) 2
  refine h1.trans ?_
  nlinarith [sq_nonneg (wgt δ n * ‖f n‖ - wgt δ n * ‖g n‖)]

private lemma green_w_sum {δ : ℝ} {ι : Type*} (T : Finset ι) {f : ι → Plane → ℂ}
    (hf : ∀ i, Summable fun n => (wgt δ n * ‖f i n‖) ^ 2) :
    Summable fun n => (wgt δ n * ‖∑ i ∈ T, f i n‖) ^ 2 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert i T hi ih =>
    simp only [Finset.sum_insert hi]
    exact green_w_add (hf i) ih

private lemma green_w_finite (δ : ℝ) {f : Plane → ℂ} (hf : f.support.Finite) :
    Summable fun n => (wgt δ n * ‖f n‖) ^ 2 :=
  green_summable (hf.subset fun n hn h => hn (by simp [h]))

private lemma green_wgt_neg (δ : ℝ) (n : Plane) : wgt δ (-n) = wgt δ n := by simp [wgt, lenZ]

private lemma green_w_neg {δ : ℝ} {f : Plane → ℂ}
    (hf : Summable fun n => (wgt δ n * ‖f n‖) ^ 2) :
    Summable fun n => (wgt δ n * ‖f (-n)‖) ^ 2 := by
  refine ((Equiv.neg Plane).summable_iff.2 hf).congr fun n => ?_
  simp only [Function.comp_apply, Equiv.neg_apply, green_wgt_neg]

private lemma green_w_hpow {δ : ℝ} (hδ : 0 < δ) (l : ℤ) :
    Summable fun n => (wgt δ n * ‖hpow l (latPt δ n)‖) ^ 2 := by
  obtain ⟨K, hK, h⟩ := green_pow_le l.natAbs (show (0 : ℝ) < 1 / 2 by norm_num)
  have hd := green_powNorm_pos l.natAbs
  refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_)
    ((green_summable_exp hδ).mul_left ((K / powNorm l.natAbs) ^ 2))
  rw [green_norm_hpow hδ]
  have hL := green_lenZ_nonneg n
  have h1 := div_le_div_of_nonneg_right (h (δ * lenZ n) (by positivity)) hd.le
  have h2 := pow_le_pow_left₀ (mul_nonneg (green_wgt_pos δ n).le (by positivity))
    (mul_le_mul (green_wgt_le hδ n).1 h1 (by positivity) (Real.exp_pos _).le) 2
  refine h2.trans (le_of_eq ?_)
  have e : Real.exp (-(δ * lenZ n)) =
      (Real.exp (-(δ * lenZ n)) * Real.exp (1 / 2 * (δ * lenZ n))) ^ 2 := by
    rw [← Real.exp_add, ← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  conv_rhs => rw [e]
  ring

private lemma green_w_harm {δ : ℝ} (hδ : 0 < δ) (J : ℕ) (c : ℤ → ℂ) :
    Summable fun n => (wgt δ n * ‖harmPoly J c (latPt δ n)‖) ^ 2 := by
  unfold harmPoly
  exact green_w_sum _ fun l => green_w_bound (K := ‖c l‖) (green_w_hpow hδ l)
    fun n => (norm_mul _ _).le

/-- A polynomial with even orders only is even. -/
private lemma green_harm_even (δ : ℝ) (J : ℕ) {c : ℤ → ℂ} (hc : ∀ l, Odd l → c l = 0)
    (n : Plane) : harmPoly J c (latPt δ (-n)) = harmPoly J c (latPt δ n) := by
  unfold harmPoly
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : Odd l
  · rw [hc l hl, zero_mul, zero_mul]
  · have he : Even l.natAbs := Int.natAbs_even.2 (Int.not_odd_iff_even.1 hl)
    rw [(green_hpow δ l (-n)).1, (green_hpow δ l n).1]
    congr 2
    rw [← he.neg_pow]
    congr 1
    simp only [Prod.fst_neg, Prod.snd_neg]
    push_cast
    ring

/-! ### Characters -/

section Characters

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
private lemma green_halfPhase_exp (κ : Site N) (n : Plane) :
    halfPhase κ n = Complex.exp
      (((Real.pi * (((lift κ).1 * n.1 + (lift κ).2 * n.2 : ℤ) : ℝ) / N : ℝ) : ℂ) *
        Complex.I) := by
  unfold halfPhase
  congr 1
  push_cast
  ring

omit [NeZero N] in
private lemma green_halfPhase_unit (κ : Site N) (n : Plane) :
    ‖halfPhase κ n‖ = 1 ∧ halfPhase κ n * star (halfPhase κ n) = 1 := by
  have h : ‖halfPhase κ n‖ = 1 := by
    rw [green_halfPhase_exp, Complex.norm_exp_ofReal_mul_I]
  refine ⟨h, ?_⟩
  rw [Complex.star_def, Complex.mul_conj', h]
  simp

omit [NeZero N] in
private lemma green_halfPhase_neg (κ : Site N) (n : Plane) :
    halfPhase κ (-n) = star (halfPhase κ n) := by
  rw [green_halfPhase_exp, green_halfPhase_exp, Complex.star_def, ← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  simp only [Prod.fst_neg, Prod.snd_neg]
  push_cast
  ring

private lemma green_phase_toSite (κ : Site N) (e : Plane) :
    phase N κ (toSite e) = halfPhase κ e * halfPhase κ e := by
  have h1 : κ.1 * ((e.1 : ℤ) : ZMod N) = (((lift κ).1 * e.1 : ℤ) : ZMod N) := by
    simp [lift, ZMod.coe_valMinAbs]
  have h2 : κ.2 * ((e.2 : ℤ) : ZMod N) = (((lift κ).2 * e.2 : ℤ) : ZMod N) := by
    simp [lift, ZMod.coe_valMinAbs]
  simp only [phase, toSite]
  rw [h1, h2, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe, halfPhase, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma green_star_phase (κ x : Site N) : star (phase N κ x) = phase N κ (-x) := by
  simp only [phase, star_mul', Complex.star_def, Prod.fst_neg, Prod.snd_neg, mul_neg,
    AddChar.map_neg_eq_conj]

private lemma green_phase_add (κ x y : Site N) :
    phase N κ (x + y) = phase N κ x * phase N κ y := by
  simp only [phase, Prod.fst_add, Prod.snd_add, mul_add, AddChar.map_add_eq_mul]
  ring

private lemma green_star_phase_sub (κ μ x : Site N) :
    star (phase N (κ - μ) x) = star (phase N κ x) * phase N μ x := by
  have h : ∀ a b : ZMod N, (ZMod.stdAddChar (-(a - b)) : ℂ) =
      ZMod.stdAddChar (-a) * ZMod.stdAddChar b := fun a b => by
    rw [← AddChar.map_add_eq_mul, neg_sub, sub_eq_neg_add]
  rw [green_star_phase, green_star_phase]
  simp only [phase, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg, mul_neg, sub_mul, h]
  ring

private lemma green_norm_phase (κ x : Site N) : ‖phase N κ x‖ = 1 := by
  have h : (toSite (lift x) : Site N) = x := by simp [toSite, lift, ZMod.coe_valMinAbs]
  rw [← h, green_phase_toSite, norm_mul, (green_halfPhase_unit κ _).1, one_mul]

omit [NeZero N] in
private lemma green_toSite_lift_sub (κ μ : Site N) :
    (toSite (lift κ - lift μ) : Site N) = κ - μ := by
  simp [toSite, lift, ZMod.coe_valMinAbs, Prod.ext_iff]

private lemma green_mesh {δ : ℝ} (hδ : 0 < δ) (κ : Site N) :
    δ * (scaledFreq δ κ).1 = Real.pi * (lift κ).1 / N ∧
      δ * (scaledFreq δ κ).2 = Real.pi * (lift κ).2 / N := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  constructor <;> simp only [scaledFreq] <;> field_simp

/-- The characters in `𝒯_q` at the momenta of (28.2) [eq:P20] are products of half phases. -/
private lemma green_read_phase {δ : ℝ} (hδ : 0 < δ) (κ μ : Site N) (n : Plane) :
    Complex.exp (Complex.I * ((δ * ((scaledFreq δ κ - scaledFreq δ μ).1 * n.1 +
        (scaledFreq δ κ - scaledFreq δ μ).2 * n.2) : ℝ) : ℂ)) =
      halfPhase κ n * star (halfPhase μ n) ∧
    Complex.exp (Complex.I * ((δ * ((-scaledFreq δ κ).1 * n.1 +
        (-scaledFreq δ κ).2 * n.2) : ℝ) : ℂ)) = star (halfPhase κ n) := by
  obtain ⟨k1, k2⟩ := green_mesh hδ κ
  obtain ⟨m1, m2⟩ := green_mesh hδ μ
  constructor
  · rw [← green_halfPhase_neg, green_halfPhase_exp, green_halfPhase_exp, ← Complex.exp_add]
    congr 1
    have e : δ * ((scaledFreq δ κ - scaledFreq δ μ).1 * n.1 +
        (scaledFreq δ κ - scaledFreq δ μ).2 * n.2) =
        (Real.pi * (lift κ).1 / N - Real.pi * (lift μ).1 / N) * n.1 +
          (Real.pi * (lift κ).2 / N - Real.pi * (lift μ).2 / N) * n.2 := by
      rw [← k1, ← k2, ← m1, ← m2]
      simp only [Prod.fst_sub, Prod.snd_sub]
      ring
    rw [e]
    simp only [Prod.fst_neg, Prod.snd_neg]
    push_cast
    ring
  · rw [← green_halfPhase_neg, green_halfPhase_exp]
    congr 1
    have e : δ * ((-scaledFreq δ κ).1 * n.1 + (-scaledFreq δ κ).2 * n.2) =
        -(Real.pi * (lift κ).1 / N * n.1 + Real.pi * (lift κ).2 / N * n.2) := by
      rw [← k1, ← k2]
      simp only [Prod.fst_neg, Prod.snd_neg]
      ring
    rw [e]
    simp only [Prod.fst_neg, Prod.snd_neg]
    push_cast
    ring

/-! ### Blocks -/

private lemma green_block_add (F G : Site N → Plane → ℂ) (κ : Site N) (n : Plane) :
    block (fun x m => F x m + G x m) κ n = block F κ n + block G κ n := by
  simp only [block, mul_add, Finset.sum_add_distrib]

private lemma green_block_sub (F G : Site N → Plane → ℂ) (κ : Site N) (n : Plane) :
    block (fun x m => F x m - G x m) κ n = block F κ n - block G κ n := by
  simp only [block, mul_sub, Finset.sum_sub_distrib]

private lemma green_block_const (a : ℂ) (F : Site N → Plane → ℂ) (κ : Site N) (n : Plane) :
    block (fun x m => a * F x m) κ n = a * block F κ n := by
  simp only [block, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

private lemma green_w_block {δ : ℝ} {F : Site N → Plane → ℂ}
    (hF : ∀ x, Summable fun n => (wgt δ n * ‖F x n‖) ^ 2) (κ : Site N) :
    Summable fun n => (wgt δ n * ‖block F κ n‖) ^ 2 := by
  unfold block
  refine green_w_bound (K := ‖((N : ℂ) ^ 2)⁻¹‖) (green_w_sum Finset.univ
    (f := fun x n => star (phase N κ x) * halfPhase κ n * F x n) fun x =>
      green_w_bound (K := 1) (hF x) fun n => ?_) fun n => (norm_mul _ _).le
  rw [norm_mul, norm_mul, norm_star, green_norm_phase, (green_halfPhase_unit κ n).1]
  simp

/-- The function of a pair with given blocks. -/
private lemma green_synth (φ : Site N → Plane → ℂ) :
    ∃ f : Site N → Plane → ℂ,
      (∀ x n, f x n = ∑ μ : Site N, phase N μ x * star (halfPhase μ n) * φ μ n) ∧
      ∀ κ, block f κ = φ κ := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  refine ⟨fun x n => ∑ μ : Site N, phase N μ x * star (halfPhase μ n) * φ μ n,
    fun _ _ => rfl, fun κ => funext fun n => ?_⟩
  have h1 : ∀ μ : Site N, ∑ x, star (phase N κ x) * halfPhase κ n *
      (phase N μ x * star (halfPhase μ n) * φ μ n) =
      if μ = κ then (N : ℂ) ^ 2 * φ μ n else 0 := by
    intro μ
    have h2 : ∑ x, star (phase N κ x) * halfPhase κ n *
          (phase N μ x * star (halfPhase μ n) * φ μ n) =
        halfPhase κ n * star (halfPhase μ n) * φ μ n * star (∑ x, phase N (κ - μ) x) := by
      rw [star_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [green_star_phase_sub]
      ring
    rw [h2, phase_sum]
    by_cases h : μ = κ
    · subst h
      rw [sub_self, ite_eq_left rfl, ite_eq_left rfl, (green_halfPhase_unit μ n).2, one_mul,
        star_pow, star_natCast, mul_comm]
    · have h' : κ - μ ≠ 0 := sub_ne_zero.2 (Ne.symm h)
      rw [ite_eq_right h', ite_eq_right h, star_zero, mul_zero]
  unfold block
  have h3 : ∑ x, star (phase N κ x) * halfPhase κ n *
      (∑ μ : Site N, phase N μ x * star (halfPhase μ n) * φ μ n) = (N : ℂ) ^ 2 * φ κ n := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun μ _ => h1 μ, Finset.sum_ite_eq']
    exact ite_eq_left (Finset.mem_univ _)
  rw [h3, inv_mul_cancel_left₀ (pow_ne_zero 2 hN0)]

/-- The blocks of the two noise terms for a function with blocks `φ`, §28.1 [sub:signal-1]. -/
private lemma green_block_noise (X : Site N → ℝ) (φ P : Site N → Plane → ℂ)
    (hP : ∀ x n, P x n = ∑ μ : Site N, phase N μ x * star (halfPhase μ n) * φ μ n)
    (κ : Site N) (n : Plane) :
    block (fun x n => ((N * X x : ℝ) : ℂ) * P x n) κ n = ∑ μ : Site N,
        dft X (lift κ - lift μ) * (halfPhase κ n * star (halfPhase μ n) * φ μ n) ∧
      block (fun x n => ((N * X (x - toSite n) : ℝ) : ℂ) * P x n) κ n = ∑ μ : Site N,
        dft X (lift κ - lift μ) * (star (halfPhase κ n) * halfPhase μ n * φ μ n) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hd : ∀ μ : Site N, dft X (lift κ - lift μ) =
      (N : ℂ)⁻¹ * ∑ x, (X x : ℂ) * (star (phase N κ x) * phase N μ x) := fun μ => by
    unfold dft
    rw [green_toSite_lift_sub]
    simp only [green_star_phase_sub]
  have hNN : ((N : ℂ) ^ 2)⁻¹ * N = (N : ℂ)⁻¹ := by field_simp
  constructor
  · unfold block
    simp only [hP, hd, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun x _ => ?_
    rw [← hNN]
    push_cast
    ring
  · unfold block
    have hsh : ∑ x, star (phase N κ x) * halfPhase κ n *
          (((N * X (x - toSite n) : ℝ) : ℂ) * P x n) =
        ∑ y, star (phase N κ (y + toSite n)) * halfPhase κ n *
          (((N * X y : ℝ) : ℂ) * P (y + toSite n) n) := by
      rw [← Equiv.sum_comp (Equiv.addRight (toSite n : Site N))]
      exact Finset.sum_congr rfl fun y _ => by
        simp only [Equiv.coe_addRight, add_sub_cancel_right]
    rw [hsh]
    simp only [hP, hd, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun x _ => ?_
    rw [← hNN, green_phase_add, green_phase_add, green_phase_toSite, green_phase_toSite,
      star_mul', star_mul']
    have u1 := (green_halfPhase_unit κ n).2
    have u2 := (green_halfPhase_unit μ n).2
    push_cast
    linear_combination (((N : ℂ) ^ 2)⁻¹ * N * X x * star (phase N κ x) * phase N μ x * φ μ n *
      star (halfPhase κ n) * halfPhase μ n) *
        (halfPhase μ n * star (halfPhase μ n) * u1 + u2)

/-- The blocks of the two sources, §28.1 [sub:signal-1]. -/
private lemma green_block_src (r : Plane → ℂ) (κ : Site N) (n : Plane) :
    (N : ℂ) ^ 2 * block (srcX (N := N) r) κ n = halfPhase κ n * r (-n) ∧
      (N : ℂ) ^ 2 * block (srcY (N := N) r) κ n = star (halfPhase κ n) * r n := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hp0 : phase N κ 0 = 1 := by simp [phase]
  unfold block srcX srcY
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [mul_inv_cancel_left₀ (pow_ne_zero 2 hN0), mul_inv_cancel_left₀ (pow_ne_zero 2 hN0), hp0,
    star_one, one_mul, green_phase_toSite, star_mul']
  refine ⟨rfl, ?_⟩
  linear_combination (star (halfPhase κ n) * r n) * (green_halfPhase_unit κ n).2

end Characters

/-! ### The exact part of the readings -/

/-- The readings of the two noise terms and of the two sources agree, because `Γ_q` and the
polynomials are even, §28.1 [sub:signal-1]. -/
private lemma green_read_main {N : ℕ} [NeZero N] {δ k e : ℝ} (hδ : 0 < δ) (he : e ≠ 0)
    {u B : ℝ} (J : ℕ) (X : Site N → ℝ) {c : Site N → ℤ → ℂ} (q : ℤ → ℂ) (hc : LowCoef u B c)
    {P : Site N → Plane → ℂ} (hP : ∀ x n, P x n = ∑ μ : Site N,
      phase N μ x * star (halfPhase μ n) * harmPoly J (c μ) (latPt δ n)) (κ : Site N)
    (ha : scaledFreq δ κ ≠ 0) (h₁ : δ * |(scaledFreq δ κ).1| ≤ Real.pi / 2)
    (h₂ : δ * |(scaledFreq δ κ).2| ≤ Real.pi / 2) :
    (δ : ℂ) ^ 2 * ∑' n, (greenQ δ (scaledFreq δ κ) n : ℂ) *
        block (fun x n => ((2 * k : ℝ) : ℂ) *
          ((e : ℂ) * (((N * X x : ℝ) : ℂ) * P x n + ((N * X (x - toSite n) : ℝ) : ℂ) * P x n) +
            (N : ℂ) ^ 2 * (srcX (fun n => harmPoly J q (latPt δ n)) x n +
              srcY (fun n => harmPoly J q (latPt δ n)) x n))) κ n =
      ((4 * e * k : ℝ) : ℂ) * rowRead δ u B J X c (fun l => q l / e) κ := by
  obtain ⟨a, hadef⟩ : ∃ a, a = scaledFreq δ κ := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : Plane → ℂ, G = fun n => (greenQ δ a n : ℂ) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Plane → ℂ, Q = fun n => harmPoly J q (latPt δ n) := ⟨_, rfl⟩
  have hGe : ∀ n, G (-n) = G n := fun n => by
    rw [hG]
    dsimp only
    rw [hadef, (greenQ_solves hδ ha h₁ h₂ n).1]
  have hGn : ∀ n, ‖G n‖ = greenQ δ a n := fun n => by
    rw [hG, Complex.norm_real, Real.norm_of_nonneg (by
      rw [hadef]; exact green_nonneg hδ ha h₁ h₂ n)]
  -- summability against one polynomial with a phase
  have hsum : ∀ (d : ℤ → ℂ) (θ : Plane → ℂ), (∀ n, ‖θ n‖ = 1) →
      Summable fun n => G n * (θ n * harmPoly J d (latPt δ n)) := by
    intro d θ hθ
    refine Summable.of_norm ?_
    have h : Summable fun n => ∑ l ∈ Finset.Icc (-(J : ℤ)) J,
        ‖d l‖ * (greenQ δ a n * ‖hpow l (latPt δ n)‖) :=
      summable_sum fun l _ => by
        rw [hadef]
        exact ((readT_hpow hδ ha h₁ h₂ 0 l).1).mul_left _
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) h
    rw [norm_mul, norm_mul, hθ, one_mul, hGn]
    have hg : 0 ≤ greenQ δ a n := by rw [← hGn]; exact norm_nonneg _
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hg).trans (le_of_eq ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [norm_mul]; ring
  have hflip : ∀ F : Plane → ℂ, ∑' n, G n * F (-n) = ∑' n, G n * F n := by
    intro F
    rw [← (Equiv.neg Plane).tsum_eq fun n => G n * F n]
    exact tsum_congr fun n => by simp only [Equiv.neg_apply, hGe]
  have hunit : ∀ μ : Site N, ∀ n : Plane, ‖halfPhase κ n * star (halfPhase μ n)‖ = 1 ∧
      ‖star (halfPhase κ n) * halfPhase μ n‖ = 1 ∧ ‖star (halfPhase κ n)‖ = 1 := fun μ n => by
    rw [norm_mul, norm_mul, norm_star, norm_star, (green_halfPhase_unit κ n).1,
      (green_halfPhase_unit μ n).1, one_mul]
    exact ⟨rfl, rfl, rfl⟩
  -- the readings at the momenta of the family and of the profile
  have hR1 : ∀ μ : Site N, (δ : ℂ) ^ 2 * ∑' n, G n * (halfPhase κ n * star (halfPhase μ n) *
      harmPoly J (c μ) (latPt δ n)) =
      readT δ a (a - scaledFreq δ μ) (harmPoly J (c μ)) := by
    intro μ
    rw [readT, hadef]
    congr 1
    refine tsum_congr fun n => ?_
    rw [(green_read_phase hδ κ μ n).1, hG, hadef]
    ring
  have hR2 : ∀ μ : Site N, (δ : ℂ) ^ 2 * ∑' n, G n * (star (halfPhase κ n) * halfPhase μ n *
      harmPoly J (c μ) (latPt δ n)) =
      readT δ a (a - scaledFreq δ μ) (harmPoly J (c μ)) := by
    intro μ
    rw [← hR1 μ, ← hflip]
    congr 1
    refine tsum_congr fun n => ?_
    rw [green_halfPhase_neg, green_halfPhase_neg, star_star, green_harm_even δ J (hc.2 μ)]
  have hR3 : (δ : ℂ) ^ 2 * ∑' n, G n * (star (halfPhase κ n) * Q n) =
      readT δ a (-a) (harmPoly J q) := by
    rw [readT, hadef]
    congr 1
    refine tsum_congr fun n => ?_
    rw [(green_read_phase hδ κ κ n).2, hG, hQ, hadef]
    ring
  have hR4 : (δ : ℂ) ^ 2 * ∑' n, G n * (halfPhase κ n * Q (-n)) =
      readT δ a (-a) (harmPoly J q) := by
    rw [← hR3, ← hflip]
    congr 1
    refine tsum_congr fun n => ?_
    rw [green_halfPhase_neg, neg_neg]
  -- the block of the polynomial part
  obtain ⟨Z, hZ⟩ : ∃ Z : Site N → ℂ, Z = fun μ => dft X (lift κ - lift μ) := ⟨_, rfl⟩
  have hblock : ∀ n, block (fun x n => ((2 * k : ℝ) : ℂ) *
      ((e : ℂ) * (((N * X x : ℝ) : ℂ) * P x n + ((N * X (x - toSite n) : ℝ) : ℂ) * P x n) +
        (N : ℂ) ^ 2 * (srcX Q x n + srcY Q x n))) κ n = ((2 * k : ℝ) : ℂ) *
      ((e : ℂ) * ((∑ μ, Z μ * (halfPhase κ n * star (halfPhase μ n) *
          harmPoly J (c μ) (latPt δ n))) + ∑ μ, Z μ * (star (halfPhase κ n) * halfPhase μ n *
          harmPoly J (c μ) (latPt δ n))) +
        (halfPhase κ n * Q (-n) + star (halfPhase κ n) * Q n)) := by
    intro n
    obtain ⟨n1, n2⟩ := green_block_noise X (fun μ n => harmPoly J (c μ) (latPt δ n)) P hP κ n
    obtain ⟨s1, s2⟩ := green_block_src (N := N) Q κ n
    rw [green_block_const, green_block_add, green_block_const, green_block_add,
      green_block_const, green_block_add, n1, n2, ← s1, ← s2, hZ]
    ring
  have hS1 := fun μ => (hsum (c μ) _ fun n => (hunit μ n).1).hasSum.mul_left (Z μ)
  have hS2 := fun μ => (hsum (c μ) _ fun n => (hunit μ n).2.1).hasSum.mul_left (Z μ)
  have hS3 := (hsum q _ fun n => (hunit κ n).2.2).hasSum
  have hS4 : HasSum (fun n => G n * (halfPhase κ n * Q (-n)))
      (∑' n, G n * (halfPhase κ n * Q (-n))) := by
    refine Summable.hasSum ?_
    have h := (Equiv.neg Plane).summable_iff.2 (hsum q _ fun n => (hunit κ n).2.2)
    refine h.congr fun n => ?_
    simp only [Function.comp_apply, Equiv.neg_apply, hGe, green_halfPhase_neg, star_star, hQ]
  have htot := (((((hasSum_sum (s := Finset.univ) fun μ _ => hS1 μ).add
    (hasSum_sum (s := Finset.univ) fun μ _ => hS2 μ)).mul_left (e : ℂ)).add
      (hS4.add hS3)).mul_left ((2 * k : ℝ) : ℂ)).mul_left ((δ : ℂ) ^ 2)
  have hzero : ∀ μ ∉ lowSet N u B,
      Z μ * readT δ a (a - scaledFreq δ μ) (harmPoly J (c μ)) = 0 := by
    intro μ hμ
    have h : ∀ z, harmPoly J (c μ) z = 0 := fun z =>
      Finset.sum_eq_zero fun l _ => by rw [hc.1 μ hμ l, zero_mul]
    simp only [readT, h, mul_zero, tsum_zero]
  have hscale : readT δ a (-a) (harmPoly J fun l => q l / e) =
      readT δ a (-a) (harmPoly J q) / e := by
    have h : ∀ z, harmPoly J (fun l => q l / e) z = harmPoly J q z / e := fun z => by
      unfold harmPoly
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun l _ => by ring
    simp only [readT, h, ← mul_div_assoc, tsum_div_const]
  have hrow : rowRead δ u B J X c (fun l => q l / e) κ =
      (∑ μ, Z μ * readT δ a (a - scaledFreq δ μ) (harmPoly J (c μ))) +
        readT δ a (-a) (harmPoly J q) / e := by
    unfold rowRead
    dsimp only
    rw [← hadef, hscale, ← Finset.sum_subset (Finset.subset_univ (lowSet N u B))
      fun μ _ hμ => hzero μ hμ, hZ]
  rw [hrow, ← tsum_mul_left, ← hQ]
  have h1 := htot.tsum_eq
  rw [show ∑' n, (δ : ℂ) ^ 2 * ((greenQ δ (scaledFreq δ κ) n : ℂ) *
      block (fun x n => ((2 * k : ℝ) : ℂ) *
        ((e : ℂ) * (((N * X x : ℝ) : ℂ) * P x n + ((N * X (x - toSite n) : ℝ) : ℂ) * P x n) +
          (N : ℂ) ^ 2 * (srcX Q x n + srcY Q x n))) κ n) = _ from
    (tsum_congr fun n => by
      rw [hblock n, ← hadef, hG]
      simp only [mul_add, Finset.mul_sum, hQ]
      congr 1
      · congr 1
        · exact Finset.sum_congr rfl fun μ _ => by ring
        · exact Finset.sum_congr rfl fun μ _ => by ring
      · congr 1 <;> ring).trans h1]
  have e1 : ∑ μ, Z μ * readT δ a (a - scaledFreq δ μ) (harmPoly J (c μ)) = (δ : ℂ) ^ 2 *
      ∑ μ, Z μ * ∑' n, G n * (halfPhase κ n * star (halfPhase μ n) *
        harmPoly J (c μ) (latPt δ n)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ _ => by rw [← hR1 μ]; ring
  have e2 : ∑ μ, Z μ * readT δ a (a - scaledFreq δ μ) (harmPoly J (c μ)) = (δ : ℂ) ^ 2 *
      ∑ μ, Z μ * ∑' n, G n * (star (halfPhase κ n) * halfPhase μ n *
        harmPoly J (c μ) (latPt δ n)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ _ => by rw [← hR2 μ]; ring
  have he' : (e : ℂ) ≠ 0 := by exact_mod_cast he
  have e5 : ((4 * e * k : ℝ) : ℂ) *
      ((∑ μ, Z μ * readT δ a (a - scaledFreq δ μ) (harmPoly J (c μ))) +
      readT δ a (-a) (harmPoly J q) / e) = 2 * k * (e * ((∑ μ, Z μ * readT δ a
        (a - scaledFreq δ μ) (harmPoly J (c μ))) + ∑ μ, Z μ * readT δ a
        (a - scaledFreq δ μ) (harmPoly J (c μ))) +
        (readT δ a (-a) (harmPoly J q) + readT δ a (-a) (harmPoly J q))) := by
    push_cast
    field_simp
    ring
  rw [e5]
  nth_rewrite 1 [e1]
  nth_rewrite 1 [e2]
  nth_rewrite 1 [← hR4]
  nth_rewrite 1 [← hR3]
  rw [hQ]
  push_cast
  ring

/-! ### Finite supports of the operators -/

private lemma green_ball {δ : ℝ} (hδ : 0 < δ) (R : ℝ) : {n : Plane | δ * lenZ n ≤ R}.Finite := by
  set k : ℤ := ⌊R / δ⌋
  refine ((Finset.Icc (-k) k ×ˢ Finset.Icc (-k) k).finite_toSet).subset fun n hn => ?_
  have h1 : lenZ n ≤ R / δ := by
    rw [le_div_iff₀ hδ, mul_comm]
    exact hn
  have h2 : ∀ j : ℤ, |(j : ℝ)| ≤ lenZ n → j ∈ Finset.Icc (-k) k := by
    intro j hj
    have h3 : |j| ≤ k := Int.le_floor.2 (by push_cast; exact hj.trans h1)
    exact Finset.mem_Icc.2 (abs_le.1 h3)
  exact Finset.mem_product.2 ⟨h2 _ (green_abs_le n).1, h2 _ (green_abs_le n).2⟩

/-- A function which vanishes wherever a function of a pair vanishes at all nearby differences has
finite support. -/
private lemma green_near_finite {N : ℕ} [NeZero N] {w : Site N → Plane → ℂ}
    (hw : ∀ x, (w x).support.Finite) (g : Plane → ℂ) (E : Finset Plane)
    (h : ∀ n, (∀ e ∈ E, ∀ y, w y (n + e) = 0) → g n = 0) : g.support.Finite := by
  have hT : (⋃ y, (w y).support).Finite := Set.finite_iUnion hw
  refine (E.finite_toSet.biUnion fun e _ => hT.image fun m => m - e).subset fun n hn => ?_
  by_contra h0
  refine hn (h n fun e he y => ?_)
  by_contra h1
  exact h0 (Set.mem_biUnion he ⟨n + e, Set.mem_iUnion.2 ⟨y, h1⟩, add_sub_cancel_right n e⟩)

/-- A finite set holding the differences reached by one operator. -/
private lemma green_nbr : ∃ E : Finset Plane,
    (0 : Plane) ∈ E ∧ ∀ i, unitStep i ∈ E ∧ -unitStep i ∈ E := by
  refine ⟨insert 0 (Finset.univ.image unitStep ∪ Finset.univ.image fun i => -unitStep i),
    Finset.mem_insert_self _ _, fun i => ⟨?_, ?_⟩⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun i => -unitStep i) (Finset.mem_univ i)))

section Operators

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
private lemma green_near_zero {w : Site N → Plane → ℂ} {n : Plane} {E : Finset Plane}
    (hE0 : (0 : Plane) ∈ E) (hE : ∀ i, unitStep i ∈ E ∧ -unitStep i ∈ E)
    (h : ∀ e ∈ E, ∀ y, w y (n + e) = 0) (x : Site N) (i : Fin 4) :
    w x n = 0 ∧ w (x + toSite (unitStep i)) (n + unitStep i) = 0 ∧ w x (n - unitStep i) = 0 := by
  have h0 := h 0 hE0 x
  have h1 := h _ (hE i).1 (x + toSite (unitStep i))
  have h2 := h _ (hE i).2 x
  rw [add_zero] at h0
  rw [← sub_eq_add_neg] at h2
  exact ⟨h0, h1, h2⟩

omit [NeZero N] in
private lemma green_step_zero {δ : ℝ} {w : Site N → Plane → ℂ} {n : Plane} {E : Finset Plane}
    (hE0 : (0 : Plane) ∈ E) (hE : ∀ i, unitStep i ∈ E ∧ -unitStep i ∈ E)
    (h : ∀ e ∈ E, ∀ y, w y (n + e) = 0) (x : Site N) (t : Option (Fin 4 × Bool)) :
    pairStep δ t w x n = 0 := by
  rcases t with - | ⟨i, b⟩
  · exact (green_near_zero hE0 hE h x 0).1
  · obtain ⟨h0, h1, h2⟩ := green_near_zero hE0 hE h x i
    cases b
    · simp only [pairStep, h0, h1, sub_zero, mul_zero]
    · simp only [pairStep, h0, h2, sub_zero, mul_zero]

private lemma green_op_finite (δ : ℝ) {w : Site N → Plane → ℂ}
    (hw : ∀ x, (w x).support.Finite) (x : Site N) :
    (opB δ w x).support.Finite ∧ (opC δ w x).support.Finite := by
  obtain ⟨E, hE0, hE⟩ := green_nbr
  constructor
  · refine green_near_finite hw _ E fun n h => ?_
    unfold opB
    rw [Finset.sum_eq_zero fun i _ => ?_, mul_zero]
    obtain ⟨h0, h1, h2⟩ := green_near_zero hE0 hE h x i
    rw [h0, h1, h2]
    ring
  · refine green_near_finite hw _ E fun n h => ?_
    unfold opC
    rw [Finset.sum_eq_zero fun i _ => ?_, mul_zero]
    obtain ⟨-, h1, h2⟩ := green_near_zero hE0 hE h x i
    rw [h1, h2]
    ring

private lemma green_pairComm_finite (δ : ℝ) (c : Option (Fin 4 × Bool) → Plane → ℂ)
    {w : Site N → Plane → ℂ} (hw : ∀ x, (w x).support.Finite) (x : Site N) :
    (pairComm δ c w x).support.Finite := by
  obtain ⟨E, hE0, hE⟩ := green_nbr
  refine green_near_finite hw _ E fun n h => ?_
  unfold pairComm
  exact Finset.sum_eq_zero fun t _ => by rw [green_step_zero hE0 hE h, mul_zero]

private lemma green_block_finite {w : Site N → Plane → ℂ} (hw : ∀ x, (w x).support.Finite)
    (κ : Site N) : (block w κ).support.Finite := by
  refine green_near_finite hw _ {0} fun n h => ?_
  unfold block
  rw [Finset.sum_eq_zero fun x _ => ?_, mul_zero]
  have h0 := h 0 (Finset.mem_singleton_self _) x
  rw [add_zero] at h0
  rw [h0, mul_zero]

end Operators

/-! ### Dual norms of functions of a pair -/

private lemma green_pair_finite {N : ℕ} [NeZero N] (δ : ℝ) (s : ℤ)
    (g : Site N → Plane → ℂ) (hg : ∀ x, (g x).support.Finite) :
    PairDualLe δ s g (Real.sqrt (pairL2Sq δ s g)) := by
  refine ⟨Real.sqrt_nonneg _, fun f hf => ?_⟩
  have h : ‖∑ x, ∑' n, star (g x n) * f x n‖ ≤
      Real.sqrt (∑ x, ∑' n, (wgt δ n ^ s * ‖g x n‖) ^ 2) *
        Real.sqrt (∑ x, ∑' n, (wgt δ n ^ (-s) * ‖f x n‖) ^ 2) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun x _ =>
      green_cs s δ (g x) (f x) (hg x) (hf x)).trans ?_)
    refine (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _).trans (le_of_eq ?_)
    congr 2 <;> exact Finset.sum_congr rfl fun x _ =>
      Real.sq_sqrt (tsum_nonneg fun n => by positivity)
  have h2 : pairL2Sq δ (-s) f ≤ pairH1Sq δ (-s) f := by
    unfold pairH1Sq
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ =>
      tsum_nonneg fun n => Finset.sum_nonneg fun j _ => by positivity))
  calc ‖((δ / N : ℝ) : ℂ) ^ 2 * ∑ x, ∑' n, star (g x n) * f x n‖
      = (δ / N) ^ 2 * ‖∑ x, ∑' n, star (g x n) * f x n‖ := by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    _ ≤ (δ / N) ^ 2 * (Real.sqrt (∑ x, ∑' n, (wgt δ n ^ s * ‖g x n‖) ^ 2) *
          Real.sqrt (∑ x, ∑' n, (wgt δ n ^ (-s) * ‖f x n‖) ^ 2)) := by gcongr
    _ = Real.sqrt (pairL2Sq δ s g) * Real.sqrt (pairL2Sq δ (-s) f) := by
        unfold pairL2Sq
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
          ← sq_abs (δ / N)]
        ring
    _ ≤ Real.sqrt (pairL2Sq δ s g) * Real.sqrt (pairH1Sq δ (-s) f) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _)

private lemma green_pair_mono {N : ℕ} [NeZero N] {δ t t' : ℝ} {s : ℤ} {g : Site N → Plane → ℂ}
    (h : PairDualLe δ s g t) (htt : t ≤ t') : PairDualLe δ s g t' :=
  ⟨h.1.trans htt, fun f hf =>
    (h.2 f hf).trans (mul_le_mul_of_nonneg_right htt (Real.sqrt_nonneg _))⟩

private lemma green_pair_add {N : ℕ} [NeZero N] {δ t₁ t₂ : ℝ} {s : ℤ}
    {g₁ g₂ : Site N → Plane → ℂ} (h₁ : PairDualLe δ s g₁ t₁) (h₂ : PairDualLe δ s g₂ t₂) :
    PairDualLe δ s (fun x n => g₁ x n + g₂ x n) (t₁ + t₂) := by
  refine ⟨add_nonneg h₁.1 h₂.1, fun f hf => ?_⟩
  have s1 : ∀ (g : Site N → Plane → ℂ) x, Summable fun n => star (g x n) * f x n := fun g x =>
    green_summable ((hf x).subset fun n hn h => hn (by simp [h]))
  have e : ∑ x, ∑' n, star (g₁ x n + g₂ x n) * f x n =
      (∑ x, ∑' n, star (g₁ x n) * f x n) + ∑ x, ∑' n, star (g₂ x n) * f x n := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← (s1 g₁ x).tsum_add (s1 g₂ x)]
    exact tsum_congr fun n => by rw [star_add, add_mul]
  rw [e, mul_add, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h₁.2 f hf) (h₂.2 f hf))

private lemma green_pair_smul {N : ℕ} [NeZero N] {δ t : ℝ} {s : ℤ} {g : Site N → Plane → ℂ}
    (c : ℂ) (h : PairDualLe δ s g t) : PairDualLe δ s (fun x n => c * g x n) (‖c‖ * t) := by
  refine ⟨mul_nonneg (norm_nonneg _) h.1, fun f hf => ?_⟩
  have e : ∑ x, ∑' n, star (c * g x n) * f x n = star c * ∑ x, ∑' n, star (g x n) * f x n := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← tsum_mul_left]
    exact tsum_congr fun n => by rw [star_mul', mul_assoc]
  rw [e, mul_left_comm, norm_mul, norm_star, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.2 f hf) (norm_nonneg _)

private lemma green_pair_smul_real {N : ℕ} [NeZero N] {δ t : ℝ} {s : ℤ}
    {g : Site N → Plane → ℂ} {k : ℝ} (hk : 0 ≤ k) (h : PairDualLe δ s g t) :
    PairDualLe δ s (fun x n => (k : ℂ) * g x n) (k * t) := by
  have := green_pair_smul (k : ℂ) h
  rwa [Complex.norm_real, Real.norm_of_nonneg hk] at this

/-! ### The commutator on the annulus -/

private lemma green_lenR_freq {N : ℕ} [NeZero N] {δ : ℝ} (hδ : 0 < δ) (κ : Site N) :
    lenR (scaledFreq δ κ) = Real.pi / (N * δ) * lenZ (lift κ) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  unfold lenR scaledFreq lenZ
  have e : (Real.pi * (lift κ).1 / (N * δ)) ^ 2 + (Real.pi * (lift κ).2 / (N * δ)) ^ 2 =
      (Real.pi / (N * δ)) ^ 2 * (((lift κ).1 : ℝ) ^ 2 + ((lift κ).2 : ℝ) ^ 2) := by ring
  rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- The distance on the torus of frequencies satisfies the triangle inequality. -/
private lemma green_lift_tri {N : ℕ} [NeZero N] (κ μ : Site N) :
    lenZ (lift κ) ≤ lenZ (lift (κ - μ)) + lenZ (lift μ) := by
  have hle : ∀ p : Plane, lenZ (lift (toSite p : Site N)) ≤ lenZ p := by
    intro p
    have h : ∀ a : ℤ, ((a : ZMod N).valMinAbs : ℝ) ^ 2 ≤ (a : ℝ) ^ 2 := by
      intro a
      have h1 := ZMod.natAbs_min_of_le_div_two N (a : ZMod N).valMinAbs a
        (ZMod.coe_valMinAbs _) (ZMod.natAbs_valMinAbs_le _)
      have h2 : |((a : ZMod N).valMinAbs : ℝ)| ≤ |(a : ℝ)| := by
        rw [← Int.cast_abs, ← Int.cast_abs, ← Nat.cast_natAbs, ← Nat.cast_natAbs]
        exact_mod_cast h1
      rw [← sq_abs, ← sq_abs (a : ℝ)]
      exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    exact Real.sqrt_le_sqrt (add_le_add (h p.1) (h p.2))
  have hsite : (toSite (lift (κ - μ) + lift μ) : Site N) = κ := by
    have h : ∀ x : Site N, (toSite (lift x) : Site N) = x := fun x => by
      simp [toSite, lift, ZMod.coe_valMinAbs]
    have h2 : ∀ p q : Plane, (toSite (p + q) : Site N) = toSite p + toSite q := fun p q => by
      simp [toSite]
    rw [h2, h, h, sub_add_cancel]
  have h := hle (lift (κ - μ) + lift μ)
  rw [hsite] at h
  exact h.trans (green_lenZ_add _ _)

private lemma green_comm_add {N : ℕ} [NeZero N] (δ : ℝ) (c : Option (Fin 4 × Bool) → Plane → ℂ)
    (w₁ w₂ : Site N → Plane → ℂ) (x : Site N) (n : Plane) :
    pairComm δ c (fun x n => w₁ x n + w₂ x n) x n =
      pairComm δ c w₁ x n + pairComm δ c w₂ x n := by
  unfold pairComm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← mul_add]
  congr 1
  rcases t with - | ⟨i, b⟩
  · rfl
  · cases b <;> simp only [pairStep] <;> ring

private lemma green_l2_add (δ : ℝ) {f g : Plane → ℂ} (hf : f.support.Finite)
    (hg : g.support.Finite) :
    l2Sq δ 1 (fun n => f n + g n) ≤ 2 * l2Sq δ 1 f + 2 * l2Sq δ 1 g := by
  have s : ∀ h : Plane → ℂ, h.support.Finite →
      Summable fun n => (wgt δ n ^ (1 : ℤ) * ‖h n‖) ^ 2 := fun h hh =>
    green_summable (hh.subset fun n hn h0 => hn (by simp [h0]))
  have sfg : (fun n => f n + g n).support.Finite :=
    (hf.union hg).subset (Function.support_add f g)
  have key : ∑' n, (wgt δ n ^ (1 : ℤ) * ‖f n + g n‖) ^ 2 ≤
      2 * (∑' n, (wgt δ n ^ (1 : ℤ) * ‖f n‖) ^ 2) +
        2 * ∑' n, (wgt δ n ^ (1 : ℤ) * ‖g n‖) ^ 2 := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← ((s f hf).mul_left 2).tsum_add ((s g hg).mul_left 2)]
    refine Summable.tsum_le_tsum (fun n => ?_) (s _ sfg)
      (((s f hf).mul_left 2).add ((s g hg).mul_left 2))
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f n) (g n)) 2
    have h2 : ‖f n + g n‖ ^ 2 ≤ 2 * ‖f n‖ ^ 2 + 2 * ‖g n‖ ^ 2 := by
      nlinarith [sq_nonneg (‖f n‖ - ‖g n‖)]
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (wgt δ n ^ (1 : ℤ)))
    linear_combination h3
  unfold l2Sq
  have := mul_le_mul_of_nonneg_left key (sq_nonneg δ)
  linear_combination this

/-- The commutator read on a set of frequencies: the part of `w` with frequencies in `U`, and the
part at distance at least `g`, §27.4 [sub:modes-4]. -/
private lemma green_comm_split : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (δ Γ g E₀ E₁ : ℝ), 0 < δ →
    δ ≤ 1 → 0 ≤ g → ∀ c : Option (Fin 4 × Bool) → Plane → ℂ, (∀ t, CoefLe Γ (c t)) →
    ∀ S U : Finset (Site N), (∀ κ ∈ S, ∀ μ ∉ U, g ≤ lenZ (lift (κ - μ))) →
    ∀ w : Site N → Plane → ℂ, (∀ x, (w x).support.Finite) →
    ∑ κ ∈ U, h1Sq δ 1 (lenR (scaledFreq δ κ)) (block w κ) ≤ E₁ →
    ∑ κ, h1Sq δ 1 (lenR (scaledFreq δ κ)) (block w κ) ≤ E₀ →
    ∑ κ ∈ S, l2Sq δ 1 (block (pairComm δ c w) κ) ≤
      2 * ((C * Γ) ^ 2 * E₁) + 2 * ((C * Γ / (1 + g) ^ 18) ^ 2 * E₀) := by
  obtain ⟨C, hC, hgap⟩ := block_comm_gap
  refine ⟨C, hC, fun N _ δ Γ g E₀ E₁ hδ hδ1 hg c hc S U hsep w hw h1 h0 => ?_⟩
  have hz : ∀ α : ℝ, h1Sq δ 1 α 0 = 0 := fun α => by simp [h1Sq, l2Sq]
  -- a function whose blocks are those of `w` on one set of frequencies
  have hcut : ∀ T : Finset (Site N), ∃ f : Site N → Plane → ℂ, (∀ x, (f x).support.Finite) ∧
      ∀ κ, block f κ = if κ ∈ T then block w κ else 0 := by
    intro T
    obtain ⟨f, hf, hb⟩ := green_synth fun κ => if κ ∈ T then block w κ else 0
    refine ⟨f, fun x => ?_, hb⟩
    refine (Set.finite_iUnion fun κ : Site N => green_block_finite hw κ).subset fun n hn => ?_
    by_contra h
    rw [Set.mem_iUnion, not_exists] at h
    refine hn ?_
    rw [hf]
    refine Finset.sum_eq_zero fun μ _ => ?_
    have h2 : block w μ n = 0 := Function.notMem_support.1 (h μ)
    split_ifs
    · rw [h2, mul_zero]
    · rw [Pi.zero_apply, mul_zero]
  obtain ⟨win, hinf, hinb⟩ := hcut U
  obtain ⟨wout, hout⟩ : ∃ wout : Site N → Plane → ℂ, wout = fun x n => w x n - win x n := ⟨_, rfl⟩
  have houtf : ∀ x, (wout x).support.Finite := fun x => by
    rw [hout]
    exact ((hw x).union (hinf x)).subset (Function.support_sub _ _)
  have hsplit : w = fun x n => win x n + wout x n := by
    funext x n
    rw [hout]
    ring
  have houtb : ∀ κ, block wout κ = if κ ∈ U then 0 else block w κ := by
    intro κ
    funext n
    rw [hout, green_block_sub, hinb]
    split_ifs <;> simp
  have k1 : ∑ κ ∈ S, l2Sq δ 1 (block (pairComm δ c win) κ) ≤ (C * Γ) ^ 2 * E₁ := by
    have h := hgap N δ Γ 0 hδ hδ1 le_rfl c hc S Finset.univ
      (fun _ _ _ _ => Real.sqrt_nonneg _) win hinf (fun κ hκ => absurd (Finset.mem_univ κ) hκ)
    rw [add_zero, one_pow, div_one] at h
    refine h.trans (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) h1) (sq_nonneg _))
    rw [← Finset.sum_subset (Finset.subset_univ U)]
    · exact Finset.sum_congr rfl fun κ hκ => by rw [hinb, ite_eq_left hκ]
    · intro κ _ hκ
      rw [hinb, ite_eq_right hκ, hz]
  have k2 : ∑ κ ∈ S, l2Sq δ 1 (block (pairComm δ c wout) κ) ≤
      (C * Γ / (1 + g) ^ 18) ^ 2 * E₀ := by
    have h := hgap N δ Γ g hδ hδ1 hg c hc S Uᶜ
      (fun κ hκ μ hμ => hsep κ hκ μ (Finset.mem_compl.1 hμ)) wout houtf (fun κ hκ => by
        rw [Finset.mem_compl, not_not] at hκ
        rw [houtb, ite_eq_left hκ])
    refine h.trans (mul_le_mul_of_nonneg_left (le_trans ?_ h0) (sq_nonneg _))
    refine Finset.sum_le_sum fun κ _ => ?_
    rw [houtb]
    split_ifs
    · rw [hz]; exact green_h1_nonneg _ _ _ _
    · exact le_rfl
  have k3 : ∀ κ, l2Sq δ 1 (block (pairComm δ c w) κ) ≤
      2 * l2Sq δ 1 (block (pairComm δ c win) κ) +
        2 * l2Sq δ 1 (block (pairComm δ c wout) κ) := by
    intro κ
    have e : block (pairComm δ c w) κ = fun n =>
        block (pairComm δ c win) κ n + block (pairComm δ c wout) κ n := by
      funext n
      have e1 : pairComm δ c w = fun x n => pairComm δ c win x n + pairComm δ c wout x n := by
        funext x n
        rw [← green_comm_add, ← hsplit]
      rw [e1]
      exact green_block_add _ _ _ _
    rw [e]
    exact green_l2_add δ (green_block_finite (green_pairComm_finite δ c hinf) κ)
      (green_block_finite (green_pairComm_finite δ c houtf) κ)
  refine (Finset.sum_le_sum fun κ _ => k3 κ).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  linarith

/-! ### The parameters -/

private lemma green_rpow_le_exp (p : ℝ) {c k : ℝ} (hc : 0 < c) (hk : 0 < k) :
    ∀ᶠ u : ℝ in Filter.atTop, u ^ p ≤ k * Real.exp (c * u) := by
  filter_upwards [(isLittleO_rpow_exp_pos_mul_atTop p hc).bound hk] with u hu
  exact (le_abs_self _).trans (by simpa using hu)

/-- The sizes of the parameters of Lemma 24 [lem:trace] for large `u`. -/
private lemma green_par {B : ℝ} (hB1 : 1 ≤ B) (U : ℝ) :
    ∃ u₀ : ℝ, ∀ (u M d : ℝ) (N : ℕ) [NeZero N], TracePar B u₀ u M d N →
      U ≤ u ∧ 16 ≤ u ∧ u ^ 12 ≤ parK u B ∧ 0 < parEps M N ∧ parEps M N ≤ 1 / parK u B ^ 2 ∧
      1 / parK u B ^ 2 ≤ 2 * parEps M N ∧ 0 < parMesh u B N ∧ parMesh u B N ≤ 1 ∧
      (N : ℝ) * parMesh u B N = parK u B / 2 ∧
      Real.sqrt (1 + Real.log (1 / parMesh u B N)) ≤ 3 * u ∧
      |d| * (N : ℝ) ^ 2 ≤ 2 * u * parEps M N ^ 2 ∧
      parMesh u B N * u ^ 2 ≤ 1 ∧
      Real.exp (-(100 * u)) ≤ parEps M N / parK u B ^ 2 := by
  obtain ⟨u₁, h1⟩ := Filter.eventually_atTop.1
    ((green_rpow_le_exp (48 * B) (by norm_num : (0 : ℝ) < 100) (by norm_num : (0 : ℝ) < 1 / 2)).and
      ((Filter.eventually_ge_atTop U).and (Filter.eventually_ge_atTop (16 : ℝ))))
  refine ⟨u₁, fun u M d N _ hp => ?_⟩
  obtain ⟨hexp, hU, h16⟩ := h1 u hp.large
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hK12 : u ^ 12 ≤ parK u B := by
    rw [parK, ← Real.rpow_natCast u 12]
    exact Real.rpow_le_rpow_of_exponent_le hu1 (by push_cast; linarith)
  have hK0 : 0 < parK u B := Real.rpow_pos_of_pos hu0 _
  have huK : u ≤ parK u B := (le_self_pow₀ hu1 (by norm_num : 12 ≠ 0)).trans hK12
  have hK1 : 1 ≤ parK u B := hu1.trans huK
  have hK2 : parK u B ^ 2 = u ^ (24 * B) := by
    rw [parK, ← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
    congr 1
    push_cast
    ring
  have hK4 : parK u B ^ 4 = u ^ (48 * B) := by
    rw [parK, ← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
    congr 1
    push_cast
    ring
  have hM0 : 0 < M := by linarith [hp.one_le]
  have hsM : 0 < Real.sqrt M := Real.sqrt_pos.2 hM0
  have hKN : parK u B ≤ N :=
    (Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)).trans hp.fine
  have hN16 : (16 : ℝ) ≤ N := h16.trans (huK.trans hKN)
  have hN0 : (0 : ℝ) < N := by linarith
  have hR : Real.sqrt M * u ^ (-(24 * B)) = Real.sqrt M / parK u B ^ 2 := by
    rw [hK2, Real.rpow_neg hu0.le, div_eq_mul_inv]
  have hNle : (N : ℝ) * parK u B ^ 2 ≤ Real.sqrt M := by
    rw [← le_div_iff₀ (by positivity), ← hR, hp.side]
    exact Nat.floor_le (by positivity)
  have hNlt : Real.sqrt M < (N + 1) * parK u B ^ 2 := by
    rw [← div_lt_iff₀ (by positivity), ← hR, hp.side]
    exact Nat.lt_floor_add_one _
  have hε0 : 0 < parEps M N := div_pos hN0 hsM
  have hε1 : parEps M N ≤ 1 / parK u B ^ 2 := by
    rw [parEps, div_le_div_iff₀ hsM (by positivity), one_mul]
    exact hNle
  have hε2 : 1 / parK u B ^ 2 ≤ 2 * parEps M N := by
    rw [parEps, ← mul_div_assoc, div_le_div_iff₀ (by positivity) hsM, one_mul]
    have h := mul_le_mul_of_nonneg_right (show (N : ℝ) + 1 ≤ 2 * N by linarith)
      (sq_nonneg (parK u B))
    exact hNlt.le.trans h
  have hδ0 : 0 < parMesh u B N := div_pos hK0 (by positivity)
  have hδ1 : parMesh u B N ≤ 1 := by
    rw [parMesh, div_le_one (by positivity)]
    linarith
  have hside : (N : ℝ) * parMesh u B N = parK u B / 2 := by
    rw [parMesh]
    field_simp
  have hNM : (N : ℝ) ≤ Real.sqrt M :=
    (le_mul_of_one_le_right hN0.le (one_le_pow₀ hK1)).trans hNle
  have hlog : Real.sqrt (1 + Real.log (1 / parMesh u B N)) ≤ 3 * u := by
    have h2 : 1 / parMesh u B N ≤ 2 * Real.sqrt M := by
      rw [parMesh, one_div_div, div_le_iff₀ hK0]
      have h := mul_le_mul hNM hK1 zero_le_one hsM.le
      linarith
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_mul two_ne_zero hsM.ne', Real.log_sqrt hM0.le] at h3
    have h4 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans_eq (by norm_num)
    have h5 := hp.log_le
    have h6 : 1 + Real.log (1 / parMesh u B N) ≤ (3 * u) ^ 2 := by nlinarith
    exact (Real.sqrt_le_sqrt h6).trans_eq (Real.sqrt_sq (by positivity))
  have hmass : |d| * (N : ℝ) ^ 2 ≤ 2 * u * parEps M N ^ 2 := by
    have e : |d| * (N : ℝ) ^ 2 = (|d| * M) * parEps M N ^ 2 := by
      rw [parEps, div_pow, Real.sq_sqrt hM0.le]
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right hp.shift_le (sq_nonneg _)
  have hmesh : parMesh u B N * u ^ 2 ≤ 1 := by
    have h1 : parK u B * u ^ 2 ≤ N := by
      refine le_trans ?_ hp.fine
      rw [parK, ← Real.rpow_natCast u 2, ← Real.rpow_add hu0]
      exact Real.rpow_le_rpow_of_exponent_le hu1 (by push_cast; linarith)
    have h3 : parMesh u B N * u ^ 2 = parK u B * u ^ 2 / (2 * N) := by
      rw [parMesh]
      ring
    rw [h3, div_le_one (by positivity)]
    linarith
  have hcut : Real.exp (-(100 * u)) ≤ parEps M N / parK u B ^ 2 := by
    have h2 : 1 / (2 * parK u B ^ 4) ≤ parEps M N / parK u B ^ 2 := by
      have h3 : 1 / (2 * parK u B ^ 4) = (1 / parK u B ^ 2 / 2) / parK u B ^ 2 := by
        field_simp
      rw [h3]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    refine le_trans ?_ h2
    rw [Real.exp_neg, inv_eq_one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    rw [hK4]
    linarith
  exact ⟨hU, h16, hK12, hε0, hε1, hε2, hδ0, hδ1, hside, hlog, hmass, hmesh, hcut⟩

private lemma green_supp {A B u M d Γ : ℝ} {N : ℕ} [NeZero N] {X : Site N → ℝ}
    {w : Site N → Plane → ℂ} {a : Plane → ℂ} (hL : Loc A B u M d Γ X w a)
    (hδ : 0 < parMesh u B N) : (∀ x, (w x).support.Finite) ∧ a.support.Finite := by
  have h := green_ball hδ (2 * parCut A u)
  exact ⟨fun x => h.subset fun n hn => not_lt.1 fun h' => hn (hL.supp_pair x n h'),
    h.subset fun n hn => not_lt.1 fun h' => hn (hL.supp_slot n h')⟩

/-! ### The readings of a localized pair -/

/-- The dual norm of the error made by replacing `w` by `P` in the noise and `a` by `Q` in the
sources, and by dropping the potential, §28.1 [sub:signal-1]. -/
private lemma green_err_dual : ∃ D : ℝ, 0 < D ∧ ∀ (N : ℕ) [NeZero N] (δ k e u m C₀ : ℝ)
    (X : Site N → ℝ) (w P r : Site N → Plane → ℂ) (a Q : Plane → ℂ), 0 < δ → δ ≤ 1 → 0 < k →
    0 < e → e ≤ 1 → 1 ≤ u → N * δ = 1 / (2 * k) → 2 ≤ N * δ →
    Real.sqrt (1 + Real.log (1 / δ)) ≤ 3 * u → |m| ≤ 2 * u * e ^ 2 → 0 ≤ C₀ →
    GoodField (C₀ * u ^ 2) X → (∀ x, (w x).support.Finite) → (∀ x, (r x).support.Finite) →
    (∀ x, Summable fun n => (wgt δ n * ‖P x n‖) ^ 2) →
    Summable (fun n => (wgt δ n * ‖a n - Q n‖) ^ 2) →
    Real.sqrt (pairL2Sq δ 1 w) ≤ 1 → Real.sqrt (pairL2Sq δ 1 r) ≤ e * k ^ 2 →
    PairDualLe δ 1 (fun x n => ((2 * k ^ 2 : ℝ) : ℂ) *
        (((2 * m + e * (N * X x + N * X (x - toSite n)) : ℝ) : ℂ) * w x n +
          (N : ℂ) ^ 2 * (srcX a x n + srcY a x n)) -
        ((2 * k ^ 2 : ℝ) : ℂ) * ((e : ℂ) * (((N * X x : ℝ) : ℂ) * P x n +
          ((N * X (x - toSite n) : ℝ) : ℂ) * P x n) +
            (N : ℂ) ^ 2 * (srcX Q x n + srcY Q x n)) + r x n)
      (D * (1 + C₀) * u ^ 2 * (e * k ^ 2 +
        e * k * Real.sqrt (pairH1Sq δ 1 fun x n => w x n - P x n) +
        k * Real.sqrt (l2Sq δ 1 fun n => a n - Q n))) := by
  obtain ⟨Cs, hCs, hsrc⟩ := source_dual_le
  obtain ⟨Cg, hCg, hfield⟩ := field_pair_dual
  refine ⟨9 + 2 * Cg + 6 * Cs, by positivity, fun N _ δ k e u m C₀ X w P r a Q hδ hδ1 hk he he1
    hu hNδ hN2 hΛ hm hC₀ hX hw hr hP haQ hw1 hr1 => ?_⟩
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  have hu0 : 0 < u := by linarith
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt (pairH1Sq δ 1 fun x n => w x n - P x n) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = Real.sqrt (l2Sq δ 1 fun n => a n - Q n) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg _
  have ht0 : 0 ≤ t := ht ▸ Real.sqrt_nonneg _
  obtain ⟨Λ, hΛdef⟩ : ∃ Λ, Λ = Real.sqrt (1 + Real.log (1 / δ)) := ⟨_, rfl⟩
  have hΛ0 : 0 ≤ Λ := hΛdef ▸ Real.sqrt_nonneg _
  have hwP : ∀ x, Summable fun n => (wgt δ n * ‖w x n - P x n‖) ^ 2 := fun x => by
    have h := green_w_add (green_w_finite δ (hw x))
      (green_w_bound (K := 1) (g := fun n => -P x n) (hP x) fun n => by rw [norm_neg, one_mul])
    exact h.congr fun n => by rw [sub_eq_add_neg]
  obtain ⟨f1, f2⟩ := hfield N δ (C₀ * u ^ 2) X hδ hδ1 (by linarith) hX _ hwP
  obtain ⟨s1, s2⟩ := hsrc N δ hδ hδ1 hN2 _ haQ
  rw [← hs] at f1 f2
  rw [← ht, ← hΛdef] at s1 s2
  rw [← hs, ← ht]
  rw [← hΛdef] at hΛ
  have hk2 : 0 ≤ 2 * k ^ 2 * e := by positivity
  have hkN : 0 ≤ 2 * k ^ 2 * (N : ℝ) ^ 2 := by positivity
  have h1 := green_pair_smul ((4 * k ^ 2 * m : ℝ) : ℂ)
    (green_pair_mono (green_pair_finite δ 1 w hw) hw1)
  have h2 := green_pair_add (green_pair_add (green_pair_add (green_pair_add (green_pair_add h1
    (green_pair_smul_real hk2 f1)) (green_pair_smul_real hk2 f2))
    (green_pair_smul_real hkN s1)) (green_pair_smul_real hkN s2))
    (green_pair_mono (green_pair_finite δ 1 r hr) hr1)
  have e1 : (fun x n => ((4 * k ^ 2 * m : ℝ) : ℂ) * w x n +
      ((2 * k ^ 2 * e : ℝ) : ℂ) * (((N * X x : ℝ) : ℂ) * (w x n - P x n)) +
      ((2 * k ^ 2 * e : ℝ) : ℂ) * (((N * X (x - toSite n) : ℝ) : ℂ) * (w x n - P x n)) +
      ((2 * k ^ 2 * (N : ℝ) ^ 2 : ℝ) : ℂ) * srcX (fun n => a n - Q n) x n +
      ((2 * k ^ 2 * (N : ℝ) ^ 2 : ℝ) : ℂ) * srcY (fun n => a n - Q n) x n + r x n) =
      (fun x n => ((2 * k ^ 2 : ℝ) : ℂ) *
        (((2 * m + e * (N * X x + N * X (x - toSite n)) : ℝ) : ℂ) * w x n +
          (N : ℂ) ^ 2 * (srcX a x n + srcY a x n)) -
        ((2 * k ^ 2 : ℝ) : ℂ) * ((e : ℂ) * (((N * X x : ℝ) : ℂ) * P x n +
          ((N * X (x - toSite n) : ℝ) : ℂ) * P x n) +
            (N : ℂ) ^ 2 * (srcX Q x n + srcY Q x n)) + r x n) := by
    funext x n
    have g1 : srcX (fun n => a n - Q n) x n = srcX a x n - srcX Q x n := by
      unfold srcX
      split_ifs <;> simp
    have g2 : srcY (fun n => a n - Q n) x n = srcY a x n - srcY Q x n := by
      unfold srcY
      split_ifs <;> simp
    rw [g1, g2]
    push_cast
    ring
  rw [e1] at h2
  refine green_pair_mono h2 ?_
  have hu2 : u ≤ u ^ 2 := le_self_pow₀ hu (by norm_num)
  have hu21 : 1 ≤ u ^ 2 := one_le_pow₀ hu
  have hkk : k * (1 / (2 * k)) = 1 / 2 := by field_simp
  have b1 : ‖((4 * k ^ 2 * m : ℝ) : ℂ)‖ * 1 ≤ 8 * u ^ 2 * (e * k ^ 2) := by
    rw [mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (show 0 ≤ 4 * k ^ 2 by positivity)]
    have g1 := mul_le_mul_of_nonneg_left hm (show 0 ≤ 4 * k ^ 2 by positivity)
    have g2 : e ^ 2 ≤ e := by nlinarith
    have g3 : u * e ^ 2 ≤ u ^ 2 * e := mul_le_mul hu2 g2 (by positivity) (by positivity)
    have g4 := mul_le_mul_of_nonneg_left g3 (show 0 ≤ 8 * k ^ 2 by positivity)
    linarith
  have b2 : 2 * k ^ 2 * e * (Cg * (C₀ * u ^ 2) * (N * δ) * s) = Cg * C₀ * u ^ 2 * (e * k * s) := by
    rw [hNδ]
    linear_combination (2 * k * e * Cg * C₀ * u ^ 2 * s) * hkk
  have b3 : 2 * k ^ 2 * (N : ℝ) ^ 2 * (Cs * (δ / N) * Λ * t) ≤ 3 * Cs * u ^ 2 * (k * t) := by
    have g1 : 2 * k ^ 2 * (N : ℝ) ^ 2 * (Cs * (δ / N) * Λ * t) =
        2 * k ^ 2 * (N * δ) * Cs * Λ * t := by field_simp
    have g2 : 2 * k ^ 2 * (N * δ) * Cs * Λ * t = Cs * k * t * Λ := by
      rw [hNδ]
      linear_combination (2 * k * Cs * Λ * t) * hkk
    rw [g1, g2]
    have g3 := mul_le_mul_of_nonneg_left (hΛ.trans (mul_le_mul_of_nonneg_left hu2
      (by norm_num : (0 : ℝ) ≤ 3))) (show 0 ≤ Cs * k * t by positivity)
    linarith
  rw [b2]
  have q1 : 0 ≤ e * k ^ 2 := by positivity
  have q2 : 0 ≤ e * k * s := by positivity
  have q3 : 0 ≤ k * t := by positivity
  have q4 : e * k ^ 2 ≤ u ^ 2 * (e * k ^ 2) := le_mul_of_one_le_left q1 hu21
  have q5 : 0 ≤ (9 * C₀ + (2 * Cg + 6 * Cs) * (1 + C₀)) * (u ^ 2 * (e * k ^ 2)) := by positivity
  have q6 : 0 ≤ (9 + 2 * Cg + 6 * Cs + 9 * C₀ + 6 * Cs * C₀) * (u ^ 2 * (e * k * s)) := by
    positivity
  have q7 : 0 ≤ ((9 + 2 * Cg) * (1 + C₀) + 6 * Cs * C₀) * (u ^ 2 * (k * t)) := by positivity
  linarith

/-- Minkowski and the powers of `u` in the last step of (28.2) [eq:P20]. -/
private lemma green_total {ι : Type*} (S : Finset ι) {f τ σ : ι → ℝ} {G Cd T Y Z : ℝ}
    (hf : ∀ i ∈ S, 0 ≤ f i) (hG : 0 ≤ G) (hCd : 0 ≤ Cd) (hT : 0 ≤ T) (hY : 0 ≤ Y)
    (h : ∀ i ∈ S, f i ≤ G * (τ i + σ i)) (hτ : ∑ i ∈ S, τ i ^ 2 ≤ Cd * T ^ 2)
    (hσ : ∑ i ∈ S, σ i ^ 2 ≤ Y ^ 2) (hZ : G * (2 * ((1 + Cd) * T + Y)) ≤ Z) :
    Real.sqrt (∑ i ∈ S, f i ^ 2) ≤ Z := by
  have h1 : ∑ i ∈ S, f i ^ 2 ≤ ∑ i ∈ S, G ^ 2 * (2 * τ i ^ 2 + 2 * σ i ^ 2) := by
    refine Finset.sum_le_sum fun i hi => ?_
    refine (pow_le_pow_left₀ (hf i hi) (h i hi) 2).trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg G)
    nlinarith [sq_nonneg (τ i - σ i)]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
  have h2 : 2 * (Cd * T ^ 2) + 2 * Y ^ 2 ≤ (2 * ((1 + Cd) * T + Y)) ^ 2 := by
    have g1 : Cd * T ^ 2 ≤ ((1 + Cd) * T) ^ 2 := by
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg T)
      nlinarith
    have g2 : 0 ≤ (1 + Cd) * T * Y := by positivity
    nlinarith [sq_nonneg Y, sq_nonneg ((1 + Cd) * T)]
  have h3 : ∑ i ∈ S, f i ^ 2 ≤ (G * (2 * ((1 + Cd) * T + Y))) ^ 2 := by
    rw [mul_pow]
    exact h1.trans (mul_le_mul_of_nonneg_left ((add_le_add
      (mul_le_mul_of_nonneg_left hτ (by norm_num))
      (mul_le_mul_of_nonneg_left hσ (by norm_num))).trans h2) (sq_nonneg G))
  exact (Real.sqrt_le_sqrt h3).trans ((Real.sqrt_sq (by positivity)).trans_le hZ)

/-- The frequencies of the annulus lie above the upper threshold and inside the frequency square,
§28.1 [sub:signal-1]. -/
private lemma green_annulus {N : ℕ} [NeZero N] {u δ : ℝ} (hu : 1 ≤ u) (hδ : 0 < δ) {κ : Site N}
    (hκ : κ ∈ annulus N u δ) :
    1 + 2 / u ≤ lenR (scaledFreq δ κ) ∧ scaledFreq δ κ ≠ 0 ∧
      δ * |(scaledFreq δ κ).1| ≤ Real.pi / 2 ∧ δ * |(scaledFreq δ κ).2| ≤ Real.pi / 2 := by
  have hu0 : 0 < u := by linarith
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  have h1 := (Finset.mem_filter.1 hκ).2.1
  have h2 : 1 + 2 / u ≤ lenR (scaledFreq δ κ) := by
    have h3 : 2 / u ≤ lenR (scaledFreq δ κ) - 1 := by
      rw [div_le_iff₀ hu0]
      linarith
    linarith
  have hcomp : ∀ z : ZMod N, δ * |Real.pi * z.valMinAbs / (N * δ)| ≤ Real.pi / 2 := by
    intro z
    have h2 := ZMod.natAbs_valMinAbs_le z
    have h3 : 2 * z.valMinAbs.natAbs ≤ N := by omega
    have h4 : 2 * |(z.valMinAbs : ℝ)| ≤ N := by
      rw [← Int.cast_abs, ← Nat.cast_natAbs]
      exact_mod_cast h3
    have h5 : δ * |Real.pi * z.valMinAbs / (N * δ)| = Real.pi * |(z.valMinAbs : ℝ)| / N := by
      rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (mul_pos hN0 hδ)]
      field_simp
    rw [h5, div_le_div_iff₀ hN0 two_pos]
    nlinarith [Real.pi_pos]
  refine ⟨h2, fun h0 => ?_, hcomp κ.1, hcomp κ.2⟩
  have h6 : lenR (scaledFreq δ κ) = 0 := by rw [h0]; simp [lenR]
  have h7 : 0 < 2 / u := by positivity
  linarith

/-- The distance on the torus between the annulus and the frequencies below the upper threshold,
with the powers needed for the Fourier tail, §27.4 [sub:modes-4]. -/
private lemma green_gap {N : ℕ} [NeZero N] {u δ K : ℝ} (hu : 16 ≤ u) (hK : u ^ 12 ≤ K)
    (hδ : 0 < δ) (hN : N * δ = K / 2) :
    0 ≤ K / (4 * Real.pi * u) ∧ K ^ 3 ≤ (1 + K / (4 * Real.pi * u)) ^ 18 ∧
      ∀ κ ∈ annulus N u δ, ∀ μ ∉ upSet N δ (1 + 3 / (2 * u)),
        K / (4 * Real.pi * u) ≤ lenZ (lift (κ - μ)) := by
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hK0 : 0 < K := lt_of_lt_of_le (by positivity) hK
  obtain ⟨g, hg⟩ : ∃ g, g = K / (4 * Real.pi * u) := ⟨_, rfl⟩
  rw [← hg]
  have hg0 : 0 ≤ g := by rw [hg]; positivity
  refine ⟨hg0, ?_, fun κ hκ μ hμ => ?_⟩
  · have h2 : K / u ^ 3 ≤ g := by
      rw [hg]
      refine div_le_div_of_nonneg_left hK0.le (by positivity) ?_
      have h3 : 4 * Real.pi ≤ u ^ 2 := by nlinarith [Real.pi_le_four]
      calc 4 * Real.pi * u ≤ u ^ 2 * u := mul_le_mul_of_nonneg_right h3 hu0.le
        _ = u ^ 3 := by ring
    have h5 : u ^ 54 ≤ K ^ 15 := by
      refine le_trans (pow_le_pow_right₀ hu1 (show 54 ≤ 12 * 15 by norm_num)) ?_
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) hK 15
    have h6 : K ^ 3 ≤ (K / u ^ 3) ^ 18 := by
      rw [div_pow, ← pow_mul, le_div_iff₀ (by positivity)]
      calc K ^ 3 * u ^ (3 * 18) ≤ K ^ 3 * K ^ 15 :=
            mul_le_mul_of_nonneg_left h5 (by positivity)
        _ = K ^ 18 := by ring
    exact h6.trans (pow_le_pow_left₀ (div_nonneg hK0.le (by positivity))
      (h2.trans (le_add_of_nonneg_left zero_le_one)) 18)
  · have h1 := (green_annulus hu1 hδ hκ).1
    have h2 : lenR (scaledFreq δ μ) < 1 + 3 / (2 * u) :=
      not_le.1 fun hle => hμ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hle⟩)
    have h3 : Real.pi / (N * δ) = 2 * Real.pi / K := by
      rw [hN]
      field_simp
    rw [green_lenR_freq hδ, h3] at h1 h2
    have h5 := green_lift_tri κ μ
    have h6 : 2 / u = 3 / (2 * u) + 1 / (2 * u) := by field_simp; norm_num
    have h7 : 1 / (2 * u) ≤ 2 * Real.pi / K * lenZ (lift (κ - μ)) := by
      have h8 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 2 * Real.pi / K by positivity)
      rw [mul_add] at h8
      linarith
    have h9 : g = 1 / (2 * u) / (2 * Real.pi / K) := by
      rw [hg]
      field_simp
      ring
    rw [h9, div_le_iff₀ (by positivity), mul_comm (lenZ _)]
    exact h7

/-- The size of the commutator on the annulus after both steps, with `k = 1 / K`. -/
private lemma green_comm_size {Cc C₀ C₁ C₂ U₀ U U₁ U₂ e k G : ℝ} (hCc : 0 ≤ Cc) (hC₀ : 0 ≤ C₀)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hU₀ : 0 ≤ U₀) (hU : U₀ ≤ U) (hU₁ : 1 ≤ U₁) (hU₂ : 1 ≤ U₂)
    (he : 0 ≤ e) (hk : 0 < k) (hke : k ^ 2 ≤ 2 * e) (hG : 1 ≤ k ^ 3 * G) (hG0 : 0 < G) :
    2 * ((Cc * (C₀ * U₀ * k)) ^ 2 * (C₁ * U₁ * e * k) ^ 2) +
        2 * ((Cc * (C₀ * U₀ * k) / G) ^ 2 * (C₂ * U₂) ^ 2) ≤
      ((1 + 2 * Cc ^ 2 * C₀ ^ 2 * (C₁ ^ 2 + 4 * C₂ ^ 2)) * (U * U₁ * U₂ * (e * k ^ 2))) ^ 2 := by
  have hU0 : 0 ≤ U := hU₀.trans hU
  obtain ⟨M, hM⟩ : ∃ M, M = U * U₁ * U₂ * (e * k ^ 2) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have a1 : Cc * (C₀ * U₀ * k) * (C₁ * U₁ * e * k) ≤ Cc * C₀ * C₁ * M := by
    have g1 : U₀ * U₁ ≤ U * U₁ * U₂ :=
      (mul_le_mul_of_nonneg_right hU (by linarith)).trans
        (le_mul_of_one_le_right (by positivity) hU₂)
    have g2 := mul_le_mul_of_nonneg_left g1 (show 0 ≤ Cc * C₀ * C₁ * (e * k ^ 2) by positivity)
    rw [hM]
    linarith
  have a2 : Cc * (C₀ * U₀ * k) / G * (C₂ * U₂) ≤ 2 * (Cc * C₀ * C₂ * M) := by
    have g0 : 1 / G ≤ k ^ 3 := by
      rw [div_le_iff₀ hG0]
      exact hG
    have g1 : k * (1 / G) ≤ 2 * (e * k ^ 2) := by
      calc k * (1 / G) ≤ k * k ^ 3 := mul_le_mul_of_nonneg_left g0 hk.le
        _ = k ^ 2 * k ^ 2 := by ring
        _ ≤ 2 * e * k ^ 2 := mul_le_mul_of_nonneg_right hke (sq_nonneg k)
        _ = _ := by ring
    have g2 : U₀ * U₂ ≤ U * U₁ * U₂ :=
      mul_le_mul_of_nonneg_right (hU.trans (le_mul_of_one_le_right hU0 hU₁)) (by linarith)
    have g3 := mul_le_mul g2 g1 (by positivity) (by positivity)
    have g4 := mul_le_mul_of_nonneg_left g3 (show 0 ≤ Cc * C₀ * C₂ by positivity)
    have e1 : Cc * (C₀ * U₀ * k) / G * (C₂ * U₂) =
        Cc * C₀ * C₂ * (U₀ * U₂ * (k * (1 / G))) := by ring
    rw [e1, hM]
    linarith
  have b1 := pow_le_pow_left₀ (by positivity) a1 2
  have b2 := pow_le_pow_left₀ (by positivity) a2 2
  rw [← hM]
  obtain ⟨q, hq⟩ : ∃ q, q = 2 * Cc ^ 2 * C₀ ^ 2 * (C₁ ^ 2 + 4 * C₂ ^ 2) := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  rw [← hq, mul_pow (1 + q) M]
  have b3 : q * M ^ 2 ≤ (1 + q) ^ 2 * M ^ 2 :=
    mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg M)
  rw [mul_pow] at b1 b2
  refine le_trans (le_trans (add_le_add (mul_le_mul_of_nonneg_left b1 (by norm_num))
    (mul_le_mul_of_nonneg_left b2 (by norm_num))) (le_of_eq ?_)) b3
  rw [hq]
  ring

set_option maxHeartbeats 400000 in
-- the parameters, the splitting of the equation and the sum of the errors are in one proof
/-- The readings (28.2) [eq:P20] for any family of polynomials: the error is linear in the distance
of `w` and `a` from the family. With (27.9) [eq:P18] it is `O(ε / (K L))`. -/
theorem upper_reading (ℓ₀ : ℝ) : ∃ ℓ : ℝ, 0 ≤ ℓ ∧ ∀ A C₀ : ℝ, 20 < A → ∃ C B₁ : ℝ, 0 < C ∧
    ∀ B : ℝ, B₁ ≤ B → ∃ u₀ : ℝ, ∀ (u M d : ℝ) (N : ℕ) [NeZero N], TracePar B u₀ u M d N →
    ∀ X : Site N → ℝ, GoodField (C₀ * u ^ 2) X → ∀ (w : Site N → Plane → ℂ) (a : Plane → ℂ),
    Loc A B u M d (C₀ * u ^ ℓ₀ / parK u B) X w a →
    let δ := parMesh u B N
    let J := parDeg A u
    let ε := parEps M N
    ∀ (c : Site N → ℤ → ℂ) (q : ℤ → ℂ), LowCoef u B c →
    Real.sqrt (∑ κ ∈ annulus N u δ, ‖block w κ 0 -
        ((4 * ε / parK u B ^ 2 : ℝ) : ℂ) * rowRead δ u B J X c (fun l => q l / ε) κ‖ ^ 2) ≤
      C * u ^ ℓ * (ε / parK u B ^ 2 +
        ε / parK u B * Real.sqrt (∑ κ, h1Sq δ 1 (lenR (scaledFreq δ κ)) (lowErr δ J w c κ)) +
        1 / parK u B * Real.sqrt (h1Sq δ 1 0 fun n => a n - harmPoly J q (latPt δ n))) := by
  obtain ⟨CG, hCG, hgreen⟩ := greenQ_weighted
  obtain ⟨D, hD, herr⟩ := green_err_dual
  obtain ⟨Cd, hCd, hdual⟩ := block_dual
  obtain ⟨Cc, hCc, hcomm⟩ := green_comm_split
  obtain ⟨ch, _, hch, _, hh1⟩ := block_h1
  obtain ⟨ℓ₁, hℓ₁, hup⟩ := upper_total ℓ₀
  obtain ⟨ℓ₂, hℓ₂, hlb⟩ := loc_blocks ℓ₀
  refine ⟨|ℓ₀| + ℓ₁ + ℓ₂ + 4, by positivity, fun A C₀ hA => ?_⟩
  obtain ⟨C₁, B₁, hC₁, hup⟩ := hup A C₀ hA
  obtain ⟨C₂, B₂, hC₂, hlb⟩ := hlb A C₀ hA
  obtain ⟨ci, hci⟩ : ∃ ci, ci = (Real.sqrt ch)⁻¹ := ⟨_, rfl⟩
  have hci0 : 0 < ci := by rw [hci]; exact inv_pos.2 (Real.sqrt_pos.2 hch)
  obtain ⟨Dt, hDt⟩ : ∃ x, x = D * (1 + |C₀|) * (1 + ci) := ⟨_, rfl⟩
  have hDt0 : 0 < Dt := by rw [hDt]; positivity
  obtain ⟨Cq, hCq⟩ : ∃ x, x = 1 + 2 * Cc ^ 2 * C₀ ^ 2 * (C₁ ^ 2 + 4 * C₂ ^ 2) := ⟨_, rfl⟩
  have hCq0 : 0 < Cq := by rw [hCq]; positivity
  refine ⟨3 * CG * (2 * ((1 + Cd) * Dt + Cq)), max (max B₁ B₂) 1, by positivity,
    fun B hB => ?_⟩
  obtain ⟨u₁, hup⟩ := hup B ((le_max_left _ _).trans ((le_max_left _ _).trans hB))
  obtain ⟨u₂, hlb⟩ := hlb B ((le_max_right _ _).trans ((le_max_left _ _).trans hB))
  obtain ⟨u₃, hpar⟩ := green_par ((le_max_right _ _).trans hB) CG
  refine ⟨max (max u₁ u₂) u₃, fun u M d N _ hp X hX w a hL => ?_⟩
  have hup := (hup u M d N { hp with
    large := (le_max_left _ _).trans ((le_max_left _ _).trans hp.large) } X hX w a hL).2
  have hlb := (hlb u M d N { hp with
    large := (le_max_right _ _).trans ((le_max_left _ _).trans hp.large) } X hX w a hL).1
  obtain ⟨hCGu, h16, hK12, hε0, hε1, hε2, hδ0, hδ1, hside, hlog, hmass, hmesh, hcut⟩ :=
    hpar u M d N { hp with large := (le_max_right _ _).trans hp.large }
  obtain ⟨hwf, haf⟩ := green_supp hL hδ0
  have hnormal := hL.normal
  obtain ⟨cf, r, hcf, hrf, hrn, heq⟩ := hL.eq_sum
  intro δ J ε c q hc
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hC₀ : 0 ≤ C₀ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hX.1 0)) (by positivity)
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  obtain ⟨K, hKdef⟩ : ∃ K, K = parK u B := ⟨_, rfl⟩
  rw [← hKdef] at hup hK12 hε1 hε2 hside hcut hcf heq ⊢
  have hδdef : parMesh u B N = δ := rfl
  have hεdef : parEps M N = ε := rfl
  rw [hδdef] at hup hlb hδ0 hδ1 hside hlog hmesh hnormal hrn heq
  rw [hεdef] at hup hε0 hε1 hε2 hmass hnormal hcut heq
  clear_value δ ε J
  have hK0 : 0 < K := lt_of_lt_of_le (by positivity) hK12
  have hK1 : 1 ≤ K := (one_le_pow₀ hu1).trans hK12
  have hK4 : 4 ≤ K := by
    have h1 : u ≤ u ^ 12 := le_self_pow₀ hu1 (by norm_num)
    linarith
  obtain ⟨k, hk⟩ : ∃ k, k = 1 / K := ⟨_, rfl⟩
  have hk0 : 0 < k := by rw [hk]; positivity
  have hdiv : ∀ x, x / K = x * k := fun x => by rw [hk, mul_one_div]
  have hdiv2 : ∀ x, x / K ^ 2 = x * k ^ 2 := fun x => by rw [hk, one_div_pow, mul_one_div]
  have hNδ : (N : ℝ) * δ = 1 / (2 * k) := by rw [hside, hk]; field_simp
  have hε1' : ε ≤ 1 := hε1.trans ((div_le_one (by positivity)).2 (one_le_pow₀ hK1))
  have hkε : k ^ 2 ≤ 2 * ε := by rw [hk, one_div_pow]; exact hε2
  -- the function with the blocks of the family
  obtain ⟨P, hPf, hPb⟩ := green_synth (N := N) fun κ n => harmPoly J (c κ) (latPt δ n)
  obtain ⟨Q, hQ⟩ : ∃ Q : Plane → ℂ, Q = fun n => harmPoly J q (latPt δ n) := ⟨_, rfl⟩
  have hQw : Summable fun n => (wgt δ n * ‖Q n‖) ^ 2 := by rw [hQ]; exact green_w_harm hδ0 J q
  have hPw : ∀ x, Summable fun n => (wgt δ n * ‖P x n‖) ^ 2 := by
    intro x
    simp only [hPf]
    refine green_w_sum _ fun μ => green_w_bound (K := 1) (green_w_harm hδ0 J (c μ)) fun n => ?_
    rw [norm_mul, norm_mul, norm_star, green_norm_phase, (green_halfPhase_unit μ n).1]
    simp
  have haQ : Summable fun n => (wgt δ n * ‖a n - Q n‖) ^ 2 := by
    have h := green_w_add (green_w_finite δ haf)
      (green_w_bound (K := 1) (g := fun n => -Q n) hQw fun n => by rw [norm_neg, one_mul])
    exact h.congr fun n => by rw [sub_eq_add_neg]
  have hwP : ∀ x, Summable fun n => (wgt δ n * ‖w x n - P x n‖) ^ 2 := fun x => by
    have h := green_w_add (green_w_finite δ (hwf x))
      (green_w_bound (K := 1) (g := fun n => -P x n) (hPw x) fun n => by rw [norm_neg, one_mul])
    exact h.congr fun n => by rw [sub_eq_add_neg]
  -- the polynomial part, the error and the commutator
  obtain ⟨F, hF⟩ : ∃ F : Site N → Plane → ℂ, F = fun x n => ((2 * k ^ 2 : ℝ) : ℂ) *
      ((ε : ℂ) * (((N * X x : ℝ) : ℂ) * P x n + ((N * X (x - toSite n) : ℝ) : ℂ) * P x n) +
        (N : ℂ) ^ 2 * (srcX Q x n + srcY Q x n)) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : Site N → Plane → ℂ, E = fun x n => ((2 * k ^ 2 : ℝ) : ℂ) *
        (((2 * (d * N ^ 2) + ε * (N * X x + N * X (x - toSite n)) : ℝ) : ℂ) * w x n +
          (N : ℂ) ^ 2 * (srcX a x n + srcY a x n)) - F x n + r x n := ⟨_, rfl⟩
  have hsplit : opB δ w = fun x n => F x n + (E x n + pairComm δ cf w x n) := by
    funext x n
    rw [heq, hE, hdiv2]
    ring
  have hw1 : Real.sqrt (pairL2Sq δ 1 w) ≤ 1 := by
    have h1 : 0 ≤ ε⁻¹ * Real.sqrt (l2Sq δ 1 a) := by positivity
    linarith
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt (pairH1Sq δ 1 fun x n => w x n - P x n) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = Real.sqrt (∑ κ, h1Sq δ 1 (lenR (scaledFreq δ κ))
    (lowErr δ J w c κ)) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = Real.sqrt (l2Sq δ 1 fun n => a n - Q n) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = Real.sqrt (h1Sq δ 1 0 fun n => a n - Q n) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg _
  have hS0 : 0 ≤ S := hS ▸ Real.sqrt_nonneg _
  have ht0 : 0 ≤ t := ht ▸ Real.sqrt_nonneg _
  have hT0 : 0 ≤ T := hT ▸ Real.sqrt_nonneg _
  have hsS : s ≤ ci * S := by
    have h1 := (hh1 N δ 1 hδ0 (fun x n => w x n - P x n) fun x => by
      simp only [zpow_one]; exact hwP x).1
    have h2 : ∀ κ, block (fun x n => w x n - P x n) κ = lowErr δ J w c κ := fun κ => by
      funext n
      rw [green_block_sub, hPb, lowErr]
    simp only [h2] at h1
    have h3 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_mul hch.le, ← hs, ← hS] at h3
    rw [hci, inv_mul_eq_div, le_div_iff₀ (Real.sqrt_pos.2 hch), mul_comm]
    exact h3
  have htT : t ≤ T := by
    rw [ht, hT]
    exact Real.sqrt_le_sqrt (green_l2_le_h1 _ _ _ _)
  have hEd : PairDualLe δ 1 E (D * (1 + C₀) * u ^ 2 * (ε * k ^ 2 + ε * k * s + k * t)) := by
    rw [hE, hF, hs, ht]
    refine herr N δ k ε u (d * N ^ 2) C₀ X w P r a Q hδ0 hδ1 hk0 hε0 hε1' hu1 hNδ
      (by rw [hside]; linarith) hlog ?_ hC₀ hX hwf hrf hPw haQ hw1
      (hrn.trans (by rw [← hdiv2]; exact hcut))
    rw [abs_mul, abs_of_nonneg (sq_nonneg (N : ℝ))]
    exact hmass
  have hFw : ∀ x, Summable fun n => (wgt δ n * ‖F x n‖) ^ 2 := by
    intro x
    have hNX : ∀ y, ‖((N * X y : ℝ) : ℂ)‖ ≤ N * (C₀ * u ^ 2) := fun y => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hN0]
      exact mul_le_mul_of_nonneg_left (hX.1 y) hN0.le
    have p1 := green_w_bound (g := fun n => ((N * X x : ℝ) : ℂ) * P x n) (hPw x) fun n =>
      (norm_mul _ _).le
    have p2 := green_w_bound (g := fun n => ((N * X (x - toSite n) : ℝ) : ℂ) * P x n) (hPw x)
      fun n => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hNX _) (norm_nonneg _)
    have p3 := green_w_bound (K := 1) (g := fun n => srcX Q x n) (green_w_neg hQw) fun n => by
      unfold srcX
      split_ifs
      · rw [one_mul]
      · rw [norm_zero, one_mul]; exact norm_nonneg _
    have p4 := green_w_bound (K := 1) (g := fun n => srcY Q x n) hQw fun n => by
      unfold srcY
      split_ifs
      · rw [one_mul]
      · rw [norm_zero, one_mul]; exact norm_nonneg _
    have p5 := green_w_add
      (green_w_bound (g := fun n => (ε : ℂ) * (((N * X x : ℝ) : ℂ) * P x n +
        ((N * X (x - toSite n) : ℝ) : ℂ) * P x n)) (green_w_add p1 p2)
        fun n => (norm_mul _ _).le)
      (green_w_bound (g := fun n => (N : ℂ) ^ 2 * (srcX Q x n + srcY Q x n)) (green_w_add p3 p4)
        fun n => (norm_mul _ _).le)
    rw [hF]
    exact green_w_bound p5 fun n => (norm_mul _ _).le
  have hcfin := green_pairComm_finite δ cf hwf
  have hEw : ∀ x, Summable fun n => (wgt δ n * ‖E x n‖) ^ 2 := by
    intro x
    have h1 := green_w_add (green_w_add (green_w_finite δ (green_op_finite δ hwf x).1)
      (green_w_bound (K := 1) (g := fun n => -F x n) (hFw x) fun n => by
        rw [norm_neg, one_mul]))
      (green_w_bound (K := 1) (g := fun n => -pairComm δ cf w x n)
        (green_w_finite δ (hcfin x)) fun n => by rw [norm_neg, one_mul])
    refine h1.congr fun n => ?_
    rw [hsplit]
    congr 3
    ring
  obtain ⟨τ, hτ, hτs⟩ := hdual N δ _ 1 hδ0 E (fun x => by
    simp only [zpow_one]; exact hEw x) hEd
  obtain ⟨σ, hσ⟩ : ∃ σ : Site N → ℝ,
      σ = fun κ => Real.sqrt (l2Sq δ 1 (block (pairComm δ cf w) κ)) := ⟨_, rfl⟩
  -- one frequency of the annulus
  have hone : ∀ κ ∈ annulus N u δ, ‖block w κ 0 -
      ((4 * ε / K ^ 2 : ℝ) : ℂ) * rowRead δ u B J X c (fun l => q l / ε) κ‖ ≤
        3 * CG * u ^ 2 * (τ κ + σ κ) := by
    intro κ hκ
    obtain ⟨a1, a2, a3, a4⟩ := green_annulus hu1 hδ0 hκ
    have hα : 1 + 1 / u ≤ lenR (scaledFreq δ κ) := by
      have := div_le_div_of_nonneg_right (show (1 : ℝ) ≤ 2 by norm_num) hu0.le
      linarith
    have hCδ : CG * u * δ ≤ 1 := by
      calc CG * u * δ ≤ u * u * δ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCGu hu0.le) hδ0.le
        _ = δ * u ^ 2 := by ring
        _ ≤ 1 := hmesh
    obtain ⟨g1, -, g3⟩ := hgreen u δ (scaledFreq δ κ) hu1 hδ0 hδ1 hCδ hα a3 a4
    have hG0 := green_nonneg hδ0 a2 a3 a4
    simp only [abs_of_nonneg (hG0 _)] at g1
    have hbF := green_w_block hFw κ
    have hbC : Summable fun n => (wgt δ n * ‖block (pairComm δ cf w) κ n‖) ^ 2 :=
      green_w_finite δ (green_block_finite hcfin κ)
    have hbE := green_w_add (green_w_block hEw κ) hbC
    have hsm : ∀ {g : Plane → ℂ}, Summable (fun n => (wgt δ n * ‖g n‖) ^ 2) →
        Summable fun n => (greenQ δ (scaledFreq δ κ) n : ℂ) * g n := fun {g} hg =>
      Summable.of_norm ((green_mul_summable hG0 g1 hg).congr fun n => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hG0 n)])
    have e1 := greenQ_read_zero hδ0 a2 a3 a4 (green_block_finite hwf κ)
    rw [← (block_op hδ0.ne' w κ).1, hsplit] at e1
    have e2 : ∀ n, block (fun x n => F x n + (E x n + pairComm δ cf w x n)) κ n =
        block F κ n + (block E κ n + block (pairComm δ cf w) κ n) := fun n => by
      rw [green_block_add, green_block_add]
    have e3 : ∑' n, (greenQ δ (scaledFreq δ κ) n : ℂ) *
        block (fun x n => F x n + (E x n + pairComm δ cf w x n)) κ n =
        (∑' n, (greenQ δ (scaledFreq δ κ) n : ℂ) * block F κ n) +
          ∑' n, (greenQ δ (scaledFreq δ κ) n : ℂ) *
            (block E κ n + block (pairComm δ cf w) κ n) := by
      rw [← (hsm hbF).tsum_add (hsm hbE)]
      exact tsum_congr fun n => by rw [e2, mul_add]
    have e4 := green_read_main (k := k ^ 2) hδ0 hε0.ne' J X q hc hPf κ a2 a3 a4
    rw [← hQ, ← hF] at e4
    rw [e3, mul_add, e4] at e1
    have e5 : 4 * ε / K ^ 2 = 4 * ε * k ^ 2 := hdiv2 _
    rw [e5, ← e1, add_sub_cancel_left]
    have hd := green_dual_add (hτ κ) (green_dual_finite δ (lenR (scaledFreq δ κ)) 1 _
      (green_block_finite hcfin κ))
    refine (g3 _ _ hbE hd).trans ?_
    rw [hσ]
    refine mul_le_mul_of_nonneg_right ?_ hd.1
    have h1 := mul_le_mul_of_nonneg_left hlog (mul_nonneg hCG.le hu0.le)
    linarith
  -- the joint size of the errors
  have hτΛ : ∑ κ ∈ annulus N u δ, τ κ ^ 2 ≤
      Cd * (D * (1 + C₀) * u ^ 2 * (ε * k ^ 2 + ε * k * s + k * t)) ^ 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ => sq_nonneg _).trans hτs
  obtain ⟨hg0, hg18, hsep⟩ := green_gap (N := N) h16 hK12 hδ0 hside
  obtain ⟨Ua, hUa⟩ : ∃ x, x = u ^ |ℓ₀| := ⟨_, rfl⟩
  have hU0 : u ^ ℓ₀ ≤ Ua := hUa ▸ Real.rpow_le_rpow_of_exponent_le hu1 (le_abs_self _)
  have hU1 : 1 ≤ u ^ ℓ₁ := Real.one_le_rpow hu1 hℓ₁
  have hU2 : 1 ≤ u ^ ℓ₂ := Real.one_le_rpow hu1 hℓ₂
  have hUa1 : 1 ≤ Ua := hUa ▸ Real.one_le_rpow hu1 (abs_nonneg _)
  have hσΛ : ∑ κ ∈ annulus N u δ, σ κ ^ 2 ≤
      (Cq * (Ua * u ^ ℓ₁ * u ^ ℓ₂ * (ε * k ^ 2))) ^ 2 := by
    have h1 := hcomm N δ _ _ _ _ hδ0 hδ1 hg0 cf hcf (annulus N u δ)
      (upSet N δ (1 + 3 / (2 * u))) hsep w hwf hup hlb
    have h2 : ∑ κ ∈ annulus N u δ, σ κ ^ 2 =
        ∑ κ ∈ annulus N u δ, l2Sq δ 1 (block (pairComm δ cf w) κ) :=
      Finset.sum_congr rfl fun κ _ => by rw [hσ]; exact Real.sq_sqrt (green_l2_nonneg _ _ _)
    rw [h2]
    refine h1.trans ?_
    rw [hdiv, hdiv, hCq]
    refine green_comm_size hCc.le hC₀ hC₁.le hC₂.le (Real.rpow_pos_of_pos hu0 _).le hU0 hU1 hU2
      hε0.le hk0 hkε ?_ (by positivity)
    have h3 := mul_le_mul_of_nonneg_left hg18 (show 0 ≤ k ^ 3 by positivity)
    refine le_trans (le_of_eq ?_) h3
    rw [hk]
    field_simp
  obtain ⟨W, hW⟩ : ∃ W, W = ε * k ^ 2 + ε * k * S + k * T := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  refine (green_total (annulus N u δ) (G := 3 * CG * u ^ 2) (Cd := Cd) (fun _ _ => norm_nonneg _)
    (by positivity) hCd.le hEd.1 (by positivity) hone hτΛ hσΛ le_rfl).trans ?_
  have hTb : D * (1 + C₀) * u ^ 2 * (ε * k ^ 2 + ε * k * s + k * t) ≤ Dt * u ^ 2 * W := by
    have h1 : ε * k ^ 2 + ε * k * s + k * t ≤ (1 + ci) * W := by
      have g1 := mul_le_mul_of_nonneg_left hsS (show 0 ≤ ε * k by positivity)
      have g2 := mul_le_mul_of_nonneg_left htT hk0.le
      have g3 : 0 ≤ ci * (ε * k ^ 2 + k * T) + ε * k * S := by positivity
      rw [hW]
      linarith
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_)
    rw [hDt, abs_of_nonneg hC₀]
    ring
  have hYb : Cq * (Ua * u ^ ℓ₁ * u ^ ℓ₂ * (ε * k ^ 2)) ≤ Cq * (Ua * u ^ ℓ₁ * u ^ ℓ₂) * W := by
    have h1 : ε * k ^ 2 ≤ W := by
      have : 0 ≤ ε * k * S + k * T := by positivity
      rw [hW]
      linarith
    rw [mul_assoc Cq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) hCq0.le
  have hℓ : u ^ (|ℓ₀| + ℓ₁ + ℓ₂ + 4) = Ua * u ^ ℓ₁ * u ^ ℓ₂ * u ^ 4 := by
    rw [Real.rpow_add hu0, Real.rpow_add hu0, Real.rpow_add hu0, hUa]
    congr 1
    exact_mod_cast Real.rpow_natCast u 4
  obtain ⟨V, hV⟩ : ∃ V, V = Ua * u ^ ℓ₁ * u ^ ℓ₂ := ⟨_, rfl⟩
  have hV1 : 1 ≤ V := by
    rw [hV]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hUa1 hU1) hU2
  have hT' : T = Real.sqrt (h1Sq δ 1 0 fun n => a n - harmPoly J q (latPt δ n)) := by
    rw [hT, hQ]
  rw [← hS, ← hT', hdiv2, hdiv, hdiv, one_mul, ← hW, hℓ, ← hV]
  rw [← hV] at hYb
  have hu21 : 1 ≤ u ^ 2 := one_le_pow₀ hu1
  have f1 : Dt * u ^ 2 * W ≤ Dt * (V * u ^ 2) * W := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hDt0.le) hW0
    exact le_mul_of_one_le_left (by positivity) hV1
  have f2 : Cq * V * W ≤ Cq * (V * u ^ 2) * W := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hCq0.le) hW0
    exact le_mul_of_one_le_right (by linarith) hu21
  have f3 := add_le_add (mul_le_mul_of_nonneg_left (hTb.trans f1)
    (show 0 ≤ 1 + Cd by positivity)) (hYb.trans f2)
  have f4 := mul_le_mul_of_nonneg_left f3 (show 0 ≤ 3 * CG * u ^ 2 * 2 by positivity)
  refine le_trans (le_of_eq ?_) (f4.trans (le_of_eq ?_))
  · ring
  · ring

end AndersonEdge.Chart
