module

public import AndersonEdge.Chart.Interp
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Gamma

/-!
# The basis of normalized powers, §27.3

The harmonic powers (27.6) [eq:P15] and their sampling on the mesh `δ ℤ²`, and the notation for
families of harmonic polynomials on the low frequencies, (27.7) [eq:P16].
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff Topology

noncomputable section

namespace AndersonEdge.Chart

/-- `d_j`, `d_j² = 2π (2j+1)! / 2^(2j+2)`, (27.6) [eq:P15]. -/
def powNorm (j : ℕ) : ℝ := Real.sqrt (2 * Real.pi * (2 * j + 1).factorial / 2 ^ (2 * j + 2))

/-- The normalized power (27.6) [eq:P15] of angular order `l`: `(b₁ + i b₂)^l / d_l` for `0 ≤ l` and
`(b₁ - i b₂)^|l| / d_|l|` for `l < 0`. -/
def hpow (l : ℤ) (z : ℂ) : ℂ :=
  (if 0 ≤ l then z else star z) ^ l.natAbs / (powNorm l.natAbs : ℂ)

/-- The harmonic polynomial of degree at most `J` with coefficients `c`. -/
def harmPoly (J : ℕ) (c : ℤ → ℂ) (z : ℂ) : ℂ := ∑ l ∈ Finset.Icc (-(J : ℤ)) J, c l * hpow l z

/-- The squared norm of the coefficients. -/
def coefSq (J : ℕ) (c : ℤ → ℂ) : ℝ := ∑ l ∈ Finset.Icc (-(J : ℤ)) J, ‖c l‖ ^ 2

/-- `J = ⌊100 U⌋`, §27.3 [sub:modes-3]. -/
def parDeg (A u : ℝ) : ℕ := ⌊100 * parCut A u⌋₊

section Pair

variable {N : ℕ} [NeZero N]

/-- The low frequencies `|k| < L`, `k = 2 π κ`, §27.3 [sub:modes-3]. -/
def lowSet (N : ℕ) [NeZero N] (u B : ℝ) : Finset (Site N) :=
  Finset.univ.filter fun κ => 2 * Real.pi * lenZ (lift κ) < parL u B

/-- Coefficients of a family of even harmonic polynomials on the low frequencies,
(27.7) [eq:P16]. -/
def LowCoef (u B : ℝ) (c : Site N → ℤ → ℂ) : Prop :=
  (∀ κ ∉ lowSet N u B, ∀ l, c κ l = 0) ∧ ∀ κ l, Odd l → c κ l = 0

/-- The squared diagonal norm `h² Σ_x |w(x, x)|²` of (27.1) [eq:P10]. -/
def diagSq (w : Site N → Plane → ℂ) : ℝ := ((N : ℝ) ^ 2)⁻¹ * ∑ x, ‖w x 0‖ ^ 2

/-- The difference of a block and a sampled harmonic polynomial. -/
def lowErr (δ : ℝ) (J : ℕ) (w : Site N → Plane → ℂ) (c : Site N → ℤ → ℂ) (κ : Site N) (n : Plane) :
    ℂ :=
  block w κ n - harmPoly J (c κ) (latPt δ n)

end Pair

/-! ### Radial integrals -/

private lemma powers_norm_pos (j : ℕ) : 0 < powNorm j := Real.sqrt_pos.2 (by positivity)

private lemma powers_norm_sq (j : ℕ) :
    powNorm j ^ 2 = 2 * Real.pi * (2 * j + 1).factorial / 2 ^ (2 * j + 2) :=
  Real.sq_sqrt (by positivity)

private lemma powers_radial (n : ℕ) :
    ∫ r in Set.Ioi (0 : ℝ), r ^ n * Real.exp (-(2 * r)) = n.factorial / 2 ^ (n + 1) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := n) (b := 2) one_pos
    (by have := n.cast_nonneg (α := ℝ); linarith) two_pos
  simp only [Real.rpow_natCast, Real.rpow_one, div_one, neg_mul] at h
  rw [h, Real.Gamma_nat_eq_factorial, Real.rpow_neg two_pos.le,
    show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  ring

private lemma powers_radial_integrable (n : ℕ) :
    IntegrableOn (fun r : ℝ => r ^ n * Real.exp (-(2 * r))) (Set.Ioi 0) :=
  Integrable.of_integral_ne_zero (by rw [powers_radial]; positivity)

private lemma powers_radial_lintegral (n : ℕ) :
    ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ n * Real.exp (-(2 * r))) =
      ENNReal.ofReal (n.factorial / 2 ^ (n + 1)) := by
  rw [← powers_radial n, ofReal_integral_eq_lintegral_ofReal (powers_radial_integrable n)]
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun r hr => ?_)
  have : (0 : ℝ) < r := hr
  positivity

private lemma powers_plane_integrable (n : ℕ) :
    Integrable (fun z : ℂ => ‖z‖ ^ n * Real.exp (-(2 * ‖z‖))) := by
  refine Integrable.of_integral_ne_zero ?_
  have h := Complex.integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := n) (b := 2) le_rfl
    (by have := n.cast_nonneg (α := ℝ); linarith) two_pos
  simp only [Real.rpow_natCast, Real.rpow_one, neg_mul] at h
  rw [h]
  have : 0 < Real.Gamma (((n : ℝ) + 2) / 1) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-! ### Orthonormality -/

private lemma powers_hpow_norm (l : ℤ) (z : ℂ) :
    ‖hpow l z‖ = ‖z‖ ^ l.natAbs / powNorm l.natAbs := by
  unfold hpow
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (powers_norm_pos _).le]
  split_ifs <;> simp

private lemma powers_polar (p : ℝ × ℝ) :
    Complex.polarCoord.symm p = p.1 * Complex.exp (p.2 * Complex.I) := by
  rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]

private lemma powers_hpow_polar (l : ℤ) (r θ : ℝ) :
    hpow l (r * Complex.exp (θ * Complex.I)) =
      r ^ l.natAbs * Complex.exp (l * θ * Complex.I) / powNorm l.natAbs := by
  unfold hpow
  split_ifs with h
  · have e : (l.natAbs : ℂ) = l := by
      have h2 : (l.natAbs : ℤ) = l := by omega
      have h3 := congrArg (Int.cast : ℤ → ℂ) h2
      rwa [Int.cast_natCast] at h3
    rw [mul_pow, ← Complex.exp_natCast_mul, e, ← mul_assoc]
  · have e : (l.natAbs : ℂ) = -l := by
      have h2 : (l.natAbs : ℤ) = -l := by omega
      have h3 := congrArg (Int.cast : ℤ → ℂ) h2
      rwa [Int.cast_natCast, Int.cast_neg] at h3
    have hs : star ((r : ℂ) * Complex.exp (θ * Complex.I)) =
        r * Complex.exp (-(θ * Complex.I)) := by
      rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
      simp
    rw [hs, mul_pow, ← Complex.exp_natCast_mul, e]
    ring_nf

private lemma powers_angle (n : ℤ) :
    ∫ θ in Set.Ioo (-Real.pi) Real.pi, Complex.exp (n * θ * Complex.I) =
      if n = 0 then (2 * Real.pi : ℂ) else 0 := by
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  split_ifs with h
  · subst h
    simp [two_mul]
  · have hc : (n : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast h) Complex.I_ne_zero
    have e : ∀ θ : ℝ, Complex.exp (n * θ * Complex.I) = Complex.exp (n * Complex.I * θ) :=
      fun θ => by ring_nf
    have h2 : Complex.exp (n * Complex.I * (Real.pi : ℝ)) =
        Complex.exp (n * Complex.I * ((-Real.pi : ℝ))) := by
      rw [show (n : ℂ) * Complex.I * (Real.pi : ℝ) =
          n * Complex.I * ((-Real.pi : ℝ)) + n * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simp only [e]
    rw [integral_exp_mul_complex hc, h2, sub_self, zero_div]

private lemma powers_continuous_hpow (l : ℤ) : Continuous (hpow l) := by
  unfold hpow
  by_cases h : 0 ≤ l
  · simp only [ite_eq_left h]
    fun_prop
  · simp only [ite_eq_right h]
    fun_prop

/-- The powers are orthonormal in the weight `exp (-2 |b|)`, (27.6) [eq:P15]. -/
theorem hpow_orthonormal (l l' : ℤ) :
    Integrable (fun z : ℂ => star (hpow l z) * hpow l' z * (Real.exp (-(2 * ‖z‖)) : ℂ)) ∧
      ∫ z : ℂ, star (hpow l z) * hpow l' z * (Real.exp (-(2 * ‖z‖)) : ℂ) =
        if l = l' then 1 else 0 := by
  have hint : Integrable
      (fun z : ℂ => star (hpow l z) * hpow l' z * (Real.exp (-(2 * ‖z‖)) : ℂ)) := by
    refine ((powers_plane_integrable (l.natAbs + l'.natAbs)).div_const
      (powNorm l.natAbs * powNorm l'.natAbs)).mono' ?_ ?_
    · have h1 := powers_continuous_hpow l
      have h2 := powers_continuous_hpow l'
      exact Continuous.aestronglyMeasurable (by fun_prop)
    · refine Filter.Eventually.of_forall fun z => le_of_eq ?_
      rw [norm_mul, norm_mul, norm_star, powers_hpow_norm, powers_hpow_norm, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, pow_add]
      ring
  refine ⟨hint, ?_⟩
  set j := l.natAbs with hj
  set j' := l'.natAbs with hj'
  have hval : ∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
      p.1 • (star (hpow l (Complex.polarCoord.symm p)) * hpow l' (Complex.polarCoord.symm p) *
        (Real.exp (-(2 * ‖Complex.polarCoord.symm p‖)) : ℂ)) =
      ((p.1 ^ (j + j' + 1) * Real.exp (-(2 * p.1)) / (powNorm j * powNorm j') : ℝ) : ℂ) *
        Complex.exp (((l' - l : ℤ) : ℂ) * p.2 * Complex.I) := by
    rintro ⟨r, θ⟩ ⟨hr, -⟩
    have hr0 : (0 : ℝ) < r := hr
    have hn : ‖(r : ℂ) * Complex.exp (θ * Complex.I)‖ = r := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hr0.le]
    have hs : star (Complex.exp ((l : ℂ) * θ * Complex.I)) =
        Complex.exp (-((l : ℂ) * θ * Complex.I)) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      simp
    have he : Complex.exp (((l' - l : ℤ) : ℂ) * θ * Complex.I) =
        Complex.exp (-((l : ℂ) * θ * Complex.I)) * Complex.exp ((l' : ℂ) * θ * Complex.I) := by
      rw [← Complex.exp_add]
      push_cast
      ring_nf
    simp only [powers_polar, hn, powers_hpow_polar, ← hj, ← hj']
    rw [star_div₀, star_mul', star_pow, hs, he, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_ofReal, Complex.real_smul]
    push_cast
    ring
  rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target,
    setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hval,
    Measure.volume_eq_prod, setIntegral_prod_mul
      (fun r : ℝ => ((r ^ (j + j' + 1) * Real.exp (-(2 * r)) / (powNorm j * powNorm j') : ℝ) : ℂ))
      (fun θ : ℝ => Complex.exp (((l' - l : ℤ) : ℂ) * θ * Complex.I)), powers_angle]
  by_cases h : l = l'
  · subst h
    have hjj : j' = j := rfl
    rw [ite_eq_left (sub_self l), ite_eq_left rfl, hjj, integral_complex_ofReal, integral_div,
      powers_radial, show j + j + 1 = 2 * j + 1 by ring, show 2 * j + 1 + 1 = 2 * j + 2 by ring,
      ← sq, powers_norm_sq]
    have hf : (((2 * j + 1).factorial : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero _
    have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    field_simp
  · rw [ite_eq_right (sub_ne_zero.2 (Ne.symm h)), ite_eq_right h, mul_zero]

/-! ### Derivatives -/

private lemma powers_norm_iteratedFDeriv_pow (j k : ℕ) (z : ℂ) :
    ‖iteratedFDeriv ℝ k (fun w : ℂ => w ^ j) z‖ = j.descFactorial k * ‖z‖ ^ (j - k) := by
  have h : ContDiffAt ℂ k (fun w : ℂ => w ^ j) z := (contDiff_id.pow j).contDiffAt
  rw [← h.restrictScalars_iteratedFDeriv, Function.comp_apply,
    ContinuousMultilinearMap.norm_restrictScalars, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    iteratedDeriv_pow, norm_mul, norm_pow, Complex.norm_natCast]

private lemma powers_norm_iteratedFDeriv_conj (j k : ℕ) (z : ℂ) :
    ‖iteratedFDeriv ℝ k (fun w : ℂ => (star w) ^ j) z‖ = j.descFactorial k * ‖z‖ ^ (j - k) := by
  have e : (fun w : ℂ => (star w) ^ j) = (fun w => w ^ j) ∘ Complex.conjLIE := by
    funext w
    simp
  rw [e, Complex.conjLIE.norm_iteratedFDeriv_comp_right, powers_norm_iteratedFDeriv_pow,
    Complex.conjLIE.norm_map]

private lemma powers_hpow_eq (l : ℤ) : hpow l = fun w => (powNorm l.natAbs)⁻¹ •
    (if 0 ≤ l then w else star w) ^ l.natAbs := by
  funext w
  rw [Complex.real_smul, Complex.ofReal_inv, inv_mul_eq_div, hpow]

private lemma powers_contDiff_base (l : ℤ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun w : ℂ => (if 0 ≤ l then w else star w) ^ l.natAbs) := by
  by_cases h : 0 ≤ l
  · simp only [ite_eq_left h]
    exact contDiff_id.pow _
  · simp only [ite_eq_right h]
    exact Complex.conjCLE.contDiff.pow _

private lemma powers_contDiff_hpow (l : ℤ) {n : WithTop ℕ∞} : ContDiff ℝ n (hpow l) := by
  rw [powers_hpow_eq]
  exact (powers_contDiff_base l).const_smul _

private lemma powers_norm_iteratedFDeriv_hpow (l : ℤ) (k : ℕ) (z : ℂ) :
    ‖iteratedFDeriv ℝ k (hpow l) z‖ =
      l.natAbs.descFactorial k * ‖z‖ ^ (l.natAbs - k) / powNorm l.natAbs := by
  rw [powers_hpow_eq, iteratedFDeriv_const_smul_apply' (powers_contDiff_base l).contDiffAt,
    norm_smul, norm_inv, Real.norm_of_nonneg (powers_norm_pos _).le, inv_mul_eq_div]
  congr 1
  by_cases h : 0 ≤ l
  · simp only [ite_eq_left h]
    exact powers_norm_iteratedFDeriv_pow _ _ _
  · simp only [ite_eq_right h]
    exact powers_norm_iteratedFDeriv_conj _ _ _

private lemma powers_contDiff_harm (J : ℕ) (c : ℤ → ℂ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (harmPoly J c) := by
  unfold harmPoly
  exact ContDiff.sum fun l _ => contDiff_const.mul (powers_contDiff_hpow l)

private lemma powers_norm_iteratedFDeriv_harm (J : ℕ) (c : ℤ → ℂ) (k : ℕ) (z : ℂ) :
    ‖iteratedFDeriv ℝ k (harmPoly J c) z‖ ≤ ∑ l ∈ Finset.Icc (-(J : ℤ)) J,
      ‖c l‖ * (l.natAbs.descFactorial k * ‖z‖ ^ (l.natAbs - k) / powNorm l.natAbs) := by
  have e : harmPoly J c = fun w => ∑ l ∈ Finset.Icc (-(J : ℤ)) J, c l • hpow l w := rfl
  rw [e, iteratedFDeriv_fun_sum_apply
    (fun l _ => ((powers_contDiff_hpow l).const_smul (c l)).contDiffAt)]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [iteratedFDeriv_const_smul_apply' (powers_contDiff_hpow l).contDiffAt, norm_smul,
    powers_norm_iteratedFDeriv_hpow]

/-! ### Factorials and the weight -/

private lemma powers_planeW_le (z : ℂ) : planeW z ≤ Real.exp (-‖z‖) := by
  unfold planeW
  exact Real.exp_le_exp.2 (neg_le_neg (Real.le_sqrt_of_sq_le (by linarith)))

private lemma powers_le_planeW (z : ℂ) : Real.exp (-‖z‖ - 1) ≤ planeW z := by
  unfold planeW
  refine Real.exp_le_exp.2 ?_
  have : Real.sqrt (1 + ‖z‖ ^ 2) ≤ ‖z‖ + 1 :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [norm_nonneg z]⟩
  linarith

private lemma powers_planeW_pos (z : ℂ) : 0 < planeW z := Real.exp_pos _

private lemma powers_coefSq_nonneg (J : ℕ) (c : ℤ → ℂ) : 0 ≤ coefSq J c :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma powers_card (J : ℕ) : (Finset.Icc (-(J : ℤ)) J).card = 2 * J + 1 := by
  rw [Int.card_Icc]
  omega

/-! ### Second norms of the majorants -/

/-- The majorant of the derivatives of order `k` within distance two of the circle of radius `r`. -/
local notation "maj[" J ", " c ", " k ", " r "]" =>
  Finset.sum (Finset.Icc (-((J : ℕ) : ℤ)) ((J : ℕ) : ℤ)) fun l : ℤ =>
    ‖(c : ℤ → ℂ) l‖ * ((Nat.descFactorial (Int.natAbs l) k : ℝ) *
      ((r : ℝ) + 2) ^ (Int.natAbs l - k) / powNorm (Int.natAbs l))

private lemma powers_maj_nonneg (J k : ℕ) (c : ℤ → ℂ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ maj[J, c, k, r] :=
  Finset.sum_nonneg fun l _ => mul_nonneg (norm_nonneg _)
    (div_nonneg (by positivity) (powers_norm_pos _).le)

private lemma powers_le_maj (J k : ℕ) (c : ℤ → ℂ) {r : ℝ} {w : ℂ} (hw : ‖w‖ ≤ r + 2) :
    ‖iteratedFDeriv ℝ k (harmPoly J c) w‖ ≤ maj[J, c, k, r] := by
  refine (powers_norm_iteratedFDeriv_harm J c k w).trans (Finset.sum_le_sum fun l _ => ?_)
  have := powers_norm_pos l.natAbs
  gcongr

private lemma powers_desc (j k : ℕ) (h : k ≤ j) :
    j.descFactorial k ^ 2 * (2 * (j - k) + 1).factorial ≤ (2 * j + 1).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine le_trans ?_ (ih (by omega))
    obtain ⟨m, hm⟩ : ∃ m, j - k = m + 1 := ⟨j - k - 1, by omega⟩
    have hm' : j - (k + 1) = m := by omega
    have h2 : (m + 1) ^ 2 ≤ (2 * m + 1 + 1 + 1) * (2 * m + 1 + 1) := by nlinarith
    rw [Nat.descFactorial_succ, hm', hm, mul_pow,
      show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by ring, Nat.factorial_succ (2 * m + 1 + 1),
      Nat.factorial_succ (2 * m + 1)]
    calc (m + 1) ^ 2 * j.descFactorial k ^ 2 * (2 * m + 1).factorial
        = j.descFactorial k ^ 2 * ((m + 1) ^ 2 * (2 * m + 1).factorial) := by ring
      _ ≤ j.descFactorial k ^ 2 *
          (((2 * m + 1 + 1 + 1) * (2 * m + 1 + 1)) * (2 * m + 1).factorial) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2)
      _ = _ := by ring

private lemma powers_desc_norm (j k : ℕ) (h : k ≤ j) :
    (j.descFactorial k : ℝ) ^ 2 * powNorm (j - k) ^ 2 ≤ 4 ^ k * powNorm j ^ 2 := by
  have hd : (j.descFactorial k : ℝ) ^ 2 * (2 * (j - k) + 1).factorial ≤
      (2 * j + 1).factorial := by
    exact_mod_cast powers_desc j k h
  obtain ⟨m, rfl⟩ : ∃ m, j = m + k := ⟨j - k, by omega⟩
  rw [Nat.add_sub_cancel] at hd ⊢
  have e : (2 : ℝ) ^ (2 * (m + k) + 2) = 2 ^ (2 * m + 2) * 4 ^ k := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
    ring_nf
  have key : (4 : ℝ) ^ k * (2 * Real.pi * (2 * (m + k) + 1).factorial /
      (2 ^ (2 * m + 2) * 4 ^ k)) =
      2 * Real.pi * (2 * (m + k) + 1).factorial / 2 ^ (2 * m + 2) := by
    field_simp
  rw [powers_norm_sq, powers_norm_sq, e, key, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  calc ((m + k).descFactorial k : ℝ) ^ 2 * (2 * Real.pi * (2 * m + 1).factorial)
      = 2 * Real.pi * (((m + k).descFactorial k : ℝ) ^ 2 * (2 * m + 1).factorial) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)

private lemma powers_lintegral_shift (g : ℝ → ENNReal) :
    ∫⁻ r in Set.Ioi (0 : ℝ), g (r + 2) ≤ ∫⁻ r in Set.Ioi (0 : ℝ), g r := by
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi,
    ← lintegral_add_right_eq_self (Set.indicator (Set.Ioi 0) g) 2]
  refine lintegral_mono fun r => ?_
  by_cases hr : r ∈ Set.Ioi (0 : ℝ)
  · have h2 : r + 2 ∈ Set.Ioi (0 : ℝ) := by
      simp only [Set.mem_Ioi] at hr ⊢
      linarith
    rw [Set.indicator_of_mem hr, Set.indicator_of_mem h2]
  · rw [Set.indicator_of_notMem hr]
    exact zero_le

private lemma powers_shift_bound (m : ℕ) :
    ∫⁻ z : ℂ, ENNReal.ofReal ((‖z‖ + 2) ^ (2 * m) * Real.exp (-(2 * ‖z‖))) ≤
      ENNReal.ofReal (Real.exp 4 * powNorm m ^ 2) := by
  have h1 : ∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal p.1 • ENNReal.ofReal ((‖Complex.polarCoord.symm p‖ + 2) ^ (2 * m) *
        Real.exp (-(2 * ‖Complex.polarCoord.symm p‖))) =
      ENNReal.ofReal (p.1 * ((p.1 + 2) ^ (2 * m) * Real.exp (-(2 * p.1)))) * 1 := by
    rintro p ⟨hp, -⟩
    have hp0 : (0 : ℝ) < p.1 := hp
    rw [Complex.norm_polarCoord_symm, abs_of_pos hp0, smul_eq_mul, ← ENNReal.ofReal_mul hp0.le,
      mul_one]
  have h2 : ∫⁻ r in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (r * ((r + 2) ^ (2 * m) * Real.exp (-(2 * r)))) ≤
      ENNReal.ofReal (Real.exp 4) *
        ENNReal.ofReal ((2 * m + 1).factorial / 2 ^ (2 * m + 1 + 1)) := by
    have h3 : ∀ r ∈ Set.Ioi (0 : ℝ),
        ENNReal.ofReal (r * ((r + 2) ^ (2 * m) * Real.exp (-(2 * r)))) ≤
        ENNReal.ofReal (Real.exp 4) *
          ENNReal.ofReal ((r + 2) ^ (2 * m + 1) * Real.exp (-(2 * (r + 2)))) := by
      intro r hr
      have hr0 : (0 : ℝ) < r := hr
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      have e : Real.exp 4 * Real.exp (-(2 * (r + 2))) = Real.exp (-(2 * r)) := by
        rw [← Real.exp_add]
        ring_nf
      have : r * (r + 2) ^ (2 * m) ≤ (r + 2) ^ (2 * m + 1) := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      calc r * ((r + 2) ^ (2 * m) * Real.exp (-(2 * r)))
          = (r * (r + 2) ^ (2 * m)) * Real.exp (-(2 * r)) := by ring
        _ ≤ (r + 2) ^ (2 * m + 1) * Real.exp (-(2 * r)) :=
            mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
        _ = _ := by
            rw [← e]
            ring
    refine (setLIntegral_mono' measurableSet_Ioi h3).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← powers_radial_lintegral]
    exact mul_le_mul_right (powers_lintegral_shift
      (fun s => ENNReal.ofReal (s ^ (2 * m + 1) * Real.exp (-(2 * s))))) _
  rw [← Complex.lintegral_comp_polarCoord_symm, polarCoord_target,
    setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) h1,
    Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_mul (f := fun r : ℝ =>
      ENNReal.ofReal (r * ((r + 2) ^ (2 * m) * Real.exp (-(2 * r)))))
      (g := fun _ : ℝ => 1) (by fun_prop) aemeasurable_const,
    setLIntegral_one, Real.volume_Ioo]
  refine (mul_le_mul_left h2 _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
    powers_norm_sq, show 2 * m + 1 + 1 = 2 * m + 2 by ring]
  congr 1
  ring

private lemma powers_mode_int (j k : ℕ) :
    ∫⁻ z : ℂ, ENNReal.ofReal ((Real.exp (-‖z‖) *
        (j.descFactorial k * (‖z‖ + 2) ^ (j - k) / powNorm j)) ^ 2) ≤
      ENNReal.ofReal (Real.exp 4 * 4 ^ k) := by
  rcases le_or_gt k j with hk | hk
  · have e : ∀ z : ℂ, ENNReal.ofReal ((Real.exp (-‖z‖) *
        (j.descFactorial k * (‖z‖ + 2) ^ (j - k) / powNorm j)) ^ 2) =
        ENNReal.ofReal ((j.descFactorial k / powNorm j) ^ 2) *
          ENNReal.ofReal ((‖z‖ + 2) ^ (2 * (j - k)) * Real.exp (-(2 * ‖z‖))) := by
      intro z
      rw [← ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1
      have h2 : Real.exp (-(2 * ‖z‖)) = Real.exp (-‖z‖) ^ 2 := by
        rw [sq, ← Real.exp_add]
        ring_nf
      rw [h2, pow_mul']
      ring
    simp only [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right (powers_shift_bound (j - k)) _).trans ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := powers_desc_norm j k hk
    have hp := powers_norm_pos j
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h (Real.exp_pos 4).le]
  · have e : ∀ z : ℂ, ENNReal.ofReal ((Real.exp (-‖z‖) *
        (j.descFactorial k * (‖z‖ + 2) ^ (j - k) / powNorm j)) ^ 2) = 0 := by
      intro z
      rw [Nat.descFactorial_of_lt hk]
      simp
    simp only [e, lintegral_zero]
    exact zero_le

private lemma powers_maj_int (J k : ℕ) (c : ℤ → ℂ) :
    ∫⁻ z : ℂ, ENNReal.ofReal ((Real.exp (-‖z‖) * maj[J, c, k, ‖z‖]) ^ 2) ≤
      ENNReal.ofReal ((2 * J + 1) * Real.exp 4 * 4 ^ k * coefSq J c) := by
  have hV := powers_coefSq_nonneg J c
  set f : ℤ → ℂ → ℝ := fun l z => Real.exp (-‖z‖) *
    ((l.natAbs.descFactorial k : ℝ) * (‖z‖ + 2) ^ (l.natAbs - k) / powNorm l.natAbs) with hf
  have hpt : ∀ z : ℂ, ENNReal.ofReal ((Real.exp (-‖z‖) * maj[J, c, k, ‖z‖]) ^ 2) ≤
      ENNReal.ofReal (coefSq J c) *
        ∑ l ∈ Finset.Icc (-(J : ℤ)) J, ENNReal.ofReal (f l z ^ 2) := by
    intro z
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _), ← ENNReal.ofReal_mul hV]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : Real.exp (-‖z‖) * maj[J, c, k, ‖z‖] =
        ∑ l ∈ Finset.Icc (-(J : ℤ)) J, ‖c l‖ * f l z := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => mul_left_comm _ _ _
    rw [e]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hm : ∀ l : ℤ, Measurable fun z => ENNReal.ofReal (f l z ^ 2) := by
    intro l
    simp only [hf]
    fun_prop
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ (fun l _ => hm l)]
  refine (mul_le_mul_right (Finset.sum_le_sum fun l _ => powers_mode_int l.natAbs k) _).trans
    (le_of_eq ?_)
  rw [Finset.sum_const, powers_card, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hV]
  congr 1
  push_cast
  ring

/-! ### Interpolation -/

private lemma powers_latPt_norm (δ : ℝ) (n : Plane) :
    ‖latPt δ n‖ ^ 2 = (δ * lenZ n) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, mul_pow, lenZ, Real.sq_sqrt (by positivity)]
  simp only [latPt]
  ring

private lemma powers_wgt (δ : ℝ) (n : Plane) : wgt δ n = planeW (latPt δ n) := by
  simp only [wgt, planeW, powers_latPt_norm]

private lemma powers_two_dirs {e₁ e₂ : ℂ} (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (x y : ℝ) :
    ‖x • e₁ + y • e₂‖ ≤ |x| + |y| := by
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_smul, norm_smul, h₁, h₂, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]

private lemma powers_taylor {P : ℂ → ℂ} (hP : ContDiff ℝ 2 P) {δ M s t : ℝ} (hδ : 0 < δ)
    {z a e₁ e₂ : ℂ} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (hs : 0 ≤ s) (hs1 : s ≤ 1) (ht : 0 ≤ t)
    (ht1 : t ≤ 1) (hz : z = a + (s * δ) • e₁ + (t * δ) • e₂)
    (hM : ∀ w ∈ Metric.closedBall z (2 * δ), ‖iteratedFDeriv ℝ 2 P w‖ ≤ M) :
    ‖P z - (P a + s • (P (a + δ • e₁) - P a) +
        t • (P (a + δ • e₁ + δ • e₂) - P (a + δ • e₁)))‖ ≤ 8 * δ ^ 2 * M ∧
      ‖fderiv ℝ P z e₁ - δ⁻¹ • (P (a + δ • e₁) - P a)‖ ≤ 2 * δ * M ∧
      ‖fderiv ℝ P z e₂ - δ⁻¹ • (P (a + δ • e₁ + δ • e₂) - P (a + δ • e₁))‖ ≤ 2 * δ * M := by
  set b := a + δ • e₁ with hb
  set c := b + δ • e₂ with hc
  set D := fderiv ℝ P z with hD
  have hz0 : z ∈ Metric.closedBall z (2 * δ) := Metric.mem_closedBall_self (by positivity)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM z hz0)
  have hsδ : 0 ≤ s * δ := mul_nonneg hs hδ.le
  have htδ : 0 ≤ t * δ := mul_nonneg ht hδ.le
  have hsδ1 : s * δ ≤ δ := mul_le_of_le_one_left hδ.le hs1
  have htδ1 : t * δ ≤ δ := mul_le_of_le_one_left hδ.le ht1
  have haz : ‖a - z‖ ≤ 2 * δ := by
    have e : a - z = (-(s * δ)) • e₁ + (-(t * δ)) • e₂ := by
      rw [hz]
      module
    rw [e]
    refine (powers_two_dirs he₁ he₂ _ _).trans ?_
    rw [abs_neg, abs_neg, abs_of_nonneg hsδ, abs_of_nonneg htδ]
    linarith
  have hbz : ‖b - z‖ ≤ 2 * δ := by
    have e : b - z = (δ - s * δ) • e₁ + (-(t * δ)) • e₂ := by
      rw [hz, hb]
      module
    rw [e]
    refine (powers_two_dirs he₁ he₂ _ _).trans ?_
    rw [abs_neg, abs_of_nonneg (by linarith : 0 ≤ δ - s * δ), abs_of_nonneg htδ]
    linarith
  have hcz : ‖c - z‖ ≤ 2 * δ := by
    have e : c - z = (δ - s * δ) • e₁ + (δ - t * δ) • e₂ := by
      rw [hz, hc, hb]
      module
    rw [e]
    refine (powers_two_dirs he₁ he₂ _ _).trans ?_
    rw [abs_of_nonneg (by linarith : 0 ≤ δ - s * δ), abs_of_nonneg (by linarith : 0 ≤ δ - t * δ)]
    linarith
  have ha' : a ∈ Metric.closedBall z (2 * δ) := by rwa [Metric.mem_closedBall, dist_eq_norm]
  have hb' : b ∈ Metric.closedBall z (2 * δ) := by rwa [Metric.mem_closedBall, dist_eq_norm]
  have hc' : c ∈ Metric.closedBall z (2 * δ) := by rwa [Metric.mem_closedBall, dist_eq_norm]
  have hd1 : Differentiable ℝ P := hP.differentiable two_ne_zero
  have hd2 : Differentiable ℝ (fderiv ℝ P) :=
    (hP.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hDw : ∀ w ∈ Metric.closedBall z (2 * δ), ‖fderiv ℝ P w - D‖ ≤ 2 * δ * M := by
    intro w hw
    have h2 : ∀ x ∈ Metric.closedBall z (2 * δ), ‖fderiv ℝ (fderiv ℝ P) x‖ ≤ M := by
      intro x hx
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
      exact hM x hx
    have h3 := (convex_closedBall z (2 * δ)).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ) (f := fderiv ℝ P) (fun x _ => hd2 x) h2 hz0 hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    exact h3.trans ((mul_le_mul_of_nonneg_left hw hM0).trans (le_of_eq (by ring)))
  have hg : ∀ x ∈ Metric.closedBall z (2 * δ), ∀ y ∈ Metric.closedBall z (2 * δ),
      ‖P y - P x - D (y - x)‖ ≤ 2 * δ * M * ‖y - x‖ := fun x hx y hy =>
    (convex_closedBall z (2 * δ)).norm_image_sub_le_of_norm_fderiv_le' (fun w _ => hd1 w)
      hDw hx hy
  have hba : b - a = δ • e₁ := by rw [hb, add_sub_cancel_left]
  have hcb : c - b = δ • e₂ := by rw [hc, add_sub_cancel_left]
  have hab : ‖b - a‖ = δ := by rw [hba, norm_smul, he₁, mul_one, Real.norm_of_nonneg hδ.le]
  have hbc : ‖c - b‖ = δ := by rw [hcb, norm_smul, he₂, mul_one, Real.norm_of_nonneg hδ.le]
  have h2δM : 0 ≤ 2 * δ * M := by positivity
  have hA : ‖P b - P a - δ • D e₁‖ ≤ 2 * δ * M * δ := by
    have := hg a ha' b hb'
    rwa [hab, hba, map_smul] at this
  have hC : ‖P c - P b - δ • D e₂‖ ≤ 2 * δ * M * δ := by
    have := hg b hb' c hc'
    rwa [hbc, hcb, map_smul] at this
  have hB : ‖P a - P z - D (a - z)‖ ≤ 2 * δ * M * (2 * δ) :=
    (hg z hz0 a ha').trans (mul_le_mul_of_nonneg_left haz h2δM)
  have hdiv : ∀ (v w : ℂ), ‖w - δ • v‖ ≤ 2 * δ * M * δ → ‖v - δ⁻¹ • w‖ ≤ 2 * δ * M := by
    intro v w h
    have e : v - δ⁻¹ • w = -(δ⁻¹ • (w - δ • v)) := by
      rw [smul_sub, inv_smul_smul₀ hδ.ne']
      abel
    rw [e, norm_neg, norm_smul, norm_inv, Real.norm_of_nonneg hδ.le, inv_mul_le_iff₀ hδ,
      mul_comm δ]
    exact h
  refine ⟨?_, hdiv _ _ hA, hdiv _ _ hC⟩
  have hDz : D (a - z) + s • (δ • D e₁) + t • (δ • D e₂) = 0 := by
    have e : (a - z) + s • (δ • e₁) + t • (δ • e₂) = 0 := by
      rw [hz]
      module
    have := congrArg D e
    simpa only [map_add, map_smul, map_zero] using this
  have key : P z - (P a + s • (P b - P a) + t • (P c - P b)) =
      -((P a - P z - D (a - z)) + s • (P b - P a - δ • D e₁) + t • (P c - P b - δ • D e₂)) := by
    have e : (P a - P z - D (a - z)) + s • (P b - P a - δ • D e₁) +
        t • (P c - P b - δ • D e₂) =
        (P a - P z + s • (P b - P a) + t • (P c - P b)) -
          (D (a - z) + s • (δ • D e₁) + t • (δ • D e₂)) := by
      simp only [smul_sub]
      abel
    rw [e, hDz, sub_zero]
    abel
  rw [key, norm_neg]
  refine (norm_add₃_le).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]
  have h1 := (mul_le_of_le_one_left (norm_nonneg (P b - P a - δ • D e₁)) hs1).trans hA
  have h2 := (mul_le_of_le_one_left (norm_nonneg (P c - P b - δ • D e₂)) ht1).trans hC
  have e : 8 * δ ^ 2 * M = 2 * δ * M * (2 * δ) + 2 * δ * M * δ + 2 * δ * M * δ := by ring
  linarith

private lemma powers_hasFDerivAt_affine (A u v : ℂ) (δ i j : ℝ) (z : ℂ) :
    HasFDerivAt (fun w : ℂ => A + (w.re / δ - i) • u + (w.im / δ - j) • v)
      ((δ⁻¹ • Complex.reCLM).smulRight u + (δ⁻¹ • Complex.imCLM).smulRight v) z := by
  have h1 : HasFDerivAt (fun w : ℂ => w.re / δ - i) (δ⁻¹ • Complex.reCLM) z := by
    simp only [div_eq_inv_mul]
    exact (Complex.reCLM.hasFDerivAt.const_mul δ⁻¹).sub_const i
  have h2 : HasFDerivAt (fun w : ℂ => w.im / δ - j) (δ⁻¹ • Complex.imCLM) z := by
    simp only [div_eq_inv_mul]
    exact (Complex.imCLM.hasFDerivAt.const_mul δ⁻¹).sub_const j
  exact ((h1.smul_const u).const_add A).add (h2.smul_const v)

private lemma powers_err {P : ℂ → ℂ} (hP : ContDiff ℝ 2 P) {δ M : ℝ} (hδ : 0 < δ) {z : ℂ}
    (hre : ∀ n : ℤ, z.re ≠ δ * n) (him : ∀ n : ℤ, z.im ≠ δ * n)
    (hdg : ∀ n : ℤ, z.re - z.im ≠ δ * n)
    (hM : ∀ w ∈ Metric.closedBall z (2 * δ), ‖iteratedFDeriv ℝ 2 P w‖ ≤ M) :
    ∃ L : ℂ →L[ℝ] ℂ,
      HasFDerivAt (fun w => P w - interp δ (fun n => P (latPt δ n)) w) L z ∧
      ‖L 1‖ ≤ 2 * δ * M ∧ ‖L Complex.I‖ ≤ 2 * δ * M ∧
      ‖P z - interp δ (fun n => P (latPt δ n)) z‖ ≤ 8 * δ ^ 2 * M := by
  set F : Plane → ℂ := fun n => P (latPt δ n) with hF
  set i := ⌊z.re / δ⌋ with hi
  set j := ⌊z.im / δ⌋ with hj
  have strict : ∀ x : ℝ, (∀ n : ℤ, x ≠ δ * n) →
      (⌊x / δ⌋ : ℝ) < x / δ ∧ x / δ < ⌊x / δ⌋ + 1 := by
    intro x hx
    refine ⟨lt_of_le_of_ne (Int.floor_le _) fun h => ?_, Int.lt_floor_add_one _⟩
    exact hx _ (by rw [h]; field_simp)
  obtain ⟨hi1, hi2⟩ := strict z.re hre
  obtain ⟨hj1, hj2⟩ := strict z.im him
  rw [← hi] at hi1 hi2
  rw [← hj] at hj1 hj2
  have hne : z.re / δ - i ≠ z.im / δ - j := by
    intro h
    refine hdg (i - j) ?_
    have : (z.re - z.im) / δ = (i : ℝ) - j := by
      rw [sub_div]
      linarith
    rw [div_eq_iff hδ.ne'] at this
    push_cast
    linarith
  have c1 : Continuous fun w : ℂ => w.re / δ - i := by fun_prop
  have c2 : Continuous fun w : ℂ => w.im / δ - j := by fun_prop
  have hbox : ∀ᶠ w : ℂ in 𝓝 z, (0 < w.re / δ - i ∧ w.re / δ - i < 1) ∧
      (0 < w.im / δ - j ∧ w.im / δ - j < 1) := by
    refine ((c1.tendsto z).eventually (Ioo_mem_nhds (by linarith) (by linarith))).and
      ((c2.tendsto z).eventually (Ioo_mem_nhds (by linarith) (by linarith)))
  have hfl : ∀ w : ℂ, (0 < w.re / δ - i ∧ w.re / δ - i < 1) →
      (0 < w.im / δ - j ∧ w.im / δ - j < 1) → ⌊w.re / δ⌋ = i ∧ ⌊w.im / δ⌋ = j := by
    intro w h1 h2
    exact ⟨Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩,
      Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩⟩
  set a := latPt δ (i, j) with ha
  have n10 : latPt δ (i + 1, j) = a + δ • (1 : ℂ) := by
    apply Complex.ext <;> simp [ha, latPt, mul_add]
  have n01 : latPt δ (i, j + 1) = a + δ • Complex.I := by
    apply Complex.ext <;> simp [ha, latPt, mul_add]
  have n11 : latPt δ (i + 1, j + 1) = a + δ • (1 : ℂ) + δ • Complex.I := by
    apply Complex.ext <;> simp [ha, latPt, mul_add]
  have n11' : latPt δ (i + 1, j + 1) = a + δ • Complex.I + δ • (1 : ℂ) := by
    rw [n11]
    abel
  have hz : z = a + ((z.re / δ - i) * δ) • (1 : ℂ) + ((z.im / δ - j) * δ) • Complex.I := by
    have e1 : (z.re / δ - i) * δ = z.re - δ * i := by field_simp
    have e2 : (z.im / δ - j) * δ = z.im - δ * j := by field_simp
    rw [e1, e2]
    apply Complex.ext <;> simp [ha, latPt]
  have hz' : z = a + ((z.im / δ - j) * δ) • Complex.I + ((z.re / δ - i) * δ) • (1 : ℂ) :=
    hz.trans (add_right_comm _ _ _)
  have h1n : ‖(1 : ℂ)‖ = 1 := norm_one
  have hIn : ‖Complex.I‖ = 1 := Complex.norm_I
  have hPd : HasFDerivAt P (fderiv ℝ P z) z := (hP.differentiable two_ne_zero z).hasFDerivAt
  rcases lt_or_gt_of_ne hne with h | h
  · -- the upper triangle
    have hev : interp δ F =ᶠ[𝓝 z] fun w => F (i, j) +
        (w.im / δ - j) • (F (i, j + 1) - F (i, j)) +
        (w.re / δ - i) • (F (i + 1, j + 1) - F (i, j + 1)) := by
      have hlt : ∀ᶠ w : ℂ in 𝓝 z, w.re / δ - i < w.im / δ - j :=
        (isOpen_lt c1 c2).mem_nhds h
      filter_upwards [hbox, hlt] with w hw hw'
      obtain ⟨f1, f2⟩ := hfl w hw.1 hw.2
      unfold interp
      simp only [Int.fract, f1, f2]
      rw [ite_eq_right (not_le.2 hw'), Complex.real_smul, Complex.real_smul]
    have hA := (powers_hasFDerivAt_affine (F (i, j)) (F (i + 1, j + 1) - F (i, j + 1))
      (F (i, j + 1) - F (i, j)) δ i j z)
    have hA' : HasFDerivAt (interp δ F)
        ((δ⁻¹ • Complex.reCLM).smulRight (F (i + 1, j + 1) - F (i, j + 1)) +
          (δ⁻¹ • Complex.imCLM).smulRight (F (i, j + 1) - F (i, j))) z := by
      refine hA.congr_of_eventuallyEq (hev.trans (Filter.Eventually.of_forall fun w => ?_))
      exact add_right_comm _ _ _
    have T := powers_taylor hP hδ hIn h1n (s := z.im / δ - j) (t := z.re / δ - i)
      (by linarith) (by linarith) (by linarith) (by linarith) hz' hM
    rw [← n11', ← n01] at T
    refine ⟨_, hPd.sub hA', ?_, ?_, ?_⟩
    · simpa [hF, ha] using T.2.2
    · simpa [hF, ha] using T.2.1
    · rw [hev.eq_of_nhds]
      exact T.1
  · -- the lower triangle
    have hev : interp δ F =ᶠ[𝓝 z] fun w => F (i, j) +
        (w.re / δ - i) • (F (i + 1, j) - F (i, j)) +
        (w.im / δ - j) • (F (i + 1, j + 1) - F (i + 1, j)) := by
      have hlt : ∀ᶠ w : ℂ in 𝓝 z, w.im / δ - j < w.re / δ - i :=
        (isOpen_lt c2 c1).mem_nhds h
      filter_upwards [hbox, hlt] with w hw hw'
      obtain ⟨f1, f2⟩ := hfl w hw.1 hw.2
      unfold interp
      simp only [Int.fract, f1, f2]
      rw [ite_eq_left hw'.le, Complex.real_smul, Complex.real_smul]
    have hA' := (powers_hasFDerivAt_affine (F (i, j)) (F (i + 1, j) - F (i, j))
      (F (i + 1, j + 1) - F (i + 1, j)) δ i j z).congr_of_eventuallyEq hev
    have T := powers_taylor hP hδ h1n hIn (s := z.re / δ - i) (t := z.im / δ - j)
      (by linarith) (by linarith) (by linarith) (by linarith) hz hM
    rw [← n11, ← n10] at T
    refine ⟨_, hPd.sub hA', ?_, ?_, ?_⟩
    · simpa [hF, ha] using T.2.1
    · simpa [hF, ha] using T.2.2
    · rw [hev.eq_of_nhds]
      exact T.1

private lemma powers_ae_re (c : ℝ) : ∀ᵐ p : ℝ × ℝ, p.1 ≠ c := by
  rw [ae_iff]
  have e : {p : ℝ × ℝ | ¬p.1 ≠ c} = {c} ×ˢ Set.univ := by
    ext p
    simp
  rw [e, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

private lemma powers_ae_im (c : ℝ) : ∀ᵐ p : ℝ × ℝ, p.2 ≠ c := by
  rw [ae_iff]
  have e : {p : ℝ × ℝ | ¬p.2 ≠ c} = Set.univ ×ˢ {c} := by
    ext p
    simp
  rw [e, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

private lemma powers_ae_diag (c : ℝ) : ∀ᵐ p : ℝ × ℝ, p.1 - p.2 ≠ c := by
  rw [ae_iff]
  have e : {p : ℝ × ℝ | ¬p.1 - p.2 ≠ c} = {p : ℝ × ℝ | p.1 - p.2 = c} := by
    ext p
    simp
  have hm : MeasurableSet {p : ℝ × ℝ | p.1 - p.2 = c} :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  rw [e, Measure.volume_eq_prod, Measure.measure_prod_null hm]
  refine Filter.Eventually.of_forall fun x => ?_
  have e2 : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 - p.2 = c} = {x - c} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor <;> intro h <;> linarith
  simp [e2]

private lemma powers_ae_good (δ : ℝ) : ∀ᵐ z : ℂ, (∀ n : ℤ, z.re ≠ δ * n) ∧
    (∀ n : ℤ, z.im ≠ δ * n) ∧ (∀ n : ℤ, z.re - z.im ≠ δ * n) := by
  have h : ∀ᵐ p : ℝ × ℝ, (∀ n : ℤ, p.1 ≠ δ * n) ∧ (∀ n : ℤ, p.2 ≠ δ * n) ∧
      (∀ n : ℤ, p.1 - p.2 ≠ δ * n) :=
    (ae_all_iff.2 fun n => powers_ae_re _).and
      ((ae_all_iff.2 fun n => powers_ae_im _).and (ae_all_iff.2 fun n => powers_ae_diag _))
  exact Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving.ae h

private lemma powers_fderiv_planeW (w : ℂ) :
    ∃ D : ℂ →L[ℝ] ℝ, HasFDerivAt planeW D w ∧ ∀ h, |D h| ≤ planeW w * ‖h‖ := by
  have h0 : (0 : ℝ) < 1 + ‖w‖ ^ 2 := by positivity
  have h1 := ((hasStrictFDerivAt_norm_sq w).hasFDerivAt.const_add 1).sqrt h0.ne'
  set s := Real.sqrt (1 + ‖w‖ ^ 2) with hs
  have h2 : HasFDerivAt planeW
      (Real.exp (-s) • -((1 / (2 * s)) • (2 : ℕ) • (innerSL ℝ) w)) w :=
    h1.neg.exp
  refine ⟨_, h2, fun h => ?_⟩
  have hs0 : 0 < s := Real.sqrt_pos.2 h0
  have hws : ‖w‖ ≤ s := Real.le_sqrt_of_sq_le (by linarith)
  have hin : |inner ℝ w h| ≤ s * ‖h‖ :=
    (abs_real_inner_le_norm w h).trans (mul_le_mul_of_nonneg_right hws (norm_nonneg _))
  have e : (Real.exp (-s) • -((1 / (2 * s)) • (2 : ℕ) • (innerSL ℝ) w)) h =
      -(Real.exp (-s) * (inner ℝ w h / s)) := by
    simp only [smul_apply, neg_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul]
    push_cast
    field_simp
  rw [e, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _), abs_div, abs_of_pos hs0]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [div_le_iff₀ hs0, mul_comm ‖h‖]
  exact hin

private lemma powers_exp_le (k : ℕ) : Real.exp k ≤ 3 ^ k := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _

/-- A polynomial and the interpolant of its samples, after (27.6) [eq:P15]. -/
theorem harmPoly_interp_le : ∃ C ℓ : ℝ, 0 < C ∧ 0 ≤ ℓ ∧ ∀ (δ : ℝ) (J : ℕ) (c : ℤ → ℂ), 0 < δ →
    δ ≤ 1 → planeH1 1 (fun z => harmPoly J c z - interp δ (fun n => harmPoly J c (latPt δ n)) z) ≤
      ENNReal.ofReal ((C * δ * (1 + J) ^ ℓ * Real.sqrt (coefSq J c)) ^ 2) := by
  refine ⟨1000, 1 / 2, by norm_num, by norm_num, fun δ J c hδ hδ1 => ?_⟩
  have hV := powers_coefSq_nonneg J c
  set E : ℂ → ℂ := fun z => harmPoly J c z - interp δ (fun n => harmPoly J c (latPt δ n)) z
    with hE
  set g : ℂ → ℝ := fun z => (Real.exp (-‖z‖) * maj[J, c, 2, ‖z‖]) ^ 2 with hg
  have key : ∀ᵐ z : ℂ, (planeW z ^ (1 : ℤ) * ‖E z‖) ^ 2 ≤ 64 * δ ^ 2 * g z ∧
      gradSq (fun z => (planeW z ^ (1 : ℤ) : ℝ) * E z) z ≤ 200 * δ ^ 2 * g z := by
    filter_upwards [powers_ae_good δ] with z hz
    set M := maj[J, c, 2, ‖z‖] with hMdef
    have hM0 : 0 ≤ M := powers_maj_nonneg J 2 c (norm_nonneg z)
    have hM : ∀ w ∈ Metric.closedBall z (2 * δ),
        ‖iteratedFDeriv ℝ 2 (harmPoly J c) w‖ ≤ M := by
      intro w hw
      rw [Metric.mem_closedBall, dist_eq_norm] at hw
      refine powers_le_maj J 2 c ?_
      have := norm_sub_norm_le w z
      linarith
    obtain ⟨L, hL, hL1, hLI, hEz⟩ := powers_err (powers_contDiff_harm J c) hδ hz.1 hz.2.1
      hz.2.2 hM
    have hEz' : ‖E z‖ ≤ 8 * δ ^ 2 * M := hEz
    have hω := powers_planeW_pos z
    have hωM : planeW z * M ≤ Real.exp (-‖z‖) * M :=
      mul_le_mul_of_nonneg_right (powers_planeW_le z) hM0
    have hsq : (planeW z * M) ^ 2 ≤ g z := by
      rw [hg]
      exact pow_le_pow_left₀ (mul_nonneg hω.le hM0) hωM 2
    have hδ2 : δ ^ 2 ≤ δ := by nlinarith
    constructor
    · rw [zpow_one]
      have h1 : planeW z * ‖E z‖ ≤ 8 * δ * (planeW z * M) := by
        have : ‖E z‖ ≤ 8 * δ * M :=
          hEz'.trans (mul_le_mul_of_nonneg_right (by linarith) hM0)
        refine (mul_le_mul_of_nonneg_left this hω.le).trans (le_of_eq (by ring))
      refine (pow_le_pow_left₀ (mul_nonneg hω.le (norm_nonneg _)) h1 2).trans ?_
      rw [mul_pow, show (8 * δ) ^ 2 = 64 * δ ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
    · obtain ⟨D, hD, hDb⟩ := powers_fderiv_planeW z
      have hG : HasFDerivAt (fun z => (planeW z ^ (1 : ℤ) : ℝ) * E z)
          (planeW z • L + D.smulRight (E z)) z := by
        have e : (fun z => (planeW z ^ (1 : ℤ) : ℝ) * E z) = fun z => planeW z • E z := by
          funext w
          rw [zpow_one, Complex.real_smul]
        rw [e]
        exact hD.smul hL
      have hdir : ∀ h : ℂ, ‖h‖ = 1 → ‖L h‖ ≤ 2 * δ * M →
          ‖(planeW z • L + D.smulRight (E z)) h‖ ^ 2 ≤ 100 * δ ^ 2 * g z := by
        intro h hh hLh
        have h1 : ‖(planeW z • L + D.smulRight (E z)) h‖ ≤ 10 * δ * (planeW z * M) := by
          rw [add_apply, smul_apply,
            ContinuousLinearMap.smulRight_apply]
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hω.le, Real.norm_eq_abs]
          have hDh : |D h| ≤ planeW z := by simpa [hh] using hDb h
          have hE8 : ‖E z‖ ≤ 8 * δ * M :=
            hEz'.trans (mul_le_mul_of_nonneg_right (by linarith) hM0)
          have a1 := mul_le_mul_of_nonneg_left hLh hω.le
          have a2 := mul_le_mul hDh hE8 (norm_nonneg _) hω.le
          refine (add_le_add a1 a2).trans (le_of_eq (by ring))
        refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
        rw [mul_pow, show (10 * δ) ^ 2 = 100 * δ ^ 2 by ring]
        exact mul_le_mul_of_nonneg_left hsq (by positivity)
      unfold gradSq
      rw [hG.fderiv]
      have a := hdir 1 norm_one hL1
      have b := hdir Complex.I Complex.norm_I hLI
      linarith
  have hgm : Measurable fun z => ENNReal.ofReal (g z) := by
    simp only [hg]
    fun_prop
  have hgi : ∫⁻ z, ENNReal.ofReal (g z) ≤
      ENNReal.ofReal ((2 * J + 1) * Real.exp 4 * 4 ^ 2 * coefSq J c) := powers_maj_int J 2 c
  have h1 : planeH1 1 E ≤ (∫⁻ z, ENNReal.ofReal (64 * δ ^ 2) * ENNReal.ofReal (g z)) +
      (∫⁻ z, ENNReal.ofReal (200 * δ ^ 2) * ENNReal.ofReal (g z)) := by
    unfold planeH1 planeL2
    refine add_le_add (lintegral_mono_ae ?_) (lintegral_mono_ae ?_)
    · filter_upwards [key] with z hz
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal hz.1
    · filter_upwards [key] with z hz
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal hz.2
  refine h1.trans ?_
  rw [lintegral_const_mul _ hgm, lintegral_const_mul _ hgm, ← add_mul,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine (mul_le_mul_right hgi _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hJ := J.cast_nonneg (α := ℝ)
  have he : Real.exp 4 ≤ 81 := (powers_exp_le 4).trans (by norm_num)
  have hrhs : (1000 * δ * (1 + (J : ℝ)) ^ (1 / 2 : ℝ) * Real.sqrt (coefSq J c)) ^ 2 =
      1000000 * (δ ^ 2 * (1 + J) * coefSq J c) := by
    rw [← Real.sqrt_eq_rpow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt hV]
    ring
  have hX : 0 ≤ δ ^ 2 * coefSq J c := by positivity
  have hmono : (2 * (J : ℝ) + 1) * Real.exp 4 ≤ (2 * (1 + J)) * 81 :=
    mul_le_mul (by linarith) he (Real.exp_pos _).le (by positivity)
  have hY := mul_le_mul_of_nonneg_left hmono hX
  have hZ : 0 ≤ δ ^ 2 * (1 + (J : ℝ)) * coefSq J c := by positivity
  rw [hrhs]
  nlinarith

/-! ### Sampling -/

private lemma powers_cells {δ : ℝ} (hδ : 0 < δ) (u : Plane → ENNReal) :
    ∫⁻ z : ℂ, u (⌊z.re / δ⌋, ⌊z.im / δ⌋) = (∑' n, u n) * ENNReal.ofReal (δ ^ 2) := by
  set idx : ℂ → Plane := fun z => (⌊z.re / δ⌋, ⌊z.im / δ⌋) with hidx
  have hm : Measurable idx :=
    (Int.measurable_floor.comp (by fun_prop)).prodMk (Int.measurable_floor.comp (by fun_prop))
  have hcell : ∀ n : Plane, volume (idx ⁻¹' {n}) = ENNReal.ofReal (δ ^ 2) := by
    intro n
    have e : idx ⁻¹' {n} = Complex.measurableEquivRealProd ⁻¹'
        (Set.Ico (δ * n.1) (δ * n.1 + δ) ×ˢ Set.Ico (δ * n.2) (δ * n.2 + δ)) := by
      have key : ∀ (x : ℝ) (k : ℤ), ⌊x / δ⌋ = k ↔ x ∈ Set.Ico (δ * k) (δ * k + δ) := by
        intro x k
        rw [Int.floor_eq_iff, le_div_iff₀ hδ, div_lt_iff₀ hδ, Set.mem_Ico, add_one_mul,
          mul_comm δ]
      ext z
      simp only [hidx, Set.mem_preimage, Set.mem_singleton_iff, Prod.ext_iff, key, Set.mem_prod,
        Complex.measurableEquivRealProd_apply]
    rw [e, Complex.volume_preserving_equiv_real_prod.measure_preimage
      (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet, Measure.volume_eq_prod,
      Measure.prod_prod, Real.volume_Ico, Real.volume_Ico, add_sub_cancel_left,
      add_sub_cancel_left, ← ENNReal.ofReal_mul hδ.le, sq]
  rw [← lintegral_map (f := u) (g := idx) (measurable_of_countable u) hm, lintegral_countable',
    ← ENNReal.tsum_mul_right]
  refine tsum_congr fun n => ?_
  rw [Measure.map_apply hm (measurableSet_singleton n), hcell]

private lemma powers_cells_le {δ : ℝ} (hδ : 0 < δ) {u : Plane → ℝ} (hu : ∀ n, 0 ≤ u n) {B : ℝ}
    (hB : 0 ≤ B)
    (h : ∫⁻ z : ℂ, ENNReal.ofReal (u (⌊z.re / δ⌋, ⌊z.im / δ⌋)) ≤ ENNReal.ofReal B) :
    Summable u ∧ δ ^ 2 * ∑' n, u n ≤ B ∧
      ∫⁻ z : ℂ, ENNReal.ofReal (u (⌊z.re / δ⌋, ⌊z.im / δ⌋)) =
        ENNReal.ofReal (δ ^ 2 * ∑' n, u n) := by
  have hc := powers_cells hδ (fun n => ENNReal.ofReal (u n))
  have hd : ENNReal.ofReal (δ ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hfin : ∑' n, ENNReal.ofReal (u n) ≠ ⊤ := by
    intro htop
    rw [hc, htop, ENNReal.top_mul hd] at h
    exact absurd (top_le_iff.1 h) ENNReal.ofReal_ne_top
  have hs : Summable u :=
    (ENNReal.summable_toReal hfin).congr fun n => ENNReal.toReal_ofReal (hu n)
  have heq : ∫⁻ z : ℂ, ENNReal.ofReal (u (⌊z.re / δ⌋, ⌊z.im / δ⌋)) =
      ENNReal.ofReal (δ ^ 2 * ∑' n, u n) := by
    rw [hc, ← ENNReal.ofReal_tsum_of_nonneg hu hs, mul_comm (δ ^ 2),
      ← ENNReal.ofReal_mul (tsum_nonneg hu)]
  refine ⟨hs, ?_, heq⟩
  rw [heq] at h
  exact (ENNReal.ofReal_le_ofReal_iff hB).1 h

private lemma powers_near {δ : ℝ} (hδ : 0 < δ) (z : ℂ) (k l : ℤ) (hk : k = 0 ∨ k = 1)
    (hl : l = 0 ∨ l = 1) :
    latPt δ (⌊z.re / δ⌋ + k, ⌊z.im / δ⌋ + l) ∈ Metric.closedBall z (2 * δ) := by
  have key : ∀ (x : ℝ) (k : ℤ), k = 0 ∨ k = 1 → |δ * ((⌊x / δ⌋ + k : ℤ) : ℝ) - x| ≤ δ := by
    intro x k hk
    have a := Int.floor_le (x / δ)
    have b := Int.lt_floor_add_one (x / δ)
    rw [le_div_iff₀ hδ] at a
    rw [div_lt_iff₀ hδ] at b
    rw [abs_le]
    rcases hk with rfl | rfl <;> push_cast <;> constructor <;> linarith
  rw [Metric.mem_closedBall, dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have e1 : (latPt δ (⌊z.re / δ⌋ + k, ⌊z.im / δ⌋ + l) - z).re =
      δ * ((⌊z.re / δ⌋ + k : ℤ) : ℝ) - z.re := by
    simp [latPt]
  have e2 : (latPt δ (⌊z.re / δ⌋ + k, ⌊z.im / δ⌋ + l) - z).im =
      δ * ((⌊z.im / δ⌋ + l : ℤ) : ℝ) - z.im := by
    simp [latPt]
  rw [e1, e2, two_mul]
  exact add_le_add (key _ _ hk) (key _ _ hl)

private lemma powers_weighted_norm (J : ℕ) (c : ℤ → ℂ) :
    ∫⁻ z : ℂ, ENNReal.ofReal (‖harmPoly J c z‖ ^ 2 * Real.exp (-(2 * ‖z‖))) =
      ENNReal.ofReal (coefSq J c) := by
  set S := Finset.Icc (-(J : ℤ)) J with hS
  set T : ℤ → ℤ → ℂ → ℂ := fun l l' z =>
    (star (c l) * c l') * (star (hpow l z) * hpow l' z * (Real.exp (-(2 * ‖z‖)) : ℂ)) with hT
  have e : ∀ z, ((‖harmPoly J c z‖ ^ 2 * Real.exp (-(2 * ‖z‖)) : ℝ) : ℂ) =
      ∑ l ∈ S, ∑ l' ∈ S, T l l' z := by
    intro z
    have h1 : ((‖harmPoly J c z‖ ^ 2 : ℝ) : ℂ) = star (harmPoly J c z) * harmPoly J c z := by
      rw [Complex.star_def, Complex.conj_mul']
      push_cast
      ring
    rw [Complex.ofReal_mul, h1, harmPoly, star_sum, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l' _ => ?_
    simp only [hT, star_mul']
    ring
  have hTi : ∀ l l', Integrable (T l l') := fun l l' => (hpow_orthonormal l l').1.const_mul _
  have hi : Integrable fun z => ∑ l ∈ S, ∑ l' ∈ S, T l l' z :=
    integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun l' _ => hTi l l'
  have hTv : ∀ l l', ∫ z, T l l' z = (star (c l) * c l') * if l = l' then 1 else 0 := by
    intro l l'
    simp only [hT]
    rw [integral_const_mul, (hpow_orthonormal l l').2]
  have hv : ∫ z, ∑ l ∈ S, ∑ l' ∈ S, T l l' z = (coefSq J c : ℂ) := by
    rw [integral_finsetSum _ (fun l _ => integrable_finsetSum _ fun l' _ => hTi l l'),
      coefSq, ← hS, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [integral_finsetSum _ (fun l' _ => hTi l l')]
    simp only [hTv, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, ite_eq_left hl]
    rw [Complex.star_def, Complex.conj_mul']
    push_cast
    ring
  have hir : Integrable fun z => ‖harmPoly J c z‖ ^ 2 * Real.exp (-(2 * ‖z‖)) := by
    refine hi.re.congr (Filter.Eventually.of_forall fun z => ?_)
    simp only
    rw [← e z]
    exact Complex.ofReal_re _
  have hr : ∫ z, ‖harmPoly J c z‖ ^ 2 * Real.exp (-(2 * ‖z‖)) = coefSq J c := by
    have : ((∫ z, ‖harmPoly J c z‖ ^ 2 * Real.exp (-(2 * ‖z‖)) : ℝ) : ℂ) = (coefSq J c : ℂ) := by
      rw [← hv, ← integral_complex_ofReal]
      exact integral_congr_ae (Filter.Eventually.of_forall e)
    exact_mod_cast this
  rw [← hr, ofReal_integral_eq_lintegral_ofReal hir
    (Filter.Eventually.of_forall fun z => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]

/-- The sampled weighted second norm is equivalent to the norm of the coefficients, with absolute
constants for a fine mesh, after (27.6) [eq:P15]. -/
theorem harmPoly_sample_norm : ∃ c₁ C ℓ : ℝ, 0 < c₁ ∧ 0 < C ∧ 0 ≤ ℓ ∧
    ∀ (δ : ℝ) (J : ℕ) (c : ℤ → ℂ), 0 < δ → δ ≤ 1 → C * δ * (1 + J) ^ ℓ ≤ 1 →
    Summable (fun n => (wgt δ n * ‖harmPoly J c (latPt δ n)‖) ^ 2) ∧
    c₁ * coefSq J c ≤ l2Sq δ 1 (fun n => harmPoly J c (latPt δ n)) ∧
    l2Sq δ 1 (fun n => harmPoly J c (latPt δ n)) ≤ C * coefSq J c ∧
    h1Sq δ 1 0 (fun n => harmPoly J c (latPt δ n)) ≤ C * (1 + J) ^ ℓ * coefSq J c := by
  refine ⟨Real.exp (-2) / 4, 1000000, 1, by positivity, by norm_num, zero_le_one,
    fun δ J c hδ hδ1 hsm => ?_⟩
  rw [Real.rpow_one] at hsm ⊢
  have hV := powers_coefSq_nonneg J c
  set V := coefSq J c with hVdef
  have hJ := J.cast_nonneg (α := ℝ)
  set b : ℂ → ℂ := fun w => planeW w • harmPoly J c w with hb
  set a : Plane → ℂ := fun n => b (latPt δ n) with ha
  set N : ℂ → ℝ := fun z => Real.exp 2 *
    (Real.exp (-‖z‖) * maj[J, c, 0, ‖z‖] + Real.exp (-‖z‖) * maj[J, c, 1, ‖z‖]) with hN
  set A : ℝ := 20 * Real.exp 8 * (1 + J) * V with hA
  have hN0 : ∀ z, 0 ≤ N z := fun z => by
    have h0 := powers_maj_nonneg J 0 c (norm_nonneg z)
    have h1 := powers_maj_nonneg J 1 c (norm_nonneg z)
    exact mul_nonneg (Real.exp_pos _).le (add_nonneg
      (mul_nonneg (Real.exp_pos _).le h0) (mul_nonneg (Real.exp_pos _).le h1))
  have hA0 : 0 ≤ A := by positivity
  -- smallness of the mesh
  have hsmall : δ ^ 2 * (1 + J) ≤ 1 / 10 ^ 12 := by
    have h0 : 0 ≤ 1000000 * δ * (1 + (J : ℝ)) := by positivity
    have h1 := pow_le_pow_left₀ h0 hsm 2
    have h2 : δ ^ 2 * (1 + (J : ℝ)) ≤ δ ^ 2 * (1 + J) ^ 2 :=
      mul_le_mul_of_nonneg_left (le_self_pow₀ (by linarith) two_ne_zero) (sq_nonneg _)
    have h3 : (1000000 * δ * (1 + (J : ℝ))) ^ 2 = 10 ^ 12 * (δ ^ 2 * (1 + J) ^ 2) := by ring
    rw [h3, one_pow] at h1
    rw [le_div_iff₀ (by positivity)]
    linarith
  have he8 : Real.exp 8 ≤ 6561 := (powers_exp_le 8).trans (by norm_num)
  -- the derivative of the weighted polynomial
  have hlip : ∀ z x y : ℂ, x ∈ Metric.closedBall z (2 * δ) → y ∈ Metric.closedBall z (2 * δ) →
      ‖b x - b y‖ ≤ N z * ‖x - y‖ := by
    intro z x y hx hy
    have hP := powers_contDiff_harm J c (n := 1)
    have hdiff : ∀ w : ℂ, ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt b L w ∧
        (w ∈ Metric.closedBall z (2 * δ) → ‖L‖ ≤ N z) := by
      intro w
      obtain ⟨D, hD, hDb⟩ := powers_fderiv_planeW w
      have hPw := (hP.differentiable one_ne_zero w).hasFDerivAt
      refine ⟨_, hD.smul hPw, fun hw => ?_⟩
      rw [Metric.mem_closedBall, dist_eq_norm] at hw
      have hwz : ‖w‖ ≤ ‖z‖ + 2 := by
        have := norm_sub_norm_le w z
        linarith
      have hzw : ‖z‖ ≤ ‖w‖ + 2 := by
        have := norm_sub_norm_le z w
        rw [norm_sub_rev] at this
        linarith
      have hω : planeW w ≤ Real.exp 2 * Real.exp (-‖z‖) := by
        refine (powers_planeW_le w).trans ?_
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith)
      have h0 : ‖harmPoly J c w‖ ≤ maj[J, c, 0, ‖z‖] := by
        have := powers_le_maj J 0 c (r := ‖z‖) hwz
        rwa [norm_iteratedFDeriv_zero] at this
      have h1 : ‖fderiv ℝ (harmPoly J c) w‖ ≤ maj[J, c, 1, ‖z‖] := by
        have := powers_le_maj J 1 c (r := ‖z‖) hwz
        rwa [norm_iteratedFDeriv_one] at this
      have hbound : ‖planeW w • fderiv ℝ (harmPoly J c) w + D.smulRight (harmPoly J c w)‖ ≤
          planeW w * (‖fderiv ℝ (harmPoly J c) w‖ + ‖harmPoly J c w‖) := by
        have hω0 := powers_planeW_pos w
        refine ContinuousLinearMap.opNorm_le_bound _
          (mul_nonneg hω0.le (add_nonneg (norm_nonneg _) (norm_nonneg _))) fun v => ?_
        rw [add_apply, smul_apply,
          ContinuousLinearMap.smulRight_apply]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hω0.le, Real.norm_eq_abs]
        have a1 := mul_le_mul_of_nonneg_left
          ((fderiv ℝ (harmPoly J c) w).le_opNorm v) hω0.le
        have a2 := mul_le_mul_of_nonneg_right (hDb v) (norm_nonneg (harmPoly J c w))
        refine (add_le_add a1 a2).trans (le_of_eq (by ring))
      refine hbound.trans ?_
      refine (mul_le_mul hω (add_le_add h1 h0) (add_nonneg (norm_nonneg _) (norm_nonneg _))
        (by positivity)).trans (le_of_eq ?_)
      simp only [hN]
      ring
    choose L hL hLb using hdiff
    exact (convex_closedBall z (2 * δ)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun w _ => (hL w).hasFDerivWithinAt) (fun w hw => hLb w hw) hy hx
  -- the second norm of the majorant
  have hNm : Measurable fun z => ENNReal.ofReal (N z ^ 2) := by
    simp only [hN]
    fun_prop
  have hNi : ∫⁻ z, ENNReal.ofReal (N z ^ 2) ≤ ENNReal.ofReal A := by
    set m0 : ℂ → ℝ := fun z => (Real.exp (-‖z‖) * maj[J, c, 0, ‖z‖]) ^ 2 with hm0
    set m1 : ℂ → ℝ := fun z => (Real.exp (-‖z‖) * maj[J, c, 1, ‖z‖]) ^ 2 with hm1
    have hmm : Measurable fun z => ENNReal.ofReal (m0 z) := by
      simp only [hm0]
      fun_prop
    have h0 : ∫⁻ z, ENNReal.ofReal (m0 z) ≤
        ENNReal.ofReal ((2 * J + 1) * Real.exp 4 * 4 ^ 0 * V) := powers_maj_int J 0 c
    have h1 : ∫⁻ z, ENNReal.ofReal (m1 z) ≤
        ENNReal.ofReal ((2 * J + 1) * Real.exp 4 * 4 ^ 1 * V) := powers_maj_int J 1 c
    have hpt : ∀ z, ENNReal.ofReal (N z ^ 2) ≤ ENNReal.ofReal (2 * Real.exp 4) *
        (ENNReal.ofReal (m0 z) + ENNReal.ofReal (m1 z)) := by
      intro z
      rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have e : Real.exp 4 = Real.exp 2 ^ 2 := by
        rw [sq, ← Real.exp_add]
        norm_num
      simp only [hN]
      rw [mul_pow, e]
      have := add_sq_le (a := Real.exp (-‖z‖) * maj[J, c, 0, ‖z‖])
        (b := Real.exp (-‖z‖) * maj[J, c, 1, ‖z‖])
      refine (mul_le_mul_of_nonneg_left this (sq_nonneg _)).trans (le_of_eq (by ring))
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hmm]
    refine (mul_le_mul_right (add_le_add h0 h1) _).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : Real.exp 8 = Real.exp 4 * Real.exp 4 := by
      rw [← Real.exp_add]
      norm_num
    have hY : 0 ≤ Real.exp 4 * Real.exp 4 * V := by positivity
    have := mul_le_mul_of_nonneg_left (by linarith : 2 * (J : ℝ) + 1 ≤ 2 * (1 + J)) hY
    rw [hA, e]
    nlinarith
  -- the weighted polynomial
  have hbsq : ∀ z, ‖b z‖ ^ 2 = planeW z ^ 2 * ‖harmPoly J c z‖ ^ 2 := by
    intro z
    simp only [hb]
    rw [norm_smul, Real.norm_of_nonneg (powers_planeW_pos z).le, mul_pow]
  have hexp : ∀ z : ℂ, Real.exp (-‖z‖) ^ 2 = Real.exp (-(2 * ‖z‖)) := by
    intro z
    rw [sq, ← Real.exp_add]
    ring_nf
  have hbm : Measurable fun z => ENNReal.ofReal (‖b z‖ ^ 2) := by
    have : Continuous b := by
      have h1 : Continuous planeW := by
        unfold planeW
        fun_prop
      exact h1.smul (powers_contDiff_harm J c (n := 1)).continuous
    fun_prop
  have hb1 : ∫⁻ z, ENNReal.ofReal (‖b z‖ ^ 2) ≤ ENNReal.ofReal V := by
    rw [hVdef, ← powers_weighted_norm]
    refine lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_
    rw [hbsq, mul_comm (‖harmPoly J c z‖ ^ 2), ← hexp]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (powers_planeW_pos z).le (powers_planeW_le z) 2) (sq_nonneg _)
  have hb2 : ENNReal.ofReal (Real.exp (-2) * V) ≤ ∫⁻ z, ENNReal.ofReal (‖b z‖ ^ 2) := by
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le, hVdef, ← powers_weighted_norm,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun z => ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : Real.exp (-2) * Real.exp (-(2 * ‖z‖)) = Real.exp (-‖z‖ - 1) ^ 2 := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]
      ring_nf
    rw [hbsq, mul_left_comm, e, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Real.exp_pos _).le (powers_le_planeW z) 2) (sq_nonneg _)
  -- the samples against the function
  have hnear : ∀ z : ℂ, latPt δ (⌊z.re / δ⌋, ⌊z.im / δ⌋) ∈ Metric.closedBall z (2 * δ) := by
    intro z
    simpa using powers_near hδ z 0 0 (Or.inl rfl) (Or.inl rfl)
  have hab : ∀ z : ℂ, ‖a (⌊z.re / δ⌋, ⌊z.im / δ⌋) - b z‖ ≤ N z * (2 * δ) := by
    intro z
    have hz : z ∈ Metric.closedBall z (2 * δ) := Metric.mem_closedBall_self (by positivity)
    refine (hlip z _ z (hnear z) hz).trans (mul_le_mul_of_nonneg_left ?_ (hN0 z))
    rw [← dist_eq_norm]
    exact Metric.mem_closedBall.1 (hnear z)
  have two : ∀ (x y : ℂ) (r : ℝ), ‖x - y‖ ≤ r → ‖x‖ ^ 2 ≤ 2 * ‖y‖ ^ 2 + 2 * r ^ 2 := by
    intro x y r h
    have h1 : ‖x‖ ≤ ‖y‖ + r := by
      have := norm_sub_norm_le x y
      linarith
    have h2 := pow_le_pow_left₀ (norm_nonneg x) h1 2
    have h3 := add_sq_le (a := ‖y‖) (b := r)
    linarith
  have comb : ∀ (f g : ℂ → ℝ), Measurable (fun z => ENNReal.ofReal (f z)) → (∀ z, 0 ≤ f z) →
      (∀ z, 0 ≤ g z) → (∀ z, g z ≤ 2 * f z + 8 * δ ^ 2 * N z ^ 2) →
      ∫⁻ z, ENNReal.ofReal (g z) ≤ ENNReal.ofReal 2 * (∫⁻ z, ENNReal.ofReal (f z)) +
        ENNReal.ofReal (8 * δ ^ 2 * A) := by
    intro f g hf hf0 _ hfg
    have hpt : ∀ z, ENNReal.ofReal (g z) ≤ ENNReal.ofReal 2 * ENNReal.ofReal (f z) +
        ENNReal.ofReal (8 * δ ^ 2) * ENNReal.ofReal (N z ^ 2) := by
      intro z
      have := hf0 z
      rw [← ENNReal.ofReal_mul two_pos.le, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (hfg z)
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_add_left (hf.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (p := 8 * δ ^ 2)
      (by positivity)]
    gcongr
  have herr : 8 * δ ^ 2 * A = 160 * Real.exp 8 * (δ ^ 2 * (1 + J)) * V := by
    rw [hA]
    ring
  have hprod : Real.exp 8 * (δ ^ 2 * (1 + J)) ≤ 6561 * (1 / 10 ^ 12) :=
    mul_le_mul he8 hsmall (by positivity) (by positivity)
  -- upper bound for the second norm
  have hup : ∫⁻ z : ℂ, ENNReal.ofReal (‖a (⌊z.re / δ⌋, ⌊z.im / δ⌋)‖ ^ 2) ≤
      ENNReal.ofReal (3 * V) := by
    refine (comb (fun z => ‖b z‖ ^ 2) _ hbm (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
      fun z => ?_).trans ?_
    · refine (two _ _ _ (hab z)).trans (le_of_eq (by ring))
    · refine (add_le_add (mul_le_mul_right hb1 _) le_rfl).trans ?_
      rw [← ENNReal.ofReal_mul two_pos.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [herr]
      have : 160 * Real.exp 8 * (δ ^ 2 * (1 + J)) ≤ 1 := by nlinarith
      have := mul_le_mul_of_nonneg_right this hV
      linarith
  obtain ⟨hsum, hl2, heq⟩ := powers_cells_le hδ (u := fun n => ‖a n‖ ^ 2) (fun _ => sq_nonneg _)
    (by positivity : (0 : ℝ) ≤ 3 * V) hup
  have hnorm : ∀ n, ‖a n‖ = wgt δ n * ‖harmPoly J c (latPt δ n)‖ := by
    intro n
    simp only [ha, hb]
    rw [norm_smul, Real.norm_of_nonneg (powers_planeW_pos _).le, powers_wgt]
  have hl2eq : l2Sq δ 1 (fun n => harmPoly J c (latPt δ n)) = δ ^ 2 * ∑' n, ‖a n‖ ^ 2 := by
    simp only [l2Sq, zpow_one, hnorm]
  -- lower bound for the second norm
  have hlow : Real.exp (-2) / 4 * V ≤ δ ^ 2 * ∑' n, ‖a n‖ ^ 2 := by
    have h1 : ∫⁻ z, ENNReal.ofReal (‖b z‖ ^ 2) ≤
        ENNReal.ofReal (2 * (δ ^ 2 * ∑' n, ‖a n‖ ^ 2) + 8 * δ ^ 2 * A) := by
      have ham : Measurable fun z : ℂ =>
          ENNReal.ofReal (‖a (⌊z.re / δ⌋, ⌊z.im / δ⌋)‖ ^ 2) :=
        (measurable_of_countable fun n : Plane => ENNReal.ofReal (‖a n‖ ^ 2)).comp
          ((Int.measurable_floor.comp (by fun_prop)).prodMk
            (Int.measurable_floor.comp (by fun_prop)))
      refine (comb (fun z => ‖a (⌊z.re / δ⌋, ⌊z.im / δ⌋)‖ ^ 2) _ ham (fun _ => sq_nonneg _)
        (fun _ => sq_nonneg _) fun z => ?_).trans ?_
      · have h := hab z
        rw [norm_sub_rev] at h
        exact (two _ _ _ h).trans (le_of_eq (by ring))
      · rw [heq, ← ENNReal.ofReal_mul two_pos.le,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (hb2.trans h1)
    have h3 : 8 * δ ^ 2 * A ≤ Real.exp (-2) * V / 2 := by
      have he2 : Real.exp 2 ≤ 9 := (powers_exp_le 2).trans (by norm_num)
      have h4 : Real.exp 2 * Real.exp (-2) = 1 := by
        rw [← Real.exp_add]
        simp
      have h5 : 1 / 9 ≤ Real.exp (-2) := by nlinarith [Real.exp_pos (-2)]
      rw [herr]
      have : 160 * Real.exp 8 * (δ ^ 2 * (1 + J)) ≤ Real.exp (-2) / 2 := by nlinarith
      have := mul_le_mul_of_nonneg_right this hV
      linarith
    linarith
  -- differences
  have hdiff : ∀ k : Fin 2, Summable (fun n => ‖a (n + fwd k) - a n‖ ^ 2) ∧
      ∑' n, ‖a (n + fwd k) - a n‖ ^ 2 ≤ A := by
    intro k
    have hstep : ‖latPt δ (fwd k)‖ = δ := by
      have : ‖latPt δ (fwd k)‖ ^ 2 = δ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        fin_cases k <;> simp [latPt, fwd, sq]
      exact (sq_eq_sq₀ (norm_nonneg _) hδ.le).1 this
    have hadd : ∀ n : Plane, latPt δ (n + fwd k) - latPt δ n = latPt δ (fwd k) := by
      intro n
      apply Complex.ext <;> simp [latPt, mul_add]
    have hpt : ∀ z : ℂ, ‖a ((⌊z.re / δ⌋, ⌊z.im / δ⌋) + fwd k) -
        a (⌊z.re / δ⌋, ⌊z.im / δ⌋)‖ ≤ N z * δ := by
      intro z
      have hfwd : latPt δ ((⌊z.re / δ⌋, ⌊z.im / δ⌋) + fwd k) ∈
          Metric.closedBall z (2 * δ) := by
        fin_cases k
        · simpa [fwd, Prod.mk_add_mk] using
            powers_near hδ z 1 0 (Or.inr rfl) (Or.inl rfl)
        · simpa [fwd, Prod.mk_add_mk] using
            powers_near hδ z 0 1 (Or.inl rfl) (Or.inr rfl)
      have := hlip z _ _ hfwd (hnear z)
      rwa [hadd, hstep] at this
    have hup : ∫⁻ z : ℂ, ENNReal.ofReal
        (‖a ((⌊z.re / δ⌋, ⌊z.im / δ⌋) + fwd k) - a (⌊z.re / δ⌋, ⌊z.im / δ⌋)‖ ^ 2) ≤
        ENNReal.ofReal (δ ^ 2 * A) := by
      have h1 : ∀ z : ℂ, ENNReal.ofReal
          (‖a ((⌊z.re / δ⌋, ⌊z.im / δ⌋) + fwd k) - a (⌊z.re / δ⌋, ⌊z.im / δ⌋)‖ ^ 2) ≤
          ENNReal.ofReal (δ ^ 2) * ENNReal.ofReal (N z ^ 2) := by
        intro z
        rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow, mul_comm δ]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hpt z) 2)
      refine (lintegral_mono h1).trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (sq_nonneg _)]
      gcongr
    obtain ⟨h1, h2, -⟩ := powers_cells_le hδ (u := fun n => ‖a (n + fwd k) - a n‖ ^ 2)
      (fun _ => sq_nonneg _) (by positivity : (0 : ℝ) ≤ δ ^ 2 * A) hup
    exact ⟨h1, le_of_mul_le_mul_left h2 (by positivity)⟩
  have hd : ∑' n, ∑ k : Fin 2, ‖a (n + fwd k) - a n‖ ^ 2 ≤ 2 * A := by
    rw [Summable.tsum_finsetSum (fun k _ => (hdiff k).1), Fin.sum_univ_two, two_mul]
    exact add_le_add (hdiff 0).2 (hdiff 1).2
  have hh1 : h1Sq δ 1 0 (fun n => harmPoly J c (latPt δ n)) =
      δ ^ 2 * (∑' n, ‖a n‖ ^ 2) + ∑' n, ∑ k : Fin 2, ‖a (n + fwd k) - a n‖ ^ 2 := by
    have e : ∀ n, ((wgt δ n ^ (1 : ℤ) : ℝ) : ℂ) * harmPoly J c (latPt δ n) = a n := by
      intro n
      simp only [ha, hb]
      rw [zpow_one, powers_wgt, Complex.real_smul]
    unfold h1Sq
    simp only [e, hl2eq]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hsum.congr fun n => by rw [hnorm]
  · rw [hl2eq]
    exact hlow
  · rw [hl2eq]
    exact hl2.trans (mul_le_mul_of_nonneg_right (by norm_num) hV)
  · rw [hh1]
    have hVJ : V ≤ (1 + J) * V := le_mul_of_one_le_left hV (by linarith)
    have hX : 0 ≤ (1 + (J : ℝ)) * V := by positivity
    have h2A : 2 * A = 40 * Real.exp 8 * ((1 + J) * V) := by
      rw [hA]
      ring
    have := mul_le_mul_of_nonneg_right he8 hX
    have e : (1000000 : ℝ) * (1 + J) * V = 1000000 * ((1 + J) * V) := by ring
    linarith

end AndersonEdge.Chart
