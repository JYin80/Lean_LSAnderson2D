module

public import AndersonEdge.Form.Grid
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The bond expansion

The conjugation of the lattice operator by `e^Y` with a complex shift in the first direction,
§21.3 [sub:propagate-3], and its symbol, §21.2 [sub:propagate-2]. Antiperiodic functions are the
products of periodic functions with `e^{iπx₁/R}`; this factor is a part of the shift.
-/

@[expose] public section

noncomputable section

namespace AndersonEdge.Annular

variable {N : ℕ} [NeZero N]

/-- `L_τ` of §21.2 [sub:propagate-2] on periodic functions, with the factor `ζ` of the shift in the
first direction; `ζ = 1` is the periodic operator `L`. -/
def annLap (h : ℝ) (ζ : ℂ) (g : Site N → ℂ) (x : Site N) : ℂ :=
  ((h : ℂ) ^ 2)⁻¹ * (4 * g x - ζ * g (x + (1, 0)) - ζ⁻¹ * g (x - (1, 0)) -
    g (x + (0, 1)) - g (x - (0, 1)))

/-- The divergence form `Σ_j D_{-τ,j}^* c_j D_{τ,j}` of §21.3 [sub:propagate-3] with bond
coefficients `c₁, c₂`. -/
def annDiv (h : ℝ) (ζ : ℂ) (c₁ c₂ : Site N → ℝ) (g : Site N → ℂ) (x : Site N) : ℂ :=
  ((h : ℂ) ^ 2)⁻¹ * ((c₁ x : ℂ) * (g x - ζ * g (x + (1, 0))) +
    (c₁ (x - (1, 0)) : ℂ) * (g x - ζ⁻¹ * g (x - (1, 0))) +
    (c₂ x : ℂ) * (g x - g (x + (0, 1))) +
    (c₂ (x - (0, 1)) : ℂ) * (g x - g (x - (0, 1))))

/-- The symbol of `annLap`; at `ζ = e^{-τh + iπh/R}` it is `ρ(k + iτe₁)` of §21.2
[sub:propagate-2] on the half-shifted frequencies. -/
def annSym (h : ℝ) (ζ : ℂ) (k : Site N) : ℂ :=
  ((h : ℂ) ^ 2)⁻¹ * (4 - ζ * Anderson2D.Fourier.phase N k (1, 0) -
    ζ⁻¹ * star (Anderson2D.Fourier.phase N k (1, 0)) - Anderson2D.Fourier.phase N k (0, 1) -
    star (Anderson2D.Fourier.phase N k (0, 1)))

/-- The operator `𝓑_τ = e^Y (L_τ - m₀ - Z) e^Y` of §21.3 [sub:propagate-3]. -/
def conjOp (h : ℝ) (ζ : ℂ) (m₀ : ℝ) (Y Z : Site N → ℝ) (g : Site N → ℂ) (x : Site N) : ℂ :=
  (Real.exp (Y x) : ℂ) * (annLap h ζ (fun y => (Real.exp (Y y) : ℂ) * g y) x -
    ((m₀ + Z x : ℝ) : ℂ) * ((Real.exp (Y x) : ℂ) * g x))

/-- The character is multiplicative in the site. -/
private lemma conjugate_phase_add (k x y : Site N) :
    Anderson2D.Fourier.phase N k (x + y) =
      Anderson2D.Fourier.phase N k x * Anderson2D.Fourier.phase N k y := by
  simp only [Anderson2D.Fourier.phase, Prod.fst_add, Prod.snd_add, mul_add,
    AddChar.map_add_eq_mul]
  ring

/-- Conjugation of a character reflects the site. -/
private lemma conjugate_phase_star (k x : Site N) :
    star (Anderson2D.Fourier.phase N k x) = Anderson2D.Fourier.phase N k (-x) := by
  simp only [← starRingEnd_apply, Anderson2D.Fourier.phase, map_mul, Prod.fst_neg, Prod.snd_neg,
    mul_neg, AddChar.map_neg_eq_conj]

/-- The pairing of a shifted function with a character. -/
private lemma conjugate_sum_shift (g : Site N → ℂ) (k v : Site N) :
    ∑ x, star (Anderson2D.Fourier.phase N k x) * g (x + v) =
      Anderson2D.Fourier.phase N k v * ∑ x, star (Anderson2D.Fourier.phase N k x) * g x := by
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight v) _ _ fun x => ?_
  simp only [Equiv.coe_addRight]
  rw [← mul_assoc, conjugate_phase_star, conjugate_phase_star, ← conjugate_phase_add,
    neg_add_rev, add_neg_cancel_left]

/-- The Fourier coefficients of `annLap` (§21.2 [sub:propagate-2]). -/
theorem annLap_hat (h : ℝ) (ζ : ℂ) (g : Site N → ℂ) (k : Site N) :
    gridHat (annLap h ζ g) k = annSym h ζ k * gridHat g k := by
  have key : ∑ x, star (Anderson2D.Fourier.phase N k x) * annLap h ζ g x =
      annSym h ζ k * ∑ x, star (Anderson2D.Fourier.phase N k x) * g x := by
    have e : ∀ x, star (Anderson2D.Fourier.phase N k x) * annLap h ζ g x =
        ((h : ℂ) ^ 2)⁻¹ * (4 * (star (Anderson2D.Fourier.phase N k x) * g x) -
          ζ * (star (Anderson2D.Fourier.phase N k x) * g (x + (1, 0))) -
          ζ⁻¹ * (star (Anderson2D.Fourier.phase N k x) * g (x + -(1, 0))) -
          star (Anderson2D.Fourier.phase N k x) * g (x + (0, 1)) -
          star (Anderson2D.Fourier.phase N k x) * g (x + -(0, 1))) := by
      intro x
      rw [annLap, sub_eq_add_neg x (1, 0), sub_eq_add_neg x (0, 1)]
      ring
    simp only [e, ← Finset.mul_sum, Finset.sum_sub_distrib, conjugate_sum_shift]
    rw [annSym, conjugate_phase_star, conjugate_phase_star]
    ring
  simp only [gridHat, key]
  ring

/-- Reindexing of a backward term of the divergence form. -/
private lemma conjugate_sum_back (v : Site N) (F : Site N → Site N → ℂ) :
    ∑ x, F x (x - v) = ∑ y, F (y + v) y :=
  (Fintype.sum_equiv (Equiv.addRight v) (fun y => F (y + v) y) (fun x => F x (x - v))
    fun y => by simp only [Equiv.coe_addRight, add_sub_cancel_right]).symm

/-- Summation by parts for the divergence form (§21.3 [sub:propagate-3]). -/
theorem annDiv_pair {h : ℝ} (hh : h ≠ 0) {ζ : ℂ} (hζ : ζ ≠ 0) (c₁ c₂ : Site N → ℝ)
    (f g : Site N → ℂ) : (h : ℂ) ^ 2 * ∑ x, star (f x) * annDiv h ζ c₁ c₂ g x =
      ∑ x, ((c₁ x : ℂ) * ((ζ⁻¹ * star (f (x + (1, 0))) - star (f x)) *
          (ζ * g (x + (1, 0)) - g x)) +
        (c₂ x : ℂ) * ((star (f (x + (0, 1))) - star (f x)) * (g (x + (0, 1)) - g x))) := by
  have hh' : (h : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hh)
  have e : ∀ x, (h : ℂ) ^ 2 * (star (f x) * annDiv h ζ c₁ c₂ g x) =
      star (f x) * ((c₁ x : ℂ) * (g x - ζ * g (x + (1, 0)))) +
      star (f x) * ((c₁ (x - (1, 0)) : ℂ) * (g x - ζ⁻¹ * g (x - (1, 0)))) +
      star (f x) * ((c₂ x : ℂ) * (g x - g (x + (0, 1)))) +
      star (f x) * ((c₂ (x - (0, 1)) : ℂ) * (g x - g (x - (0, 1)))) := by
    intro x
    rw [annDiv, mul_left_comm, mul_inv_cancel_left₀ hh']
    ring
  have h1 := conjugate_sum_back (1, 0) fun x y =>
    star (f x) * ((c₁ y : ℂ) * (g x - ζ⁻¹ * g y))
  have h2 := conjugate_sum_back (0, 1) fun x y => star (f x) * ((c₂ y : ℂ) * (g x - g y))
  rw [Finset.mul_sum]
  simp only [e, Finset.sum_add_distrib]
  rw [h1, h2]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  linear_combination (-((c₁ x : ℂ) * star (f (x + (1, 0))) * g (x + (1, 0)))) *
    inv_mul_cancel₀ hζ

/-- The exact bond expansion of §21.3 [sub:propagate-3] and (45.5) [eq:P46], at every site and for
every solution of the equation of the corrector. The remainder `𝓡` is `gridRem Y / (hN)²`. -/
theorem conj_identity {h : ℝ} (hh : h ≠ 0) (ζ : ℂ) (u m₀ : ℝ) {Y Z : Site N → ℝ}
    (hY : ∀ x, gridLap Y x / (h * N) ^ 2 + u * Y x = Z x) (g : Site N → ℂ) (x : Site N) :
    conjOp h ζ m₀ Y Z g x =
      annDiv h ζ (fun x => Real.exp (Y x + Y (x + (1, 0))))
        (fun x => Real.exp (Y x + Y (x + (0, 1)))) g x -
      ((Real.exp (2 * Y x) * (m₀ + u * Y x + gridQuad Y x / (h * N) ^ 2 +
        gridRem Y x / (h * N) ^ 2) : ℝ) : ℂ) * g x := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hpot : Real.exp (2 * Y x) * (m₀ + u * Y x + gridQuad Y x / (h * N) ^ 2 +
        gridRem Y x / (h * N) ^ 2) = Real.exp (Y x) * Real.exp (Y x) * (m₀ + Z x) -
      (h ^ 2)⁻¹ * (4 * (Real.exp (Y x) * Real.exp (Y x)) -
        Real.exp (Y x) * Real.exp (Y (x + (1, 0))) - Real.exp (Y x) * Real.exp (Y (x - (1, 0))) -
        Real.exp (Y x) * Real.exp (Y (x + (0, 1))) -
        Real.exp (Y x) * Real.exp (Y (x - (0, 1)))) := by
    have e : ∀ y, Real.exp (Y y - Y x) * Real.exp (Y x) = Real.exp (Y y) := fun y => by
      rw [← Real.exp_add, sub_add_cancel]
    have h2 : Real.exp (2 * Y x) = Real.exp (Y x) * Real.exp (Y x) := by
      rw [two_mul, Real.exp_add]
    rw [← hY x, h2, ← e (x + (1, 0)), ← e (x - (1, 0)), ← e (x + (0, 1)), ← e (x - (0, 1))]
    simp only [gridLap, gridQuad, gridRem, nbrSum, smul_eq_mul]
    field_simp
    ring
  rw [hpot]
  simp only [conjOp, annLap, annDiv, sub_add_cancel, Real.exp_add]
  push_cast
  have hh' : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  field_simp
  ring

/-- The third-order Taylor bound of the exponential at every real argument. -/
private lemma conjugate_exp_taylor (t : ℝ) :
    |Real.exp t - 1 - t - t ^ 2 / 2| ≤ |t| ^ 3 / 6 * Real.exp |t| := by
  have hsum : ∀ s : ℝ, HasSum (fun n => s ^ n / (n.factorial : ℝ)) (Real.exp s) := by
    intro s
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp s
  have htail := (hasSum_nat_add_iff' 3).mpr (hsum t)
  have hhead : ∑ i ∈ Finset.range 3, t ^ i / (i.factorial : ℝ) = 1 + t + t ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hhead] at htail
  have hle : ∀ n : ℕ, ‖t ^ (n + 3) / ((n + 3).factorial : ℝ)‖ ≤
      |t| ^ 3 / 6 * (|t| ^ n / (n.factorial : ℝ)) := by
    intro n
    have hfac : 6 * n.factorial ≤ (n + 3).factorial := by
      rw [add_comm n 3]
      exact Nat.le_of_dvd (Nat.factorial_pos _)
        (Nat.factorial_mul_factorial_dvd_factorial_add 3 n)
    have hfac' : (6 : ℝ) * n.factorial ≤ (n + 3).factorial := by exact_mod_cast hfac
    have hpos : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast, div_mul_div_comm, ← pow_add,
      add_comm 3 n]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hfac'
  have h := htail.norm_le_of_bounded ((hsum |t|).mul_left (|t| ^ 3 / 6)) hle
  rw [Real.norm_eq_abs] at h
  have e : Real.exp t - 1 - t - t ^ 2 / 2 = Real.exp t - (1 + t + t ^ 2 / 2) := by ring
  rwa [e]

/-- `|𝓡| ≤ C ‖Y‖_∞ Q` in §21.3 [sub:propagate-3], before division by `(hN)²`. -/
theorem rem_le_quad {t : ℝ} (ht : t ≤ 1) {Y : Site N → ℝ} (hY : ∀ x, |Y x| ≤ t) (x : Site N) :
    |gridRem Y x| ≤ 8 * t * gridQuad Y x := by
  have ht0 : 0 ≤ t := (abs_nonneg _).trans (hY x)
  have key : ∀ y : Site N, |Real.exp (Y y - Y x) - 1 - (Y y - Y x) - (Y y - Y x) ^ 2 / 2| ≤
      4 * t * (Y y - Y x) ^ 2 := by
    intro y
    set s := Y y - Y x with hs
    have hs1 : |s| ≤ 2 * t := (abs_sub _ _).trans (by linarith [hY x, hY y])
    have h3 := conjugate_exp_taylor s
    have he : Real.exp |s| ≤ 8 := by
      have : Real.exp |s| ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith)
      have h1 := Real.exp_one_lt_d9
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    refine h3.trans ?_
    have : |s| ^ 3 = |s| * s ^ 2 := by rw [pow_succ, sq_abs, mul_comm]
    rw [this]
    have h0 := mul_nonneg (abs_nonneg s) (sq_nonneg s)
    nlinarith [mul_le_mul_of_nonneg_right hs1 (sq_nonneg s), mul_le_mul_of_nonneg_left he h0]
  unfold gridRem gridQuad nbrSum
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ 2)]
  have k1 := key (x + (1, 0))
  have k2 := key (x - (1, 0))
  have k3 := key (x + (0, 1))
  have k4 := key (x - (0, 1))
  have := mul_le_mul_of_nonneg_left (((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add k1 k2)) k3)) k4)))
    (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ 2)
  refine this.trans (le_of_eq ?_)
  ring

end AndersonEdge.Annular
