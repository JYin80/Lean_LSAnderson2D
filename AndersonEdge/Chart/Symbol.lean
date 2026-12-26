module

public import AndersonEdge.Chart.Powers
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# High derivatives of the lattice symbol, §28.2

The symbol of the block `B_q`, its derivatives in the complex characteristic directions
`e_± = (1, ± i)`, and the expansion (28.4) [eq:P22].
-/

@[expose] public section

noncomputable section

namespace AndersonEdge.Chart

/-- The symbol `D_q(p) = 2 δ⁻² Σ_j (1 - c_j cos (δ p_j))` at the scaled frequency `a = q / K`, for
complex `p`, §28.2 [sub:signal-2]. -/
def symD (δ : ℝ) (a : ℝ × ℝ) (p : ℂ × ℂ) : ℂ :=
  ((2 / δ ^ 2 : ℝ) : ℂ) * ((1 - Real.cos (δ * a.1) * Complex.cos (δ * p.1)) +
    (1 - Real.cos (δ * a.2) * Complex.cos (δ * p.2)))

/-- The second component of `e_±` for the angular order `l`. -/
def dirSign (l : ℤ) : ℂ := if 0 ≤ l then Complex.I else -Complex.I

/-- The right side of (28.3) [eq:P21]: `i^(-j) j! / d_j` times the coefficient of `t^j` in
`D_q(p + t e_±)⁻¹`, `j = |l|`. -/
def symRead (δ : ℝ) (a p : ℝ × ℝ) (l : ℤ) : ℂ :=
  (-Complex.I) ^ l.natAbs / (powNorm l.natAbs : ℂ) *
    iteratedDeriv l.natAbs (fun t : ℂ => (symD δ a (p.1 + t, p.2 + dirSign l * t))⁻¹) 0

/-- The principal part in (28.4) [eq:P22]. -/
def symMain (α : ℝ) (p : ℝ × ℝ) (l : ℤ) : ℂ :=
  Complex.I ^ l.natAbs * (l.natAbs.factorial : ℂ) * (2 * (p.1 + dirSign l * p.2)) ^ l.natAbs /
    ((powNorm l.natAbs : ℂ) * ((α ^ 2 + lenR p ^ 2 : ℝ) : ℂ) ^ (l.natAbs + 1))

/-! ### The expansion of the symbol -/

private lemma symbol_lenR_sq (a : ℝ × ℝ) : lenR a ^ 2 = a.1 ^ 2 + a.2 ^ 2 :=
  Real.sq_sqrt (by positivity)

private lemma symbol_abs_le (a : ℝ × ℝ) : |a.1| ≤ lenR a ∧ |a.2| ≤ lenR a :=
  ⟨Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)),
    Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))⟩

private lemma symbol_dirSign_sq (l : ℤ) : dirSign l ^ 2 = -1 := by
  unfold dirSign; split <;> simp [Complex.I_sq]

private lemma symbol_norm_dirSign (l : ℤ) : ‖dirSign l‖ = 1 := by
  unfold dirSign; split <;> simp

/-- `|p₁ ± i p₂| = |p|` for real `p`. -/
private lemma symbol_norm_beta (p : ℝ × ℝ) (l : ℤ) :
    ‖(p.1 : ℂ) + dirSign l * p.2‖ = lenR p := by
  unfold dirSign lenR
  split
  · rw [mul_comm, Complex.norm_add_mul_I]
  · rw [neg_mul, mul_comm, ← neg_mul, ← Complex.ofReal_neg, Complex.norm_add_mul_I, neg_sq]

/-- One coordinate of the symbol up to `O(δ²)`. -/
private lemma symbol_term {δ b : ℝ} {w : ℂ} (hδ : 0 < δ) (h7 : 7 * δ ≤ 1) (hb : |b| ≤ 4)
    (hw : ‖w‖ ≤ 3) :
    ‖((2 / δ ^ 2 : ℝ) : ℂ) * (1 - Real.cos (δ * b) * Complex.cos (δ * w)) -
      ((b : ℂ) ^ 2 + w ^ 2)‖ ≤ 12005 / 48 * δ ^ 2 := by
  have hR : ∀ z : ℂ, ‖z‖ ≤ 7 * δ →
      ‖Complex.cos z - (1 - z ^ 2 / 2)‖ ≤ (7 * δ) ^ 4 * (5 / 96) := fun z hz =>
    (Complex.cos_bound (hz.trans h7)).trans (by gcongr)
  have hn : ∀ v : ℂ, ‖v‖ ≤ 7 → ‖(δ : ℂ) * v‖ ≤ 7 * δ := by
    intro v hv
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le, mul_comm 7]
    gcongr
  have hbn : ‖(b : ℂ)‖ ≤ 4 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have hp := hR _ (hn (b + w) ((norm_add_le _ _).trans (by linarith)))
  have hm := hR _ (hn (b - w) ((norm_sub_le _ _).trans (by linarith)))
  have hc : Complex.cos ((δ : ℂ) * b) * Complex.cos ((δ : ℂ) * w) =
      (Complex.cos ((δ : ℂ) * (b + w)) + Complex.cos ((δ : ℂ) * (b - w))) / 2 := by
    rw [mul_add, mul_sub, Complex.cos_add, Complex.cos_sub]; ring
  have key : ((2 / δ ^ 2 : ℝ) : ℂ) * (1 - Real.cos (δ * b) * Complex.cos (δ * w)) -
      ((b : ℂ) ^ 2 + w ^ 2) =
      -((Complex.cos ((δ : ℂ) * (b + w)) - (1 - ((δ : ℂ) * (b + w)) ^ 2 / 2)) +
        (Complex.cos ((δ : ℂ) * (b - w)) - (1 - ((δ : ℂ) * (b - w)) ^ 2 / 2))) / (δ : ℂ) ^ 2 := by
    have hδ' : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ.ne'
    rw [Complex.ofReal_cos, Complex.ofReal_mul, hc]
    push_cast
    field_simp
    ring
  rw [key, norm_div, norm_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg hδ.le,
    div_le_iff₀ (by positivity)]
  exact (norm_add_le _ _).trans ((add_le_add hp hm).trans (le_of_eq (by ring)))

/-- The denominators of §28.2 [sub:signal-2] with explicit constants. -/
private lemma symbol_expand_bounds {u δ : ℝ} {a p : ℝ × ℝ} (l : ℤ) {t : ℂ} (hu : 1 ≤ u)
    (hδ : 0 < δ) (hC : 1000 * u * δ ≤ 1) (ha : 1 + 2 / u ≤ lenR a) (ha' : lenR a ≤ 1 + 3 / u)
    (hp : lenR p ≤ 2) (ht : ‖t‖ ≤ 1 - 1 / u) :
    ‖symD δ a (p.1 + t, p.2 + dirSign l * t) -
        (((lenR a ^ 2 + lenR p ^ 2 : ℝ) : ℂ) + 2 * t * (p.1 + dirSign l * p.2))‖ ≤ 501 * δ ^ 2 ∧
      5 / u ≤ ‖symD δ a (p.1 + t, p.2 + dirSign l * t)‖ ∧
      6 / u ≤ ‖((lenR a ^ 2 + lenR p ^ 2 : ℝ) : ℂ) + 2 * t * (p.1 + dirSign l * p.2)‖ := by
  have hu0 : 0 < u := by linarith
  have hiu : 0 < 1 / u := by positivity
  have ht1 : ‖t‖ ≤ 1 := by linarith
  have h3 : 3 / u ≤ 3 := div_le_self (by norm_num) hu
  have hδ1 : 1000 * δ ≤ 1 := le_trans (by nlinarith) hC
  have hα : lenR a ≤ 4 := by linarith
  have habs := symbol_abs_le a
  have hpabs := symbol_abs_le p
  have hw1 : ‖(p.1 : ℂ) + t‖ ≤ 3 := by
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    linarith [hpabs.1]
  have hw2 : ‖(p.2 : ℂ) + dirSign l * t‖ ≤ 3 := by
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, symbol_norm_dirSign, one_mul]
    linarith [hpabs.2]
  have h1 := symbol_term hδ (by linarith) (habs.1.trans hα) hw1
  have h2 := symbol_term hδ (by linarith) (habs.2.trans hα) hw2
  have herr : ‖symD δ a (p.1 + t, p.2 + dirSign l * t) -
      (((lenR a ^ 2 + lenR p ^ 2 : ℝ) : ℂ) + 2 * t * (p.1 + dirSign l * p.2))‖
        ≤ 501 * δ ^ 2 := by
    have key : symD δ a (p.1 + t, p.2 + dirSign l * t) -
        (((lenR a ^ 2 + lenR p ^ 2 : ℝ) : ℂ) + 2 * t * (p.1 + dirSign l * p.2)) =
        (((2 / δ ^ 2 : ℝ) : ℂ) * (1 - Real.cos (δ * a.1) * Complex.cos (δ * (p.1 + t))) -
          ((a.1 : ℂ) ^ 2 + (p.1 + t) ^ 2)) +
        (((2 / δ ^ 2 : ℝ) : ℂ) *
            (1 - Real.cos (δ * a.2) * Complex.cos (δ * (p.2 + dirSign l * t))) -
          ((a.2 : ℂ) ^ 2 + (p.2 + dirSign l * t) ^ 2)) := by
      unfold symD
      rw [symbol_lenR_sq, symbol_lenR_sq]
      push_cast
      linear_combination (t ^ 2) * symbol_dirSign_sq l
    rw [key]
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans (by nlinarith [sq_nonneg δ]))
  have hE : 6 / u ≤ ‖((lenR a ^ 2 + lenR p ^ 2 : ℝ) : ℂ) +
      2 * t * (p.1 + dirSign l * p.2)‖ := by
    refine le_trans ?_ (norm_sub_le_norm_add _ _)
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul, norm_mul,
      symbol_norm_beta, Complex.norm_two]
    have hα2 : (1 + 2 / u) ^ 2 ≤ lenR a ^ 2 := by gcongr
    have ht2 : ‖t‖ ^ 2 ≤ (1 - 1 / u) ^ 2 := by gcongr
    have hid : (1 + 2 / u) ^ 2 - (1 - 1 / u) ^ 2 = 6 / u + 3 * (1 / u) ^ 2 := by ring
    nlinarith [sq_nonneg (lenR p - ‖t‖), sq_nonneg (1 / u)]
  refine ⟨herr, ?_, hE⟩
  have htri := norm_le_norm_add_norm_sub' (((lenR a ^ 2 + lenR p ^ 2 : ℝ) : ℂ) +
      2 * t * (p.1 + dirSign l * p.2)) (symD δ a (p.1 + t, p.2 + dirSign l * t))
  rw [norm_sub_rev] at htri
  have hsmall : 501 * δ ^ 2 ≤ 1 / u := by
    have h : δ ≤ 1 / u := by
      rw [le_div_iff₀ hu0]; nlinarith
    nlinarith
  have h6 : 6 / u = 5 / u + 1 / u := by ring
  linarith

/-! ### The ratio `j! / d_j` -/

private lemma symbol_powNorm_pos (j : ℕ) : 0 < powNorm j := Real.sqrt_pos.2 (by positivity)

private lemma symbol_powNorm_sq (j : ℕ) :
    powNorm j ^ 2 = 2 * Real.pi * (2 * j + 1).factorial / 2 ^ (2 * j + 2) :=
  Real.sq_sqrt (by positivity)

private lemma symbol_factorial_succ (j : ℕ) :
    (2 * (j + 1) + 1).factorial = (2 * j + 3) * ((2 * j + 2) * (2 * j + 1).factorial) := by
  rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]

private lemma symbol_factorial_upper (j : ℕ) :
    j.factorial ^ 2 * 4 ^ j ≤ (2 * j + 1).factorial := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc (j + 1).factorial ^ 2 * 4 ^ (j + 1)
        = (2 * j + 2) * (2 * j + 2) * (j.factorial ^ 2 * 4 ^ j) := by
          rw [Nat.factorial_succ]; ring
      _ ≤ (2 * j + 3) * (2 * j + 2) * (2 * j + 1).factorial :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) le_rfl) ih
      _ = (2 * (j + 1) + 1).factorial := by rw [symbol_factorial_succ]; ring

private lemma symbol_factorial_lower (j : ℕ) :
    (2 * j + 1).factorial ^ 2 ≤ 16 ^ j * j.factorial ^ 4 * (2 * j + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [symbol_factorial_succ]
    calc ((2 * j + 3) * ((2 * j + 2) * (2 * j + 1).factorial)) ^ 2
        = ((2 * j + 3) ^ 2 * (2 * j + 2) ^ 2) * (2 * j + 1).factorial ^ 2 := by ring
      _ ≤ ((2 * j + 3) ^ 2 * (2 * j + 2) ^ 2) * (16 ^ j * j.factorial ^ 4 * (2 * j + 1)) :=
          Nat.mul_le_mul_left _ ih
      _ = (16 ^ j * j.factorial ^ 4 * (2 * j + 2) ^ 2 * (2 * j + 3)) *
            ((2 * j + 3) * (2 * j + 1)) := by ring
      _ ≤ (16 ^ j * j.factorial ^ 4 * (2 * j + 2) ^ 2 * (2 * j + 3)) * (4 * (j + 1) ^ 2) :=
          Nat.mul_le_mul_left _ (by nlinarith)
      _ = 16 ^ (j + 1) * (j + 1).factorial ^ 4 * (2 * (j + 1) + 1) := by
          rw [Nat.factorial_succ]; ring

private lemma symbol_ratio_le_one (j : ℕ) : (j.factorial : ℝ) / powNorm j ≤ 1 := by
  rw [div_le_one (symbol_powNorm_pos j)]
  refine le_of_pow_le_pow_left₀ two_ne_zero (symbol_powNorm_pos j).le ?_
  rw [symbol_powNorm_sq, le_div_iff₀ (by positivity)]
  have h : (j.factorial : ℝ) ^ 2 * 4 ^ j ≤ (2 * j + 1).factorial := by
    exact_mod_cast symbol_factorial_upper j
  have hπ := Real.two_le_pi
  calc (j.factorial : ℝ) ^ 2 * 2 ^ (2 * j + 2) = 4 * ((j.factorial : ℝ) ^ 2 * 4 ^ j) := by
        rw [pow_add, pow_mul]; norm_num; ring
    _ ≤ 4 * ((2 * j + 1).factorial : ℝ) := by gcongr
    _ ≤ 2 * Real.pi * ((2 * j + 1).factorial : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

private lemma symbol_le_ratio (j : ℕ) :
    1 / 2 * (1 + (j : ℝ)) ^ (-(1 / 4) : ℝ) ≤ (j.factorial : ℝ) / powNorm j := by
  have hd := symbol_powNorm_pos j
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
  have hx : (0 : ℝ) ≤ 1 + j := by positivity
  have hpow : ((1 + (j : ℝ)) ^ (-(1 / 4) : ℝ)) ^ 4 = (1 + (j : ℝ))⁻¹ := by
    rw [← Real.rpow_mul_natCast hx]; norm_num [Real.rpow_neg_one]
  have h4 : powNorm j ^ 4 = (powNorm j ^ 2) ^ 2 := by ring
  have h2 : ((2 : ℝ) ^ (2 * j + 2)) ^ 2 = 16 * 16 ^ j := by
    rw [← pow_mul, show (2 * j + 2) * 2 = 4 * (j + 1) by ring, pow_mul, pow_succ]
    norm_num [mul_comm]
  have h : ((2 * j + 1).factorial : ℝ) ^ 2 ≤ 16 ^ j * (j.factorial : ℝ) ^ 4 * (2 * j + 1) := by
    exact_mod_cast symbol_factorial_lower j
  have hπ : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_le_four, Real.pi_pos]
  have h3 : Real.pi ^ 2 * ((2 * j + 1).factorial : ℝ) ^ 2 ≤
      16 * (16 ^ j * (j.factorial : ℝ) ^ 4 * (2 * (1 + j))) :=
    mul_le_mul hπ (h.trans (by gcongr; linarith)) (by positivity) (by norm_num)
  rw [mul_pow (1 / 2 : ℝ), hpow, div_pow (j.factorial : ℝ), h4, symbol_powNorm_sq,
    le_div_iff₀ (by positivity), div_pow (2 * Real.pi * ((2 * j + 1).factorial : ℝ)), h2,
    mul_pow (2 * Real.pi)]
  calc (1 / 2 : ℝ) ^ 4 * (1 + (j : ℝ))⁻¹ *
        ((2 * Real.pi) ^ 2 * ((2 * j + 1).factorial : ℝ) ^ 2 / (16 * 16 ^ j))
      = Real.pi ^ 2 * ((2 * j + 1).factorial : ℝ) ^ 2 / (64 * 16 ^ j * (1 + j)) := by
        field_simp; ring
    _ ≤ 16 * (16 ^ j * (j.factorial : ℝ) ^ 4 * (2 * (1 + j))) / (64 * 16 ^ j * (1 + j)) := by
        gcongr
    _ = 32 / 64 * (j.factorial : ℝ) ^ 4 := by field_simp; ring
    _ ≤ (j.factorial : ℝ) ^ 4 := by
        have : (0 : ℝ) ≤ (j.factorial : ℝ) ^ 4 := by positivity
        linarith

/-! ### The expansion (28.4) -/

/-- The `j`-th derivative at zero of the reciprocal of the affine denominator. -/
private lemma symbol_iteratedDeriv_inv (j : ℕ) (A β : ℂ) :
    iteratedDeriv j (fun t : ℂ => (A + 2 * t * β)⁻¹) 0 =
      (-1) ^ j * (j.factorial : ℂ) * (2 * β) ^ j / A ^ (j + 1) := by
  have h : (fun t : ℂ => (A + 2 * t * β)⁻¹) = fun t => (2 * β * t + A)⁻¹ := by
    funext t
    rw [show A + 2 * t * β = 2 * β * t + A by ring]
  rw [h, iteratedDeriv_eq_iterate, iter_deriv_inv_linear]
  simp only [mul_zero, zero_add]
  rw [show (-1 - (j : ℤ)) = -((j + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
    ← div_eq_mul_inv]

private lemma symbol_natAbs_le {c₀ u : ℝ} {l : ℤ} (hu : 0 ≤ u) (hl : |(l : ℝ)| ≤ c₀ * u) :
    (l.natAbs : ℝ) ≤ max c₀ 0 * u := by
  rw [Nat.cast_natAbs, Int.cast_abs]
  exact hl.trans (by gcongr; exact le_max_left _ _)

/-- The expansion (28.4) [eq:P22], for orders `j ≤ c₀ u`. -/
theorem symRead_approx (c₀ : ℝ) : ∃ C ℓ : ℝ, 0 < C ∧ 0 ≤ ℓ ∧ ∀ (u δ : ℝ) (a p : ℝ × ℝ) (l : ℤ),
    2 ≤ u → 0 < δ → C * u * δ ≤ 1 → 1 + 2 / u ≤ lenR a → lenR a ≤ 1 + 3 / u → lenR p ≤ 2 →
    |(l : ℝ)| ≤ c₀ * u → ‖symRead δ a p l - symMain (lenR a) p l‖ ≤ C * u ^ ℓ * δ ^ 2 := by
  refine ⟨max 1000 (17 * Real.exp (2 * max c₀ 0)), 2, lt_max_of_lt_left (by norm_num),
    by norm_num, fun u δ a p l hu hδ hC ha ha' hp hl => ?_⟩
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hC1 : 1000 * u * δ ≤ 1 := le_trans (by gcongr; exact le_max_left _ _) hC
  have hjm : (l.natAbs : ℝ) ≤ max c₀ 0 * u := symbol_natAbs_le hu0.le hl
  have hr : 0 < 1 - 1 / u := by
    have : 1 / u ≤ 1 / 2 := by gcongr
    linarith
  set f : ℂ → ℂ := fun t => (symD δ a (p.1 + t, p.2 + dirSign l * t))⁻¹ with hf
  set g : ℂ → ℂ := fun t => (((lenR a ^ 2 + lenR p ^ 2 : ℝ) : ℂ) +
    2 * t * (p.1 + dirSign l * p.2))⁻¹ with hg
  have hD : ∀ n : WithTop ℕ∞,
      ContDiff ℂ n (fun t : ℂ => symD δ a (p.1 + t, p.2 + dirSign l * t)) := by
    intro n; unfold symD; fun_prop
  have hE : ∀ n : WithTop ℕ∞, ContDiff ℂ n (fun t : ℂ =>
      ((lenR a ^ 2 + lenR p ^ 2 : ℝ) : ℂ) + 2 * t * (p.1 + dirSign l * p.2)) := by
    intro n; fun_prop
  have hpt : ∀ t : ℂ, ‖t‖ ≤ 1 - 1 / u → (∀ n : WithTop ℕ∞, ContDiffAt ℂ n f t) ∧
      (∀ n : WithTop ℕ∞, ContDiffAt ℂ n g t) ∧ ‖f t - g t‖ ≤ 17 * u ^ 2 * δ ^ 2 := by
    intro t ht
    obtain ⟨h1, h2, h3⟩ := symbol_expand_bounds l hu1 hδ hC1 ha ha' hp ht
    have hDne : symD δ a (p.1 + t, p.2 + dirSign l * t) ≠ 0 :=
      norm_pos_iff.1 (lt_of_lt_of_le (by positivity) h2)
    have hEne : ((lenR a ^ 2 + lenR p ^ 2 : ℝ) : ℂ) + 2 * t * (p.1 + dirSign l * p.2) ≠ 0 :=
      norm_pos_iff.1 (lt_of_lt_of_le (by positivity) h3)
    refine ⟨fun n => (hD n).contDiffAt.inv hDne, fun n => (hE n).contDiffAt.inv hEne, ?_⟩
    simp only [hf, hg]
    rw [inv_sub_inv hDne hEne, norm_div, norm_mul, norm_sub_rev,
      div_le_iff₀ (mul_pos (norm_pos_iff.2 hDne) (norm_pos_iff.2 hEne))]
    refine h1.trans (le_trans ?_
      (mul_le_mul_of_nonneg_left (mul_le_mul h2 h3 (by positivity) (norm_nonneg _))
        (by positivity)))
    have : 17 * u ^ 2 * δ ^ 2 * (5 / u * (6 / u)) = 510 * δ ^ 2 := by field_simp; ring
    rw [this]; nlinarith [sq_nonneg δ]
  have hdc : DiffContOnCl ℂ (f - g) (Metric.ball 0 (1 - 1 / u)) := by
    refine DifferentiableOn.diffContOnCl_ball (U := Metric.closedBall 0 (1 - 1 / u))
      (fun t ht => ?_) subset_rfl
    have h := hpt t (mem_closedBall_zero_iff.1 ht)
    exact (((h.1 1).differentiableAt one_ne_zero).sub
      ((h.2.1 1).differentiableAt one_ne_zero)).differentiableWithinAt
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le l.natAbs hr hdc
    (C := 17 * u ^ 2 * δ ^ 2) (fun t ht => (hpt t (mem_sphere_zero_iff_norm.1 ht).le).2.2)
  have h0 := hpt 0 (by rw [norm_zero]; exact hr.le)
  have hsub : iteratedDeriv l.natAbs (f - g) 0 =
      iteratedDeriv l.natAbs f 0 - iteratedDeriv l.natAbs g 0 :=
    iteratedDeriv_sub (h0.1 _) (h0.2.1 _)
  have hread : symRead δ a p l =
      (-Complex.I) ^ l.natAbs / (powNorm l.natAbs : ℂ) * iteratedDeriv l.natAbs f 0 := by
    unfold symRead; rw [hf]
  have hmain : symMain (lenR a) p l =
      (-Complex.I) ^ l.natAbs / (powNorm l.natAbs : ℂ) * iteratedDeriv l.natAbs g 0 := by
    have hI : Complex.I ^ l.natAbs = (-Complex.I) ^ l.natAbs * (-1) ^ l.natAbs := by
      rw [← mul_pow, neg_mul_neg, mul_one]
    rw [hg, symbol_iteratedDeriv_inv]
    unfold symMain
    rw [hI]
    ring
  rw [hread, hmain, ← mul_sub, ← hsub, norm_mul, norm_div, norm_pow, norm_neg, Complex.norm_I,
    one_pow, Complex.norm_real, Real.norm_of_nonneg (symbol_powNorm_pos _).le]
  have hgrow : (1 - 1 / u)⁻¹ ^ l.natAbs ≤ Real.exp (2 * max c₀ 0) := by
    have h1 : (1 - 1 / u)⁻¹ ≤ 1 + 2 / u := by
      rw [inv_le_iff_one_le_mul₀ hr]
      have hid : (1 + 2 / u) * (1 - 1 / u) = 1 + (u - 2) / u ^ 2 := by field_simp; ring
      have : 0 ≤ (u - 2) / u ^ 2 := div_nonneg (by linarith) (sq_nonneg u)
      linarith
    have h2 : 1 + 2 / u ≤ Real.exp (2 / u) := by
      rw [add_comm]; exact Real.add_one_le_exp _
    calc (1 - 1 / u)⁻¹ ^ l.natAbs ≤ Real.exp (2 / u) ^ l.natAbs :=
          pow_le_pow_left₀ (inv_nonneg.2 hr.le) (h1.trans h2) _
      _ = Real.exp (l.natAbs * (2 / u)) := (Real.exp_natCast_mul _ _).symm
      _ ≤ Real.exp (2 * max c₀ 0) := by
          rw [Real.exp_le_exp, mul_div_assoc', div_le_iff₀ hu0]
          linarith
  calc 1 / powNorm l.natAbs * ‖iteratedDeriv l.natAbs (f - g) 0‖
      ≤ 1 / powNorm l.natAbs *
          (l.natAbs.factorial * (17 * u ^ 2 * δ ^ 2) / (1 - 1 / u) ^ l.natAbs) := by
        have := symbol_powNorm_pos l.natAbs
        gcongr
    _ = (l.natAbs.factorial / powNorm l.natAbs) * (1 - 1 / u)⁻¹ ^ l.natAbs *
          (17 * u ^ 2 * δ ^ 2) := by rw [inv_pow]; ring
    _ ≤ 1 * Real.exp (2 * max c₀ 0) * (17 * u ^ 2 * δ ^ 2) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (symbol_ratio_le_one _) hgrow (pow_nonneg (inv_nonneg.2 hr.le) _)
            zero_le_one) (by positivity)
    _ = 17 * Real.exp (2 * max c₀ 0) * u ^ 2 * δ ^ 2 := by ring
    _ ≤ max 1000 (17 * Real.exp (2 * max c₀ 0)) * u ^ (2 : ℝ) * δ ^ 2 := by
        rw [Real.rpow_two]; gcongr; exact le_max_right _ _

/-! ### The principal part -/

/-- The principal part at `p = ± q / K`, with upper and lower bounds of its modulus, after
(28.4) [eq:P22]. -/
theorem symMain_at (c₀ : ℝ) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (u : ℝ) (a : ℝ × ℝ) (l : ℤ), 1 ≤ u →
    1 + 2 / u ≤ lenR a → lenR a ≤ 1 + 3 / u → |(l : ℝ)| ≤ c₀ * u →
    symMain (lenR a) a l = Complex.I ^ l.natAbs * (l.natAbs.factorial : ℂ) /
        (2 * (powNorm l.natAbs : ℂ)) * (((lenR a ^ (l.natAbs + 2))⁻¹ : ℝ) : ℂ) *
        ((a.1 + dirSign l * a.2) / (lenR a : ℂ)) ^ l.natAbs ∧
      symMain (lenR a) (-a) l = (-1) ^ l.natAbs * symMain (lenR a) a l ∧
      c * (1 + u) ^ (-(1 / 4) : ℝ) ≤ ‖symMain (lenR a) a l‖ ∧ ‖symMain (lenR a) a l‖ ≤ C := by
  have hm0 : 0 ≤ max c₀ 0 := le_max_right _ _
  refine ⟨1 / 4 * (1 + max c₀ 0) ^ (-(1 / 4) : ℝ) * Real.exp (-(3 * max c₀ 0 + 6)), 1,
    by positivity, one_pos, fun u a l hu ha ha' hl => ?_⟩
  have hu0 : 0 < u := by linarith
  have hα1 : 1 ≤ lenR a := le_trans (le_add_of_nonneg_right (by positivity)) ha
  have hα0 : 0 < lenR a := by linarith
  have hjm : (l.natAbs : ℝ) ≤ max c₀ 0 * u := symbol_natAbs_le hu0.le hl
  have hαc : (lenR a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hα0.ne'
  have hdc : (powNorm l.natAbs : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (symbol_powNorm_pos _).ne'
  have hid : symMain (lenR a) a l = Complex.I ^ l.natAbs * (l.natAbs.factorial : ℂ) /
        (2 * (powNorm l.natAbs : ℂ)) * (((lenR a ^ (l.natAbs + 2))⁻¹ : ℝ) : ℂ) *
        ((a.1 + dirSign l * a.2) / (lenR a : ℂ)) ^ l.natAbs := by
    unfold symMain
    rw [show lenR a ^ 2 + lenR a ^ 2 = 2 * lenR a ^ 2 by ring]
    push_cast
    rw [mul_pow (2 : ℂ), div_pow, mul_pow (2 : ℂ)]
    field_simp
    ring
  refine ⟨hid, ?_, ?_⟩
  · have hlen : lenR (-a) = lenR a := by simp [lenR]
    unfold symMain
    rw [hlen]
    simp only [Prod.fst_neg, Prod.snd_neg, Complex.ofReal_neg]
    rw [show (2 : ℂ) * (-(a.1 : ℂ) + dirSign l * -(a.2 : ℂ)) =
      -1 * (2 * ((a.1 : ℂ) + dirSign l * a.2)) by ring, mul_pow (-1 : ℂ)]
    ring
  · have hβ : ‖((a.1 : ℂ) + dirSign l * a.2) / (lenR a : ℂ)‖ = 1 := by
      rw [norm_div, symbol_norm_beta, Complex.norm_real, Real.norm_of_nonneg hα0.le,
        div_self hα0.ne']
    have hnorm : ‖symMain (lenR a) a l‖ =
        (l.natAbs.factorial : ℝ) / powNorm l.natAbs / (2 * lenR a ^ (l.natAbs + 2)) := by
      rw [hid, norm_mul, norm_mul, norm_pow (((a.1 : ℂ) + dirSign l * a.2) / (lenR a : ℂ)), hβ,
        one_pow, mul_one, norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_I, one_pow,
        one_mul, Complex.norm_natCast, Complex.norm_two, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (symbol_powNorm_pos _).le,
        Real.norm_of_nonneg (inv_nonneg.2 (pow_nonneg hα0.le _))]
      ring
    rw [hnorm]
    have hR := symbol_le_ratio l.natAbs
    have hR1 := symbol_ratio_le_one l.natAbs
    have hR0 : 0 ≤ (l.natAbs.factorial : ℝ) / powNorm l.natAbs :=
      div_nonneg (Nat.cast_nonneg _) (symbol_powNorm_pos _).le
    have hpow1 : 1 ≤ lenR a ^ (l.natAbs + 2) := one_le_pow₀ hα1
    refine ⟨?_, div_le_one_of_le₀ (by linarith) (by positivity)⟩
    have hαexp : lenR a ^ (l.natAbs + 2) ≤ Real.exp (3 * max c₀ 0 + 6) := by
      have h1 : lenR a ≤ Real.exp (3 / u) :=
        ha'.trans (by rw [add_comm]; exact Real.add_one_le_exp _)
      calc lenR a ^ (l.natAbs + 2) ≤ Real.exp (3 / u) ^ (l.natAbs + 2) :=
            pow_le_pow_left₀ hα0.le h1 _
        _ = Real.exp ((l.natAbs + 2 : ℕ) * (3 / u)) := (Real.exp_natCast_mul _ _).symm
        _ ≤ Real.exp (3 * max c₀ 0 + 6) := by
            rw [Real.exp_le_exp, mul_div_assoc', div_le_iff₀ hu0]
            push_cast
            linarith
    have hj1 : (1 + max c₀ 0) ^ (-(1 / 4) : ℝ) * (1 + u) ^ (-(1 / 4) : ℝ) ≤
        (1 + (l.natAbs : ℝ)) ^ (-(1 / 4) : ℝ) := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (by norm_num)
    rw [le_div_iff₀ (by positivity)]
    have hexp : Real.exp (-(3 * max c₀ 0 + 6)) * lenR a ^ (l.natAbs + 2) ≤ 1 := by
      rw [Real.exp_neg, inv_mul_le_one₀ (Real.exp_pos _)]
      exact hαexp
    have hP : 0 ≤ (1 + max c₀ 0) ^ (-(1 / 4) : ℝ) * (1 + u) ^ (-(1 / 4) : ℝ) := by positivity
    calc 1 / 4 * (1 + max c₀ 0) ^ (-(1 / 4) : ℝ) * Real.exp (-(3 * max c₀ 0 + 6)) *
            (1 + u) ^ (-(1 / 4) : ℝ) * (2 * lenR a ^ (l.natAbs + 2))
        = 1 / 2 * ((1 + max c₀ 0) ^ (-(1 / 4) : ℝ) * (1 + u) ^ (-(1 / 4) : ℝ)) *
            (Real.exp (-(3 * max c₀ 0 + 6)) * lenR a ^ (l.natAbs + 2)) := by ring
      _ ≤ 1 / 2 * ((1 + max c₀ 0) ^ (-(1 / 4) : ℝ) * (1 + u) ^ (-(1 / 4) : ℝ)) * 1 := by
          gcongr
      _ ≤ 1 / 2 * (1 + (l.natAbs : ℝ)) ^ (-(1 / 4) : ℝ) := by
          rw [mul_one]; gcongr
      _ ≤ (l.natAbs.factorial : ℝ) / powNorm l.natAbs := hR

private lemma symbol_norm_pow_sub {w w' : ℂ} (hw : ‖w‖ ≤ 1) (hw' : ‖w'‖ ≤ 1) (n : ℕ) :
    ‖w ^ n - w' ^ n‖ ≤ n * ‖w - w'‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hid : w ^ (n + 1) - w' ^ (n + 1) = w ^ n * (w - w') + (w ^ n - w' ^ n) * w' := by ring
    rw [hid]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow]
    have h1 : ‖w‖ ^ n * ‖w - w'‖ ≤ 1 * ‖w - w'‖ :=
      mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hw) (norm_nonneg _)
    have h2 : ‖w ^ n - w' ^ n‖ * ‖w'‖ ≤ (n * ‖w - w'‖) * 1 :=
      mul_le_mul ih hw' (norm_nonneg _) (by positivity)
    push_cast
    linarith

/-- The principal part is Lipschitz in `p` with a power of `u`; it is used for
`p = (q - k) / K`, `|k| < L`, §28.2 [sub:signal-2]. -/
theorem symMain_lipschitz (c₀ : ℝ) : ∃ C ℓ : ℝ, 0 < C ∧ 0 ≤ ℓ ∧ ∀ (u α : ℝ) (p p' : ℝ × ℝ) (l : ℤ),
    1 ≤ u → 1 ≤ α → α ≤ 4 → lenR p ≤ 2 → lenR p' ≤ 2 → |(l : ℝ)| ≤ c₀ * u →
    ‖symMain α p l - symMain α p' l‖ ≤ C * u ^ ℓ * lenR (p - p') := by
  have hm0 : 0 ≤ max c₀ 0 := le_max_right _ _
  refine ⟨18 * max c₀ 0 + 4, 1, by positivity, zero_le_one,
    fun u α p p' l hu hα _ hp hp' hl => ?_⟩
  have hu0 : 0 < u := by linarith
  have hjm : (l.natAbs : ℝ) ≤ max c₀ 0 * u := symbol_natAbs_le hu0.le hl
  have hd0 : 0 ≤ lenR (p - p') := Real.sqrt_nonneg _
  have hp0 : 0 ≤ lenR p := Real.sqrt_nonneg _
  have hp0' : 0 ≤ lenR p' := Real.sqrt_nonneg _
  -- the principal part in terms of `w = 2β / A`
  have hform : ∀ q : ℝ × ℝ, symMain α q l =
      Complex.I ^ l.natAbs * ((l.natAbs.factorial : ℂ) / (powNorm l.natAbs : ℂ)) *
        ((2 * ((q.1 : ℂ) + dirSign l * q.2) / ((α ^ 2 + lenR q ^ 2 : ℝ) : ℂ)) ^ l.natAbs *
          ((α ^ 2 + lenR q ^ 2 : ℝ) : ℂ)⁻¹) := by
    intro q
    unfold symMain
    rw [div_pow (2 * ((q.1 : ℂ) + dirSign l * q.2))]
    ring
  set β : ℂ := (p.1 : ℂ) + dirSign l * p.2 with hβ
  set β' : ℂ := (p'.1 : ℂ) + dirSign l * p'.2 with hβ'
  set A : ℝ := α ^ 2 + lenR p ^ 2 with hA
  set A' : ℝ := α ^ 2 + lenR p' ^ 2 with hA'
  have hnβ : ‖β‖ = lenR p := symbol_norm_beta p l
  have hnβ' : ‖β'‖ = lenR p' := symbol_norm_beta p' l
  have hββ : ‖β - β'‖ = lenR (p - p') := by
    have h : β - β' = ((p - p').1 : ℂ) + dirSign l * (p - p').2 := by
      rw [hβ, hβ', Prod.fst_sub, Prod.snd_sub]; push_cast; ring
    rw [h, symbol_norm_beta]
  have hA1 : 1 ≤ A := by nlinarith [sq_nonneg (lenR p)]
  have hA1' : 1 ≤ A' := by nlinarith [sq_nonneg (lenR p')]
  have hA0 : 0 < A := by linarith
  have hA0' : 0 < A' := by linarith
  have hlen : |lenR p' - lenR p| ≤ lenR (p - p') := by
    rw [← hnβ, ← hnβ', ← hββ, norm_sub_rev β β']
    exact abs_norm_sub_norm_le _ _
  have hinv : |A⁻¹ - A'⁻¹| ≤ 4 * lenR (p - p') := by
    rw [inv_sub_inv hA0.ne' hA0'.ne', abs_div, abs_of_pos (mul_pos hA0 hA0')]
    refine (div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le hA1 hA1')).trans ?_
    have h : A' - A = (lenR p' - lenR p) * (lenR p' + lenR p) := by rw [hA, hA']; ring
    rw [h, abs_mul, abs_of_nonneg (add_nonneg hp0' hp0), mul_comm 4]
    exact mul_le_mul hlen (by linarith) (add_nonneg hp0' hp0) hd0
  have hinvc : ‖(A : ℂ)⁻¹ - (A' : ℂ)⁻¹‖ ≤ 4 * lenR (p - p') := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    exact hinv
  have hnA : ‖(A : ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hA0.le]
    exact inv_le_one_of_one_le₀ hA1
  have hw : ∀ (z : ℂ) (r : ℝ), ‖z‖ = r → ‖2 * z / ((α ^ 2 + r ^ 2 : ℝ) : ℂ)‖ ≤ 1 := by
    intro z r hz
    have hr : 0 ≤ r := hz ▸ norm_nonneg z
    have hpos : 0 < α ^ 2 + r ^ 2 := by nlinarith
    rw [norm_div, norm_mul, Complex.norm_two, hz, Complex.norm_real, Real.norm_of_nonneg hpos.le,
      div_le_one hpos]
    nlinarith [sq_nonneg (α - r), mul_le_mul_of_nonneg_right hα hr]
  have hw1 : ‖2 * β / (A : ℂ)‖ ≤ 1 := hw β _ hnβ
  have hw1' : ‖2 * β' / (A' : ℂ)‖ ≤ 1 := hw β' _ hnβ'
  have hdw : ‖2 * β / (A : ℂ) - 2 * β' / (A' : ℂ)‖ ≤ 18 * lenR (p - p') := by
    have h : 2 * β / (A : ℂ) - 2 * β' / (A' : ℂ) =
        2 * ((β - β') * (A : ℂ)⁻¹ + β' * ((A : ℂ)⁻¹ - (A' : ℂ)⁻¹)) := by ring
    rw [h, norm_mul, Complex.norm_two]
    have h1 : ‖(β - β') * (A : ℂ)⁻¹‖ ≤ lenR (p - p') * 1 := by
      rw [norm_mul, hββ]; exact mul_le_mul_of_nonneg_left hnA hd0
    have h2 : ‖β' * ((A : ℂ)⁻¹ - (A' : ℂ)⁻¹)‖ ≤ 2 * (4 * lenR (p - p')) := by
      rw [norm_mul, hnβ']
      exact mul_le_mul hp' hinvc (norm_nonneg _) zero_le_two
    linarith [norm_add_le ((β - β') * (A : ℂ)⁻¹) (β' * ((A : ℂ)⁻¹ - (A' : ℂ)⁻¹))]
  have hmain : ‖(2 * β / (A : ℂ)) ^ l.natAbs * (A : ℂ)⁻¹ -
      (2 * β' / (A' : ℂ)) ^ l.natAbs * (A' : ℂ)⁻¹‖
        ≤ (18 * l.natAbs + 4) * lenR (p - p') := by
    have h : (2 * β / (A : ℂ)) ^ l.natAbs * (A : ℂ)⁻¹ -
          (2 * β' / (A' : ℂ)) ^ l.natAbs * (A' : ℂ)⁻¹ =
        ((2 * β / (A : ℂ)) ^ l.natAbs - (2 * β' / (A' : ℂ)) ^ l.natAbs) * (A : ℂ)⁻¹ +
          (2 * β' / (A' : ℂ)) ^ l.natAbs * ((A : ℂ)⁻¹ - (A' : ℂ)⁻¹) := by ring
    rw [h]
    have h1 : ‖((2 * β / (A : ℂ)) ^ l.natAbs - (2 * β' / (A' : ℂ)) ^ l.natAbs) * (A : ℂ)⁻¹‖
        ≤ (l.natAbs * (18 * lenR (p - p'))) * 1 := by
      rw [norm_mul]
      exact mul_le_mul ((symbol_norm_pow_sub hw1 hw1' _).trans
        (mul_le_mul_of_nonneg_left hdw (Nat.cast_nonneg _))) hnA (norm_nonneg _) (by positivity)
    have h2 : ‖(2 * β' / (A' : ℂ)) ^ l.natAbs * ((A : ℂ)⁻¹ - (A' : ℂ)⁻¹)‖
        ≤ 1 * (4 * lenR (p - p')) := by
      rw [norm_mul, norm_pow]
      exact mul_le_mul (pow_le_one₀ (norm_nonneg _) hw1') hinvc (norm_nonneg _) zero_le_one
    linarith [norm_add_le
      (((2 * β / (A : ℂ)) ^ l.natAbs - (2 * β' / (A' : ℂ)) ^ l.natAbs) * (A : ℂ)⁻¹)
      ((2 * β' / (A' : ℂ)) ^ l.natAbs * ((A : ℂ)⁻¹ - (A' : ℂ)⁻¹))]
  rw [hform p, hform p', ← mul_sub, norm_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul,
    norm_div, Complex.norm_natCast, Complex.norm_real,
    Real.norm_of_nonneg (symbol_powNorm_pos _).le, Real.rpow_one]
  refine (mul_le_mul (symbol_ratio_le_one _) hmain (norm_nonneg _) zero_le_one).trans ?_
  rw [one_mul]
  exact mul_le_mul_of_nonneg_right (by nlinarith) hd0

end AndersonEdge.Chart
