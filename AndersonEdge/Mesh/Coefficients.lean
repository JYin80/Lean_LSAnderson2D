module

public import AndersonEdge.Mesh.Folding
public import AndersonEdge.Mesh.Moments
public import AndersonEdge.Mesh.Offset

/-!
# Fourier coefficients on two meshes

The coefficients of the noise, of `Y`, of its gradients and of `Z` for two meshes with one white
noise, before (8.8) [disp:proxy:8]. All differences are Gaussian polynomials of degree at most two.
-/

@[expose] public section

open MeasureTheory Anderson2D.Fourier Anderson2D.Grid

noncomputable section

namespace AndersonEdge

/-- The four directed unit steps, as integer vectors. -/
def IsStep (e : ℤ × ℤ) : Prop := e = (1, 0) ∨ e = (-1, 0) ∨ e = (0, 1) ∨ e = (0, -1)

/-! ### Characters at integer frequencies -/

/-- The characters of the grid have modulus one, §3.1 [ext:2.1]. -/
private lemma coefficients_norm_phase {N : ℕ} [NeZero N] (k x : Site N) : ‖phase N k x‖ = 1 := by
  simp only [phase, norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, mul_one]

/-- Reflecting the frequency conjugates a character, §3.1 [ext:2.1]. -/
private lemma coefficients_phase_neg {N : ℕ} [NeZero N] (k x : Site N) :
    phase N (-k) x = (starRingEnd ℂ) (phase N k x) := by
  simp only [phase, map_mul, Prod.fst_neg, Prod.snd_neg, neg_mul, AddChar.map_neg_eq_conj]

/-- A character is multiplicative in the frequency, §3.1 [ext:2.1]. -/
private lemma coefficients_phase_add {N : ℕ} [NeZero N] (k l x : Site N) :
    phase N (k + l) x = phase N k x * phase N l x := by
  simp only [phase, Prod.fst_add, Prod.snd_add, add_mul, AddChar.map_add_eq_mul]
  ring

/-- A character at an integer frequency and an integer point, §8.4 [ss:proxy:4]. -/
private lemma coefficients_phase_int {N : ℕ} [NeZero N] (k a : ℤ × ℤ) :
    phase N (lowSite N k) (lowSite N a) =
      Complex.exp (Complex.I * ((2 * Real.pi * (k.1 * a.1 + k.2 * a.2) / N : ℝ) : ℂ)) := by
  simp only [phase, lowSite, ← Int.cast_mul, ZMod.stdAddChar_coe]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- A site of the grid is an integer point, §8.4 [ss:proxy:4]. -/
private lemma coefficients_site {N : ℕ} [NeZero N] (x : Site N) :
    lowSite N ((x.1.val : ℤ), (x.2.val : ℤ)) = x := by
  simp [lowSite]

/-- The exponential is Lipschitz on the imaginary axis, §8.4 [ss:proxy:4]. -/
private lemma coefficients_exp_sub (x y : ℝ) :
    ‖Complex.exp (Complex.I * x) - Complex.exp (Complex.I * y)‖ ≤ |x - y| := by
  have e : Complex.exp (Complex.I * x) - Complex.exp (Complex.I * y) =
      Complex.exp (Complex.I * y) * (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast
    ring
  rw [e, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- The first order Taylor bound of the exponential on the imaginary axis, §8.4 [ss:proxy:4]. -/
private lemma coefficients_exp_taylor (x : ℝ) :
    ‖Complex.exp (Complex.I * x) - 1 - Complex.I * x‖ ≤ 2 * x ^ 2 := by
  have hn : ‖Complex.I * (x : ℂ)‖ = |x| := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  rcases le_total |x| 1 with h | h
  · refine (Complex.norm_exp_sub_one_sub_id_le (hn.trans_le h)).trans ?_
    rw [hn, sq_abs]
    nlinarith [sq_nonneg x]
  · refine (norm_sub_le _ _).trans ?_
    have h1 : ‖Complex.exp (Complex.I * x) - 1‖ ≤ |x| := by
      rw [← Real.norm_eq_abs]
      exact Real.norm_exp_I_mul_ofReal_sub_one_le
    rw [hn, ← sq_abs]
    nlinarith

/-- The length of an integer frequency, §8.4 [ss:proxy:4]. -/
private lemma coefficients_len (k : ℤ × ℤ) :
    0 ≤ Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ∧
      Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ 2 = (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 ∧
      |(k.1 : ℝ)| ≤ Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ∧
      |(k.2 : ℝ)| ≤ Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) := by
  refine ⟨Real.sqrt_nonneg _, Real.sq_sqrt (by positivity), Real.abs_le_sqrt ?_,
    Real.abs_le_sqrt ?_⟩
  · linarith [sq_nonneg (k.2 : ℝ)]
  · linarith [sq_nonneg (k.1 : ℝ)]

/-- The characters sampled at the corners of two cells with a common piece differ by `C|k|/n`,
§8.4 [ss:proxy:4]. -/
private lemma coefficients_phase_sub {N N' : ℕ} [NeZero N] [NeZero N'] {ι : Type*}
    {S : ι → Set (ℝ × ℝ)} {c : ι → Site N} {c' : ι → Site N'} (hc : IsRefined N S c)
    (hc' : IsRefined N' S c') {i : ι} (hi : (S i).Nonempty) (k : ℤ × ℤ) :
    ‖star (phase N (lowSite N k) (c i)) - star (phase N' (lowSite N' k) (c' i))‖ ≤
      26 * Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) / (min N N' : ℕ) := by
  obtain ⟨h0, -, h1, h2⟩ := coefficients_len k
  set κ := Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)
  obtain ⟨g1, g2⟩ := meshCell_corner_le hc hc' hi
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hN' : (0 : ℝ) < N' := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N'))
  have hn : (0 : ℝ) < (min N N' : ℕ) := by
    rw [Nat.cast_min]
    exact lt_min hN hN'
  have hs : 1 / (N : ℝ) + 1 / N' ≤ 2 / (min N N' : ℕ) := by
    have e1 : 1 / (N : ℝ) ≤ 1 / (min N N' : ℕ) :=
      one_div_le_one_div_of_le hn (by exact_mod_cast min_le_left N N')
    have e2 : 1 / (N' : ℝ) ≤ 1 / (min N N' : ℕ) :=
      one_div_le_one_div_of_le hn (by exact_mod_cast min_le_right N N')
    calc 1 / (N : ℝ) + 1 / N' ≤ 1 / (min N N' : ℕ) + 1 / (min N N' : ℕ) := add_le_add e1 e2
      _ = 2 / (min N N' : ℕ) := by ring
  rw [← star_sub, norm_star, ← coefficients_site (c i), ← coefficients_site (c' i),
    coefficients_phase_int, coefficients_phase_int]
  refine (coefficients_exp_sub _ _).trans ?_
  push_cast
  set a1 := ((c i).1.val : ℝ) / N - (c' i).1.val / N' with ha1
  set a2 := ((c i).2.val : ℝ) / N - (c' i).2.val / N' with ha2
  have e : 2 * Real.pi * ((k.1 : ℝ) * (c i).1.val + k.2 * (c i).2.val) / N -
      2 * Real.pi * ((k.1 : ℝ) * (c' i).1.val + k.2 * (c' i).2.val) / N' =
      2 * Real.pi * (k.1 * a1 + k.2 * a2) := by
    rw [ha1, ha2]
    ring
  rw [e, abs_mul, abs_of_pos Real.two_pi_pos, ← Nat.cast_min]
  have h3 : |(k.1 : ℝ) * a1 + k.2 * a2| ≤ κ * (2 / (min N N' : ℕ)) + κ * (2 / (min N N' : ℕ)) := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul h1 (g1.trans hs) (abs_nonneg _) h0
    · rw [abs_mul]
      exact mul_le_mul h2 (g2.trans hs) (abs_nonneg _) h0
  have hπ : 2 * Real.pi ≤ 6.5 := by linarith [Real.pi_lt_d2]
  calc 2 * Real.pi * |(k.1 : ℝ) * a1 + k.2 * a2|
      ≤ 6.5 * (κ * (2 / (min N N' : ℕ)) + κ * (2 / (min N N' : ℕ))) :=
        mul_le_mul hπ h3 (abs_nonneg _) (by norm_num)
    _ = 26 * κ / (min N N' : ℕ) := by ring

/-- One directed step of a character and its limit: `|N(e_k(e) - 1)| ≤ C|k|` and
`|N(e_k(e) - 1) - 2πi k·e| ≤ C|k|²/N`, §8.4 [ss:proxy:4]. -/
private lemma coefficients_step_le {N : ℕ} [NeZero N] (k : ℤ × ℤ) {e : ℤ × ℤ} (he : IsStep e) :
    ‖(N : ℂ) * (phase N (lowSite N k) (lowSite N e) - 1)‖ ≤
        7 * Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ∧
      ‖(N : ℂ) * (phase N (lowSite N k) (lowSite N e) - 1) -
          Complex.I * ((2 * Real.pi * (k.1 * e.1 + k.2 * e.2) : ℝ) : ℂ)‖ ≤
        80 * Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ 2 / N := by
  obtain ⟨h0, -, h1, h2⟩ := coefficients_len k
  set κ := Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hke : |(k.1 : ℝ) * e.1 + k.2 * e.2| ≤ κ := by
    rcases he with rfl | rfl | rfl | rfl <;> simpa using by assumption
  set θ : ℝ := 2 * Real.pi * (k.1 * e.1 + k.2 * e.2) with hθ
  have hθ1 : |θ| ≤ 2 * Real.pi * κ := by
    rw [hθ, abs_mul, abs_of_pos Real.two_pi_pos]
    exact mul_le_mul_of_nonneg_left hke Real.two_pi_pos.le
  have hπ : 2 * Real.pi ≤ 6.3 := by linarith [Real.pi_lt_d2]
  have hθ2 : |θ| ≤ 6.3 * κ := hθ1.trans (mul_le_mul_of_nonneg_right hπ h0)
  have hp : phase N (lowSite N k) (lowSite N e) =
      Complex.exp (Complex.I * ((θ / N : ℝ) : ℂ)) := coefficients_phase_int k e
  rw [hp]
  constructor
  · rw [norm_mul, Complex.norm_natCast]
    have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ / N)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hN] at h
    calc (N : ℝ) * ‖Complex.exp (Complex.I * ((θ / N : ℝ) : ℂ)) - 1‖
        ≤ N * (|θ| / N) := mul_le_mul_of_nonneg_left h hN.le
      _ = |θ| := by field_simp
      _ ≤ 7 * κ := by linarith
  · have e1 : (N : ℂ) * (Complex.exp (Complex.I * ((θ / N : ℝ) : ℂ)) - 1) - Complex.I * (θ : ℂ) =
        N * (Complex.exp (Complex.I * ((θ / N : ℝ) : ℂ)) - 1 - Complex.I * ((θ / N : ℝ) : ℂ)) := by
      push_cast
      field_simp
    rw [e1, norm_mul, Complex.norm_natCast]
    have h3 : θ ^ 2 ≤ 40 * κ ^ 2 := by
      have h := pow_le_pow_left₀ (abs_nonneg _) hθ2 2
      rw [sq_abs] at h
      nlinarith [sq_nonneg κ]
    calc (N : ℝ) * ‖Complex.exp (Complex.I * ((θ / N : ℝ) : ℂ)) - 1 -
            Complex.I * ((θ / N : ℝ) : ℂ)‖
        ≤ N * (2 * (θ / N) ^ 2) := mul_le_mul_of_nonneg_left (coefficients_exp_taylor _) hN.le
      _ = 2 * θ ^ 2 / N := by field_simp
      _ ≤ 80 * κ ^ 2 / N := div_le_div_of_nonneg_right (by linarith) hN.le

/-- One directed step of a character on two meshes, §8.4 [ss:proxy:4]. -/
private lemma coefficients_step_sub {N N' : ℕ} [NeZero N] [NeZero N'] (k : ℤ × ℤ) {e : ℤ × ℤ}
    (he : IsStep e) :
    ‖(N : ℂ) * (phase N (lowSite N k) (lowSite N e) - 1) -
        (N' : ℂ) * (phase N' (lowSite N' k) (lowSite N' e) - 1)‖ ≤
      160 * Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ 2 / (min N N' : ℕ) := by
  have h1 := (coefficients_step_le (N := N) k he).2
  have h2 := (coefficients_step_le (N := N') k he).2
  set κ := Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)
  have hn : (0 : ℝ) < (min N N' : ℕ) := by
    exact_mod_cast lt_min (Nat.pos_of_ne_zero (NeZero.ne N)) (Nat.pos_of_ne_zero (NeZero.ne N'))
  have h3 : 80 * κ ^ 2 / N ≤ 80 * κ ^ 2 / (min N N' : ℕ) :=
    div_le_div_of_nonneg_left (by positivity) hn (by exact_mod_cast min_le_left N N')
  have h4 : 80 * κ ^ 2 / N' ≤ 80 * κ ^ 2 / (min N N' : ℕ) :=
    div_le_div_of_nonneg_left (by positivity) hn (by exact_mod_cast min_le_right N N')
  rw [← sub_sub_sub_cancel_right _ _
    (Complex.I * ((2 * Real.pi * (k.1 * e.1 + k.2 * e.2) : ℝ) : ℂ))]
  refine (norm_sub_le _ _).trans ((add_le_add (h1.trans h3) (h2.trans h4)).trans (le_of_eq ?_))
  ring

/-! ### The symbol of `L_N` on two meshes -/

/-- The symbol `ρ` is nonnegative, §3.1 [ext:2.1]. -/
private lemma coefficients_symbol_nonneg {N : ℕ} (k : Site N) : 0 ≤ gridSymbol k := by
  unfold gridSymbol
  positivity

/-- `ρ(k)` through the characters at the two unit steps, §3.1 [ext:2.1]. -/
private lemma coefficients_symbol_eq {N : ℕ} [NeZero N] (k : Site N) :
    gridSymbol k = ‖(N : ℂ) * (phase N k (lowSite N (1, 0)) - 1)‖ ^ 2 +
      ‖(N : ℂ) * (phase N k (lowSite N (0, 1)) - 1)‖ ^ 2 := by
  have h : ∀ j : ZMod N, ‖(ZMod.stdAddChar j : ℂ) - 1‖ ^ 2 =
      4 * Real.sin (Real.pi * j.val / N) ^ 2 := by
    intro j
    have h : (ZMod.stdAddChar j : ℂ) =
        Complex.exp (Complex.I * ((2 * Real.pi * j.val / N : ℝ) : ℂ)) := by
      rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
      congr 1
      push_cast
      ring
    have harg : 2 * Real.pi * j.val / N / 2 = Real.pi * j.val / N := by ring
    rw [h, Complex.norm_exp_I_mul_ofReal_sub_one, harg, Real.norm_eq_abs, sq_abs]
    ring
  have h1 : phase N k (lowSite N (1, 0)) = ZMod.stdAddChar k.1 := by simp [phase, lowSite]
  have h2 : phase N k (lowSite N (0, 1)) = ZMod.stdAddChar k.2 := by simp [phase, lowSite]
  rw [h1, h2, norm_mul, norm_mul, mul_pow, mul_pow, h, h, gridSymbol, Complex.norm_natCast]
  ring

/-- The symbol `ρ` is even, §3.1 [ext:2.1]. -/
private lemma coefficients_symbol_neg {N : ℕ} [NeZero N] (k : Site N) :
    gridSymbol (-k) = gridSymbol k := by
  have h : ∀ e : Site N, ‖(N : ℂ) * (phase N (-k) e - 1)‖ = ‖(N : ℂ) * (phase N k e - 1)‖ :=
    fun e => by
      have h1 : phase N (-k) e - 1 = (starRingEnd ℂ) (phase N k e - 1) := by
        rw [map_sub, map_one, coefficients_phase_neg]
      rw [norm_mul, norm_mul, h1, RCLike.norm_conj]
  rw [coefficients_symbol_eq, coefficients_symbol_eq, h, h]

/-- The symbols of the two meshes at one integer frequency, §8.4 [ss:proxy:4]. -/
private lemma coefficients_symbol_sub {N N' : ℕ} [NeZero N] [NeZero N'] (k : ℤ × ℤ) :
    |gridSymbol (lowSite N k) - gridSymbol (lowSite N' k)| ≤
      4500 * Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ 3 / (min N N' : ℕ) := by
  have key : ∀ e, IsStep e → |‖(N : ℂ) * (phase N (lowSite N k) (lowSite N e) - 1)‖ ^ 2 -
      ‖(N' : ℂ) * (phase N' (lowSite N' k) (lowSite N' e) - 1)‖ ^ 2| ≤
      2240 * Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ 3 / (min N N' : ℕ) := by
    intro e he
    have h1 := (coefficients_step_le (N := N) k he).1
    have h2 := (coefficients_step_le (N := N') k he).1
    have h3 := (abs_norm_sub_norm_le _ _).trans (coefficients_step_sub (N := N) (N' := N') k he)
    have h0 := (coefficients_len k).1
    set κ := Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)
    set u := ‖(N : ℂ) * (phase N (lowSite N k) (lowSite N e) - 1)‖
    set u' := ‖(N' : ℂ) * (phase N' (lowSite N' k) (lowSite N' e) - 1)‖
    have hu : 0 ≤ u := norm_nonneg _
    have hu' : 0 ≤ u' := norm_nonneg _
    have e1 : u ^ 2 - u' ^ 2 = (u - u') * (u + u') := by ring
    rw [e1, abs_mul, abs_of_nonneg (add_nonneg hu hu')]
    calc |u - u'| * (u + u') ≤ 160 * κ ^ 2 / (min N N' : ℕ) * (14 * κ) :=
          mul_le_mul h3 (by linarith) (by positivity) (by positivity)
      _ = 2240 * κ ^ 3 / (min N N' : ℕ) := by ring
  have h0 := (coefficients_len k).1
  rw [coefficients_symbol_eq, coefficients_symbol_eq, add_sub_add_comm]
  refine (abs_add_le _ _).trans ((add_le_add (key (1, 0) (Or.inl rfl))
    (key (0, 1) (Or.inr (Or.inr (Or.inl rfl))))).trans ?_)
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  linarith [pow_nonneg h0 3]

/-- The multiplier of `Y` at two parameters and two symbols, §8.4 [ss:proxy:4]. -/
private lemma coefficients_mult_core {r r' t t' κ n : ℝ} (hr : 0 < r) (hr' : 0 < r') (hκ : 0 < κ)
    (hn : 0 < n) (ht : 16 * κ ^ 2 ≤ t) (ht' : 16 * κ ^ 2 ≤ t') (h : |t - t'| ≤ 4500 * κ ^ 3 / n) :
    |r / (r ^ 2 + t) - r' / (r' ^ 2 + t')| ≤ |r - r'| / (r * r') + 36 / n := by
  have hκ2 : 0 < κ ^ 2 := by positivity
  have ht0 : 0 < t := by linarith
  have ht0' : 0 < t' := by linarith
  have e : r / (r ^ 2 + t) - r' / (r' ^ 2 + t') =
      (r - r') * ((t - r * r') / ((r ^ 2 + t) * (r' ^ 2 + t))) -
        r' * (t - t') / ((r' ^ 2 + t) * (r' ^ 2 + t')) := by
    field_simp
    ring
  rw [e]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, div_eq_mul_one_div |r - r'|]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_div, abs_of_pos (by positivity : 0 < (r ^ 2 + t) * (r' ^ 2 + t)),
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : |t - r * r'| ≤ t + r * r' := by
      rw [abs_le]
      constructor <;> nlinarith [mul_pos hr hr']
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_
    nlinarith [mul_nonneg ht0.le (sq_nonneg (r - r')), mul_pos ht0 (mul_pos hr hr'), sq_nonneg t]
  · rw [abs_div, abs_mul, abs_of_pos hr',
      abs_of_pos (by positivity : 0 < (r' ^ 2 + t) * (r' ^ 2 + t'))]
    have h2 : 16 * κ ^ 2 * (8 * r' * κ) ≤ (r' ^ 2 + t) * (r' ^ 2 + t') := by
      refine mul_le_mul (by nlinarith) ?_ (by positivity) (by positivity)
      nlinarith [sq_nonneg (r' - 4 * κ)]
    calc r' * |t - t'| / ((r' ^ 2 + t) * (r' ^ 2 + t'))
        ≤ r' * (4500 * κ ^ 3 / n) / (16 * κ ^ 2 * (8 * r' * κ)) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h hr'.le) (by positivity) h2
      _ = 4500 / 128 / n := by
          field_simp
          norm_num
      _ ≤ 36 / n := div_le_div_of_nonneg_right (by norm_num) hn.le

/-- The gradient multiplier at two parameters, two symbols and two steps, §8.4 [ss:proxy:4]. -/
private lemma coefficients_grad_core {r r' t t' κ n : ℝ} {b b' : ℂ} (hr : 0 < r) (hr' : 0 < r')
    (hκ : 0 < κ) (hn : 0 < n) (ht : 16 * κ ^ 2 ≤ t) (ht' : 16 * κ ^ 2 ≤ t')
    (h : |t - t'| ≤ 4500 * κ ^ 3 / n) (hb : ‖b - b'‖ ≤ 160 * κ ^ 2 / n) (hb' : ‖b'‖ ≤ 7 * κ) :
    (r ^ 2 + t ≠ 0 ∧ r' ^ 2 + t' ≠ 0) ∧
      ‖b * ((r ^ 2 + t : ℝ) : ℂ)⁻¹ - b' * ((r' ^ 2 + t' : ℝ) : ℂ)⁻¹‖ ≤
        |r - r'| * (r + r') / (r * r' ^ 2) + 134 / n := by
  have hκ2 : 0 < κ ^ 2 := by positivity
  have ht0 : 0 < t := by linarith
  have ht0' : 0 < t' := by linarith
  have hD : 0 < r ^ 2 + t := by positivity
  have hD' : 0 < r' ^ 2 + t' := by positivity
  refine ⟨⟨hD.ne', hD'.ne'⟩, ?_⟩
  have e : b * ((r ^ 2 + t : ℝ) : ℂ)⁻¹ - b' * ((r' ^ 2 + t' : ℝ) : ℂ)⁻¹ =
      (b - b') * ((r ^ 2 + t : ℝ) : ℂ)⁻¹ -
        b' * ((((r - r') * (r + r') + (t - t')) / ((r ^ 2 + t) * (r' ^ 2 + t')) : ℝ) : ℂ) := by
    have h1 : (((r - r') * (r + r') + (t - t')) / ((r ^ 2 + t) * (r' ^ 2 + t')) : ℝ) =
        (r' ^ 2 + t')⁻¹ - (r ^ 2 + t)⁻¹ := by
      field_simp
      ring
    rw [h1]
    push_cast
    ring
  rw [e]
  have h1 : ‖(b - b') * ((r ^ 2 + t : ℝ) : ℂ)⁻¹‖ ≤ 10 / n := by
    rw [norm_mul, norm_inv, Complex.norm_of_nonneg hD.le, ← div_eq_mul_inv]
    calc ‖b - b'‖ / (r ^ 2 + t) ≤ 160 * κ ^ 2 / n / (16 * κ ^ 2) :=
          div_le_div₀ (by positivity) hb (by positivity) (by nlinarith [sq_nonneg r])
      _ = 10 / n := by
          field_simp
          norm_num
  have h2 : ‖b' * ((((r - r') * (r + r') + (t - t')) / ((r ^ 2 + t) * (r' ^ 2 + t')) : ℝ) : ℂ)‖ ≤
      |r - r'| * (r + r') / (r * r' ^ 2) + 124 / n := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hD hD')]
    have h3 : |(r - r') * (r + r') + (t - t')| ≤ |r - r'| * (r + r') + 4500 * κ ^ 3 / n := by
      refine (abs_add_le _ _).trans (add_le_add (le_of_eq ?_) h)
      rw [abs_mul, abs_of_pos (add_pos hr hr')]
    have h4 : 8 * r * κ * r' ^ 2 ≤ (r ^ 2 + t) * (r' ^ 2 + t') := by
      refine mul_le_mul ?_ (by linarith) (by positivity) (by positivity)
      nlinarith [sq_nonneg (r - 4 * κ)]
    have h5 : 16 * κ ^ 2 * (16 * κ ^ 2) ≤ (r ^ 2 + t) * (r' ^ 2 + t') :=
      mul_le_mul (by nlinarith [sq_nonneg r]) (by nlinarith [sq_nonneg r']) (by positivity)
        (by positivity)
    have h6 : 0 ≤ |r - r'| * (r + r') := by positivity
    calc ‖b'‖ * (|(r - r') * (r + r') + (t - t')| / ((r ^ 2 + t) * (r' ^ 2 + t')))
        ≤ 7 * κ * ((|r - r'| * (r + r') + 4500 * κ ^ 3 / n) / ((r ^ 2 + t) * (r' ^ 2 + t'))) :=
          mul_le_mul hb' (div_le_div_of_nonneg_right h3 (by positivity)) (by positivity)
            (by positivity)
      _ = 7 * κ * (|r - r'| * (r + r')) / ((r ^ 2 + t) * (r' ^ 2 + t')) +
            7 * κ * (4500 * κ ^ 3 / n) / ((r ^ 2 + t) * (r' ^ 2 + t')) := by ring
      _ ≤ 7 * κ * (|r - r'| * (r + r')) / (8 * r * κ * r' ^ 2) +
            7 * κ * (4500 * κ ^ 3 / n) / (16 * κ ^ 2 * (16 * κ ^ 2)) :=
          add_le_add (div_le_div_of_nonneg_left (by positivity) (by positivity) h4)
            (div_le_div_of_nonneg_left (by positivity) (by positivity) h5)
      _ = 7 / 8 * (|r - r'| * (r + r') / (r * r' ^ 2)) + 31500 / 256 / n := by
          field_simp
          ring
      _ ≤ |r - r'| * (r + r') / (r * r' ^ 2) + 124 / n := by
          refine add_le_add ?_ (div_le_div_of_nonneg_right (by norm_num) hn.le)
          have h7 : 0 ≤ |r - r'| * (r + r') / (r * r' ^ 2) := by positivity
          linarith
  refine (norm_sub_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
  ring

/-- For `|k|_∞ ≤ n^{1/4}` and `n ≥ 3` the frequency is its own least representative,
§8.4 [ss:proxy:4]. -/
private lemma coefficients_freqSq {N n : ℕ} [NeZero N] (hn : 3 ≤ n) (hnN : n ≤ N) {k : ℤ × ℤ}
    (hk : (max |k.1| |k.2|) ^ 4 ≤ (n : ℤ)) :
    freqSq (lowSite N k) = (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 := by
  have h2 : 2 * max |k.1| |k.2| < (n : ℤ) := by
    have h0 : 0 ≤ max |k.1| |k.2| := (abs_nonneg _).trans (le_max_left _ _)
    generalize max |k.1| |k.2| = M at hk h0
    rcases le_or_gt M 1 with h | h
    · omega
    · have h3 : (2 : ℤ) ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ (by norm_num) (by omega) 3
      nlinarith
  have h : ∀ z : ℤ, |z| ≤ max |k.1| |k.2| → (z : ZMod N).valMinAbs = z := by
    intro z hz
    rw [ZMod.valMinAbs_spec]
    have := abs_le.1 hz
    exact ⟨rfl, by omega, by omega⟩
  rw [freqSq, lowSite, h _ (le_max_left _ _), h _ (le_max_right _ _)]

/-- For `|k|_∞ ≤ n^{1/4}` and `n ≤ 2` one has `|k| ≤ 2`, §8.4 [ss:proxy:4]. -/
private lemma coefficients_len_le {n : ℕ} (hn : n < 3) {k : ℤ × ℤ}
    (hk : (max |k.1| |k.2|) ^ 4 ≤ (n : ℤ)) :
    Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ≤ 2 := by
  have h1 : max |k.1| |k.2| ≤ 1 := by
    by_contra h
    have h3 : (2 : ℤ) ^ 4 ≤ max |k.1| |k.2| ^ 4 := pow_le_pow_left₀ (by norm_num) (by omega) 4
    omega
  have h : ∀ z : ℤ, |z| ≤ 1 → (z : ℝ) ^ 2 ≤ 1 := by
    intro z hz
    rw [sq_le_one_iff_abs_le_one]
    exact_mod_cast hz
  refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
  linarith [h _ ((le_max_left _ _).trans h1), h _ ((le_max_right _ _).trans h1)]

/-- An integer step is one of the four directed steps of the grid, §8.4 [ss:proxy:4]. -/
private lemma coefficients_step_site (N : ℕ) {e : ℤ × ℤ} (he : IsStep e) :
    lowSite N e = (1, 0) ∨ lowSite N e = -(1, 0) ∨ lowSite N e = (0, 1) ∨
      lowSite N e = -(0, 1) := by
  rcases he with rfl | rfl | rfl | rfl <;> simp [lowSite]

/-- The gradient multiplier has modulus at most one, before (8.7) [disp:proxy:7]. -/
private lemma coefficients_grad_le_one {N : ℕ} [NeZero N] {r : ℝ} (hr : 0 < r) {e : ℤ × ℤ}
    (he : IsStep e) (k : Site N) : ‖gradSymbol r (lowSite N e) k‖ ≤ 1 := by
  refine ((massField_gradient hr (coefficients_step_site N he)).1 k).trans ?_
  have h : 0 ≤ freqSq k := by unfold freqSq; positivity
  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)

/-- The multiplier of `Y` is at most `1/r`, §8.4 [ss:proxy:4]. -/
private lemma coefficients_mult_le {N : ℕ} {r : ℝ} (hr : 0 < r) (k : Site N) :
    0 ≤ r / (r ^ 2 + gridSymbol k) ∧ r / (r ^ 2 + gridSymbol k) ≤ r⁻¹ := by
  have h := coefficients_symbol_nonneg k
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hr]
  nlinarith

/-- The parameters of one mesh, (8.1) [disp:proxy:1]. -/
private lemma coefficients_mesh {A R h : ℝ} {N : ℕ} [NeZero N] (hM : IsMesh A R h N) :
    0 < N * h ∧ (N * h)⁻¹ ≤ A / R := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hr : 0 < N * h := mul_pos hN hM.pos
  refine ⟨hr, ?_⟩
  have hR := hM.two_le
  rw [inv_le_iff_one_le_mul₀ hr, div_mul_eq_mul_div, le_div_iff₀ (by linarith), one_mul]
  exact hM.le_side

/-- The multipliers of `Y` and of the gradients of `Y / r` on two meshes differ by `C/n`, and they
absorb one factor `|k|`, §8.4 [ss:proxy:4]. -/
private lemma coefficients_symbols {A : ℝ} (hA : 1 ≤ A) : ∃ C : ℝ, 0 < C ∧
    ∀ (R h h' : ℝ) (N N' : ℕ) [NeZero N] [NeZero N'], IsMeshPair A R h h' N N' →
    ∀ k : ℤ × ℤ, (max |k.1| |k.2|) ^ 4 ≤ (min N N' : ℕ) →
      (|N * h / ((N * h) ^ 2 + gridSymbol (lowSite N k)) -
          N' * h' / ((N' * h') ^ 2 + gridSymbol (lowSite N' k))| ≤ C / (min N N' : ℕ) ∧
        N' * h' / ((N' * h') ^ 2 + gridSymbol (lowSite N' k)) *
          Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ≤ C) ∧
        ∀ e : ℤ × ℤ, IsStep e →
          ‖gradSymbol (N * h) (lowSite N e) (lowSite N k) -
              gradSymbol (N' * h') (lowSite N' e) (lowSite N' k)‖ ≤ C / (min N N' : ℕ) ∧
            ‖gradSymbol (N' * h') (lowSite N' e) (lowSite N' k)‖ *
              Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ≤ C := by
  have hA0 : 0 < A := by linarith
  refine ⟨A ^ 4 + 2 * A ^ 6 + 2 * A + 134, by positivity,
    fun R h h' N N' _ _ hM k hk => ?_⟩
  obtain ⟨hr, hri⟩ := coefficients_mesh hM.fst
  obtain ⟨hr', hri'⟩ := coefficients_mesh hM.snd
  have hR := hM.fst.two_le
  have hR0 : 0 < R := by linarith
  have hside := meshPair_side_le hM
  have hle := hM.fst.side_le
  have hle' := hM.snd.side_le
  have hN0 : 0 < min N N' :=
    lt_min (Nat.pos_of_ne_zero (NeZero.ne N)) (Nat.pos_of_ne_zero (NeZero.ne N'))
  have hnN : min N N' ≤ N := min_le_left _ _
  have hnN' : min N N' ≤ N' := min_le_right _ _
  set r : ℝ := N * h
  set r' : ℝ := N' * h'
  have hsub := coefficients_symbol_sub (N := N) (N' := N') k
  have hstep := fun {e : ℤ × ℤ} (he : IsStep e) => coefficients_step_sub (N := N) (N' := N') k he
  have hstep' := fun {e : ℤ × ℤ} (he : IsStep e) => (coefficients_step_le (N := N') k he).1
  obtain ⟨hκ0, hκs, -, -⟩ := coefficients_len k
  have hlen := fun h : min N N' < 3 => coefficients_len_le h hk
  set κ := Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)
  set n := min N N'
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hN0
  have hAR : A / R ≤ A / 2 := div_le_div_of_nonneg_left hA0.le two_pos hR
  have hA4 : 0 ≤ A ^ 4 := by positivity
  have hA6 : 0 ≤ A ^ 6 := by positivity
  obtain ⟨m0, m1⟩ := coefficients_mult_le hr (lowSite N k)
  obtain ⟨m0', m1'⟩ := coefficients_mult_le hr' (lowSite N' k)
  rcases Nat.lt_or_ge n 3 with h3 | h3
  · have hn2 : (n : ℝ) ≤ 2 := by exact_mod_cast (by omega : n ≤ 2)
    have hκ2 := hlen h3
    refine ⟨⟨?_, ?_⟩, fun e he => ⟨?_, ?_⟩⟩
    · rw [le_div_iff₀ hn]
      have h1 : |r / (r ^ 2 + gridSymbol (lowSite N k)) -
          r' / (r' ^ 2 + gridSymbol (lowSite N' k))| ≤ A := by
        rw [abs_le]
        constructor <;> linarith
      calc _ ≤ A * 2 := mul_le_mul h1 hn2 hn.le hA0.le
        _ ≤ _ := by linarith
    · calc _ ≤ A * 2 := mul_le_mul (by linarith) hκ2 hκ0 hA0.le
        _ ≤ _ := by linarith
    · rw [le_div_iff₀ hn]
      have h1 := (norm_sub_le _ _).trans (add_le_add (coefficients_grad_le_one hr he (lowSite N k))
        (coefficients_grad_le_one hr' he (lowSite N' k)))
      calc _ ≤ (1 + 1) * 2 := mul_le_mul h1 hn2 hn.le (by norm_num)
        _ ≤ _ := by linarith
    · calc _ ≤ 1 * 2 := mul_le_mul (coefficients_grad_le_one hr' he _) hκ2 hκ0 (by norm_num)
        _ ≤ _ := by linarith
  have ht : 16 * κ ^ 2 ≤ gridSymbol (lowSite N k) := by
    rw [hκs, ← coefficients_freqSq h3 hnN hk]
    exact (gridSymbol_bounds _).1
  have ht' : 16 * κ ^ 2 ≤ gridSymbol (lowSite N' k) := by
    rw [hκs, ← coefficients_freqSq h3 hnN' hk]
    exact (gridSymbol_bounds _).1
  -- the two parameters
  have hq : |r - r'| / (r * r') ≤ A ^ 4 / n := by
    rw [div_eq_mul_inv, mul_inv]
    calc |r - r'| * (r⁻¹ * r'⁻¹) ≤ A ^ 2 * R ^ 2 / n * (A / R * (A / R)) :=
          mul_le_mul hside (mul_le_mul hri hri' (by positivity) (by positivity)) (by positivity)
            (by positivity)
      _ = A ^ 4 / n := by field_simp
  have hq2 : |r - r'| * (r + r') / (r * r' ^ 2) ≤ 2 * A ^ 6 / n := by
    have h1 : (r + r') * r'⁻¹ ≤ 2 * A * R * (A / R) :=
      mul_le_mul (by linarith) hri' (by positivity) (by positivity)
    calc |r - r'| * (r + r') / (r * r' ^ 2) = |r - r'| / (r * r') * ((r + r') * r'⁻¹) := by
          field_simp
      _ ≤ A ^ 4 / n * (2 * A * R * (A / R)) := mul_le_mul hq h1 (by positivity) (by positivity)
      _ = 2 * A ^ 6 / n := by field_simp
  rcases hκ0.eq_or_lt with h0 | hκ
  · -- the frequency zero
    have hsym : gridSymbol (lowSite N k) = gridSymbol (lowSite N' k) := by
      rw [← h0] at hsub
      have := abs_nonpos_iff.1 (hsub.trans (le_of_eq (by simp)))
      linarith
    have hz : ∀ M : ℕ, [NeZero M] → ∀ e, IsStep e →
        ∀ s, gradSymbol s (lowSite M e) (lowSite M k) = 0 := by
      intro M _ e he s
      have h1 := (coefficients_step_le (N := M) k he).1
      change _ ≤ 7 * κ at h1
      rw [← h0, mul_zero] at h1
      rw [gradSymbol, norm_le_zero_iff.1 h1, zero_mul]
    have hk0 : (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 = 0 := by rw [← hκs, ← h0]; norm_num
    have hs0 : ∀ M : ℕ, [NeZero M] → n ≤ M → gridSymbol (lowSite M k) = 0 := by
      intro M _ hnM
      have h1 := (gridSymbol_bounds (lowSite M k)).2
      rw [coefficients_freqSq h3 hnM hk, hk0, mul_zero] at h1
      exact le_antisymm h1 (coefficients_symbol_nonneg _)
    refine ⟨⟨?_, ?_⟩, fun e he => ⟨?_, ?_⟩⟩
    · rw [hs0 N hnN, hs0 N' hnN', add_zero, add_zero]
      have e1 : r / r ^ 2 - r' / r' ^ 2 = -((r - r') / (r * r')) := by
        field_simp
        ring
      rw [e1, abs_neg, abs_div, abs_of_pos (mul_pos hr hr')]
      exact hq.trans (div_le_div_of_nonneg_right (by linarith) hn.le)
    · rw [← h0, mul_zero]
      positivity
    · rw [hz N e he, hz N' e he, sub_self, norm_zero]
      positivity
    · rw [hz N' e he, norm_zero, zero_mul]
      positivity
  refine ⟨⟨?_, ?_⟩, fun e he => ⟨?_, ?_⟩⟩
  · refine (coefficients_mult_core hr hr' hκ hn ht ht' hsub).trans ?_
    refine (add_le_add_left hq _).trans ?_
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hn.le
  · have hκ2 : 0 < κ ^ 2 := by positivity
    have h1 : r' / (r' ^ 2 + gridSymbol (lowSite N' k)) * κ ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one (by linarith [sq_nonneg r'])]
      nlinarith [sq_nonneg (r' - κ)]
    linarith
  · refine (coefficients_grad_core hr hr' hκ hn ht ht' hsub (hstep he) (hstep' he)).2.trans ?_
    refine (add_le_add_left hq2 _).trans ?_
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hn.le
  · have h1 := (massField_gradient hr' (coefficients_step_site N' he)).1 (lowSite N' k)
    rw [coefficients_freqSq h3 hnN' hk, ← hκs, Real.rpow_neg (by positivity),
      ← Real.sqrt_eq_rpow] at h1
    have h2 : κ ≤ Real.sqrt (1 + κ ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
    have h4 : 0 < Real.sqrt (1 + κ ^ 2) := by positivity
    calc _ ≤ (Real.sqrt (1 + κ ^ 2))⁻¹ * Real.sqrt (1 + κ ^ 2) :=
          mul_le_mul h1 h2 hκ0 (by positivity)
      _ = 1 := inv_mul_cancel₀ h4.ne'
      _ ≤ _ := by linarith

/-! ### Linear forms in the Gaussians of the pieces -/

/-- The norm of a complex random variable by its real and imaginary parts, §8.4 [ss:proxy:4]. -/
private lemma coefficients_re_im {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F : Ω → ℂ}
    (hF : Measurable F) {p : ℝ} (hp : 1 ≤ p) {B : ℝ} (hB : 0 ≤ B)
    (h1 : eLpNorm (fun ω => (F ω).re) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal B)
    (h2 : eLpNorm (fun ω => (F ω).im) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal B) :
    eLpNorm F (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (2 * B) := by
  have m1 : Measurable fun ω => (F ω).re := Complex.measurable_re.comp hF
  have m2 : Measurable fun ω => (F ω).im := Complex.measurable_im.comp hF
  refine (eLpNorm_mono_real (g := (fun ω => ‖(F ω).re‖) + fun ω => ‖(F ω).im‖)
    hF.aestronglyMeasurable fun ω => Complex.norm_le_abs_re_add_abs_im (F ω)).trans ?_
  refine (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hp)).trans ?_
  rw [eLpNorm_norm _ m1.aestronglyMeasurable, eLpNorm_norm _ m2.aestronglyMeasurable]
  refine (add_le_add h1 h2).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add hB hB, two_mul]

/-- The moments of a complex linear form in the reference law, §8.4 [ss:proxy:4]. -/
private lemma coefficients_linear_le {ι : Type*} [Fintype ι] (z : ι → ℂ) {p : ℝ} (hp : 1 ≤ p)
    {K : ℝ} (hK : 0 ≤ K) (h : ∑ i, ‖z i‖ ^ 2 ≤ K ^ 2) :
    eLpNorm (fun g : ι → ℝ => ∑ i, z i * (g i : ℂ)) (ENNReal.ofReal p) (stdGauss ι) ≤
      ENNReal.ofReal (4 * Real.sqrt p * K) := by
  have key : ∀ a : ι → ℝ, (∀ i, |a i| ≤ ‖z i‖) →
      eLpNorm (fun g : ι → ℝ => ∑ i, a i * g i) (ENNReal.ofReal p) (stdGauss ι) ≤
        ENNReal.ofReal (2 * Real.sqrt p * K) := by
    intro a ha
    refine (gaussLinear_eLpNorm_le a hp).trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.2 ⟨hK, le_trans ?_ h⟩) (by positivity)
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (ha i) 2
  refine (coefficients_re_im (by fun_prop) hp (B := 2 * Real.sqrt p * K) (by positivity)
    ?_ ?_).trans (le_of_eq (by ring_nf))
  · simp only [Complex.re_sum, Complex.re_mul_ofReal]
    exact key _ fun i => Complex.abs_re_le_norm _
  · simp only [Complex.im_sum, Complex.im_mul_ofReal]
    exact key _ fun i => Complex.abs_im_le_norm _

/-- The areas of the pieces add up to one, §8.1 [ss:proxy:1]. -/
private lemma coefficients_area {ι : Type*} [Fintype ι] {S : ι → Set (ℝ × ℝ)} (hS : IsPieces S) :
    ∑ i, pieceArea S i = 1 := by
  have h1 : volume (⋃ i, S i) = 1 := by
    rw [hS.cover, Measure.volume_eq_prod, Measure.prod_prod]
    simp
  rw [measure_iUnion hS.disj hS.meas, tsum_fintype] at h1
  have h2 : ∀ i ∈ Finset.univ, volume (S i) ≠ ⊤ := by
    intro i hi h
    have := Finset.single_le_sum (f := fun i => volume (S i)) (fun _ _ => zero_le) hi
    rw [h1, h] at this
    exact absurd this (by simp)
  unfold pieceArea
  rw [← ENNReal.toReal_sum h2, h1, ENNReal.toReal_one]

/-- A piece of positive area is nonempty, §8.1 [ss:proxy:1]. -/
private lemma coefficients_nonempty {ι : Type*} {S : ι → Set (ℝ × ℝ)} {i : ι}
    (h : pieceArea S i ≠ 0) : (S i).Nonempty := by
  refine Set.ne_empty_iff_nonempty.1 fun h0 => h ?_
  simp [pieceArea, h0]

/-- The coefficients of the noise as linear forms in the Gaussians of the pieces,
§8.4 [ss:proxy:4]. -/
private lemma coefficients_noise {N : ℕ} [NeZero N] {ι : Type*} [Fintype ι] (S : ι → Set (ℝ × ℝ))
    (c : ι → Site N) (g : ι → ℝ) (k : Site N) :
    gridHat (fun y => ((N * meshField S c g y : ℝ) : ℂ)) k =
      ∑ i, ((Real.sqrt (pieceArea S i) : ℝ) : ℂ) * star (phase N k (c i)) * (g i : ℂ) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [gridHat, ← Finset.sum_fiberwise Finset.univ c, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h : ∑ i with c i = x, ((Real.sqrt (pieceArea S i) : ℝ) : ℂ) * star (phase N k (c i)) *
      (g i : ℂ) = star (phase N k x) *
        ∑ i with c i = x, ((Real.sqrt (pieceArea S i) : ℝ) : ℂ) * (g i : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.1 hi).2]
    ring
  rw [h, meshField]
  push_cast
  field_simp

/-- The square sum of the coefficients of the difference of two linear forms on the pieces,
§8.4 [ss:proxy:4]. -/
private lemma coefficients_sum_sq {ι : Type*} [Fintype ι] {S : ι → Set (ℝ × ℝ)} (hS : IsPieces S)
    (w : ι → ℂ) {B : ℝ} (hw : ∀ i, (S i).Nonempty → ‖w i‖ ≤ B) :
    ∑ i, ‖((Real.sqrt (pieceArea S i) : ℝ) : ℂ) * w i‖ ^ 2 ≤ B ^ 2 := by
  calc ∑ i, ‖((Real.sqrt (pieceArea S i) : ℝ) : ℂ) * w i‖ ^ 2
      ≤ ∑ i, pieceArea S i * B ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have ha : 0 ≤ pieceArea S i := ENNReal.toReal_nonneg
        rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt ha]
        rcases eq_or_ne (pieceArea S i) 0 with h0 | h0
        · rw [h0, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (hw i (coefficients_nonempty h0)) 2) ha
    _ = B ^ 2 := by rw [← Finset.sum_mul, coefficients_area hS, one_mul]

/-- A field with a Hermitian multiplier is its own Fourier series, §8.2 [ss:proxy:2]. -/
private lemma coefficients_mult_eq {N : ℕ} [NeZero N] {a : Site N → ℂ}
    (ha : ∀ q, (starRingEnd ℂ) (a (-q)) = a q) (V : Site N → ℝ) (x : Site N) :
    ((gridMult a V x : ℝ) : ℂ) =
      ∑ q, a q * gridHat (fun y => ((N * V y : ℝ) : ℂ)) q * phase N q x := by
  rw [gridMult]
  refine Complex.conj_eq_iff_re.1 ?_
  rw [map_sum]
  refine Fintype.sum_equiv (Equiv.neg (Site N)) _ _ fun q => ?_
  have h : (starRingEnd ℂ) (gridHat (fun y => ((N * V y : ℝ) : ℂ)) q) =
      gridHat (fun y => ((N * V y : ℝ) : ℂ)) (-q) := by
    simp only [gridHat, map_mul, map_inv₀, map_pow, map_natCast, map_sum, coefficients_phase_neg,
      ← starRingEnd_apply, Complex.conj_conj, Complex.conj_ofReal]
  rw [Equiv.neg_apply, map_mul, map_mul, h, coefficients_phase_neg, ← ha (-q), neg_neg]

/-- The Fourier coefficient of a finite sum of characters, §3.1 [ext:2.1]. -/
private lemma coefficients_hat_sum {N : ℕ} [NeZero N] {ι : Type*} (s : Finset ι) (e : ι → Site N)
    (c : ι → ℂ) (k : Site N) :
    gridHat (fun x => ∑ i ∈ s, c i * phase N (e i) x) k = ∑ i ∈ s, if e i = k then c i else 0 := by
  have hN : (N : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne N))
  simp only [gridHat, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : ∀ x, ((N : ℂ) ^ 2)⁻¹ * (star (phase N k x) * (c i * phase N (e i) x)) =
      ((N : ℂ) ^ 2)⁻¹ * c i * phase N (e i - k) x := fun x => by
    rw [sub_eq_add_neg, coefficients_phase_add, coefficients_phase_neg, starRingEnd_apply]
    ring
  rw [Finset.sum_congr rfl fun x _ => h x, ← Finset.mul_sum, phase_sum]
  simp only [sub_eq_zero]
  split_ifs
  · rw [mul_right_comm, inv_mul_cancel₀ hN, one_mul]
  · rw [mul_zero]

/-- The Fourier coefficients of a field with a Hermitian multiplier, §8.2 [ss:proxy:2]. -/
private lemma coefficients_mult_hat {N : ℕ} [NeZero N] {a : Site N → ℂ}
    (ha : ∀ q, (starRingEnd ℂ) (a (-q)) = a q) (V : Site N → ℝ) (k : Site N) :
    gridHat (fun x => ((gridMult a V x : ℝ) : ℂ)) k =
      a k * gridHat (fun y => ((N * V y : ℝ) : ℂ)) k := by
  simp only [coefficients_mult_eq ha]
  rw [coefficients_hat_sum Finset.univ (fun q => q), Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_univ k)]

/-- The gradient multiplier is Hermitian, §8.2 [ss:proxy:2]. -/
private lemma coefficients_grad_herm {N : ℕ} [NeZero N] (r : ℝ) (e q : Site N) :
    (starRingEnd ℂ) (gradSymbol r e (-q)) = gradSymbol r e q := by
  rw [gradSymbol, gradSymbol, coefficients_symbol_neg, coefficients_phase_neg]
  simp only [map_mul, map_sub, map_one, map_inv₀, map_natCast, Complex.conj_conj,
    Complex.conj_ofReal]

/-- The Fourier coefficients of `Y`, §8.2 [ss:proxy:2]. -/
private lemma coefficients_mass_hat {N : ℕ} [NeZero N] (r : ℝ) (V : Site N → ℝ) (k : Site N) :
    gridHat (fun x => ((massField r V x : ℝ) : ℂ)) k =
      ((r / (r ^ 2 + gridSymbol k) : ℝ) : ℂ) * gridHat (fun y => ((N * V y : ℝ) : ℂ)) k :=
  coefficients_mult_hat (a := fun k => ((r / (r ^ 2 + gridSymbol k) : ℝ) : ℂ))
    (fun q => by rw [coefficients_symbol_neg, Complex.conj_ofReal]) V k

/-- The difference of two multiples of the noise coefficients is one linear form on the pieces,
§8.4 [ss:proxy:4]. -/
private lemma coefficients_diff_eq {N N' : ℕ} [NeZero N] [NeZero N'] {ι : Type*} [Fintype ι]
    (S : ι → Set (ℝ × ℝ)) (c : ι → Site N) (c' : ι → Site N') (α α' : ℂ) (k : Site N)
    (k' : Site N') (g : ι → ℝ) :
    α * gridHat (fun y => ((N * meshField S c g y : ℝ) : ℂ)) k -
        α' * gridHat (fun y => ((N' * meshField S c' g y : ℝ) : ℂ)) k' =
      ∑ i, ((Real.sqrt (pieceArea S i) : ℝ) : ℂ) *
        (α * star (phase N k (c i)) - α' * star (phase N' k' (c' i))) * (g i : ℂ) := by
  rw [coefficients_noise, coefficients_noise, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The coefficients of the difference of two multiples of the noise coefficients,
§8.4 [ss:proxy:4]. -/
private lemma coefficients_diff_le {N N' : ℕ} [NeZero N] [NeZero N'] {ι : Type*}
    {S : ι → Set (ℝ × ℝ)} {c : ι → Site N} {c' : ι → Site N'} (hc : IsRefined N S c)
    (hc' : IsRefined N' S c') (k : ℤ × ℤ) {α α' : ℂ} {B B' : ℝ}
    (h1 : ‖α - α'‖ ≤ B / (min N N' : ℕ))
    (h2 : ‖α'‖ * Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ≤ B') {i : ι} (hi : (S i).Nonempty) :
    ‖α * star (phase N (lowSite N k) (c i)) - α' * star (phase N' (lowSite N' k) (c' i))‖ ≤
      (B + 26 * B') / (min N N' : ℕ) := by
  have e : α * star (phase N (lowSite N k) (c i)) - α' * star (phase N' (lowSite N' k) (c' i)) =
      (α - α') * star (phase N (lowSite N k) (c i)) +
        α' * (star (phase N (lowSite N k) (c i)) - star (phase N' (lowSite N' k) (c' i))) := by
    ring
  have h3 := coefficients_phase_sub hc hc' hi k
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_star, coefficients_norm_phase, mul_one, add_div]
  refine add_le_add h1 ((mul_le_mul_of_nonneg_left h3 (norm_nonneg _)).trans ?_)
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  linarith

/-- The coefficients of `Y` and of the gradients of `Y / r` on the pieces, §8.4 [ss:proxy:4]. -/
private lemma coefficients_fields {A : ℝ} (hA : 1 ≤ A) : ∃ C : ℝ, 0 < C ∧
    ∀ (R h h' : ℝ) (N N' : ℕ) [NeZero N] [NeZero N'], IsMeshPair A R h h' N N' →
    ∀ {ι : Type} (S : ι → Set (ℝ × ℝ)) (c : ι → Site N) (c' : ι → Site N'),
    IsRefined N S c → IsRefined N' S c' →
    ∀ k : ℤ × ℤ, (max |k.1| |k.2|) ^ 4 ≤ (min N N' : ℕ) → ∀ i, (S i).Nonempty →
      ‖((N * h / ((N * h) ^ 2 + gridSymbol (lowSite N k)) : ℝ) : ℂ) *
          star (phase N (lowSite N k) (c i)) -
        ((N' * h' / ((N' * h') ^ 2 + gridSymbol (lowSite N' k)) : ℝ) : ℂ) *
          star (phase N' (lowSite N' k) (c' i))‖ ≤ C / (min N N' : ℕ) ∧
        ∀ e : ℤ × ℤ, IsStep e →
          ‖gradSymbol (N * h) (lowSite N e) (lowSite N k) * star (phase N (lowSite N k) (c i)) -
            gradSymbol (N' * h') (lowSite N' e) (lowSite N' k) *
              star (phase N' (lowSite N' k) (c' i))‖ ≤ C / (min N N' : ℕ) := by
  obtain ⟨C, hC, H⟩ := coefficients_symbols hA
  refine ⟨C + 26 * C, by positivity, fun R h h' N N' _ _ hM ι S c c' hc hc' k hk i hi => ?_⟩
  obtain ⟨⟨a1, a2⟩, b⟩ := H R h h' N N' hM k hk
  refine ⟨coefficients_diff_le hc hc' k ?_ ?_ hi, fun e he =>
    coefficients_diff_le hc hc' k (b e he).1 (b e he).2 hi⟩
  · rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  · rwa [Complex.norm_of_nonneg (coefficients_mult_le (coefficients_mesh hM.snd).1 _).1]

/-! ### Centred products of two fields -/

/-- The centred product of two fields with Fourier multipliers, the Wick product of
§8.4 [ss:proxy:4]. -/
def coefficients_wick {N : ℕ} [NeZero N] (a b : Site N → ℂ) (V : Site N → ℝ) (x : Site N) : ℝ :=
  gridMult a V x * gridMult b V x - ∫ V', gridMult a V' x * gridMult b V' x ∂noiseLaw N

/-- The part of a multiplier at the frequencies `|q|_∞ ≤ j`, §8.4 [ss:proxy:4]. -/
def coefficients_low {N : ℕ} (j : ℕ) (a : Site N → ℂ) (q : Site N) : ℂ :=
  if lattice_shell q ≤ j then a q else 0

/-- The part of a multiplier at the frequencies `|q|_∞ > j`, §8.4 [ss:proxy:4]. -/
def coefficients_high {N : ℕ} (j : ℕ) (a : Site N → ℂ) (q : Site N) : ℂ :=
  if lattice_shell q ≤ j then 0 else a q

/-- A field with a Fourier multiplier is a linear form in the noise, §8.3 [ss:proxy:3]. -/
private lemma coefficients_form {N : ℕ} [NeZero N] (a : Site N → ℂ) (x : Site N) :
    ∃ c : Site N → ℝ, ∀ V, gridMult a V x = ∑ y, c y * V y := by
  refine ⟨fun y => (∑ k, a k * (((N : ℂ) ^ 2)⁻¹ * (star (phase N k y) * N)) *
    phase N k x).re, fun V => ?_⟩
  have h : ∑ k, a k * gridHat (fun y => ((N * V y : ℝ) : ℂ)) k * phase N k x =
      ∑ y, (∑ k, a k * (((N : ℂ) ^ 2)⁻¹ * (star (phase N k y) * N)) *
        phase N k x) * (V y : ℂ) := by
    simp only [gridHat, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun k _ => ?_
    push_cast
    ring
  rw [gridMult, h, Complex.re_sum]
  exact Finset.sum_congr rfl fun y _ => by rw [Complex.re_mul_ofReal]

/-- A field with a Fourier multiplier is square integrable, §8.3 [ss:proxy:3]. -/
private lemma coefficients_memLp {N : ℕ} [NeZero N] (a : Site N → ℂ) (x : Site N) :
    MemLp (fun V => gridMult a V x) 2 (noiseLaw N) := by
  obtain ⟨c, hc⟩ := coefficients_form a x
  simp only [hc]
  refine memLp_finsetSum _ fun y _ => MemLp.const_mul ?_ (c y)
  exact (ProbabilityTheory.memLp_id_gaussianReal 2).comp_measurePreserving
    (measurePreserving_eval (fun _ : Site N => ProbabilityTheory.gaussianReal 0 1) y)

/-- The product of two fields is integrable, §8.3 [ss:proxy:3]. -/
private lemma coefficients_integrable {N : ℕ} [NeZero N] (a b : Site N → ℂ) (x : Site N) :
    Integrable (fun V => gridMult a V x * gridMult b V x) (noiseLaw N) :=
  (coefficients_memLp a x).integrable_mul (coefficients_memLp b x)

/-- A field is the sum of its low and its high part, §8.4 [ss:proxy:4]. -/
private lemma coefficients_low_add_high {N : ℕ} [NeZero N] (j : ℕ) (a : Site N → ℂ)
    (V : Site N → ℝ) (x : Site N) : gridMult a V x =
      gridMult (coefficients_low j a) V x + gridMult (coefficients_high j a) V x := by
  simp only [gridMult]
  rw [← Complex.add_re, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [coefficients_low, coefficients_high]
  split_ifs <;> ring

/-- The centred square splits into the kept and the discarded pairs, §8.4 [ss:proxy:4]. -/
private lemma coefficients_split {N : ℕ} [NeZero N] (j : ℕ) (a : Site N → ℂ) (V : Site N → ℝ)
    (x : Site N) : coefficients_wick a a V x =
      coefficients_wick (coefficients_high j a) a V x +
        coefficients_wick (coefficients_low j a) (coefficients_high j a) V x +
        coefficients_wick (coefficients_low j a) (coefficients_low j a) V x := by
  have h : ∀ V, gridMult a V x * gridMult a V x =
      gridMult (coefficients_high j a) V x * gridMult a V x +
        gridMult (coefficients_low j a) V x * gridMult (coefficients_high j a) V x +
        gridMult (coefficients_low j a) V x * gridMult (coefficients_low j a) V x := by
    intro V
    rw [coefficients_low_add_high j a V x]
    ring
  have h1 : Integrable (fun V => gridMult (coefficients_high j a) V x * gridMult a V x +
      gridMult (coefficients_low j a) V x * gridMult (coefficients_high j a) V x) (noiseLaw N) :=
    (coefficients_integrable _ _ x).add (coefficients_integrable _ _ x)
  simp only [coefficients_wick, h]
  rw [integral_add h1 (coefficients_integrable _ _ x),
    integral_add (coefficients_integrable _ _ x) (coefficients_integrable _ _ x)]
  ring

/-- `Z` is half the sum of the centred squares of the directed gradients of `Y / r`, before
(8.7) [disp:proxy:7]. -/
private lemma coefficients_Z_eq {N : ℕ} [NeZero N] {r : ℝ} (hr : 0 < r) (V : Site N → ℝ)
    (x : Site N) : meshZ r V x = 1 / 2 * ∑ i, coefficients_wick (gradSymbol r (kernel_step N i))
      (gradSymbol r (kernel_step N i)) V x := by
  have hstep : ∀ i, kernel_step N i = (1, 0) ∨ kernel_step N i = -(1, 0) ∨
      kernel_step N i = (0, 1) ∨ kernel_step N i = -(0, 1) := by
    intro i
    fin_cases i <;> simp [kernel_step]
  have hquad : ∀ V : Site N → ℝ, (r ^ 2)⁻¹ * gridQuad (massField r V) x =
      1 / 2 * ∑ i, gridMult (gradSymbol r (kernel_step N i)) V x *
        gridMult (gradSymbol r (kernel_step N i)) V x := by
    intro V
    have hg : ∀ i, gridMult (gradSymbol r (kernel_step N i)) V x =
        r⁻¹ * (N * (massField r V (x + kernel_step N i) - massField r V x)) :=
      fun i => ((massField_gradient hr (hstep i)).2 V x).symm
    simp only [hg]
    simp only [kernel_step, gridQuad, nbrSum, Fin.sum_univ_four, Matrix.cons_val, sub_eq_add_neg x]
    ring
  have hmean := (massQuad_mean hr x).2
  simp only [hquad] at hmean
  rw [integral_const_mul, integral_finsetSum _ fun i _ => coefficients_integrable _ _ x] at hmean
  simp only [coefficients_wick]
  rw [meshZ, hquad, ← hmean, Finset.sum_sub_distrib, mul_sub]

/-- The steps of the grid are the integer steps, the same on all meshes, §8.4 [ss:proxy:4]. -/
private lemma coefficients_kernel_step (i : Fin 4) :
    ∃ e : ℤ × ℤ, IsStep e ∧ ∀ N, kernel_step N i = lowSite N e := by
  refine ⟨![(1, 0), (-1, 0), (0, 1), (0, -1)] i, ?_, fun N => ?_⟩
  · fin_cases i <;> simp [IsStep]
  · fin_cases i <;> simp [kernel_step, lowSite]

/-! ### The discarded pairs -/

/-- The modulus of a frequency is even, §3.1 [ext:2.1]. -/
private lemma coefficients_even {N : ℕ} (k : Site N) :
    freqSq (-k) = freqSq k ∧ lattice_shell (-k) = lattice_shell k := by
  have h : ∀ a : ZMod N, ((-a).valMinAbs : ℝ) ^ 2 = (a.valMinAbs : ℝ) ^ 2 := by
    intro a
    have h2 : (-a).valMinAbs ^ 2 = a.valMinAbs ^ 2 := by
      rw [← Int.natAbs_sq, ZMod.natAbs_valMinAbs_neg, Int.natAbs_sq]
    exact_mod_cast h2
  constructor
  · simp only [freqSq, Prod.fst_neg, Prod.snd_neg, h]
  · simp only [lattice_shell, Prod.fst_neg, Prod.snd_neg, ZMod.natAbs_valMinAbs_neg]

/-- The pairs with a frequency beyond `j` cost `C/j` on either grid, §8.4 [ss:proxy:4]. -/
private lemma coefficients_tail : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (r : ℝ), 0 < r →
    ∀ (j : ℕ) (k : Site N), 1 ≤ j → 2 * lattice_shell k ≤ j → ∀ e : ℤ × ℤ, IsStep e →
      eLpNorm (fun V => gridHat (fun x => ((coefficients_wick
          (coefficients_high j (gradSymbol r (lowSite N e))) (gradSymbol r (lowSite N e)) V x : ℝ) :
            ℂ)) k + gridHat (fun x => ((coefficients_wick
          (coefficients_low j (gradSymbol r (lowSite N e)))
            (coefficients_high j (gradSymbol r (lowSite N e))) V x : ℝ) : ℂ)) k) 2 (noiseLaw N) ≤
        ENNReal.ofReal (C / j) := by
  obtain ⟨C0, hC0, H0⟩ := gridMult_mul_hat_le
  obtain ⟨C1, hC1, H1⟩ := latticeConv_tail
  refine ⟨4 * C0 * Real.sqrt C1, by positivity, fun N _ r hr j k hj hk e he => ?_⟩
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  set G := gradSymbol r (lowSite N e) with hG
  have hf : ∀ q : Site N, 0 ≤ freqSq q := fun q => by unfold freqSq; positivity
  set w : Site N → ℝ := fun q => (1 + freqSq q) ^ (-(1 / 2) : ℝ) with hw
  have hw0 : ∀ q, 0 ≤ w q := fun q => Real.rpow_nonneg (by linarith [hf q]) _
  have hw2 : ∀ q, w q ^ 2 = 1 / (1 + freqSq q) := by
    intro q
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith [hf q])]
    norm_num [Real.rpow_neg_one]
  have hGw : ∀ q, ‖G q‖ ≤ w q := (massField_gradient hr (coefficients_step_site N he)).1
  have hwe : ∀ q, w (-q) = w q := fun q => by simp only [hw, (coefficients_even q).1]
  set u : Site N → ℝ := fun q => if lattice_shell q ≤ j then 0 else w q with hu
  have hue : ∀ q, u (-q) = u q := fun q => by simp only [hu, hwe, (coefficients_even q).2]
  have hhi : ∀ q, ‖coefficients_high j G q‖ ≤ u q := by
    intro q
    simp only [coefficients_high, hu]
    split_ifs
    · simp
    · exact hGw q
  have hlo : ∀ q, ‖coefficients_low j G q‖ ≤ w q := by
    intro q
    simp only [coefficients_low]
    split_ifs
    · exact hGw q
    · simpa using hw0 q
  have hroot : ∀ s : ℝ, s ≤ C1 / (j : ℝ) ^ 2 →
      C0 * 2 * Real.sqrt s ≤ 2 * C0 * Real.sqrt C1 / j := by
    intro s hs
    have h := Real.sqrt_le_sqrt hs
    rw [Real.sqrt_div hC1.le, Real.sqrt_sq hj0.le] at h
    calc C0 * 2 * Real.sqrt s ≤ C0 * 2 * (Real.sqrt C1 / j) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = 2 * C0 * Real.sqrt C1 / j := by ring
  have hsum := H1 N j k hj hk
  rw [Finset.sum_filter] at hsum
  have h1 := (H0 N _ _ u w hhi hGw hue hwe 2 one_le_two k).trans (ENNReal.ofReal_le_ofReal
    (hroot _ (le_trans (Finset.sum_le_sum fun q _ => ?_) hsum)))
  · have h2 := (H0 N _ _ w u hlo hhi hwe hue 2 one_le_two k).trans (ENNReal.ofReal_le_ofReal
      (hroot _ (le_trans (Finset.sum_le_sum fun q _ => ?_) hsum)))
    · rw [ENNReal.ofReal_ofNat] at h1 h2
      refine (eLpNorm_add_le one_le_two).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    · simp only [hu]
      split_ifs with h3 h4 h4
      · rw [zero_pow two_ne_zero, mul_zero]
        have := hf q
        have := hf (k - q)
        positivity
      · simp
      · rw [hw2, hw2, one_div_mul_one_div]
      · exact absurd (lt_max_of_lt_right (not_le.1 h3)) h4
  · simp only [hu]
    split_ifs with h3 h4 h4
    · rw [zero_pow two_ne_zero, zero_mul]
      have := hf q
      have := hf (k - q)
      positivity
    · simp
    · rw [hw2, hw2, one_div_mul_one_div]
    · exact absurd (lt_max_of_lt_left (not_le.1 h3)) h4

/-! ### The kept pairs -/

/-- Membership in the box of low frequencies, §8.4 [ss:proxy:4]. -/
private lemma coefficients_mem_box {m : ℕ} {k : ℤ × ℤ} :
    k ∈ lowBox m ↔ (-(m : ℤ) ≤ k.1 ∧ k.1 ≤ m) ∧ -(m : ℤ) ≤ k.2 ∧ k.2 ≤ m := by
  simp only [lowBox, Finset.mem_product, Finset.mem_Icc]

/-- With `2m < N` the low integer frequencies are their own least representatives,
§8.4 [ss:proxy:4]. -/
private lemma coefficients_val {N m : ℕ} [NeZero N] (hm : 2 * m < N) {k : ℤ × ℤ}
    (hk : k ∈ lowBox m) :
    (lowSite N k).1.valMinAbs = k.1 ∧ (lowSite N k).2.valMinAbs = k.2 := by
  have h : ∀ z : ℤ, -(m : ℤ) ≤ z → z ≤ m → (z : ZMod N).valMinAbs = z := by
    intro z h1 h2
    rw [ZMod.valMinAbs_spec]
    exact ⟨rfl, by omega, by omega⟩
  rw [coefficients_mem_box] at hk
  exact ⟨h _ hk.1.1 hk.1.2, h _ hk.2.1 hk.2.2⟩

/-- An integer frequency below `N/2` is in the square of side `j` on the grid exactly if it is in
the box, §8.4 [ss:proxy:4]. -/
private lemma coefficients_shell_iff {N m j : ℕ} [NeZero N] (hm : 2 * m < N) {k : ℤ × ℤ}
    (hk : k ∈ lowBox m) : lattice_shell (lowSite N k) ≤ j ↔ k ∈ lowBox j := by
  have h := coefficients_val hm hk
  unfold lattice_shell
  rw [h.1, h.2, coefficients_mem_box]
  omega

/-- A sum over the frequencies `|q|_∞ ≤ j` of the grid is a sum over the box,
§8.4 [ss:proxy:4]. -/
private lemma coefficients_sum_box {N j : ℕ} [NeZero N] (hj : 2 * j < N) (F : Site N → ℂ)
    (hF : ∀ q, ¬lattice_shell q ≤ j → F q = 0) : ∑ q, F q = ∑ q ∈ lowBox j, F (lowSite N q) := by
  have hinj : Set.InjOn (lowSite N) (lowBox j) := by
    intro k hk l hl h
    have h1 := coefficients_val hj hk
    have h2 := coefficients_val hj hl
    rw [h] at h1
    exact Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2)
  rw [← Finset.sum_image hinj]
  refine (Finset.sum_subset (Finset.subset_univ _) fun q _ hq => hF q fun h => hq ?_).symm
  unfold lattice_shell at h
  refine Finset.mem_image.2 ⟨(q.1.valMinAbs, q.2.valMinAbs), ?_, ?_⟩
  · rw [coefficients_mem_box]
    omega
  · exact Prod.ext (ZMod.coe_valMinAbs _) (ZMod.coe_valMinAbs _)

/-- The Fourier coefficient of the centred product of the low parts is the centred sum over the
pairs with both frequencies in the box, and `p + q = k` holds in the integers,
§8.4 [ss:proxy:4]. -/
private lemma coefficients_kept {N m j : ℕ} [NeZero N] (hmj : m ≤ j) (hj : 2 * (2 * j) < N)
    {a : Site N → ℂ} (ha : ∀ q, (starRingEnd ℂ) (a (-q)) = a q) {k : ℤ × ℤ} (hk : k ∈ lowBox m) :
    ∃ W : (Site N → ℝ) → ℂ,
      (∀ V, W V = ∑ q ∈ lowBox j with k - q ∈ lowBox j,
        a (lowSite N q) * gridHat (fun y => ((N * V y : ℝ) : ℂ)) (lowSite N q) *
          (a (lowSite N (k - q)) * gridHat (fun y => ((N * V y : ℝ) : ℂ)) (lowSite N (k - q)))) ∧
      ∀ V, gridHat (fun x => ((coefficients_wick (coefficients_low j a) (coefficients_low j a) V x :
        ℝ) : ℂ)) (lowSite N k) = W V - ∫ V', W V' ∂noiseLaw N := by
  have hlow : ∀ q, (starRingEnd ℂ) (coefficients_low j a (-q)) = coefficients_low j a q := by
    intro q
    simp only [coefficients_low, (coefficients_even q).2]
    split_ifs
    · exact ha q
    · exact map_zero _
  set ξ : (Site N → ℝ) → Site N → ℂ := fun V => gridHat fun y => ((N * V y : ℝ) : ℂ) with hξ
  have hprod : ∀ V, gridHat (fun x => ((gridMult (coefficients_low j a) V x *
      gridMult (coefficients_low j a) V x : ℝ) : ℂ)) (lowSite N k) =
      ∑ q ∈ lowBox j with k - q ∈ lowBox j, a (lowSite N q) * ξ V (lowSite N q) *
        (a (lowSite N (k - q)) * ξ V (lowSite N (k - q))) := by
    intro V
    have h1 : (fun x => ((gridMult (coefficients_low j a) V x *
        gridMult (coefficients_low j a) V x : ℝ) : ℂ)) = fun x => ∑ z : Site N × Site N,
          (coefficients_low j a z.1 * ξ V z.1 * (coefficients_low j a z.2 * ξ V z.2)) *
            phase N (z.1 + z.2) x := by
      funext x
      rw [Complex.ofReal_mul, coefficients_mult_eq hlow, Finset.sum_mul_sum,
        Fintype.sum_prod_type (α₁ := Site N) (α₂ := Site N)]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ => ?_
      rw [coefficients_phase_add]
      ring
    rw [h1, coefficients_hat_sum, Fintype.sum_prod_type (α₁ := Site N) (α₂ := Site N)]
    have e : ∀ q q' : Site N, q + q' = lowSite N k ↔ q' = lowSite N k - q :=
      fun q q' => by rw [eq_sub_iff_add_eq']
    simp only [e, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [coefficients_sum_box (j := j) (by omega) _ fun q hq => by simp [coefficients_low, hq],
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun q hq => ?_
    have e1 : lowSite N k - lowSite N q = lowSite N (k - q) := by simp [lowSite]
    have h2 : k - q ∈ lowBox (2 * j) := by
      rw [coefficients_mem_box] at hk hq ⊢
      simp only [Prod.fst_sub, Prod.snd_sub]
      push_cast
      omega
    have h3 := coefficients_shell_iff (N := N) (j := j) (by omega) hq
    have h4 := coefficients_shell_iff (N := N) (j := j) hj h2
    rw [e1]
    simp only [coefficients_low, h3, h4, hq, ite_true]
    split_ifs
    · rfl
    · rw [zero_mul, mul_zero]
  refine ⟨fun V => gridHat (fun x => ((gridMult (coefficients_low j a) V x *
    gridMult (coefficients_low j a) V x : ℝ) : ℂ)) (lowSite N k), hprod, fun V => ?_⟩
  have hint := fun x => coefficients_integrable (coefficients_low j a) (coefficients_low j a) x
  simp only [coefficients_wick, gridHat, Complex.ofReal_sub, mul_sub, Finset.sum_sub_distrib]
  congr 1
  rw [integral_const_mul, integral_finsetSum _ fun x _ => ((hint x).ofReal).const_mul _]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_const_mul, ← integral_complex_ofReal]

/-- A complex linear form in the reference law has all moments, §8.4 [ss:proxy:4]. -/
private lemma coefficients_linear_memLp {ι : Type*} [Fintype ι] (z : ι → ℂ) :
    MemLp (fun g : ι → ℝ => ∑ i, z i * (g i : ℂ)) 2 (stdGauss ι) := by
  have h := coefficients_linear_le z one_le_two (Real.sqrt_nonneg (∑ i, ‖z i‖ ^ 2))
    (le_of_eq (Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)).symm)
  rw [ENNReal.ofReal_ofNat] at h
  exact h.trans_lt ENNReal.ofReal_lt_top

/-- The `L²` cost of comparing two products of linear forms, by the Gaussian fourth moments of
§8.4 [ss:proxy:4]. -/
private lemma coefficients_pair {ι : Type*} [Fintype ι] (u₁ u₂ v₁ v₂ : ι → ℂ) {δ : ℝ} (hδ : 0 ≤ δ)
    (h1 : ∑ i, ‖u₁ i - v₁ i‖ ^ 2 ≤ δ ^ 2) (h2 : ∑ i, ‖u₂ i - v₂ i‖ ^ 2 ≤ δ ^ 2)
    (h3 : ∑ i, ‖u₂ i‖ ^ 2 ≤ 1) (h4 : ∑ i, ‖v₁ i‖ ^ 2 ≤ 1) :
    eLpNorm (fun g : ι → ℝ => (∑ i, u₁ i * (g i : ℂ)) * (∑ i, u₂ i * (g i : ℂ)) -
      (∑ i, v₁ i * (g i : ℂ)) * ∑ i, v₂ i * (g i : ℂ)) 2 (stdGauss ι) ≤
        ENNReal.ofReal (128 * δ) := by
  have hroot : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hfour : ∀ (z : ι → ℂ) (K : ℝ), 0 ≤ K → ∑ i, ‖z i‖ ^ 2 ≤ K ^ 2 →
      eLpNorm (fun g : ι → ℝ => ∑ i, z i * (g i : ℂ)) 4 (stdGauss ι) ≤ ENNReal.ofReal (8 * K) := by
    intro z K hK h
    have h5 := coefficients_linear_le z (p := 4) (by norm_num) hK h
    rw [ENNReal.ofReal_ofNat, hroot] at h5
    exact h5.trans (le_of_eq (by ring_nf))
  have hm : ∀ z : ι → ℂ, AEStronglyMeasurable (fun g : ι → ℝ => ∑ i, z i * (g i : ℂ))
      (stdGauss ι) := fun z => (coefficients_linear_memLp z).aestronglyMeasurable
  have hH : ENNReal.HolderTriple 4 4 2 := by
    refine ⟨?_⟩
    rw [← two_mul, show (4 : ENNReal) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  have hmul : ∀ (z z' : ι → ℂ) (K K' : ℝ), 0 ≤ K → 0 ≤ K' → ∑ i, ‖z i‖ ^ 2 ≤ K ^ 2 →
      ∑ i, ‖z' i‖ ^ 2 ≤ K' ^ 2 →
      eLpNorm (fun g : ι → ℝ => (∑ i, z i * (g i : ℂ)) * ∑ i, z' i * (g i : ℂ)) 2 (stdGauss ι) ≤
        ENNReal.ofReal (64 * (K * K')) := by
    intro z z' K K' hK hK' h h'
    refine (eLpNorm_smul_le_mul_eLpNorm (p := 4) (q := 4) (r := 2) (hm z) (hm z')).trans ?_
    refine (mul_le_mul' (hfour z K hK h) (hfour z' K' hK' h')).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have e : (fun g : ι → ℝ => (∑ i, u₁ i * (g i : ℂ)) * (∑ i, u₂ i * (g i : ℂ)) -
      (∑ i, v₁ i * (g i : ℂ)) * ∑ i, v₂ i * (g i : ℂ)) =
      (fun g : ι → ℝ => (∑ i, (u₁ i - v₁ i) * (g i : ℂ)) * ∑ i, u₂ i * (g i : ℂ)) +
        fun g : ι → ℝ => (∑ i, v₁ i * (g i : ℂ)) * ∑ i, (u₂ i - v₂ i) * (g i : ℂ) := by
    funext g
    simp only [Pi.add_apply, sub_mul, Finset.sum_sub_distrib]
    ring
  rw [e]
  refine (eLpNorm_add_le one_le_two).trans ((add_le_add
    (hmul _ _ δ 1 hδ zero_le_one h1 (by simpa using h3))
    (hmul _ _ 1 δ zero_le_one hδ (by simpa using h4) h2)).trans (le_of_eq ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- Subtracting the mean at most doubles the `L²` norm, §8.4 [ss:proxy:4]. -/
private lemma coefficients_center {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {D : Ω → ℂ} (hD : AEStronglyMeasurable D μ) {B : ℝ} (hB : 0 ≤ B)
    (h : eLpNorm D 2 μ ≤ ENNReal.ofReal B) :
    eLpNorm (fun ω => D ω - ∫ ω', D ω' ∂μ) 2 μ ≤ ENNReal.ofReal (2 * B) := by
  have h1 : ‖∫ ω', D ω' ∂μ‖ₑ ≤ eLpNorm D 2 μ := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    rw [← eLpNorm_one_eq_lintegral_eNorm hD]
    exact eLpNorm_le_eLpNorm_of_exponent_le one_le_two
  refine (eLpNorm_sub_le one_le_two).trans ?_
  rw [eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero μ), measure_univ, ENNReal.one_rpow,
    mul_one]
  refine (add_le_add h (h1.trans h)).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add hB hB, two_mul]

/-- The number of integer frequencies with `|q|_∞ ≤ j`, §8.4 [ss:proxy:4]. -/
private lemma coefficients_card {j : ℕ} (hj : 1 ≤ j) : ((lowBox j).card : ℝ) ≤ 9 * (j : ℝ) ^ 2 := by
  have h : (lowBox j).card = (2 * j + 1) * (2 * j + 1) := by
    rw [lowBox, Finset.card_product, Int.card_Icc]
    congr 1 <;> omega
  rw [h]
  have h1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  push_cast
  nlinarith

/-- The kept pairs of the two meshes differ by `C j² / n`, §8.4 [ss:proxy:4]. -/
private lemma coefficients_kept_sub {A : ℝ} (hA : 1 ≤ A) : ∃ C : ℝ, 0 < C ∧
    ∀ (R h h' : ℝ) (N N' : ℕ) [NeZero N] [NeZero N'], IsMeshPair A R h h' N N' →
    ∀ {ι : Type} [Fintype ι] (S : ι → Set (ℝ × ℝ)) (c : ι → Site N) (c' : ι → Site N'),
    IsPieces S → IsRefined N S c → IsRefined N' S c' → ∀ (m j : ℕ), m ≤ j → 1 ≤ j →
    j ^ 4 ≤ min N N' → 2 * (2 * j) < min N N' → ∀ k ∈ lowBox m, ∀ e : ℤ × ℤ, IsStep e →
      eLpNorm (fun g =>
          gridHat (fun x => ((coefficients_wick (coefficients_low j (gradSymbol (N * h)
            (lowSite N e))) (coefficients_low j (gradSymbol (N * h) (lowSite N e)))
              (meshField S c g) x : ℝ) : ℂ)) (lowSite N k) -
          gridHat (fun x => ((coefficients_wick (coefficients_low j (gradSymbol (N' * h')
            (lowSite N' e))) (coefficients_low j (gradSymbol (N' * h') (lowSite N' e)))
              (meshField S c' g) x : ℝ) : ℂ)) (lowSite N' k)) 2 (stdGauss ι) ≤
        ENNReal.ofReal (C * (j : ℝ) ^ 2 / (min N N' : ℕ)) := by
  obtain ⟨C, hC, H⟩ := coefficients_fields hA
  refine ⟨2304 * C, by positivity, fun R h h' N N' _ _ hM ι _ S c c' hS hc hc' m j hmj hj1 hj4 hj
    k hk e he => ?_⟩
  have hprob : IsProbabilityMeasure (stdGauss ι) := by
    unfold stdGauss
    infer_instance
  have hr := (coefficients_mesh hM.fst).1
  have hr' := (coefficients_mesh hM.snd).1
  obtain ⟨W, hW, hW1⟩ := coefficients_kept hmj (hj.trans_le (min_le_left _ _))
    (coefficients_grad_herm (N * h) (lowSite N e)) hk
  obtain ⟨W', hW', hW1'⟩ := coefficients_kept hmj (hj.trans_le (min_le_right _ _))
    (coefficients_grad_herm (N' * h') (lowSite N' e)) hk
  -- the linear forms
  set u : ℤ × ℤ → ι → ℂ := fun q i => ((Real.sqrt (pieceArea S i) : ℝ) : ℂ) *
    (gradSymbol (N * h) (lowSite N e) (lowSite N q) * star (phase N (lowSite N q) (c i))) with hu
  set v : ℤ × ℤ → ι → ℂ := fun q i => ((Real.sqrt (pieceArea S i) : ℝ) : ℂ) *
    (gradSymbol (N' * h') (lowSite N' e) (lowSite N' q) * star (phase N' (lowSite N' q) (c' i)))
    with hv
  have hXu : ∀ q g, gradSymbol (N * h) (lowSite N e) (lowSite N q) *
      gridHat (fun y => ((N * meshField S c g y : ℝ) : ℂ)) (lowSite N q) =
      ∑ i, u q i * (g i : ℂ) := by
    intro q g
    rw [coefficients_noise, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hu]; ring
  have hXv : ∀ q g, gradSymbol (N' * h') (lowSite N' e) (lowSite N' q) *
      gridHat (fun y => ((N' * meshField S c' g y : ℝ) : ℂ)) (lowSite N' q) =
      ∑ i, v q i * (g i : ℂ) := by
    intro q g
    rw [coefficients_noise, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hv]; ring
  have hu1 : ∀ q, ∑ i, ‖u q i‖ ^ 2 ≤ 1 := by
    intro q
    refine (coefficients_sum_sq hS _ (B := 1) fun i _ => ?_).trans (le_of_eq (one_pow 2))
    rw [norm_mul, norm_star, coefficients_norm_phase, mul_one]
    exact coefficients_grad_le_one hr he _
  have hv1 : ∀ q, ∑ i, ‖v q i‖ ^ 2 ≤ 1 := by
    intro q
    refine (coefficients_sum_sq hS _ (B := 1) fun i _ => ?_).trans (le_of_eq (one_pow 2))
    rw [norm_mul, norm_star, coefficients_norm_phase, mul_one]
    exact coefficients_grad_le_one hr' he _
  have hn0 : (0 : ℝ) ≤ (min N N' : ℕ) := Nat.cast_nonneg _
  have huv : ∀ q ∈ lowBox j, ∑ i, ‖u q i - v q i‖ ^ 2 ≤ (C / (min N N' : ℕ)) ^ 2 := by
    intro q hq
    have hq4 : (max |q.1| |q.2|) ^ 4 ≤ ((min N N' : ℕ) : ℤ) := by
      rw [coefficients_mem_box] at hq
      have h1 : max |q.1| |q.2| ≤ (j : ℤ) :=
        max_le (abs_le.2 hq.1) (abs_le.2 hq.2)
      refine (pow_le_pow_left₀ ((abs_nonneg _).trans (le_max_left _ _)) h1 4).trans ?_
      exact_mod_cast hj4
    simp only [hu, hv, ← mul_sub]
    exact coefficients_sum_sq hS _ fun i hi =>
      (H R h h' N N' hM S c c' hc hc' q hq4 i hi).2 e he
  -- the uncentred difference
  set D : (ι → ℝ) → ℂ := fun g => W (meshField S c g) - W' (meshField S c' g) with hD
  have hWg : ∀ g, W (meshField S c g) = ∑ q ∈ lowBox j with k - q ∈ lowBox j,
      (∑ i, u q i * (g i : ℂ)) * ∑ i, u (k - q) i * (g i : ℂ) := by
    intro g
    simp only [hW, hXu]
  have hWg' : ∀ g, W' (meshField S c' g) = ∑ q ∈ lowBox j with k - q ∈ lowBox j,
      (∑ i, v q i * (g i : ℂ)) * ∑ i, v (k - q) i * (g i : ℂ) := by
    intro g
    simp only [hW', hXv]
  have hint : Integrable (fun g => W (meshField S c g)) (stdGauss ι) := by
    simp only [hWg]
    exact integrable_finsetSum _ fun q _ =>
      (coefficients_linear_memLp _).integrable_mul (coefficients_linear_memLp _)
  have hint' : Integrable (fun g => W' (meshField S c' g)) (stdGauss ι) := by
    simp only [hWg']
    exact integrable_finsetSum _ fun q _ =>
      (coefficients_linear_memLp _).integrable_mul (coefficients_linear_memLp _)
  have hDle : eLpNorm D 2 (stdGauss ι) ≤
      ENNReal.ofReal (9 * (j : ℝ) ^ 2 * (128 * (C / (min N N' : ℕ)))) := by
    have e1 : D = ∑ q ∈ lowBox j with k - q ∈ lowBox j, fun g : ι → ℝ =>
        (∑ i, u q i * (g i : ℂ)) * (∑ i, u (k - q) i * (g i : ℂ)) -
          (∑ i, v q i * (g i : ℂ)) * ∑ i, v (k - q) i * (g i : ℂ) := by
      funext g
      rw [Finset.sum_apply, Finset.sum_sub_distrib, hD]
      simp only [hWg, hWg']
    rw [e1]
    refine (eLpNorm_sum_le one_le_two).trans ((Finset.sum_le_sum fun q hq => ?_).trans
      (le_of_eq_of_le (Finset.sum_const (ENNReal.ofReal (128 * (C / (min N N' : ℕ))))) ?_))
    · rw [Finset.mem_filter] at hq
      exact coefficients_pair _ _ _ _ (by positivity) (huv q hq.1) (huv _ hq.2) (hu1 _) (hv1 _)
    · rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
      exact (Nat.cast_le.2 (Finset.card_filter_le _ _)).trans (coefficients_card hj1)
  -- the two means are taken in the common reference law
  have hmean : ∀ {M : ℕ} [NeZero M] {d : ι → Site M}, IsRefined M S d → ∀ F : (Site M → ℝ) → ℂ,
      Measurable F → ∫ V, F V ∂noiseLaw M = ∫ g, F (meshField S d g) ∂stdGauss ι := by
    intro M _ d hd F hF
    have h1 := meshField_measurePreserving hS hd
    rw [← h1.map_eq, integral_map h1.measurable.aemeasurable hF.aestronglyMeasurable]
  have hWm : Measurable W := by
    rw [show W = _ from funext hW]
    unfold gridHat
    fun_prop
  have hWm' : Measurable W' := by
    rw [show W' = _ from funext hW']
    unfold gridHat
    fun_prop
  have hfin : (fun g => gridHat (fun x => ((coefficients_wick (coefficients_low j
      (gradSymbol (N * h) (lowSite N e))) (coefficients_low j (gradSymbol (N * h) (lowSite N e)))
        (meshField S c g) x : ℝ) : ℂ)) (lowSite N k) -
      gridHat (fun x => ((coefficients_wick (coefficients_low j (gradSymbol (N' * h')
        (lowSite N' e))) (coefficients_low j (gradSymbol (N' * h') (lowSite N' e)))
          (meshField S c' g) x : ℝ) : ℂ)) (lowSite N' k)) =
      fun g => D g - ∫ g', D g' ∂stdGauss ι := by
    funext g
    rw [hW1, hW1', hmean hc W hWm, hmean hc' W' hWm', hD, integral_sub hint hint']
    ring
  rw [hfin]
  refine (coefficients_center (hint.sub hint').aestronglyMeasurable (by positivity) hDle).trans
    (le_of_eq ?_)
  congr 1
  ring

/-! ### The coefficients of `Z` -/

/-- A real multiple commutes with a Fourier coefficient of a finite sum, §3.1 [ext:2.1]. -/
private lemma coefficients_hat_half {N : ℕ} [NeZero N] (F : Fin 4 → Site N → ℝ) (k : Site N) :
    gridHat (fun x => ((1 / 2 * ∑ i, F i x : ℝ) : ℂ)) k =
      (1 / 2 : ℂ) * ∑ i, gridHat (fun x => ((F i x : ℝ) : ℂ)) k := by
  simp only [gridHat, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
  push_cast
  ring

/-- A Fourier coefficient of a sum of three functions, §3.1 [ext:2.1]. -/
private lemma coefficients_hat_add {N : ℕ} [NeZero N] (f g h : Site N → ℝ) (k : Site N) :
    gridHat (fun x => ((f x + g x + h x : ℝ) : ℂ)) k = gridHat (fun x => ((f x : ℝ) : ℂ)) k +
      gridHat (fun x => ((g x : ℝ) : ℂ)) k + gridHat (fun x => ((h x : ℝ) : ℂ)) k := by
  simp only [gridHat, Complex.ofReal_add, mul_add, Finset.sum_add_distrib]

/-- The Fourier coefficients of a centred product are measurable in the noise,
§8.4 [ss:proxy:4]. -/
private lemma coefficients_measurable_wick {N : ℕ} [NeZero N] (a b : Site N → ℂ) (k : Site N) :
    Measurable fun V => gridHat (fun x => ((coefficients_wick a b V x : ℝ) : ℂ)) k := by
  unfold gridHat coefficients_wick gridMult gridHat
  fun_prop

/-- The Fourier coefficients of `Z` are measurable in the noise, §8.4 [ss:proxy:4]. -/
private lemma coefficients_measurable_Z {N : ℕ} [NeZero N] (r : ℝ) (k : Site N) :
    Measurable fun V => gridHat (fun x => ((meshZ r V x : ℝ) : ℂ)) k := by
  unfold gridHat meshZ gridQuad nbrSum massField gridMult gridHat
  fun_prop

/-- The field of a mesh is measurable in the Gaussians of the pieces, §8.1 [ss:proxy:1]. -/
private lemma coefficients_measurable_mesh {ι : Type*} [Fintype ι] {N : ℕ} (S : ι → Set (ℝ × ℝ))
    (c : ι → Site N) : Measurable (meshField S c) := by
  unfold meshField
  fun_prop

/-- The coefficients of `Z` split into the discarded and the kept pairs, §8.4 [ss:proxy:4]. -/
private lemma coefficients_Z_split {N : ℕ} [NeZero N] {r : ℝ} (hr : 0 < r) (j : ℕ)
    (V : Site N → ℝ) (k : Site N) : gridHat (fun x => ((meshZ r V x : ℝ) : ℂ)) k =
      (1 / 2 : ℂ) * ∑ i,
        (gridHat (fun x => ((coefficients_wick (coefficients_high j
            (gradSymbol r (kernel_step N i))) (gradSymbol r (kernel_step N i)) V x : ℝ) : ℂ)) k +
          gridHat (fun x => ((coefficients_wick (coefficients_low j
            (gradSymbol r (kernel_step N i))) (coefficients_high j
              (gradSymbol r (kernel_step N i))) V x : ℝ) : ℂ)) k +
          gridHat (fun x => ((coefficients_wick (coefficients_low j
            (gradSymbol r (kernel_step N i))) (coefficients_low j
              (gradSymbol r (kernel_step N i))) V x : ℝ) : ℂ)) k) := by
  simp only [coefficients_Z_eq hr, coefficients_hat_half]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← coefficients_hat_add]
  simp only [← coefficients_split]

/-- The two cutoffs `m = ⌊n^{1/16}⌋` and `j = ⌊n^{1/4}⌋` for `n ≥ 16`, §8.4 [ss:proxy:4]. -/
private lemma coefficients_cut {n : ℕ} (hn : 16 ≤ n) : ∃ j : ℕ, 2 ≤ j ∧ j ^ 4 ≤ n ∧
    2 * meshCut n ≤ j ∧ 2 * (2 * j) < n ∧ 1 / (j : ℝ) ≤ 2 * (n : ℝ) ^ (-(1 / 4) : ℝ) ∧
      (j : ℝ) ^ 2 / n ≤ (n : ℝ) ^ (-(1 / 4) : ℝ) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  set y : ℝ := (n : ℝ) ^ (1 / 4 : ℝ) with hy
  have hy1 : 1 ≤ y := Real.one_le_rpow hn1 (by norm_num)
  have hy0 : 0 < y := by linarith
  have hy4 : y ^ 4 = n := by
    rw [hy, ← Real.rpow_mul_natCast hn0]
    norm_num
  have hinv : (n : ℝ) ^ (-(1 / 4) : ℝ) = y⁻¹ := Real.rpow_neg hn0 _
  have hjy : ((⌊y⌋₊ : ℕ) : ℝ) ≤ y := Nat.floor_le hy0.le
  have hyj : y < ((⌊y⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one y
  set j := ⌊y⌋₊
  have hlow : j ^ 4 ≤ n := by
    have h : (j : ℝ) ^ 4 ≤ n := (pow_le_pow_left₀ (Nat.cast_nonneg _) hjy 4).trans_eq hy4
    exact_mod_cast h
  have hup : n < (j + 1) ^ 4 := by
    have h : (n : ℝ) < ((j : ℝ) + 1) ^ 4 :=
      hy4.symm.trans_lt (pow_lt_pow_left₀ hyj hy0.le (by norm_num))
    exact_mod_cast h
  have hj2 : 2 ≤ j := by
    by_contra h
    have h1 : (j + 1) ^ 4 ≤ 2 ^ 4 := Nat.pow_le_pow_left (by omega) 4
    omega
  obtain ⟨-, -, hm, -⟩ := meshCut_spec (n := n) (by omega)
  have hmj : meshCut n ^ 4 ≤ j := by
    by_contra h
    have h1 : (j + 1) ^ 4 ≤ (meshCut n ^ 4) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    rw [← pow_mul, show 4 * 4 = 16 from rfl] at h1
    omega
  refine ⟨j, hj2, hlow, ?_, ?_, ?_, ?_⟩
  · rcases Nat.lt_or_ge (meshCut n) 2 with h | h
    · omega
    · have h1 : 2 ^ 3 ≤ meshCut n ^ 3 := Nat.pow_le_pow_left h 3
      have h2 : 2 ^ 3 * meshCut n ≤ meshCut n ^ 4 := by
        rw [pow_succ (meshCut n) 3]
        exact Nat.mul_le_mul_right _ h1
      omega
  · have h1 : 2 ^ 3 ≤ j ^ 3 := Nat.pow_le_pow_left hj2 3
    have h2 : 2 ^ 3 * j ≤ j ^ 4 := by
      rw [pow_succ j 3]
      exact Nat.mul_le_mul_right _ h1
    omega
  · have hj0 : (2 : ℝ) ≤ j := by exact_mod_cast hj2
    rw [hinv, ← div_eq_mul_inv, div_le_div_iff₀ (by linarith) hy0]
    linarith
  · rw [hinv, ← hy4, div_le_iff₀ (by positivity)]
    have h1 : (j : ℝ) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hjy 2
    have h2 : y⁻¹ * y ^ 4 = y ^ 3 := by field_simp
    rw [h2]
    exact h1.trans (pow_le_pow_right₀ hy1 (by norm_num))

/-- A bound for the reference law of the noise, read on the pieces, §8.1 [ss:proxy:1]. -/
private lemma coefficients_transfer {N : ℕ} [NeZero N] {ι : Type*} [Fintype ι]
    {S : ι → Set (ℝ × ℝ)} {c : ι → Site N} (hS : IsPieces S) (hc : IsRefined N S c)
    {F : (Site N → ℝ) → ℂ} (hF : Measurable F) :
    eLpNorm (fun g => F (meshField S c g)) 2 (stdGauss ι) = eLpNorm F 2 (noiseLaw N) :=
  eLpNorm_comp_measurePreserving hF.aestronglyMeasurable (meshField_measurePreserving hS hc)

/-- The coefficients of `Z` at the low frequencies in the reference `L²`, the display before
(8.8) [disp:proxy:8]: kept pairs cost `R³ n^{1/2} / n`, discarded pairs `n^{-1/4}`. -/
theorem meshZ_hat_sub_le {A : ℝ} (hA : 1 ≤ A) : ∃ C : ℝ, 0 < C ∧
    ∀ (R h h' : ℝ) (N N' : ℕ) [NeZero N] [NeZero N'], IsMeshPair A R h h' N N' →
    ∀ {ι : Type} [Fintype ι] (S : ι → Set (ℝ × ℝ)) (c : ι → Site N) (c' : ι → Site N'),
    IsPieces S → IsRefined N S c → IsRefined N' S c' → ∀ k ∈ lowBox (meshCut (min N N')),
      eLpNorm (fun g =>
          gridHat (fun x => ((meshZ (N * h) (meshField S c g) x : ℝ) : ℂ)) (lowSite N k) -
            gridHat (fun x => ((meshZ (N' * h') (meshField S c' g) x : ℝ) : ℂ)) (lowSite N' k))
          2 (stdGauss ι) ≤
        ENNReal.ofReal (C * R ^ 3 * ((min N N' : ℕ) : ℝ) ^ (-(1 / 4) : ℝ)) := by
  obtain ⟨C0, hC0, H0⟩ := meshZ_hat_le
  obtain ⟨C1, hC1, H1⟩ := coefficients_tail
  obtain ⟨C2, hC2, H2⟩ := coefficients_kept_sub hA
  refine ⟨2 * C0 + 8 * C1 + 2 * C2, by positivity,
    fun R h h' N N' _ _ hM ι _ S c c' hS hc hc' k hk => ?_⟩
  have hr := (coefficients_mesh hM.fst).1
  have hr' := (coefficients_mesh hM.snd).1
  have hR3 : 8 ≤ R ^ 3 := by
    have h1 := pow_le_pow_left₀ zero_le_two hM.fst.two_le 3
    linarith
  have hN0 : 0 < min N N' :=
    lt_min (Nat.pos_of_ne_zero (NeZero.ne N)) (Nat.pos_of_ne_zero (NeZero.ne N'))
  have hn : (0 : ℝ) < (min N N' : ℕ) := Nat.cast_pos.mpr hN0
  rcases Nat.lt_or_ge (min N N') 16 with h16 | h16
  · -- few sites: each mesh alone
    have hone : ∀ (M : ℕ) [NeZero M] (s : ℝ), 0 < s → ∀ q : Site M,
        eLpNorm (fun V => gridHat (fun x => ((meshZ s V x : ℝ) : ℂ)) q) 2 (noiseLaw M) ≤
          ENNReal.ofReal (4 * C0) := by
      intro M _ s hs q
      have h1 := H0 M s hs 2 one_le_two q
      rw [ENNReal.ofReal_ofNat] at h1
      refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      have hf : 0 ≤ freqSq q := by unfold freqSq; positivity
      have h2 : Real.sqrt (Real.log (2 + Real.sqrt (freqSq q)) * (1 + freqSq q)⁻¹) ≤ 2 := by
        refine Real.sqrt_le_iff.2 ⟨zero_le_two, ?_⟩
        have h3 := Real.log_le_sub_one_of_pos (by positivity : 0 < 2 + Real.sqrt (freqSq q))
        have h4 := Real.sq_sqrt hf
        rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
        nlinarith [sq_nonneg (Real.sqrt (freqSq q) - 1)]
      calc C0 * 2 * Real.sqrt (Real.log (2 + Real.sqrt (freqSq q)) * (1 + freqSq q)⁻¹)
          ≤ C0 * 2 * 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 4 * C0 := by ring
    refine (eLpNorm_sub_le one_le_two).trans ?_
    rw [coefficients_transfer hS hc (coefficients_measurable_Z _ _),
      coefficients_transfer hS hc' (coefficients_measurable_Z _ _)]
    refine (add_le_add (hone N _ hr _) (hone N' _ hr' _)).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : (1 / 2 : ℝ) ≤ ((min N N' : ℕ) : ℝ) ^ (-(1 / 4) : ℝ) := by
      have h3 : ((16 : ℝ)) ^ (-(1 / 4) : ℝ) = 1 / 2 := by
        rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
        norm_num [Real.rpow_neg_one]
      rw [← h3]
      exact Real.rpow_le_rpow_of_nonpos hn (by exact_mod_cast h16.le) (by norm_num)
    calc 4 * C0 + 4 * C0 = 2 * C0 * 8 * (1 / 2) := by ring
      _ ≤ (2 * C0 + 8 * C1 + 2 * C2) * R ^ 3 * ((min N N' : ℕ) : ℝ) ^ (-(1 / 4) : ℝ) := by
          refine mul_le_mul (mul_le_mul (by linarith) hR3 (by norm_num) (by positivity)) h2
            (by norm_num) (by positivity)
  obtain ⟨j, hj2, hj4, hmj, hjn, hj5, hj6⟩ := coefficients_cut h16
  choose e he hes using coefficients_kernel_step
  -- the discarded pairs on one mesh
  have htail : ∀ (M : ℕ) [NeZero M] (s : ℝ) (d : ι → Site M), 0 < s → IsRefined M S d →
      min N N' ≤ M → ∀ i, eLpNorm (fun g => gridHat (fun x => ((coefficients_wick
        (coefficients_high j (gradSymbol s (lowSite M (e i)))) (gradSymbol s (lowSite M (e i)))
          (meshField S d g) x : ℝ) : ℂ)) (lowSite M k) + gridHat (fun x => ((coefficients_wick
        (coefficients_low j (gradSymbol s (lowSite M (e i))))
          (coefficients_high j (gradSymbol s (lowSite M (e i)))) (meshField S d g) x : ℝ) : ℂ))
            (lowSite M k)) 2 (stdGauss ι) ≤ ENNReal.ofReal (C1 / j) := by
    intro M _ s d hs hd hnM i
    have hshell : lattice_shell (lowSite M k) ≤ meshCut (min N N') :=
      (coefficients_shell_iff (by omega) hk).2 hk
    refine le_trans (le_of_eq ?_) (H1 M s hs j (lowSite M k) (by omega) (by omega) (e i) (he i))
    exact coefficients_transfer hS hd (F := fun V => gridHat (fun x => ((coefficients_wick
      (coefficients_high j (gradSymbol s (lowSite M (e i)))) (gradSymbol s (lowSite M (e i)))
        V x : ℝ) : ℂ)) (lowSite M k) + gridHat (fun x => ((coefficients_wick
      (coefficients_low j (gradSymbol s (lowSite M (e i))))
        (coefficients_high j (gradSymbol s (lowSite M (e i)))) V x : ℝ) : ℂ)) (lowSite M k))
      ((coefficients_measurable_wick _ _ _).add (coefficients_measurable_wick _ _ _))
  have ht := htail N _ c hr hc (min_le_left _ _)
  have ht' := htail N' _ c' hr' hc' (min_le_right _ _)
  have hkept := fun i => H2 R h h' N N' hM S c c' hS hc hc' (meshCut (min N N')) j (by omega)
    (by omega) hj4 hjn k hk (e i) (he i)
  simp only [coefficients_Z_split hr j, coefficients_Z_split hr' j, hes]
  set T : Fin 4 → (ι → ℝ) → ℂ := fun i g => gridHat (fun x => ((coefficients_wick
    (coefficients_high j (gradSymbol (N * h) (lowSite N (e i)))) (gradSymbol (N * h)
      (lowSite N (e i))) (meshField S c g) x : ℝ) : ℂ)) (lowSite N k) +
    gridHat (fun x => ((coefficients_wick (coefficients_low j (gradSymbol (N * h)
      (lowSite N (e i)))) (coefficients_high j (gradSymbol (N * h) (lowSite N (e i))))
        (meshField S c g) x : ℝ) : ℂ)) (lowSite N k) with hT
  set T' : Fin 4 → (ι → ℝ) → ℂ := fun i g => gridHat (fun x => ((coefficients_wick
    (coefficients_high j (gradSymbol (N' * h') (lowSite N' (e i)))) (gradSymbol (N' * h')
      (lowSite N' (e i))) (meshField S c' g) x : ℝ) : ℂ)) (lowSite N' k) +
    gridHat (fun x => ((coefficients_wick (coefficients_low j (gradSymbol (N' * h')
      (lowSite N' (e i)))) (coefficients_high j (gradSymbol (N' * h') (lowSite N' (e i))))
        (meshField S c' g) x : ℝ) : ℂ)) (lowSite N' k) with hT'
  set K : Fin 4 → (ι → ℝ) → ℂ := fun i g => gridHat (fun x => ((coefficients_wick
    (coefficients_low j (gradSymbol (N * h) (lowSite N (e i)))) (coefficients_low j
      (gradSymbol (N * h) (lowSite N (e i)))) (meshField S c g) x : ℝ) : ℂ)) (lowSite N k) -
    gridHat (fun x => ((coefficients_wick (coefficients_low j (gradSymbol (N' * h')
      (lowSite N' (e i)))) (coefficients_low j (gradSymbol (N' * h') (lowSite N' (e i))))
        (meshField S c' g) x : ℝ) : ℂ)) (lowSite N' k) with hK
  have hsum : ∀ X Y : (ι → ℝ) → ℂ, X = Y → eLpNorm Y 2 (stdGauss ι) ≤
      ENNReal.ofReal ((2 * C0 + 8 * C1 + 2 * C2) * R ^ 3 *
        ((min N N' : ℕ) : ℝ) ^ (-(1 / 4) : ℝ)) → eLpNorm X 2 (stdGauss ι) ≤
      ENNReal.ofReal ((2 * C0 + 8 * C1 + 2 * C2) * R ^ 3 *
        ((min N N' : ℕ) : ℝ) ^ (-(1 / 4) : ℝ)) := fun X Y hXY hY => hXY ▸ hY
  refine hsum _ ((1 / 2 : ℂ) • ∑ i, ((T i - T' i) + K i)) ?_ ?_
  · funext g
    rw [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply, Pi.sub_apply, hT, hT', hK]
    ring
  have hi : ∀ i, eLpNorm ((T i - T' i) + K i) 2 (stdGauss ι) ≤
      ENNReal.ofReal (2 * (C1 / j) + C2 * (j : ℝ) ^ 2 / (min N N' : ℕ)) := by
    intro i
    refine (eLpNorm_add_le one_le_two).trans ((add_le_add ((eLpNorm_sub_le one_le_two).trans
      (add_le_add (ht i) (ht' i))) (hkept i)).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), two_mul]
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [eLpNorm_const_smul, ← ofReal_norm, hhalf]
  refine (mul_le_mul_right ((eLpNorm_sum_le one_le_two).trans
    (Finset.sum_le_sum fun i _ => hi i)) _).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  set z : ℝ := ((min N N' : ℕ) : ℝ) ^ (-(1 / 4) : ℝ)
  have hz : 0 ≤ z := Real.rpow_nonneg hn.le _
  have g1 : C1 / j ≤ C1 * (2 * z) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hj5 hC1.le
  have g2 : C2 * (j : ℝ) ^ 2 / (min N N' : ℕ) ≤ C2 * z := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hj6 hC2.le
  calc 1 / 2 * (((4 : ℕ) : ℝ) * (2 * (C1 / j) + C2 * (j : ℝ) ^ 2 / (min N N' : ℕ)))
      ≤ 1 / 2 * (((4 : ℕ) : ℝ) * (2 * (C1 * (2 * z)) + C2 * z)) := by
        rw [Nat.cast_ofNat]
        linarith
    _ = (8 * C1 + 2 * C2) * 1 * z := by
        rw [Nat.cast_ofNat]
        ring
    _ ≤ (2 * C0 + 8 * C1 + 2 * C2) * R ^ 3 * z := by
        refine mul_le_mul_of_nonneg_right ?_ hz
        exact mul_le_mul (by linarith) (by linarith) zero_le_one (by positivity)

/-! ### The differences under a tile law -/

/-- The tiles that carry a polynomial in the Gaussians of the pieces number at most `4 A R²`,
§8.3 [ss:proxy:3]. -/
private lemma coefficients_tiles {A R : ℝ} (hA : 1 ≤ A) (hR : 2 ≤ R) {ι θ : Type*} [Finite θ]
    {S : ι → Set (ℝ × ℝ)} {tile : ι → θ} (hT : IsTiling A R S tile) :
    ∃ T : Finset θ, (∀ i, pieceArea S i ≠ 0 → tile i ∈ T) ∧ (T.card : ℝ) ≤ 4 * A * R ^ 2 := by
  classical
  have hfin : ({t | ∃ i, tile i = t ∧ (S i).Nonempty} : Set θ).Finite := Set.toFinite _
  refine ⟨hfin.toFinset, fun i hi => ?_, ?_⟩
  · rw [Set.Finite.mem_toFinset]
    exact ⟨i, rfl, coefficients_nonempty hi⟩
  · rw [← Set.ncard_eq_toFinset_card _ hfin]
    refine (tiling_card_le hR hT).trans ?_
    have h1 : (R + 1) ^ 2 ≤ (2 * R) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith

/-- The second moment of a linear form in the noise, §8.3 [ss:proxy:3]. -/
private lemma coefficients_mean {N : ℕ} [NeZero N] (d : Site N → ℝ) :
    ∫ V, (∑ y, d y * V y) * (∑ y, d y * V y) ∂noiseLaw N = ∑ y, d y ^ 2 := by
  have hprob : IsProbabilityMeasure (noiseLaw N) := by
    unfold noiseLaw
    infer_instance
  have hX : ∀ y : Site N, MemLp (fun t : ℝ => d y * t) 2 (ProbabilityTheory.gaussianReal 0 1) :=
    fun y => (ProbabilityTheory.memLp_id_gaussianReal 2).const_mul (d y)
  have hXm : ∀ y : Site N, MemLp (fun V : Site N → ℝ => d y * V y) 2 (noiseLaw N) := fun y =>
    (hX y).comp_measurePreserving
      (measurePreserving_eval (fun _ : Site N => ProbabilityTheory.gaussianReal 0 1) y)
  have hmem : MemLp (fun V : Site N → ℝ => ∑ y, d y * V y) 2 (noiseLaw N) :=
    memLp_finsetSum _ fun y _ => hXm y
  have hv := ProbabilityTheory.variance_sum_pi
    (μ := fun _ : Site N => ProbabilityTheory.gaussianReal 0 1) hX
  have hmean : ∫ V, (∑ y, d y * V y) ∂noiseLaw N = 0 := by
    rw [integral_finsetSum _ fun y _ => (hXm y).integrable one_le_two]
    refine Finset.sum_eq_zero fun y _ => ?_
    have h0 : ∫ V, V y ∂noiseLaw N = 0 :=
      (integral_comp_eval (μ := fun _ : Site N => ProbabilityTheory.gaussianReal 0 1) (i := y)
        aestronglyMeasurable_id).trans ProbabilityTheory.integral_id_gaussianReal
    rw [integral_const_mul, h0, mul_zero]
  simp only [← sq]
  rw [← ProbabilityTheory.variance_of_integral_eq_zero hmem.aestronglyMeasurable.aemeasurable hmean]
  have e : (fun V : Site N → ℝ => ∑ y, d y * V y) = ∑ y, fun V : Site N → ℝ => d y * V y := by
    funext V
    rw [Finset.sum_apply]
  rw [e]
  refine hv.trans (Finset.sum_congr rfl fun y _ => ?_)
  rw [ProbabilityTheory.variance_const_mul, ProbabilityTheory.variance_fun_id_gaussianReal,
    NNReal.coe_one, mul_one]

/-- A real combination of the values of `Z` on one mesh is a centred quadratic polynomial in the
Gaussians of the pieces, §8.4 [ss:proxy:4]. -/
private lemma coefficients_Z_chaos {N : ℕ} [NeZero N] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Set (ℝ × ℝ)} {c : ι → Site N} (hS : IsPieces S) (hc : IsRefined N S c) {r : ℝ}
    (hr : 0 < r) (a : Site N → ℝ) : ∃ B : Matrix ι ι ℝ, B.IsSymm ∧
      (∀ i j, B i j ≠ 0 → pieceArea S i ≠ 0 ∧ pieceArea S j ≠ 0) ∧
      ∀ g, ∑ x, a x * meshZ r (meshField S c g) x = gaussChaos B g := by
  choose d hd using fun (i : Fin 4) (x : Site N) =>
    coefficients_form (gradSymbol r (kernel_step N i)) x
  set M : Matrix (Site N) (Site N) ℝ := Matrix.of fun y y' =>
    ∑ x, a x * (1 / 2 * ∑ i, d i x y * d i x y') with hM
  have hMs : M.IsSymm := Matrix.IsSymm.ext fun y y' => by
    simp only [hM, Matrix.of_apply, mul_comm (d _ _ y)]
  obtain ⟨B, hBs, hB0, -, hB⟩ := (meshField_chaos hS hc).2 M hMs
  refine ⟨B, hBs, hB0, fun g => ?_⟩
  rw [← hB]
  generalize meshField S c g = V
  have h : ∀ i x, coefficients_wick (gradSymbol r (kernel_step N i))
      (gradSymbol r (kernel_step N i)) V x =
        ∑ y, ∑ y', d i x y * d i x y' * (V y * V y' - if y = y' then 1 else 0) := by
    intro i x
    simp only [coefficients_wick, hd]
    rw [coefficients_mean]
    simp only [mul_sub, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => by ring
    · simp [sq]
  have h1 : ∀ x, meshZ r V x =
      ∑ y, ∑ y', 1 / 2 * (∑ i, d i x y * d i x y') * (V y * V y' - if y = y' then 1 else 0) := by
    intro x
    rw [coefficients_Z_eq hr, Finset.sum_congr rfl fun i _ => h i x, Finset.sum_comm,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y' _ => ?_
    rw [← Finset.sum_mul, mul_assoc]
  simp only [h1, gaussChaos, hM, Matrix.of_apply, Finset.mul_sum (s := Finset.univ (α := Site N))]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y' _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- An `L²` bound gives a bound of the second moment, §8.3 [ss:proxy:3]. -/
private lemma coefficients_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
    {K : ℝ} (hK : 0 ≤ K) (h : eLpNorm X 2 μ ≤ ENNReal.ofReal K) :
    ∫ ω, X ω ^ 2 ∂μ ≤ K ^ 2 := by
  have hL : MemLp X 2 μ := h.trans_lt ENNReal.ofReal_lt_top
  have h1 := hL.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at h1
  have h0 : 0 ≤ ∫ ω, X ω ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
  rw [h1] at h
  have h2 := (ENNReal.ofReal_le_ofReal_iff hK).1 h
  rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at h2
  exact (Real.sqrt_le_left hK).1 h2

/-- The difference of real combinations of the values of `Z` on the two meshes is one centred
quadratic polynomial, and the tile bound applies to it, §8.4 [ss:proxy:4]. -/
private lemma coefficients_Z_tilt {A R : ℝ} (hA : 1 ≤ A) (hR : 2 ≤ R) {ι θ : Type*} [Fintype ι]
    [Fintype θ] {N N' : ℕ} [NeZero N] [NeZero N'] {S : ι → Set (ℝ × ℝ)} {c : ι → Site N}
    {c' : ι → Site N'} {tile : ι → θ} {ν : Measure (ι → ℝ)} (hS : IsPieces S)
    (hc : IsRefined N S c) (hc' : IsRefined N' S c') (hT : IsTiling A R S tile)
    (hν : MeshTileLaw tile ν) {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') (a : Site N → ℝ)
    (a' : Site N' → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (h : eLpNorm (fun g => (∑ x, a x * meshZ r (meshField S c g) x) -
      ∑ x, a' x * meshZ r' (meshField S c' g) x) 2 (stdGauss ι) ≤ ENNReal.ofReal K) {p : ℝ}
    (hp : 1 ≤ p) :
    eLpNorm (fun g => (∑ x, a x * meshZ r (meshField S c g) x) -
      ∑ x, a' x * meshZ r' (meshField S c' g) x) (ENNReal.ofReal p) ν ≤
        ENNReal.ofReal (360 * A * R ^ 2 * p * K) := by
  classical
  obtain ⟨T, hT1, hT2⟩ := coefficients_tiles hA hR hT
  obtain ⟨B, hBs, hB0, hB⟩ := coefficients_Z_chaos hS hc hr a
  obtain ⟨B', hBs', hB0', hB'⟩ := coefficients_Z_chaos hS hc' hr' a'
  have e : ∀ g, (∑ x, a x * meshZ r (meshField S c g) x) -
      ∑ x, a' x * meshZ r' (meshField S c' g) x = gaussChaos (B - B') g := by
    intro g
    rw [hB, hB']
    simp only [gaussChaos, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
  simp only [e] at h ⊢
  have hs : (B - B').IsSymm := hBs.sub hBs'
  have h1 := coefficients_sq_le hK h
  rw [gaussChaos_sq_integral hs] at h1
  have h2 : matrixHS (B - B') ≤ K := by
    refine le_of_sq_le_sq ?_ hK
    nlinarith [sq_nonneg (matrixHS (B - B'))]
  have hsupp : ∀ i j, (B - B') i j ≠ 0 → tile i ∈ T ∧ tile j ∈ T := by
    intro i j hij
    have h3 : pieceArea S i ≠ 0 ∧ pieceArea S j ≠ 0 := by
      rcases eq_or_ne (B i j) 0 with h4 | h4
      · refine hB0' i j fun h5 => hij ?_
        rw [Matrix.sub_apply, h4, h5, sub_zero]
      · exact hB0 i j h4
    exact ⟨hT1 i h3.1, hT1 j h3.2⟩
  refine (meshTileLaw_chaos hν T hs hsupp hp).trans (ENNReal.ofReal_le_ofReal ?_)
  calc 90 * p * T.card * matrixHS (B - B') ≤ 90 * p * (4 * A * R ^ 2) * K :=
        mul_le_mul (mul_le_mul_of_nonneg_left hT2 (by positivity)) h2 (Real.sqrt_nonneg _)
          (by positivity)
    _ = 360 * A * R ^ 2 * p * K := by ring

/-- The same differences under a tile law in every `L^p`: the factor of §8.3 [ss:proxy:3] is `√p R`
for `Y` and `p R²` for `Z`. -/
theorem meshHat_sub_tilt {A : ℝ} (hA : 1 ≤ A) : ∃ C : ℝ, 0 < C ∧
    ∀ (R h h' : ℝ) (N N' : ℕ) [NeZero N] [NeZero N'], IsMeshPair A R h h' N N' →
    ∀ {ι θ : Type} [Fintype ι] [Fintype θ] (S : ι → Set (ℝ × ℝ)) (c : ι → Site N)
      (c' : ι → Site N') (tile : ι → θ) (ν : Measure (ι → ℝ)), IsPieces S → IsRefined N S c →
    IsRefined N' S c' → IsTiling A R S tile → MeshTileLaw tile ν → ∀ p : ℝ, 2 ≤ p →
      ∀ k ∈ lowBox (meshCut (min N N')),
        eLpNorm (fun g =>
            gridHat (fun x => ((massField (N * h) (meshField S c g) x : ℝ) : ℂ)) (lowSite N k) -
              gridHat (fun x => ((massField (N' * h') (meshField S c' g) x : ℝ) : ℂ))
                (lowSite N' k)) (ENNReal.ofReal p) ν ≤
            ENNReal.ofReal (C * Real.sqrt p * R ^ 4 / (min N N' : ℕ)) ∧
          eLpNorm (fun g =>
            gridHat (fun x => ((meshZ (N * h) (meshField S c g) x : ℝ) : ℂ)) (lowSite N k) -
              gridHat (fun x => ((meshZ (N' * h') (meshField S c' g) x : ℝ) : ℂ))
                (lowSite N' k)) (ENNReal.ofReal p) ν ≤
            ENNReal.ofReal (C * p * R ^ 5 * ((min N N' : ℕ) : ℝ) ^ (-(1 / 4) : ℝ)) := by
  obtain ⟨C1, hC1, H1⟩ := coefficients_fields hA
  obtain ⟨C2, hC2, H2⟩ := meshZ_hat_sub_le hA
  have hA0 : 0 < A := by linarith
  refine ⟨24 * A * C1 + 720 * A * C2, by positivity, fun R h h' N N' _ _ hM ι θ _ _ S c c' tile ν
    hS hc hc' hT hν p hp k hk => ?_⟩
  have hR := hM.fst.two_le
  have hR0 : 0 < R := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hr := (coefficients_mesh hM.fst).1
  have hr' := (coefficients_mesh hM.snd).1
  have hN0 : 0 < min N N' :=
    lt_min (Nat.pos_of_ne_zero (NeZero.ne N)) (Nat.pos_of_ne_zero (NeZero.ne N'))
  have hn : (0 : ℝ) < (min N N' : ℕ) := Nat.cast_pos.mpr hN0
  constructor
  · -- the linear fields
    obtain ⟨T, hT1, hT2⟩ := coefficients_tiles hA hR hT
    have hk4 : (max |k.1| |k.2|) ^ 4 ≤ ((min N N' : ℕ) : ℤ) := by
      have h1 : max |k.1| |k.2| ≤ (meshCut (min N N') : ℤ) := by
        rw [coefficients_mem_box] at hk
        exact max_le (abs_le.2 hk.1) (abs_le.2 hk.2)
      have h2 : meshCut (min N N') ^ 4 ≤ min N N' := by
        have h3 : ((meshCut (min N N') : ℕ) : ℝ) ^ 4 ≤ (min N N' : ℕ) := by
          have h4 : (1 : ℝ) ≤ (min N N' : ℕ) := by exact_mod_cast hN0
          refine (pow_le_pow_left₀ (Nat.cast_nonneg _)
            (Nat.floor_le (Real.rpow_nonneg hn.le _)) 4).trans ?_
          rw [← Real.rpow_mul_natCast hn.le]
          calc ((min N N' : ℕ) : ℝ) ^ (1 / 16 * ((4 : ℕ) : ℝ)) ≤ ((min N N' : ℕ) : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le h4 (by norm_num)
            _ = _ := Real.rpow_one _
        exact_mod_cast h3
      refine (pow_le_pow_left₀ ((abs_nonneg _).trans (le_max_left _ _)) h1 4).trans ?_
      exact_mod_cast h2
    simp only [coefficients_mass_hat, coefficients_diff_eq]
    set z : ι → ℂ := fun i => ((Real.sqrt (pieceArea S i) : ℝ) : ℂ) *
      (((N * h / ((N * h) ^ 2 + gridSymbol (lowSite N k)) : ℝ) : ℂ) *
          star (phase N (lowSite N k) (c i)) -
        ((N' * h' / ((N' * h') ^ 2 + gridSymbol (lowSite N' k)) : ℝ) : ℂ) *
          star (phase N' (lowSite N' k) (c' i))) with hz
    have hz1 : ∑ i, ‖z i‖ ^ 2 ≤ (C1 / (min N N' : ℕ)) ^ 2 :=
      coefficients_sum_sq hS _ fun i hi => (H1 R h h' N N' hM S c c' hc hc' k hk4 i hi).1
    have hz0 : ∀ i, z i ≠ 0 → tile i ∈ T := by
      intro i hi
      refine hT1 i fun h0 => hi ?_
      simp only [hz, h0, Real.sqrt_zero, Complex.ofReal_zero, zero_mul]
    have hTs : Real.sqrt T.card ≤ 2 * A * R := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, hT2.trans ?_⟩
      nlinarith [mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ A * R ^ 2)]
    have key : ∀ a : ι → ℝ, (∀ i, |a i| ≤ ‖z i‖) →
        eLpNorm (fun g : ι → ℝ => ∑ i, a i * g i) (ENNReal.ofReal p) ν ≤
          ENNReal.ofReal (12 * A * C1 * Real.sqrt p * R / (min N N' : ℕ)) := by
      intro a ha
      refine (meshTileLaw_linear hν T (fun i hi => hz0 i fun h0 => hi ?_) hp1).trans
        (ENNReal.ofReal_le_ofReal ?_)
      · have h1 := ha i
        rw [h0, norm_zero] at h1
        exact abs_nonpos_iff.1 h1
      · have h1 : Real.sqrt (∑ i, a i ^ 2) ≤ C1 / (min N N' : ℕ) := by
          refine Real.sqrt_le_iff.2 ⟨by positivity, le_trans ?_ hz1⟩
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (ha i) 2
        calc 6 * Real.sqrt p * Real.sqrt T.card * Real.sqrt (∑ i, a i ^ 2)
            ≤ 6 * Real.sqrt p * (2 * A * R) * (C1 / (min N N' : ℕ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hTs (by positivity)) h1 (Real.sqrt_nonneg _)
                (by positivity)
          _ = 12 * A * C1 * Real.sqrt p * R / (min N N' : ℕ) := by ring
    refine (coefficients_re_im (by fun_prop) hp1
      (B := 12 * A * C1 * Real.sqrt p * R / (min N N' : ℕ)) (by positivity) ?_ ?_).trans
      (ENNReal.ofReal_le_ofReal ?_)
    · simp only [Complex.re_sum, Complex.re_mul_ofReal]
      exact key _ fun i => Complex.abs_re_le_norm _
    · simp only [Complex.im_sum, Complex.im_mul_ofReal]
      exact key _ fun i => Complex.abs_im_le_norm _
    · rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ hn.le
      have hR4 : R ≤ R ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
      have h1 : 0 ≤ 720 * A * C2 * Real.sqrt p * R ^ 4 := by positivity
      have h2 := mul_le_mul_of_nonneg_left hR4 (by positivity : 0 ≤ 24 * A * C1 * Real.sqrt p)
      linarith
  · -- the quadratic fields
    have h2 := H2 R h h' N N' hM S c c' hS hc hc' k hk
    set w : ℝ := ((min N N' : ℕ) : ℝ) ^ (-(1 / 4) : ℝ)
    have hw : 0 ≤ w := Real.rpow_nonneg hn.le _
    have hK : 0 ≤ C2 * R ^ 3 * w := by positivity
    set F : (ι → ℝ) → ℂ := fun g =>
      gridHat (fun x => ((meshZ (N * h) (meshField S c g) x : ℝ) : ℂ)) (lowSite N k) -
        gridHat (fun x => ((meshZ (N' * h') (meshField S c' g) x : ℝ) : ℂ)) (lowSite N' k) with hF
    have hFm : Measurable F :=
      ((coefficients_measurable_Z _ _).comp (coefficients_measurable_mesh S c)).sub
        ((coefficients_measurable_Z _ _).comp (coefficients_measurable_mesh S c'))
    have hsum : ∀ {M : ℕ} [NeZero M] (q : Site M) (f : Site M → ℝ),
        gridHat (fun x => ((f x : ℝ) : ℂ)) q =
          ∑ x, ((M : ℂ) ^ 2)⁻¹ * star (phase M q x) * ((f x : ℝ) : ℂ) := by
      intro M _ q f
      rw [gridHat, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    have hre : ∀ g, (F g).re =
        (∑ x, (((N : ℂ) ^ 2)⁻¹ * star (phase N (lowSite N k) x)).re *
            meshZ (N * h) (meshField S c g) x) -
          ∑ x, (((N' : ℂ) ^ 2)⁻¹ * star (phase N' (lowSite N' k) x)).re *
            meshZ (N' * h') (meshField S c' g) x := by
      intro g
      simp only [hF, hsum, Complex.sub_re, Complex.re_sum, Complex.re_mul_ofReal]
    have him : ∀ g, (F g).im =
        (∑ x, (((N : ℂ) ^ 2)⁻¹ * star (phase N (lowSite N k) x)).im *
            meshZ (N * h) (meshField S c g) x) -
          ∑ x, (((N' : ℂ) ^ 2)⁻¹ * star (phase N' (lowSite N' k) x)).im *
            meshZ (N' * h') (meshField S c' g) x := by
      intro g
      simp only [hF, hsum, Complex.sub_im, Complex.im_sum, Complex.im_mul_ofReal]
    refine (coefficients_re_im hFm hp1 (B := 360 * A * R ^ 2 * p * (C2 * R ^ 3 * w))
      (by positivity) ?_ ?_).trans (ENNReal.ofReal_le_ofReal ?_)
    · have h3 : eLpNorm (fun g => (F g).re) 2 (stdGauss ι) ≤ ENNReal.ofReal (C2 * R ^ 3 * w) :=
        (eLpNorm_mono (Complex.measurable_re.comp hFm).aestronglyMeasurable fun g =>
          Complex.abs_re_le_norm _).trans h2
      simp only [hre] at h3 ⊢
      exact coefficients_Z_tilt hA hR hS hc hc' hT hν hr hr' _ _ hK h3 hp1
    · have h3 : eLpNorm (fun g => (F g).im) 2 (stdGauss ι) ≤ ENNReal.ofReal (C2 * R ^ 3 * w) :=
        (eLpNorm_mono (Complex.measurable_im.comp hFm).aestronglyMeasurable fun g =>
          Complex.abs_im_le_norm _).trans h2
      simp only [him] at h3 ⊢
      exact coefficients_Z_tilt hA hR hS hc hc' hT hν hr hr' _ _ hK h3 hp1
    · have h1 : 0 ≤ 24 * A * C1 * p * R ^ 5 * w := by positivity
      linarith

end AndersonEdge
