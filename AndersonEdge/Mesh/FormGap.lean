module

public import AndersonEdge.Mesh.LowField

/-!
# Comparison of the forms on low tests

(8.9) [disp:proxy:9] for every sample, with one random constant for all tests.
-/

@[expose] public section

open MeasureTheory Anderson2D.Fourier

noncomputable section

namespace AndersonEdge

/-! ### Characters at the corners of two cells -/

/-- A character at an integer frequency and an integer point, §8.4 [ss:proxy:4]. -/
private lemma formGap_phase_int {N : ℕ} [NeZero N] (k a : ℤ × ℤ) :
    phase N (lowSite N k) (lowSite N a) =
      Complex.exp (Complex.I * ((2 * Real.pi * (k.1 * a.1 + k.2 * a.2) / N : ℝ) : ℂ)) := by
  simp only [phase, lowSite, ← Int.cast_mul, ZMod.stdAddChar_coe]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- A site of the grid is an integer point, §8.4 [ss:proxy:4]. -/
private lemma formGap_site {N : ℕ} [NeZero N] (x : Site N) :
    lowSite N ((x.1.val : ℤ), (x.2.val : ℤ)) = x := by
  simp [lowSite]

/-- A character has modulus one, §8.4 [ss:proxy:4]. -/
private lemma formGap_phase_norm {N : ℕ} [NeZero N] (k x : Site N) : ‖phase N k x‖ = 1 := by
  simp only [phase, norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, mul_one]

/-- A character is multiplicative in the site, §8.4 [ss:proxy:4]. -/
private lemma formGap_phase_add {N : ℕ} [NeZero N] (k x y : Site N) :
    phase N k (x + y) = phase N k x * phase N k y := by
  simp only [phase, Prod.fst_add, Prod.snd_add, mul_add, AddChar.map_add_eq_mul]
  ring

/-- The exponential is Lipschitz on the imaginary axis, §8.4 [ss:proxy:4]. -/
private lemma formGap_exp_sub (x y : ℝ) :
    ‖Complex.exp (Complex.I * x) - Complex.exp (Complex.I * y)‖ ≤ |x - y| := by
  have e : Complex.exp (Complex.I * x) - Complex.exp (Complex.I * y) =
      Complex.exp (Complex.I * y) * (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast
    ring
  rw [e, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- The exponential on the imaginary axis to first order, §8.4 [ss:proxy:4]. -/
private lemma formGap_exp_taylor (x : ℝ) :
    ‖Complex.exp (Complex.I * x) - 1 - Complex.I * x‖ ≤ 2 * x ^ 2 := by
  have hx : ‖Complex.I * (x : ℂ)‖ = |x| := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  rcases le_total |x| 1 with h | h
  · have h1 := Complex.norm_exp_sub_one_sub_id_le (x := Complex.I * (x : ℂ)) (by rw [hx]; exact h)
    rw [hx, sq_abs] at h1
    linarith [sq_nonneg x]
  · have h1 : ‖Complex.exp (Complex.I * x) - 1‖ ≤ |x| :=
      Real.norm_exp_I_mul_ofReal_sub_one_le
    have h2 := norm_sub_le (Complex.exp (Complex.I * x) - 1) (Complex.I * x)
    rw [hx] at h2
    have h3 : |x| ≤ x ^ 2 := by
      rw [← sq_abs]
      nlinarith
    linarith

/-- The length of an integer frequency, §8.4 [ss:proxy:4]. -/
private lemma formGap_len (k : ℤ × ℤ) :
    0 ≤ Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ∧
      Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ 2 = (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 ∧
      |(k.1 : ℝ)| ≤ Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ∧
      |(k.2 : ℝ)| ≤ Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) := by
  refine ⟨Real.sqrt_nonneg _, Real.sq_sqrt (by positivity), Real.abs_le_sqrt ?_,
    Real.abs_le_sqrt ?_⟩
  · linarith [sq_nonneg (k.2 : ℝ)]
  · linarith [sq_nonneg (k.1 : ℝ)]

/-- The characters sampled at the corners of two cells with a common piece differ by `C|k|/n`,
after (8.10) [disp:proxy:10]. -/
private lemma formGap_phase_sub {N N' : ℕ} [NeZero N] [NeZero N'] {ι : Type*}
    {S : ι → Set (ℝ × ℝ)} {c : ι → Site N} {c' : ι → Site N'} (hc : IsRefined N S c)
    (hc' : IsRefined N' S c') {i : ι} (hi : (S i).Nonempty) (k : ℤ × ℤ) :
    ‖phase N (lowSite N k) (c i) - phase N' (lowSite N' k) (c' i)‖ ≤
      26 * Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) / (min N N' : ℕ) := by
  obtain ⟨h0, -, h1, h2⟩ := formGap_len k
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
  rw [← formGap_site (c i), ← formGap_site (c' i), formGap_phase_int, formGap_phase_int]
  refine (formGap_exp_sub _ _).trans ?_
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

/-- The multiplier `N(e_k(e) - 1)` of a step at a low frequency: its size, and its distance to the
multiplier of the derivative, §8.4 [ss:proxy:4]. -/
private lemma formGap_step {e : ℤ × ℤ} (he : IsStep e) (k : ℤ × ℤ) :
    ∃ z : ℂ, ∀ (N : ℕ) [NeZero N],
      ‖(N : ℂ) * (phase N (lowSite N k) (lowSite N e) - 1)‖ ≤
          6.5 * Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ∧
        ‖(N : ℂ) * (phase N (lowSite N k) (lowSite N e) - 1) - z‖ ≤
          84.5 * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) / N := by
  obtain ⟨h0, hsq, h1, h2⟩ := formGap_len k
  set κ := Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)
  set t : ℝ := 2 * Real.pi * (k.1 * e.1 + k.2 * e.2) with ht
  have hπ : 2 * Real.pi ≤ 6.5 := by linarith [Real.pi_lt_d2]
  have ht1 : |t| ≤ 6.5 * κ := by
    rw [ht, abs_mul, abs_of_pos Real.two_pi_pos]
    refine mul_le_mul hπ ?_ (abs_nonneg _) (by norm_num)
    rcases he with rfl | rfl | rfl | rfl <;> simpa
  refine ⟨Complex.I * t, fun N _ => ?_⟩
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [formGap_phase_int, ← ht]
  constructor
  · rw [norm_mul, Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left Real.norm_exp_I_mul_ofReal_sub_one_le hN.le).trans ?_
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hN, mul_div_cancel₀ _ hN.ne']
    exact ht1
  · have e1 : (N : ℂ) * (Complex.exp (Complex.I * ((t / N : ℝ) : ℂ)) - 1) - Complex.I * t =
        N * (Complex.exp (Complex.I * ((t / N : ℝ) : ℂ)) - 1 - Complex.I * ((t / N : ℝ) : ℂ)) := by
      push_cast
      field_simp
    rw [e1, norm_mul, Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left (formGap_exp_taylor _) hN.le).trans ?_
    have h3 : t ^ 2 ≤ 42.25 * κ ^ 2 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg t]
    have e2 : (N : ℝ) * (2 * (t / N) ^ 2) = 2 * t ^ 2 / N := by
      field_simp
    rw [e2, ← hsq]
    exact div_le_div_of_nonneg_right (by linarith) hN.le

/-! ### Step errors of a low test -/

/-- The box of low frequencies, §8.4 [ss:proxy:4]. -/
private lemma formGap_box {m : ℕ} :
    (∀ k ∈ lowBox m, (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 ≤ 2 * (m : ℝ) ^ 2) ∧
      (1 ≤ m → ((lowBox m).card : ℝ) ≤ 9 * (m : ℝ) ^ 2) := by
  constructor
  · intro k hk
    simp only [lowBox, Finset.mem_product, Finset.mem_Icc] at hk
    have h : ∀ z : ℤ, -(m : ℤ) ≤ z → z ≤ m → (z : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := fun z h1 h2 =>
      sq_le_sq' (by exact_mod_cast h1) (by exact_mod_cast h2)
    linarith [h _ hk.1.1 hk.1.2, h _ hk.2.1 hk.2.2]
  · intro hm
    have h : (lowBox m).card = (2 * m + 1) * (2 * m + 1) := by
      rw [lowBox, Finset.card_product, Int.card_Icc]
      congr 1 <;> omega
    rw [h]
    have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    push_cast
    nlinarith

/-- `∑ |k| |b_k| ≤ 3m ‖v‖_{H¹}` for a low test, after (8.10) [disp:proxy:10]. -/
private lemma formGap_sum_len {m : ℕ} (hm : 1 ≤ m) (b : ℤ × ℤ → ℂ) :
    ∑ k ∈ lowBox m, ‖b k‖ * Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ≤ 3 * m * lowNorm m b := by
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq (lowBox m) (fun _ => (1 : ℝ))
    (fun k => ‖b k‖ * Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
  have h2 : ∑ k ∈ lowBox m, (‖b k‖ * Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)) ^ 2 ≤
      lowNorm m b ^ 2 := by
    rw [lowNorm, Real.sq_sqrt (Finset.sum_nonneg fun k _ => by positivity)]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [mul_pow, (formGap_len k).2.1, mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h0 : 0 ≤ lowNorm m b := Real.sqrt_nonneg _
  refine le_of_sq_le_sq ?_ (by positivity)
  refine h1.trans ((mul_le_mul (formGap_box.2 hm) h2 (Finset.sum_nonneg fun k _ => by positivity)
    (by positivity)).trans (le_of_eq (by ring)))

/-- The step extensions of a low test on two meshes, and of its forward gradients, after
(8.10) [disp:proxy:10]. -/
theorem lowTest_gap_le : ∃ C : ℝ, 0 < C ∧ ∀ (N N' : ℕ) [NeZero N] [NeZero N'] (m : ℕ), 1 ≤ m →
    2 * m < min N N' → ∀ {ι : Type} (S : ι → Set (ℝ × ℝ)) (c : ι → Site N) (c' : ι → Site N'),
    IsRefined N S c → IsRefined N' S c' → ∀ (b : ℤ × ℤ → ℂ) (i : ι), (S i).Nonempty →
      ‖lowTest N m b (c i) - lowTest N' m b (c' i)‖ ≤
          C * (m : ℝ) ^ 3 / (min N N' : ℕ) * lowNorm m b ∧
        ∀ e : ℤ × ℤ, IsStep e →
          ‖N * (lowTest N m b (c i + lowSite N e) - lowTest N m b (c i)) -
              N' * (lowTest N' m b (c' i + lowSite N' e) - lowTest N' m b (c' i))‖ ≤
            C * (m : ℝ) ^ 4 / (min N N' : ℕ) * lowNorm m b := by
  refine ⟨2028, by norm_num, ?_⟩
  intro N N' _ _ m hm hmn ι S c c' hc hc' b i hi
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hN' : (0 : ℝ) < N' := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N'))
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hV : 0 ≤ lowNorm m b := Real.sqrt_nonneg _
  have hsum := formGap_sum_len hm b
  have hph := formGap_phase_sub hc hc' hi
  have hnN : ((min N N' : ℕ) : ℝ) ≤ N := by exact_mod_cast min_le_left N N'
  have hnN' : ((min N N' : ℕ) : ℝ) ≤ N' := by exact_mod_cast min_le_right N N'
  have hn : (0 : ℝ) < (min N N' : ℕ) := by
    rw [Nat.cast_min]
    exact lt_min hN hN'
  set n : ℝ := ((min N N' : ℕ) : ℝ)
  constructor
  · have h1 : ‖lowTest N m b (c i) - lowTest N' m b (c' i)‖ ≤
        ∑ k ∈ lowBox m, 26 / n * (‖b k‖ * Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)) := by
      rw [lowTest, lowTest, ← Finset.sum_sub_distrib]
      refine norm_sum_le_of_le _ fun k _ => ?_
      rw [← mul_sub, norm_mul]
      refine (mul_le_mul_of_nonneg_left (hph k) (norm_nonneg _)).trans (le_of_eq (by ring))
    rw [← Finset.mul_sum] at h1
    refine h1.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_)
    have h2 : (m : ℝ) ≤ m ^ 3 := le_self_pow₀ hm1 (by norm_num)
    calc 26 / n * (3 * m * lowNorm m b) = 78 * (m : ℝ) / n * lowNorm m b := by ring
      _ ≤ 2028 * (m : ℝ) ^ 3 / n * lowNorm m b := by
        gcongr
        norm_num
  · intro e he
    have hexp : ∀ (M : ℕ) [NeZero M] (x : Site M),
        (M : ℂ) * (lowTest M m b (x + lowSite M e) - lowTest M m b x) =
          ∑ k ∈ lowBox m, b k * (M * (phase M (lowSite M k) (lowSite M e) - 1) *
            phase M (lowSite M k) x) := by
      intro M _ x
      rw [lowTest, lowTest, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [formGap_phase_add]
      ring
    have h1 : ‖N * (lowTest N m b (c i + lowSite N e) - lowTest N m b (c i)) -
        N' * (lowTest N' m b (c' i + lowSite N' e) - lowTest N' m b (c' i))‖ ≤
        ∑ k ∈ lowBox m, 676 * m / n *
          (‖b k‖ * Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)) := by
      rw [hexp N, hexp N', ← Finset.sum_sub_distrib]
      refine norm_sum_le_of_le _ fun k hk => ?_
      rw [← mul_sub, norm_mul]
      obtain ⟨z, hz⟩ := formGap_step he k
      obtain ⟨-, z1⟩ := hz N
      obtain ⟨z2, z3⟩ := hz N'
      have z4 := hph k
      have hκ := formGap_box.1 k hk
      obtain ⟨h0, hsq, -, -⟩ := formGap_len k
      rw [← hsq] at z1 z3 hκ
      set κ := Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)
      set M1 := (N : ℂ) * (phase N (lowSite N k) (lowSite N e) - 1)
      set M2 := (N' : ℂ) * (phase N' (lowSite N' k) (lowSite N' e) - 1)
      set p1 := phase N (lowSite N k) (c i) with hp1
      set p2 := phase N' (lowSite N' k) (c' i)
      have hp : ‖p1‖ = 1 := formGap_phase_norm _ _
      have z1' : ‖M1 - z‖ ≤ 84.5 * κ ^ 2 / n := z1.trans (by gcongr)
      have z3' : ‖M2 - z‖ ≤ 84.5 * κ ^ 2 / n := z3.trans (by gcongr)
      have e1 : M1 * p1 - M2 * p2 = ((M1 - z) - (M2 - z)) * p1 + M2 * (p1 - p2) := by ring
      have z5 : ‖M1 * p1 - M2 * p2‖ ≤ 338 * κ ^ 2 / n := by
        rw [e1]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, hp, mul_one]
        have a1 := (norm_sub_le (M1 - z) (M2 - z)).trans (add_le_add z1' z3')
        have a2 : ‖M2‖ * ‖p1 - p2‖ ≤ 6.5 * κ * (26 * κ / n) :=
          mul_le_mul z2 z4 (norm_nonneg _) (by positivity)
        refine (add_le_add a1 a2).trans (le_of_eq (by ring))
      have hκm : κ ≤ 2 * m := by
        refine le_of_sq_le_sq ?_ (by positivity)
        nlinarith [sq_nonneg (m : ℝ)]
      have z6 : 338 * κ ^ 2 / n ≤ 676 * m / n * κ := by
        have : 338 * κ ^ 2 ≤ 676 * m * κ := by nlinarith
        calc 338 * κ ^ 2 / n ≤ 676 * m * κ / n := by gcongr
          _ = 676 * m / n * κ := by ring
      calc ‖b k‖ * ‖M1 * p1 - M2 * p2‖ ≤ ‖b k‖ * (676 * m / n * κ) :=
            mul_le_mul_of_nonneg_left (z5.trans z6) (norm_nonneg _)
        _ = 676 * m / n * (‖b k‖ * κ) := by ring
    rw [← Finset.mul_sum] at h1
    refine h1.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_)
    have h2 : (m : ℝ) ^ 2 ≤ m ^ 4 := pow_le_pow_right₀ hm1 (by norm_num)
    calc 676 * m / n * (3 * m * lowNorm m b) = 2028 * (m : ℝ) ^ 2 / n * lowNorm m b := by ring
      _ ≤ 2028 * (m : ℝ) ^ 4 / n * lowNorm m b := by gcongr

/-! ### Sums over sites and sums over pieces -/

/-- The areas of the pieces of one cell, §8.1 [ss:proxy:1]. -/
private lemma formGap_area {ι : Type*} [Fintype ι] {N : ℕ} [NeZero N] {S : ι → Set (ℝ × ℝ)}
    {c : ι → Site N} (hS : IsPieces S) (hc : IsRefined N S c) (x : Site N) :
    ∑ i with c i = x, pieceArea S i = ((N : ℝ) ^ 2)⁻¹ := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have h := congrFun (congrFun (meshIso_isometry hS hc) x) x
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  have hterm : ∀ i, (meshIso S c).conjTranspose x i * meshIso S c i x =
      ((if c i = x then (N : ℝ) ^ 2 * pieceArea S i else 0 : ℝ) : ℂ) := by
    intro i
    rw [Matrix.conjTranspose_apply]
    simp only [meshIso, Matrix.of_apply]
    split_ifs
    · rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, mul_mul_mul_comm,
        Real.mul_self_sqrt (show 0 ≤ pieceArea S i from ENNReal.toReal_nonneg), sq]
    · simp
  simp only [hterm] at h
  rw [← Complex.ofReal_sum, ← Finset.sum_filter, ← Finset.mul_sum] at h
  have h' : (N : ℝ) ^ 2 * ∑ i with c i = x, pieceArea S i = 1 := by exact_mod_cast h
  exact eq_inv_of_mul_eq_one_right h'

/-- A normalized sum over the sites is a weighted sum over the pieces, §8.1 [ss:proxy:1]. -/
private lemma formGap_pieces {ι : Type*} [Fintype ι] {N : ℕ} [NeZero N] {S : ι → Set (ℝ × ℝ)}
    {c : ι → Site N} (hS : IsPieces S) (hc : IsRefined N S c) {E : Type*} [AddCommGroup E]
    [Module ℝ E] (f : Site N → E) :
    ((N : ℝ) ^ 2)⁻¹ • ∑ x, f x = ∑ i, pieceArea S i • f (c i) := by
  rw [← Finset.sum_fiberwise Finset.univ c, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← formGap_area hS hc x, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.1 hi).2]

/-- The areas of the pieces add up to one, §8.1 [ss:proxy:1]. -/
private lemma formGap_total {ι : Type*} [Fintype ι] {N : ℕ} [NeZero N] {S : ι → Set (ℝ × ℝ)}
    {c : ι → Site N} (hS : IsPieces S) (hc : IsRefined N S c) : ∑ i, pieceArea S i = 1 := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have h := formGap_pieces hS hc fun _ => (1 : ℝ)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul,
    smul_eq_mul, mul_one] at h
  rw [← h]
  push_cast
  field_simp

/-- A piece of positive area is not empty, §8.1 [ss:proxy:1]. -/
private lemma formGap_nonempty {ι : Type*} {S : ι → Set (ℝ × ℝ)} {i : ι}
    (h : 0 < pieceArea S i) : (S i).Nonempty := by
  by_contra h0
  rw [Set.not_nonempty_iff_eq_empty] at h0
  rw [pieceArea, h0] at h
  simp at h

/-- The supremum over the pieces bounds each difference, (8.8) [disp:proxy:8]. -/
private lemma formGap_le_stepGap {ι E : Type*} [Finite ι] [NormedAddCommGroup E] {N N' : ℕ}
    (S : ι → Set (ℝ × ℝ)) (c : ι → Site N) (c' : ι → Site N') (f : Site N → E) (f' : Site N' → E)
    {i : ι} (hi : (S i).Nonempty) : ‖f (c i) - f' (c' i)‖ ≤ stepGap S c c' f f' :=
  le_ciSup (f := fun i : {i // (S i).Nonempty} => ‖f (c i) - f' (c' i)‖)
    (Set.finite_range _).bddAbove ⟨i, hi⟩

/-! ### Differences of weighted products -/

/-- Cauchy–Schwarz for a weighted sum, §8.4 [ss:proxy:4]. -/
private lemma formGap_cauchy {ι : Type*} [Fintype ι] {w a b : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∑ i, w i * a i ^ 2 ≤ A ^ 2)
    (hb : ∑ i, w i * b i ^ 2 ≤ B ^ 2) : ∑ i, w i * (a i * b i) ≤ A * B := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ (r := fun i => w i * (a i * b i))
    (f := fun i => w i * a i ^ 2) (g := fun i => w i * b i ^ 2)
    (fun i _ => mul_nonneg (hw i) (sq_nonneg _)) (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
    (fun i _ => le_of_eq (by ring))
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow]
  exact h.trans (mul_le_mul ha hb (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _))
    (sq_nonneg _))

/-- Cauchy–Schwarz against the constant one, for weights of total mass at most one,
§8.4 [ss:proxy:4]. -/
private lemma formGap_cauchy_one {ι : Type*} [Fintype ι] {w a : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i ≤ 1) {A : ℝ} (hA : 0 ≤ A) (ha : ∑ i, w i * a i ^ 2 ≤ A ^ 2) :
    ∑ i, w i * a i ≤ A := by
  have h := formGap_cauchy (b := fun _ => 1) hw hA zero_le_one ha (by simpa using hw1)
  simpa using h

/-- The kinetic parts of two meshes, §8.4 [ss:proxy:4]: the coefficients in supremum norm, the
gradients of the tests in `L²`. -/
private lemma formGap_kin {ι : Type*} [Fintype ι] {w A A' : ι → ℝ} {p p' q q' : ι → ℂ}
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i ≤ 1) {η a δ δ' B B' : ℝ} (hη : 0 ≤ η) (ha : 0 ≤ a)
    (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ') (hB : 0 ≤ B) (hB' : 0 ≤ B')
    (h1 : ∀ i, 0 < w i → |A i - A' i| ≤ η) (h2 : ∀ i, |A' i| ≤ a)
    (h3 : ∀ i, 0 < w i → ‖p i - p' i‖ ≤ δ) (h4 : ∀ i, 0 < w i → ‖q i - q' i‖ ≤ δ')
    (hp : ∑ i, w i * ‖p i‖ ^ 2 ≤ B ^ 2) (hp' : ∑ i, w i * ‖p' i‖ ^ 2 ≤ B ^ 2)
    (hq : ∑ i, w i * ‖q i‖ ^ 2 ≤ B' ^ 2) :
    ‖(∑ i, w i • ((A i : ℂ) * (star (p i) * q i))) -
        ∑ i, w i • ((A' i : ℂ) * (star (p' i) * q' i))‖ ≤
      η * (B * B') + a * (δ * B' + B * δ') := by
  have hterm : ∀ i, ‖w i • ((A i : ℂ) * (star (p i) * q i)) -
      w i • ((A' i : ℂ) * (star (p' i) * q' i))‖ ≤
      η * (w i * (‖p i‖ * ‖q i‖)) + a * (δ * (w i * ‖q i‖) + (w i * ‖p' i‖) * δ') := by
    intro i
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hw i)]
    rcases (hw i).eq_or_lt with h | h
    · simp [← h]
    have e : (A i : ℂ) * (star (p i) * q i) - (A' i : ℂ) * (star (p' i) * q' i) =
        ((A i - A' i : ℝ) : ℂ) * (star (p i) * q i) +
          (A' i : ℂ) * (star (p i - p' i) * q i + star (p' i) * (q i - q' i)) := by
      rw [star_sub]
      push_cast
      ring
    have h5 : ‖(A i : ℂ) * (star (p i) * q i) - (A' i : ℂ) * (star (p' i) * q' i)‖ ≤
        η * (‖p i‖ * ‖q i‖) + a * (δ * ‖q i‖ + ‖p' i‖ * δ') := by
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (h1 i h) (by positivity)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        refine mul_le_mul (h2 i) ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _) ha
        · rw [norm_mul, norm_star]
          exact mul_le_mul_of_nonneg_right (h3 i h) (norm_nonneg _)
        · rw [norm_mul, norm_star]
          exact mul_le_mul_of_nonneg_left (h4 i h) (norm_nonneg _)
    exact (mul_le_mul_of_nonneg_left h5 h.le).trans (le_of_eq (by ring))
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le_of_le _ fun i _ => hterm i).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul]
  have s1 := formGap_cauchy hw hB hB' hp hq
  have s2 := formGap_cauchy_one hw hw1 hB' hq
  have s3 := formGap_cauchy_one hw hw1 hB hp'
  gcongr

/-- The potential parts of two meshes, §8.4 [ss:proxy:4]: the low potentials in supremum norm
against `L¹`, then in `L²` against the difference of the densities. -/
private lemma formGap_pot {ι : Type*} [Fintype ι] {w s : ι → ℝ} {G G' L F F' : ι → ℂ}
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i ≤ 1) {γ σ l φ B : ℝ} (hγ : 0 ≤ γ) (hσ : 0 ≤ σ) (hl : 0 ≤ l)
    (hφ : 0 ≤ φ) (h1 : ∀ i, 0 < w i → ‖G i - G' i‖ ≤ γ) (hG : ∀ i, G' i = (s i : ℂ) - L i)
    (hs : ∀ i, |s i| ≤ σ) (hL : ∑ i, w i * ‖L i‖ ^ 2 ≤ l ^ 2) (hF : ∑ i, w i * ‖F i‖ ≤ B)
    (hFF : ∑ i, w i * ‖F i - F' i‖ ^ 2 ≤ φ ^ 2) :
    ‖(∑ i, w i • (G i * F i)) - ∑ i, w i • (G' i * F' i)‖ ≤ γ * B + (σ + l) * φ := by
  have hterm : ∀ i, ‖w i • (G i * F i) - w i • (G' i * F' i)‖ ≤
      γ * (w i * ‖F i‖) + (σ * (w i * ‖F i - F' i‖) + w i * (‖L i‖ * ‖F i - F' i‖)) := by
    intro i
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hw i)]
    rcases (hw i).eq_or_lt with h | h
    · simp [← h]
    have e : G i * F i - G' i * F' i = (G i - G' i) * F i + G' i * (F i - F' i) := by ring
    have h4 : ‖G' i‖ ≤ σ + ‖L i‖ := by
      rw [hG]
      refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hs i
    have h5 : ‖G i * F i - G' i * F' i‖ ≤ γ * ‖F i‖ + (σ + ‖L i‖) * ‖F i - F' i‖ := by
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (h1 i h) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right h4 (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_left h5 h.le).trans (le_of_eq (by ring))
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le_of_le _ fun i _ => hterm i).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  have s1 := formGap_cauchy hw hl hφ hL hFF
  have s2 := formGap_cauchy_one hw hw1 hφ hFF
  have s3 := mul_le_mul_of_nonneg_left hF hγ
  have s4 := mul_le_mul_of_nonneg_left s2 hσ
  linarith

/-- The densities `e^{2Y} v̄ w` of two meshes in `L²`, §8.4 [ss:proxy:4]. -/
private lemma formGap_density {ι : Type*} [Fintype ι] {w E E' : ι → ℝ} {v v' z z' : ι → ℂ}
    (hw : ∀ i, 0 ≤ w i) {η e δ δ' K B B' : ℝ} (hη : 0 ≤ η) (he : 0 ≤ e) (hδ : 0 ≤ δ)
    (hδ' : 0 ≤ δ') (hK : 0 ≤ K) (hB : 0 ≤ B) (hB' : 0 ≤ B')
    (h1 : ∀ i, 0 < w i → |E i - E' i| ≤ η) (h2 : ∀ i, |E' i| ≤ e)
    (h3 : ∀ i, 0 < w i → ‖v i - v' i‖ ≤ δ) (h4 : ∀ i, 0 < w i → ‖z i - z' i‖ ≤ δ')
    (hvz : ∑ i, w i * (‖v i‖ * ‖z i‖) ^ 2 ≤ K ^ 2) (hv' : ∑ i, w i * ‖v' i‖ ^ 2 ≤ B ^ 2)
    (hz : ∑ i, w i * ‖z i‖ ^ 2 ≤ B' ^ 2) :
    ∑ i, w i * ‖(E i : ℂ) * (star (v i) * z i) - (E' i : ℂ) * (star (v' i) * z' i)‖ ^ 2 ≤
      (2 * (η * K + e * (δ * B' + B * δ'))) ^ 2 := by
  have hterm : ∀ i, w i * ‖(E i : ℂ) * (star (v i) * z i) - (E' i : ℂ) * (star (v' i) * z' i)‖ ^ 2 ≤
      3 * (η ^ 2 * (w i * (‖v i‖ * ‖z i‖) ^ 2) + (e * δ) ^ 2 * (w i * ‖z i‖ ^ 2) +
        (e * δ') ^ 2 * (w i * ‖v' i‖ ^ 2)) := by
    intro i
    rcases (hw i).eq_or_lt with h | h
    · simp [← h]
    have e1 : (E i : ℂ) * (star (v i) * z i) - (E' i : ℂ) * (star (v' i) * z' i) =
        ((E i - E' i : ℝ) : ℂ) * (star (v i) * z i) + (E' i : ℂ) * (star (v i - v' i) * z i) +
          (E' i : ℂ) * (star (v' i) * (z i - z' i)) := by
      rw [star_sub]
      push_cast
      ring
    have h5 : ‖(E i : ℂ) * (star (v i) * z i) - (E' i : ℂ) * (star (v' i) * z' i)‖ ≤
        η * (‖v i‖ * ‖z i‖) + e * δ * ‖z i‖ + e * δ' * ‖v' i‖ := by
      rw [e1]
      refine (norm_add₃_le).trans (add_le_add (add_le_add ?_ ?_) ?_)
      · rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (h1 i h) (by positivity)
      · rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (h2 i) (h3 i h) (norm_nonneg _) he)
          (norm_nonneg _)
      · rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
          mul_comm ‖v' i‖, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (h2 i) (h4 i h) (norm_nonneg _) he)
          (norm_nonneg _)
    have h6 : ∀ x y t : ℝ, (x + y + t) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + t ^ 2) := by
      intro x y t
      nlinarith [sq_nonneg (x - y), sq_nonneg (y - t), sq_nonneg (x - t)]
    refine (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) h5 2).trans (h6 _ _ _))
      h.le).trans (le_of_eq (by ring))
  refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum]
  have t1 := mul_le_mul_of_nonneg_left hvz (sq_nonneg η)
  have t2 := mul_le_mul_of_nonneg_left hz (sq_nonneg (e * δ))
  have t3 := mul_le_mul_of_nonneg_left hv' (sq_nonneg (e * δ'))
  have x1 : 0 ≤ η * K := by positivity
  have x2 : 0 ≤ e * δ * B' := by positivity
  have x3 : 0 ≤ e * δ' * B := by positivity
  nlinarith [mul_nonneg x1 x2, mul_nonneg x1 x3, mul_nonneg x2 x3]

/-! ### One mesh -/

/-- The parts of the constant of (8.5) [disp:proxy:5]. -/
private lemma formGap_P {N : ℕ} [NeZero N] (r : ℝ) (V : Site N → ℝ) :
    1 ≤ meshP r V ∧ Real.exp (gridSup (massField r V)) ≤ meshP r V ∧
      holderSemi (3 / 4) (massField r V) ≤ meshP r V ∧
      ∀ x, |massField r V x| ≤ gridSup (massField r V) ∧ |massField r V x| ≤ meshP r V := by
  have h0 : 0 ≤ gridSup (massField r V) := Real.iSup_nonneg fun x => abs_nonneg _
  have h1 : gridSup (massField r V) + 1 ≤ Real.exp (gridSup (massField r V)) :=
    Real.add_one_le_exp _
  have h2 : 0 ≤ holderSemi (3 / 4) (massField r V) :=
    (holderNorm_bounds (by norm_num) (massField r V) 0 0).2.2.1
  have h3 := Real.sqrt_nonneg (sobSq (-(1 / 8)) fun x => ((meshZ r V x : ℝ) : ℂ))
  have h4 : ∀ x, |massField r V x| ≤ gridSup (massField r V) := fun x =>
    le_ciSup (Finite.bddAbove_range fun x => |massField r V x|) x
  unfold meshP
  refine ⟨by linarith, by linarith, by linarith, fun x => ⟨h4 x, ?_⟩⟩
  linarith [h4 x]

/-- The exponentials of the field, (8.5) [disp:proxy:5]. -/
private lemma formGap_exp {N : ℕ} [NeZero N] (r : ℝ) (V : Site N → ℝ) :
    (∀ x, Real.exp (massField r V x) ≤ meshP r V) ∧
      (∀ x y, Real.exp (massField r V x + massField r V y) ≤ meshP r V ^ 2) ∧
      Real.exp (2 * gridSup (massField r V)) ≤ meshP r V ^ 2 := by
  obtain ⟨-, h1, -, h2⟩ := formGap_P r V
  have h3 : ∀ x, Real.exp (massField r V x) ≤ meshP r V := fun x =>
    (Real.exp_le_exp.mpr ((le_abs_self _).trans (h2 x).1)).trans h1
  refine ⟨h3, fun x y => ?_, ?_⟩
  · rw [Real.exp_add, sq]
    exact mul_le_mul (h3 x) (h3 y) (Real.exp_pos _).le ((Real.exp_pos _).le.trans h1)
  · rw [two_mul, Real.exp_add, sq]
    exact mul_le_mul h1 h1 (Real.exp_pos _).le ((Real.exp_pos _).le.trans h1)

/-- The norms of a low test, §8.4 [ss:proxy:4]. -/
private lemma formGap_test {N m : ℕ} [NeZero N] (hm : 2 * m < N) (b : ℤ × ℤ → ℂ) :
    gridMass (lowTest N m b) ≤ lowNorm m b ^ 2 ∧ sobSq (3 / 4) (lowTest N m b) ≤ lowNorm m b ^ 2 ∧
      gridEnergy (lowTest N m b) ≤ 49 * lowNorm m b ^ 2 := by
  have hf : ∀ k : Site N, 0 ≤ freqSq k := fun k => add_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [← (lowTest_spec hm b).2.2]
  refine ⟨?_, ?_, ?_⟩
  · rw [← gridHat_parseval, sobSq]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Real.rpow_one]
    exact le_mul_of_one_le_left (sq_nonneg _) (by linarith [hf k])
  · unfold sobSq
    refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [hf k]) (by norm_num)
  · rw [← gridSymbol_energy, sobSq, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Real.rpow_one, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ((gridSymbol_bounds k).2.trans ?_) (sq_nonneg _)
    have hπ : 4 * Real.pi ^ 2 ≤ 49 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
    nlinarith [hf k]

/-- `‖v̄ w‖₁` for two low tests, §8.4 [ss:proxy:4]. -/
private lemma formGap_mass_mul {N m : ℕ} [NeZero N] (hm : 2 * m < N) (b b' : ℤ × ℤ → ℂ) :
    ((N : ℝ) ^ 2)⁻¹ * ∑ x, ‖lowTest N m b x‖ * ‖lowTest N m b' x‖ ≤ lowNorm m b * lowNorm m b' := by
  rw [Finset.mul_sum]
  refine formGap_cauchy (w := fun _ => ((N : ℝ) ^ 2)⁻¹) (fun _ => by positivity)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) ?_ ?_
  · rw [← Finset.mul_sum]
    exact (formGap_test hm b).1
  · rw [← Finset.mul_sum]
    exact (formGap_test hm b').1

/-- The form (8.3) [disp:proxy:3] on low tests of one mesh, without the Taylor term and with the
low part of `Z`: the Taylor term costs `N^{-1/4}`, the high part of `Z` costs `m^{-1/8}` by
(8.10) [disp:proxy:10]. -/
private lemma formGap_mesh : ∃ C : ℝ, 0 < C ∧ ∀ (N m : ℕ) [NeZero N] (h : ℝ), 0 < h → 1 ≤ m →
    2 * m < N → ∀ (u : ℝ) (V : Site N → ℝ) (b b' : ℤ × ℤ → ℂ),
      ‖meshForm h u V (lowTest N m b) (lowTest N m b') -
          ((((((N * h) ^ 2)⁻¹ : ℝ) : ℂ) *
              gaugeEnergy (massField (N * h) V) (lowTest N m b) (lowTest N m b')) +
            ((N : ℝ) ^ 2)⁻¹ • ∑ x, (((meshOffset N h - u - massField (N * h) V x : ℝ) : ℂ) -
                lowPass m (fun y => ((meshZ (N * h) V y : ℝ) : ℂ)) x) *
              (((Real.exp (2 * massField (N * h) V x) : ℝ) : ℂ) *
                (star (lowTest N m b x) * lowTest N m b' x)))‖ ≤
        (((N * h) ^ 2)⁻¹ * meshP (N * h) V ^ 7 * (N : ℝ) ^ (-(1 / 4) : ℝ) +
          C * (m : ℝ) ^ (-(1 / 8) : ℝ) * meshP (N * h) V ^ 4) *
            (lowNorm m b * lowNorm m b') := by
  obtain ⟨C₀, hC₀, hmul⟩ := sobSq_mul_le
  refine ⟨3 * Real.sqrt C₀, by positivity, ?_⟩
  intro N m _ h hh hm hmN u V b b'
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨hP1, -, hPH, -⟩ := formGap_P (N * h) V
  obtain ⟨-, -, hE⟩ := formGap_exp (N * h) V
  have hEx : ∀ x, Real.exp (2 * massField (N * h) V x) ≤ meshP (N * h) V ^ 2 := fun x => by
    rw [two_mul]
    exact (formGap_exp (N * h) V).2.1 x x
  have hT := formGap_test hmN b
  have hT' := formGap_test hmN b'
  have hF1 := formGap_mass_mul hmN b b'
  have hcut := (meshZ_cut_le hm (N * h) V).2
  have hH0 : 0 ≤ holderSemi (3 / 4) (massField (N * h) V) :=
    (holderNorm_bounds (by norm_num) (massField (N * h) V) 0 0).2.2.1
  have hexpH := holderNorm_exp_le_sup (massField (N * h) V)
  have hrem := gridRem_le_sup (massField (N * h) V)
  have hv0 : 0 ≤ lowNorm m b := Real.sqrt_nonneg _
  have hw0 : 0 ≤ lowNorm m b' := Real.sqrt_nonneg _
  rw [meshForm_eq hh]
  set r := (N : ℝ) * h
  have hr : 0 < r := by positivity
  set Y := massField r V
  set P := meshP r V
  set v := lowTest N m b
  set w := lowTest N m b'
  set Z : Site N → ℂ := fun y => ((meshZ r V y : ℝ) : ℂ) with hZ
  set F : Site N → ℂ := fun x => ((Real.exp (2 * Y x) : ℝ) : ℂ) * (star (v x) * w x) with hF
  have hP0 : 0 < P := by linarith
  have e : (((r ^ 2)⁻¹ : ℝ) : ℂ) * gaugeEnergy Y v w +
        ((N : ℂ) ^ 2)⁻¹ * (∑ x, ((Real.exp (2 * Y x) *
          (meshOffset N h - u - Y x - meshZ r V x - meshRem r V x) : ℝ) : ℂ) *
            (star (v x) * w x)) -
      ((((r ^ 2)⁻¹ : ℝ) : ℂ) * gaugeEnergy Y v w +
        ((N : ℝ) ^ 2)⁻¹ • ∑ x, (((meshOffset N h - u - Y x : ℝ) : ℂ) - lowPass m Z x) * F x) =
      -(((N : ℂ) ^ 2)⁻¹ * ∑ x, ((meshRem r V x : ℝ) : ℂ) * F x) -
        ((N : ℂ) ^ 2)⁻¹ * ∑ x, (Z x - lowPass m Z x) * F x := by
    rw [Complex.real_smul]
    push_cast
    rw [add_sub_add_left_eq_sub, ← mul_sub, ← mul_neg, ← mul_sub, ← Finset.sum_sub_distrib,
      ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hF, hZ]
    push_cast
    ring
  rw [e]
  have hNc : ‖((N : ℂ) ^ 2)⁻¹‖ = ((N : ℝ) ^ 2)⁻¹ := by
    rw [norm_inv, norm_pow, Complex.norm_natCast]
  have hFx : ∀ x, ‖F x‖ ≤ P ^ 2 * (‖v x‖ * ‖w x‖) := fun x => by
    rw [hF]
    simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (hEx x) (by positivity)
  have hremx : ∀ x, |meshRem r V x| ≤ (r ^ 2)⁻¹ * (P ^ 5 * (N : ℝ) ^ (-(1 / 4) : ℝ)) := fun x => by
    rw [meshRem, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (r ^ 2)⁻¹)]
    refine mul_le_mul_of_nonneg_left ((hrem x).trans ?_) (by positivity)
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc Real.exp (2 * gridSup Y) * holderSemi (3 / 4) Y ^ 3 ≤ P ^ 2 * P ^ 3 := by gcongr
      _ = P ^ 5 := by ring
  have part1 : ‖((N : ℂ) ^ 2)⁻¹ * ∑ x, ((meshRem r V x : ℝ) : ℂ) * F x‖ ≤
      (r ^ 2)⁻¹ * P ^ 7 * (N : ℝ) ^ (-(1 / 4) : ℝ) * (lowNorm m b * lowNorm m b') := by
    have h1 : ‖∑ x, ((meshRem r V x : ℝ) : ℂ) * F x‖ ≤
        ∑ x, (r ^ 2)⁻¹ * (P ^ 5 * (N : ℝ) ^ (-(1 / 4) : ℝ)) * (P ^ 2 * (‖v x‖ * ‖w x‖)) := by
      refine norm_sum_le_of_le _ fun x _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hremx x) (hFx x) (norm_nonneg _) (by positivity)
    rw [← Finset.mul_sum, ← Finset.mul_sum] at h1
    rw [norm_mul, hNc]
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
    calc ((N : ℝ) ^ 2)⁻¹ * ((r ^ 2)⁻¹ * (P ^ 5 * (N : ℝ) ^ (-(1 / 4) : ℝ)) *
          (P ^ 2 * ∑ x, ‖v x‖ * ‖w x‖)) =
        (r ^ 2)⁻¹ * P ^ 7 * (N : ℝ) ^ (-(1 / 4) : ℝ) *
          (((N : ℝ) ^ 2)⁻¹ * ∑ x, ‖v x‖ * ‖w x‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hF1 (by positivity)
  have part2 : ‖((N : ℂ) ^ 2)⁻¹ * ∑ x, (Z x - lowPass m Z x) * F x‖ ≤
      3 * Real.sqrt C₀ * (m : ℝ) ^ (-(1 / 8) : ℝ) * P ^ 4 * (lowNorm m b * lowNorm m b') := by
    have h1 := sobSq_duality (1 / 4) (fun x => Z x - lowPass m Z x)
      (fun x => ((Real.exp (2 * Y x) : ℝ) : ℂ) * star (w x) * v x)
    have h2 : ‖((N : ℂ) ^ 2)⁻¹ * ∑ x, star (Z x - lowPass m Z x) *
        (((Real.exp (2 * Y x) : ℝ) : ℂ) * star (w x) * v x)‖ =
        ‖((N : ℂ) ^ 2)⁻¹ * ∑ x, (Z x - lowPass m Z x) * F x‖ := by
      rw [← norm_star, star_mul', star_sum, norm_mul, norm_mul, norm_star]
      congr 2
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hF]
      have h0 : star ((Real.exp (2 * Y x) : ℝ) : ℂ) = ((Real.exp (2 * Y x) : ℝ) : ℂ) :=
        Complex.conj_ofReal _
      simp only [star_mul', star_star, h0]
      ring
    rw [h2] at h1
    refine h1.trans ?_
    have h3 : holderNorm (3 / 4) (fun x => ((Real.exp (2 * Y x) : ℝ) : ℂ)) ≤ 3 * P ^ 3 := by
      refine hexpH.trans ?_
      calc Real.exp (2 * gridSup Y) * (1 + 2 * holderSemi (3 / 4) Y) ≤ P ^ 2 * (P + 2 * P) := by
            gcongr
        _ = 3 * P ^ 3 := by ring
    have h30 : 0 ≤ holderNorm (3 / 4) (fun x => ((Real.exp (2 * Y x) : ℝ) : ℂ)) :=
      (norm_nonneg _).trans (holderNorm_bounds (by norm_num)
        (fun x => ((Real.exp (2 * Y x) : ℝ) : ℂ)) 0 0).1
    have hs0 : ∀ f : Site N → ℂ, 0 ≤ sobSq (3 / 4) f := fun f => by
      unfold sobSq freqSq
      positivity
    have h4 : Real.sqrt (sobSq (1 / 4) fun x => ((Real.exp (2 * Y x) : ℝ) : ℂ) * star (w x) * v x) ≤
        Real.sqrt C₀ * (3 * P ^ 3) * (lowNorm m b * lowNorm m b') := by
      rw [Real.sqrt_le_left (by positivity)]
      refine (hmul N _ w v).trans ?_
      calc C₀ * holderNorm (3 / 4) (fun x => ((Real.exp (2 * Y x) : ℝ) : ℂ)) ^ 2 *
            sobSq (3 / 4) w * sobSq (3 / 4) v
          ≤ C₀ * (3 * P ^ 3) ^ 2 * lowNorm m b' ^ 2 * lowNorm m b ^ 2 := by
            gcongr
            · exact hs0 v
            · exact hs0 w
            · exact hT'.2.1
            · exact hT.2.1
        _ = Real.sqrt C₀ ^ 2 * (3 * P ^ 3) ^ 2 * lowNorm m b' ^ 2 * lowNorm m b ^ 2 := by
            rw [Real.sq_sqrt hC₀.le]
        _ = _ := by ring
    refine (mul_le_mul hcut h4 (Real.sqrt_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg, add_mul]
  exact add_le_add part1 part2

/-! ### Rates and gaps on two meshes -/

/-- The rates of §8.4 [ss:proxy:4] for the cutoff `m = ⌊n^{1/16}⌋`: all are at most
`m^{-3/4}`, and `m^{1/8} m^{-3/4} ≤ m^{-1/8}`. -/
private lemma formGap_rates {n : ℕ} (hn : 5 ≤ n) :
    (1 : ℝ) ≤ meshCut n ∧ (0 : ℝ) < n ∧
      (meshCut n : ℝ) ^ (-(3 / 4) : ℝ) ≤ (meshCut n : ℝ) ^ (-(1 / 8) : ℝ) ∧
      (meshCut n : ℝ) ^ (1 / 8 : ℝ) * (meshCut n : ℝ) ^ (-(3 / 4) : ℝ) ≤
        (meshCut n : ℝ) ^ (-(1 / 8) : ℝ) ∧
      (meshCut n : ℝ) ^ 3 / n ≤ (meshCut n : ℝ) ^ (-(3 / 4) : ℝ) ∧
      (meshCut n : ℝ) ^ 4 / n ≤ (meshCut n : ℝ) ^ (-(3 / 4) : ℝ) ∧
      1 / (n : ℝ) ≤ (meshCut n : ℝ) ^ (-(3 / 4) : ℝ) ∧
      (n : ℝ) ^ (-(1 / 4) : ℝ) ≤ (meshCut n : ℝ) ^ (-(3 / 4) : ℝ) ∧
      (n : ℝ) ^ (-(3 / 4) : ℝ) ≤ (meshCut n : ℝ) ^ (-(3 / 4) : ℝ) ∧
      gapRate n ≤ 2 * (meshCut n : ℝ) ^ (-(3 / 4) : ℝ) := by
  obtain ⟨h1, -, h2, -⟩ := meshCut_spec hn
  have hM1 : (1 : ℝ) ≤ meshCut n := by exact_mod_cast h1
  have hM : (meshCut n : ℝ) ^ 16 ≤ n := by exact_mod_cast h2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hG : gapRate n = (meshCut n : ℝ) ^ 2 * (n : ℝ) ^ (-(1 / 4) : ℝ) +
      (meshCut n : ℝ) ^ 3 / n := rfl
  rw [hG]
  set M : ℝ := (meshCut n : ℝ)
  have hM0 : 0 < M := by linarith
  have hinv : M⁻¹ ≤ M ^ (-(3 / 4) : ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
  have hpow : ∀ j : ℕ, j ≤ 4 → M ^ j / n ≤ M⁻¹ := by
    intro j hj
    rw [div_le_iff₀ hn0, ← div_eq_inv_mul, le_div_iff₀ hM0, ← pow_succ]
    exact (pow_le_pow_right₀ hM1 (by omega)).trans hM
  have h14 : (n : ℝ) ^ (-(1 / 4) : ℝ) ≤ (M ^ 4)⁻¹ := by
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) hM (by norm_num)).trans
      (le_of_eq ?_)
    rw [← Real.rpow_natCast_mul hM0.le, ← Real.rpow_natCast M 4, ← Real.rpow_neg hM0.le]
    norm_num
  have h41 : (M ^ 4)⁻¹ ≤ M⁻¹ := inv_anti₀ hM0 (le_self_pow₀ hM1 (by norm_num))
  refine ⟨hM1, hn0, Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num), ?_,
    (hpow 3 (by norm_num)).trans hinv, (hpow 4 le_rfl).trans hinv, ?_, (h14.trans h41).trans hinv,
    ?_, ?_⟩
  · rw [← Real.rpow_add hM0]
    exact Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
  · simpa using (hpow 0 (by norm_num)).trans hinv
  · exact ((Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)).trans (h14.trans h41)).trans hinv
  · have h2 : M ^ 2 * (n : ℝ) ^ (-(1 / 4) : ℝ) ≤ M⁻¹ := by
      refine (mul_le_mul_of_nonneg_left h14 (by positivity)).trans ?_
      have e : M ^ 2 * (M ^ 4)⁻¹ = (M ^ 2)⁻¹ := by
        field_simp
      rw [e]
      exact inv_anti₀ hM0 (le_self_pow₀ hM1 (by norm_num))
    linarith [hpow 3 (by norm_num)]

/-- The exponential on a set where it is at most `K`, §8.4 [ss:proxy:4]. -/
private lemma formGap_exp_gap {s t K : ℝ} (hs : Real.exp s ≤ K) (ht : Real.exp t ≤ K) :
    |Real.exp s - Real.exp t| ≤ K * |s - t| := by
  have key : ∀ a b : ℝ, Real.exp a ≤ K → b ≤ a → Real.exp a - Real.exp b ≤ K * (a - b) := by
    intro a b ha hab
    have h1 := Real.add_one_le_exp (b - a)
    have h2 : Real.exp b = Real.exp a * Real.exp (b - a) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos a).le
    have h4 := mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hab)
    rw [h2]
    nlinarith
  rcases le_total t s with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact key s t hs h
  · rw [abs_sub_comm, abs_sub_comm s,
      abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact key t s ht h

/-- One lattice step changes `Y` by at most its Hölder seminorm times `N^{-3/4}`,
§8.4 [ss:proxy:4]. -/
private lemma formGap_translate {N : ℕ} [NeZero N] (Y : Site N → ℝ) (x : Site N) {e : ℤ × ℤ}
    (he : e = (1, 0) ∨ e = (0, 1)) :
    |Y (x + lowSite N e) - Y x| ≤ holderSemi (3 / 4) Y * (N : ℝ) ^ (-(3 / 4) : ℝ) := by
  have h := (holderNorm_bounds (α := 3 / 4) (by norm_num) Y (x + lowSite N e) x).2.1
  have h0 := (holderNorm_bounds (α := 3 / 4) (by norm_num) Y x x).2.2.1
  have h1 : (1 : ZMod N).val ≤ 1 := by
    rw [ZMod.val_one_eq_one_mod]
    exact Nat.mod_le _ _
  have hd : torusDist (x + lowSite N e) x ≤ 1 := by
    rcases he with rfl | rfl <;>
      simp only [lowSite, Int.cast_one, Int.cast_zero, torusDist, cyclicDist, Prod.fst_add,
        Prod.snd_add, add_zero, add_sub_cancel_left, sub_add_cancel_left, sub_self, ZMod.val_zero,
        min_self] <;>
      omega
  have hd' : gridDist (x + lowSite N e) x ≤ (N : ℝ)⁻¹ := by
    rw [gridDist, div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hd)
  have hd0 : 0 ≤ gridDist (x + lowSite N e) x := by
    unfold gridDist
    positivity
  rw [Real.norm_eq_abs] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ h0)
  rw [Real.rpow_neg (Nat.cast_nonneg N), ← Real.inv_rpow (Nat.cast_nonneg N)]
  exact Real.rpow_le_rpow hd0 hd' (by norm_num)

/-- The scaled sides of two meshes, (8.1) [disp:proxy:1]: the factor `r^{-2}` of (8.3)
[disp:proxy:3] and the bound of the offset. -/
private lemma formGap_side {A R h h' : ℝ} {N N' : ℕ} [NeZero N] [NeZero N'] (hA : 1 ≤ A)
    (hM : IsMeshPair A R h h' N N') :
    ((N * h) ^ 2)⁻¹ ≤ A ^ 2 ∧ ((N' * h') ^ 2)⁻¹ ≤ A ^ 2 ∧
      |((N * h) ^ 2)⁻¹ - ((N' * h') ^ 2)⁻¹| ≤ A ^ 7 * (1 / (min N N' : ℕ)) ∧
      1 + |Real.log (N' * h')| + (N' * h') ^ 2 ≤ 4 * (A ^ 2 * R ^ 2) := by
  have hside := meshPair_side_le hM
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hN' : (0 : ℝ) < N' := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N'))
  have hn : (0 : ℝ) < (min N N' : ℕ) := by
    rw [Nat.cast_min]
    exact lt_min hN hN'
  have hR := hM.fst.two_le
  have hr : 0 < N * h := mul_pos hN hM.fst.pos
  have hr' : 0 < N' * h' := mul_pos hN' hM.snd.pos
  have a1 := hM.fst.le_side
  have a2 := hM.fst.side_le
  have b1 := hM.snd.le_side
  have b2 := hM.snd.side_le
  set r := (N : ℝ) * h
  set r' := (N' : ℝ) * h'
  set n : ℝ := ((min N N' : ℕ) : ℝ)
  have hA0 : 0 < A := by linarith
  have hR0 : 0 < R := by linarith
  have key : ∀ t : ℝ, 0 < t → R ≤ A * t → (t ^ 2)⁻¹ ≤ A ^ 2 / R ^ 2 := by
    intro t ht h1
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_pow]
    exact pow_le_pow_left₀ hR0.le h1 2
  have hle : A ^ 2 / R ^ 2 ≤ A ^ 2 := div_le_self (by positivity) (by nlinarith)
  refine ⟨(key r hr a1).trans hle, (key r' hr' b1).trans hle, ?_, ?_⟩
  · have e : (r ^ 2)⁻¹ - (r' ^ 2)⁻¹ = -(r - r') * (r + r') * ((r ^ 2)⁻¹ * (r' ^ 2)⁻¹) := by
      field_simp
      ring
    rw [e, abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < r + r'),
      abs_of_pos (by positivity : 0 < (r ^ 2)⁻¹ * (r' ^ 2)⁻¹)]
    calc |r - r'| * (r + r') * ((r ^ 2)⁻¹ * (r' ^ 2)⁻¹)
        ≤ A ^ 2 * R ^ 2 / n * (A * R + A * R) * (A ^ 2 / R ^ 2 * (A ^ 2 / R ^ 2)) := by
          gcongr
          · exact key r hr a1
          · exact key r' hr' b1
      _ = A ^ 7 * (1 / n) * (2 / R) := by
          field_simp
          ring
      _ ≤ A ^ 7 * (1 / n) * 1 := by
          gcongr
          exact (div_le_one hR0).2 hR
      _ = A ^ 7 * (1 / n) := mul_one _
  · have h1 := Real.log_le_sub_one_of_pos hr'
    have h2 := Real.log_le_sub_one_of_pos (inv_pos.mpr hr')
    rw [Real.log_inv] at h2
    have h3 : r'⁻¹ ≤ A := by
      rw [inv_le_comm₀ hr' hA0, inv_eq_one_div, div_le_iff₀ hA0]
      linarith
    have h4 : |Real.log r'| ≤ A * R + A := by
      rw [abs_le]
      constructor <;> linarith [inv_pos.mpr hr']
    have h5 : 1 ≤ A * R := by nlinarith
    have h6 : A * R ≤ (A * R) ^ 2 := le_self_pow₀ h5 (by norm_num)
    have h7 : A ≤ A * R := by nlinarith
    have h8 : r' ^ 2 ≤ (A * R) ^ 2 := pow_le_pow_left₀ hr'.le b2 2
    rw [← mul_pow]
    linarith

/-- The fields of two meshes on one piece, (8.8) [disp:proxy:8]: the values of `Y`, the sums over
one step, and the low part of `Z`. -/
private lemma formGap_fields {ι : Type*} [Fintype ι] {N N' : ℕ} [NeZero N] [NeZero N']
    (hn : 5 ≤ min N N') (S : ι → Set (ℝ × ℝ)) (c : ι → Site N) (c' : ι → Site N') (h h' : ℝ)
    (g : ι → ℝ) {i : ι} (hi : (S i).Nonempty) :
    |massField (N * h) (meshField S c g) (c i) - massField (N' * h') (meshField S c' g) (c' i)| ≤
        meshPairP S c c' h h' g * (meshCut (min N N') : ℝ) ^ (-(3 / 4) : ℝ) ∧
      (∀ e : ℤ × ℤ, e = (1, 0) ∨ e = (0, 1) →
        |massField (N * h) (meshField S c g) (c i) +
              massField (N * h) (meshField S c g) (c i + lowSite N e) -
            (massField (N' * h') (meshField S c' g) (c' i) +
              massField (N' * h') (meshField S c' g) (c' i + lowSite N' e))| ≤
          3 * (meshPairP S c c' h h' g * (meshCut (min N N') : ℝ) ^ (-(3 / 4) : ℝ))) ∧
      ‖lowPass (meshCut (min N N')) (fun x => ((meshZ (N * h) (meshField S c g) x : ℝ) : ℂ)) (c i) -
          lowPass (meshCut (min N N')) (fun x => ((meshZ (N' * h') (meshField S c' g) x : ℝ) : ℂ))
            (c' i)‖ ≤
        2 * (meshPairP S c c' h h' g * (meshCut (min N N') : ℝ) ^ (-(3 / 4) : ℝ)) := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := meshPairP_spec S c c' h h' g
  obtain ⟨-, hn0, -, -, -, -, -, -, r34, rG⟩ := formGap_rates hn
  have g1 := (formGap_le_stepGap S c c' (massField (N * h) (meshField S c g))
    (massField (N' * h') (meshField S c' g)) hi).trans p4
  have g2 := (formGap_le_stepGap S c c'
    (lowPass (meshCut (min N N')) fun x => ((meshZ (N * h) (meshField S c g) x : ℝ) : ℂ))
    (lowPass (meshCut (min N N')) fun x => ((meshZ (N' * h') (meshField S c' g) x : ℝ) : ℂ))
    hi).trans p5
  rw [Real.norm_eq_abs] at g1
  have q1 := (formGap_P (N * h) (meshField S c g)).2.2.1
  have q2 := (formGap_P (N' * h') (meshField S c' g)).2.2.1
  have hP : 0 ≤ meshPairP S c c' h h' g := by linarith
  refine ⟨g1, fun e he => ?_, g2.trans ((mul_le_mul_of_nonneg_left rG hP).trans
    (le_of_eq (by ring)))⟩
  have t1 := formGap_translate (massField (N * h) (meshField S c g)) (c i) he
  have t2 := formGap_translate (massField (N' * h') (meshField S c' g)) (c' i) he
  have hN34 : ∀ M : ℕ, min N N' ≤ M →
      (M : ℝ) ^ (-(3 / 4) : ℝ) ≤ (meshCut (min N N') : ℝ) ^ (-(3 / 4) : ℝ) := fun M hM =>
    (Real.rpow_le_rpow_of_nonpos hn0 (by exact_mod_cast hM) (by norm_num)).trans r34
  have hρ : 0 ≤ (meshCut (min N N') : ℝ) ^ (-(3 / 4) : ℝ) := by positivity
  have t1' := t1.trans (mul_le_mul q1 (hN34 N (min_le_left _ _)) (by positivity) (by linarith))
  have t2' := t2.trans (mul_le_mul q2 (hN34 N' (min_le_right _ _)) (by positivity) (by linarith))
  have t3 := mul_le_mul_of_nonneg_right p3 hρ
  rw [add_mul] at t3
  rw [abs_le] at g1 t1' t2' ⊢
  constructor <;> linarith [g1.1, g1.2, t1'.1, t1'.2, t2'.1, t2'.2]

/-- `‖v w‖₂ ≤ C ‖v‖_{H¹} ‖w‖_{H¹}` for two low tests, after (8.10) [disp:proxy:10]. -/
private lemma formGap_four : ∃ C : ℝ, 0 < C ∧ ∀ (N m : ℕ) [NeZero N], 2 * m < N →
    ∀ b b' : ℤ × ℤ → ℂ, ((N : ℝ) ^ 2)⁻¹ * ∑ x, (‖lowTest N m b x‖ * ‖lowTest N m b' x‖) ^ 2 ≤
      (C * (lowNorm m b * lowNorm m b')) ^ 2 := by
  obtain ⟨C, hC, h4⟩ := gridFour_le
  refine ⟨Real.sqrt C, by positivity, fun N m _ hm b b' => ?_⟩
  have key : ∀ b : ℤ × ℤ → ℂ, ∑ x, ((N : ℝ) ^ 2)⁻¹ * (‖lowTest N m b x‖ ^ 2) ^ 2 ≤
      (Real.sqrt C * lowNorm m b ^ 2) ^ 2 := by
    intro b
    have h0 : 0 ≤ sobSq (3 / 4) (lowTest N m b) := by
      unfold sobSq freqSq
      positivity
    have h1 := h4 N (lowTest N m b)
    have h2 := pow_le_pow_left₀ h0 (formGap_test hm b).2.1 2
    rw [← Finset.mul_sum, mul_pow, Real.sq_sqrt hC.le]
    simp only [← pow_mul]
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 hC.le).trans (le_of_eq (by ring)))
  have h := formGap_cauchy (w := fun _ : Site N => ((N : ℝ) ^ 2)⁻¹) (fun _ => by positivity)
    (by positivity) (by positivity) (key b) (key b')
  rw [Finset.mul_sum]
  simp only [mul_pow]
  refine h.trans (le_of_eq (by ring))

/-! ### The two parts of the form on two meshes -/

/-- The kinetic part of (8.3) [disp:proxy:3] as a sum over sites in the two forward directions. -/
private lemma formGap_energy {N : ℕ} [NeZero N] (a : ℝ) (Y : Site N → ℝ) (v w : Site N → ℂ) :
    (a : ℂ) * gaugeEnergy Y v w =
      ((N : ℝ) ^ 2)⁻¹ • (∑ x, ((a * Real.exp (Y x + Y (x + lowSite N (1, 0))) : ℝ) : ℂ) *
          (star (N * (v (x + lowSite N (1, 0)) - v x)) *
            (N * (w (x + lowSite N (1, 0)) - w x)))) +
        ((N : ℝ) ^ 2)⁻¹ • ∑ x, ((a * Real.exp (Y x + Y (x + lowSite N (0, 1))) : ℝ) : ℂ) *
          (star (N * (v (x + lowSite N (0, 1)) - v x)) *
            (N * (w (x + lowSite N (0, 1)) - w x))) := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have e1 : lowSite N (1, 0) = (1, 0) := by simp [lowSite]
  have e2 : lowSite N (0, 1) = (0, 1) := by simp [lowSite]
  have hs : star (N : ℂ) = N := Complex.conj_natCast N
  rw [e1, e2, gaugeEnergy, Finset.sum_add_distrib, mul_add, Finset.mul_sum, Finset.mul_sum,
    Finset.smul_sum, Finset.smul_sum]
  congr 1 <;>
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.real_smul, star_mul', hs]
    push_cast
    field_simp

/-- The forward gradients of a low test in `L²`, §8.4 [ss:proxy:4]. -/
private lemma formGap_grad {N m : ℕ} [NeZero N] (hm : 2 * m < N) (b : ℤ × ℤ → ℂ) {e : ℤ × ℤ}
    (he : e = (1, 0) ∨ e = (0, 1)) :
    ((N : ℝ) ^ 2)⁻¹ * ∑ x, ‖(N : ℂ) * (lowTest N m b (x + lowSite N e) - lowTest N m b x)‖ ^ 2 ≤
      (7 * lowNorm m b) ^ 2 := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have h := (formGap_test hm b).2.2
  have h1 : ((N : ℝ) ^ 2)⁻¹ *
      ∑ x, ‖(N : ℂ) * (lowTest N m b (x + lowSite N e) - lowTest N m b x)‖ ^ 2 =
      ∑ x, ‖lowTest N m b (x + lowSite N e) - lowTest N m b x‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [norm_mul, Complex.norm_natCast]
    field_simp
  rw [h1]
  refine le_trans ?_ (h.trans (le_of_eq (by ring)))
  unfold gridEnergy
  refine Finset.sum_le_sum fun x _ => ?_
  have e1 : lowSite N (1, 0) = (1, 0) := by simp [lowSite]
  have e2 : lowSite N (0, 1) = (0, 1) := by simp [lowSite]
  rcases he with rfl | rfl
  · rw [e1]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · rw [e2]
    exact le_add_of_nonneg_left (sq_nonneg _)

/-- The kinetic parts of the forms of two meshes in one direction, §8.4 [ss:proxy:4]. -/
private lemma formGap_kin_mesh : ∃ C : ℝ, 0 < C ∧ ∀ (A R h h' : ℝ) (N N' : ℕ) [NeZero N]
    [NeZero N'], 1 ≤ A → IsMeshPair A R h h' N N' → 5 ≤ min N N' →
    ∀ {ι : Type} [Fintype ι] (S : ι → Set (ℝ × ℝ)) (c : ι → Site N) (c' : ι → Site N'),
    IsPieces S → IsRefined N S c → IsRefined N' S c' →
    ∀ (g : ι → ℝ) (b b' : ℤ × ℤ → ℂ) (e : ℤ × ℤ), e = (1, 0) ∨ e = (0, 1) →
      ‖((N : ℝ) ^ 2)⁻¹ • (∑ x, ((((N * h) ^ 2)⁻¹ *
              Real.exp (massField (N * h) (meshField S c g) x +
                massField (N * h) (meshField S c g) (x + lowSite N e)) : ℝ) : ℂ) *
            (star (N * (lowTest N (meshCut (min N N')) b (x + lowSite N e) -
                lowTest N (meshCut (min N N')) b x)) *
              (N * (lowTest N (meshCut (min N N')) b' (x + lowSite N e) -
                lowTest N (meshCut (min N N')) b' x)))) -
          ((N' : ℝ) ^ 2)⁻¹ • ∑ x, ((((N' * h') ^ 2)⁻¹ *
              Real.exp (massField (N' * h') (meshField S c' g) x +
                massField (N' * h') (meshField S c' g) (x + lowSite N' e)) : ℝ) : ℂ) *
            (star (N' * (lowTest N' (meshCut (min N N')) b (x + lowSite N' e) -
                lowTest N' (meshCut (min N N')) b x)) *
              (N' * (lowTest N' (meshCut (min N N')) b' (x + lowSite N' e) -
                lowTest N' (meshCut (min N N')) b' x)))‖ ≤
        C * A ^ 7 * meshPairP S c c' h h' g ^ 3 * (meshCut (min N N') : ℝ) ^ (-(3 / 4) : ℝ) *
          (lowNorm (meshCut (min N N')) b * lowNorm (meshCut (min N N')) b') := by
  obtain ⟨C₁, hC₁, hgap⟩ := lowTest_gap_le
  refine ⟨196 + 14 * C₁, by positivity, ?_⟩
  intro A R h h' N N' _ _ hA hM hn ι _ S c c' hS hc hc' g b b' e he
  obtain ⟨m1, m2, -, -⟩ := meshCut_spec hn
  have mN : 2 * meshCut (min N N') < N := m2.trans_le (min_le_left _ _)
  have mN' : 2 * meshCut (min N N') < N' := m2.trans_le (min_le_right _ _)
  obtain ⟨-, -, -, -, -, r4, r1, -, -, -⟩ := formGap_rates hn
  obtain ⟨p1, p2, p3, -, -⟩ := meshPairP_spec S c c' h h' g
  obtain ⟨s1, s2, s3, -⟩ := formGap_side hA hM
  have hf := fun i (hi : (S i).Nonempty) => (formGap_fields hn S c c' h h' g hi).2.1 e he
  have hE := (formGap_exp (N * h) (meshField S c g)).2.1
  have hE' := (formGap_exp (N' * h') (meshField S c' g)).2.1
  have hst : IsStep e := he.elim Or.inl fun h => Or.inr (Or.inr (Or.inl h))
  have hg := fun b i (hi : (S i).Nonempty) => (hgap N N' _ m1 m2 S c c' hc hc' b i hi).2 e hst
  have hP : meshP (N * h) (meshField S c g) ≤ meshPairP S c c' h h' g := by linarith
  have hP' : meshP (N' * h') (meshField S c' g) ≤ meshPairP S c c' h h' g := by linarith
  have hP1 : 1 ≤ meshPairP S c c' h h' g := p1.trans hP
  have hE2 := fun x y => (hE x y).trans (pow_le_pow_left₀ (by linarith) hP 2)
  have hE2' := fun x y => (hE' x y).trans (pow_le_pow_left₀ (by linarith) hP' 2)
  have hv0 : 0 ≤ lowNorm (meshCut (min N N')) b := Real.sqrt_nonneg _
  have hw0 : 0 ≤ lowNorm (meshCut (min N N')) b' := Real.sqrt_nonneg _
  have hw := fun i => (show 0 ≤ pieceArea S i from ENNReal.toReal_nonneg)
  have hw1 := (formGap_total hS hc).le
  have gv := formGap_grad mN b he
  have gv' := formGap_grad mN' b he
  have gw := formGap_grad mN b' he
  rw [← smul_eq_mul, formGap_pieces hS hc] at gv gw
  rw [← smul_eq_mul, formGap_pieces hS hc'] at gv'
  simp only [smul_eq_mul] at gv gv' gw
  rw [formGap_pieces hS hc, formGap_pieces hS hc']
  have hρ : 0 ≤ (meshCut (min N N') : ℝ) ^ (-(3 / 4) : ℝ) := by positivity
  set P := meshPairP S c c' h h' g
  set ρ := (meshCut (min N N') : ℝ) ^ (-(3 / 4) : ℝ)
  set V := lowNorm (meshCut (min N N')) b
  set W := lowNorm (meshCut (min N N')) b'
  have hA0 : 0 < A := by linarith
  have hP0 : 0 < P := by linarith
  have hδ : ∀ t : ℝ, 0 ≤ t →
      C₁ * (meshCut (min N N') : ℝ) ^ 4 / (min N N' : ℕ) * t ≤ C₁ * ρ * t := fun t ht => by
    rw [mul_div_assoc]
    gcongr
  have hA7 : A ^ 2 ≤ A ^ 7 := pow_le_pow_right₀ hA (by norm_num)
  have hP23 : P ^ 2 ≤ P ^ 3 := pow_le_pow_right₀ hP1 (by norm_num)
  have hkin := formGap_kin hw hw1 (η := 4 * A ^ 7 * P ^ 3 * ρ) (a := A ^ 2 * P ^ 2)
    (δ := C₁ * ρ * V) (δ' := C₁ * ρ * W) (B := 7 * V) (B' := 7 * W)
    (A := fun i => ((N * h) ^ 2)⁻¹ * Real.exp (massField (N * h) (meshField S c g) (c i) +
      massField (N * h) (meshField S c g) (c i + lowSite N e)))
    (A' := fun i => ((N' * h') ^ 2)⁻¹ * Real.exp (massField (N' * h') (meshField S c' g) (c' i) +
      massField (N' * h') (meshField S c' g) (c' i + lowSite N' e)))
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) ?_ ?_ (fun i hi => (hg b i (formGap_nonempty hi)).trans (hδ V hv0))
    (fun i hi => (hg b' i (formGap_nonempty hi)).trans (hδ W hw0)) gv gv' gw
  · refine hkin.trans ?_
    calc 4 * A ^ 7 * P ^ 3 * ρ * (7 * V * (7 * W)) +
          A ^ 2 * P ^ 2 * (C₁ * ρ * V * (7 * W) + 7 * V * (C₁ * ρ * W))
        = (196 * A ^ 7 * P ^ 3 + 14 * C₁ * (A ^ 2 * P ^ 2)) * ρ * (V * W) := by ring
      _ ≤ (196 * A ^ 7 * P ^ 3 + 14 * C₁ * (A ^ 7 * P ^ 3)) * ρ * (V * W) := by gcongr
      _ = _ := by ring
  · intro i hi
    have f1 := formGap_exp_gap (hE2 (c i) (c i + lowSite N e)) (hE2' (c' i) (c' i + lowSite N' e))
    have f2 := hf i (formGap_nonempty hi)
    have f3 := hE2 (c i) (c i + lowSite N e)
    have f0 := Real.exp_pos (massField (N * h) (meshField S c g) (c i) +
      massField (N * h) (meshField S c g) (c i + lowSite N e))
    have a0 : 0 ≤ ((N' * h') ^ 2)⁻¹ := by positivity
    set E := Real.exp (massField (N * h) (meshField S c g) (c i) +
      massField (N * h) (meshField S c g) (c i + lowSite N e))
    set E' := Real.exp (massField (N' * h') (meshField S c' g) (c' i) +
      massField (N' * h') (meshField S c' g) (c' i + lowSite N' e))
    set a := ((N * h) ^ 2)⁻¹
    set a' := ((N' * h') ^ 2)⁻¹
    have f4 : |E - E'| ≤ P ^ 2 * (3 * (P * ρ)) := f1.trans (by gcongr)
    have e1 : a * E - a' * E' = (a - a') * E + a' * (E - E') := by ring
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos f0, abs_of_nonneg a0]
    calc |a - a'| * E + a' * |E - E'|
        ≤ A ^ 7 * ρ * P ^ 2 + A ^ 2 * (P ^ 2 * (3 * (P * ρ))) := by
          gcongr
          exact s3.trans (by gcongr)
      _ = (A ^ 7 * P ^ 2 + A ^ 2 * (3 * P ^ 3)) * ρ := by ring
      _ ≤ (A ^ 7 * P ^ 3 + A ^ 7 * (3 * P ^ 3)) * ρ := by gcongr
      _ = _ := by ring
  · intro i
    have a0 : 0 ≤ ((N' * h') ^ 2)⁻¹ := by positivity
    rw [abs_of_nonneg (mul_nonneg a0 (Real.exp_pos _).le)]
    exact mul_le_mul s2 (hE2' _ _) (Real.exp_pos _).le (by positivity)

/-- The potential parts of the forms of two meshes with the low part of `Z`, §8.4 [ss:proxy:4]. -/
private lemma formGap_pot_mesh {A : ℝ} (hA : 1 ≤ A) : ∃ C : ℝ, 0 < C ∧
    ∀ (R h h' : ℝ) (N N' : ℕ) [NeZero N] [NeZero N'], IsMeshPair A R h h' N N' → 5 ≤ min N N' →
    ∀ {ι : Type} [Fintype ι] (S : ι → Set (ℝ × ℝ)) (c : ι → Site N) (c' : ι → Site N'),
    IsPieces S → IsRefined N S c → IsRefined N' S c' →
    ∀ (u : ℝ) (g : ι → ℝ) (b b' : ℤ × ℤ → ℂ),
      ‖((N : ℝ) ^ 2)⁻¹ • (∑ x,
            (((meshOffset N h - u - massField (N * h) (meshField S c g) x : ℝ) : ℂ) -
                lowPass (meshCut (min N N'))
                  (fun y => ((meshZ (N * h) (meshField S c g) y : ℝ) : ℂ)) x) *
              (((Real.exp (2 * massField (N * h) (meshField S c g) x) : ℝ) : ℂ) *
                (star (lowTest N (meshCut (min N N')) b x) *
                  lowTest N (meshCut (min N N')) b' x))) -
          ((N' : ℝ) ^ 2)⁻¹ • ∑ x,
            (((meshOffset N' h' - u - massField (N' * h') (meshField S c' g) x : ℝ) : ℂ) -
                lowPass (meshCut (min N N'))
                  (fun y => ((meshZ (N' * h') (meshField S c' g) y : ℝ) : ℂ)) x) *
              (((Real.exp (2 * massField (N' * h') (meshField S c' g) x) : ℝ) : ℂ) *
                (star (lowTest N' (meshCut (min N N')) b x) *
                  lowTest N' (meshCut (min N N')) b' x))‖ ≤
        C * ((R ^ 3 * meshPairP S c c' h h' g ^ 2 + meshPairP S c c' h h' g ^ 3 +
              (R ^ 2 + |u| + meshPairP S c c' h h' g) * meshPairP S c c' h h' g ^ 3) *
              (meshCut (min N N') : ℝ) ^ (-(3 / 4) : ℝ) +
            meshPairP S c c' h h' g ^ 4 *
              ((meshCut (min N N') : ℝ) ^ (1 / 8 : ℝ) *
                (meshCut (min N N') : ℝ) ^ (-(3 / 4) : ℝ))) *
          (lowNorm (meshCut (min N N')) b * lowNorm (meshCut (min N N')) b') := by
  obtain ⟨C₁, hC₁, hgap⟩ := lowTest_gap_le
  obtain ⟨C₂, hC₂, hoff⟩ := meshOffset_sub_le hA
  obtain ⟨C₃, hC₃, habs⟩ := meshOffset_abs_le
  obtain ⟨C₄, hC₄, hfour⟩ := formGap_four
  set Q := 4 * C₄ + 4 * C₁ with hQ
  refine ⟨C₂ + 3 + (4 * C₃ * A ^ 2 + 3) * Q, by positivity, ?_⟩
  intro R h h' N N' _ _ hM hn ι _ S c c' hS hc hc' u g b b'
  obtain ⟨m1, m2, -, -⟩ := meshCut_spec hn
  have mN : 2 * meshCut (min N N') < N := m2.trans_le (min_le_left _ _)
  have mN' : 2 * meshCut (min N N') < N' := m2.trans_le (min_le_right _ _)
  obtain ⟨-, -, -, -, r3, -, r1, -, -, -⟩ := formGap_rates hn
  obtain ⟨p1, p2, p3, -, -⟩ := meshPairP_spec S c c' h h' g
  have s4 := (formGap_side hA hM).2.2.2
  have hd := hoff R h h' N N' hM
  have hd' := (habs N' h' hM.snd.pos).trans (mul_le_mul_of_nonneg_left s4 hC₃.le)
  have hf := fun i (hi : (S i).Nonempty) => formGap_fields hn S c c' h h' g hi
  have hE := (formGap_exp (N * h) (meshField S c g)).2.1
  have hE' := (formGap_exp (N' * h') (meshField S c' g)).2.1
  have hY' := fun x => ((formGap_P (N' * h') (meshField S c' g)).2.2.2 x).2
  have hg := fun b i (hi : (S i).Nonempty) => (hgap N N' _ m1 m2 S c c' hc hc' b i hi).1
  have hP : meshP (N * h) (meshField S c g) ≤ meshPairP S c c' h h' g := by linarith
  have hP' : meshP (N' * h') (meshField S c' g) ≤ meshPairP S c c' h h' g := by linarith
  have hP1 : 1 ≤ meshPairP S c c' h h' g := p1.trans hP
  have hE2 : ∀ x, Real.exp (2 * massField (N * h) (meshField S c g) x) ≤
      meshPairP S c c' h h' g ^ 2 := fun x => by
    rw [two_mul]
    exact (hE x x).trans (pow_le_pow_left₀ (by linarith) hP 2)
  have hE2' : ∀ x, Real.exp (2 * massField (N' * h') (meshField S c' g) x) ≤
      meshPairP S c c' h h' g ^ 2 := fun x => by
    rw [two_mul]
    exact (hE' x x).trans (pow_le_pow_left₀ (by linarith) hP' 2)
  have hv0 : 0 ≤ lowNorm (meshCut (min N N')) b := Real.sqrt_nonneg _
  have hw0 : 0 ≤ lowNorm (meshCut (min N N')) b' := Real.sqrt_nonneg _
  have hw := fun i => (show 0 ≤ pieceArea S i from ENNReal.toReal_nonneg)
  have hw1 := (formGap_total hS hc).le
  have hR : 0 < R := by linarith [hM.fst.two_le]
  have k1 := hfour N _ mN b b'
  have k2 := (formGap_test mN' b).1
  have k3 := (formGap_test mN b').1
  have k4 := formGap_mass_mul mN b b'
  have k5 := (meshZ_cut_le m1 (N' * h') (meshField S c' g)).1
  rw [Real.sqrt_le_left (by positivity)] at k5
  unfold gridMass at k2 k3 k5
  rw [← smul_eq_mul, formGap_pieces hS hc] at k1 k3 k4
  rw [← smul_eq_mul, formGap_pieces hS hc'] at k2 k5
  simp only [smul_eq_mul] at k1 k2 k3 k4 k5
  rw [formGap_pieces hS hc, formGap_pieces hS hc']
  have hρ : 0 ≤ (meshCut (min N N') : ℝ) ^ (-(3 / 4) : ℝ) := by positivity
  have hμ : 0 ≤ (meshCut (min N N') : ℝ) ^ (1 / 8 : ℝ) := by positivity
  set P := meshPairP S c c' h h' g
  set ρ := (meshCut (min N N') : ℝ) ^ (-(3 / 4) : ℝ)
  set μ := (meshCut (min N N') : ℝ) ^ (1 / 8 : ℝ)
  set V := lowNorm (meshCut (min N N')) b
  set W := lowNorm (meshCut (min N N')) b'
  have hA0 : 0 < A := by linarith
  have hP0 : 0 < P := by linarith
  have hδ : ∀ t : ℝ, 0 ≤ t →
      C₁ * (meshCut (min N N') : ℝ) ^ 3 / (min N N' : ℕ) * t ≤ C₁ * ρ * t := fun t ht => by
    rw [mul_div_assoc]
    gcongr
  have hdens := formGap_density hw (η := 2 * P ^ 3 * ρ) (e := P ^ 2) (δ := C₁ * ρ * V)
    (δ' := C₁ * ρ * W) (K := C₄ * (V * W)) (B := V) (B' := W)
    (E := fun i => Real.exp (2 * massField (N * h) (meshField S c g) (c i)))
    (E' := fun i => Real.exp (2 * massField (N' * h') (meshField S c' g) (c' i)))
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) hv0 hw0
    ?_ (fun i => ?_) (fun i hi => (hg b i (formGap_nonempty hi)).trans (hδ V hv0))
    (fun i hi => (hg b' i (formGap_nonempty hi)).trans (hδ W hw0)) k1 k2 k3
  · have hφ : 2 * (2 * P ^ 3 * ρ * (C₄ * (V * W)) + P ^ 2 * (C₁ * ρ * V * W + V * (C₁ * ρ * W))) ≤
        Q * P ^ 3 * ρ * (V * W) := by
      have hP23 : P ^ 2 ≤ P ^ 3 := pow_le_pow_right₀ hP1 (by norm_num)
      calc _ = (4 * C₄ * P ^ 3 + 4 * C₁ * P ^ 2) * ρ * (V * W) := by ring
        _ ≤ (4 * C₄ * P ^ 3 + 4 * C₁ * P ^ 3) * ρ * (V * W) := by gcongr
        _ = _ := by
          rw [hQ]
          ring
    have hdens' := hdens.trans (pow_le_pow_left₀ (by positivity) hφ 2)
    have hpot := formGap_pot hw hw1 (γ := C₂ * R ^ 3 * ρ + 3 * (P * ρ))
      (σ := 4 * C₃ * (A ^ 2 * R ^ 2) + |u| + P) (l := 2 * μ * P) (B := P ^ 2 * (V * W))
      (s := fun i => meshOffset N' h' - u - massField (N' * h') (meshField S c' g) (c' i))
      (G := fun i =>
        (((meshOffset N h - u - massField (N * h) (meshField S c g) (c i) : ℝ) : ℂ) -
          lowPass (meshCut (min N N'))
            (fun y => ((meshZ (N * h) (meshField S c g) y : ℝ) : ℂ)) (c i)))
      (by positivity) (by positivity) (by positivity) (by positivity) ?_ (fun i => rfl)
      (fun i => ?_) (k5.trans (pow_le_pow_left₀ (by positivity) (by gcongr) 2)) ?_ hdens'
    · refine hpot.trans ?_
      have hu := abs_nonneg u
      have hVW : 0 ≤ V * W := by positivity
      calc (C₂ * R ^ 3 * ρ + 3 * (P * ρ)) * (P ^ 2 * (V * W)) +
            (4 * C₃ * (A ^ 2 * R ^ 2) + |u| + P + 2 * μ * P) * (Q * P ^ 3 * ρ * (V * W))
          = ((C₂ * (R ^ 3 * P ^ 2) + 3 * P ^ 3 + 4 * C₃ * A ^ 2 * Q * (R ^ 2 * P ^ 3) +
              Q * ((|u| + P) * P ^ 3)) * ρ + 2 * Q * (P ^ 4 * (μ * ρ))) * (V * W) := by ring
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ hVW
          have q1 : 0 ≤ R ^ 3 * P ^ 2 * ρ := by positivity
          have q2 : 0 ≤ P ^ 3 * ρ := by positivity
          have q3 : 0 ≤ R ^ 2 * P ^ 3 * ρ := by positivity
          have q4 : 0 ≤ (|u| + P) * P ^ 3 * ρ := by positivity
          have q5 : 0 ≤ P ^ 4 * (μ * ρ) := by positivity
          have hQ0 : 0 < Q := by positivity
          have hL : 0 ≤ C₃ * A ^ 2 * Q := by positivity
          have z1 := mul_nonneg hC₂.le q2
          have z2 := mul_nonneg hC₂.le q3
          have z3 := mul_nonneg hC₂.le q4
          have z4 := mul_nonneg hC₂.le q5
          have z5 := mul_nonneg hL q1
          have z6 := mul_nonneg hL q2
          have z7 := mul_nonneg hL q4
          have z8 := mul_nonneg hL q5
          have z9 := mul_nonneg hQ0.le q1
          have z10 := mul_nonneg hQ0.le q2
          have z11 := mul_nonneg hQ0.le q3
          have z12 := mul_nonneg hQ0.le q4
          have z13 := mul_nonneg hQ0.le q5
          linarith
    · intro i hi
      obtain ⟨f1, -, f3⟩ := hf i (formGap_nonempty hi)
      have e1 : ∀ d d' y y' : ℝ, ∀ l l' : ℂ, (((d - u - y : ℝ) : ℂ) - l) -
          (((d' - u - y' : ℝ) : ℂ) - l') =
          ((d - d' : ℝ) : ℂ) - ((y - y' : ℝ) : ℂ) - (l - l') := by
        intro d d' y y' l l'
        push_cast
        ring
      rw [e1]
      refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_))
        f3).trans (le_of_eq (by ring : C₂ * R ^ 3 * ρ + P * ρ + 2 * (P * ρ) = _)))
      · rw [Complex.norm_real, Real.norm_eq_abs]
        refine hd.trans ?_
        rw [div_eq_mul_one_div]
        gcongr
      · rw [Complex.norm_real, Real.norm_eq_abs]
        exact f1
    · refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ le_rfl))
        ((hY' _).trans hP'))
      linarith
    · calc ∑ i, pieceArea S i *
            ‖((Real.exp (2 * massField (N * h) (meshField S c g) (c i)) : ℝ) : ℂ) *
              (star (lowTest N (meshCut (min N N')) b (c i)) *
                lowTest N (meshCut (min N N')) b' (c i))‖
          ≤ ∑ i, P ^ 2 * (pieceArea S i * (‖lowTest N (meshCut (min N N')) b (c i)‖ *
              ‖lowTest N (meshCut (min N N')) b' (c i)‖)) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [norm_mul, norm_mul, norm_star, Complex.norm_real,
              Real.norm_of_nonneg (Real.exp_pos _).le, mul_left_comm]
            exact mul_le_mul_of_nonneg_right (hE2 _) (mul_nonneg (hw i) (by positivity))
        _ ≤ P ^ 2 * (V * W) := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left k4 (by positivity)
  · intro i hi
    refine (formGap_exp_gap (hE2 (c i)) (hE2' (c' i))).trans ?_
    rw [← mul_sub, abs_mul, abs_two]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (hf i (formGap_nonempty hi)).1 (by norm_num)) (by positivity)).trans (le_of_eq ?_)
    ring
  · rw [abs_of_pos (Real.exp_pos _)]
    exact hE2' _

/-! ### The bounds (8.9) -/

/-- Products of powers up to the seventh are below the seventh power of the base of the bounds
`B` of §8.6 [ss:proxy:6]. -/
private lemma formGap_pow {R U P : ℝ} (hR : 1 ≤ R) (hU : 1 ≤ U) (hP : 1 ≤ P) {i j k : ℕ}
    (hi : i ≤ 7) (hj : j ≤ 7) (hk : k ≤ 7) : R ^ i * U ^ j * P ^ k ≤ (R * U * P) ^ 7 := by
  rw [mul_pow, mul_pow]
  gcongr

/-- A constant times the seventh power is one of the bounds `B` of §8.6 [ss:proxy:6]. -/
private lemma formGap_bd {K R u P : ℝ} (hR : 1 ≤ R) (hP : 1 ≤ P) :
    K * (R * (1 + |u|) * P) ^ 7 ≤ meshBd (max K 7) R u P := by
  have hU : 1 ≤ 1 + |u| := by linarith [abs_nonneg u]
  have hX : 1 ≤ R * (1 + |u|) * P := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hR hU) hP
  have h1 : (R * (1 + |u|) * P) ^ 7 ≤ (R * (1 + |u|) * P) ^ (max K 7) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hX (by exact_mod_cast le_max_right K 7)
  unfold meshBd
  exact mul_le_mul (le_max_left _ _) h1 (by positivity) (by positivity)

/-- The first bound of (8.9) [disp:proxy:9], for every sample and every real `u`: the potential `u`
enters polynomially, §8.6 [ss:proxy:6]. -/
theorem meshForm_gap_le {A : ℝ} (hA : 1 ≤ A) : ∃ C : ℝ, 0 < C ∧
    ∀ (R h h' : ℝ) (N N' : ℕ) [NeZero N] [NeZero N'], IsMeshPair A R h h' N N' → 5 ≤ min N N' →
    ∀ {ι : Type} [Fintype ι] (S : ι → Set (ℝ × ℝ)) (c : ι → Site N) (c' : ι → Site N'),
    IsPieces S → IsRefined N S c → IsRefined N' S c' →
    ∀ (u : ℝ) (g : ι → ℝ) (b b' : ℤ × ℤ → ℂ),
      ‖meshForm h u (meshField S c g) (lowTest N (meshCut (min N N')) b)
            (lowTest N (meshCut (min N N')) b') -
          meshForm h' u (meshField S c' g) (lowTest N' (meshCut (min N N')) b)
            (lowTest N' (meshCut (min N N')) b')‖ ≤
        meshBd C R u (meshPairP S c c' h h' g) * (meshCut (min N N') : ℝ) ^ (-(1 / 8) : ℝ) *
          lowNorm (meshCut (min N N')) b * lowNorm (meshCut (min N N')) b' := by
  obtain ⟨C₁, hC₁, hone⟩ := formGap_mesh
  obtain ⟨C₂, hC₂, hkin⟩ := formGap_kin_mesh
  obtain ⟨C₃, hC₃, hpot⟩ := formGap_pot_mesh hA
  refine ⟨max (2 * (A ^ 2 + C₁) + 2 * (C₂ * A ^ 7) + 6 * C₃) 7, by positivity, ?_⟩
  intro R h h' N N' _ _ hM hn ι _ S c c' hS hc hc' u g b b'
  obtain ⟨m1, m2, -, -⟩ := meshCut_spec hn
  have mN : 2 * meshCut (min N N') < N := m2.trans_le (min_le_left _ _)
  have mN' : 2 * meshCut (min N N') < N' := m2.trans_le (min_le_right _ _)
  obtain ⟨-, hn0, rε, rμ, -, -, -, r14, -, -⟩ := formGap_rates hn
  obtain ⟨p1, p2, p3, -, -⟩ := meshPairP_spec S c c' h h' g
  obtain ⟨s1, s2, -, -⟩ := formGap_side hA hM
  have o1 := hone N _ h hM.fst.pos m1 mN u (meshField S c g) b b'
  have o2 := hone N' _ h' hM.snd.pos m1 mN' u (meshField S c' g) b b'
  have k1 := hkin A R h h' N N' hA hM hn S c c' hS hc hc' g b b' (1, 0) (Or.inl rfl)
  have k2 := hkin A R h h' N N' hA hM hn S c c' hS hc hc' g b b' (0, 1) (Or.inr rfl)
  have k3 := hpot R h h' N N' hM hn S c c' hS hc hc' u g b b'
  rw [formGap_energy] at o1 o2
  have hP : meshP (N * h) (meshField S c g) ≤ meshPairP S c c' h h' g := by linarith
  have hP' : meshP (N' * h') (meshField S c' g) ≤ meshPairP S c c' h h' g := by linarith
  have hP1 : 1 ≤ meshPairP S c c' h h' g := p1.trans hP
  have hR1 : 1 ≤ R := by linarith [hM.fst.two_le]
  have hu := abs_nonneg u
  have hVW : 0 ≤ lowNorm (meshCut (min N N')) b * lowNorm (meshCut (min N N')) b' :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hN14 : ∀ M : ℕ, min N N' ≤ M →
      (M : ℝ) ^ (-(1 / 4) : ℝ) ≤ (meshCut (min N N') : ℝ) ^ (-(1 / 8) : ℝ) := fun M hM =>
    ((Real.rpow_le_rpow_of_nonpos hn0 (by exact_mod_cast hM) (by norm_num)).trans r14).trans rε
  have n1 := hN14 N (min_le_left _ _)
  have n2 := hN14 N' (min_le_right _ _)
  have hε : 0 ≤ (meshCut (min N N') : ℝ) ^ (-(1 / 8) : ℝ) := by positivity
  have hρ : 0 ≤ (meshCut (min N N') : ℝ) ^ (-(3 / 4) : ℝ) := by positivity
  rw [mul_assoc _ (lowNorm (meshCut (min N N')) b)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (formGap_bd hR1 hP1) hε) hVW)
  have hU : 1 ≤ 1 + |u| := by linarith
  have w2 := formGap_pow hR1 hU hP1 (i := 3) (j := 0) (k := 2) (by norm_num) (by norm_num)
    (by norm_num)
  have w3 := formGap_pow hR1 hU hP1 (i := 0) (j := 0) (k := 3) (by norm_num) (by norm_num)
    (by norm_num)
  have w4 := formGap_pow hR1 hU hP1 (i := 0) (j := 0) (k := 4) (by norm_num) (by norm_num)
    (by norm_num)
  have w5 := formGap_pow hR1 hU hP1 (i := 2) (j := 0) (k := 3) (by norm_num) (by norm_num)
    (by norm_num)
  have w6 := formGap_pow hR1 hU hP1 (i := 0) (j := 1) (k := 3) (by norm_num) (by norm_num)
    (by norm_num)
  have w7 := formGap_pow hR1 hU hP1 (i := 0) (j := 0) (k := 7) (by norm_num) (by norm_num)
    (by norm_num)
  simp only [pow_zero, one_mul, mul_one, pow_one] at w2 w3 w4 w5 w6 w7
  set P := meshPairP S c c' h h' g
  set ε := (meshCut (min N N') : ℝ) ^ (-(1 / 8) : ℝ)
  set ρ := (meshCut (min N N') : ℝ) ^ (-(3 / 4) : ℝ)
  set μ := (meshCut (min N N') : ℝ) ^ (1 / 8 : ℝ)
  set VW := lowNorm (meshCut (min N N')) b * lowNorm (meshCut (min N N')) b'
  set T := (R * (1 + |u|) * P) ^ 7
  have hT : 0 ≤ T := le_trans (by positivity) w7
  have hP0 : 0 < P := by linarith
  have hA0 : 0 < A := by linarith
  have err : ∀ a p t : ℝ, 0 ≤ a → a ≤ A ^ 2 → 0 ≤ p → p ≤ P → 0 ≤ t → t ≤ ε →
      (a * p ^ 7 * t + C₁ * ε * p ^ 4) * VW ≤ (A ^ 2 + C₁) * T * ε * VW := by
    intro a p t a0 a1 p0 p1 t0 t1
    calc (a * p ^ 7 * t + C₁ * ε * p ^ 4) * VW ≤ (A ^ 2 * P ^ 7 * ε + C₁ * ε * P ^ 4) * VW := by
          gcongr
      _ ≤ (A ^ 2 * T * ε + C₁ * ε * T) * VW := by gcongr
      _ = _ := by ring
  have o1' := o1.trans (err _ _ _ (by positivity) s1 (by linarith) hP (by positivity) n1)
  have o2' := o2.trans (err _ _ _ (by positivity) s2 (by linarith) hP' (by positivity) n2)
  have kk : C₂ * A ^ 7 * P ^ 3 * ρ * VW ≤ C₂ * A ^ 7 * T * ε * VW := by gcongr
  have k3' : C₃ * ((R ^ 3 * P ^ 2 + P ^ 3 + (R ^ 2 + |u| + P) * P ^ 3) * ρ + P ^ 4 * (μ * ρ)) *
      VW ≤ 6 * C₃ * T * ε * VW := by
    have x1 : (R ^ 2 + |u| + P) * P ^ 3 ≤ T + T + T := by
      have y1 : |u| * P ^ 3 ≤ (1 + |u|) * P ^ 3 := by
        gcongr
        linarith
      have y2 : P * P ^ 3 = P ^ 4 := by ring
      rw [add_mul, add_mul, y2]
      linarith
    have hμ : 0 ≤ μ * ρ := by positivity
    calc _ ≤ C₃ * ((T + T + (T + T + T)) * ε + T * ε) * VW := by gcongr
      _ = _ := by ring
  have tri : ∀ a a' x y z x' y' z' : ℂ, a - a' = (a - (x + y + z)) - (a' - (x' + y' + z')) +
      ((x - x') + (y - y') + (z - z')) := by
    intro a a' x y z x' y' z'
    ring
  rw [tri]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add o1' o2'))
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (k1.trans kk) (k2.trans kk))) (k3.trans k3')))).trans (le_of_eq ?_))
  ring

/-- The second bound of (8.9) [disp:proxy:9]: the functions `J_N(e^{Y_N} v)` of one low test, in the
`L²` norm on the pieces. -/
theorem gaugeTest_gap_le {A : ℝ} (hA : 1 ≤ A) : ∃ C : ℝ, 0 < C ∧
    ∀ (R h h' : ℝ) (N N' : ℕ) [NeZero N] [NeZero N'], IsMeshPair A R h h' N N' → 5 ≤ min N N' →
    ∀ {ι : Type} [Fintype ι] (S : ι → Set (ℝ × ℝ)) (c : ι → Site N) (c' : ι → Site N'),
    IsPieces S → IsRefined N S c → IsRefined N' S c' → ∀ (g : ι → ℝ) (b : ℤ × ℤ → ℂ),
      Real.sqrt (∑ i, pieceArea S i *
          ‖(Real.exp (massField (N * h) (meshField S c g) (c i)) : ℂ) *
              lowTest N (meshCut (min N N')) b (c i) -
            (Real.exp (massField (N' * h') (meshField S c' g) (c' i)) : ℂ) *
              lowTest N' (meshCut (min N N')) b (c' i)‖ ^ 2) ≤
        meshBd C R 0 (meshPairP S c c' h h' g) * (meshCut (min N N') : ℝ) ^ (-(3 / 4) : ℝ) *
          lowNorm (meshCut (min N N')) b := by
  obtain ⟨C₁, hC₁, hgap⟩ := lowTest_gap_le
  refine ⟨max (2 * (1 + C₁)) 7, by positivity, ?_⟩
  intro R h h' N N' _ _ hM hn ι _ S c c' hS hc hc' g b
  obtain ⟨m1, m2, -, -⟩ := meshCut_spec hn
  have mN : 2 * meshCut (min N N') < N := m2.trans_le (min_le_left _ _)
  obtain ⟨-, -, -, -, r3, -, -, -, -, -⟩ := formGap_rates hn
  obtain ⟨p1, p2, p3, -, -⟩ := meshPairP_spec S c c' h h' g
  have hP : meshP (N * h) (meshField S c g) ≤ meshPairP S c c' h h' g := by linarith
  have hP' : meshP (N' * h') (meshField S c' g) ≤ meshPairP S c c' h h' g := by linarith
  have hP1 : 1 ≤ meshPairP S c c' h h' g := p1.trans hP
  have hR1 : 1 ≤ R := by linarith [hM.fst.two_le]
  have hE := fun x => ((formGap_exp (N * h) (meshField S c g)).1 x).trans hP
  have hE' := fun x => ((formGap_exp (N' * h') (meshField S c' g)).1 x).trans hP'
  have hw := fun i => (show 0 ≤ pieceArea S i from ENNReal.toReal_nonneg)
  have hw1 := (formGap_total hS hc).le
  have hv0 : 0 ≤ lowNorm (meshCut (min N N')) b := Real.sqrt_nonneg _
  have k1 := (formGap_test mN b).1
  unfold gridMass at k1
  rw [← smul_eq_mul, formGap_pieces hS hc] at k1
  simp only [smul_eq_mul] at k1
  have hρ : 0 ≤ (meshCut (min N N') : ℝ) ^ (-(3 / 4) : ℝ) := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (formGap_bd hR1 hP1) hρ) hv0)
  have w2 := formGap_pow hR1 (le_refl (1 : ℝ)) hP1 (i := 0) (j := 0) (k := 2) (by norm_num)
    (by norm_num) (by norm_num)
  simp only [pow_zero, one_mul, mul_one] at w2
  rw [abs_zero, add_zero, mul_one]
  set P := meshPairP S c c' h h' g
  set ρ := (meshCut (min N N') : ℝ) ^ (-(3 / 4) : ℝ)
  set V := lowNorm (meshCut (min N N')) b
  have hP0 : 0 < P := by linarith
  have hterm : ∀ i, pieceArea S i *
      ‖(Real.exp (massField (N * h) (meshField S c g) (c i)) : ℂ) *
          lowTest N (meshCut (min N N')) b (c i) -
        (Real.exp (massField (N' * h') (meshField S c' g) (c' i)) : ℂ) *
          lowTest N' (meshCut (min N N')) b (c' i)‖ ^ 2 ≤
      2 * ((P ^ 2 * ρ) ^ 2 * (pieceArea S i * ‖lowTest N (meshCut (min N N')) b (c i)‖ ^ 2) +
        (P * (C₁ * ρ * V)) ^ 2 * pieceArea S i) := by
    intro i
    rcases (hw i).eq_or_lt with h0 | h0
    · simp [← h0]
    have hi := formGap_nonempty h0
    have f1 := (formGap_fields hn S c c' h h' g hi).1
    have f2 := formGap_exp_gap (hE (c i)) (hE' (c' i))
    have f3 := (hgap N N' _ m1 m2 S c c' hc hc' b i hi).1
    have f3' : ‖lowTest N (meshCut (min N N')) b (c i) -
        lowTest N' (meshCut (min N N')) b (c' i)‖ ≤ C₁ * ρ * V := by
      refine f3.trans ?_
      rw [mul_div_assoc]
      gcongr
    have f4 := hE' (c' i)
    have f5 := Real.exp_pos (massField (N' * h') (meshField S c' g) (c' i))
    set E := Real.exp (massField (N * h) (meshField S c g) (c i))
    set E' := Real.exp (massField (N' * h') (meshField S c' g) (c' i))
    set v := lowTest N (meshCut (min N N')) b (c i)
    set v' := lowTest N' (meshCut (min N N')) b (c' i)
    have e1 : (E : ℂ) * v - (E' : ℂ) * v' = ((E - E' : ℝ) : ℂ) * v + (E' : ℂ) * (v - v') := by
      push_cast
      ring
    have f6 : ‖(E : ℂ) * v - (E' : ℂ) * v'‖ ≤ P ^ 2 * ρ * ‖v‖ + P * (C₁ * ρ * V) := by
      rw [e1]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_of_nonneg f5.le]
      refine add_le_add (mul_le_mul_of_nonneg_right (f2.trans ?_) (norm_nonneg _))
        (mul_le_mul f4 f3' (norm_nonneg _) hP0.le)
      calc P * _ ≤ P * (P * ρ) := by gcongr
        _ = P ^ 2 * ρ := by ring
    refine (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) f6 2).trans add_sq_le)
      h0.le).trans (le_of_eq (by ring))
  rw [Real.sqrt_le_left (by positivity)]
  refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hP2 : P ≤ P ^ 2 := le_self_pow₀ hP1 (by norm_num)
  calc 2 * ((P ^ 2 * ρ) ^ 2 *
          (∑ i, pieceArea S i * ‖lowTest N (meshCut (min N N')) b (c i)‖ ^ 2) +
        (P * (C₁ * ρ * V)) ^ 2 * ∑ i, pieceArea S i)
      ≤ 2 * (((R * P) ^ 7 * ρ) ^ 2 * V ^ 2 + ((R * P) ^ 7 * (C₁ * ρ * V)) ^ 2 * 1) := by
        gcongr
        · exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
        · exact Finset.sum_nonneg fun i _ => hw i
        · exact hP2.trans w2
    _ = 2 * (1 + C₁ ^ 2) * ((R * P) ^ 7 * ρ * V) ^ 2 := by ring
    _ ≤ (2 * (1 + C₁)) ^ 2 * ((R * P) ^ 7 * ρ * V) ^ 2 := by
        gcongr
        nlinarith
    _ = _ := by ring

end AndersonEdge
