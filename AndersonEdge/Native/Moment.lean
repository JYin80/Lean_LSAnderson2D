module

public import AndersonEdge.Native.Field

/-!
# The strip and the distances in the rows of the moments

§24.1 [sub:native-legs-1]: the formula for `J_{j,x}` after (24.5) [eq:G36], the contribution of the
omitted strip, and the comparison of the two distances outside it.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Spatial

noncomputable section

namespace AndersonEdge

/-- The two names of the periodic max distance give the same number. -/
private lemma moment_dist_def {l : ℕ} [NeZero l] (x y : Site l) :
    Anderson2D.torusDist x y = torusDist x y := by
  simp only [Anderson2D.torusDist, Anderson2D.cyclicDist, torusDist, cyclicDist]

/-- The scaled distance is symmetric. -/
private lemma moment_rho_comm {l : ℕ} [NeZero l] (d : RespData l) (x y : Site l) :
    d.rho x y = d.rho y x := by
  simp only [RespData.rho, Anderson2D.Return.transferSquares_torusDist_comm x y]

/-- The coefficient `D_ab` of the response matrix is `𝔪|G_ab|²/(y_a y_b)`. -/
private lemma moment_D {l : ℕ} [NeZero l] (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hy : ∀ x, 0 < d.y x) (a b : Site l) :
    d.D a b = d.m * ‖d.G a b‖ ^ 2 / (d.y a * d.y b) := by
  have ha := hy a
  have hb := hy b
  have hC : ‖d.C a b‖ ^ 2 = d.β ^ 2 * (d.y a * d.y b) * ‖d.G a b‖ ^ 2 := by
    rw [RespData.C, of_apply, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg hβ.le, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow, mul_pow, Real.sq_sqrt ha.le,
      Real.sq_sqrt hb.le]
    ring
  rw [RespData.D, hC, RespData.mass, RespData.mass, RespData.h]
  field_simp

/-- The second identity after (24.5) [eq:G36]: `J_{j,x} = (uβ/y_x²)∑_y ρ_{xy}^{2j}|G(x, y)|⁴`. -/
theorem natMoment_eq {l : ℕ} [NeZero l] (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hy : ∀ x, 0 < d.y x) (hG : ∀ x y, d.G x y = d.G y x) (j : ℕ) (x : Site l) :
    rowF d j x = d.m * d.β / d.y x ^ 2 * ∑ y, d.rho x y ^ (2 * j) * ‖d.G x y‖ ^ 4 := by
  rw [rowF, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h1 := hy x
  have h2 := hy y
  rw [moment_D d hm hβ hy, moment_rho_comm d y x, hG y x, RespData.mass, RespData.h]
  field_simp

/-- The strip `h|x − y| ≤ 11δ^{1/8}` contributes at most `e^{(7−B/4)T}` to `J_{j,x}` at every order,
the order zero included, §24.1 [sub:native-legs-1]. -/
theorem natMoment_strip (κ B : ℝ) (hB : 1 ≤ B) : ∃ ε : ℝ, 0 < ε ∧
    ∀ (l : ℕ) [NeZero l] (u h E T σ δ : ℝ) (Z : Site l → ℝ) (U : Matrix (Site l) (Site l) ℂ)
    (D : Site l → ℝ) (d : RespData l), NatState κ ε u h E T σ Z U D d → δ = labSpace B T →
    h ≤ δ ^ 2 → ∀ (j : ℕ) (x : Site l),
      d.m * d.β / d.y x ^ 2 * ∑ y with h * torusDist x y ≤ 11 * δ ^ (1 / 8 : ℝ),
        d.rho x y ^ (2 * j) * ‖d.G x y‖ ^ 4 ≤ Real.exp ((7 - B / 4) * T) := by
  refine ⟨1 / 11, by norm_num, fun l _ u h E T σ δ Z U D d hd hδ hh j x => ?_⟩
  -- the sizes at the smallness `1/11`
  have hu : 11 ≤ u := by
    have := hd.scale.large
    rwa [one_div_one_div] at this
  have hu0 : 0 < u := by linarith
  have hΛ : 2 ≤ Real.log u := by
    rw [Real.le_log_iff_exp_le hu0]
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have hT : 22 ≤ T := by linarith [hd.scale.log_small]
  have hT0 : 0 ≤ T := by linarith
  have hh0 : 0 < h := hd.scale.base.mesh.1
  have hβ : 0 < d.β := hd.width.1
  have hβu : d.β ≤ h ^ 2 / u := hd.width.2
  have hδ0 : 0 < δ := hδ ▸ Real.exp_pos _
  have hδ1 : δ ≤ 1 := by
    have : 0 ≤ B * T := mul_nonneg (by linarith) hT0
    rw [hδ, labSpace, Real.exp_le_one_iff]
    linarith
  obtain ⟨r, hr⟩ : ∃ r, r = δ ^ (1 / 8 : ℝ) := ⟨_, rfl⟩
  have hr0 : 0 < r := hr ▸ Real.rpow_pos_of_pos hδ0 _
  have hr1 : r ≤ 1 := hr ▸ Real.rpow_le_one hδ0.le hδ1 (by norm_num)
  have hhr : h ≤ r := by
    have h1 := Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1 (show (1 / 8 : ℝ) ≤ 1 by norm_num)
    rw [Real.rpow_one, ← hr] at h1
    exact hh.trans ((show δ ^ 2 ≤ δ by nlinarith).trans h1)
  have hmβ : d.m * d.β ≤ h ^ 2 := by
    rw [hd.mass]
    calc u * d.β ≤ u * (h ^ 2 / u) := mul_le_mul_of_nonneg_left hβu hu0.le
      _ = h ^ 2 := by field_simp
  have hmβ0 : 0 ≤ d.m * d.β := by
    rw [hd.mass]
    exact mul_nonneg hu0.le hβ.le
  -- the scaled distance on the strip is at most one
  have hρ : ∀ y, h * torusDist x y ≤ 11 * r → 0 ≤ d.rho x y ∧ d.rho x y ≤ 1 := by
    intro y hy
    refine ⟨mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _), ?_⟩
    have hs : Real.sqrt d.h ≤ h / u := by
      rw [Real.sqrt_le_left (by positivity), RespData.h, hd.mass, div_pow, div_le_iff₀ hu0]
      calc d.β ≤ h ^ 2 / u := hβu
        _ = h ^ 2 / u ^ 2 * u := by field_simp
    calc d.rho x y = (torusDist x y : ℝ) * Real.sqrt d.h := by
          rw [RespData.rho, moment_dist_def]
      _ ≤ (torusDist x y : ℝ) * (h / u) := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)
      _ = h * torusDist x y / u := by ring
      _ ≤ 11 * r / u := by gcongr
      _ ≤ 1 := by rw [div_le_one hu0]; linarith
  -- one term of the strip
  have hy : ∀ z, 0 < d.y z := fun z => hd.root.2.2 z
  have hterm : ∀ y, h * torusDist x y ≤ 11 * r →
      d.m * d.β / d.y x ^ 2 * (d.rho x y ^ (2 * j) * ‖d.G x y‖ ^ 4) ≤
        h ^ 2 * (64 * Real.exp (6 * T)) := by
    intro y hy'
    have h1 : ‖d.G x y‖ ≤ 2 * Real.exp T := by
      linarith [hd.cap x y, (one_div_pos.2 (hy x)).le]
    have h2 : (d.y x)⁻¹ ≤ 2 * Real.exp T := by
      rw [← one_div]
      linarith [hd.cap x y, norm_nonneg (d.G x y)]
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 4
    have h4 := pow_le_pow_left₀ (inv_nonneg.2 (hy x).le) h2 2
    have h5 : d.rho x y ^ (2 * j) ≤ 1 := pow_le_one₀ (hρ y hy').1 (hρ y hy').2
    have h6 : 0 ≤ d.rho x y ^ (2 * j) := pow_nonneg (hρ y hy').1 _
    calc d.m * d.β / d.y x ^ 2 * (d.rho x y ^ (2 * j) * ‖d.G x y‖ ^ 4)
        = d.m * d.β * d.rho x y ^ (2 * j) * (‖d.G x y‖ ^ 4 * (d.y x)⁻¹ ^ 2) := by
          rw [inv_pow]; ring
      _ ≤ h ^ 2 * 1 * ((2 * Real.exp T) ^ 4 * (2 * Real.exp T) ^ 2) := by gcongr
      _ = h ^ 2 * (64 * Real.exp (6 * T)) := by
          have e : Real.exp (6 * T) = Real.exp T ^ 6 := by
            rw [← Real.exp_natCast_mul]
            norm_num
          rw [e]
          ring
  -- the area of the strip
  have hcard := natStrip_area hh0 (r := 11 * r) (by positivity) x
  have hcard' : h ^ 2 * ((Finset.univ.filter fun y => h * torusDist x y ≤ 11 * r).card : ℝ) ≤
      529 * Real.exp (-(B * T) / 4) := by
    refine hcard.trans ?_
    have h4 : (2 * (11 * r) + h) ^ 2 ≤ (23 * r) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h5 : r ^ 2 = Real.exp (-(B * T) / 4) := by
      rw [hr, hδ, labSpace, ← Real.exp_mul, ← Real.exp_natCast_mul]
      push_cast
      ring_nf
    rw [mul_pow, h5] at h4
    linarith
  have hexp : 33856 ≤ Real.exp T := by
    have h1 : (2 : ℝ) ^ 16 ≤ Real.exp 1 ^ 16 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 16
    rw [← Real.exp_natCast_mul] at h1
    exact le_trans (by norm_num) (h1.trans (Real.exp_le_exp.2 (by push_cast; linarith)))
  rw [← hr, Finset.mul_sum]
  refine (Finset.sum_le_card_nsmul _ _ _ fun y hy' => hterm y (Finset.mem_filter.1 hy').2).trans ?_
  rw [nsmul_eq_mul]
  calc ((Finset.univ.filter fun y => h * torusDist x y ≤ 11 * r).card : ℝ) *
        (h ^ 2 * (64 * Real.exp (6 * T)))
      = h ^ 2 * ((Finset.univ.filter fun y => h * torusDist x y ≤ 11 * r).card : ℝ) *
        (64 * Real.exp (6 * T)) := by ring
    _ ≤ 529 * Real.exp (-(B * T) / 4) * (64 * Real.exp (6 * T)) :=
        mul_le_mul_of_nonneg_right hcard' (by positivity)
    _ = 33856 * (Real.exp (-(B * T) / 4) * Real.exp (6 * T)) := by ring
    _ ≤ Real.exp T * (Real.exp (-(B * T) / 4) * Real.exp (6 * T)) :=
        mul_le_mul_of_nonneg_right hexp (by positivity)
    _ = Real.exp ((7 - B / 4) * T) := by
        rw [← Real.exp_add, ← Real.exp_add]
        ring_nf

/-- Outside the strip the scaled distances to `x` and to its label agree up to the relative error
`4^jδ^{7/8}` in the power `2j`, §24.1 [sub:native-legs-1]. -/
theorem natMoment_dist {l : ℕ} [NeZero l] {h δ : ℝ} {o : Site l → Site l} (d : RespData l)
    (hh : 0 < h) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hs : h ≤ δ ^ 2) (ho : LabelMap h δ o) (j : ℕ)
    (x y : Site l) (hy : 10 * δ ^ (1 / 8 : ℝ) < h * torusDist x y) :
    |d.rho (o x) y ^ (2 * j) - d.rho x y ^ (2 * j)| ≤
      4 ^ j * δ ^ (7 / 8 : ℝ) * d.rho x y ^ (2 * j) := by
  obtain ⟨s, hs'⟩ : ∃ s, s = Real.sqrt d.h := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := hs' ▸ Real.sqrt_nonneg _
  have hrho : ∀ a b, d.rho a b = (torusDist a b : ℝ) * s := fun a b => by
    rw [RespData.rho, moment_dist_def, hs']
  -- the triangle inequality for the distances to `x` and to its label
  have htri : ∀ a b c : Site l, (torusDist a c : ℝ) ≤ torusDist a b + torusDist b c := by
    intro a b c
    have := Anderson2D.Return.transferSquares_torusDist_triangle a b c
    rw [moment_dist_def, moment_dist_def, moment_dist_def] at this
    exact_mod_cast this
  have hsym : (torusDist (o x) x : ℝ) = torusDist x (o x) := by
    rw [← moment_dist_def, ← moment_dist_def,
      Anderson2D.Return.transferSquares_torusDist_comm (o x) x]
  have hdiff : |(torusDist (o x) y : ℝ) - torusDist x y| ≤ torusDist x (o x) := by
    have h1 := htri (o x) x y
    have h2 := htri x (o x) y
    rw [hsym] at h1
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  -- the relative error `τ` of the distances
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = 3 / 10 * δ ^ (7 / 8 : ℝ) := ⟨_, rfl⟩
  have h78 : 0 < δ ^ (7 / 8 : ℝ) := Real.rpow_pos_of_pos hδ _
  have hτ0 : 0 ≤ τ := by rw [hτ]; positivity
  have hτ1 : τ ≤ 1 := by
    have := Real.rpow_le_one hδ.le hδ1 (show (0 : ℝ) ≤ 7 / 8 by norm_num)
    linarith
  have hsplit : δ ^ (7 / 8 : ℝ) * δ ^ (1 / 8 : ℝ) = δ := by
    rw [← Real.rpow_add hδ]
    norm_num
  have hc : (torusDist x (o x) : ℝ) ≤ τ * torusDist x y := by
    refine le_of_mul_le_mul_left ?_ hh
    calc h * (torusDist x (o x) : ℝ) ≤ 3 * δ := ho.near hs x
      _ = τ * (10 * δ ^ (1 / 8 : ℝ)) := by
          rw [hτ]
          linear_combination (-3 : ℝ) * hsplit
      _ ≤ τ * (h * torusDist x y) := mul_le_mul_of_nonneg_left hy.le hτ0
      _ = h * (τ * torusDist x y) := by ring
  obtain ⟨p, hp⟩ : ∃ p, p = d.rho x y := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = d.rho (o x) y := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := by rw [hp, hrho]; exact mul_nonneg (Nat.cast_nonneg _) hs0
  have hq0 : 0 ≤ q := by rw [hq, hrho]; exact mul_nonneg (Nat.cast_nonneg _) hs0
  have hqp : |q - p| ≤ τ * p := by
    rw [hp, hq, hrho, hrho, ← sub_mul, abs_mul, abs_of_nonneg hs0, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hdiff.trans hc) hs0
  have hq1 : q ≤ (1 + τ) * p := by linarith [(abs_le.1 hqp).2]
  have hq2 : (1 - τ) * p ≤ q := by linarith [(abs_le.1 hqp).1]
  -- the power `2j`
  have hpow : ∀ n : ℕ, (1 + τ) ^ n ≤ 1 + (2 ^ n - 1) * τ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      have h2 : (2 ^ n - 1) * τ * τ ≤ (2 ^ n - 1) * τ :=
        mul_le_of_le_one_right (mul_nonneg (by linarith) hτ0) hτ1
      calc (1 + τ) ^ (n + 1) = (1 + τ) ^ n * (1 + τ) := pow_succ _ _
        _ ≤ (1 + (2 ^ n - 1) * τ) * (1 + τ) := mul_le_mul_of_nonneg_right ih (by linarith)
        _ ≤ 1 + (2 ^ (n + 1) - 1) * τ := by rw [pow_succ]; linarith
  have h4 : (2 : ℝ) ^ (2 * j) = 4 ^ j := by
    rw [pow_mul]
    norm_num
  have hn : ((2 * j : ℕ) : ℝ) ≤ 4 ^ j := by
    rw [← h4]
    exact_mod_cast (Nat.lt_two_pow_self (n := 2 * j)).le
  have hup : q ^ (2 * j) ≤ (1 + (4 ^ j - 1) * τ) * p ^ (2 * j) := by
    refine (pow_le_pow_left₀ hq0 hq1 _).trans ?_
    rw [mul_pow, ← h4]
    exact mul_le_mul_of_nonneg_right (hpow _) (pow_nonneg hp0 _)
  have hlow : (1 - 4 ^ j * τ) * p ^ (2 * j) ≤ q ^ (2 * j) := by
    refine le_trans ?_ (pow_le_pow_left₀ (mul_nonneg (by linarith) hp0) hq2 _)
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hp0 _)
    have hb := one_add_mul_le_pow (show -2 ≤ -τ by linarith) (2 * j)
    rw [← sub_eq_add_neg] at hb
    linarith [mul_le_mul_of_nonneg_right hn hτ0]
  have hP : 0 ≤ p ^ (2 * j) := pow_nonneg hp0 _
  have hτP : 0 ≤ τ * p ^ (2 * j) := mul_nonneg hτ0 hP
  have hfin : 4 ^ j * τ * p ^ (2 * j) ≤ 4 ^ j * δ ^ (7 / 8 : ℝ) * p ^ (2 * j) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hP
  rw [← hp, ← hq, abs_le]
  exact ⟨by linarith, by linarith⟩

end AndersonEdge
