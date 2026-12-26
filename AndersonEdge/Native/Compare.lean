module

public import AndersonEdge.Native.Rows

/-!
# The comparison of a row with the row of its label

§24.1 [sub:native-legs-1]: the numbers `a_x` of (24.4) [eq:G34], the comparison for distant and for
arbitrary columns, and the bound of all entries by the entries at the labels.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Spatial

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- Two sites are at distance at most the sum of their distances from `x`. -/
private lemma cmp_dist (x b b' : Site l) : torusDist b b' ≤ torusDist x b + torusDist x b' := by
  have h1 := Anderson2D.Return.transferSquares_torusDist_triangle b x b'
  rw [Anderson2D.Return.transferSquares_torusDist_comm b x] at h1
  simpa only [Anderson2D.torusDist, Anderson2D.cyclicDist, torusDist, cyclicDist] using h1

/-- The powers of `δ` in §24.1 [sub:native-legs-1] through `r = δ^{1/4}`: `δ = r⁴`, `√δ = r²` and
`r ≤ 1/20`. -/
private lemma cmp_delta {B T δ : ℝ} (hB : 1 ≤ B) (hT : 16 ≤ T) (hδ : δ = labSpace B T) :
    ∃ r : ℝ, r = δ ^ (1 / 4 : ℝ) ∧ r = Real.exp (-(B * T) / 4) ∧ 0 < r ∧ r ≤ 1 / 20 ∧
      Real.sqrt δ = r ^ 2 ∧ δ = r ^ 4 := by
  have hBT : T ≤ B * T := le_mul_of_one_le_left (by linarith) hB
  obtain ⟨r, hr⟩ : ∃ r, r = Real.exp (-(B * T) / 4) := ⟨_, rfl⟩
  have hr0 : 0 < r := hr ▸ Real.exp_pos _
  have hr4 : δ = r ^ 4 := by
    rw [hδ, labSpace, hr, ← Real.exp_natCast_mul]
    push_cast
    ring_nf
  refine ⟨r, ?_, hr, hr0, ?_, ?_, hr4⟩
  · rw [hr4, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
    norm_num
  · have h1 : r ≤ (Real.exp 4)⁻¹ := by
      rw [hr, ← Real.exp_neg]
      exact Real.exp_le_exp.2 (by linarith)
    have h2 : (20 : ℝ) ≤ Real.exp 4 := by
      have h3 : Real.exp 4 = Real.exp 1 ^ 4 := by
        rw [← Real.exp_natCast_mul]
        norm_num
      rw [h3]
      refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 4)
      norm_num
    rw [one_div]
    exact h1.trans (inv_anti₀ (by norm_num) h2)
  · rw [hr4, show r ^ 4 = (r ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg r)]

/-- The sizes for (24.4) [eq:G34]: `|G⁰| ≤ u^C`, the points are smaller than `u^{−C−2}`, and for
`h|x − x'| ≤ 3δ`, `r = δ^{1/4}`, the rows of `G⁰` differ by at most `e^T√δ` at distance more than
`2√δ` from `x`. -/
private lemma cmp_sizes (κ : ℝ) (hκ : 0 ≤ κ) : ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧
    ∀ (l : ℕ) [NeZero l] (u h E T : ℝ) (Z : Site l → ℝ), NatScale ε l u h E T →
    LocalGood h (u ^ κ) 0 (u ^ κ) Z → 16 ≤ u ∧ 16 ≤ T ∧ (∀ x y, ‖natG0 h E Z x y‖ ≤ u ^ C) ∧
      u ^ C * u ^ (-(1 / ε)) ≤ 1 / 16 ∧ ∀ r : ℝ, 0 < r → r ≤ 1 / 20 → ∀ x x' b : Site l,
        h * torusDist x x' ≤ 3 * r ^ 4 → 2 * r ^ 2 < h * torusDist x b →
          ‖natG0 h E Z x b - natG0 h E Z x' b‖ ≤ Real.exp T * r ^ 2 := by
  obtain ⟨C₁, hC₁, H₁⟩ := restart_modulus_entry
  obtain ⟨C₀, ε₀, hC₀, hε₀, H₀⟩ := natG0_decay κ hκ
  obtain ⟨q, hq⟩ : ∃ q, q = 16 + 8 * C₁ + (3 * κ + 3) + (C₀ + 2) := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; positivity
  have hε : 0 < min ε₀ (1 / q) := lt_min hε₀ (one_div_pos.2 hq0)
  refine ⟨C₀, _, hC₀, hε, fun l _ u h E T Z hs hZ => ?_⟩
  have hq1 : q ≤ 1 / min ε₀ (1 / q) := by
    have h1 := one_div_le_one_div_of_le hε (min_le_right ε₀ (1 / q))
    rwa [one_div_one_div] at h1
  have hqu : q ≤ u := hq1.trans hs.large
  have hu16 : 16 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hΛ : 1 ≤ Real.log u := by
    rw [Real.le_log_iff_exp_le hu0]
    linarith [Real.exp_one_lt_d9]
  have hT0 : 0 ≤ T := (pos_of_mul_pos_right (zero_lt_one.trans_le (hΛ.trans hs.log_small)) hε.le).le
  have hqT : q * Real.log u ≤ T := by
    have h1 := hs.log_small.trans (mul_le_mul_of_nonneg_right (min_le_right ε₀ (1 / q)) hT0)
    rwa [one_div_mul_eq_div, le_div_iff₀' hq0] at h1
  have hT16 : 16 ≤ T := by
    have h1 := mul_le_mul_of_nonneg_left hΛ hq0.le
    linarith
  have hh := hs.base.mesh.1
  have hκ1 : 1 ≤ u ^ κ := Real.one_le_rpow hu1 hκ
  refine ⟨hu16, hT16, fun x y => ?_, ?_, fun r hr0 hr20 x x' b hd hb => ?_⟩
  · refine (H₀ l u h E T Z (hs.mono hε (min_le_left _ _) hT0) hZ x y).trans ?_
    refine mul_le_of_le_one_right (Real.rpow_nonneg hu0.le _) (Real.exp_le_one_iff.2 ?_)
    exact neg_nonpos.2 (mul_nonneg (Real.rpow_nonneg hu0.le _)
      (mul_nonneg hh.le (Nat.cast_nonneg _)))
  · rw [← Real.rpow_add hu0]
    have h1 : u ^ (C₀ + -(1 / min ε₀ (1 / q))) ≤ u ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
    rw [Real.rpow_neg_one] at h1
    exact (h1.trans (inv_anti₀ (by norm_num) hu16)).trans_eq (one_div 16).symm
  · have hU : UnitHeight h (u ^ κ) 0 (u ^ κ) 1 Z fun _ => ((h ^ 2 : ℝ) : ℂ) * Complex.I := by
      refine ⟨⟨hκ1, hκ1, le_rfl, le_rfl, zero_le_one⟩, hZ, fun _ => ?_, fun _ => ?_⟩
      · rw [norm_mul, Complex.norm_I, mul_one, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (sq_nonneg h)]
      · rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]
    have hr4 : r ^ 4 ≤ (1 / 20) ^ 4 := pow_le_pow_left₀ hr0.le hr20 4
    have hsq : Real.sqrt (h * torusDist x x' + 0) ≤ 2 * r ^ 2 := by
      rw [add_zero]
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have h1 : (2 * r ^ 2) ^ 2 = 4 * r ^ 4 := by ring
      have h2 : 0 < r ^ 4 := by positivity
      linarith
    have h16 : h * torusDist x x' ≤ 1 / 16 := by
      norm_num at hr4
      linarith
    have h1 := (H₁ l u h E (u ^ κ) 0 (u ^ κ) 1 Z _ hs.base hU x x' h16).2 b (hsq.trans hb.le)
    unfold natG0
    refine h1.trans ?_
    have e3 : u ^ (3 * κ + 3) = (u ^ κ) ^ 3 * u ^ 3 := by
      rw [Real.rpow_add hu0, ← Real.rpow_natCast (u ^ κ) 3, ← Real.rpow_mul hu0.le,
        ← Real.rpow_natCast u 3]
      push_cast
      ring_nf
    have h2 : u ^ (3 * κ + 3) ≤ Real.exp T := by
      rw [Real.rpow_def_of_pos hu0]
      refine Real.exp_le_exp.2 (le_trans ?_ hqT)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    rw [e3] at h2
    obtain ⟨v, hv⟩ : ∃ v, v = u ^ κ := ⟨_, rfl⟩
    rw [← hv] at h2 hκ1 ⊢
    have hv0 : 0 ≤ v := zero_le_one.trans hκ1
    have h3 : v * (v + 1) ^ 2 * u ^ 2 ≤ 4 * (v ^ 3 * u ^ 2) := by
      have : (v + 1) ^ 2 ≤ (2 * v) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      calc v * (v + 1) ^ 2 * u ^ 2 ≤ v * (2 * v) ^ 2 * u ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hv0) (sq_nonneg u)
        _ = 4 * (v ^ 3 * u ^ 2) := by ring
    have h4 : 8 * C₁ ≤ u := by linarith
    calc C₁ * (v * (v + 1) ^ 2 * u ^ 2) * Real.sqrt (h * torusDist x x' + 0)
        ≤ C₁ * (4 * (v ^ 3 * u ^ 2)) * (2 * r ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h3 hC₁.le) hsq (Real.sqrt_nonneg _) (by positivity)
      _ = 8 * C₁ * (v ^ 3 * u ^ 2) * r ^ 2 := by ring
      _ ≤ u * (v ^ 3 * u ^ 2) * r ^ 2 := by gcongr
      _ = v ^ 3 * u ^ 3 * r ^ 2 := by ring
      _ ≤ Real.exp T * r ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg r)

/-- The two cases of the coefficient `a_x` of (24.4) [eq:G34]. -/
private lemma cmp_cases (h E δ : ℝ) (Z D : Site l → ℝ) (o : Site l → Site l) (x : Site l) :
    ((∀ b, h * torusDist x b ≤ 2 * Real.sqrt δ → D b = 0) ∧ rowCoef h E δ Z D o x = 1) ∨
      ∃ b, D b ≠ 0 ∧ h * torusDist x b ≤ 2 * Real.sqrt δ ∧ rowCoef h E δ Z D o x =
        (1 - (D b : ℂ) * (natG0 h E Z x b - natG0 h E Z b b)) /
          (1 - (D b : ℂ) * (natG0 h E Z (o x) b - natG0 h E Z b b)) := by
  classical
  by_cases hb : ∃ b, D b ≠ 0 ∧ h * torusDist x b ≤ 2 * Real.sqrt δ
  · exact Or.inr ⟨hb.choose, hb.choose_spec.1, hb.choose_spec.2, by rw [rowCoef, dite_eq_left hb]⟩
  · refine Or.inl ⟨fun b h1 => ?_, by rw [rowCoef, dite_eq_right hb]⟩
    by_contra h0
    exact hb ⟨b, h0, h1⟩

omit [NeZero l] in
/-- The quotient of the coefficients of `G(b, y)` before (24.4) [eq:G34]: with entries of `G⁰` at
most `M` and a point `|t| ≤ σ`, `Mσ ≤ 1/16`, the denominator is not zero and the quotient differs
from one by at most `8Mσ`. -/
private lemma cmp_quot {M σ t : ℝ} {g g' g₀ : ℂ} (hσ : 0 ≤ σ) (ht : |t| ≤ σ) (hg : ‖g‖ ≤ M)
    (hg' : ‖g'‖ ≤ M) (h₀ : ‖g₀‖ ≤ M) (hM : M * σ ≤ 1 / 16) :
    1 - (t : ℂ) * (g' - g₀) ≠ 0 ∧
      ‖(1 - (t : ℂ) * (g - g₀)) / (1 - (t : ℂ) * (g' - g₀)) - 1‖ ≤ 8 * (M * σ) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hg
  have key : ∀ a c : ℂ, ‖a‖ ≤ M → ‖c‖ ≤ M → ‖(t : ℂ) * (a - c)‖ ≤ 2 * (M * σ) := by
    intro a c ha hc
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |t| * ‖a - c‖ ≤ σ * (M + M) :=
          mul_le_mul ht ((norm_sub_le _ _).trans (add_le_add ha hc)) (norm_nonneg _) hσ
      _ = 2 * (M * σ) := by ring
  have hq : 1 / 2 ≤ ‖1 - (t : ℂ) * (g' - g₀)‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) ((t : ℂ) * (g' - g₀))
    rw [norm_one] at h1
    linarith [key g' g₀ hg' h₀]
  have hq0 : 1 - (t : ℂ) * (g' - g₀) ≠ 0 := norm_pos_iff.1 (by linarith)
  refine ⟨hq0, ?_⟩
  rw [div_sub_one hq0, norm_div, div_le_iff₀ (by linarith)]
  have h2 : 1 - (t : ℂ) * (g - g₀) - (1 - (t : ℂ) * (g' - g₀)) = (t : ℂ) * (g' - g) := by ring
  rw [h2]
  have h3 := mul_le_mul_of_nonneg_left hq (show 0 ≤ 8 * (M * σ) by positivity)
  linarith [key g' g hg' hg, mul_nonneg hM0 hσ]

/-- A state at the smallness `ε` is a state at every larger one. -/
private lemma cmp_mono {κ ε ε' u h E T σ : ℝ} {Z : Site l → ℝ} {U : Matrix (Site l) (Site l) ℂ}
    {D : Site l → ℝ} {d : RespData l} (hε : 0 < ε) (he : ε ≤ ε')
    (hd : NatState κ ε u h E T σ Z U D d) : NatState κ ε' u h E T σ Z U D d := by
  have hu := hd.scale.base.size
  have hT : 0 ≤ T :=
    (mul_nonneg_iff_of_pos_left hε).1 ((Real.log_nonneg hu).trans hd.scale.log_small)
  exact { hd with
    scale := hd.scale.mono hε he hT
    small := ⟨hd.small.1, hd.small.2.trans (Real.rpow_le_rpow_of_exponent_le hu
      (neg_le_neg (one_div_le_one_div_of_le hε he)))⟩ }

/-- The size of the coefficients in (24.4) [eq:G34]: `|a_x − 1| ≤ u^Cσ`, where `σ` is the size of
the points (`e^{−7P/8}` for the marks), and `a_x = 1` if no point is within scaled distance one. -/
theorem rowCoef_near_one (κ B : ℝ) (hκ : 3 ≤ κ) (hB : 1 ≤ B) : ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧
    ∀ (l : ℕ) [NeZero l] (u h E T σ δ : ℝ) (Z : Site l → ℝ) (U : Matrix (Site l) (Site l) ℂ)
    (D : Site l → ℝ) (o : Site l → Site l), NatScale ε l u h E T →
    LocalGood h (u ^ κ) 0 (u ^ κ) Z → RowPert κ u h T σ U D → 0 ≤ σ → σ ≤ u ^ (-(1 / ε)) →
    δ = labSpace B T → ∀ x : Site l, ‖rowCoef h E δ Z D o x - 1‖ ≤ u ^ C * σ ∧
      ((∀ b, h * torusDist x b ≤ 1 → D b = 0) → rowCoef h E δ Z D o x = 1) := by
  obtain ⟨C, ε, hC, hε, H⟩ := cmp_sizes κ (by linarith)
  refine ⟨C + 1, ε, by positivity, hε, fun l _ u h E T σ δ Z U D o hs hZ hP hσ hσu hδ x => ?_⟩
  obtain ⟨hu, hT, hG, hM, -⟩ := H l u h E T Z hs hZ
  obtain ⟨r, -, -, hr0, hr20, hsq, -⟩ := cmp_delta hB hT hδ
  have hu0 : 0 < u := by linarith
  have hM0 : 0 < u ^ C := Real.rpow_pos_of_pos hu0 C
  rcases cmp_cases h E δ Z D o x with ⟨-, h1⟩ | ⟨b, hDb, hb, h1⟩
  · refine ⟨?_, fun _ => h1⟩
    rw [h1, sub_self, norm_zero]
    exact mul_nonneg (Real.rpow_nonneg hu0.le _) hσ
  · refine ⟨?_, fun h0 => absurd (h0 b (hb.trans ?_)) hDb⟩
    · have h2 := (cmp_quot hσ (hP.point b) (hG x b) (hG (o x) b) (hG b b)
        ((mul_le_mul_of_nonneg_left hσu hM0.le).trans hM)).2
      rw [h1, Real.rpow_add hu0, Real.rpow_one]
      refine h2.trans ?_
      calc 8 * (u ^ C * σ) ≤ u * (u ^ C * σ) :=
            mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hM0.le hσ)
        _ = u ^ C * u * σ := by ring
    · rw [hsq]
      have := pow_le_pow_left₀ hr0.le hr20 2
      linarith

/-- The three cases in the proof of (24.4) [eq:G34], for one column: if (24.5) [eq:G36] holds with
error `e` for the row `x` and every row within `3√δ` of `x`, then `G(x, y) = a_xG(o(x), y)` up to
`2e + e^{17T}δ^{1/4}`. -/
private lemma cmp_row (κ B : ℝ) (hκ : 0 ≤ κ) (hB : 1 ≤ B) : ∃ ε : ℝ, 0 < ε ∧
    ∀ (l : ℕ) [NeZero l] (u h E T σ δ e : ℝ) (Z : Site l → ℝ) (U : Matrix (Site l) (Site l) ℂ)
    (D : Site l → ℝ) (d : RespData l) (o : Site l → Site l), NatState κ ε u h E T σ Z U D d →
    δ = labSpace B T → h ≤ δ ^ 2 → LabelMap h δ o → ∀ x y : Site l,
    (∀ x' b : Site l, h * torusDist x x' ≤ 3 * Real.sqrt δ →
      h * torusDist x b ≤ 4 * δ ^ (1 / 4 : ℝ) →
      (∀ b', h * torusDist x b' ≤ 4 * δ ^ (1 / 4 : ℝ) → D b' ≠ 0 → b' = b) →
        ‖d.G x y - d.G x' y + (D b : ℂ) * (natG0 h E Z x b - natG0 h E Z x' b) * d.G b y‖ ≤ e) →
      ‖d.G x y - rowCoef h E δ Z D o x * d.G (o x) y‖ ≤
        2 * e + Real.exp (17 * T) * δ ^ (1 / 4 : ℝ) := by
  obtain ⟨C, ε, hC, hε, H⟩ := cmp_sizes κ hκ
  refine ⟨ε, hε, fun l _ u h E T σ δ e Z U D d o hd hδ hh ho x y K => ?_⟩
  obtain ⟨hu, hT, hG, hM, hN⟩ := H l u h E T Z hd.scale hd.native
  obtain ⟨r, hr, -, hr0, hr20, hsq, hr4⟩ := cmp_delta hB hT hδ
  have hh0 := hd.scale.base.mesh.1
  have hu0 : 0 < u := by linarith
  have hσ := hd.small.1
  have hMσ : u ^ C * σ ≤ 1 / 16 :=
    (mul_le_mul_of_nonneg_left hd.small.2 (Real.rpow_nonneg hu0.le _)).trans hM
  have hr2 : r ^ 2 ≤ r / 20 := by
    have := mul_le_mul_of_nonneg_left hr20 hr0.le
    linarith [sq r]
  have hr42 : r ^ 4 ≤ r ^ 2 := pow_le_pow_of_le_one hr0.le (by linarith) (by norm_num)
  have hox : h * torusDist x (o x) ≤ 3 * r ^ 4 := hr4 ▸ ho.near hh x
  rw [hsq, ← hr] at K
  rw [← hr]
  have hox2 : h * torusDist x (o x) ≤ 3 * r ^ 2 := by linarith
  have huniq : ∀ b, D b ≠ 0 → h * torusDist x b ≤ 4 * r →
      ∀ b', h * torusDist x b' ≤ 4 * r → D b' ≠ 0 → b' = b := by
    intro b hDb hb b' hb' h0
    refine (hd.pert.apart b b' hDb h0 ?_).symm
    have h3 : (torusDist b b' : ℝ) ≤ torusDist x b + torusDist x b' := by
      exact_mod_cast cmp_dist x b b'
    have h4 := mul_le_mul_of_nonneg_left h3 hh0.le
    linarith
  have hx0 : h * torusDist x x ≤ 4 * r := by
    have : torusDist x x = 0 := by simp [torusDist, cyclicDist]
    rw [this, Nat.cast_zero, mul_zero]
    positivity
  have hEr : 0 ≤ Real.exp (17 * T) * r := by positivity
  rcases cmp_cases h E δ Z D o x with ⟨h0, h1⟩ | ⟨b, hDb, hb, h1⟩
  · rw [h1, one_mul]
    rw [hsq] at h0
    by_cases hp : ∃ b, D b ≠ 0 ∧ h * torusDist x b ≤ 4 * r
    · obtain ⟨b, hDb, hb⟩ := hp
      have k1 := K (o x) b hox2 hb (huniq b hDb hb)
      have k2 : 2 * r ^ 2 < h * torusDist x b := by
        by_contra h2
        exact hDb (h0 b (not_lt.1 h2))
      have k3 := hN r hr0 hr20 x (o x) b hox k2
      have hcap : ‖d.G b y‖ ≤ 2 * Real.exp T :=
        (le_add_of_nonneg_right (one_div_pos.2 (hd.root.2.2 b)).le).trans (hd.cap b y)
      have hσ1 : |D b| ≤ 1 := (hd.pert.point b).trans (hd.small.2.trans
        (Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
          (neg_nonpos.2 (one_div_pos.2 hε).le)))
      have k4 : ‖(D b : ℂ) * (natG0 h E Z x b - natG0 h E Z (o x) b) * d.G b y‖ ≤
          Real.exp (17 * T) * r := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h2 : 2 * Real.exp T * Real.exp T ≤ Real.exp (17 * T) := by
          have h3 : (2 : ℝ) ≤ Real.exp T := by linarith [Real.add_one_le_exp T]
          calc 2 * Real.exp T * Real.exp T ≤ Real.exp T * Real.exp T * Real.exp T := by gcongr
            _ = Real.exp (3 * T) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
            _ ≤ Real.exp (17 * T) := Real.exp_le_exp.2 (by linarith)
        calc |D b| * ‖natG0 h E Z x b - natG0 h E Z (o x) b‖ * ‖d.G b y‖
            ≤ 1 * (Real.exp T * r ^ 2) * (2 * Real.exp T) := by gcongr
          _ = 2 * Real.exp T * Real.exp T * r ^ 2 := by ring
          _ ≤ Real.exp (17 * T) * r := by
            refine mul_le_mul h2 (by linarith) (by positivity) (by positivity)
      have he : 0 ≤ e := (norm_nonneg _).trans k1
      have k5 := norm_sub_le (d.G x y - d.G (o x) y +
        (D b : ℂ) * (natG0 h E Z x b - natG0 h E Z (o x) b) * d.G b y)
        ((D b : ℂ) * (natG0 h E Z x b - natG0 h E Z (o x) b) * d.G b y)
      rw [add_sub_cancel_right] at k5
      linarith
    · have hD : ∀ b, h * torusDist x b ≤ 4 * r → D b = 0 := fun b hb => by
        by_contra h2
        exact hp ⟨b, h2, hb⟩
      have k1 := K (o x) x hox2 hx0 fun b' hb' h2 => absurd (hD b' hb') h2
      rw [hD x hx0, Complex.ofReal_zero, zero_mul, zero_mul, add_zero] at k1
      have he : 0 ≤ e := (norm_nonneg _).trans k1
      linarith
  · rw [hsq] at hb
    have hb4 : h * torusDist x b ≤ 4 * r := by linarith
    have k1 := K b b (by linarith [sq_nonneg r]) hb4 (huniq b hDb hb4)
    have k2 := K (o x) b hox2 hb4 (huniq b hDb hb4)
    obtain ⟨q0, q1⟩ := cmp_quot hσ (hd.pert.point b) (hG x b) (hG (o x) b) (hG b b) hMσ
    rw [← h1] at q1
    obtain ⟨a, ha⟩ : ∃ a, a = rowCoef h E δ Z D o x := ⟨_, rfl⟩
    rw [← ha] at q1 h1 ⊢
    obtain ⟨p, hp⟩ : ∃ p, p = 1 - (D b : ℂ) * (natG0 h E Z x b - natG0 h E Z b b) := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, q = 1 - (D b : ℂ) * (natG0 h E Z (o x) b - natG0 h E Z b b) := ⟨_, rfl⟩
    have hpq : a * q = p := by rw [h1, hp, hq, div_mul_cancel₀ _ q0]
    obtain ⟨e₁, he₁⟩ : ∃ e₁, e₁ = d.G x y - d.G b y +
      (D b : ℂ) * (natG0 h E Z x b - natG0 h E Z b b) * d.G b y := ⟨_, rfl⟩
    obtain ⟨e₂, he₂⟩ : ∃ e₂, e₂ = d.G x y - d.G (o x) y +
      (D b : ℂ) * (natG0 h E Z x b - natG0 h E Z (o x) b) * d.G b y := ⟨_, rfl⟩
    have hid : d.G x y - a * d.G (o x) y = -(a - 1) * e₁ + a * e₂ := by
      rw [hp, hq] at hpq
      rw [he₁, he₂]
      linear_combination (-d.G b y) * hpq
    rw [← he₁] at k1
    rw [← he₂] at k2
    have ha1 : ‖a - 1‖ ≤ 1 / 2 := by linarith
    have ha2 : ‖a‖ ≤ 3 / 2 := by
      have := norm_add_le (a - 1) 1
      rw [sub_add_cancel, norm_one] at this
      linarith
    rw [hid]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_neg]
    have m1 := mul_le_mul ha1 k1 (norm_nonneg _) (by norm_num)
    have m2 := mul_le_mul ha2 k2 (norm_nonneg _) (by norm_num)
    linarith

/-- (24.4) [eq:G34] at the accuracy `e^{−AT}` for `B ≥ 4(A + 18)`: for distant columns
`G(x, y) = a_xG(o(x), y) + O(e^{−AT})`, and for all columns the error is at most `u^C`. -/
theorem natRow_ratio (κ A B : ℝ) (hκ : 3 ≤ κ) (hA : 0 ≤ A) (hB : 4 * (A + 18) ≤ B) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧
    ∀ (l : ℕ) [NeZero l] (u h E T σ δ : ℝ) (Z : Site l → ℝ) (U : Matrix (Site l) (Site l) ℂ)
    (D : Site l → ℝ) (d : RespData l) (o : Site l → Site l), NatState κ ε u h E T σ Z U D d →
    δ = labSpace B T → h ≤ δ ^ 2 → LabelMap h δ o → ∀ x y : Site l,
      (10 * δ ^ (1 / 8 : ℝ) < h * torusDist x y →
        ‖d.G x y - rowCoef h E δ Z D o x * d.G (o x) y‖ ≤ Real.exp (-(A * T))) ∧
      ‖d.G x y - rowCoef h E δ Z D o x * d.G (o x) y‖ ≤ u ^ C := by
  have hB1 : 1 ≤ B := by linarith
  obtain ⟨C, ε₀, hC, h₀, H₀⟩ := cmp_sizes κ (by linarith)
  obtain ⟨ε₁, h₁, H₁⟩ := cmp_row κ B (by linarith) hB1
  obtain ⟨ε₂, h₂, H₂⟩ := natRow_diff κ B hκ hB1
  obtain ⟨ε₃, h₃, H₃⟩ := natRow_diff_all κ B hκ hB1
  have hε : 0 < min (min ε₀ ε₁) (min ε₂ ε₃) := lt_min (lt_min h₀ h₁) (lt_min h₂ h₃)
  refine ⟨C + 1, _, by positivity, hε, fun l _ u h E T σ δ Z U D d o hd hδ hh ho x y => ?_⟩
  have d₀ := cmp_mono hε ((min_le_left _ _).trans (min_le_left _ _)) hd
  have d₁ := cmp_mono hε ((min_le_left _ _).trans (min_le_right _ _)) hd
  have d₂ := cmp_mono hε ((min_le_right _ _).trans (min_le_left _ _)) hd
  have d₃ := cmp_mono hε ((min_le_right _ _).trans (min_le_right _ _)) hd
  obtain ⟨hu, hT, hG, -, -⟩ := H₀ l u h E T Z d₀.scale d₀.native
  obtain ⟨r, hr, hre, -, -, -, -⟩ := cmp_delta hB1 hT hδ
  have hu0 : 0 < u := by linarith
  have hE : 3 * (Real.exp (17 * T) * δ ^ (1 / 4 : ℝ)) ≤ Real.exp (-(A * T)) := by
    have h3 : (3 : ℝ) ≤ Real.exp T := by linarith [Real.add_one_le_exp T]
    have h4 := mul_le_mul_of_nonneg_right hB (show 0 ≤ T by linarith)
    rw [← hr, hre]
    calc 3 * (Real.exp (17 * T) * Real.exp (-(B * T) / 4))
        ≤ Real.exp T * (Real.exp (17 * T) * Real.exp (-(B * T) / 4)) := by gcongr
      _ = Real.exp (T + (17 * T + -(B * T) / 4)) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ Real.exp (-(A * T)) := Real.exp_le_exp.2 (by linarith)
  refine ⟨fun hy => ?_, ?_⟩
  · refine (H₁ l u h E T σ δ _ Z U D d o d₁ hδ hh ho x y fun x' b hx hb hD =>
      H₂ l u h E T σ δ Z U D d d₂ hδ hh x x' y b hx hy hb hD).trans ?_
    linarith
  · have hE1 : Real.exp (-(A * T)) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hA (by linarith)))
    have hM : 1 ≤ u ^ C := Real.one_le_rpow (by linarith) hC.le
    refine (H₁ l u h E T σ δ (2 * u ^ C + Real.exp (17 * T) * δ ^ (1 / 4 : ℝ)) Z U D d o d₁ hδ hh
      ho x y fun x' b hx hb hD => ?_).trans ?_
    · have k1 := H₃ l u h E T σ δ Z U D d d₃ hδ hh x x' y b hx hb hD
      have k2 := (norm_sub_le (natG0 h E Z x y) (natG0 h E Z x' y)).trans
        (add_le_add (hG x y) (hG x' y))
      have k3 := norm_add_le (d.G x y - d.G x' y - (natG0 h E Z x y - natG0 h E Z x' y) +
        (D b : ℂ) * (natG0 h E Z x b - natG0 h E Z x' b) * d.G b y)
        (natG0 h E Z x y - natG0 h E Z x' y)
      refine (congrArg norm (by ring)).trans_le (k3.trans ?_)
      linarith
    · rw [Real.rpow_add hu0, Real.rpow_one]
      have h5 := mul_le_mul_of_nonneg_left hu (zero_le_one.trans hM)
      linarith

/-- The hopping matrix is symmetric. -/
private lemma cmp_hop : (Anderson2D.hopping l)ᵀ = Anderson2D.hopping l := by
  ext a b
  have h₁ : ∀ e : Site l, (a = b + e) ↔ (b = a - e) := fun e => by
    constructor <;> rintro rfl <;> abel
  have h₂ : ∀ e : Site l, (a = b - e) ↔ (b = a + e) := fun e => by
    constructor <;> rintro rfl <;> abel
  simp only [transpose_apply, Anderson2D.hopping, of_apply, h₁, h₂]
  ring

/-- The kernel `G` of a state is symmetric; the operator is real symmetric. -/
private lemma cmp_symm {κ ε u h E T σ : ℝ} {Z : Site l → ℝ} {U : Matrix (Site l) (Site l) ℂ}
    {D : Site l → ℝ} {d : RespData l} (hd : NatState κ ε u h E T σ Z U D d) (x y : Site l) :
    d.G x y = d.G y x := by
  have hU : Uᵀ = U := by
    ext a b
    have h1 := hd.pert.real.1.apply a b
    rw [transpose_apply, ← h1]
    exact (Complex.conj_eq_iff_im.2 (hd.pert.real.2 b a)).symm
  have hG : (d.G)ᵀ = d.G := by
    rw [hd.res, transpose_nonsing_inv]
    simp only [fieldPencil, respHam, transpose_sub, transpose_add, transpose_smul, transpose_one,
      diagonal_transpose, cmp_hop, hU]
  exact congrFun (congrFun hG y) x

/-- The third line of (15.2) [eq:labels] with `b_* = C_b log u`: the comparison at both ends by
symmetry gives `|G(x, z)| ≤ u^{C_b}(1 + |G(o(x), o(z))|)`. -/
theorem natRow_entry (κ B : ℝ) (hκ : 3 ≤ κ) (hB : 72 ≤ B) : ∃ Cb ε : ℝ, 0 < Cb ∧ 0 < ε ∧
    ∀ (l : ℕ) [NeZero l] (u h E T σ δ : ℝ) (Z : Site l → ℝ) (U : Matrix (Site l) (Site l) ℂ)
    (D : Site l → ℝ) (d : RespData l) (o : Site l → Site l), NatState κ ε u h E T σ Z U D d →
    δ = labSpace B T → LabelMap h δ o → ∀ x z : Site l,
      ‖d.G x z‖ ≤ u ^ Cb * (1 + ‖d.G (o x) (o z)‖) := by
  obtain ⟨C₁, ε₁, hC₁, h₁, H₁⟩ := rowCoef_near_one κ B hκ (by linarith)
  obtain ⟨C, ε₂, hC, h₂, H₂⟩ := natRow_ratio κ 0 B hκ le_rfl (by linarith)
  have h₃ : 0 < 1 / (C₁ + 4) := by positivity
  have hε : 0 < min (min ε₁ ε₂) (1 / (C₁ + 4)) := lt_min (lt_min h₁ h₂) h₃
  refine ⟨C + 1, _, by positivity, hε, fun l _ u h E T σ δ Z U D d o hd hδ ho x z => ?_⟩
  have d₁ := cmp_mono hε ((min_le_left _ _).trans (min_le_left _ _)) hd
  have d₂ := cmp_mono hε ((min_le_left _ _).trans (min_le_right _ _)) hd
  have d₃ := cmp_mono hε (min_le_right _ _) hd
  have hu : C₁ + 4 ≤ u := by
    have := d₃.scale.large
    rwa [one_div_one_div] at this
  have hu4 : 4 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  rcases lt_or_ge (δ ^ 2) h with hh | hh
  · rw [ho.all hh, id, id]
    have h1 : 1 ≤ u ^ (C + 1) := Real.one_le_rpow hu1 (by positivity)
    have h2 := norm_nonneg (d.G x z)
    have h3 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 1 + ‖d.G x z‖ by positivity)
    linarith
  · have hcoef : ∀ w, ‖rowCoef h E δ Z D o w‖ ≤ 3 / 2 := fun w => by
      have h1 := (H₁ l u h E T σ δ Z U D o d₁.scale d₁.native d₁.pert d₁.small.1 d₁.small.2 hδ w).1
      have h2 : u ^ C₁ * σ ≤ 1 / 2 := by
        have h3 := d₃.small.2
        rw [one_div_one_div] at h3
        refine (mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hu0.le _)).trans ?_
        rw [← Real.rpow_add hu0]
        have h4 : u ^ (C₁ + -(C₁ + 4)) ≤ u ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
        rw [Real.rpow_neg_one] at h4
        rw [one_div]
        exact h4.trans (inv_anti₀ (by norm_num) (by linarith))
      have h5 := norm_add_le (rowCoef h E δ Z D o w - 1) 1
      rw [sub_add_cancel, norm_one] at h5
      linarith
    have hrow : ∀ w v, ‖d.G w v‖ ≤ 3 / 2 * ‖d.G (o w) v‖ + u ^ C := fun w v => by
      have h1 := (H₂ l u h E T σ δ Z U D d o d₂ hδ hh ho w v).2
      have h2 := norm_add_le (d.G w v - rowCoef h E δ Z D o w * d.G (o w) v)
        (rowCoef h E δ Z D o w * d.G (o w) v)
      rw [sub_add_cancel, norm_mul] at h2
      have h3 := mul_le_mul_of_nonneg_right (hcoef w) (norm_nonneg (d.G (o w) v))
      linarith
    have k1 := hrow x z
    have k2 := hrow z (o x)
    rw [cmp_symm hd z (o x), cmp_symm hd (o z) (o x)] at k2
    obtain ⟨g, hg⟩ : ∃ g, g = ‖d.G (o x) (o z)‖ := ⟨_, rfl⟩
    rw [← hg] at k2 ⊢
    have hg0 : 0 ≤ g := hg ▸ norm_nonneg _
    have hK : 1 ≤ u ^ C := Real.one_le_rpow hu1 hC.le
    rw [Real.rpow_add hu0, Real.rpow_one]
    obtain ⟨K, hK'⟩ : ∃ K, K = u ^ C := ⟨_, rfl⟩
    rw [← hK'] at k1 k2 hK ⊢
    calc ‖d.G x z‖ ≤ 9 / 4 * g + 5 / 2 * K := by linarith
      _ ≤ K * 4 * (1 + g) := by linarith [mul_le_mul_of_nonneg_right hK hg0]
      _ ≤ K * u * (1 + g) := by gcongr

end AndersonEdge
