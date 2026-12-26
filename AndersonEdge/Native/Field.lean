module

public import AndersonEdge.Leg.Record
public import AndersonEdge.Native.Compare

/-!
# The field at a site and at its label

§24.1 [sub:native-legs-1]: Ward's identity for one row, the area of the omitted strip, and the
first line of (15.2) [eq:labels].
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Spatial

noncomputable section

namespace AndersonEdge

/-- The first identity after (24.5) [eq:G36]: `y_x = β∑_y y_y|G(x, y)|²` at a positive root of a
real symmetric operator. -/
theorem natField_ward {l : ℕ} [NeZero l] {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} {d : RespData l}
    (hH : RealSym H) (hβ : 0 < d.β) (hν : IsPositiveRoot H E d.β d.ν)
    (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) (x : Site l) :
    d.y x = d.β * ∑ y, d.y y * ‖d.G x y‖ ^ 2 := by
  have hinv : (H - diagonal fun z => (E : ℂ) + (d.β : ℂ) * d.ν z) * d.G = 1 := by
    rw [← root_pencil_eq, hG]
    exact mul_nonsing_inv _ hν.1
  have e1 : (d.G x x).im = d.y x := by rw [RespData.y, hν.2.1 x, hG]
  rw [← e1, Ward.weighted_row hH.1 hinv x, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have e2 : ((E : ℂ) + (d.β : ℂ) * d.ν y).im = d.β * d.y y := by
    rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul, RespData.y]
  rw [e2, mul_assoc]

/-- The sites of one cycle within distance `n` are at most `2n + 1`. -/
private lemma field_cycle_card {l : ℕ} [NeZero l] (a : ZMod l) (n : ℕ) :
    (Finset.univ.filter fun b => cyclicDist a b ≤ n).card ≤ 2 * n + 1 := by
  have hs : (Finset.univ.filter fun b => cyclicDist a b ≤ n) ⊆
      (Finset.Icc (-(n : ℤ)) n).image fun k : ℤ => a + (k : ZMod l) := by
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    rw [Finset.mem_image]
    rcases min_le_iff.1 hb with h1 | h1
    · refine ⟨-((a - b).val : ℤ), by rw [Finset.mem_Icc]; omega, ?_⟩
      push_cast
      rw [ZMod.natCast_zmod_val]
      ring
    · refine ⟨((b - a).val : ℤ), by rw [Finset.mem_Icc]; omega, ?_⟩
      push_cast
      rw [ZMod.natCast_zmod_val]
      ring
  refine (Finset.card_le_card hs).trans (Finset.card_image_le.trans ?_)
  rw [Int.card_Icc]
  omega

/-- The sites of the torus within distance `n` are at most `(2n + 1)²`. -/
private lemma field_disc_card {l : ℕ} [NeZero l] (x : Site l) (n : ℕ) :
    (Finset.univ.filter fun y => torusDist x y ≤ n).card ≤ (2 * n + 1) ^ 2 := by
  have hs : (Finset.univ.filter fun y => torusDist x y ≤ n) ⊆
      (Finset.univ.filter fun b => cyclicDist x.1 b ≤ n) ×ˢ
        (Finset.univ.filter fun b => cyclicDist x.2 b ≤ n) := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, torusDist, max_le_iff] at hy
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hy
  refine (Finset.card_le_card hs).trans ?_
  rw [Finset.card_product, sq]
  exact Nat.mul_le_mul (field_cycle_card _ _) (field_cycle_card _ _)

/-- The scaled area of the strip `h|x − y| ≤ r` in §24.1 [sub:native-legs-1]. -/
theorem natStrip_area {l : ℕ} [NeZero l] {h r : ℝ} (hh : 0 < h) (hr : 0 ≤ r) (x : Site l) :
    h ^ 2 * ((Finset.univ.filter fun y => h * torusDist x y ≤ r).card : ℝ) ≤ (2 * r + h) ^ 2 := by
  obtain ⟨n, hn⟩ : ∃ n, n = ⌊r / h⌋₊ := ⟨_, rfl⟩
  have hnr : (n : ℝ) * h ≤ r :=
    (le_div_iff₀ hh).1 (hn ▸ Nat.floor_le (div_nonneg hr hh.le))
  have hs : (Finset.univ.filter fun y => h * torusDist x y ≤ r) ⊆
      (Finset.univ.filter fun y => torusDist x y ≤ n) := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rw [hn]
    exact Nat.le_floor ((le_div_iff₀ hh).2 (by rwa [mul_comm]))
  have hc : ((Finset.univ.filter fun y => h * torusDist x y ≤ r).card : ℝ) ≤
      (2 * n + 1) ^ 2 := by
    exact_mod_cast (Finset.card_le_card hs).trans (field_disc_card x n)
  have h0 : 0 ≤ h * (2 * (n : ℝ) + 1) := mul_nonneg hh.le (by positivity)
  calc h ^ 2 * ((Finset.univ.filter fun y => h * torusDist x y ≤ r).card : ℝ)
      ≤ h ^ 2 * (2 * n + 1) ^ 2 := mul_le_mul_of_nonneg_left hc (sq_nonneg h)
    _ = (h * (2 * n + 1)) ^ 2 := by ring
    _ ≤ (2 * r + h) ^ 2 := pow_le_pow_left₀ h0 (by linarith) 2

/-- A state at the smallness `ε` is a state at every larger one. -/
private lemma field_mono {l : ℕ} [NeZero l] {κ ε ε' u h E T σ : ℝ} {Z : Site l → ℝ}
    {U : Matrix (Site l) (Site l) ℂ} {D : Site l → ℝ} {d : RespData l} (hε : 0 < ε)
    (he : ε ≤ ε') (hd : NatState κ ε u h E T σ Z U D d) : NatState κ ε' u h E T σ Z U D d := by
  have hu : 1 ≤ u := hd.scale.base.size
  have hT : 0 ≤ T := by
    have h1 := (Real.log_nonneg hu).trans hd.scale.log_small
    exact nonneg_of_mul_nonneg_right h1 hε
  exact { hd with
    scale := hd.scale.mono hε he hT
    small := ⟨hd.small.1, hd.small.2.trans (Real.rpow_le_rpow_of_exponent_le hu
      (neg_le_neg (one_div_le_one_div_of_le hε he)))⟩ }

/-- The sizes of §24.1 [sub:native-legs-1] used for the field: `u ≥ 16`, `T ≥ 16`, and the
coefficients of (24.4) [eq:G34] satisfy `|a_x − 1| ≤ u⁻⁴`. -/
private lemma field_coef (κ B : ℝ) (hκ : 3 ≤ κ) (hB : 1 ≤ B) : ∃ ε : ℝ, 0 < ε ∧
    ∀ (l : ℕ) [NeZero l] (u h E T σ δ : ℝ) (Z : Site l → ℝ) (U : Matrix (Site l) (Site l) ℂ)
    (D : Site l → ℝ) (d : RespData l) (o : Site l → Site l), NatState κ ε u h E T σ Z U D d →
    δ = labSpace B T → 16 ≤ u ∧ 16 ≤ T ∧ ∀ x, ‖rowCoef h E δ Z D o x - 1‖ ≤ (u ^ 4)⁻¹ := by
  obtain ⟨C, ε₀, hC, h₀, H⟩ := rowCoef_near_one κ B hκ hB
  have h₁ : 0 < 1 / (C + 4) := by positivity
  have hε : 0 < min ε₀ (min (1 / (C + 4)) (1 / 16)) := lt_min h₀ (lt_min h₁ (by norm_num))
  refine ⟨_, hε, fun l _ u h E T σ δ Z U D d o hd hδ => ?_⟩
  have d₀ := field_mono hε (min_le_left _ _) hd
  have d₁ := field_mono hε ((min_le_right _ _).trans (min_le_left _ _)) hd
  have d₂ := field_mono hε ((min_le_right _ _).trans (min_le_right _ _)) hd
  have hu : 16 ≤ u := by
    have := d₂.scale.large
    rwa [one_div_one_div] at this
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hΛ : 1 ≤ Real.log u := by
    rw [Real.le_log_iff_exp_le hu0]
    linarith [Real.exp_one_lt_d9]
  have hT : 16 ≤ T := by linarith [d₂.scale.log_small]
  refine ⟨hu, hT, fun x => ?_⟩
  have h1 := (H l u h E T σ δ Z U D o d₀.scale d₀.native d₀.pert d₀.small.1 d₀.small.2 hδ x).1
  have h2 := d₁.small.2
  rw [one_div_one_div] at h2
  refine h1.trans ((mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hu0.le _)).trans_eq ?_)
  rw [← Real.rpow_add hu0, show C + -(C + 4) = -4 by ring, Real.rpow_neg hu0.le]
  norm_num

/-- The field after (24.5) [eq:G36]: `y_x = |a_x|²y_{o(x)}(1 + O(e^{−A'T}))` with `A' = A − 17`,
from the strip and the distant columns. -/
theorem natField_compare (κ A B : ℝ) (hκ : 3 ≤ κ) (hA : 17 ≤ A) (hB : 4 * (A + 18) ≤ B) :
    ∃ ε : ℝ, 0 < ε ∧
    ∀ (l : ℕ) [NeZero l] (u h E T σ δ : ℝ) (Z : Site l → ℝ) (U : Matrix (Site l) (Site l) ℂ)
    (D : Site l → ℝ) (d : RespData l) (o : Site l → Site l), NatState κ ε u h E T σ Z U D d →
    δ = labSpace B T → h ≤ δ ^ 2 → LabelMap h δ o → ∀ x : Site l,
      |d.y x - ‖rowCoef h E δ Z D o x‖ ^ 2 * d.y (o x)| ≤
        Real.exp (-((A - 17) * T)) * d.y (o x) := by
  obtain ⟨_, ε₁, _, h₁, H₁⟩ := natRow_ratio κ A B hκ (by linarith) hB
  obtain ⟨ε₂, h₂, H₂⟩ := field_coef κ B hκ (by linarith)
  have hε : 0 < min ε₁ ε₂ := lt_min h₁ h₂
  refine ⟨_, hε, fun l _ u h E T σ δ Z U D d o hd hδ hh ho x => ?_⟩
  have d₁ := field_mono hε (min_le_left _ _) hd
  have d₂ := field_mono hε (min_le_right _ _) hd
  obtain ⟨hu, hT, ha1⟩ := H₂ l u h E T σ δ Z U D d o d₂ hδ
  have hu0 : 0 < u := by linarith
  have hh0 : 0 < h := hd.scale.base.mesh.1
  have hT0 : 0 ≤ T := by linarith
  have hBT : 0 ≤ B * T := mul_nonneg (by linarith) hT0
  have hβ : 0 < d.β := hd.width.1
  obtain ⟨a, ha⟩ : ∃ a, a = rowCoef h E δ Z D o x := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = Real.exp T := ⟨_, rfl⟩
  have hw0 : 0 < w := hw ▸ Real.exp_pos T
  have hw17 : 17 ≤ w := by rw [hw]; linarith [Real.add_one_le_exp T]
  have ha32 : ‖a‖ ≤ 3 / 2 := by
    have h3 : (u ^ 4)⁻¹ ≤ 1 / 2 := by
      rw [one_div]
      exact inv_anti₀ (by norm_num)
        ((by linarith : (2 : ℝ) ≤ u).trans (le_self_pow₀ (by linarith) (by norm_num)))
    have h4 := norm_add_le (a - 1) 1
    rw [sub_add_cancel, norm_one] at h4
    linarith [ha ▸ ha1 x]
  -- the Ward identity at `x` and at its label
  have hH : RealSym (respHam Z + U + diagonal fun x => ((D x : ℝ) : ℂ)) := by
    have hD : ∀ V : Site l → ℝ, RealSym (diagonal fun x => ((V x : ℝ) : ℂ)) := fun V =>
      ⟨isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (V x)),
        fun a b => by rw [diagonal_apply]; split_ifs <;> simp⟩
    have hadd : ∀ P Q : Matrix (Site l) (Site l) ℂ, RealSym P → RealSym Q → RealSym (P + Q) :=
      fun P Q hP hQ => ⟨hP.1.add hQ.1, fun a b => by
        rw [Matrix.add_apply, Complex.add_im, hP.2, hQ.2, add_zero]⟩
    exact hadd _ _ (hadd _ _ (hadd _ _ Probe.realSym_hopping (hD Z)) hd.pert.real) (hD D)
  have hW := fun z => natField_ward hH hβ hd.root hd.res z
  have hy : ∀ z, 0 < d.y z := fun z => hd.root.2.2 z
  have hG : ∀ z z', ‖d.G z z'‖ ≤ 2 * w := fun z z' => by
    have := (one_div_pos.2 (hy z)).le
    linarith [hd.cap z z']
  have hyw : ∀ z, d.y z ≤ 2 * w := fun z => by
    have h3 : d.y z = (d.G z z).im := by rw [RespData.y, hd.root.2.1 z, hd.res]
    rw [h3]
    exact (Complex.im_le_norm _).trans (hG z z)
  have hyo : w⁻¹ / 2 ≤ d.y (o x) := by
    have h3 : (d.y (o x))⁻¹ ≤ 2 * w := by
      rw [← one_div]
      linarith [hd.cap (o x) (o x), norm_nonneg (d.G (o x) (o x))]
    have h4 := inv_anti₀ (inv_pos.2 (hy (o x))) h3
    rw [inv_inv, mul_inv] at h4
    linarith
  -- the terms of the difference of the two Ward sums
  obtain ⟨f, hf⟩ : ∃ f : Site l → ℝ, f = fun y =>
      d.y y * (‖d.G x y‖ ^ 2 - ‖a * d.G (o x) y‖ ^ 2) := ⟨_, rfl⟩
  have hdiff : d.y x - ‖a‖ ^ 2 * d.y (o x) = d.β * ∑ y, f y := by
    rw [hW x, hW (o x), Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [hf, norm_mul]
    ring
  have hfa : ∀ y, |f y| = d.y y * |‖d.G x y‖ ^ 2 - ‖a * d.G (o x) y‖ ^ 2| := fun y => by
    simp only [hf]
    rw [abs_mul, abs_of_pos (hy y)]
  have hag : ∀ y, ‖a * d.G (o x) y‖ ≤ 3 * w := fun y => by
    rw [norm_mul]
    calc ‖a‖ * ‖d.G (o x) y‖ ≤ 3 / 2 * (2 * w) :=
          mul_le_mul ha32 (hG _ _) (norm_nonneg _) (by norm_num)
      _ = 3 * w := by ring
  have hnear : ∀ y, |f y| ≤ 18 * w ^ 3 := fun y => by
    rw [hfa]
    have h3 : |‖d.G x y‖ ^ 2 - ‖a * d.G (o x) y‖ ^ 2| ≤ 9 * w ^ 2 := by
      refine abs_sub_le_of_nonneg_of_le (sq_nonneg _) ?_ (sq_nonneg _) ?_
      · have := pow_le_pow_left₀ (norm_nonneg _) (hG x y) 2
        linarith [sq_nonneg w]
      · have := pow_le_pow_left₀ (norm_nonneg _) (hag y) 2
        linarith
    calc d.y y * |‖d.G x y‖ ^ 2 - ‖a * d.G (o x) y‖ ^ 2| ≤ 2 * w * (9 * w ^ 2) :=
          mul_le_mul (hyw y) h3 (abs_nonneg _) (by positivity)
      _ = 18 * w ^ 3 := by ring
  have hfar : ∀ y, 10 * δ ^ (1 / 8 : ℝ) < h * torusDist x y →
      |f y| ≤ 10 * w ^ 2 * Real.exp (-(A * T)) := fun y hy' => by
    rw [hfa]
    have h3 := ha ▸ (H₁ l u h E T σ δ Z U D d o d₁ hδ hh ho x y).1 hy'
    have h4 : |‖d.G x y‖ ^ 2 - ‖a * d.G (o x) y‖ ^ 2| ≤ Real.exp (-(A * T)) * (5 * w) := by
      rw [sq_sub_sq, abs_mul, mul_comm, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      refine mul_le_mul ((abs_norm_sub_norm_le _ _).trans h3) ?_
        (add_nonneg (norm_nonneg _) (norm_nonneg _)) (Real.exp_pos _).le
      linarith [hG x y, hag y]
    calc d.y y * |‖d.G x y‖ ^ 2 - ‖a * d.G (o x) y‖ ^ 2|
        ≤ 2 * w * (Real.exp (-(A * T)) * (5 * w)) :=
          mul_le_mul (hyw y) h4 (abs_nonneg _) (by positivity)
      _ = 10 * w ^ 2 * Real.exp (-(A * T)) := by ring
  -- the strip
  obtain ⟨S, hS⟩ : ∃ S, S = Finset.univ.filter fun y =>
      h * torusDist x y ≤ 10 * δ ^ (1 / 8 : ℝ) := ⟨_, rfl⟩
  have e8 : δ ^ (1 / 8 : ℝ) = Real.exp (-(B * T) / 8) := by
    rw [hδ, labSpace, ← Real.exp_mul]
    ring_nf
  have hs0 : 0 < Real.exp (-(B * T) / 8) := Real.exp_pos _
  have hhs : h ≤ Real.exp (-(B * T) / 8) := by
    refine hh.trans ?_
    rw [hδ, labSpace, ← Real.exp_natCast_mul]
    exact Real.exp_le_exp.2 (by push_cast; linarith)
  have hcard : h ^ 2 * (S.card : ℝ) ≤ 441 * Real.exp (-(B * T) / 4) := by
    have h3 := natStrip_area hh0 (r := 10 * δ ^ (1 / 8 : ℝ))
      (by rw [e8]; positivity) x
    rw [← hS, e8] at h3
    have h4 : (2 * (10 * Real.exp (-(B * T) / 8)) + h) ^ 2 ≤
        (21 * Real.exp (-(B * T) / 8)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h5 : Real.exp (-(B * T) / 8) ^ 2 = Real.exp (-(B * T) / 4) := by
      rw [← Real.exp_natCast_mul]
      push_cast
      ring_nf
    rw [mul_pow, h5] at h4
    linarith
  have hβu : d.β ≤ h ^ 2 / u := hd.width.2
  have hstrip : d.β * ∑ y ∈ S, |f y| ≤
      7938 * Real.exp (-(B * T) / 4) * w ^ 3 / u := by
    have h3 : ∑ y ∈ S, |f y| ≤ S.card * (18 * w ^ 3) := by
      rw [← nsmul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ fun y _ => hnear y
    calc d.β * ∑ y ∈ S, |f y| ≤ h ^ 2 / u * (S.card * (18 * w ^ 3)) :=
          mul_le_mul hβu h3 (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
      _ = h ^ 2 * S.card * (18 * w ^ 3) / u := by ring
      _ ≤ 441 * Real.exp (-(B * T) / 4) * (18 * w ^ 3) / u := by gcongr
      _ = 7938 * Real.exp (-(B * T) / 4) * w ^ 3 / u := by ring
  have hout : d.β * ∑ y ∈ Sᶜ, |f y| ≤
      10 * w ^ 2 * Real.exp (-(A * T)) * Real.exp (12 * T) / u := by
    have h3 : ∑ y ∈ Sᶜ, |f y| ≤ (l : ℝ) ^ 2 * (10 * w ^ 2 * Real.exp (-(A * T))) := by
      have h4 : ∑ y ∈ Sᶜ, |f y| ≤ Sᶜ.card * (10 * w ^ 2 * Real.exp (-(A * T))) := by
        rw [← nsmul_eq_mul]
        refine Finset.sum_le_card_nsmul _ _ _ fun y hy' => hfar y ?_
        rw [Finset.mem_compl, hS, Finset.mem_filter] at hy'
        exact not_le.1 fun hle => hy' ⟨Finset.mem_univ _, hle⟩
      have h5 : (Sᶜ.card : ℝ) ≤ (l : ℝ) ^ 2 := by
        have h6 := Finset.card_le_univ Sᶜ
        rw [Fintype.card_prod, ZMod.card] at h6
        rw [sq]
        exact_mod_cast h6
      exact h4.trans (mul_le_mul_of_nonneg_right h5 (by positivity))
    have h7 : (h * l) ^ 2 ≤ Real.exp (12 * T) := by
      have h8 : 0 ≤ h * l := mul_nonneg hh0.le (Nat.cast_nonneg l)
      refine (pow_le_pow_left₀ h8 hd.scale.side.2 2).trans_eq ?_
      rw [← Real.exp_natCast_mul]
      push_cast
      ring_nf
    calc d.β * ∑ y ∈ Sᶜ, |f y|
        ≤ h ^ 2 / u * ((l : ℝ) ^ 2 * (10 * w ^ 2 * Real.exp (-(A * T)))) :=
          mul_le_mul hβu h3 (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
      _ = 10 * w ^ 2 * Real.exp (-(A * T)) * (h * l) ^ 2 / u := by ring
      _ ≤ 10 * w ^ 2 * Real.exp (-(A * T)) * Real.exp (12 * T) / u := by gcongr
  -- the sizes
  obtain ⟨g, hg⟩ : ∃ g, g = Real.exp (-((A - 17) * T)) := ⟨_, rfl⟩
  have hg0 : 0 < g := hg ▸ Real.exp_pos _
  have hstrip' : 7938 * Real.exp (-(B * T) / 4) * w ^ 3 / u ≤ g * (w⁻¹ / 4) := by
    have h3 : Real.exp (-(B * T) / 4) ≤ g * (w ^ 35)⁻¹ := by
      rw [hg, hw, ← Real.exp_natCast_mul, ← Real.exp_neg, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h4 := mul_le_mul_of_nonneg_right hB hT0
      push_cast
      linarith
    have h5 : 31752 ≤ w ^ 31 :=
      (show (31752 : ℝ) ≤ 17 ^ 4 by norm_num).trans ((pow_le_pow_left₀ (by norm_num) hw17 4).trans
        (pow_le_pow_right₀ (by linarith) (by norm_num)))
    refine (div_le_self (by positivity) (by linarith)).trans ?_
    calc 7938 * Real.exp (-(B * T) / 4) * w ^ 3
        ≤ 7938 * (g * (w ^ 35)⁻¹) * w ^ 3 := by gcongr
      _ = g * (w⁻¹ / 4) * (31752 / w ^ 31) := by field_simp; ring
      _ ≤ g * (w⁻¹ / 4) * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 h5) (by positivity)
      _ = g * (w⁻¹ / 4) := mul_one _
  have hout' : 10 * w ^ 2 * Real.exp (-(A * T)) * Real.exp (12 * T) / u ≤ g * (w⁻¹ / 4) := by
    have h3 : Real.exp (-(A * T)) * Real.exp (12 * T) = g * (w ^ 5)⁻¹ := by
      rw [hg, hw, ← Real.exp_natCast_mul, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
      push_cast
      ring_nf
    have h5 : 40 ≤ w ^ 2 :=
      (show (40 : ℝ) ≤ 17 ^ 2 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hw17 2)
    refine (div_le_self (by positivity) (by linarith)).trans ?_
    rw [mul_assoc, h3]
    calc 10 * w ^ 2 * (g * (w ^ 5)⁻¹) = g * (w⁻¹ / 4) * (40 / w ^ 2) := by field_simp; ring
      _ ≤ g * (w⁻¹ / 4) * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 h5) (by positivity)
      _ = g * (w⁻¹ / 4) := mul_one _
  rw [← ha, ← hg, hdiff, abs_mul, abs_of_pos hβ]
  calc d.β * |∑ y, f y| ≤ d.β * ∑ y, |f y| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hβ.le
    _ = d.β * (∑ y ∈ S, |f y|) + d.β * (∑ y ∈ Sᶜ, |f y|) := by
        rw [← mul_add, Finset.sum_add_sum_compl]
    _ ≤ g * (w⁻¹ / 4) + g * (w⁻¹ / 4) :=
        add_le_add (hstrip.trans hstrip') (hout.trans hout')
    _ = g * (w⁻¹ / 2) := by ring
    _ ≤ g * d.y (o x) := mul_le_mul_of_nonneg_left hyo hg0.le

/-- `|log(1 + t)| ≤ 2|t|` for `|t| ≤ 1/2`. -/
private lemma field_log_one_add {t : ℝ} (ht : |t| ≤ 1 / 2) : |Real.log (1 + t)| ≤ 2 * |t| := by
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  have h0 : 0 < 1 + t := by linarith
  rw [abs_le]
  constructor
  · refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos h0)
    have h3 : (1 + t)⁻¹ ≤ 1 + 2 * |t| := by
      rw [inv_le_iff_one_le_mul₀ h0]
      have h4 := mul_nonneg (abs_nonneg t) (show 0 ≤ 1 + 2 * t by linarith)
      linarith [neg_le_abs t]
    linarith
  · have := Real.log_le_sub_one_of_pos h0
    linarith [le_abs_self t, abs_nonneg t]

/-- The first line of (15.2) [eq:labels] with `p = T`, for `B ≥ 160`. -/
theorem natField_logy (κ B : ℝ) (hκ : 3 ≤ κ) (hB : 160 ≤ B) : ∃ ε : ℝ, 0 < ε ∧
    ∀ (l : ℕ) [NeZero l] (u h E T σ δ : ℝ) (Z : Site l → ℝ) (U : Matrix (Site l) (Site l) ℂ)
    (D : Site l → ℝ) (d : RespData l) (o : Site l → Site l), NatState κ ε u h E T σ Z U D d →
    δ = labSpace B T → LabelMap h δ o → ∀ x : Site l,
      |Real.log (d.y x) - Real.log (d.y (o x))| ≤ T⁻¹ * Real.sqrt (T / u) := by
  obtain ⟨ε₁, h₁, H₁⟩ := natField_compare κ 22 B hκ (by norm_num) (by linarith)
  obtain ⟨ε₂, h₂, H₂⟩ := field_coef κ B hκ (by linarith)
  have hε : 0 < min ε₁ (min ε₂ 1) := lt_min h₁ (lt_min h₂ one_pos)
  refine ⟨_, hε, fun l _ u h E T σ δ Z U D d o hd hδ ho x => ?_⟩
  have d₁ := field_mono hε (min_le_left _ _) hd
  have d₂ := field_mono hε ((min_le_right _ _).trans (min_le_left _ _)) hd
  have d₃ := field_mono hε ((min_le_right _ _).trans (min_le_right _ _)) hd
  obtain ⟨hu, hT, ha1⟩ := H₂ l u h E T σ δ Z U D d o d₂ hδ
  have hu0 : 0 < u := by linarith
  have hT0 : 0 < T := by linarith
  have hTu : T ≤ u := by linarith [d₃.scale.clock]
  rcases lt_or_ge (δ ^ 2) h with hh | hh
  · rw [ho.all hh, id, sub_self, abs_zero]
    positivity
  · have hk := H₁ l u h E T σ δ Z U D d o d₁ hδ hh ho x
    rw [show -((22 - 17) * T) = -(5 * T) by ring] at hk
    obtain ⟨a, ha⟩ : ∃ a, a = rowCoef h E δ Z D o x := ⟨_, rfl⟩
    obtain ⟨g, hg⟩ : ∃ g, g = Real.exp (-(5 * T)) := ⟨_, rfl⟩
    rw [← ha, ← hg] at hk
    have hy : 0 < d.y x := hd.root.2.2 x
    have hyo : 0 < d.y (o x) := hd.root.2.2 (o x)
    have hu4 : (u ^ 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
    have ha2 : |‖a‖ ^ 2 - 1| ≤ 3 * (u ^ 4)⁻¹ := by
      have h3 : |‖a‖ - 1| ≤ (u ^ 4)⁻¹ := by
        have h4 := abs_norm_sub_norm_le a 1
        rw [norm_one] at h4
        exact h4.trans (ha ▸ ha1 x)
      have h5 : |‖a‖ + 1| ≤ 3 := by
        rw [abs_of_nonneg (by positivity)]
        linarith [(le_abs_self (‖a‖ - 1)).trans h3]
      rw [show ‖a‖ ^ 2 - 1 = (‖a‖ - 1) * (‖a‖ + 1) by ring, abs_mul, mul_comm 3]
      exact mul_le_mul h3 h5 (abs_nonneg _) (by positivity)
    obtain ⟨t, ht⟩ : ∃ t, t = d.y x / d.y (o x) - 1 := ⟨_, rfl⟩
    have ht1 : |t| ≤ 3 * (u ^ 4)⁻¹ + g := by
      have e : t = (d.y x - ‖a‖ ^ 2 * d.y (o x)) / d.y (o x) + (‖a‖ ^ 2 - 1) := by
        rw [ht]
        field_simp
        ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      have h3 : |(d.y x - ‖a‖ ^ 2 * d.y (o x)) / d.y (o x)| ≤ g := by
        rw [abs_div, abs_of_pos hyo, div_le_iff₀ hyo]
        exact hk
      linarith
    have ht2 : |t| ≤ (2 * u)⁻¹ := by
      have h3 : 3 * (u ^ 4)⁻¹ ≤ (4 * u)⁻¹ := by
        have h4 : 12 ≤ u ^ 3 :=
          (show (12 : ℝ) ≤ 16 ^ 3 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hu 3)
        rw [show u ^ 4 = u * u ^ 3 by ring, mul_inv, mul_inv, mul_left_comm]
        rw [mul_comm (4 : ℝ)⁻¹]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hu0.le)
        rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
        linarith
      have h5 : g ≤ (4 * u)⁻¹ := by
        have h6 : u ≤ Real.exp T := by
          rw [← Real.log_le_iff_le_exp hu0]
          linarith [d₃.scale.log_small]
        have h7 : 4 ≤ Real.exp (4 * T) := by linarith [Real.add_one_le_exp (4 * T)]
        rw [hg, Real.exp_neg]
        refine inv_anti₀ (by positivity) ?_
        rw [show 5 * T = 4 * T + T by ring, Real.exp_add]
        exact mul_le_mul h7 h6 hu0.le (Real.exp_pos _).le
      have e : (2 * u)⁻¹ = (4 * u)⁻¹ + (4 * u)⁻¹ := by
        field_simp
        ring
      rw [e]
      exact ht1.trans (add_le_add h3 h5)
    have ht3 : |t| ≤ 1 / 2 := by
      rw [one_div]
      exact ht2.trans (inv_anti₀ (by norm_num) (by linarith))
    have e : Real.log (d.y x) - Real.log (d.y (o x)) = Real.log (1 + t) := by
      rw [ht, add_sub_cancel, Real.log_div hy.ne' hyo.ne']
    rw [e]
    refine (field_log_one_add ht3).trans ?_
    have h8 : 2 * |t| ≤ u⁻¹ := by
      rw [mul_inv] at ht2
      linarith
    have h9 : T / u ≤ Real.sqrt (T / u) := by
      have h10 : 0 ≤ T / u := by positivity
      refine Real.le_sqrt_of_sq_le ?_
      rw [sq]
      exact mul_le_of_le_one_left h10 ((div_le_one hu0).2 hTu)
    refine h8.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h9 (inv_nonneg.2 hT0.le)))
    field_simp

end AndersonEdge
