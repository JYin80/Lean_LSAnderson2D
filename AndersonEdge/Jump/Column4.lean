module

public import AndersonEdge.Jump.Root
public import Anderson2D.Return.PathDet

/-!
# Weighted columns, moments and caps after the change

(35.15) [eq:I16] and (35.16) [eq:I17], §35.4 [sub:compress-5], and the persistence of the moments,
of the entry bound, of the gap and of the empirical error.
-/

@[expose] public section

open Matrix Finset
open Anderson2D Anderson2D.Flow Anderson2D.Return

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-! ### The weight and the size of a pair of states -/

omit [NeZero l] in
private theorem col4_dist (x y : Site l) :
    Anderson2D.torusDist x y = AndersonEdge.torusDist x y := by
  simp only [Anderson2D.torusDist, Anderson2D.cyclicDist, AndersonEdge.torusDist,
    AndersonEdge.cyclicDist]

private theorem col4_rho (d : RespData l) (x y : Site l) :
    d.rho x y = (AndersonEdge.torusDist x y : ℝ) / ellOf d := by
  unfold RespData.rho ellOf
  rw [col4_dist, div_div_eq_mul_div, div_one]

private theorem col4_jumpW (d : RespData l) (n : ℕ) (x y : Site l) :
    jumpW (ellOf d) n x y = ((1 + d.rho x y) ^ n)⁻¹ := by
  unfold jumpW
  rw [col4_rho]

private theorem col4_rho_nonneg (d : RespData l) (x y : Site l) : 0 ≤ d.rho x y := by
  unfold RespData.rho
  positivity

private theorem col4_w_pos (d : RespData l) (n : ℕ) (x y : Site l) :
    0 < jumpW (ellOf d) n x y := by
  rw [col4_jumpW]
  have := col4_rho_nonneg d x y
  positivity

private theorem col4_w_le_one (d : RespData l) (n : ℕ) (x y : Site l) :
    jumpW (ellOf d) n x y ≤ 1 := by
  rw [col4_jumpW]
  have := col4_rho_nonneg d x y
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))

omit [NeZero l] in
private theorem col4_w_comm (ℓ : ℝ) (n : ℕ) (x y : Site l) : jumpW ℓ n x y = jumpW ℓ n y x := by
  have h : AndersonEdge.torusDist x y = AndersonEdge.torusDist y x := by
    unfold AndersonEdge.torusDist AndersonEdge.cyclicDist
    rw [min_comm (x.1 - y.1).val, min_comm (x.2 - y.2).val]
  unfold jumpW
  rw [h]

private theorem col4_w_pow (d : RespData l) (n k : ℕ) (x y : Site l) :
    jumpW (ellOf d) n x y ^ k = jumpW (ellOf d) (n * k) x y := by
  rw [col4_jumpW, col4_jumpW, inv_pow, pow_mul]

private theorem col4_y_pos {m : ℕ} {b ε : ℝ} {d d' : RespData l} (H : JumpPair m b ε d d')
    (x : Site l) : 0 < d.y x :=
  (Real.exp_pos _).trans_le (H.low x)

private theorem col4_size_le {m : ℕ} {b ε : ℝ} {d d' : RespData l} (H : JumpPair m b ε d d') :
    d.m ≤ Real.exp b :=
  (Real.log_le_iff_le_exp (by linarith [H.size.1])).1 H.size.2

/-- `βℓ² = 𝔪`. -/
private theorem col4_beta_ell {d : RespData l} (hm : 0 < d.m) (hβ : 0 < d.β) :
    d.β * ellOf d ^ 2 = d.m := by
  have h1 : 0 < d.h := by unfold RespData.h; positivity
  unfold ellOf
  rw [div_pow, one_pow, Real.sq_sqrt h1.le]
  unfold RespData.h
  field_simp

/-- The sum of the weight against `β` is at most `We^b`. -/
private theorem col4_row_sum {m n : ℕ} {W b ε : ℝ} (hW : 0 ≤ W) {d d' : RespData l}
    (H : JumpPair m b ε d d')
    (HW : WMass (l := l) (ellOf d) n (fun _ => 1) (W * ellOf d ^ 2)) (x : Site l) :
    d.β * ∑ z, jumpW (ellOf d) n x z ≤ W * Real.exp b := by
  have h1 := HW x
  simp only [mul_one] at h1
  have hm : 0 < d.m := by linarith [H.size.1]
  have hβ := H.var.1
  calc _ ≤ d.β * (W * ellOf d ^ 2) := by gcongr
    _ = W * (d.β * ellOf d ^ 2) := by ring
    _ ≤ _ := by
        rw [col4_beta_ell hm hβ]
        exact mul_le_mul_of_nonneg_left (col4_size_le H) hW

private theorem col4_h {m : ℕ} {b ε : ℝ} {d d' : RespData l} (H : JumpPair m b ε d d') :
    d'.h = d.h := by
  unfold RespData.h
  rw [H.size_eq, H.var_eq]

private theorem col4_ell {m : ℕ} {b ε : ℝ} {d d' : RespData l} (H : JumpPair m b ε d d') :
    ellOf d' = ellOf d := by
  unfold ellOf
  rw [col4_h H]

private theorem col4_rho_eq {m : ℕ} {b ε : ℝ} {d d' : RespData l} (H : JumpPair m b ε d d')
    (x y : Site l) : d'.rho x y = d.rho x y := by
  unfold RespData.rho
  rw [col4_h H]

private theorem col4_near {m : ℕ} {b ε : ℝ} {d d' : RespData l} (H : JumpPair m b ε d d')
    (x y : Site l) : ‖d'.G x y - d.G x y‖ ≤ ε * jumpW (ellOf d) m x y := by
  have h := H.near x y
  rwa [Matrix.sub_apply] at h

/-! ### The moment -/

/-- One row of `J_j` as a sum of fourth powers of the entries. -/
private theorem col4_moment_row (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hy : ∀ x, 0 < d.y x) (j : ℕ) (x : Site l) :
    ∑ z, d.mass z * d.rho x z ^ (2 * j) * d.D x z ^ 2 =
      d.β * d.m / d.y x ^ 2 * ∑ z, d.rho x z ^ (2 * j) * ‖d.G x z‖ ^ 4 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hx := hy x
  have hz := hy z
  have hC : ‖d.C x z‖ ^ 2 = d.β ^ 2 * d.y x * d.y z * ‖d.G x z‖ ^ 2 := by
    unfold RespData.C
    rw [of_apply, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg hβ.le, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow, mul_pow,
      Real.sq_sqrt hx.le, Real.sq_sqrt hz.le]
    ring
  unfold RespData.D
  rw [hC]
  unfold RespData.mass RespData.h
  have := hm.ne'
  have := hβ.ne'
  have := hx.ne'
  have := hz.ne'
  field_simp

/-- The change of the fourth power of an entry. -/
private theorem col4_fourth {g g' X ε w : ℝ} (hε : 0 ≤ ε) (hεX : ε ≤ X) (hw : 0 ≤ w)
    (hg0 : 0 ≤ g) (hg'0 : 0 ≤ g') (hg : g ≤ X * w) (hg' : g' ≤ g + ε * w) :
    g' ^ 4 ≤ g ^ 4 + 15 * X ^ 3 * ε * w ^ 4 := by
  obtain ⟨a, ha⟩ : ∃ a, a = X * w := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = ε * w := ⟨_, rfl⟩
  have he0 : 0 ≤ e := he ▸ mul_nonneg hε hw
  have hea : e ≤ a := by rw [ha, he]; exact mul_le_mul_of_nonneg_right hεX hw
  have ha0 : 0 ≤ a := he0.trans hea
  rw [← ha] at hg
  rw [← he] at hg'
  have h1 : g ^ 3 * e ≤ a ^ 3 * e := by gcongr
  have h2 : g ^ 2 * e ^ 2 ≤ a ^ 3 * e := by
    calc g ^ 2 * e ^ 2 = g ^ 2 * e * e := by ring
      _ ≤ a ^ 2 * a * e := by gcongr
      _ = _ := by ring
  have h3 : g * e ^ 3 ≤ a ^ 3 * e := by
    calc g * e ^ 3 = g * e ^ 2 * e := by ring
      _ ≤ a * a ^ 2 * e := by gcongr
      _ = _ := by ring
  have h4 : e ^ 4 ≤ a ^ 3 * e := by
    calc e ^ 4 = e ^ 3 * e := by ring
      _ ≤ a ^ 3 * e := by gcongr
  have h5 : a ^ 3 * e * 15 = 15 * X ^ 3 * ε * w ^ 4 := by rw [ha, he]; ring
  have h6 : (g + e) ^ 4 = g ^ 4 + 4 * (g ^ 3 * e) + 6 * (g ^ 2 * e ^ 2) + 4 * (g * e ^ 3) +
      e ^ 4 := by ring
  have h7 := pow_le_pow_left₀ hg'0 hg' 4
  linarith

/-- The transfer of the moment `J_j`, §35.4 [sub:compress-5], for `j + 3 ≤ m`. -/
theorem jump_moment (m j : ℕ) (hj : j + 3 ≤ m) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (l : ℕ) [NeZero l] (b ε : ℝ)
    (d d' : RespData l), JumpPair m b ε d d' → C * ε * Real.exp (C * b) ≤ 1 →
      d'.J j ≤ d.J j + C * ε * Real.exp (C * b) := by
  obtain ⟨W, hW, HW⟩ := wMass_one (m * 4 - 2 * j) (by omega)
  refine ⟨100 * W, by linarith, ?_⟩
  intro l _ b ε d d' hP hsmall
  have hm : 0 < d.m := by linarith [hP.size.1]
  have hβ := hP.var.1
  have hε := hP.range.2
  have hb := hP.range.1
  obtain ⟨X, hX⟩ : ∃ X, X = Real.exp b := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := hX ▸ Real.one_le_exp (by linarith)
  have hX0 : 0 < X := by linarith
  have hmX : d.m ≤ X := hX ▸ col4_size_le hP
  have hXC : X ≤ Real.exp (100 * W * b) :=
    hX ▸ Real.exp_le_exp.2 (le_mul_of_one_le_left (by linarith) (by linarith))
  have h9 : X ^ 9 ≤ Real.exp (100 * W * b) := by
    rw [hX, ← Real.exp_natCast_mul]
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ (by linarith))
    push_cast
    linarith
  have ht : X * ε ≤ 1 / 2 := by
    have h1 : 100 * W * ε * X ≤ 1 :=
      (mul_le_mul_of_nonneg_left hXC (mul_nonneg (by linarith) hε)).trans hsmall
    have h2 : 100 * 1 * (X * ε) ≤ 100 * W * (X * ε) := by gcongr
    linarith
  have hεX : ε ≤ X := by
    have h1 : 1 * ε ≤ X * ε := mul_le_mul_of_nonneg_right hX1 hε
    linarith
  have hfield : ∀ x, |d'.y x / d.y x - 1| ≤ X * ε := fun x => by
    rw [hX] at ht ⊢
    exact (jump_field hP ht x).2.1
  have hylow : ∀ x, (1 - X * ε) * d.y x ≤ d'.y x := fun x => by
    have h1 := (abs_le.1 (hfield x)).1
    have h2 : 1 - X * ε ≤ d'.y x / d.y x := by linarith
    rwa [le_div_iff₀ (col4_y_pos hP x)] at h2
  have hy' : ∀ x, 0 < d'.y x := fun x =>
    lt_of_lt_of_le (mul_pos (by linarith) (col4_y_pos hP x)) (hylow x)
  have hm' : 0 < d'.m := by rw [hP.size_eq]; exact hm
  have hβ' : 0 < d'.β := by rw [hP.var_eq]; exact hβ
  unfold RespData.J
  refine ciSup_le fun x => ?_
  have hbdd := le_ciSup (f := fun a => ∑ z, d.mass z * d.rho a z ^ (2 * j) * d.D a z ^ 2)
    (Finite.bddAbove_range _) x
  refine le_trans ?_ (add_le_add hbdd le_rfl)
  rw [col4_moment_row d' hm' hβ' hy', col4_moment_row d hm hβ (col4_y_pos hP), hP.size_eq,
    hP.var_eq]
  simp only [col4_rho_eq hP]
  -- the sums of the row
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ z, d.rho x z ^ (2 * j) * ‖d.G x z‖ ^ 4 := ⟨_, rfl⟩
  obtain ⟨S', hS'⟩ : ∃ S', S' = ∑ z, d.rho x z ^ (2 * j) * ‖d'.G x z‖ ^ 4 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = ∑ z, jumpW (ellOf d) (m * 4 - 2 * j) x z := ⟨_, rfl⟩
  rw [← hS, ← hS']
  have hrow : d.β * T ≤ W * X := by
    rw [hT, hX]
    exact col4_row_sum (by linarith) hP (HW l (ellOf d) hP.var.2) x
  have hT0 : 0 ≤ T := hT ▸ Finset.sum_nonneg fun z _ => (col4_w_pos d _ _ _).le
  have hS0 : 0 ≤ S := hS ▸ Finset.sum_nonneg fun z _ =>
    mul_nonneg (pow_nonneg (col4_rho_nonneg d x z) _) (by positivity)
  have hS'0 : 0 ≤ S' := hS' ▸ Finset.sum_nonneg fun z _ =>
    mul_nonneg (pow_nonneg (col4_rho_nonneg d x z) _) (by positivity)
  have hweight : ∀ z, d.rho x z ^ (2 * j) * jumpW (ellOf d) m x z ^ 4 ≤
      jumpW (ellOf d) (m * 4 - 2 * j) x z := fun z => by
    have hρ := col4_rho_nonneg d x z
    have h1 : 0 < (1 + d.rho x z) ^ (2 * j) := by positivity
    have h5 : (1 + d.rho x z) ^ (m * 4) =
        (1 + d.rho x z) ^ (2 * j) * (1 + d.rho x z) ^ (m * 4 - 2 * j) := by
      rw [← pow_add]
      congr 1
      omega
    rw [col4_w_pow, col4_jumpW, col4_jumpW, h5, mul_inv, ← mul_assoc]
    refine mul_le_of_le_one_left (by positivity) ?_
    rw [← div_eq_mul_inv, div_le_one h1]
    exact pow_le_pow_left₀ hρ (by linarith) _
  have hG : ∀ z, ‖d.G x z‖ ≤ X * jumpW (ellOf d) m x z := fun z => hX ▸ hP.weight x z
  have hSle : S ≤ X ^ 4 * T := by
    rw [hS, hT, Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    have h1 := pow_nonneg (col4_rho_nonneg d x z) (2 * j)
    calc d.rho x z ^ (2 * j) * ‖d.G x z‖ ^ 4
        ≤ d.rho x z ^ (2 * j) * (X * jumpW (ellOf d) m x z) ^ 4 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hG z) 4) h1
      _ = X ^ 4 * (d.rho x z ^ (2 * j) * jumpW (ellOf d) m x z ^ 4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hweight z) (by positivity)
  have hS'le : S' ≤ S + 15 * X ^ 3 * ε * T := by
    rw [hS, hS', hT, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z _ => ?_
    have h1 := pow_nonneg (col4_rho_nonneg d x z) (2 * j)
    have h2 : ‖d'.G x z‖ ≤ ‖d.G x z‖ + ε * jumpW (ellOf d) m x z := by
      have h3 := norm_le_norm_add_norm_sub' (d'.G x z) (d.G x z)
      exact h3.trans (add_le_add le_rfl (col4_near hP x z))
    have h4 := col4_fourth hε hεX (col4_w_pos d m x z).le (norm_nonneg _) (norm_nonneg _)
      (hG z) h2
    calc d.rho x z ^ (2 * j) * ‖d'.G x z‖ ^ 4
        ≤ d.rho x z ^ (2 * j) *
            (‖d.G x z‖ ^ 4 + 15 * X ^ 3 * ε * jumpW (ellOf d) m x z ^ 4) :=
          mul_le_mul_of_nonneg_left h4 h1
      _ = d.rho x z ^ (2 * j) * ‖d.G x z‖ ^ 4 +
            15 * X ^ 3 * ε * (d.rho x z ^ (2 * j) * jumpW (ellOf d) m x z ^ 4) := by ring
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left (hweight z) (by positivity))
  -- the prefactors
  have hyx := col4_y_pos hP x
  obtain ⟨K, hK⟩ : ∃ K, K = d.β * d.m / d.y x ^ 2 := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hKle : K ≤ d.β * d.m * X ^ 2 := by
    have h1 : 1 ≤ X * d.y x := by
      have h2 := hP.low x
      rwa [Real.exp_neg, ← hX, ← one_div, div_le_iff₀ hX0, mul_comm] at h2
    rw [hK, div_le_iff₀ (by positivity)]
    calc d.β * d.m = d.β * d.m * 1 := by ring
      _ ≤ d.β * d.m * (X * d.y x) ^ 2 :=
          mul_le_mul_of_nonneg_left (one_le_pow₀ h1) (by positivity)
      _ = _ := by ring
  have hK' : d.β * d.m / d'.y x ^ 2 ≤ (1 + 8 * (X * ε)) * K := by
    have hyx' := hy' x
    have h1 : d.y x ^ 2 ≤ (1 + 8 * (X * ε)) * d'.y x ^ 2 := by
      obtain ⟨t, htd⟩ : ∃ t, t = X * ε := ⟨_, rfl⟩
      have ht0 : 0 ≤ t := htd ▸ mul_nonneg hX0.le hε
      have ht2 : t ≤ 1 / 2 := htd ▸ ht
      have h2 : 1 ≤ (1 + 8 * t) * (1 - t) ^ 2 := by
        have h3 : 0 ≤ t * (6 - 15 * t + 8 * t ^ 2) := mul_nonneg ht0 (by nlinarith)
        linear_combination h3
      have h4 := hylow x
      rw [← htd] at h4 ⊢
      have h5 : 0 ≤ (1 - t) * d.y x := mul_nonneg (by linarith) hyx.le
      calc d.y x ^ 2 = 1 * d.y x ^ 2 := by ring
        _ ≤ (1 + 8 * t) * (1 - t) ^ 2 * d.y x ^ 2 :=
            mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
        _ = (1 + 8 * t) * ((1 - t) * d.y x) ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h5 h4 2) (by linarith)
    rw [hK, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    calc d.β * d.m * d.y x ^ 2 ≤ d.β * d.m * ((1 + 8 * (X * ε)) * d'.y x ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  rw [← hK]
  have hbeta : d.β * d.m * X ^ 2 * T ≤ W * X ^ 4 := by
    calc d.β * d.m * X ^ 2 * T = d.m * X ^ 2 * (d.β * T) := by ring
      _ ≤ X * X ^ 2 * (W * X) := by
          have h0 : 0 ≤ d.β * T := mul_nonneg hβ.le hT0
          gcongr
      _ = _ := by ring
  have hKT : K * T ≤ W * X ^ 4 := (mul_le_mul_of_nonneg_right hKle hT0).trans hbeta
  have hrowd : K * S ≤ W * X ^ 8 := by
    calc K * S ≤ K * (X ^ 4 * T) := mul_le_mul_of_nonneg_left hSle hK0
      _ = X ^ 4 * (K * T) := by ring
      _ ≤ X ^ 4 * (W * X ^ 4) := mul_le_mul_of_nonneg_left hKT (by positivity)
      _ = _ := by ring
  have hmid : K * S' ≤ K * S + 15 * W * X ^ 7 * ε := by
    have h1 := mul_le_mul_of_nonneg_left hKT (show 0 ≤ 15 * X ^ 3 * ε by positivity)
    calc K * S' ≤ K * (S + 15 * X ^ 3 * ε * T) := mul_le_mul_of_nonneg_left hS'le hK0
      _ = K * S + 15 * X ^ 3 * ε * (K * T) := by ring
      _ ≤ K * S + 15 * X ^ 3 * ε * (W * X ^ 4) := add_le_add le_rfl h1
      _ = _ := by ring
  have hfin : (1 + 8 * (X * ε)) * (K * S + 15 * W * X ^ 7 * ε) ≤
      K * S + 83 * W * X ^ 9 * ε := by
    have h1 : 8 * (X * ε) * (K * S) ≤ 8 * (X * ε) * (W * X ^ 8) :=
      mul_le_mul_of_nonneg_left hrowd (by positivity)
    have h2 : (1 + 8 * (X * ε)) * (15 * W * X ^ 7 * ε) ≤ 5 * (15 * W * X ^ 9 * ε) := by
      have h3 : X ^ 7 ≤ X ^ 9 := pow_le_pow_right₀ hX1 (by norm_num)
      exact mul_le_mul (by linarith) (by gcongr) (by positivity) (by norm_num)
    linear_combination h1 + h2
  calc d.β * d.m / d'.y x ^ 2 * S' ≤ (1 + 8 * (X * ε)) * K * S' :=
        mul_le_mul_of_nonneg_right hK' hS'0
    _ = (1 + 8 * (X * ε)) * (K * S') := by ring
    _ ≤ (1 + 8 * (X * ε)) * (K * S + 15 * W * X ^ 7 * ε) :=
        mul_le_mul_of_nonneg_left hmid (by positivity)
    _ ≤ K * S + 83 * W * X ^ 9 * ε := hfin
    _ ≤ K * S + 100 * W * ε * Real.exp (100 * W * b) := by
        have h1 : 83 * W * X ^ 9 * ε ≤ 100 * W * X ^ 9 * ε := by gcongr; norm_num
        have h2 : 100 * W * ε * X ^ 9 ≤ 100 * W * ε * Real.exp (100 * W * b) :=
          mul_le_mul_of_nonneg_left h9 (mul_nonneg (by linarith) hε)
        linarith

/-! ### The caps -/

/-- The transfer of the bounds of the entries and of `1/y`, §35.4 [sub:compress-5]. -/
theorem jump_cap : ∃ C : ℝ, 1 ≤ C ∧ ∀ (m l : ℕ) [NeZero l] (b ε bi : ℝ) (d d' : RespData l),
    JumpPair m b ε d d' → C * ε * Real.exp (C * b) ≤ 1 →
    (∀ x z, Real.log (2 + (‖d.G x z‖ + 1 / d.y x)) ≤ bi) →
      ∀ x z, Real.log (2 + (‖d'.G x z‖ + 1 / d'.y x)) ≤ bi + C * ε * Real.exp (C * b) := by
  refine ⟨2, by norm_num, ?_⟩
  intro m l _ b ε bi d d' hP hsmall hbi x z
  have hε := hP.range.2
  have hb := hP.range.1
  obtain ⟨X, hX⟩ : ∃ X, X = Real.exp b := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := hX ▸ Real.one_le_exp (by linarith)
  have hX0 : 0 < X := by linarith
  have h2 : Real.exp (2 * b) = X ^ 2 := by
    rw [hX, ← Real.exp_natCast_mul]
    norm_num
  rw [h2] at hsmall ⊢
  have hXε : X * ε ≤ 1 / 2 := by
    have h1 : X * ε * 1 ≤ X * ε * X := mul_le_mul_of_nonneg_left hX1 (mul_nonneg hX0.le hε)
    linarith
  have hfield : ‖d'.ν x - d.ν x‖ ≤ ε ∧ |d'.y x / d.y x - 1| ≤ X * ε := by
    rw [hX] at hXε ⊢
    exact ⟨(jump_field hP hXε x).1, (jump_field hP hXε x).2.1⟩
  have hy := col4_y_pos hP x
  have hlow : 1 ≤ X * d.y x := by
    have h1 := hP.low x
    rwa [Real.exp_neg, ← hX, ← one_div, div_le_iff₀ hX0, mul_comm] at h1
  have hhalf : d.y x / 2 ≤ d'.y x := by
    have h1 := (abs_le.1 hfield.2).1
    have h3 : (1 : ℝ) / 2 ≤ d'.y x / d.y x := by linarith
    rw [le_div_iff₀ hy] at h3
    linarith
  have hy' : 0 < d'.y x := by linarith
  have hdiff : |d.y x - d'.y x| ≤ ε := by
    have h1 : d.y x - d'.y x = -(d'.ν x - d.ν x).im := by
      unfold RespData.y
      rw [Complex.sub_im, neg_sub]
    rw [h1, abs_neg]
    exact (Complex.abs_im_le_norm _).trans hfield.1
  have hinv : 1 / d'.y x ≤ 1 / d.y x + 2 * X ^ 2 * ε := by
    have h1 : 1 / d'.y x - 1 / d.y x = (d.y x - d'.y x) / (d.y x * d'.y x) := by
      field_simp
    have h3 : (d.y x - d'.y x) / (d.y x * d'.y x) ≤ 2 * X ^ 2 * ε := by
      rw [div_le_iff₀ (mul_pos hy hy')]
      have h4 : 1 ≤ 2 * X ^ 2 * (d.y x * d'.y x) := by
        calc (1 : ℝ) ≤ (X * d.y x) ^ 2 := one_le_pow₀ hlow
          _ = 2 * X ^ 2 * (d.y x * (d.y x / 2)) := by ring
          _ ≤ _ := by gcongr
      calc d.y x - d'.y x ≤ ε * 1 := by linarith [(le_abs_self _).trans hdiff]
        _ ≤ ε * (2 * X ^ 2 * (d.y x * d'.y x)) := mul_le_mul_of_nonneg_left h4 hε
        _ = _ := by ring
    linarith
  have hG : ‖d'.G x z‖ ≤ ‖d.G x z‖ + ε := by
    have h1 := norm_le_norm_add_norm_sub' (d'.G x z) (d.G x z)
    have h3 := (col4_near hP x z).trans
      (mul_le_of_le_one_right hε (col4_w_le_one d m x z))
    linarith
  obtain ⟨N, hN⟩ : ∃ N, N = 2 + (‖d.G x z‖ + 1 / d.y x) := ⟨_, rfl⟩
  obtain ⟨N', hN'⟩ : ∃ N', N' = 2 + (‖d'.G x z‖ + 1 / d'.y x) := ⟨_, rfl⟩
  have hN2 : 2 ≤ N := by
    have := norm_nonneg (d.G x z)
    have : 0 ≤ 1 / d.y x := by positivity
    linarith
  have hN'2 : 2 ≤ N' := by
    have := norm_nonneg (d'.G x z)
    have : 0 ≤ 1 / d'.y x := by positivity
    linarith
  have hNN : N' - N ≤ 4 * X ^ 2 * ε := by
    have h1 : 1 * ε ≤ X ^ 2 * ε := mul_le_mul_of_nonneg_right (one_le_pow₀ hX1) hε
    have h3 : 0 ≤ X ^ 2 * ε := by positivity
    linarith
  have hlog : Real.log N' - Real.log N ≤ 2 * X ^ 2 * ε := by
    have hN0 : 0 < N := by linarith
    have hN'0 : 0 < N' := by linarith
    rw [← Real.log_div hN'0.ne' hN0.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hN'0 hN0)).trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ hN0]
    have h1 : 0 ≤ 2 * X ^ 2 * ε := by positivity
    have h3 := mul_le_mul_of_nonneg_left hN2 h1
    linarith
  have h1 := hbi x z
  rw [← hN] at h1
  rw [← hN']
  linarith

/-! ### The gap -/

/-- The test of Schur for the change of the matrix of the gap. -/
private theorem col4_schur {Q Q' : Matrix (Site l) (Site l) ℂ} {q τ : ℝ} (hq : 0 ≤ q)
    (hτ : 0 ≤ τ) (hg : OpNormLe Q q) {K : Site l → Site l → ℝ}
    (hK : ∀ x z, ‖Q' x z - Q x z‖ ≤ K x z) (hr : ∀ x, ∑ z, K x z ≤ τ)
    (hc : ∀ z, ∑ x, K x z ≤ τ) : OpNormLe Q' (q + τ) := by
  intro v
  have hK0 : ∀ x z, 0 ≤ K x z := fun x z => (norm_nonneg _).trans (hK x z)
  have h1 : ∑ x, ‖((Q' - Q) *ᵥ v) x‖ ^ 2 ≤ τ ^ 2 * ∑ x, ‖v x‖ ^ 2 := by
    have h2 : ∀ x, ‖((Q' - Q) *ᵥ v) x‖ ^ 2 ≤ τ * ∑ z, K x z * ‖v z‖ ^ 2 := fun x => by
      have h3 : ‖((Q' - Q) *ᵥ v) x‖ ≤ ∑ z, K x z * ‖v z‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hK x z) (norm_nonneg _)
      calc _ ≤ (∑ z, K x z * ‖v z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
        _ ≤ (∑ z, K x z) * ∑ z, K x z * ‖v z‖ ^ 2 :=
            Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun z _ => hK0 x z)
              (fun z _ => mul_nonneg (hK0 x z) (sq_nonneg _)) fun z _ => by
                rw [mul_pow, sq (K x z), mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_right (hr x)
            (Finset.sum_nonneg fun z _ => mul_nonneg (hK0 x z) (sq_nonneg _))
    calc _ ≤ ∑ x, τ * ∑ z, K x z * ‖v z‖ ^ 2 := Finset.sum_le_sum fun x _ => h2 x
      _ = τ * ∑ z, (∑ x, K x z) * ‖v z‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          simp only [Finset.sum_mul]
      _ ≤ τ * ∑ z, τ * ‖v z‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) hτ
          exact mul_le_mul_of_nonneg_right (hc z) (sq_nonneg _)
      _ = _ := by rw [← Finset.mul_sum]; ring
  obtain ⟨N, hN⟩ : ∃ N : (Site l → ℂ) → ℝ, N = fun f => Real.sqrt (∑ x, ‖f x‖ ^ 2) := ⟨_, rfl⟩
  have hN' : ∀ f, N f = ‖WithLp.toLp 2 f‖ := fun f => by rw [hN, EuclideanSpace.norm_eq]
  have hsq : ∀ f, N f ^ 2 = ∑ x, ‖f x‖ ^ 2 := fun f => by
    rw [hN]; exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hN0 : ∀ f, 0 ≤ N f := fun f => by rw [hN]; exact Real.sqrt_nonneg _
  have hle : ∀ (f : Site l → ℂ) (c : ℝ), 0 ≤ c → ∑ x, ‖f x‖ ^ 2 ≤ c ^ 2 * ∑ x, ‖v x‖ ^ 2 →
      N f ≤ c * N v := fun f c hc0 h => by
    refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hc0 (hN0 v)) ?_
    rw [mul_pow, hsq, hsq]
    exact h
  have h4 : N (Q' *ᵥ v) ≤ N (Q *ᵥ v) + N ((Q' - Q) *ᵥ v) := by
    have h5 := norm_add_le (WithLp.toLp 2 (Q *ᵥ v)) (WithLp.toLp 2 ((Q' - Q) *ᵥ v))
    rw [← WithLp.toLp_add, ← add_mulVec, add_sub_cancel] at h5
    rw [hN', hN', hN']
    exact h5
  have h6 : N (Q' *ᵥ v) ≤ (q + τ) * N v := by
    have := hle _ q hq (hg v)
    have := hle _ τ hτ h1
    linarith
  have h7 := pow_le_pow_left₀ (hN0 _) h6 2
  rwa [mul_pow, hsq, hsq] at h7

/-- The transfer of the gap, §35.4 [sub:compress-5]: `‖Q⁺‖ ≤ ‖Q‖ + Cεe^{Cb}` by the Schur test. -/
theorem jump_gap (m : ℕ) (hm : 3 ≤ m) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (l : ℕ) [NeZero l] (b ε q : ℝ)
    (d d' : RespData l), JumpPair m b ε d d' → ε ≤ 1 → 0 ≤ q → OpNormLe (analyticQ d.G d.β) q →
      OpNormLe (analyticQ d'.G d'.β) (q + C * ε * Real.exp (C * b)) := by
  obtain ⟨W, hW, HW⟩ := wMass_one (m * 2) (by omega)
  refine ⟨3 * W, by linarith, ?_⟩
  intro l _ b ε q d d' hP hε1 hq hg
  have hβ := hP.var.1
  have hε := hP.range.2
  have hb := hP.range.1
  obtain ⟨X, hX⟩ : ∃ X, X = Real.exp b := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := hX ▸ Real.one_le_exp (by linarith)
  have hX0 : 0 < X := by linarith
  have hX2 : X ^ 2 ≤ Real.exp (3 * W * b) := by
    rw [hX, ← Real.exp_natCast_mul]
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ (by linarith))
    push_cast
    linarith
  have hτ : 0 ≤ 3 * W * ε * Real.exp (3 * W * b) :=
    mul_nonneg (mul_nonneg (by linarith) hε) (Real.exp_pos _).le
  have hrow : ∀ x : Site l, ∑ z, 3 * X * ε * d.β * jumpW (ellOf d) (m * 2) x z ≤
      3 * W * ε * Real.exp (3 * W * b) := fun x => by
    have h1 : d.β * ∑ z, jumpW (ellOf d) (m * 2) x z ≤ W * X :=
      hX ▸ col4_row_sum (by linarith) hP (HW l (ellOf d) hP.var.2) x
    calc ∑ z, 3 * X * ε * d.β * jumpW (ellOf d) (m * 2) x z
        = 3 * X * ε * (d.β * ∑ z, jumpW (ellOf d) (m * 2) x z) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ 3 * X * ε * (W * X) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 3 * W * ε * X ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hX2 (mul_nonneg (by linarith) hε)
  refine col4_schur (K := fun x z => 3 * X * ε * d.β * jumpW (ellOf d) (m * 2) x z) hq hτ hg
    (fun x z => ?_) hrow fun z => ?_
  · obtain ⟨w, hw⟩ : ∃ w, w = jumpW (ellOf d) m x z := ⟨_, rfl⟩
    have hw0 : 0 ≤ w := hw ▸ (col4_w_pos d m x z).le
    have hww : jumpW (ellOf d) (m * 2) x z = w ^ 2 := by rw [hw, col4_w_pow]
    have hG : ‖d.G x z‖ ≤ X * w := by rw [hw, hX]; exact hP.weight x z
    have hD : ‖d'.G x z - d.G x z‖ ≤ ε * w := hw ▸ col4_near hP x z
    have hsum : ‖d'.G x z + d.G x z‖ ≤ 3 * X * w := by
      have h1 : d'.G x z + d.G x z = (d'.G x z - d.G x z) + (d.G x z + d.G x z) := by ring
      have h2 : ε * w ≤ X * w := mul_le_mul_of_nonneg_right (hε1.trans hX1) hw0
      rw [h1]
      refine (norm_add_le _ _).trans ?_
      have h3 := norm_add_le (d.G x z) (d.G x z)
      linarith
    have h1 : analyticQ d'.G d'.β x z - analyticQ d.G d.β x z =
        (d.β : ℂ) * ((d'.G x z - d.G x z) * (d'.G x z + d.G x z)) := by
      unfold analyticQ
      rw [of_apply, of_apply, hP.var_eq]
      ring
    rw [h1, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ.le, hww]
    calc d.β * (‖d'.G x z - d.G x z‖ * ‖d'.G x z + d.G x z‖)
        ≤ d.β * (ε * w * (3 * X * w)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hD hsum (norm_nonneg _) (mul_nonneg hε hw0)) hβ.le
      _ = _ := by ring
  · refine le_of_eq_of_le (Finset.sum_congr rfl fun x _ => ?_) (hrow z)
    rw [col4_w_comm]

/-! ### The empirical error -/

private theorem col4_card (x₀ y₀ : ZMod l) (R : ℕ) : (sqrW x₀ y₀ R).card ≤ R ^ 2 := by
  have h : (sqrW x₀ y₀ R).card ≤ (Finset.range R ×ˢ Finset.range R).card := by
    refine Finset.card_le_card_of_injOn (fun a => ((a.1 - x₀).val, (a.2 - y₀).val))
      (fun a ha => ?_) (fun a _ a' _ h => ?_)
    · simp only [sqrW, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha
      simp only [Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio]
      exact ha
    · simp only [Prod.mk.injEq] at h
      exact Prod.ext (sub_left_injective (ZMod.val_injective l h.1))
        (sub_left_injective (ZMod.val_injective l h.2))
  rwa [Finset.card_product, Finset.card_range, ← sq] at h

omit [NeZero l] in
/-- The triangle inequality of the second norm on a finite set of sites. -/
private theorem col4_triangle (s : Finset (Site l)) (f g h : Site l → ℂ)
    (e : ∀ a, f a = g a + h a) :
    √(∑ a ∈ s, ‖f a‖ ^ 2) ≤ √(∑ a ∈ s, ‖g a‖ ^ 2) + √(∑ a ∈ s, ‖h a‖ ^ 2) := by
  have hn : ∀ k : Site l → ℂ,
      √(∑ a ∈ s, ‖k a‖ ^ 2) = ‖WithLp.toLp 2 (fun a : s => k a)‖ := fun k => by
    rw [EuclideanSpace.norm_eq, Finset.sum_coe_sort s fun a => ‖k a‖ ^ 2]
  have hf : (fun a : s => f a) = (fun a : s => g a) + fun a : s => h a :=
    funext fun a => e a
  rw [hn, hn, hn, hf, WithLp.toLp_add]
  exact norm_add_le _ _

/-- The transfer of the empirical error, §35.4 [sub:compress-5], around the same center. -/
theorem jump_emp : ∃ C : ℝ, 1 ≤ C ∧ ∀ (m l : ℕ) [NeZero l] (b ε ρ₀ e : ℝ) (m₀ : ℂ)
    (d d' : RespData l), JumpPair m b ε d d' → 0 < ρ₀ → EmpErr d m₀ ρ₀ e →
      EmpErr d' m₀ ρ₀ (e + C * ε) := by
  refine ⟨1, le_rfl, ?_⟩
  intro m l _ b ε ρ₀ e m₀ d d' hP _ hE x₀ y₀ R hR
  rw [col4_ell hP] at hR
  have hε := hP.range.2
  have hν : ∀ a, ‖d'.ν a - d.ν a‖ ≤ ε := fun a => by
    have h := (col4_near hP a a).trans (mul_le_of_le_one_right hε (col4_w_le_one d m a a))
    rwa [← (hP.diag a).1, ← (hP.diag a).2] at h
  have h1 := col4_triangle (sqrW x₀ y₀ R) (fun a => d'.ν a - m₀) (fun a => d.ν a - m₀)
    (fun a => d'.ν a - d.ν a) fun a => by ring
  have h2 : √(∑ a ∈ sqrW x₀ y₀ R, ‖d'.ν a - d.ν a‖ ^ 2) ≤ ε * R := by
    rw [Real.sqrt_le_left (mul_nonneg hε (Nat.cast_nonneg _))]
    have h3 : ((sqrW x₀ y₀ R).card : ℝ) ≤ (R : ℝ) ^ 2 := by exact_mod_cast col4_card x₀ y₀ R
    calc ∑ a ∈ sqrW x₀ y₀ R, ‖d'.ν a - d.ν a‖ ^ 2
        ≤ ∑ _a ∈ sqrW x₀ y₀ R, ε ^ 2 :=
          Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (hν a) 2
      _ = (sqrW x₀ y₀ R).card * ε ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (R : ℝ) ^ 2 * ε ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
      _ = _ := by ring
  have h4 := hE x₀ y₀ R hR
  calc _ ≤ e * R + ε * R := h1.trans (add_le_add h4 h2)
    _ = _ := by ring

end AndersonEdge
