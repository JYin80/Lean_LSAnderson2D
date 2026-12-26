module

public import AndersonEdge.Jump.Root
public import AndersonEdge.Lists.EdgeLists

/-!
# Source lists across the change

§35.5 [sub:compress-6]: the Gram matrix and the fourth norm of every list on every retained real
frame, from (35.5) [eq:I5] alone, so for all lists at once.
-/

@[expose] public section

open Matrix Finset
open Anderson2D Anderson2D.Flow Anderson2D.Stage

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- The data of §35.5 [sub:compress-6]: a list of `k` columns with `∑_x|S₀(x, j)| ≤ 1`, and a real
frame `V₀` with `r₀` orthonormal columns in the coefficient space. -/
structure ListFrame {k r₀ : ℕ} (S₀ : Matrix (Site l) (Fin k) ℝ) (V₀ : Matrix (Fin k) (Fin r₀) ℝ) :
    Prop where
  /-- The columns of the list. -/
  cols : ∀ j, ∑ x, |S₀ x j| ≤ 1
  /-- The frame is orthonormal. -/
  frame : V₀ᵀ * V₀ = 1

/-- `‖S₀V₀w‖₁ ≤ √k|w|`, §35.5 [sub:compress-6]. -/
theorem listFrame_l1 {k r₀ : ℕ} {S₀ : Matrix (Site l) (Fin k) ℝ} {V₀ : Matrix (Fin k) (Fin r₀) ℝ}
    (H : ListFrame S₀ V₀) (w : Fin r₀ → ℝ) :
    ∑ x, |((S₀ * V₀) *ᵥ w) x| ≤ √k * √(∑ i, w i ^ 2) := by
  obtain ⟨v, hv⟩ : ∃ v, v = V₀ *ᵥ w := ⟨_, rfl⟩
  have hnorm : ∑ j, v j ^ 2 = ∑ i, w i ^ 2 := by
    have h1 : v ⬝ᵥ v = w ⬝ᵥ w := by
      calc v ⬝ᵥ v = (w ᵥ* V₀ᵀ) ⬝ᵥ (V₀ *ᵥ w) := by rw [vecMul_transpose, ← hv]
        _ = w ⬝ᵥ ((V₀ᵀ * V₀) *ᵥ w) := by rw [← dotProduct_mulVec, mulVec_mulVec]
        _ = w ⬝ᵥ w := by rw [H.frame, one_mulVec]
    simpa only [dotProduct, ← pow_two] using h1
  rw [← mulVec_mulVec, ← hv, ← hnorm]
  calc ∑ x, |(S₀ *ᵥ v) x| ≤ ∑ x, ∑ j, |S₀ x j| * |v j| := by
        refine Finset.sum_le_sum fun x _ => ?_
        simp only [mulVec, dotProduct, ← abs_mul]
        exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, (∑ x, |S₀ x j|) * |v j| := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
    _ ≤ ∑ j, 1 * |v j| :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (H.cols j) (abs_nonneg _)
    _ ≤ √(∑ _j : Fin k, (1 : ℝ) ^ 2) * √(∑ j, |v j| ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = √k * √(∑ j, v j ^ 2) := by simp [sq_abs]

/-- The Gram form of a list is the form of `Im G` at the combined column. -/
private theorem jlist_gram_form {k : ℕ} (d : RespData l) (S : Matrix (Site l) (Fin k) ℝ)
    (w : Fin k → ℝ) :
    w ⬝ᵥ (srcGram d S *ᵥ w) = (S *ᵥ w) ⬝ᵥ (d.G.map Complex.im *ᵥ (S *ᵥ w)) := by
  unfold srcGram
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

omit [NeZero l] in
/-- The weight is between `0` and `1`. -/
private theorem jlist_w {ℓ : ℝ} (hℓ : 0 < ℓ) (m : ℕ) (x y : Site l) :
    0 ≤ jumpW ℓ m x y ∧ jumpW ℓ m x y ≤ 1 := by
  have h : 0 ≤ (torusDist x y : ℝ) / ℓ := by positivity
  unfold jumpW
  exact ⟨by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))⟩

omit [NeZero l] in
/-- The weight is symmetric. -/
private theorem jlist_w_comm (ℓ : ℝ) (m : ℕ) (x y : Site l) : jumpW ℓ m x y = jumpW ℓ m y x := by
  have h : torusDist x y = torusDist y x := by
    unfold torusDist cyclicDist
    rw [min_comm (x.1 - y.1).val, min_comm (x.2 - y.2).val]
  unfold jumpW
  rw [h]

/-- The Gram form changes by at most `ε‖ξ‖₁²`. -/
private theorem jlist_gram_diff {m k : ℕ} {b ε : ℝ} {d d' : RespData l} (H : JumpPair m b ε d d')
    (S : Matrix (Site l) (Fin k) ℝ) (w : Fin k → ℝ) :
    |w ⬝ᵥ (srcGram d' S *ᵥ w) - w ⬝ᵥ (srcGram d S *ᵥ w)| ≤ ε * (∑ x, |(S *ᵥ w) x|) ^ 2 := by
  rw [jlist_gram_form, jlist_gram_form, ← dotProduct_sub, ← sub_mulVec]
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = S *ᵥ w := ⟨_, rfl⟩
  rw [← hξ]
  have hℓ : 0 < ellOf d := by linarith [H.var.2]
  have hM : ∀ x z, |(d'.G.map Complex.im - d.G.map Complex.im) x z| ≤ ε := fun x z => by
    have h1 : (d'.G.map Complex.im - d.G.map Complex.im) x z = ((d'.G - d.G) x z).im := by
      simp only [Matrix.sub_apply, Matrix.map_apply, Complex.sub_im]
    rw [h1]
    exact (Complex.abs_im_le_norm _).trans ((H.near x z).trans
      (mul_le_of_le_one_right H.range.2 (jlist_w hℓ m x z).2))
  have hrow : ∀ x, |((d'.G.map Complex.im - d.G.map Complex.im) *ᵥ ξ) x| ≤ ε * ∑ z, |ξ z| :=
    fun x => by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hM x z) (abs_nonneg _)
  calc _ ≤ ∑ x, |ξ x| * (ε * ∑ z, |ξ z|) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hrow x) (abs_nonneg _)
    _ = ε * (∑ x, |ξ x|) ^ 2 := by
        rw [← Finset.sum_mul]
        ring

/-- The Gram matrix `Y₀ = V₀ᵗS₀ᵗ(Im G)S₀V₀` changes by at most `kε` in norm, and, if
`Y₀ ≥ e^{−b'}`, by at most the relative error `kεe^{b'}`, §35.5 [sub:compress-6]. -/
theorem jump_gram {m k r₀ : ℕ} {b ε b' : ℝ} {d d' : RespData l} (H : JumpPair m b ε d d')
    {S₀ : Matrix (Site l) (Fin k) ℝ} {V₀ : Matrix (Fin k) (Fin r₀) ℝ} (hS : ListFrame S₀ V₀)
    (hlow : ∀ w : Fin r₀ → ℝ, Real.exp (-b') * ∑ i, w i ^ 2 ≤ w ⬝ᵥ (srcGram d (S₀ * V₀) *ᵥ w))
    (w : Fin r₀ → ℝ) :
    |w ⬝ᵥ (srcGram d' (S₀ * V₀) *ᵥ w) - w ⬝ᵥ (srcGram d (S₀ * V₀) *ᵥ w)| ≤
        k * ε * ∑ i, w i ^ 2 ∧
      (1 - k * ε * Real.exp b') * (w ⬝ᵥ (srcGram d (S₀ * V₀) *ᵥ w)) ≤
        w ⬝ᵥ (srcGram d' (S₀ * V₀) *ᵥ w) ∧
      w ⬝ᵥ (srcGram d' (S₀ * V₀) *ᵥ w) ≤
        (1 + k * ε * Real.exp b') * (w ⬝ᵥ (srcGram d (S₀ * V₀) *ᵥ w)) := by
  have hε := H.range.2
  have hW : 0 ≤ ∑ i, w i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have habs : |w ⬝ᵥ (srcGram d' (S₀ * V₀) *ᵥ w) - w ⬝ᵥ (srcGram d (S₀ * V₀) *ᵥ w)| ≤
      k * ε * ∑ i, w i ^ 2 := by
    have h1 : (∑ x, |((S₀ * V₀) *ᵥ w) x|) ^ 2 ≤ k * ∑ i, w i ^ 2 := by
      refine (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (listFrame_l1 hS w) 2).trans_eq ?_
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k), Real.sq_sqrt hW]
    refine (jlist_gram_diff H (S₀ * V₀) w).trans ((mul_le_mul_of_nonneg_left h1 hε).trans_eq ?_)
    ring
  have hq : ∑ i, w i ^ 2 ≤ Real.exp b' * (w ⬝ᵥ (srcGram d (S₀ * V₀) *ᵥ w)) := by
    have h1 := mul_le_mul_of_nonneg_left (hlow w) (Real.exp_pos b').le
    rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h1
  have hrel : |w ⬝ᵥ (srcGram d' (S₀ * V₀) *ᵥ w) - w ⬝ᵥ (srcGram d (S₀ * V₀) *ᵥ w)| ≤
      k * ε * Real.exp b' * (w ⬝ᵥ (srcGram d (S₀ * V₀) *ᵥ w)) := by
    refine habs.trans ((mul_le_mul_of_nonneg_left hq (by positivity)).trans_eq ?_)
    ring
  obtain ⟨h1, h2⟩ := abs_le.1 hrel
  exact ⟨habs, by linarith, by linarith⟩

omit [NeZero l] in
/-- The fourth power of the `ℓ⁴` norm. -/
private theorem jlist_norm4 [Fintype (Site l)] (u : Site l → ℂ) :
    ‖WithLp.toLp 4 u‖ ^ 4 = ∑ a, ‖u a‖ ^ 4 := by
  have h4 : (4 : ENNReal).toReal = (4 : ℝ) := ENNReal.toReal_ofNat 4
  have h0 : 0 ≤ ∑ a, ‖u a‖ ^ (4 : ℝ) :=
    Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
  rw [PiLp.norm_eq_sum (by rw [h4]; norm_num), h4]
  simp only
  rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
  norm_num

/-- `‖RGSw‖_{4,c}⁴ = 𝔪β‖GSw‖₄⁴` for a state with positive field. -/
private theorem jlist_fourth_eq {k : ℕ} {d : RespData l} (hm : 0 < d.m) (hβ : 0 < d.β)
    (hy : ∀ a, 0 < d.y a) (S : Matrix (Site l) (Fin k) ℝ) (w : Fin k → ℝ) :
    wNorm 4 d.mass (srcU d S *ᵥ fun i => (w i : ℂ)) ^ 4 =
      d.m * d.β * ∑ a, ‖(d.G *ᵥ fun z => (((S *ᵥ w) z : ℝ) : ℂ)) a‖ ^ 4 := by
  have hmass : ∀ a, 0 < d.mass a := fun a => by
    unfold RespData.mass RespData.h
    exact mul_pos (div_pos hβ hm) (pow_pos (hy a) 2)
  have h0 : 0 ≤ ∑ a, d.mass a ^ (1 - 4 / 2 : ℝ) *
      ‖(srcU d S *ᵥ fun i => (w i : ℂ)) a‖ ^ (4 : ℝ) :=
    Finset.sum_nonneg fun a _ =>
      mul_nonneg (Real.rpow_nonneg (hmass a).le _) (Real.rpow_nonneg (norm_nonneg _) _)
  unfold wNorm
  rw [← Real.rpow_natCast, ← Real.rpow_mul h0,
    show (1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hS : (S.map Complex.ofReal *ᵥ fun i => (w i : ℂ)) = fun z => (((S *ᵥ w) z : ℝ) : ℂ) :=
    funext fun z => (RingHom.map_mulVec Complex.ofRealHom S w z).symm
  have hU : (srcU d S *ᵥ fun i => (w i : ℂ)) a =
      ((Real.sqrt (d.β * d.y a) : ℝ) : ℂ) * (d.G *ᵥ fun z => (((S *ᵥ w) z : ℝ) : ℂ)) a := by
    unfold srcU
    rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_diagonal, hS]
  have h4 : ∀ t : ℝ, t ^ (4 : ℝ) = t ^ 4 := fun t => by
    exact_mod_cast Real.rpow_natCast t 4
  have hs : Real.sqrt (d.β * d.y a) ^ 4 = (d.β * d.y a) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (mul_pos hβ (hy a)).le]
  rw [hU, show (1 - 4 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, h4, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, hs]
  unfold RespData.mass RespData.h
  have := (hy a).ne'
  have := hm.ne'
  have := hβ.ne'
  field_simp

/-- `‖(G' − G)ξ‖₄⁴ ≤ ε⁴‖ξ‖₁⁴ · (row sum of the weight)`. -/
private theorem jlist_delta {m : ℕ} {b ε R : ℝ} {d d' : RespData l} (H : JumpPair m b ε d d')
    (hR : WMass (l := l) (ellOf d) m (fun _ => 1) R) (ξ : Site l → ℝ) :
    ∑ a, ‖(d'.G *ᵥ fun z => (ξ z : ℂ)) a - (d.G *ᵥ fun z => (ξ z : ℂ)) a‖ ^ 4 ≤
      (ε * ∑ z, |ξ z|) ^ 4 * R := by
  have hℓ : 0 < ellOf d := by linarith [H.var.2]
  have hε := H.range.2
  obtain ⟨P, hP⟩ : ∃ P, P = ∑ z, |ξ z| := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := hP ▸ Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨T, hT⟩ : ∃ T : Site l → ℝ, T = fun a => ∑ z, jumpW (ellOf d) m a z * |ξ z| := ⟨_, rfl⟩
  have hT0 : ∀ a, 0 ≤ T a := fun a => by
    rw [hT]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (jlist_w hℓ m a z).1 (abs_nonneg _)
  have hTP : ∀ a, T a ≤ P := fun a => by
    rw [hT, hP]
    exact Finset.sum_le_sum fun z _ => mul_le_of_le_one_left (abs_nonneg _) (jlist_w hℓ m a z).2
  have hsum : ∑ a, T a ≤ P * R := by
    rw [hT, hP, Finset.sum_mul]
    simp only
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [← Finset.sum_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h1 := hR z
    simp only [mul_one] at h1
    refine le_of_eq_of_le (Finset.sum_congr rfl fun a _ => ?_) h1
    exact jlist_w_comm _ _ _ _
  have hrow : ∀ a, ‖(d'.G *ᵥ fun z => (ξ z : ℂ)) a - (d.G *ᵥ fun z => (ξ z : ℂ)) a‖ ≤
      ε * T a := fun a => by
    have h1 : (d'.G *ᵥ fun z => (ξ z : ℂ)) a - (d.G *ᵥ fun z => (ξ z : ℂ)) a =
        ∑ z, (d'.G - d.G) a z * (ξ z : ℂ) := by
      simp only [mulVec, dotProduct, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
    rw [h1, hT]
    simp only
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (H.near a z) (abs_nonneg _)
  rw [← hP]
  calc _ ≤ ∑ a, ε ^ 4 * P ^ 3 * T a := by
        refine Finset.sum_le_sum fun a _ => ?_
        refine (pow_le_pow_left₀ (norm_nonneg _) (hrow a) 4).trans ?_
        have h3 : T a ^ 4 ≤ P ^ 3 * T a := by
          rw [pow_succ]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hT0 a) (hTP a) 3) (hT0 a)
        rw [mul_pow, mul_assoc]
        exact mul_le_mul_of_nonneg_left h3 (pow_nonneg hε 4)
    _ = ε ^ 4 * P ^ 3 * ∑ a, T a := by rw [Finset.mul_sum]
    _ ≤ ε ^ 4 * P ^ 3 * (P * R) := by
        exact mul_le_mul_of_nonneg_left hsum (mul_nonneg (pow_nonneg hε 4) (pow_nonneg hP0 3))
    _ = _ := by ring

/-- The change of the fourth norm of a list is at most `C𝔪ε‖Sw‖₁`. -/
private theorem jlist_fourth_diff {m k : ℕ} {b ε C : ℝ} {d d' : RespData l}
    (H : JumpPair m b ε d d') (hC : 1 ≤ C)
    (hR : WMass (l := l) (ellOf d) m (fun _ => 1) (C * ellOf d ^ 2))
    (hε : Real.exp b * ε ≤ 1 / 2) (S : Matrix (Site l) (Fin k) ℝ) (w : Fin k → ℝ) :
    |wNorm 4 d'.mass (srcU d' S *ᵥ fun i => (w i : ℂ)) -
        wNorm 4 d.mass (srcU d S *ᵥ fun i => (w i : ℂ))| ≤
      C * d.m * ε * ∑ x, |(S *ᵥ w) x| := by
  have : Fact (1 ≤ (4 : ENNReal)) := ⟨by norm_num⟩
  have hm1 := H.size.1
  have hm : 0 < d.m := by linarith
  have hβ := H.var.1
  have hε0 := H.range.2
  have hm' : 0 < d'.m := by rw [H.size_eq]; exact hm
  have hβ' : 0 < d'.β := by rw [H.var_eq]; exact hβ
  have hy : ∀ a, 0 < d.y a := fun a => lt_of_lt_of_le (Real.exp_pos _) (H.low a)
  have hy' : ∀ a, 0 < d'.y a := fun a => by
    have h1 := (jump_field H hε a).2.1
    have h2 := (abs_le.1 (h1.trans hε)).1
    have h3 : 0 < d'.y a / d.y a := by linarith
    have h4 := mul_pos h3 (hy a)
    rwa [div_mul_cancel₀ _ (hy a).ne'] at h4
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = S *ᵥ w := ⟨_, rfl⟩
  have hF := jlist_fourth_eq hm hβ hy S w
  have hF' := jlist_fourth_eq hm' hβ' hy' S w
  rw [H.size_eq, H.var_eq] at hF'
  rw [← hξ] at hF hF' ⊢
  obtain ⟨u, hu⟩ : ∃ u, u = d.G *ᵥ fun z => (ξ z : ℂ) := ⟨_, rfl⟩
  obtain ⟨u', hu'⟩ : ∃ u', u' = d'.G *ᵥ fun z => (ξ z : ℂ) := ⟨_, rfl⟩
  rw [← hu] at hF
  rw [← hu'] at hF'
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = √(√(d.m * d.β)) := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := hκ ▸ Real.sqrt_nonneg _
  have hκ4 : κ ^ 4 = d.m * d.β := by
    rw [hκ, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (mul_pos hm hβ).le]
  have hroot : ∀ (e : RespData l) (v : Site l → ℂ),
      (∀ a, 0 ≤ e.mass a) → 0 ≤ wNorm 4 e.mass v := fun e v he => by
    unfold wNorm
    exact Real.rpow_nonneg (Finset.sum_nonneg fun a _ =>
      mul_nonneg (Real.rpow_nonneg (he a) _) (Real.rpow_nonneg (norm_nonneg _) _)) _
  have hmass : ∀ e : RespData l, 0 < e.m → 0 < e.β → ∀ a, 0 ≤ e.mass a := fun e h1 h2 a => by
    unfold RespData.mass RespData.h
    exact mul_nonneg (div_pos h2 h1).le (sq_nonneg _)
  have key : ∀ (F : ℝ) (v : Site l → ℂ), 0 ≤ F → F ^ 4 = d.m * d.β * ∑ a, ‖v a‖ ^ 4 →
      F = κ * ‖WithLp.toLp 4 v‖ := fun F v h0 h4 => by
    refine (pow_left_inj₀ h0 (mul_nonneg hκ0 (norm_nonneg _)) (by norm_num : (4 : ℕ) ≠ 0)).1 ?_
    rw [h4, mul_pow, hκ4, jlist_norm4]
  rw [key _ u (hroot d _ (hmass d hm hβ)) hF, key _ u' (hroot d' _ (hmass d' hm' hβ')) hF',
    ← mul_sub, abs_mul, abs_of_nonneg hκ0]
  refine (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) hκ0).trans ?_
  rw [← WithLp.toLp_sub]
  obtain ⟨P, hP⟩ : ∃ P, P = ∑ x, |ξ x| := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := hP ▸ Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [← hP]
  have hsize : d.β * ellOf d ^ 2 = d.m := by
    have h1 : 0 < d.h := by unfold RespData.h; exact div_pos hβ hm
    unfold ellOf
    rw [div_pow, one_pow, Real.sq_sqrt h1.le]
    unfold RespData.h
    field_simp
  have hC0 : 0 ≤ C := by linarith
  refine (pow_le_pow_iff_left₀ (mul_nonneg hκ0 (norm_nonneg _))
    (mul_nonneg (mul_nonneg (mul_nonneg hC0 hm.le) hε0) hP0) (by norm_num : (4 : ℕ) ≠ 0)).1 ?_
  have hd := jlist_delta H hR ξ
  rw [← hu, ← hu', ← hP] at hd
  rw [mul_pow, hκ4, jlist_norm4]
  simp only [Pi.sub_apply]
  refine (mul_le_mul_of_nonneg_left hd (mul_pos hm hβ).le).trans ?_
  have hpow : C * d.m ^ 2 ≤ (C * d.m) ^ 4 := by
    rw [mul_pow]
    exact mul_le_mul (le_self_pow₀ hC (by norm_num)) (pow_le_pow_right₀ hm1 (by norm_num))
      (sq_nonneg _) (pow_nonneg hC0 4)
  calc d.m * d.β * ((ε * P) ^ 4 * (C * ellOf d ^ 2))
      = C * (d.m * (d.β * ellOf d ^ 2)) * (ε * P) ^ 4 := by ring
    _ = C * d.m ^ 2 * (ε * P) ^ 4 := by rw [hsize]; ring
    _ ≤ (C * d.m) ^ 4 * (ε * P) ^ 4 :=
        mul_le_mul_of_nonneg_right hpow (pow_nonneg (mul_nonneg hε0 hP0) 4)
    _ = (C * d.m * ε * P) ^ 4 := by ring

/-- The change of the fourth norm on a frame is at most `Ce^bε√k|w|`. -/
private theorem jlist_fourth_frame {m k r₀ : ℕ} {b ε C : ℝ} {d d' : RespData l}
    (H : JumpPair m b ε d d') (hC : 1 ≤ C)
    (hR : WMass (l := l) (ellOf d) m (fun _ => 1) (C * ellOf d ^ 2))
    (hε : Real.exp b * ε ≤ 1 / 2) {S₀ : Matrix (Site l) (Fin k) ℝ}
    {V₀ : Matrix (Fin k) (Fin r₀) ℝ} (hS : ListFrame S₀ V₀) (w : Fin r₀ → ℝ) :
    |wNorm 4 d'.mass (srcU d' (S₀ * V₀) *ᵥ fun i => (w i : ℂ)) -
        wNorm 4 d.mass (srcU d (S₀ * V₀) *ᵥ fun i => (w i : ℂ))| ≤
      C * Real.exp b * ε * (√k * √(∑ i, w i ^ 2)) := by
  have hε0 := H.range.2
  have hC0 : 0 ≤ C := by linarith
  have hm : d.m ≤ Real.exp b :=
    (Real.log_le_iff_le_exp (by linarith [H.size.1])).1 H.size.2
  refine (jlist_fourth_diff H hC hR hε (S₀ * V₀) w).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hC0) hε0)
    (listFrame_l1 hS w) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (mul_nonneg (mul_nonneg hC0 (Real.exp_pos _).le) hε0)

/-- The fourth norm `‖RGS₀V₀w‖_{4,c}` changes by at most `√k·Cεe^{Cb}|w|`, §35.5
[sub:compress-6]. -/
theorem jump_fourth (m : ℕ) (hm : 3 ≤ m) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (l : ℕ) [NeZero l] (b ε : ℝ)
    (d d' : RespData l) (k r₀ : ℕ) (S₀ : Matrix (Site l) (Fin k) ℝ)
    (V₀ : Matrix (Fin k) (Fin r₀) ℝ),
    JumpPair m b ε d d' → C * ε * Real.exp (C * b) ≤ 1 → ListFrame S₀ V₀ → ∀ w : Fin r₀ → ℝ,
      |wNorm 4 d'.mass (srcU d' (S₀ * V₀) *ᵥ fun i => (w i : ℂ)) -
          wNorm 4 d.mass (srcU d (S₀ * V₀) *ᵥ fun i => (w i : ℂ))| ≤
        √k * (C * ε * Real.exp (C * b)) * √(∑ i, w i ^ 2) := by
  obtain ⟨C, hC, HC⟩ := wMass_one m hm
  have h2 : 2 ≤ max 2 C := le_max_left _ _
  have hCC : C ≤ max 2 C := le_max_right _ _
  refine ⟨max 2 C, by linarith, fun l _ b ε d d' k r₀ S₀ V₀ H hsmall hS w => ?_⟩
  have hε0 := H.range.2
  have hb : 1 ≤ b := H.range.1
  have hexp : Real.exp b ≤ Real.exp (max 2 C * b) :=
    Real.exp_le_exp.2 (le_mul_of_one_le_left (by linarith) (by linarith))
  have hε : Real.exp b * ε ≤ 1 / 2 := by
    have h1 : 2 * ε * Real.exp b ≤ max 2 C * ε * Real.exp (max 2 C * b) :=
      mul_le_mul (mul_le_mul_of_nonneg_right h2 hε0) hexp (Real.exp_pos _).le
        (mul_nonneg (by linarith) hε0)
    linarith
  refine (jlist_fourth_frame H hC (HC l _ H.var.2) hε hS w).trans ?_
  have h3 : C * Real.exp b * ε ≤ max 2 C * ε * Real.exp (max 2 C * b) := by
    rw [mul_right_comm]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hCC hε0) hexp (Real.exp_pos _).le
      (mul_nonneg (by linarith) hε0)
  refine (mul_le_mul_of_nonneg_right h3
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).trans_eq ?_
  ring

end AndersonEdge
