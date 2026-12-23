module

public import Anderson2D.Stage.UnitFrame

/-!
# Shifted resolvents in the mixed norm

The deterministic part of §14.3 of Proposition 8 [wa:prop]: the shifted resolvents of (14.8)
[wa:fixed] in counting coordinates, their Ward identities, and the comparison of widths.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

section Norm

variable {ι : Type*} [Fintype ι]

/-- The counting norm `‖f‖_{4/3}`. -/
def fixed_N (f : ι → ℂ) : ℝ := (∑ a, ‖f a‖ ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ)

/-- `‖M‖_{4/3 → 4} ≤ T` in counting norms, in the bilinear form. -/
def fixed_Mix (M : Matrix ι ι ℂ) (T : ℝ) : Prop :=
  ∀ g f : ι → ℂ, ‖g ⬝ᵥ (M *ᵥ f)‖ ≤ T * fixed_N g * fixed_N f

private theorem fs_S_nonneg (f : ι → ℂ) : 0 ≤ ∑ a, ‖f a‖ ^ (4 / 3 : ℝ) :=
  Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _

/-- `‖f‖_{4/3} ≥ 0`. -/
theorem fixed_N_nonneg (f : ι → ℂ) : 0 ≤ fixed_N f :=
  Real.rpow_nonneg (fs_S_nonneg f) _

/-- `‖f̄‖_{4/3} = ‖f‖_{4/3}`. -/
theorem fixed_N_star (f : ι → ℂ) : fixed_N (star f) = fixed_N f := by
  simp [fixed_N]

/-- A mixed bound passes to a larger constant. -/
theorem fixed_mix_mono {M : Matrix ι ι ℂ} {T T' : ℝ} (h : fixed_Mix M T)
    (hT : T ≤ T') : fixed_Mix M T' := fun g f =>
  (h g f).trans (by
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right hT 
      (mul_nonneg (fixed_N_nonneg g) (fixed_N_nonneg f)))

/-- Mixed bounds add. -/
theorem fixed_mix_add {M M' : Matrix ι ι ℂ} {T T' : ℝ} (h : fixed_Mix M T)
    (h' : fixed_Mix M' T') : fixed_Mix (M + M') (T + T') := fun g f => by
  rw [add_mulVec, dotProduct_add]
  refine (norm_add_le _ _).trans ((add_le_add (h g f) (h' g f)).trans_eq (by ring))

/-- Mixed bounds under scalars. -/
theorem fixed_mix_smul {M : Matrix ι ι ℂ} {T : ℝ} (h : fixed_Mix M T) (c : ℂ) :
    fixed_Mix (c • M) (‖c‖ * T) := fun g f => by
  rw [smul_mulVec, dotProduct_smul, norm_smul]
  exact (mul_le_mul_of_nonneg_left (h g f) (norm_nonneg c)).trans_eq (by ring)

/-- `Σ|f|² ≤ ‖f‖²_{4/3}`. -/
theorem fixed_l2_le (f : ι → ℂ) : ∑ a, ‖f a‖ ^ 2 ≤ fixed_N f ^ 2 := by
  set S := ∑ a, ‖f a‖ ^ (4 / 3 : ℝ) with hS
  have hS0 : 0 ≤ S := fs_S_nonneg f
  have h1 : ∀ a, ‖f a‖ ^ 2 ≤ ‖f a‖ ^ (4 / 3 : ℝ) * S ^ (1 / 2 : ℝ) := fun a => by
    have h2 : ‖f a‖ ^ (4 / 3 : ℝ) ≤ S :=
      Finset.single_le_sum (f := fun a => ‖f a‖ ^ (4 / 3 : ℝ))
        (fun a _ => Real.rpow_nonneg (norm_nonneg _) _) (Finset.mem_univ a)
    have h3 := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) h2
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_mul (norm_nonneg _)] at h3
    calc ‖f a‖ ^ 2 = ‖f a‖ ^ (4 / 3 : ℝ) * ‖f a‖ ^ (4 / 3 * (1 / 2) : ℝ) := by
          rw [← Real.rpow_add' (norm_nonneg _) (by norm_num)]
          norm_num [Real.rpow_two]
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg (norm_nonneg _) _)
  calc ∑ a, ‖f a‖ ^ 2 ≤ ∑ a, ‖f a‖ ^ (4 / 3 : ℝ) * S ^ (1 / 2 : ℝ) :=
        Finset.sum_le_sum fun a _ => h1 a
    _ = S * S ^ (1 / 2 : ℝ) := by rw [← Finset.sum_mul]
    _ = fixed_N f ^ 2 := by
      rw [fixed_N, ← Real.rpow_natCast, ← Real.rpow_mul hS0]
      nth_rewrite 1 [← Real.rpow_one S]
      rw [← Real.rpow_add' hS0 (by norm_num)]
      norm_num

/-- `(Σ|Mf|⁴) ≤ (T‖f‖)⁴` from the bilinear bound. -/
theorem fixed_l4_le {M : Matrix ι ι ℂ} {T : ℝ} (hT : 0 ≤ T) (h : fixed_Mix M T)
    (f : ι → ℂ) : ∑ a, ‖(M *ᵥ f) a‖ ^ 4 ≤ (T * fixed_N f) ^ 4 := by
  set z := M *ᵥ f with hz
  set S := ∑ a, ‖z a‖ ^ 4 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun a _ => by positivity
  have hB : 0 ≤ T * fixed_N f := mul_nonneg hT (fixed_N_nonneg f)
  let y : ι → ℂ := fun a => ((‖z a‖ ^ 2 : ℝ) : ℂ) * star (z a)
  have hpair : y ⬝ᵥ z = (S : ℂ) := by
    simp only [dotProduct, y, hS]
    push_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_assoc, Complex.star_def, Complex.conj_mul']
    ring
  have hy : fixed_N y = S ^ (3 / 4 : ℝ) := by
    unfold fixed_N
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    have : ‖y a‖ = ‖z a‖ ^ 3 := by
      simp only [y, norm_mul, Complex.norm_real, norm_star, Real.norm_eq_abs, abs_pow, abs_norm]
      ring
    rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  have h1 := h y f
  rw [← hz, hpair, hy, Complex.norm_real, Real.norm_of_nonneg hS0] at h1
  rcases hS0.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · have h34 : 0 < S ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos h0 _
    have hsplit : S = S ^ (1 / 4 : ℝ) * S ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add h0]; norm_num
    have h2 : S ^ (1 / 4 : ℝ) ≤ T * fixed_N f := by
      refine le_of_mul_le_mul_right ?_ h34
      rw [← hsplit]
      linarith
    calc S = (S ^ (1 / 4 : ℝ)) ^ 4 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hS0]; norm_num
      _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg hS0 _) h2 4

/-- Hölder: `Σ|g||z| ≤ ‖g‖_{4/3}·B` if `Σ|z|⁴ ≤ B⁴`. -/
theorem fixed_holder (g z : ι → ℂ) {B : ℝ} (hB : 0 ≤ B) (hz : ∑ a, ‖z a‖ ^ 4 ≤ B ^ 4) :
    ∑ a, ‖g a‖ * ‖z a‖ ≤ fixed_N g * B := by
  have hpq : (4 / 3 : ℝ).HolderConjugate 4 :=
    ⟨by norm_num, by norm_num, by norm_num⟩
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hpq
    (f := fun a => ‖g a‖) (g := fun a => ‖z a‖)
    (fun a _ => norm_nonneg _) (fun a _ => norm_nonneg _)
  refine h.trans ?_
  have e : (1 : ℝ) / (4 / 3) = 3 / 4 := by norm_num
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (fixed_N_nonneg g)
  have e4 : ∀ a, ‖z a‖ ^ (4 : ℝ) = ‖z a‖ ^ 4 := fun a => by
    rw [← Real.rpow_natCast]; norm_num
  simp only [e4]
  calc (∑ a, ‖z a‖ ^ 4) ^ (1 / 4 : ℝ) ≤ (B ^ 4) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun a _ => by positivity) hz (by norm_num)
    _ = B := by rw [← Real.rpow_natCast, ← Real.rpow_mul hB]; norm_num

/-- Cauchy–Schwarz with bounds of the two sums of squares. -/
theorem fixed_cs2 {κ : Type*} (s : Finset κ) (a b : κ → ℝ) {A B : ℝ} (hA : 0 ≤ A)
    (hB : 0 ≤ B) (ha : ∑ k ∈ s, a k ^ 2 ≤ A ^ 2) (hb : ∑ k ∈ s, b k ^ 2 ≤ B ^ 2) :
    ∑ k ∈ s, a k * b k ≤ A * B := by
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq s a b
  have h2 : (∑ k ∈ s, a k * b k) ^ 2 ≤ (A * B) ^ 2 := by
    rw [mul_pow]
    exact h1.trans (mul_le_mul ha hb (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq h2 (mul_nonneg hA hB))

end Norm

section Res

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `G = (A − i diag b)⁻¹` for a real symmetric `A` and a positive `b`. -/
def fixed_Res (G : Matrix ι ι ℂ) (A : Matrix ι ι ℝ) (b : ι → ℝ) : Prop :=
  Aᵀ = A ∧ (∀ a, 0 < b a) ∧
    (A.map Complex.ofReal - diagonal fun a => Complex.I * (b a : ℂ)) * G = 1

/-- `Im ⟨f, Gf⟩ ≤ T‖f‖²_{4/3}`. -/
def fixed_Form (G : Matrix ι ι ℂ) (T : ℝ) : Prop :=
  ∀ f : ι → ℂ, (star f ⬝ᵥ (G *ᵥ f)).im ≤ T * fixed_N f ^ 2

variable {G G' : Matrix ι ι ℂ} {A : Matrix ι ι ℝ} {b b' : ι → ℝ}

omit [Fintype ι] in
private theorem fs_pencil_H (hA : Aᵀ = A) :
    (A.map Complex.ofReal - diagonal fun a => Complex.I * (b a : ℂ))ᴴ =
      A.map Complex.ofReal + diagonal fun a => Complex.I * (b a : ℂ) := by
  ext x z
  have hxz : A z x = A x z := by rw [← transpose_apply A, hA]
  by_cases h : x = z
  · subst h; simp
  · simp [h, Ne.symm h, hxz]

/-- The resolvent is a left inverse as well. -/
theorem fixed_res_left (h : fixed_Res G A b) :
    G * (A.map Complex.ofReal - diagonal fun a => Complex.I * (b a : ℂ)) = 1 :=
  mul_eq_one_comm.1 h.2.2

/-- The resolvent of a real symmetric pencil is symmetric. -/
theorem fixed_res_symm (h : fixed_Res G A b) : Gᵀ = G := by
  have h1 : Gᵀ * (A.map Complex.ofReal - diagonal fun a => Complex.I * (b a : ℂ)) = 1 := by
    have := congrArg transpose h.2.2
    rw [transpose_mul, transpose_one, transpose_sub, diagonal_transpose, ← transpose_map, h.1]
      at this
    exact this
  calc Gᵀ = Gᵀ * ((A.map Complex.ofReal - diagonal fun a => Complex.I * (b a : ℂ)) * G) := by
        rw [h.2.2, mul_one]
    _ = G := by rw [← mul_assoc, h1, one_mul]

/-- The Ward identity `Im G = G*[b]G`. -/
theorem fixed_res_imPart (h : fixed_Res G A b) :
    imPart G = Gᴴ * (diagonal fun a => (b a : ℂ)) * G := by
  set P := A.map Complex.ofReal - diagonal fun a => Complex.I * (b a : ℂ) with hP
  have h1 : P * G = 1 := h.2.2
  have h2 : Gᴴ * Pᴴ = 1 := by rw [← conjTranspose_mul, h1, conjTranspose_one]
  have h3 : Pᴴ - P = (2 * Complex.I) • diagonal fun a => (b a : ℂ) := by
    rw [fs_pencil_H h.1, hP]
    ext x z
    by_cases hx : x = z
    · subst hx; simp; ring
    · simp [hx]
  have h4 : G - Gᴴ = Gᴴ * (Pᴴ - P) * G := by
    rw [mul_sub, sub_mul, h2, one_mul, mul_assoc, h1, mul_one]
  rw [imPart, h4, h3, Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ (by simp),
    one_smul]

private theorem fs_dot_star (u v : ι → ℂ) (b : ι → ℝ) :
    star u ⬝ᵥ ((diagonal fun a => (b a : ℂ)) *ᵥ v) = ∑ a, (b a : ℂ) * (star (u a) * v a) := by
  simp only [dotProduct, mulVec_diagonal, Pi.star_apply]
  exact Finset.sum_congr rfl fun a _ => by ring

omit [DecidableEq ι] in
private theorem fs_imPart_form (M : Matrix ι ι ℂ) (f : ι → ℂ) :
    star f ⬝ᵥ (imPart M *ᵥ f) = (((star f ⬝ᵥ (M *ᵥ f)).im : ℝ) : ℂ) := by
  have h1 : star f ⬝ᵥ (Mᴴ *ᵥ f) = star (star f ⬝ᵥ (M *ᵥ f)) := by
    rw [← star_dotProduct_star, star_star, star_mulVec, ← dotProduct_mulVec]
  rw [imPart, smul_mulVec, dotProduct_smul, sub_mulVec, dotProduct_sub, h1]
  set z := star f ⬝ᵥ (M *ᵥ f)
  rw [smul_eq_mul, Complex.star_def, Complex.sub_conj]
  field_simp
  push_cast
  ring

/-- `Im ⟨f, Gf⟩ = Σ b|Gf|²`. -/
theorem fixed_res_im (h : fixed_Res G A b) (f : ι → ℂ) :
    (star f ⬝ᵥ (G *ᵥ f)).im = ∑ a, b a * ‖(G *ᵥ f) a‖ ^ 2 := by
  have h1 := fs_imPart_form G f
  rw [fixed_res_imPart h, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    ← star_mulVec, fs_dot_star] at h1
  have h2 : ∑ a, (b a : ℂ) * (star ((G *ᵥ f) a) * (G *ᵥ f) a) =
      ((∑ a, b a * ‖(G *ᵥ f) a‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    exact Finset.sum_congr rfl fun a _ => by rw [Complex.star_def, Complex.conj_mul']
  rw [h2] at h1
  exact (Complex.ofReal_injective h1).symm

omit [DecidableEq ι] in
private theorem fs_cs (u v : ι → ℝ) :
    ∑ a, |u a| * |v a| ≤ Real.sqrt (∑ a, u a ^ 2) * Real.sqrt (∑ a, v a ^ 2) := by
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  refine Real.le_sqrt_of_sq_le ?_
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a => |u a|) (fun a => |v a|)
  simpa only [sq_abs] using this

omit [DecidableEq ι] in
/-- Cauchy–Schwarz for the counting pairing. -/
theorem fixed_cs (u v : ι → ℂ) :
    ∑ a, ‖u a‖ * ‖v a‖ ≤ Real.sqrt (∑ a, ‖u a‖ ^ 2) * Real.sqrt (∑ a, ‖v a‖ ^ 2) := by
  simpa using fs_cs (fun a => ‖u a‖) (fun a => ‖v a‖)

/-- The resolvent is bounded by the inverse of the absorption. -/
theorem fixed_res_op (h : fixed_Res G A b) {b₀ : ℝ} (hb₀ : 0 < b₀)
    (hb : ∀ a, b₀ ≤ b a) (f : ι → ℂ) :
    ∑ a, ‖(G *ᵥ f) a‖ ^ 2 ≤ (b₀⁻¹) ^ 2 * ∑ a, ‖f a‖ ^ 2 := by
  set S := ∑ a, ‖(G *ᵥ f) a‖ ^ 2 with hS
  set F := ∑ a, ‖f a‖ ^ 2 with hF
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hF0 : 0 ≤ F := Finset.sum_nonneg fun a _ => sq_nonneg _
  have h1 : b₀ * S ≤ Real.sqrt F * Real.sqrt S := by
    calc b₀ * S ≤ ∑ a, b a * ‖(G *ᵥ f) a‖ ^ 2 := by
          rw [hS, Finset.mul_sum]
          exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hb a) (sq_nonneg _)
      _ = (star f ⬝ᵥ (G *ᵥ f)).im := (fixed_res_im h f).symm
      _ ≤ ‖star f ⬝ᵥ (G *ᵥ f)‖ := (le_abs_self _).trans (Complex.abs_im_le_norm _)
      _ ≤ ∑ a, ‖f a‖ * ‖(G *ᵥ f) a‖ := (norm_sum_le _ _).trans_eq (by simp)
      _ ≤ _ := fixed_cs _ _
  have h2 : b₀ * Real.sqrt S ≤ Real.sqrt F := by
    rcases hS0.eq_or_lt with h0 | h0
    · rw [← h0, Real.sqrt_zero, mul_zero]; exact Real.sqrt_nonneg _
    · refine le_of_mul_le_mul_right ?_ (Real.sqrt_pos.2 h0)
      rw [mul_assoc, Real.mul_self_sqrt hS0]
      exact h1
  have h3 := pow_le_pow_left₀ (by positivity) h2 2
  rw [mul_pow, Real.sq_sqrt hS0, Real.sq_sqrt hF0] at h3
  rw [inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  linarith

/-- `‖Gf‖₂² ≤ (T/b₀)‖f‖²_{4/3}` from the form bound. -/
theorem fixed_res_l2 (h : fixed_Res G A b) {b₀ T : ℝ} (hb₀ : 0 < b₀)
    (hb : ∀ a, b₀ ≤ b a) (hT : fixed_Form G T) (f : ι → ℂ) :
    ∑ a, ‖(G *ᵥ f) a‖ ^ 2 ≤ T / b₀ * fixed_N f ^ 2 := by
  have h1 := (fixed_res_im h f).symm.le.trans (hT f)
  have h2 : b₀ * ∑ a, ‖(G *ᵥ f) a‖ ^ 2 ≤ ∑ a, b a * ‖(G *ᵥ f) a‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hb a) (sq_nonneg _)
  rw [div_mul_eq_mul_div, le_div_iff₀ hb₀]
  linarith

/-- The rows: `Σ_z|G_xz|² ≤ Im G_xx/b₀`. -/
theorem fixed_res_row (h : fixed_Res G A b) {b₀ : ℝ} (hb₀ : 0 < b₀)
    (hb : ∀ a, b₀ ≤ b a) (x : ι) : ∑ z, ‖G x z‖ ^ 2 ≤ (G x x).im / b₀ := by
  have h1 := fixed_res_im h (Pi.single x 1)
  have hs : ∀ z, G z x = G x z := fun z => by
    conv_lhs => rw [← fixed_res_symm h]
    rfl
  have e : star (Pi.single x (1 : ℂ)) ⬝ᵥ (G *ᵥ Pi.single x 1) = G x x := by
    rw [← Pi.single_star, star_one]
    simp
  rw [e] at h1
  rw [le_div_iff₀ hb₀, h1, Finset.sum_mul]
  refine Finset.sum_le_sum fun z _ => ?_
  have : (G *ᵥ Pi.single x 1) z = G x z := by simp [hs]
  rw [this, mul_comm]
  exact mul_le_mul_of_nonneg_right (hb z) (sq_nonneg _)

omit [DecidableEq ι] in
/-- A mixed bound gives the form bound. -/
theorem fixed_form_of_mix {T : ℝ} (h : fixed_Mix G T) : fixed_Form G T := fun f =>
  ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans
    ((h (star f) f).trans_eq (by rw [fixed_N_star]; ring))

omit [DecidableEq ι] in
/-- The mixed bound of `Im G` gives the form bound. -/
theorem fixed_form_of_imPart {T : ℝ} (h : fixed_Mix (imPart G) T) :
    fixed_Form G T := fun f => by
  have h1 := h (star f) f
  rw [fs_imPart_form, Complex.norm_real, fixed_N_star] at h1
  exact (le_abs_self _).trans (h1.trans_eq (by ring))

/-- The form bound gives the mixed bound of `Im G`. -/
theorem fixed_imPart_of_form (h : fixed_Res G A b) {T : ℝ}
    (hT : fixed_Form G T) : fixed_Mix (imPart G) T := fun g f => by
  have hq : ∀ f, ∑ a, (Real.sqrt (b a) * ‖(G *ᵥ f) a‖) ^ 2 ≤ T * fixed_N f ^ 2 := fun f => by
    refine le_trans (le_of_eq ?_) ((fixed_res_im h f).symm.le.trans (hT f))
    exact Finset.sum_congr rfl fun a _ => by rw [mul_pow, Real.sq_sqrt (h.2.1 a).le]
  have e : g ⬝ᵥ (imPart G *ᵥ f) =
      ∑ a, (b a : ℂ) * (star ((G *ᵥ star g) a) * (G *ᵥ f) a) := by
    rw [fixed_res_imPart h, ← mulVec_mulVec, ← mulVec_mulVec, ← fs_dot_star, star_mulVec,
      star_star, ← dotProduct_mulVec]
  rw [e]
  calc ‖∑ a, (b a : ℂ) * (star ((G *ᵥ star g) a) * (G *ᵥ f) a)‖
      ≤ ∑ a, |Real.sqrt (b a) * ‖(G *ᵥ star g) a‖| * |Real.sqrt (b a) * ‖(G *ᵥ f) a‖| := by
        refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_))
        have hb := (h.2.1 a).le
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), norm_mul, norm_mul,
          norm_star, Complex.norm_real, Real.norm_of_nonneg hb]
        nth_rewrite 1 [← Real.mul_self_sqrt hb]
        ring
    _ ≤ Real.sqrt (T * fixed_N (star g) ^ 2) * Real.sqrt (T * fixed_N f ^ 2) :=
        (fs_cs _ _).trans (mul_le_mul (Real.sqrt_le_sqrt (hq _)) (Real.sqrt_le_sqrt (hq _))
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    _ ≤ T * fixed_N g * fixed_N f := by
        rw [fixed_N_star]
        have hg := fixed_N_nonneg g
        have hf := fixed_N_nonneg f
        rcases le_or_gt 0 T with hT0 | hT0
        · rw [Real.sqrt_mul hT0, Real.sqrt_mul hT0, Real.sqrt_sq hg, Real.sqrt_sq hf]
          nlinarith [Real.mul_self_sqrt hT0, mul_nonneg hg hf]
        · have h0 : ∀ f : ι → ℂ, fixed_N f = 0 := fun f => by
            have h1 := (Finset.sum_nonneg fun a _ => sq_nonneg _).trans (hq f)
            have h2 := fixed_N_nonneg f
            by_contra hne
            have h3 : 0 < fixed_N f ^ 2 := by positivity
            nlinarith
          simp [h0]

omit [DecidableEq ι] in
/-- `Im G = G*[b]G` bounds the entries on the diagonal: `(Im G)_xx = Im G_xx`. -/
theorem fixed_imPart_diag (M : Matrix ι ι ℂ) (x : ι) :
    imPart M x x = (((M x x).im : ℝ) : ℂ) := by
  rw [imPart, Matrix.smul_apply, Matrix.sub_apply, conjTranspose_apply, Complex.star_def,
    Complex.sub_conj, smul_eq_mul]
  field_simp
  push_cast
  ring

/-- Two resolvents of one symmetric pencil: `G' − G = G(i(b' − b))G'`. -/
theorem fixed_res_sub (h : fixed_Res G A b) (h' : fixed_Res G' A b') :
    G' - G = G * (diagonal fun a => Complex.I * ((b' a - b a : ℝ) : ℂ)) * G' := by
  have h1 := fixed_res_left h
  have h2 := h'.2.2
  have e : (diagonal fun a => Complex.I * ((b' a - b a : ℝ) : ℂ)) =
      (A.map Complex.ofReal - diagonal fun a => Complex.I * (b a : ℂ)) -
        (A.map Complex.ofReal - diagonal fun a => Complex.I * (b' a : ℂ)) := by
    ext x z
    by_cases hx : x = z
    · subst hx; simp; ring
    · simp [hx]
  rw [e, mul_sub, sub_mul, h1, one_mul, mul_assoc, h2, mul_one]

/-- Comparison of absorptions: if `|b' − b| ≤ δb` with `δ < 1`, then
`Im ⟨f, G'f⟩ ≤ (1 + δ)(1 − δ)⁻² Im ⟨f, Gf⟩`. -/
theorem fixed_res_cmp (h : fixed_Res G A b) (h' : fixed_Res G' A b') {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ < 1) (hbb : ∀ a, |b' a - b a| ≤ δ * b a) (f : ι → ℂ) :
    (star f ⬝ᵥ (G' *ᵥ f)).im ≤ (1 + δ) / (1 - δ) ^ 2 * (star f ⬝ᵥ (G *ᵥ f)).im := by
  set u := G *ᵥ f with hu
  set u' := G' *ᵥ f with hu'
  let w : ι → ℂ := fun a => Complex.I * ((b' a - b a : ℝ) : ℂ) * u' a
  have hdiff : u' = u + G *ᵥ w := by
    have h1 := congrArg (· *ᵥ f) (fixed_res_sub h h')
    simp only [sub_mulVec, ← mulVec_mulVec] at h1
    have h2 : (diagonal fun a => Complex.I * ((b' a - b a : ℝ) : ℂ)) *ᵥ (G' *ᵥ f) = w := by
      funext a; rw [mulVec_diagonal]
    rw [h2] at h1
    rw [← h1, hu]; abel
  -- the weighted contraction `Σ b|Gw|² ≤ Σ |w|²/b`
  have hcon : ∀ w : ι → ℂ, ∑ a, b a * ‖(G *ᵥ w) a‖ ^ 2 ≤ ∑ a, ‖w a‖ ^ 2 / b a := fun w => by
    have h1 : ∑ a, b a * ‖(G *ᵥ w) a‖ ^ 2 ≤ ∑ a, ‖w a‖ * ‖(G *ᵥ w) a‖ := by
      rw [← fixed_res_im h w]
      refine ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans ?_
      exact (norm_sum_le _ _).trans_eq (by simp)
    have h2 : ∑ a, ‖w a‖ * ‖(G *ᵥ w) a‖ ≤
        ∑ a, (‖w a‖ ^ 2 / b a / 2 + b a * ‖(G *ᵥ w) a‖ ^ 2 / 2) := by
      refine Finset.sum_le_sum fun a _ => ?_
      have hb := h.2.1 a
      rw [div_div, ← sub_nonneg]
      have : ‖w a‖ ^ 2 / (b a * 2) + b a * ‖(G *ᵥ w) a‖ ^ 2 / 2 - ‖w a‖ * ‖(G *ᵥ w) a‖ =
          (‖w a‖ - b a * ‖(G *ᵥ w) a‖) ^ 2 / (2 * b a) := by field_simp; ring
      rw [this]; positivity
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div] at h2
    linarith
  set S := ∑ a, b a * ‖u a‖ ^ 2 with hS
  set S' := ∑ a, b a * ‖u' a‖ ^ 2 with hS'
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun a _ => mul_nonneg (h.2.1 a).le (sq_nonneg _)
  have hS'0 : 0 ≤ S' := Finset.sum_nonneg fun a _ => mul_nonneg (h.2.1 a).le (sq_nonneg _)
  have hw : ∑ a, b a * ‖(G *ᵥ w) a‖ ^ 2 ≤ δ ^ 2 * S' := by
    refine (hcon w).trans ?_
    rw [hS', Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have hb := h.2.1 a
    have h1 : ‖w a‖ ≤ δ * b a * ‖u' a‖ := by
      simp only [w, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hbb a) (norm_nonneg _)
    rw [div_le_iff₀ hb]
    calc ‖w a‖ ^ 2 ≤ (δ * b a * ‖u' a‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = _ := by ring
  have htri : Real.sqrt S' ≤ Real.sqrt S + δ * Real.sqrt S' := by
    have h1 : Real.sqrt S' ≤ Real.sqrt S + Real.sqrt (∑ a, b a * ‖(G *ᵥ w) a‖ ^ 2) := by
      have h2 := Real.Lp_add_le_of_nonneg Finset.univ (p := 2) (by norm_num)
        (f := fun a => Real.sqrt (b a) * ‖u a‖) (g := fun a => Real.sqrt (b a) * ‖(G *ᵥ w) a‖)
        (fun a _ => by positivity) (fun a _ => by positivity)
      have e : ∀ v : ι → ℂ, (∑ a, (Real.sqrt (b a) * ‖v a‖) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
          Real.sqrt (∑ a, b a * ‖v a‖ ^ 2) := fun v => by
        rw [Real.sqrt_eq_rpow]
        congr 1
        exact Finset.sum_congr rfl fun a _ => by
          rw [Real.rpow_two, mul_pow, Real.sq_sqrt (h.2.1 a).le]
      rw [e, e] at h2
      refine le_trans ?_ h2
      rw [Real.sqrt_eq_rpow]
      refine Real.rpow_le_rpow hS'0 (Finset.sum_le_sum fun a _ => ?_) (by norm_num)
      rw [Real.rpow_two, ← mul_add, mul_pow, Real.sq_sqrt (h.2.1 a).le]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (h.2.1 a).le
      rw [hdiff, Pi.add_apply]
      exact norm_add_le _ _
    refine h1.trans (add_le_add le_rfl ?_)
    refine (Real.sqrt_le_sqrt hw).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hδ0]
  have h1δ : 0 < 1 - δ := by linarith
  have hfin : S' ≤ S / (1 - δ) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : (1 - δ) * Real.sqrt S' ≤ Real.sqrt S := by linarith
    have h2 := pow_le_pow_left₀ (mul_nonneg h1δ.le (Real.sqrt_nonneg _)) h1 2
    rw [mul_pow, Real.sq_sqrt hS'0, Real.sq_sqrt hS0] at h2
    linarith
  rw [fixed_res_im h, fixed_res_im h']
  calc ∑ a, b' a * ‖u' a‖ ^ 2 ≤ (1 + δ) * S' := by
        rw [hS', Finset.mul_sum]
        refine Finset.sum_le_sum fun a _ => ?_
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have := (abs_le.1 (hbb a)).2
        linarith
    _ ≤ (1 + δ) * (S / (1 - δ) ^ 2) := mul_le_mul_of_nonneg_left hfin (by linarith)
    _ = _ := by ring

/-- At constant absorptions `w₁ ≤ w`: `Im ⟨f, G_wf⟩ ≤ (w/w₁) Im ⟨f, G_{w₁}f⟩`. -/
theorem fixed_res_const {w₁ w : ℝ} (hw : w₁ ≤ w) (h : fixed_Res G A fun _ => w₁)
    (h' : fixed_Res G' A fun _ => w) (f : ι → ℂ) :
    (star f ⬝ᵥ (G' *ᵥ f)).im ≤ w / w₁ * (star f ⬝ᵥ (G *ᵥ f)).im := by
  rcases isEmpty_or_nonempty ι with hemp | ⟨⟨a₀⟩⟩
  · simp [dotProduct]
  have hw₁ : 0 < w₁ := h.2.1 a₀
  have hw0 : 0 < w := h'.2.1 a₀
  -- `‖(A − iw)z‖² = ‖Az‖² + w²‖z‖²`
  have key : ∀ (w : ℝ) (z : ι → ℂ),
      ∑ a, ‖((A.map Complex.ofReal - diagonal fun _ => Complex.I * (w : ℂ)) *ᵥ z) a‖ ^ 2 =
        (∑ a, ‖(A.map Complex.ofReal *ᵥ z) a‖ ^ 2) + w ^ 2 * ∑ a, ‖z a‖ ^ 2 := fun w z => by
    set y := A.map Complex.ofReal *ᵥ z with hy
    have hreal : (star z ⬝ᵥ y).im = 0 := by
      have hH : (A.map Complex.ofReal).IsHermitian := by
        ext x z
        have : A z x = A x z := by rw [← transpose_apply A, h.1]
        simp [this]
      exact hH.im_star_dotProduct_mulVec_self z
    have e1 : ∀ a, ((A.map Complex.ofReal - diagonal fun _ => Complex.I * (w : ℂ)) *ᵥ z) a =
        y a - Complex.I * w * z a := fun a => by
      rw [sub_mulVec, Pi.sub_apply, mulVec_diagonal]
    have e2 : ∀ a, ‖y a - Complex.I * w * z a‖ ^ 2 =
        ‖y a‖ ^ 2 + w ^ 2 * ‖z a‖ ^ 2 - 2 * w * (star (z a) * y a).im := fun a => by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.star_def, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
      ring
    simp only [e1, e2]
    have e3 : ∑ a, (star (z a) * y a).im = 0 := by
      rw [← hreal, dotProduct, Complex.im_sum]; rfl
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, e3]
    ring
  -- `u₁ = G f`, `u = G'f`: with `z = Gu`, `u = (A − iw₁)z` and `u₁ = (A − iw)z`
  set P₁ := A.map Complex.ofReal - diagonal fun _ => Complex.I * (w₁ : ℂ) with hP₁
  set P := A.map Complex.ofReal - diagonal fun _ => Complex.I * (w : ℂ) with hP
  have hcomm : P * G = G * P := by
    have e : P = P₁ - (Complex.I * ((w - w₁ : ℝ) : ℂ)) • (1 : Matrix ι ι ℂ) := by
      rw [hP, hP₁]
      ext x z
      by_cases hx : x = z
      · subst hx; simp; ring
      · simp [hx]
    rw [e, sub_mul, mul_sub, h.2.2, fixed_res_left h, Matrix.smul_mul, one_mul,
      Matrix.mul_smul, mul_one]
  set z := G *ᵥ (G' *ᵥ f) with hz
  have h1 : P₁ *ᵥ z = G' *ᵥ f := by rw [hz, mulVec_mulVec, h.2.2, one_mulVec]
  have h2 : P *ᵥ z = G *ᵥ f := by
    rw [hz, mulVec_mulVec, hcomm, ← mulVec_mulVec, mulVec_mulVec _ P, h'.2.2, one_mulVec]
  have hle : ∑ a, ‖(G' *ᵥ f) a‖ ^ 2 ≤ ∑ a, ‖(G *ᵥ f) a‖ ^ 2 := by
    rw [← h1, ← h2, key, key]
    have : w₁ ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ hw₁.le hw 2
    have h0 : 0 ≤ ∑ a, ‖z a‖ ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
    nlinarith
  rw [fixed_res_im h, fixed_res_im h', ← Finset.mul_sum, ← Finset.mul_sum]
  calc w * ∑ a, ‖(G' *ᵥ f) a‖ ^ 2 ≤ w * ∑ a, ‖(G *ᵥ f) a‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hle hw0.le
    _ = _ := by field_simp

/-- The mixed norm of `GWG'` from the form bounds of `G`, `G'` and `‖W‖ ≤ w`. -/
theorem fixed_mix_sandwich {A' : Matrix ι ι ℝ} (h : fixed_Res G A b)
    (h' : fixed_Res G' A' b')
    {b₀ b₀' T T' w : ℝ} (hb₀ : 0 < b₀) (hb₀' : 0 < b₀') (hb : ∀ a, b₀ ≤ b a)
    (hb' : ∀ a, b₀' ≤ b' a) (hT0 : 0 ≤ T) (hT0' : 0 ≤ T') (hw : 0 ≤ w)
    (hT : fixed_Form G T) (hT' : fixed_Form G' T') {W : Matrix ι ι ℂ}
    (hW : ∀ f : ι → ℂ, ∑ a, ‖(W *ᵥ f) a‖ ^ 2 ≤ w ^ 2 * ∑ a, ‖f a‖ ^ 2) :
    fixed_Mix (G * W * G') (w * (Real.sqrt (T / b₀) * Real.sqrt (T' / b₀'))) := fun g f => by
  have e : g ⬝ᵥ ((G * W * G') *ᵥ f) = (G *ᵥ g) ⬝ᵥ (W *ᵥ (G' *ᵥ f)) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
      fixed_res_symm h]
  have h1 : ∀ {c n : ℝ}, 0 ≤ c → 0 ≤ n → Real.sqrt (c * n ^ 2) = Real.sqrt c * n := fun hc hn => by
    rw [Real.sqrt_mul hc, Real.sqrt_sq hn]
  rw [e]
  calc ‖(G *ᵥ g) ⬝ᵥ (W *ᵥ (G' *ᵥ f))‖ ≤ ∑ a, ‖(G *ᵥ g) a‖ * ‖(W *ᵥ (G' *ᵥ f)) a‖ :=
        (norm_sum_le _ _).trans_eq (by simp)
    _ ≤ Real.sqrt (∑ a, ‖(G *ᵥ g) a‖ ^ 2) * Real.sqrt (∑ a, ‖(W *ᵥ (G' *ᵥ f)) a‖ ^ 2) :=
        fixed_cs _ _
    _ ≤ (Real.sqrt (T / b₀) * fixed_N g) * (w * (Real.sqrt (T' / b₀') * fixed_N f)) := by
        refine mul_le_mul ?_ ?_ (Real.sqrt_nonneg _)
          (mul_nonneg (Real.sqrt_nonneg _) (fixed_N_nonneg _))
        · rw [← h1 (by positivity) (fixed_N_nonneg _)]
          exact Real.sqrt_le_sqrt (fixed_res_l2 h hb₀ hb hT g)
        · rw [← h1 (by positivity) (fixed_N_nonneg _)]
          refine (Real.sqrt_le_sqrt ((hW _).trans (mul_le_mul_of_nonneg_left
            (fixed_res_l2 h' hb₀' hb' hT' f) (sq_nonneg w)))).trans_eq ?_
          rw [Real.sqrt_mul (sq_nonneg w), Real.sqrt_sq hw]
    _ = _ := by ring

/-- A diagonal multiplier with entries at most `w` has norm at most `w`. -/
theorem fixed_diag_op {v : ι → ℂ} {w : ℝ} (hv : ∀ a, ‖v a‖ ≤ w) (f : ι → ℂ) :
    ∑ a, ‖(diagonal v *ᵥ f) a‖ ^ 2 ≤ w ^ 2 * ∑ a, ‖f a‖ ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [mulVec_diagonal, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hv a) 2) (sq_nonneg _)

omit [DecidableEq ι] in
/-- A crude mixed bound from the operator norm. -/
theorem fixed_mix_of_op {M : Matrix ι ι ℂ} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ f : ι → ℂ, ∑ a, ‖(M *ᵥ f) a‖ ^ 2 ≤ t ^ 2 * ∑ a, ‖f a‖ ^ 2) : fixed_Mix M t :=
  fun g f => by
  have h1 : ∀ f : ι → ℂ, Real.sqrt (∑ a, ‖f a‖ ^ 2) ≤ fixed_N f := fun f =>
    Real.sqrt_le_iff.2 ⟨fixed_N_nonneg f, fixed_l2_le f⟩
  calc ‖g ⬝ᵥ (M *ᵥ f)‖ ≤ ∑ a, ‖g a‖ * ‖(M *ᵥ f) a‖ := (norm_sum_le _ _).trans_eq (by simp)
    _ ≤ Real.sqrt (∑ a, ‖g a‖ ^ 2) * Real.sqrt (∑ a, ‖(M *ᵥ f) a‖ ^ 2) := fixed_cs _ _
    _ ≤ fixed_N g * (t * fixed_N f) := by
        refine mul_le_mul (h1 g) ?_ (Real.sqrt_nonneg _) (fixed_N_nonneg g)
        refine (Real.sqrt_le_sqrt (h f)).trans ?_
        rw [Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]
        exact mul_le_mul_of_nonneg_left (h1 f) ht
    _ = _ := by ring

end Res

section Exist

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} {b b' : ι → ℝ}
  {G G' : Matrix ι ι ℂ}

/-- The resolvent exists at every positive width. -/
theorem fixed_res_exists (hA : Aᵀ = A) (hb : ∀ a, 0 < b a) : ∃ G, fixed_Res G A b := by
  set P := A.map Complex.ofReal - diagonal fun a => Complex.I * (b a : ℂ) with hP
  have hinj : Function.Injective P.mulVec := by
    intro z z' hzz
    have h0 : P *ᵥ (z - z') = 0 := by rw [mulVec_sub, sub_eq_zero]; exact hzz
    set w := z - z' with hw
    have hH : (A.map Complex.ofReal).IsHermitian := by
      ext x z
      have : A z x = A x z := by rw [← transpose_apply A, hA]
      simp [this]
    have h1 : (star w ⬝ᵥ (P *ᵥ w)).im = -∑ a, b a * ‖w a‖ ^ 2 := by
      have h2 : (star w ⬝ᵥ (A.map Complex.ofReal *ᵥ w)).im = 0 :=
        hH.im_star_dotProduct_mulVec_self w
      rw [hP, sub_mulVec, dotProduct_sub, Complex.sub_im, h2, zero_sub, dotProduct,
        Complex.im_sum]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [mulVec_diagonal, Pi.star_apply]
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.star_def, Complex.mul_re,
        Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.conj_re, Complex.conj_im]
      ring
    rw [h0, dotProduct_zero, Complex.zero_im] at h1
    have h2 : ∑ a, b a * ‖w a‖ ^ 2 = 0 := by linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg fun a _ => mul_nonneg (hb a).le (sq_nonneg _)] at h2
    have h3 : w = 0 := funext fun a => by
      have := h2 a (Finset.mem_univ a)
      have h4 : ‖w a‖ ^ 2 = 0 := (mul_eq_zero.1 this).resolve_left (hb a).ne'
      simpa using h4
    exact sub_eq_zero.1 h3
  have hu : IsUnit P.det := (isUnit_iff_isUnit_det P).1 (mulVec_injective_iff_isUnit.1 hinj)
  exact ⟨P⁻¹, hA, hb, mul_nonsing_inv P hu⟩

/-- Comparison of two widths near constants `B ≤ B'`. -/
theorem fixed_res_near (h : fixed_Res G A b) (h' : fixed_Res G' A b')
    {B B' δ : ℝ} (hB : 0 < B) (hBB : B ≤ B') (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 50)
    (hb : ∀ a, |b a - B| ≤ δ * B) (hb' : ∀ a, |b' a - B'| ≤ δ * B') (f : ι → ℂ) :
    (star f ⬝ᵥ (G' *ᵥ f)).im ≤ B' / B * (1 + 18 * δ) * (star f ⬝ᵥ (G *ᵥ f)).im := by
  have hB' : 0 < B' := hB.trans_le hBB
  obtain ⟨K, hK⟩ := fixed_res_exists h.1 (b := fun _ : ι => B) fun _ => hB
  obtain ⟨K', hK'⟩ := fixed_res_exists h.1 (b := fun _ : ι => B') fun _ => hB'
  have hf : (1 + 2 * δ) / (1 - 2 * δ) ^ 2 ≤ 1 + 8 * δ := by
    have h1 : 0 < 1 - 2 * δ := by linarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hδ0 (sub_nonneg.2 hδ), mul_nonneg hδ0 (mul_nonneg hδ0 hδ0)]
  have hq : ∀ {M : Matrix ι ι ℂ} {b : ι → ℝ}, fixed_Res M A b →
      0 ≤ (star f ⬝ᵥ (M *ᵥ f)).im := fun hM => by
    rw [fixed_res_im hM]
    exact Finset.sum_nonneg fun a _ => mul_nonneg (hM.2.1 a).le (sq_nonneg _)
  have h1 := fixed_res_cmp h hK (δ := 2 * δ) (by linarith) (by linarith) (fun a => by
    have h2 := hb a
    rw [abs_sub_comm]
    refine h2.trans ?_
    have h3 := (abs_le.1 h2).1
    nlinarith [mul_nonneg hδ0 hB.le, mul_nonneg hδ0 (sub_nonneg.2 hδ)]) f
  have h2 := fixed_res_const hBB hK hK' f
  have h3 := fixed_res_cmp hK' h' (δ := 2 * δ) (by linarith) (by linarith) (fun a => by
    refine (hb' a).trans ?_
    nlinarith [mul_nonneg hδ0 hB'.le]) f
  have q0 := hq h
  have q1 := hq hK
  have q2 := hq hK'
  have hr : 0 ≤ B' / B := (div_pos hB' hB).le
  have h8 : 0 ≤ 1 + 8 * δ := by linarith
  calc (star f ⬝ᵥ (G' *ᵥ f)).im ≤ (1 + 8 * δ) * (star f ⬝ᵥ (K' *ᵥ f)).im :=
        h3.trans (mul_le_mul_of_nonneg_right hf q2)
    _ ≤ (1 + 8 * δ) * (B' / B * (star f ⬝ᵥ (K *ᵥ f)).im) := mul_le_mul_of_nonneg_left h2 h8
    _ ≤ (1 + 8 * δ) * (B' / B * ((1 + 8 * δ) * (star f ⬝ᵥ (G *ᵥ f)).im)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hr) h8
        exact h1.trans (mul_le_mul_of_nonneg_right hf q0)
    _ = (1 + 8 * δ) ^ 2 * (B' / B * (star f ⬝ᵥ (G *ᵥ f)).im) := by ring
    _ ≤ (1 + 18 * δ) * (B' / B * (star f ⬝ᵥ (G *ᵥ f)).im) := by
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hr q0)
        nlinarith
    _ = _ := by ring

/-- The form bound under the comparison of widths. -/
theorem fixed_form_near (h : fixed_Res G A b) (h' : fixed_Res G' A b')
    {B B' δ T : ℝ} (hB : 0 < B) (hBB : B ≤ B') (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 50)
    (hb : ∀ a, |b a - B| ≤ δ * B) (hb' : ∀ a, |b' a - B'| ≤ δ * B')
    (hT : fixed_Form G T) : fixed_Form G' (B' / B * (1 + 18 * δ) * T) := fun f => by
  refine (fixed_res_near h h' hB hBB hδ0 hδ hb hb' f).trans ?_
  have : 0 ≤ B' / B * (1 + 18 * δ) :=
    mul_nonneg (div_pos (hB.trans_le hBB) hB).le (by linarith)
  exact (mul_le_mul_of_nonneg_left (hT f) this).trans_eq (by ring)

omit [DecidableEq ι] in
/-- A form bound at a larger constant. -/
theorem fixed_form_mono {T T' : ℝ} (h : fixed_Form G T) (hT : T ≤ T') :
    fixed_Form G T' := fun f =>
  (h f).trans (mul_le_mul_of_nonneg_right hT (sq_nonneg _))

open scoped ComplexOrder in
/-- Interpolation: `Im G ≤ √(I₀/b₀)` in the mixed norm if `Im G_xx ≤ I₀` and `b ≥ b₀`. -/
theorem fixed_form_interp (h : fixed_Res G A b) {b₀ I₀ : ℝ} (hb₀ : 0 < b₀)
    (hb : ∀ a, b₀ ≤ b a) (hI : 0 ≤ I₀) (hd : ∀ a, (G a a).im ≤ I₀) :
    fixed_Form G (Real.sqrt (I₀ / b₀)) := fun f => by
  set N := imPart G with hN
  have hN2 : ∀ x : ι → ℂ, ∑ a, ‖(N *ᵥ x) a‖ ^ 2 ≤ (b₀⁻¹) ^ 2 * ∑ a, ‖x a‖ ^ 2 := fun x => by
    set z := N *ᵥ x with hz
    set S := ∑ a, ‖z a‖ ^ 2 with hS
    set F := ∑ a, ‖x a‖ ^ 2 with hF
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun a _ => sq_nonneg _
    have hF0 : 0 ≤ F := Finset.sum_nonneg fun a _ => sq_nonneg _
    -- `|⟨z, Nx⟩| ≤ √q(z)√q(x)` and `b₀ q ≤ ‖·‖²`
    have hq : ∀ x : ι → ℂ, ∑ a, (Real.sqrt (b a) * ‖(G *ᵥ x) a‖) ^ 2 ≤
        Real.sqrt (b₀⁻¹ * ∑ a, ‖x a‖ ^ 2) ^ 2 := fun x => by
      have hX0 : 0 ≤ ∑ a, ‖x a‖ ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
      rw [Real.sq_sqrt (by positivity)]
      have e : ∑ a, (Real.sqrt (b a) * ‖(G *ᵥ x) a‖) ^ 2 = (star x ⬝ᵥ (G *ᵥ x)).im := by
        rw [fixed_res_im h]
        exact Finset.sum_congr rfl fun a _ => by rw [mul_pow, Real.sq_sqrt (h.2.1 a).le]
      rw [e]
      have h1 : (star x ⬝ᵥ (G *ᵥ x)).im ≤ Real.sqrt (∑ a, ‖x a‖ ^ 2) *
          Real.sqrt (∑ a, ‖(G *ᵥ x) a‖ ^ 2) :=
        ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans
          (((norm_sum_le _ _).trans_eq (by simp)).trans (fixed_cs _ _))
      refine h1.trans ?_
      calc _ ≤ Real.sqrt (∑ a, ‖x a‖ ^ 2) * Real.sqrt ((b₀⁻¹) ^ 2 * ∑ a, ‖x a‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (fixed_res_op h hb₀ hb x))
              (Real.sqrt_nonneg _)
        _ = _ := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), mul_left_comm,
              Real.mul_self_sqrt hX0]
    have e2 : (S : ℂ) = ∑ a, (b a : ℂ) * (star ((G *ᵥ z) a) * (G *ᵥ x) a) := by
      rw [← fs_dot_star, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
        ← fixed_res_imPart h, ← hN, ← hz, dotProduct, hS]
      push_cast
      exact Finset.sum_congr rfl fun a _ => by
        rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']
    have e3 : S ≤ Real.sqrt (b₀⁻¹ * S) * Real.sqrt (b₀⁻¹ * F) := by
      have h1 := fixed_cs2 Finset.univ _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        (hq z) (hq x)
      refine le_trans ?_ h1
      have h2 := congrArg norm e2
      rw [Complex.norm_real, Real.norm_of_nonneg hS0] at h2
      rw [h2]
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun y _ => ?_))
      have hy := (h.2.1 y).le
      rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg hy]
      nth_rewrite 1 [← Real.mul_self_sqrt hy]
      ring
    have e4 := pow_le_pow_left₀ hS0 e3 2
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at e4
    rcases hS0.eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · refine le_of_mul_le_mul_left ?_ h0
      calc S * S = S ^ 2 := (sq S).symm
        _ ≤ _ := e4
        _ = _ := by ring
  have hpos : N.PosSemidef := by
    rw [hN, fixed_res_imPart h]
    refine (PosSemidef.diagonal fun a => ?_).conjTranspose_mul_mul_same G
    change (0 : ℂ) ≤ (b a : ℂ)
    exact_mod_cast (h.2.1 a).le
  have h1 := pcOp_pos (fun _ : ι => 1) (fun _ => one_pos) N hpos b₀⁻¹ I₀ (by positivity) hI hN2
    (fun x => by
      rw [hN, fixed_imPart_diag, Complex.ofReal_re, mul_one]; exact hd x) f
  simp only [pcNorm, Real.one_rpow, one_mul] at h1
  have e43 : (1 : ℝ) / (4 / 3) = 3 / 4 := by norm_num
  rw [e43] at h1
  change _ ≤ Real.sqrt (b₀⁻¹ * I₀) * fixed_N f at h1
  have hB0 : 0 ≤ Real.sqrt (b₀⁻¹ * I₀) * fixed_N f :=
    mul_nonneg (Real.sqrt_nonneg _) (fixed_N_nonneg f)
  have h4 : ∑ a, ‖(N *ᵥ f) a‖ ^ 4 ≤ (Real.sqrt (b₀⁻¹ * I₀) * fixed_N f) ^ 4 := by
    have h5 := pow_le_pow_left₀ (Real.rpow_nonneg (Finset.sum_nonneg fun a _ =>
      Real.rpow_nonneg (norm_nonneg ((N *ᵥ f) a)) _) _) h1 4
    refine le_trans (le_of_eq ?_) h5
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Finset.sum_nonneg fun a _ =>
      Real.rpow_nonneg (norm_nonneg ((N *ᵥ f) a)) _)]
    norm_num
  have h6 := fixed_holder (star f) (N *ᵥ f) hB0 h4
  have h7 : (star f ⬝ᵥ (G *ᵥ f)).im ≤ ∑ a, ‖star f a‖ * ‖(N *ᵥ f) a‖ := by
    have h8 := congrArg norm (fs_imPart_form G f)
    rw [Complex.norm_real, Real.norm_eq_abs] at h8
    refine (le_abs_self _).trans (h8.symm.le.trans ((norm_sum_le _ _).trans_eq ?_))
    exact Finset.sum_congr rfl fun a _ => norm_mul _ _
  refine h7.trans (h6.trans (le_of_eq ?_))
  rw [fixed_N_star, inv_mul_eq_div]
  ring

end Exist

section State

variable {l : ℕ} [NeZero l]

/-- The shifted resolvent `(G⁻¹ − iv)⁻¹` of (14.8) [wa:fixed] in physical coordinates. -/
def fixed_G (d : RespData l) (v : ℝ) : Matrix (Site l) (Site l) ℂ :=
  (d.G⁻¹ - (Complex.I * (v : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ))⁻¹

/-- The real part of the scaled pencil `G⁻¹`. -/
def fixed_A (d : RespData l) : Matrix (Site l) (Site l) ℝ := (d.G⁻¹).map Complex.re

/-- The diagonal `√(βy)`. -/
def fixed_r (d : RespData l) (x : Site l) : ℝ := Real.sqrt (d.β * d.y x)

/-- The scaled pencil of a positive solution: a real symmetric matrix minus `i[βy]`. -/
theorem fixed_pencil {d : RespData l} (hd : RootState d) :
    (fixed_A d)ᵀ = fixed_A d ∧ IsUnit d.G.det ∧
      d.G⁻¹ = (fixed_A d).map Complex.ofReal -
        diagonal fun x => Complex.I * ((d.β * d.y x : ℝ) : ℂ) := by
  obtain ⟨hβ, hm, H, E, hH, hν, hG⟩ := hd
  have hinv : d.G⁻¹ = fieldPencil H E d.β d.ν := by
    rw [hG, nonsing_inv_nonsing_inv _ hν.1]
  have hsym : ∀ x z, (H x z).re = (H z x).re := fun x z => by
    have h1 := congrFun (congrFun hH.1.eq x) z
    rw [conjTranspose_apply] at h1
    rw [← h1]; simp
  refine ⟨?_, ?_, ?_⟩
  · ext x z
    simp only [fixed_A, hinv, transpose_apply, map_apply, fieldPencil, Matrix.sub_apply,
      Matrix.smul_apply, diagonal_apply, Matrix.one_apply, Complex.sub_re, hsym z x]
    by_cases h : x = z
    · subst h; simp
    · simp [h, Ne.symm h]
  · rw [hG]; exact isUnit_nonsing_inv_det _ hν.1
  · ext x z
    simp only [fixed_A, hinv, map_apply, fieldPencil, Matrix.sub_apply, Matrix.smul_apply,
      diagonal_apply, Matrix.one_apply]
    have h0 : ((H x z).re : ℂ) = H x z := by
      apply Complex.ext <;> simp [hH.2 x z]
    by_cases h : x = z
    · subst h
      apply Complex.ext
      · simp
      · simp [hH.2 x x, RespData.y]
    · apply Complex.ext
      · simp [h]
      · simp [h, hH.2 x z]

/-- The shifted resolvent of a positive solution has the widths `βy + v`. -/
theorem fixed_res {d : RespData l} (hd : RootState d) {v : ℝ} (hv : 0 ≤ v) :
    fixed_Res (fixed_G d v) (fixed_A d) fun x => d.β * d.y x + v := by
  obtain ⟨hA, -, hP⟩ := fixed_pencil hd
  have hb : ∀ x, 0 < d.β * d.y x + v := fun x =>
    add_pos_of_pos_of_nonneg (mul_pos hd.1 (hd.2.2.choose_spec.choose_spec.2.1.2.2 x)) hv
  obtain ⟨G, hG⟩ := fixed_res_exists hA hb
  have e : d.G⁻¹ - (Complex.I * (v : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ) =
      (fixed_A d).map Complex.ofReal -
        diagonal fun x => Complex.I * ((d.β * d.y x + v : ℝ) : ℂ) := by
    rw [hP]
    ext x z
    by_cases h : x = z
    · subst h; simp; ring
    · simp [h]
  have h2 : fixed_G d v = G := by
    rw [fixed_G, e]
    exact inv_eq_right_inv hG.2.2
  rw [h2]; exact hG

/-- At shift zero the shifted resolvent is `G`. -/
theorem fixed_G_zero {d : RespData l} (hd : RootState d) : fixed_G d 0 = d.G := by
  rw [fixed_G]
  simp only [Complex.ofReal_zero, mul_zero, zero_smul, sub_zero]
  exact nonsing_inv_nonsing_inv _ (fixed_pencil hd).2.1

/-- The field of a positive solution is positive. -/
theorem fixed_y_pos {d : RespData l} (hd : RootState d) (x : Site l) : 0 < d.y x :=
  hd.2.2.choose_spec.choose_spec.2.1.2.2 x

/-- `√(βy) > 0`. -/
theorem fixed_r_pos {d : RespData l} (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x) (x : Site l) :
    0 < fixed_r d x := Real.sqrt_pos.2 (mul_pos hβ (hy x))

/-- `F_s^v = R(G⁻¹ − iv)⁻¹R`, `R = diag √(β_iy_i)`, in (14.8) [wa:fixed]. -/
theorem fixed_eq (d₀ d : RespData l) (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x) (v : ℝ) :
    fixedShift d₀ d v = diagonal (fun x => (fixed_r d₀ x : ℂ)) * fixed_G d v *
      diagonal fun x => (fixed_r d₀ x : ℂ) := by
  ext x z
  have hx := (fixed_r_pos hβ hy x).ne'
  have hz := (fixed_r_pos hβ hy z).ne'
  simp only [fixedShift, ratioDiag, shiftRes, mul_diagonal, diagonal_mul, fixed_G]
  change ((fixed_r d₀ x / fixed_r d x : ℝ) : ℂ) * ((fixed_r d x : ℂ) * _ *
    (fixed_r d z : ℂ)) * ((fixed_r d₀ z / fixed_r d z : ℝ) : ℂ) = _
  have hx' : (fixed_r d x : ℂ) ≠ 0 := by exact_mod_cast hx
  have hz' : (fixed_r d z : ℂ) ≠ 0 := by exact_mod_cast hz
  push_cast
  field_simp

/-- The imaginary part of a real diagonal congruence. -/
theorem fixed_imPart_conj (r : Site l → ℝ) (M : Matrix (Site l) (Site l) ℂ) :
    imPart (diagonal (fun x => (r x : ℂ)) * M * diagonal fun x => (r x : ℂ)) =
      diagonal (fun x => (r x : ℂ)) * imPart M * diagonal fun x => (r x : ℂ) := by
  ext x z
  simp only [imPart, mul_diagonal, diagonal_mul, Matrix.smul_apply, Matrix.sub_apply,
    conjTranspose_apply, smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal]
  ring

/-- The mixed norm with the weights `c = r⁴/κ` of `diag(r) M diag(r)` is `√κ` times the counting
mixed norm of `M`. -/
theorem fixed_mixLe_iff {c r : Site l → ℝ} {κ : ℝ} (hκ : 0 < κ) (hr : ∀ x, 0 < r x)
    (hc : ∀ x, c x = r x ^ 4 / κ) (M : Matrix (Site l) (Site l) ℂ) {t : ℝ} (ht : 0 ≤ t) :
    MixLe c (diagonal (fun x => (r x : ℂ)) * M * diagonal fun x => (r x : ℂ)) t ↔
      fixed_Mix M (t / Real.sqrt κ) := by
  set k := κ ^ (1 / 4 : ℝ) with hk
  have hk0 : 0 < k := Real.rpow_pos_of_pos hκ _
  have hk2 : k * k = Real.sqrt κ := by
    rw [hk, ← Real.rpow_add hκ, Real.sqrt_eq_rpow]; norm_num
  -- the weighted `4/3`-norm
  have hin : ∀ x : Site l → ℂ, wNorm (4 / 3) c x = fixed_N (fun a => (r a : ℂ) * x a) / k :=
    fun x => by
      have e : ∀ a, c a ^ (1 - (4 / 3 : ℝ) / 2) * ‖x a‖ ^ (4 / 3 : ℝ) =
          κ ^ (-(1 / 3) : ℝ) * ‖(r a : ℂ) * x a‖ ^ (4 / 3 : ℝ) := fun a => by
        have hr4 : (r a ^ 4) ^ (1 / 3 : ℝ) = r a ^ (4 / 3 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (hr a).le]; norm_num
        rw [hc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr a).le,
          Real.mul_rpow (hr a).le (norm_nonneg _), show (1 - (4 / 3 : ℝ) / 2) = 1 / 3 by norm_num,
          Real.div_rpow (by have := hr a; positivity) hκ.le, hr4, Real.rpow_neg hκ.le]
        ring
      have h0 : 0 ≤ ∑ a, ‖(r a : ℂ) * x a‖ ^ (4 / 3 : ℝ) :=
        Finset.sum_nonneg fun a _ => Real.rpow_nonneg (norm_nonneg _) _
      have h1 : κ ^ (-(1 / 3) * (3 / 4) : ℝ) = (κ ^ (1 / 4 : ℝ))⁻¹ := by
        rw [← Real.rpow_neg hκ.le]; norm_num
      rw [wNorm, Finset.sum_congr rfl fun a _ => e a, ← Finset.mul_sum,
        show (1 : ℝ) / (4 / 3) = 3 / 4 by norm_num, Real.mul_rpow (Real.rpow_nonneg hκ.le _) h0,
        ← Real.rpow_mul hκ.le, fixed_N, hk, h1, inv_mul_eq_div]
  have hout : ∀ z : Site l → ℂ, wNorm 4 c (fun a => (r a : ℂ) * z a) ^ 4 =
      k ^ 4 * ∑ a, ‖z a‖ ^ 4 := fun z => by
    have hk4 : k ^ 4 = κ := by
      rw [hk, ← Real.rpow_natCast, ← Real.rpow_mul hκ.le]; norm_num
    have e : ∀ a, c a ^ (1 - (4 : ℝ) / 2) * ‖(r a : ℂ) * z a‖ ^ (4 : ℝ) = κ * ‖z a‖ ^ 4 :=
      fun a => by
        have := hr a
        rw [hc, show (1 - (4 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg this.le,
          show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        field_simp
    have h0 : 0 ≤ ∑ a, κ * ‖z a‖ ^ 4 := Finset.sum_nonneg fun a _ => by positivity
    rw [wNorm, Finset.sum_congr rfl fun a _ => e a, ← Real.rpow_natCast, ← Real.rpow_mul h0, hk4]
    norm_num [Finset.mul_sum]
  have hw0 : ∀ z : Site l → ℂ, 0 ≤ wNorm 4 c z := fun z => by
    refine Real.rpow_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg ?_ _)
      (Real.rpow_nonneg (norm_nonneg _) _)) _
    rw [hc]; have := hr a; positivity
  have hmv : ∀ x : Site l → ℂ, (diagonal (fun x => (r x : ℂ)) * M *
      diagonal fun x => (r x : ℂ)) *ᵥ x =
        fun a => (r a : ℂ) * (M *ᵥ fun a => (r a : ℂ) * x a) a := fun x => by
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    funext a
    rw [mulVec_diagonal]
    congr 2
    funext a; rw [mulVec_diagonal]
  constructor
  · intro h g f
    have h1 := h fun a => ((r a)⁻¹ : ℂ) * f a
    have e : (fun a => (r a : ℂ) * (((r a)⁻¹ : ℂ) * f a)) = f := by
      funext a
      have : (r a : ℂ) ≠ 0 := by exact_mod_cast (hr a).ne'
      field_simp
    rw [hmv, hin, e] at h1
    have h2 := pow_le_pow_left₀ (hw0 _) h1 4
    rw [hout] at h2
    have hf := fixed_N_nonneg f
    have h3 : ∑ a, ‖(M *ᵥ f) a‖ ^ 4 ≤ (t / Real.sqrt κ * fixed_N f) ^ 4 := by
      rw [← hk2]
      refine le_of_mul_le_mul_left (h2.trans_eq ?_) (pow_pos hk0 4)
      field_simp
    have h4 := fixed_holder g (M *ᵥ f) (mul_nonneg (div_nonneg ht (Real.sqrt_nonneg _)) hf) h3
    refine ((norm_sum_le _ _).trans_eq ?_).trans (h4.trans_eq (by ring))
    exact Finset.sum_congr rfl fun a _ => norm_mul _ _
  · intro h x
    rw [hmv, hin]
    have h1 := fixed_l4_le (div_nonneg ht (Real.sqrt_nonneg κ)) h fun a => (r a : ℂ) * x a
    have hf := fixed_N_nonneg fun a => (r a : ℂ) * x a
    refine le_of_pow_le_pow_left₀ four_ne_zero
      (mul_nonneg ht (div_nonneg hf hk0.le)) ?_
    rw [hout]
    refine (mul_le_mul_of_nonneg_left h1 (pow_nonneg hk0.le 4)).trans_eq ?_
    rw [← hk2]
    field_simp

/-- The masses `c = (√(βy))⁴/(Kβ)`. -/
theorem fixed_mass {d : RespData l} (hβ : 0 < d.β) (hm : 0 < d.m) (hy : ∀ x, 0 < d.y x)
    (x : Site l) : d.mass x = fixed_r d x ^ 4 / (d.m * d.β) := by
  have h : fixed_r d x ^ 4 = (d.β * d.y x) ^ 2 := by
    rw [show 4 = 2 * 2 by norm_num, pow_mul, fixed_r, Real.sq_sqrt (mul_pos hβ (hy x)).le]
  rw [h, RespData.mass, RespData.h]
  field_simp

/-- The bounds of (14.8) [wa:fixed] in counting norms. -/
theorem fixed_ratio_iff {d₀ d : RespData l} (h₀ : RootState d₀) (hd : RootState d)
    {𝔟 U θ vlo vhi : ℝ} (hθU : 0 ≤ θ * U) (h𝔟 : 0 ≤ 𝔟) :
    FixedRatioLine d₀ d 𝔟 U θ vlo vhi ↔
      fixed_Mix (fixed_G d 0) (θ * (U / Real.sqrt (d₀.m * d₀.β))) ∧
      ∀ v ∈ dyadGrid vlo vhi, fixed_Mix (imPart (fixed_G d v))
        (θ * (𝔟 ^ aExp * (U / Real.sqrt (d₀.m * d₀.β)))) := by
  have hy₀ := fixed_y_pos h₀
  have hy := fixed_y_pos hd
  have hκ : 0 < d₀.m * d₀.β := mul_pos h₀.2.1 h₀.1
  have ha : 0 ≤ 𝔟 ^ aExp := Real.rpow_nonneg h𝔟 _
  unfold FixedRatioLine
  refine and_congr ?_ (forall₂_congr fun v _ => ?_)
  · rw [fixed_eq d₀ d hd.1 hy, fixed_mixLe_iff hκ (fixed_r_pos h₀.1 hy₀)
      (fixed_mass h₀.1 h₀.2.1 hy₀) _ hθU, mul_div_assoc]
  · rw [fixed_eq d₀ d hd.1 hy, fixed_imPart_conj, fixed_mixLe_iff hκ
      (fixed_r_pos h₀.1 hy₀) (fixed_mass h₀.1 h₀.2.1 hy₀) _ (by nlinarith)]
    refine iff_of_eq (congrArg _ ?_)
    ring

/-- `C = RGR` with `R = diag √(βy)`. -/
theorem fixed_C_eq {d : RespData l} (hβ : 0 < d.β) : d.C =
    diagonal (fun x => (fixed_r d x : ℂ)) * d.G *
      diagonal fun x => (fixed_r d x : ℂ) := by
  ext x z
  have h : ((Real.sqrt d.β : ℝ) : ℂ) * ((Real.sqrt d.β : ℝ) : ℂ) = (d.β : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
  simp only [RespData.C, of_apply, mul_diagonal, diagonal_mul, fixed_r,
    Real.sqrt_mul hβ.le]
  push_cast
  linear_combination -(((Real.sqrt (d.y x) : ℝ) : ℂ) * d.G x z * ((Real.sqrt (d.y z) : ℝ) : ℂ)) * h

/-- The mixed bound of `C` in counting norms. -/
theorem fixed_C_iff {d : RespData l} (hd : RootState d) {t : ℝ} (ht : 0 ≤ t) :
    MixLe d.mass d.C t ↔
      fixed_Mix (fixed_G d 0) (t / Real.sqrt (d.m * d.β)) := by
  have hy := fixed_y_pos hd
  rw [fixed_C_eq hd.1, fixed_mixLe_iff (mul_pos hd.2.1 hd.1) (fixed_r_pos hd.1 hy)
    (fixed_mass hd.1 hd.2.1 hy) _ ht, fixed_G_zero hd]

/-- The passive part `N_ω` as a congruence of the imaginary part of the resolvent with the widths
`ωβy`. -/
theorem fixed_passive {d : RespData l} (hd : RootState d) {w : ℝ} (hw : 1 ≤ w) :
    ∃ G, fixed_Res G (fixed_A d) (fun x => w * (d.β * d.y x)) ∧
      passiveN d.C w = diagonal (fun x => (fixed_r d x : ℂ)) * imPart G *
        diagonal fun x => (fixed_r d x : ℂ) := by
  obtain ⟨hA, hdet, hP⟩ := fixed_pencil hd
  have hy := fixed_y_pos hd
  have hβy : ∀ x, 0 < d.β * d.y x := fun x => mul_pos hd.1 (hy x)
  obtain ⟨G, hG⟩ := fixed_res_exists hA (b := fun x => w * (d.β * d.y x))
    fun x => mul_pos (by linarith) (hβy x)
  refine ⟨G, hG, ?_⟩
  set r := fixed_r d with hr
  have hr0 : ∀ x, (r x : ℂ) ≠ 0 := fun x => by exact_mod_cast (fixed_r_pos hd.1 hy x).ne'
  have hr2 : ∀ x, (r x : ℂ) * (r x : ℂ) = ((d.β * d.y x : ℝ) : ℂ) := fun x => by
    rw [← Complex.ofReal_mul, hr, fixed_r, Real.mul_self_sqrt (hβy x).le]
  set R : Matrix (Site l) (Site l) ℂ := diagonal fun x => (r x : ℂ) with hR
  set R' : Matrix (Site l) (Site l) ℂ := diagonal fun x => ((r x : ℂ))⁻¹ with hR'
  have hRR' : R * R' = 1 := by
    rw [hR, hR', diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext x; exact mul_inv_cancel₀ (hr0 x)
  have hR'R : R' * R = 1 := mul_eq_one_comm.1 hRR'
  have hCinv : d.C⁻¹ = R' * d.G⁻¹ * R' := by
    refine inv_eq_right_inv ?_
    rw [fixed_C_eq hd.1]
    calc R * d.G * R * (R' * d.G⁻¹ * R') = R * d.G * (R * R') * d.G⁻¹ * R' := by noncomm_ring
      _ = R * (d.G * d.G⁻¹) * R' := by rw [hRR']; noncomm_ring
      _ = 1 := by rw [mul_nonsing_inv _ hdet, mul_one, hRR']
  have hpC : passiveC d.C w = R * G * R := by
    refine inv_eq_right_inv ?_
    have e : d.C⁻¹ - (Complex.I * ((w - 1 : ℝ) : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ) =
        R' * ((fixed_A d).map Complex.ofReal -
          diagonal fun x => Complex.I * ((w * (d.β * d.y x) : ℝ) : ℂ)) * R' := by
      have e1 : (Complex.I * ((w - 1 : ℝ) : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ) =
          R' * (diagonal fun x => Complex.I * (((w - 1) * (d.β * d.y x) : ℝ) : ℂ)) * R' := by
        ext x z
        by_cases h : x = z
        · subst h
          simp only [hR', mul_diagonal, Matrix.smul_apply, Matrix.one_apply_eq,
            diagonal_apply_eq, smul_eq_mul, mul_one]
          have h2 := hr2 x
          have h3 := hr0 x
          field_simp
          push_cast at h2 ⊢
          linear_combination ((w : ℂ) - 1) * h2
        · simp [hR', mul_diagonal, h]
      rw [hCinv, e1, hP, ← sub_mul, ← mul_sub]
      congr 2
      ext x z
      by_cases h : x = z
      · subst h; simp; ring
      · simp [h]
    rw [e]
    set Q := (fixed_A d).map Complex.ofReal -
          diagonal fun x => Complex.I * ((w * (d.β * d.y x) : ℝ) : ℂ) with hQ
    have hQG : Q * G = 1 := hG.2.2
    calc R' * Q * R' * (R * G * R) = R' * Q * (R' * R) * G * R := by noncomm_ring
      _ = R' * (Q * G) * R := by rw [hR'R]; noncomm_ring
      _ = 1 := by rw [hQG, mul_one, hR'R]
  change imPart (passiveC d.C w) = _
  rw [hpC, fixed_imPart_conj]

end State

end Anderson2D.Stage
