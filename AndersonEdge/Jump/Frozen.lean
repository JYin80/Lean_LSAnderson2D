module

public import AndersonEdge.Jump.Weight
public import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-!
# The frozen inverse

(35.13) [eq:I14], §35.3 [sub:compress-4]: `A = Gdiag(a)` need not be small, but `A²` is, and
`(I + A)^{−1} = (I − A²)^{−1}(I − A)`.
-/

@[expose] public section

open Matrix Finset

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- `A² = G diag(a) Gdiag(a)` has absolute row sums at most `tJ`, §35.3 [sub:compress-4]. -/
theorem quad_row {ℓ : ℝ} {m : ℕ} {G : Matrix (Site l) (Site l) ℂ} {a : Site l → ℂ} {t J : ℝ}
    (ht : 0 ≤ t) (ha : WMass ℓ m (fun z => ‖a z‖) J) (hG : WBound ℓ m (G * diagonal a * G) t)
    (x : Site l) : ∑ z, ‖(G * diagonal a * (G * diagonal a)) x z‖ ≤ t * J := by
  have e : G * diagonal a * (G * diagonal a) = G * diagonal a * G * diagonal a := by
    simp only [Matrix.mul_assoc]
  rw [e]
  calc ∑ z, ‖(G * diagonal a * G * diagonal a) x z‖ ≤ ∑ z, t * (jumpW ℓ m x z * ‖a z‖) := by
        refine Finset.sum_le_sum fun z _ => ?_
        rw [Matrix.mul_diagonal, norm_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hG x z) (norm_nonneg _)
    _ = t * ∑ z, jumpW ℓ m x z * ‖a z‖ := by rw [Finset.mul_sum]
    _ ≤ t * J := mul_le_mul_of_nonneg_left (ha x) ht

/-- A matrix `1 − B` is invertible if the absolute row sums of `B` are below one. -/
private theorem frozen_det_one_sub {B : Matrix (Site l) (Site l) ℂ} (hB : ∀ x, ∑ z, ‖B x z‖ < 1) :
    IsUnit (1 - B).det := by
  refine isUnit_iff_ne_zero.2 (det_ne_zero_of_sum_row_lt_diag fun k => ?_)
  have h1 : ∑ j ∈ univ.erase k, ‖(1 - B) k j‖ = ∑ j ∈ univ.erase k, ‖B k j‖ :=
    Finset.sum_congr rfl fun j hj => by
      rw [Matrix.sub_apply, Matrix.one_apply_ne (Finset.ne_of_mem_erase hj).symm, zero_sub,
        norm_neg]
  have h2 : 1 - ‖B k k‖ ≤ ‖(1 - B) k k‖ := by
    rw [Matrix.sub_apply, Matrix.one_apply_eq]
    simpa only [norm_one] using norm_sub_norm_le (1 : ℂ) (B k k)
  have h3 := Finset.sum_erase_add univ (fun j => ‖B k j‖) (Finset.mem_univ k)
  have h4 := hB k
  rw [h1]
  linarith

/-- The algebra of (35.13) [eq:I14]: if `A²` has absolute row sums at most `1/2`, then
`G^{−1} + diag(a)` is invertible, and its inverse `G_b` satisfies `(I − A²)G_b = G − G diag(a) G`.
-/
theorem frozen_algebra {G : Matrix (Site l) (Site l) ℂ} {a : Site l → ℂ} (hG : IsUnit G.det)
    (hA : ∀ x, ∑ z, ‖(G * diagonal a * (G * diagonal a)) x z‖ ≤ 1 / 2) :
    IsUnit (G⁻¹ + diagonal a).det ∧
      (1 - G * diagonal a * (G * diagonal a)) * (G⁻¹ + diagonal a)⁻¹ = G - G * diagonal a * G := by
  have hdet : IsUnit (1 - G * diagonal a * (G * diagonal a)).det :=
    frozen_det_one_sub fun x => (hA x).trans_lt (by norm_num)
  have hfac : 1 - G * diagonal a * (G * diagonal a) =
      (1 - G * diagonal a) * (1 + G * diagonal a) := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one]
    abel
  have hplus : IsUnit (1 + G * diagonal a).det := by
    rw [hfac, det_mul] at hdet
    exact isUnit_of_mul_isUnit_right hdet
  have hGM : G * (G⁻¹ + diagonal a) = 1 + G * diagonal a := by
    rw [Matrix.mul_add, mul_nonsing_inv G hG]
  have hM : G⁻¹ + diagonal a = G⁻¹ * (1 + G * diagonal a) := by
    rw [← hGM, nonsing_inv_mul_cancel_left G _ hG]
  have hMdet : IsUnit (G⁻¹ + diagonal a).det := by
    rw [hM, det_mul]
    exact ((isUnit_nonsing_inv_det_iff).2 hG).mul hplus
  refine ⟨hMdet, ?_⟩
  rw [hfac, ← hGM, ← Matrix.mul_assoc, mul_nonsing_inv_cancel_right _ _ hMdet,
    Matrix.sub_mul, Matrix.one_mul]

/-- (35.13) [eq:I14]: with `‖G‖_(m) ≤ s`, `J_m(|a|) ≤ J` and `‖G diag(a) G‖_(m) ≤ t`, where
`2^{m+1}Jt ≤ 1/2`, the frozen inverse exists and `‖G_b − G‖_(m) ≤ t(1 + 2^{m+2}J(s + t))`. -/
theorem frozen_inverse {ℓ : ℝ} (hℓ : 0 < ℓ) {m : ℕ} {G : Matrix (Site l) (Site l) ℂ}
    {a : Site l → ℂ} {s t J : ℝ} (hG : IsUnit G.det) (hs : 0 ≤ s) (ht : 0 ≤ t) (hJ : 0 ≤ J)
    (hGs : WBound ℓ m G s) (ha : WMass ℓ m (fun z => ‖a z‖) J)
    (hq : WBound ℓ m (G * diagonal a * G) t) (hsmall : 2 ^ (m + 1) * J * t ≤ 1 / 2) :
    IsUnit (G⁻¹ + diagonal a).det ∧
      WBound ℓ m ((G⁻¹ + diagonal a)⁻¹ - G) (t * (1 + 2 ^ (m + 2) * J * (s + t))) := by
  have htJ : t * J ≤ 1 / 2 := by
    have h1 : (1 : ℝ) ≤ 2 ^ (m + 1) := one_le_pow₀ one_le_two
    calc t * J = 1 * (J * t) := by ring
      _ ≤ 2 ^ (m + 1) * (J * t) := mul_le_mul_of_nonneg_right h1 (mul_nonneg hJ ht)
      _ = 2 ^ (m + 1) * J * t := by ring
      _ ≤ 1 / 2 := hsmall
  obtain ⟨hdet, heq⟩ := frozen_algebra hG fun x => (quad_row ht ha hq x).trans htJ
  refine ⟨hdet, ?_⟩
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = (G⁻¹ + diagonal a)⁻¹ - G := ⟨_, rfl⟩
  rw [← hΔ]
  have hw : ∀ x y : Site l, 0 < jumpW ℓ m x y := fun x y => by
    unfold jumpW
    positivity
  -- the equation `Δ = −G diag(a) G + A²G + A²Δ`
  have hfix : Δ = -(G * diagonal a * G) + G * diagonal a * G * diagonal a * G +
      G * diagonal a * G * diagonal a * Δ := by
    have e : G * diagonal a * (G * diagonal a) = G * diagonal a * G * diagonal a := by
      simp only [Matrix.mul_assoc]
    rw [e, Matrix.sub_mul, Matrix.one_mul, sub_eq_iff_eq_add] at heq
    rw [hΔ, add_assoc, ← Matrix.mul_add, add_sub_cancel, sub_eq_iff_eq_add]
    exact heq.trans (by abel)
  -- the largest quotient `|Δ|/w_m`
  obtain ⟨p, -, hp⟩ := Finset.exists_max_image (univ : Finset (Site l × Site l))
    (fun p => ‖Δ p.1 p.2‖ / jumpW ℓ m p.1 p.2) univ_nonempty
  obtain ⟨d, hd⟩ : ∃ d, d = ‖Δ p.1 p.2‖ / jumpW ℓ m p.1 p.2 := ⟨_, rfl⟩
  have hd0 : 0 ≤ d := hd ▸ div_nonneg (norm_nonneg _) (hw _ _).le
  have hΔd : WBound ℓ m Δ d := fun x y => by
    rw [← div_le_iff₀ (hw x y), hd]
    exact hp (x, y) (Finset.mem_univ _)
  have h1 := wBound_mul hℓ hq hGs ha
  have h2 := wBound_mul hℓ hq hΔd ha
  have hbound : ∀ x y, ‖Δ x y‖ ≤
      (t + 2 ^ (m + 1) * J * t * s + 2 ^ (m + 1) * J * t * d) * jumpW ℓ m x y := fun x y => by
    conv_lhs => rw [hfix]
    rw [Matrix.add_apply, Matrix.add_apply, Matrix.neg_apply, add_mul, add_mul]
    refine (norm_add₃_le).trans (add_le_add_three ?_ (h1 x y) (h2 x y))
    rw [norm_neg]
    exact hq x y
  have hmax : d ≤ t + 2 ^ (m + 1) * J * t * s + 2 ^ (m + 1) * J * t * d := by
    conv_lhs => rw [hd]
    rw [div_le_iff₀ (hw _ _)]
    exact hbound p.1 p.2
  have hfin : d ≤ t * (1 + 2 ^ (m + 2) * J * (s + t)) := by
    have e : t * (1 + 2 ^ (m + 2) * J * (s + t)) =
        t + 2 * (2 ^ (m + 1) * J * t) * (s + t) := by
      rw [pow_succ 2 (m + 1)]
      ring
    rw [e]
    obtain ⟨q, hqd⟩ : ∃ q : ℝ, q = 2 ^ (m + 1) * J * t := ⟨_, rfl⟩
    rw [← hqd] at hmax hsmall ⊢
    have hq0 : 0 ≤ q := by
      rw [hqd]
      positivity
    have hslack : 0 ≤ q * (s + t) * (1 - 2 * q) :=
      mul_nonneg (mul_nonneg hq0 (add_nonneg hs ht)) (by linarith)
    have h3 : d * (1 - q) ≤ (t + 2 * q * (s + t)) * (1 - q) := by nlinarith
    exact le_of_mul_le_mul_right h3 (by linarith)
  exact fun x y => (hΔd x y).trans (mul_le_mul_of_nonneg_right hfin (hw x y).le)

end AndersonEdge
