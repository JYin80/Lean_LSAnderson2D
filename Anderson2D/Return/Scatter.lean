module

public import Anderson2D.Return.TransferData

/-!
# The scattering matrix of a patch, §10.2.2

The exact identities of the scattering matrix `S_b` of a patch and of the vectors `η_x`, the
bounds on `S_b` and `η_x` under free caps, and the charge of a patch of bounded rank.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Spatial

noncomputable section

namespace Anderson2D.Return

variable {l : ℕ} [NeZero l]

section Helpers

/-- `ξ*ξ = ‖ξ‖²`. -/
private theorem sc_dot_self (v : Site l → ℂ) : star v ⬝ᵥ v = ((l2sq v : ℝ) : ℂ) := by
  simp only [dotProduct, l2sq, Pi.star_apply]
  push_cast
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Complex.star_def, Complex.conj_mul']

private theorem sc_l2sq_nonneg (v : Site l → ℂ) : 0 ≤ l2sq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Cauchy–Schwarz: `|u*w| ≤ ‖u‖‖w‖`. -/
private theorem sc_cs (u w : Site l → ℂ) :
    ‖star u ⬝ᵥ w‖ ≤ Real.sqrt (l2sq u) * Real.sqrt (l2sq w) := by
  calc ‖star u ⬝ᵥ w‖ = ‖∑ a, star (u a) * w a‖ := rfl
    _ ≤ ∑ a, ‖star (u a) * w a‖ := norm_sum_le _ _
    _ = ∑ a, ‖u a‖ * ‖w a‖ := by simp only [norm_mul, norm_star]
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt _ _ _

private theorem sc_op_sqrt {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (h : OpNormLe M t)
    (ht : 0 ≤ t) (v : Site l → ℂ) : Real.sqrt (l2sq (M *ᵥ v)) ≤ t * Real.sqrt (l2sq v) := by
  rw [← Real.sqrt_sq ht, ← Real.sqrt_mul (sq_nonneg t)]
  exact Real.sqrt_le_sqrt (h v)

private theorem sc_op_of_sqrt {M : Matrix (Site l) (Site l) ℂ} {t : ℝ}
    (h : ∀ v, Real.sqrt (l2sq (M *ᵥ v)) ≤ t * Real.sqrt (l2sq v)) : OpNormLe M t := by
  intro v
  have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (h v) 2
  rw [Real.sq_sqrt (sc_l2sq_nonneg _), mul_pow, Real.sq_sqrt (sc_l2sq_nonneg _)] at h3
  exact h3

/-- `‖Mv‖² ≤ t‖v‖‖Mv‖` for all `v` gives `‖M‖ ≤ t`. -/
private theorem sc_op_of_le {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ v, l2sq (M *ᵥ v) ≤ t * Real.sqrt (l2sq v) * Real.sqrt (l2sq (M *ᵥ v))) :
    OpNormLe M t := by
  refine sc_op_of_sqrt fun v => ?_
  have hs : Real.sqrt (l2sq (M *ᵥ v)) * Real.sqrt (l2sq (M *ᵥ v)) = l2sq (M *ᵥ v) :=
    Real.mul_self_sqrt (sc_l2sq_nonneg _)
  rcases (Real.sqrt_nonneg (l2sq (M *ᵥ v))).eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg ht (Real.sqrt_nonneg _)
  · have h2 : Real.sqrt (l2sq (M *ᵥ v)) * Real.sqrt (l2sq (M *ᵥ v)) ≤
        t * Real.sqrt (l2sq v) * Real.sqrt (l2sq (M *ᵥ v)) := by
      rw [hs]
      exact h v
    exact le_of_mul_le_mul_right h2 h0

/-- A bound on the sesquilinear form `c*Na` gives the operator bound. -/
private theorem sc_op_of_form {N : Matrix (Site l) (Site l) ℂ} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ a c : Site l → ℂ, ‖star c ⬝ᵥ (N *ᵥ a)‖ ≤
      t * Real.sqrt (l2sq a) * Real.sqrt (l2sq c)) : OpNormLe N t := by
  refine sc_op_of_le ht fun a => ?_
  have h1 := h a (N *ᵥ a)
  rwa [sc_dot_self, Complex.norm_real, Real.norm_of_nonneg (sc_l2sq_nonneg _)] at h1

private theorem sc_op_mul {A B : Matrix (Site l) (Site l) ℂ} {a b : ℝ} (hA : OpNormLe A a)
    (hB : OpNormLe B b) : OpNormLe (A * B) (a * b) := fun v => by
  rw [← mulVec_mulVec]
  calc _ ≤ a ^ 2 * ∑ x, ‖(B *ᵥ v) x‖ ^ 2 := hA (B *ᵥ v)
    _ ≤ a ^ 2 * (b ^ 2 * ∑ x, ‖v x‖ ^ 2) := mul_le_mul_of_nonneg_left (hB v) (sq_nonneg a)
    _ = (a * b) ^ 2 * ∑ x, ‖v x‖ ^ 2 := by ring

private theorem sc_sqrt_eq (u : Site l → ℂ) :
    Real.sqrt (l2sq u) = ‖(WithLp.toLp 2 u : EuclideanSpace ℂ (Site l))‖ := by
  rw [EuclideanSpace.norm_eq]
  rfl

private theorem sc_sqrt_sub (u w : Site l → ℂ) :
    Real.sqrt (l2sq (u - w)) ≤ Real.sqrt (l2sq u) + Real.sqrt (l2sq w) := by
  rw [sc_sqrt_eq, sc_sqrt_eq, sc_sqrt_eq, WithLp.toLp_sub]
  exact norm_sub_le _ _

private theorem sc_op_sub {A B : Matrix (Site l) (Site l) ℂ} {a b : ℝ} (hA : OpNormLe A a)
    (hB : OpNormLe B b) (ha : 0 ≤ a) (hb : 0 ≤ b) : OpNormLe (A - B) (a + b) :=
  sc_op_of_sqrt fun v => by
    rw [sub_mulVec]
    calc _ ≤ _ := sc_sqrt_sub _ _
      _ ≤ a * Real.sqrt (l2sq v) + b * Real.sqrt (l2sq v) :=
          add_le_add (sc_op_sqrt hA ha v) (sc_op_sqrt hB hb v)
      _ = _ := by ring

/-- `ξ*(Im M)ξ = Im(ξ*Mξ)`. -/
private theorem sc_imPart_form (M : Matrix (Site l) (Site l) ℂ) (v : Site l → ℂ) :
    star v ⬝ᵥ (Warm.imPart M *ᵥ v) = (((star v ⬝ᵥ (M *ᵥ v)).im : ℝ) : ℂ) := by
  have hH : star v ⬝ᵥ (Mᴴ *ᵥ v) = star (star v ⬝ᵥ (M *ᵥ v)) := by
    rw [star_dotProduct, star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec]
  rw [Warm.imPart, smul_mulVec, sub_mulVec, dotProduct_smul, dotProduct_sub, hH,
    Complex.star_def, Complex.sub_conj, smul_eq_mul]
  push_cast
  field_simp

/-- `‖Mv‖² = v*(M*M)v`. -/
private theorem sc_dot_mul (M : Matrix (Site l) (Site l) ℂ) (v : Site l → ℂ) :
    ((l2sq (M *ᵥ v) : ℝ) : ℂ) = star v ⬝ᵥ ((Mᴴ * M) *ᵥ v) := by
  rw [← sc_dot_self, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]

/-- `M*M = −Im M` gives `‖M‖ ≤ 1`. -/
private theorem sc_op_one_of_im {M : Matrix (Site l) (Site l) ℂ}
    (h : Mᴴ * M = -Warm.imPart M) : OpNormLe M 1 := by
  refine sc_op_of_le zero_le_one fun v => ?_
  have e := sc_dot_mul M v
  rw [h, neg_mulVec, dotProduct_neg, sc_imPart_form] at e
  have e' : l2sq (M *ᵥ v) = -(star v ⬝ᵥ (M *ᵥ v)).im := by exact_mod_cast e
  calc l2sq (M *ᵥ v) = -(star v ⬝ᵥ (M *ᵥ v)).im := e'
    _ ≤ ‖star v ⬝ᵥ (M *ᵥ v)‖ := (neg_le_abs _).trans (Complex.abs_im_le_norm _)
    _ ≤ Real.sqrt (l2sq v) * Real.sqrt (l2sq (M *ᵥ v)) := sc_cs _ _
    _ = 1 * Real.sqrt (l2sq v) * Real.sqrt (l2sq (M *ᵥ v)) := by ring

/-- An orthogonal projection has norm at most one. -/
private theorem sc_op_proj {P : Matrix (Site l) (Site l) ℂ} (hP : Pᴴ = P) (hPP : P * P = P) :
    OpNormLe P 1 := by
  refine sc_op_of_le zero_le_one fun v => ?_
  have e := sc_dot_mul P v
  rw [hP, hPP] at e
  have e' : l2sq (P *ᵥ v) = ‖star v ⬝ᵥ (P *ᵥ v)‖ := by
    rw [← e, Complex.norm_real, Real.norm_of_nonneg (sc_l2sq_nonneg _)]
  calc l2sq (P *ᵥ v) = ‖star v ⬝ᵥ (P *ᵥ v)‖ := e'
    _ ≤ Real.sqrt (l2sq v) * Real.sqrt (l2sq (P *ᵥ v)) := sc_cs _ _
    _ = 1 * Real.sqrt (l2sq v) * Real.sqrt (l2sq (P *ᵥ v)) := by ring

end Helpers

section Algebra

/-- The pencil `P` of a positive root inverts `G`: `G⁻¹ = P`, `PG = 1`, `GP = 1`. -/
private theorem sc_root {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} (d : RespData l)
    (hν : IsPositiveRoot H E d.β d.ν) (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) :
    d.G⁻¹ = fieldPencil H E d.β d.ν ∧ fieldPencil H E d.β d.ν * d.G = 1 ∧
      d.G * fieldPencil H E d.β d.ν = 1 := by
  rw [hG]
  exact ⟨nonsing_inv_nonsing_inv _ hν.1, mul_nonsing_inv _ hν.1, nonsing_inv_mul _ hν.1⟩

/-- `G^b = (1 + GΔ)⁻¹G`. -/
private theorem sc_gB {H Δ : Matrix (Site l) (Site l) ℂ} {E : ℝ} (d : RespData l)
    (hν : IsPositiveRoot H E d.β d.ν) (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹)
    (hinv : IsUnit (1 + d.G * Δ).det) : gB d Δ = (1 + d.G * Δ)⁻¹ * d.G := by
  obtain ⟨hGi, hPG, -⟩ := sc_root d hν hG
  have hX : (1 + d.G * Δ) * (1 + d.G * Δ)⁻¹ = 1 := mul_nonsing_inv _ hinv
  rw [gB, hGi]
  apply inv_eq_right_inv
  have e : fieldPencil H E d.β d.ν + Δ = fieldPencil H E d.β d.ν * (1 + d.G * Δ) := by
    rw [mul_add, mul_one, ← mul_assoc, hPG, one_mul]
  rw [e, mul_assoc, ← mul_assoc (1 + d.G * Δ), hX, one_mul, hPG]

private theorem sc_X_left {G Δ X : Matrix (Site l) (Site l) ℂ} (hX : (1 + G * Δ) * X = 1) :
    G - G * (Δ * X) * G = X * G := by
  have h : G - G * (Δ * X) * G - X * G = (1 - (1 + G * Δ) * X) * G := by noncomm_ring
  rw [hX, sub_self, zero_mul] at h
  exact sub_eq_zero.1 h

private theorem sc_X_vec {G Δ X : Matrix (Site l) (Site l) ℂ} (hX : (1 + G * Δ) * X = 1) :
    G - G * (Δ * (X * G)) = X * G := by
  have h : G - G * (Δ * (X * G)) - X * G = (1 - (1 + G * Δ) * X) * G := by noncomm_ring
  rw [hX, sub_self, zero_mul] at h
  exact sub_eq_zero.1 h

private theorem sc_X_right {G Δ X : Matrix (Site l) (Site l) ℂ} (hX : X * (1 + G * Δ) = 1) :
    Δ - Δ * (X * G) * Δ = Δ * X := by
  have h : Δ - Δ * (X * G) * Δ - Δ * X = Δ * (1 - X * (1 + G * Δ)) := by noncomm_ring
  rw [hX, sub_self, mul_zero] at h
  exact sub_eq_zero.1 h

/-- `Im S = −S*(Im G)S` for `S = Δ(1 + GΔ)⁻¹`, `Δ = Δ*`. -/
private theorem sc_imS {G Δ X : Matrix (Site l) (Site l) ℂ} (hΔ : Δᴴ = Δ)
    (hX : (1 + G * Δ) * X = 1) :
    Warm.imPart (Δ * X) = -((Δ * X)ᴴ * Warm.imPart G * (Δ * X)) := by
  have hXH : Xᴴ * (1 + Δ * Gᴴ) = 1 := by
    have h := congrArg conjTranspose hX
    simpa only [conjTranspose_mul, conjTranspose_add, conjTranspose_one, hΔ] using h
  have hSH : (Δ * X)ᴴ = Xᴴ * Δ := by rw [conjTranspose_mul, hΔ]
  have key : Δ * X - Xᴴ * Δ = Xᴴ * Δ * Gᴴ * (Δ * X) - Xᴴ * Δ * G * (Δ * X) := by
    calc Δ * X - Xᴴ * Δ = Xᴴ * (1 + Δ * Gᴴ) * (Δ * X) - Xᴴ * Δ * ((1 + G * Δ) * X) := by
          rw [hXH, hX, one_mul, mul_one]
      _ = _ := by noncomm_ring
  rw [Warm.imPart, Warm.imPart, hSH, key, Matrix.mul_smul, Matrix.smul_mul, ← smul_neg]
  congr 1
  noncomm_ring

end Algebra

/-- §10.2.2, exact part, and (10.13): `G^b = G − GS_bG`,
`Im S_b = −S_b*(Im G)S_b`, `‖BS_bB‖ ≤ 1` for `B = B*` with `B² = P(Im G)P`, `P` an orthogonal
projection with `PΔ = Δ`, `PB = B`; and with `η_x = e_x − ΔG^be_x`: `Gη_x = G^be_x`,
`y^b_x ≤ ‖η_x‖²_𝓑 = y^b_x + reg‖η_x‖²`. -/
theorem scatter_identities {H Δ Pv Bm : Matrix (Site l) (Site l) ℂ} {E reg : ℝ}
    (d : RespData l) (hH : RealSym H) (hβ : 0 < d.β) (hν : IsPositiveRoot H E d.β d.ν)
    (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) (hΔ : RealSym Δ) (hinv : IsUnit (1 + d.G * Δ).det)
    (hreg : 0 ≤ reg) (hPv : Pvᴴ = Pv ∧ Pv * Pv = Pv ∧ Pv * Δ = Δ)
    (hBm : Bmᴴ = Bm ∧ Bm * Bm = Pv * Warm.imPart d.G * Pv ∧ Pv * Bm = Bm) :
    gB d Δ = d.G - d.G * sB d Δ * d.G ∧
      Warm.imPart (sB d Δ) = -((sB d Δ)ᴴ * Warm.imPart d.G * sB d Δ) ∧
      OpNormLe (Bm * sB d Δ * Bm) 1 ∧
      ∀ x : Site l,
        d.G *ᵥ (Pi.single x 1 - Δ *ᵥ (gB d Δ *ᵥ Pi.single x 1)) = gB d Δ *ᵥ Pi.single x 1 ∧
        (gB d Δ x x).im ≤ bNormSq d reg (Pi.single x 1 - Δ *ᵥ (gB d Δ *ᵥ Pi.single x 1)) ∧
        bNormSq d reg (Pi.single x 1 - Δ *ᵥ (gB d Δ *ᵥ Pi.single x 1)) =
          (gB d Δ x x).im + reg * l2sq (Pi.single x 1 - Δ *ᵥ (gB d Δ *ᵥ Pi.single x 1)) := by
  have hX : (1 + d.G * Δ) * (1 + d.G * Δ)⁻¹ = 1 := mul_nonsing_inv _ hinv
  have hgB := sc_gB d hν hG hinv
  have hS : sB d Δ = Δ * (1 + d.G * Δ)⁻¹ := rfl
  have h1 : gB d Δ = d.G - d.G * sB d Δ * d.G := by rw [hgB, hS, sc_X_left hX]
  have h2 : Warm.imPart (sB d Δ) = -((sB d Δ)ᴴ * Warm.imPart d.G * sB d Δ) := sc_imS hΔ.1 hX
  refine ⟨h1, h2, ?_, fun x => ?_⟩
  · obtain ⟨hPvH, -, hPvΔ⟩ := hPv
    obtain ⟨hBmH, hBm2, -⟩ := hBm
    have hPS : Pv * sB d Δ = sB d Δ := by rw [hS, ← mul_assoc, hPvΔ]
    have hSP : (sB d Δ)ᴴ * Pv = (sB d Δ)ᴴ := by
      conv_lhs => rw [← hPvH]
      rw [← conjTranspose_mul, hPS]
    refine sc_op_one_of_im ?_
    have e1 : (Bm * sB d Δ * Bm)ᴴ = Bm * (sB d Δ)ᴴ * Bm := by
      rw [conjTranspose_mul, conjTranspose_mul, hBmH, mul_assoc]
    have e2 : Bm * (sB d Δ)ᴴ * Bm * (Bm * sB d Δ * Bm) =
        Bm * ((sB d Δ)ᴴ * Warm.imPart d.G * sB d Δ) * Bm := by
      calc Bm * (sB d Δ)ᴴ * Bm * (Bm * sB d Δ * Bm) =
            Bm * (sB d Δ)ᴴ * (Bm * Bm) * sB d Δ * Bm := by noncomm_ring
        _ = Bm * ((sB d Δ)ᴴ * Pv) * Warm.imPart d.G * (Pv * sB d Δ) * Bm := by
            rw [hBm2]; noncomm_ring
        _ = _ := by rw [hSP, hPS]; noncomm_ring
    rw [e1, e2, ← neg_neg ((sB d Δ)ᴴ * Warm.imPart d.G * sB d Δ), ← h2, Warm.imPart,
      Warm.imPart, e1, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul]
    congr 2
    noncomm_ring
  · have hGη : d.G *ᵥ (Pi.single x 1 - Δ *ᵥ (gB d Δ *ᵥ Pi.single x 1)) =
        gB d Δ *ᵥ Pi.single x 1 := by
      rw [mulVec_mulVec, mulVec_sub, mulVec_mulVec, ← sub_mulVec]
      congr 1
      rw [hgB]
      exact sc_X_vec hX
    have hq : (star (gB d Δ *ᵥ Pi.single x 1) ⬝ᵥ (Δ *ᵥ (gB d Δ *ᵥ Pi.single x 1))).im = 0 := by
      have h0 : Warm.imPart Δ = 0 := by rw [Warm.imPart, hΔ.1.eq, sub_self, smul_zero]
      have h := sc_imPart_form Δ (gB d Δ *ᵥ Pi.single x 1)
      rw [h0, zero_mulVec, dotProduct_zero] at h
      exact_mod_cast h.symm
    have hdot : star (Pi.single x 1 - Δ *ᵥ (gB d Δ *ᵥ Pi.single x 1)) ⬝ᵥ
        (d.G *ᵥ (Pi.single x 1 - Δ *ᵥ (gB d Δ *ᵥ Pi.single x 1))) =
        gB d Δ x x - star (gB d Δ *ᵥ Pi.single x 1) ⬝ᵥ (Δ *ᵥ (gB d Δ *ᵥ Pi.single x 1)) := by
      rw [hGη, star_sub, sub_dotProduct]
      congr 1
      · simp
      · rw [star_mulVec, ← dotProduct_mulVec, hΔ.1.eq]
    have hbn : bNormSq d reg (Pi.single x 1 - Δ *ᵥ (gB d Δ *ᵥ Pi.single x 1)) =
        (gB d Δ x x).im + reg * l2sq (Pi.single x 1 - Δ *ᵥ (gB d Δ *ᵥ Pi.single x 1)) := by
      rw [bNormSq, hdot, Complex.sub_im, hq, sub_zero]
    refine ⟨hGη, ?_, hbn⟩
    rw [hbn]
    have := mul_nonneg hreg (sc_l2sq_nonneg (Pi.single x 1 - Δ *ᵥ (gB d Δ *ᵥ Pi.single x 1)))
    linarith

section Ward

/-- The Ward identity at a positive root: `Im G = G(β[y])G*`. -/
private theorem sc_ward {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} (d : RespData l)
    (hH : RealSym H) (hν : IsPositiveRoot H E d.β d.ν) (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) :
    Warm.imPart d.G = d.G * ((d.β : ℂ) • diagonal fun a => ((d.y a : ℝ) : ℂ)) * d.Gᴴ := by
  obtain ⟨-, hPG, hGP⟩ := sc_root d hν hG
  have hPH : (fieldPencil H E d.β d.ν)ᴴ * d.Gᴴ = 1 := by
    rw [← conjTranspose_mul, hGP, conjTranspose_one]
  have hdiff : (fieldPencil H E d.β d.ν)ᴴ - fieldPencil H E d.β d.ν =
      (d.β : ℂ) • (diagonal d.ν - diagonal (star d.ν)) := by
    simp only [fieldPencil, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hH.1.eq,
      diagonal_conjTranspose, Complex.star_def, Complex.conj_ofReal, smul_sub]
    abel
  have hdiag : (2 * Complex.I)⁻¹ • ((d.β : ℂ) • (diagonal d.ν - diagonal (star d.ν))) =
      (d.β : ℂ) • diagonal fun a => ((d.y a : ℝ) : ℂ) := by
    ext a b
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.smul_apply, Matrix.sub_apply, diagonal_apply_eq, Pi.star_apply,
        smul_eq_mul, RespData.y, Complex.star_def, Complex.sub_conj]
      push_cast
      field_simp
    · simp [diagonal_apply_ne _ hab]
  calc Warm.imPart d.G
      = (2 * Complex.I)⁻¹ • (d.G * ((fieldPencil H E d.β d.ν)ᴴ - fieldPencil H E d.β d.ν) *
          d.Gᴴ) := by
        rw [Warm.imPart, mul_sub, sub_mul, mul_assoc d.G, hPH, mul_one, hGP, one_mul]
    _ = _ := by
        rw [hdiff, ← hdiag]
        simp only [Matrix.mul_smul, Matrix.smul_mul]

/-- `Im(w*Gw) ≤ (∑_{z∈S} y_z)‖w‖²` for `w` supported in `S`, from the Ward identity. -/
private theorem sc_ward_le {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} {S : Finset (Site l)}
    (d : RespData l) (hH : RealSym H) (hβ : 0 < d.β) (hν : IsPositiveRoot H E d.β d.ν)
    (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) (w : Site l → ℂ) (hw : ∀ a ∉ S, w a = 0) :
    (star w ⬝ᵥ (d.G *ᵥ w)).im ≤ (∑ z ∈ S, d.y z) * l2sq w := by
  have hW := sc_ward d hH hν hG
  have hdg : ∀ a, d.G a a = d.ν a := fun a => by rw [hν.2.1 a, ← hG]
  have hform : (star w ⬝ᵥ (d.G *ᵥ w)).im = ∑ c, d.β * d.y c * ‖(d.Gᴴ *ᵥ w) c‖ ^ 2 := by
    have h := sc_imPart_form d.G w
    rw [hW, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      show star w ᵥ* d.G = star (d.Gᴴ *ᵥ w) by rw [star_mulVec, conjTranspose_conjTranspose]] at h
    have e : star (d.Gᴴ *ᵥ w) ⬝ᵥ (((d.β : ℂ) • diagonal fun a => ((d.y a : ℝ) : ℂ)) *ᵥ
        (d.Gᴴ *ᵥ w)) = ((∑ c, d.β * d.y c * ‖(d.Gᴴ *ᵥ w) c‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, smul_mulVec, mulVec_diagonal, Pi.smul_apply, smul_eq_mul,
        Pi.star_apply]
      push_cast
      refine Finset.sum_congr rfl fun c _ => ?_
      calc star ((d.Gᴴ *ᵥ w) c) * ((d.β : ℂ) * ((d.y c : ℂ) * (d.Gᴴ *ᵥ w) c)) =
          (d.β : ℂ) * (d.y c : ℂ) * (star ((d.Gᴴ *ᵥ w) c) * (d.Gᴴ *ᵥ w) c) := by ring
        _ = _ := by rw [Complex.star_def, Complex.conj_mul']
    rw [e] at h
    exact_mod_cast h.symm
  have hu : ∀ c, ‖(d.Gᴴ *ᵥ w) c‖ ^ 2 ≤ (∑ a ∈ S, ‖d.G a c‖ ^ 2) * l2sq w := fun c => by
    have e : (d.Gᴴ *ᵥ w) c = ∑ a ∈ S, star (d.G a c) * w a := by
      simp only [mulVec, dotProduct, conjTranspose_apply]
      exact (Finset.sum_subset (Finset.subset_univ S) fun a _ ha => by
        rw [hw a ha, mul_zero]).symm
    have h1 : ‖(d.Gᴴ *ᵥ w) c‖ ≤ ∑ a ∈ S, ‖d.G a c‖ * ‖w a‖ := by
      rw [e]
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      simp only [norm_mul, norm_star]
    have h2 := Real.sum_mul_le_sqrt_mul_sqrt S (fun a => ‖d.G a c‖) (fun a => ‖w a‖)
    have h3 : ∑ a ∈ S, ‖w a‖ ^ 2 ≤ l2sq w :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ => sq_nonneg _
    have h4 : ‖(d.Gᴴ *ᵥ w) c‖ ≤ Real.sqrt (∑ a ∈ S, ‖d.G a c‖ ^ 2) * Real.sqrt (l2sq w) :=
      h1.trans (h2.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h3)
        (Real.sqrt_nonneg _)))
    calc ‖(d.Gᴴ *ᵥ w) c‖ ^ 2 ≤
        (Real.sqrt (∑ a ∈ S, ‖d.G a c‖ ^ 2) * Real.sqrt (l2sq w)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h4 2
      _ = _ := by
          rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
            Real.sq_sqrt (sc_l2sq_nonneg w)]
  have hy : ∀ a, ∑ c, d.β * d.y c * ‖d.G a c‖ ^ 2 = d.y a := fun a => by
    have h := congrFun (congrFun hW a) a
    have lhs : Warm.imPart d.G a a = ((d.y a : ℝ) : ℂ) := by
      simp only [Warm.imPart, Matrix.smul_apply, Matrix.sub_apply, conjTranspose_apply,
        smul_eq_mul, hdg, RespData.y, Complex.star_def, Complex.sub_conj]
      push_cast
      field_simp
    have rhs : (d.G * ((d.β : ℂ) • diagonal fun a => ((d.y a : ℝ) : ℂ)) * d.Gᴴ) a a =
        ((∑ c, d.β * d.y c * ‖d.G a c‖ ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply]
      simp only [mul_diagonal, conjTranspose_apply, smul_eq_mul, Finset.mul_sum]
      push_cast
      refine Finset.sum_congr rfl fun c _ => ?_
      calc (d.β : ℂ) * (d.G a c * (d.y c : ℂ) * star (d.G a c)) =
          (d.β : ℂ) * (d.y c : ℂ) * (d.G a c * star (d.G a c)) := by ring
        _ = _ := by rw [Complex.star_def, Complex.mul_conj']
    rw [lhs, rhs] at h
    exact_mod_cast h.symm
  have hby : ∀ c, 0 ≤ d.β * d.y c := fun c => mul_nonneg hβ.le (hν.2.2 c).le
  calc (star w ⬝ᵥ (d.G *ᵥ w)).im = ∑ c, d.β * d.y c * ‖(d.Gᴴ *ᵥ w) c‖ ^ 2 := hform
    _ ≤ ∑ c, d.β * d.y c * ((∑ a ∈ S, ‖d.G a c‖ ^ 2) * l2sq w) :=
        Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hu c) (hby c)
    _ = ∑ c, ∑ a ∈ S, d.β * d.y c * ‖d.G a c‖ ^ 2 * l2sq w := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        ring
    _ = ∑ a ∈ S, ∑ c, d.β * d.y c * ‖d.G a c‖ ^ 2 * l2sq w := Finset.sum_comm
    _ = (∑ a ∈ S, ∑ c, d.β * d.y c * ‖d.G a c‖ ^ 2) * l2sq w := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul]
    _ = (∑ z ∈ S, d.y z) * l2sq w := by simp_rw [hy]

private theorem sc_l2sq_single (x : Site l) : l2sq (Pi.single x (1 : ℂ)) = 1 := by
  rw [l2sq, Finset.sum_eq_single x (fun b _ hb => by simp [hb]) (by simp)]
  simp

end Ward

/-- §10.2.2 with free caps: `‖Δ‖ ≤ K`, `‖P_SG^bP_S‖ ≤ t` give `‖S_b‖ ≤ K + K²t` and
`‖η_x‖ ≤ 1 + Kt`; `‖B‖² ≤ ∑_{z∈S} y_z`. -/
theorem scatter_bounds {H Δ : Matrix (Site l) (Site l) ℂ} {E : ℝ} {S : Finset (Site l)}
    {K t : ℝ} (d : RespData l) (x : Site l) (hH : RealSym H) (hβ : 0 < d.β)
    (hν : IsPositiveRoot H E d.β d.ν) (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹)
    (hΔ : IsPatch Δ S K) (hK : OpNormLe Δ K) (hK0 : 0 ≤ K) (ht : 0 ≤ t)
    (hinv : IsUnit (1 + d.G * Δ).det)
    (htest : OpNormLe (projOn (insert x S) * gB d Δ * projOn (insert x S)) t) :
    OpNormLe (sB d Δ) (K + K ^ 2 * t) ∧
      l2sq (Pi.single x 1 - Δ *ᵥ (gB d Δ *ᵥ Pi.single x 1)) ≤ (1 + K * t) ^ 2 ∧
      ∀ u : Site l → ℂ, (star (Δ *ᵥ u) ⬝ᵥ (d.G *ᵥ (Δ *ᵥ u))).im ≤
        (∑ z ∈ S, d.y z) * l2sq (Δ *ᵥ u) := by
  obtain ⟨hsupp, -, -⟩ := hΔ
  have hX' : (1 + d.G * Δ)⁻¹ * (1 + d.G * Δ) = 1 := nonsing_inv_mul _ hinv
  have hgB := sc_gB d hν hG hinv
  have hΔQ : Δ * projOn (insert x S) = Δ := by
    ext a b
    simp only [projOn, mul_diagonal]
    by_cases hb : b ∈ insert x S
    · simp [hb]
    · have hb' : b ∉ S := fun h => hb (Finset.mem_insert_of_mem h)
      simp [hb, hsupp a b (Or.inr hb')]
  have hQΔ : projOn (insert x S) * Δ = Δ := by
    ext a b
    simp only [projOn, diagonal_mul]
    by_cases ha : a ∈ insert x S
    · simp [ha]
    · have ha' : a ∉ S := fun h => ha (Finset.mem_insert_of_mem h)
      simp [ha, hsupp a b (Or.inl ha')]
  have hQe : projOn (insert x S) *ᵥ Pi.single x (1 : ℂ) = Pi.single x 1 := by
    ext a
    simp only [projOn, mulVec_diagonal, Pi.single_apply]
    by_cases h : a = x
    · simp [h]
    · simp [h]
  have hA : OpNormLe (Δ * (projOn (insert x S) * gB d Δ * projOn (insert x S))) (K * t) :=
    sc_op_mul hK htest
  refine ⟨?_, ?_, fun u => sc_ward_le d hH hβ hν hG (Δ *ᵥ u) fun a ha => ?_⟩
  · have hS3 : sB d Δ = Δ - Δ * (projOn (insert x S) * gB d Δ * projOn (insert x S)) * Δ := by
      have e : Δ * (projOn (insert x S) * gB d Δ * projOn (insert x S)) * Δ =
          Δ * gB d Δ * Δ := by
        calc Δ * (projOn (insert x S) * gB d Δ * projOn (insert x S)) * Δ =
            (Δ * projOn (insert x S)) * gB d Δ * (projOn (insert x S) * Δ) := by noncomm_ring
          _ = _ := by rw [hΔQ, hQΔ]
      rw [e, hgB, sc_X_right hX']
      rfl
    have h := sc_op_sub hK (sc_op_mul hA hK) hK0 (mul_nonneg (mul_nonneg hK0 ht) hK0)
    rw [hS3]
    convert h using 1
    ring
  · have hη : Δ *ᵥ (gB d Δ *ᵥ Pi.single x 1) =
        (Δ * (projOn (insert x S) * gB d Δ * projOn (insert x S))) *ᵥ Pi.single x 1 := by
      have e : Δ * (projOn (insert x S) * gB d Δ * projOn (insert x S)) =
          Δ * gB d Δ * projOn (insert x S) := by
        simp only [← mul_assoc]
        rw [hΔQ]
      rw [e, ← mulVec_mulVec, hQe, mulVec_mulVec]
    have h1 := sc_sqrt_sub (Pi.single x (1 : ℂ))
      ((Δ * (projOn (insert x S) * gB d Δ * projOn (insert x S))) *ᵥ Pi.single x 1)
    have h2 := sc_op_sqrt hA (mul_nonneg hK0 ht) (Pi.single x 1)
    rw [sc_l2sq_single, Real.sqrt_one] at h1 h2
    rw [hη]
    have h3 : Real.sqrt (l2sq (Pi.single x 1 -
        (Δ * (projOn (insert x S) * gB d Δ * projOn (insert x S))) *ᵥ Pi.single x 1)) ≤
        1 + K * t := by linarith
    calc _ = Real.sqrt (l2sq (Pi.single x 1 -
        (Δ * (projOn (insert x S) * gB d Δ * projOn (insert x S))) *ᵥ Pi.single x 1)) ^ 2 :=
          (Real.sq_sqrt (sc_l2sq_nonneg _)).symm
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 2
  · simp [mulVec, dotProduct, hsupp a _ (Or.inl ha)]

section Charge

/-- A Hermitian matrix `B` has a Hermitian `C` with `BC = CB` and `BCB = B` (the inverse of `B`
on its range, by the spectral theorem). -/
private theorem sc_pinv {B : Matrix (Site l) (Site l) ℂ} (hB : B.IsHermitian) :
    ∃ C : Matrix (Site l) (Site l) ℂ, Cᴴ = C ∧ B * C = C * B ∧ B * C * B = B := by
  set U : Matrix (Site l) (Site l) ℂ := (hB.eigenvectorUnitary : Matrix (Site l) (Site l) ℂ)
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self hB.eigenvectorUnitary
  set f : Site l → ℂ := RCLike.ofReal ∘ hB.eigenvalues with hf
  have hspec : B = U * diagonal f * star U := by
    conv_lhs => rw [hB.spectral_theorem]
    rfl
  have hconj : ∀ X Y : Matrix (Site l) (Site l) ℂ,
      U * X * star U * (U * Y * star U) = U * (X * Y) * star U := by
    intro X Y
    calc U * X * star U * (U * Y * star U) = U * X * (star U * U) * Y * star U := by
          simp only [mul_assoc]
      _ = _ := by rw [hUU, mul_one]; simp only [mul_assoc]
  refine ⟨U * diagonal (fun i => (f i)⁻¹) * star U, ?_, ?_, ?_⟩
  · simp only [conjTranspose_mul, star_eq_conjTranspose, conjTranspose_conjTranspose,
      diagonal_conjTranspose, mul_assoc]
    congr 3
    funext i
    simp [hf]
  · rw [hspec, hconj, hconj, diagonal_mul_diagonal, diagonal_mul_diagonal]
    rw [show (fun i => f i * (f i)⁻¹) = fun i => (f i)⁻¹ * f i from
      funext fun i => mul_comm _ _]
  · rw [hspec, hconj, hconj, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 2
    funext i
    by_cases h : f i = 0
    · simp
    · field_simp

/-- The trace in the eigenbasis of a Hermitian matrix. -/
private theorem sc_trace_basis {K : Matrix (Site l) (Site l) ℂ} (hK : K.IsHermitian)
    (Z : Matrix (Site l) (Site l) ℂ) :
    Z.trace = ∑ i, star ⇑(hK.eigenvectorBasis i) ⬝ᵥ (Z *ᵥ ⇑(hK.eigenvectorBasis i)) := by
  set U : Matrix (Site l) (Site l) ℂ := (hK.eigenvectorUnitary : Matrix (Site l) (Site l) ℂ)
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hK.eigenvectorUnitary
  calc Z.trace = (Z * U * star U).trace := by rw [mul_assoc, hUU, mul_one]
    _ = (star U * (Z * U)).trace := trace_mul_comm _ _
    _ = _ := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.star_apply, dotProduct,
        mulVec, Pi.star_apply, U, IsHermitian.eigenvectorUnitary_apply]

/-- `|tr(AX)| ≤ rank X · ‖A‖‖X‖`. -/
private theorem sc_trace_le (A X : Matrix (Site l) (Site l) ℂ) {a x : ℝ} (hA : OpNormLe A a)
    (hX : OpNormLe X x) (ha : 0 ≤ a) (hx : 0 ≤ x) :
    ‖(A * X).trace‖ ≤ X.rank * (a * x) := by
  have hK : (Xᴴ * X).IsHermitian := isHermitian_conjTranspose_mul_self X
  have hw1 : ∀ i, l2sq ⇑(hK.eigenvectorBasis i) = 1 := fun i => by
    have h := hK.eigenvectorBasis.orthonormal.1 i
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
    exact h
  have hzero : ∀ i, hK.eigenvalues i = 0 → X *ᵥ ⇑(hK.eigenvectorBasis i) = 0 := fun i hi => by
    have h1 := hK.mulVec_eigenvectorBasis i
    rw [hi, zero_smul] at h1
    have h2 := sc_dot_mul X ⇑(hK.eigenvectorBasis i)
    rw [h1, dotProduct_zero] at h2
    have h3 : l2sq (X *ᵥ ⇑(hK.eigenvectorBasis i)) = 0 := by exact_mod_cast h2
    funext b
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg (fun c _ =>
      sq_nonneg ‖(X *ᵥ ⇑(hK.eigenvectorBasis i)) c‖)).1 h3 b (Finset.mem_univ b)
    simpa using h4
  have hterm : ∀ i, ‖star ⇑(hK.eigenvectorBasis i) ⬝ᵥ ((A * X) *ᵥ ⇑(hK.eigenvectorBasis i))‖ ≤
      a * x := fun i => by
    have h := (sc_cs _ _).trans (mul_le_mul_of_nonneg_left
      (sc_op_sqrt (sc_op_mul hA hX) (mul_nonneg ha hx) ⇑(hK.eigenvectorBasis i))
      (Real.sqrt_nonneg (l2sq ⇑(hK.eigenvectorBasis i))))
    rwa [hw1, Real.sqrt_one, one_mul, mul_one] at h
  have hcard : ((Finset.univ.filter fun i => hK.eigenvalues i ≠ 0).card : ℝ) = X.rank := by
    have h := hK.rank_eq_card_non_zero_eigs
    open scoped ComplexOrder in rw [rank_conjTranspose_mul_self X, Fintype.card_subtype] at h
    rw [h]
  rw [sc_trace_basis hK, ← Finset.sum_filter_of_ne (p := fun i => hK.eigenvalues i ≠ 0)]
  · calc _ ≤ ∑ i ∈ Finset.univ.filter (fun i => hK.eigenvalues i ≠ 0),
          ‖star ⇑(hK.eigenvectorBasis i) ⬝ᵥ ((A * X) *ᵥ ⇑(hK.eigenvectorBasis i))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _i ∈ Finset.univ.filter (fun i => hK.eigenvalues i ≠ 0), a * x :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
  · intro i _ hi h0
    apply hi
    rw [← mulVec_mulVec, hzero i h0, mulVec_zero, dotProduct_zero]

/-- A matrix whose sesquilinear form vanishes is zero. -/
private theorem sc_mat_ext {Z : Matrix (Site l) (Site l) ℂ}
    (h : ∀ p q : Site l → ℂ, star q ⬝ᵥ (Z *ᵥ p) = 0) : Z = 0 := by
  ext i j
  have h1 := h (Pi.single j 1) (Pi.single i 1)
  simpa [mulVec_single_one] using h1

end Charge

/-- The rank form of the charge (§10.2.1 Conclusions): a patch of `rank ≤ r` with
`‖B_eS_bB_e‖ ≤ 2` (`B_e = B_e*`, `B_e² = P(Im G + e^{−bT})P`, `P` the orthogonal projection onto
`ran Δ`) has charge `κ = 2r`. -/
theorem charge_of_rank {Δ H Pv Bme : Matrix (Site l) (Site l) ℂ} {E b T : ℝ} {r : ℕ}
    (d : RespData l) (hH : RealSym H) (hν : IsPositiveRoot H E d.β d.ν)
    (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) (hΔ : RealSym Δ) (hr : Δ.rank ≤ r)
    (hinv : IsUnit (1 + d.G * Δ).det)
    (hPv : Pvᴴ = Pv ∧ Pv * Pv = Pv ∧ Pv * Δ = Δ ∧ Pv.rank = Δ.rank)
    (hBme : Bmeᴴ = Bme ∧
      Bme * Bme = Pv * (Warm.imPart d.G + (Real.exp (-(b * T)) : ℂ) • 1) * Pv ∧ Pv * Bme = Bme)
    (h2 : OpNormLe (Bme * sB d Δ * Bme) 2) :
    ChargeLe d Δ (Real.exp (-(b * T))) (2 * r) := by
  obtain ⟨hPvH, hPv2, hPvΔ, hPvr⟩ := hPv
  obtain ⟨hBH, hB2, hPB⟩ := hBme
  have hX' : (1 + d.G * Δ)⁻¹ * (1 + d.G * Δ) = 1 := nonsing_inv_mul _ hinv
  have hΔPv : Δ * Pv = Δ := by
    have h := congrArg conjTranspose hPvΔ
    rwa [conjTranspose_mul, hPvH, hΔ.1.eq] at h
  have hBPv : Bme * Pv = Bme := by
    have h := congrArg conjTranspose hPB
    rwa [conjTranspose_mul, hPvH, hBH] at h
  have hS3 : sB d Δ = Δ - Δ * ((1 + d.G * Δ)⁻¹ * d.G) * Δ := (sc_X_right hX').symm
  have hPS : Pv * sB d Δ = sB d Δ := by rw [sB, ← mul_assoc, hPvΔ]
  have hSP : sB d Δ * Pv = sB d Δ := by
    rw [hS3, sub_mul, mul_assoc (Δ * _) Δ Pv, hΔPv]
  have hran : ∀ w, ∃ u, Pv *ᵥ w = Δ *ᵥ u := by
    have hle : LinearMap.range Δ.mulVecLin ≤ LinearMap.range Pv.mulVecLin := by
      rintro _ ⟨u, rfl⟩
      exact ⟨Δ *ᵥ u, by rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, hPvΔ]⟩
    have heq := Submodule.eq_of_le_of_finrank_eq hle
      (by rw [finrank_range_mulVecLin, finrank_range_mulVecLin, hPvr])
    intro w
    have hw : Pv *ᵥ w ∈ LinearMap.range Pv.mulVecLin := ⟨w, mulVecLin_apply _ _⟩
    rw [← heq] at hw
    obtain ⟨u, hu⟩ := hw
    exact ⟨u, by rw [← hu, mulVecLin_apply]⟩
  have hvP : ∀ q : Site l → ℂ, star (Pv *ᵥ q) ᵥ* Pv = star (Pv *ᵥ q) := fun q => by
    rw [show star (Pv *ᵥ q) ᵥ* Pv = star (Pvᴴ *ᵥ (Pv *ᵥ q)) by
      rw [star_mulVec Pvᴴ (Pv *ᵥ q), conjTranspose_conjTranspose], hPvH, mulVec_mulVec, hPv2]
  have hbn : ∀ p : Site l → ℂ,
      bNormSq d (Real.exp (-(b * T))) (Pv *ᵥ p) = l2sq (Bme *ᵥ p) := fun p => by
    have e1 : Bme *ᵥ p = Bme *ᵥ (Pv *ᵥ p) := by rw [mulVec_mulVec, hBPv]
    have h := sc_dot_mul Bme (Pv *ᵥ p)
    rw [hBH, hB2, ← e1, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec _ Pv Pv, hPv2,
      dotProduct_mulVec, hvP, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
      dotProduct_smul, sc_imPart_form, sc_dot_self, smul_eq_mul] at h
    rw [bNormSq]
    exact_mod_cast h.symm
  obtain ⟨C, hCH, hBC, hBCB⟩ := sc_pinv (B := Bme) hBH
  have hPpH : (Bme * C)ᴴ = Bme * C := by rw [conjTranspose_mul, hCH, hBH, hBC]
  have hPp2 : Bme * C * (Bme * C) = Bme * C := by
    calc Bme * C * (Bme * C) = Bme * C * Bme * C := by simp only [mul_assoc]
      _ = _ := by rw [hBCB]
  have hBPp : Bme * (Bme * C) = Bme := by
    calc Bme * (Bme * C) = Bme * (C * Bme) := by rw [hBC]
      _ = Bme * C * Bme := by simp only [mul_assoc]
      _ = Bme := hBCB
  intro M hM
  have hM' : ∀ p q : Site l → ℂ, ‖star (Pv *ᵥ q) ⬝ᵥ (M *ᵥ (Pv *ᵥ p))‖ ≤
      Real.sqrt (l2sq (Bme *ᵥ p)) * Real.sqrt (l2sq (Bme *ᵥ q)) := by
    intro p q
    obtain ⟨u, hu⟩ := hran p
    obtain ⟨v, hv⟩ := hran q
    have h := hM u v
    rwa [← hu, ← hv, bNorm, bNorm, hbn, hbn] at h
  have hker : ∀ p, Bme *ᵥ (p - (Bme * C) *ᵥ p) = 0 := fun p => by
    rw [mulVec_sub, mulVec_mulVec, hBPp, sub_self]
  have hl2 : l2sq (0 : Site l → ℂ) = 0 := by simp [l2sq]
  have hpair : ∀ p q : Site l → ℂ,
      star q ⬝ᵥ ((Pv * M * Pv) *ᵥ p) = star (Pv *ᵥ q) ⬝ᵥ (M *ᵥ (Pv *ᵥ p)) := fun p q => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, star_mulVec, hPvH, ← dotProduct_mulVec]
  have hstarP : ∀ q : Site l → ℂ, star q ᵥ* (Bme * C) = star ((Bme * C) *ᵥ q) := fun q => by
    rw [star_mulVec, hPpH]
  have hMP : Pv * M * Pv * (Bme * C) = Pv * M * Pv := by
    have h0 := sc_mat_ext (Z := Pv * M * Pv - Pv * M * Pv * (Bme * C)) fun p q => by
      rw [sub_mulVec, ← mulVec_mulVec p (Pv * M * Pv), ← mulVec_sub, hpair]
      have h := hM' (p - (Bme * C) *ᵥ p) q
      rw [hker, hl2, Real.sqrt_zero, zero_mul] at h
      exact norm_le_zero_iff.1 h
    exact (sub_eq_zero.1 h0).symm
  have hPM : Bme * C * (Pv * M * Pv) = Pv * M * Pv := by
    have h0 := sc_mat_ext (Z := Pv * M * Pv - Bme * C * (Pv * M * Pv)) fun p q => by
      rw [sub_mulVec, ← mulVec_mulVec _ (Bme * C), dotProduct_sub,
        dotProduct_mulVec (star q) (Bme * C), hstarP, ← sub_dotProduct, ← star_sub, hpair]
      have h := hM' p (q - (Bme * C) *ᵥ q)
      rw [hker, hl2, Real.sqrt_zero, mul_zero] at h
      exact norm_le_zero_iff.1 h
    exact (sub_eq_zero.1 h0).symm
  have hN : OpNormLe (C * (Pv * M * Pv) * C) 1 := sc_op_of_form zero_le_one fun a c => by
    have e : star c ⬝ᵥ ((C * (Pv * M * Pv) * C) *ᵥ a) =
        star (Pv *ᵥ (C *ᵥ c)) ⬝ᵥ (M *ᵥ (Pv *ᵥ (C *ᵥ a))) := by
      rw [← mulVec_mulVec a (C * (Pv * M * Pv)) C, ← mulVec_mulVec _ C (Pv * M * Pv),
        dotProduct_mulVec, show star c ᵥ* C = star (C *ᵥ c) by rw [star_mulVec, hCH], hpair]
    have h1 := hM' (C *ᵥ a) (C *ᵥ c)
    rw [← e, mulVec_mulVec, mulVec_mulVec] at h1
    have hP1 := sc_op_proj hPpH hPp2
    have ha := sc_op_sqrt hP1 zero_le_one a
    have hc := sc_op_sqrt hP1 zero_le_one c
    calc _ ≤ _ := h1
      _ ≤ (1 * Real.sqrt (l2sq a)) * (1 * Real.sqrt (l2sq c)) :=
          mul_le_mul ha hc (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by ring
  have hY : ((Bme * sB d Δ * Bme).rank : ℝ) ≤ r := by
    have h := (rank_mul_le_left (Bme * sB d Δ) Bme).trans ((rank_mul_le_right Bme (sB d Δ)).trans
      ((rank_mul_le_left Δ _).trans hr))
    exact_mod_cast h
  have htr : (C * (Pv * M * Pv) * C * (Bme * sB d Δ * Bme)).trace = (M * sB d Δ).trace := by
    calc (C * (Pv * M * Pv) * C * (Bme * sB d Δ * Bme)).trace
        = (C * ((Pv * M * Pv) * C * (Bme * sB d Δ * Bme))).trace := by simp only [mul_assoc]
      _ = ((Pv * M * Pv) * C * (Bme * sB d Δ * Bme) * C).trace := trace_mul_comm _ _
      _ = ((Pv * M * Pv) * (C * Bme) * sB d Δ * (Bme * C)).trace := by simp only [mul_assoc]
      _ = ((Pv * M * Pv) * (Bme * C) * sB d Δ * (Bme * C)).trace := by rw [← hBC]
      _ = ((Pv * M * Pv) * sB d Δ * (Bme * C)).trace := by rw [hMP]
      _ = ((Bme * C) * ((Pv * M * Pv) * sB d Δ)).trace := trace_mul_comm _ _
      _ = ((Pv * M * Pv) * sB d Δ).trace := by rw [← mul_assoc, hPM]
      _ = (Pv * (M * Pv * sB d Δ)).trace := by simp only [mul_assoc]
      _ = (M * Pv * sB d Δ * Pv).trace := trace_mul_comm _ _
      _ = (M * sB d Δ).trace := by simp only [mul_assoc, hSP, hPS]
  rw [← htr]
  calc _ ≤ ((Bme * sB d Δ * Bme).rank : ℝ) * (1 * 2) :=
        sc_trace_le _ _ hN h2 zero_le_one zero_le_two
    _ ≤ (r : ℝ) * (1 * 2) := mul_le_mul_of_nonneg_right hY (by norm_num)
    _ = 2 * r := by ring

end Anderson2D.Return
