module

public import Anderson2D.Stage.BaseLocal

/-!
# The analytic drift lemma for a real symmetric base

(13.12) [cl:analytic] for a real symmetric base `H₀ + diag Z`: the generator and the noise of
the analytic `Q` and of `𝒫^♮` along a base branch.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-- Weighted Cauchy–Schwarz: `(∑ p r)² ≤ (∑ p q)(∑ p r²/q)` for `p ≥ 0`, `q > 0`. -/
private theorem loc_wcs {ι : Type*} (s : Finset ι) (p q r : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ i, 0 < q i) :
    (∑ i ∈ s, p i * r i) ^ 2 ≤ (∑ i ∈ s, p i * q i) * ∑ i ∈ s, p i * r i ^ 2 / q i := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (p i * q i))
    (fun i => Real.sqrt (p i / q i) * r i)
  have e1 : ∀ i, Real.sqrt (p i * q i) * (Real.sqrt (p i / q i) * r i) = p i * r i := fun i => by
    rw [← mul_assoc, ← Real.sqrt_mul (mul_nonneg (hp i) (hq i).le)]
    have : p i * q i * (p i / q i) = p i ^ 2 := by
      have := (hq i).ne'
      field_simp
    rw [this, Real.sqrt_sq (hp i)]
  have e2 : ∀ i, Real.sqrt (p i * q i) ^ 2 = p i * q i := fun i =>
    Real.sq_sqrt (mul_nonneg (hp i) (hq i).le)
  have e3 : ∀ i, (Real.sqrt (p i / q i) * r i) ^ 2 = p i * r i ^ 2 / q i := fun i => by
    rw [mul_pow, Real.sq_sqrt (div_nonneg (hp i) (hq i).le)]
    ring
  simp only [e1, e2, e3] at h
  exact h

/-- Cauchy–Schwarz for double sums. -/
private theorem loc_cs_dbl {ι κ : Type*} [Fintype ι] [Fintype κ] (f g : ι → κ → ℝ) :
    (∑ i, ∑ k, f i k * g i k) ^ 2 ≤ (∑ i, ∑ k, f i k ^ 2) * ∑ i, ∑ k, g i k ^ 2 := by
  simp only [← Fintype.sum_prod_type']
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- The Schur test with weights `w`. -/
private theorem loc_schur {T : Matrix (Site l) (Site l) ℂ} (S : Site l → Site l → ℝ)
    (w : Site l → ℝ) (t : ℝ) (hw : ∀ a, 0 < w a) (hT : ∀ a b, ‖T a b‖ ≤ S a b)
    (hrow : ∀ a, ∑ b, S a b * w b ≤ t * w a) (hcol : ∀ b, ∑ a, S a b * w a ≤ t * w b) :
    OpNormLe T t := by
  intro x
  have hS0 : ∀ a b, 0 ≤ S a b := fun a b => (norm_nonneg _).trans (hT a b)
  have ht : 0 ≤ t := by
    have h0 : 0 ≤ ∑ b, S 0 b * w b :=
      Finset.sum_nonneg fun b _ => mul_nonneg (hS0 0 b) (hw b).le
    by_contra hneg
    push Not at hneg
    have := hrow 0
    nlinarith [hw 0]
  have h1 : ∀ a, ‖(T *ᵥ x) a‖ ^ 2 ≤ t * w a * ∑ b, S a b * ‖x b‖ ^ 2 / w b := fun a => by
    have e : ‖(T *ᵥ x) a‖ ≤ ∑ b, S a b * ‖x b‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hT a b) (norm_nonneg _))
    calc _ ≤ (∑ b, S a b * ‖x b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) e 2
      _ ≤ (∑ b, S a b * w b) * ∑ b, S a b * ‖x b‖ ^ 2 / w b :=
        loc_wcs _ _ _ _ (hS0 a) hw
      _ ≤ _ := mul_le_mul_of_nonneg_right (hrow a)
        (Finset.sum_nonneg fun b _ => div_nonneg (mul_nonneg (hS0 a b) (sq_nonneg _)) (hw b).le)
  calc ∑ a, ‖(T *ᵥ x) a‖ ^ 2 ≤ ∑ a, t * w a * ∑ b, S a b * ‖x b‖ ^ 2 / w b :=
        Finset.sum_le_sum fun a _ => h1 a
    _ = t * ∑ b, (‖x b‖ ^ 2 / w b) * ∑ a, S a b * w a := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
    _ ≤ t * ∑ b, (‖x b‖ ^ 2 / w b) * (t * w b) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
          (hcol b) (div_nonneg (sq_nonneg _) (hw b).le)) ht
    _ = t ^ 2 * ∑ b, ‖x b‖ ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        have := (hw b).ne'
        field_simp

/-- A bracket `∑ⱼ Aⱼᴴ Aⱼ` is bounded by its quadratic form. -/
private theorem loc_bracket {ι : Type*} [Fintype ι] (A : ι → Matrix (Site l) (Site l) ℂ)
    (t : ℝ) (ht : 0 ≤ t)
    (h : ∀ x : Site l → ℂ, ∑ j, ∑ a, ‖(A j *ᵥ x) a‖ ^ 2 ≤ t * ∑ a, ‖x a‖ ^ 2) :
    OpNormLe (∑ j, (A j)ᴴ * A j) t := by
  intro x
  set y := (∑ j, (A j)ᴴ * A j) *ᵥ x with hy
  set S := ∑ a, ‖y a‖ ^ 2 with hS
  set X := ∑ a, ‖x a‖ ^ 2 with hX
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun a _ => sq_nonneg _
  have e : (S : ℂ) = ∑ j, ∑ a, star ((A j *ᵥ y) a) * (A j *ᵥ x) a := by
    have e1 : (S : ℂ) = star y ⬝ᵥ y := by
      rw [hS]
      push_cast
      exact Finset.sum_congr rfl fun a _ => by
        rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']
    rw [e1]
    conv_lhs => arg 2; rw [hy, sum_mulVec]
    rw [dotProduct_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
    rfl
  have h1 : S ≤ ∑ j, ∑ a, ‖(A j *ᵥ y) a‖ * ‖(A j *ᵥ x) a‖ := by
    have := congrArg norm e
    rw [Complex.norm_real, Real.norm_of_nonneg hS0] at this
    rw [this]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun a _ => ?_)
    rw [norm_mul, norm_star]
  have h2 : S ^ 2 ≤ (t * S) * (t * X) := by
    calc S ^ 2 ≤ (∑ j, ∑ a, ‖(A j *ᵥ y) a‖ * ‖(A j *ᵥ x) a‖) ^ 2 := pow_le_pow_left₀ hS0 h1 2
      _ ≤ (∑ j, ∑ a, ‖(A j *ᵥ y) a‖ ^ 2) * ∑ j, ∑ a, ‖(A j *ᵥ x) a‖ ^ 2 := loc_cs_dbl _ _
      _ ≤ (t * S) * (t * X) := mul_le_mul (h y) (h x)
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (mul_nonneg ht hS0)
  have h3 : S ^ 2 ≤ (t ^ 2 * X) * S := by nlinarith
  exact loc_sq_le hS0 (mul_nonneg (sq_nonneg t) hX0) h3

/-- For symmetric `Aⱼ`, the bracket `∑ⱼ Aⱼ Aⱼᴴ` has the same quadratic bound. -/
private theorem loc_bracket' {ι : Type*} [Fintype ι] (A : ι → Matrix (Site l) (Site l) ℂ)
    (t : ℝ) (ht : 0 ≤ t) (hsym : ∀ j a b, A j b a = A j a b)
    (h : ∀ x : Site l → ℂ, ∑ j, ∑ a, ‖(A j *ᵥ x) a‖ ^ 2 ≤ t * ∑ a, ‖x a‖ ^ 2) :
    OpNormLe (∑ j, A j * (A j)ᴴ) t := by
  have e : ∑ j, A j * (A j)ᴴ = ∑ j, ((A j)ᴴ)ᴴ * (A j)ᴴ := by simp only [conjTranspose_conjTranspose]
  rw [e]
  refine loc_bracket _ t ht fun x => ?_
  have hx : ∀ j a, ‖((A j)ᴴ *ᵥ x) a‖ = ‖(A j *ᵥ star x) a‖ := fun j a => by
    have : ((A j)ᴴ *ᵥ x) a = star ((A j *ᵥ star x) a) := by
      simp only [mulVec, dotProduct, conjTranspose_apply, star_sum, star_mul', Pi.star_apply,
        star_star, hsym j]
    rw [this, norm_star]
  simp only [hx]
  have := h (star x)
  simpa only [Pi.star_apply, norm_star] using this

/-- The noise and drift of `X = WP⁻¹` with `W = CσC`, `P = βy_ay_b` from those of `C`, `y`, `β`
of (13.2): `dX(j) = (N(j)σC + CσN(j))/P` and `𝓛X = −X + (𝒜σC + Cσ𝒜 + ∑ⱼN(j)σN(j))/P`. -/
private theorem loc_alg2 {ι : Type*} [Fintype ι] (σ : ℂ →+* ℂ) (hreal : ∀ r : ℝ, σ r = r)
    (C A X P gX : ℂ) (hP : P ≠ 0) (va vb : ℝ) (w w' : ι → ℝ) (N nX : ι → ℂ)
    (hXP : X * P = C * σ C)
    (hn : ∀ j, nX j * P + X * (P * ((w j + w' j : ℝ) : ℂ)) =
      (N j + (((w j + w' j) / 2 : ℝ) : ℂ) * C) * σ C +
        C * σ (N j + (((w j + w' j) / 2 : ℝ) : ℂ) * C))
    (hg : gX * P + X * (P * ((-1 + va + vb + ∑ i, w i * w' i : ℝ) : ℂ)) +
        ∑ j, nX j * (P * ((w j + w' j : ℝ) : ℂ)) =
      (-C + A + (((va + vb) / 2 - (∑ i, (w i - w' i) ^ 2) / 8 : ℝ) : ℂ) * C +
          (∑ i, ((w i + w' i : ℝ) : ℂ) * N i) / 2) * σ C +
        C * σ (-C + A + (((va + vb) / 2 - (∑ i, (w i - w' i) ^ 2) / 8 : ℝ) : ℂ) * C +
          (∑ i, ((w i + w' i : ℝ) : ℂ) * N i) / 2) +
        ∑ j, (N j + (((w j + w' j) / 2 : ℝ) : ℂ) * C) *
          σ (N j + (((w j + w' j) / 2 : ℝ) : ℂ) * C)) :
    (∀ j, nX j = (N j * σ C + C * σ (N j)) / P) ∧
      gX = -X + ((A * σ C + C * σ A) + ∑ j, N j * σ (N j)) / P := by
  have hn' : ∀ j, nX j * P = N j * σ C + C * σ (N j) := fun j => by
    have h := hn j
    simp only [map_add, map_mul, hreal] at h
    push_cast at h
    linear_combination h - ((w j : ℂ) + w' j) * hXP
  refine ⟨fun j => by rw [eq_div_iff hP, hn' j], ?_⟩
  rw [eq_comm, neg_add_eq_sub, sub_eq_iff_eq_add, div_eq_iff hP]
  have F1 : ∑ j, (N j + (((w j + w' j) / 2 : ℝ) : ℂ) * C) *
      σ (N j + (((w j + w' j) / 2 : ℝ) : ℂ) * C) =
      (∑ j, N j * σ (N j)) + (1 / 2) * ((∑ i, ((w i + w' i : ℝ) : ℂ) * N i) * σ C +
        C * ∑ i, ((w i + w' i : ℝ) : ℂ) * σ (N i)) +
        (1 / 4) * (∑ j, (((w j + w' j) ^ 2 : ℝ) : ℂ)) * (C * σ C) := by
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_add, map_mul, hreal]
    push_cast
    ring
  have F2 : (∑ j, (((w j + w' j) ^ 2 : ℝ) : ℂ)) - ((∑ i, (w i - w' i) ^ 2 : ℝ) : ℂ) =
      4 * ((∑ i, w i * w' i : ℝ) : ℂ) := by
    push_cast
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have F3 : σ (∑ i, ((w i + w' i : ℝ) : ℂ) * N i) = ∑ i, ((w i + w' i : ℝ) : ℂ) * σ (N i) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, hreal]
  have F4 : ∑ j, nX j * (P * ((w j + w' j : ℝ) : ℂ)) =
      (∑ i, ((w i + w' i : ℝ) : ℂ) * N i) * σ C + C * ∑ i, ((w i + w' i : ℝ) : ℂ) * σ (N i) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show nX j * (P * ((w j + w' j : ℝ) : ℂ)) = (nX j * P) * ((w j + w' j : ℝ) : ℂ) by ring,
      hn' j]
    ring
  rw [F1, F4] at hg
  have hs : σ ((((va + vb) / 2 - (∑ i, (w i - w' i) ^ 2) / 8 : ℝ) : ℂ)) =
      (((va + vb) / 2 - (∑ i, (w i - w' i) ^ 2) / 8 : ℝ) : ℂ) := hreal _
  simp only [map_add, map_neg, map_mul, map_div₀, hs, F3, map_ofNat] at hg
  rw [show ((((va + vb) / 2 - (∑ i, (w i - w' i) ^ 2) / 8 : ℝ)) : ℂ) =
    ((va + vb : ℝ) : ℂ) / 2 - ((∑ i, (w i - w' i) ^ 2 : ℝ) : ℂ) / 8 by push_cast; ring] at hg
  rw [show (((-1 + va + vb + ∑ i, w i * w' i : ℝ)) : ℂ) =
    -1 + ((va + vb : ℝ) : ℂ) + ((∑ i, w i * w' i : ℝ) : ℂ) by push_cast; ring] at hg
  linear_combination -hg - (1 / 4 : ℂ) * (C * σ C) * F2 +
    (((va + vb : ℝ) : ℂ) + ((∑ i, w i * w' i : ℝ) : ℂ) - 2) * hXP

/-- The noise and drift of `P_ab = βy_ay_b` at a state of `BranchState'`:
`dP(j) = P(w_{ja} + w_{jb})` and `𝓛P = P(−1 + Im v_a + Im v_b + ∑ⱼw_{ja}w_{jb})`. -/
private theorem loc_Pcalc {H0 : Matrix (Site l) (Site l) ℂ} {E γ Y a C₀ 𝔟 : ℝ}
    {ν : (Site l → ℝ) × ℝ → Site l → ℂ} {U : Set ((Site l → ℝ) × ℝ)} {p : (Site l → ℝ) × ℝ}
    (hst : BranchState' H0 E γ Y a C₀ 𝔟 ν U p) (x z : Site l) :
    ContDiffAt ℝ 2 (fun p' => (((baseBranch H0 E γ Y ν p').β : ℝ) : ℂ) *
      (((baseBranch H0 E γ Y ν p').y x : ℝ) : ℂ) * (((baseBranch H0 E γ Y ν p').y z : ℝ) : ℂ)) p ∧
    (∀ j, noiseCoef γ (fun p' => (((baseBranch H0 E γ Y ν p').β : ℝ) : ℂ) *
      (((baseBranch H0 E γ Y ν p').y x : ℝ) : ℂ) * (((baseBranch H0 E γ Y ν p').y z : ℝ) : ℂ)) p j =
      (((baseBranch H0 E γ Y ν p).β : ℝ) : ℂ) * (((baseBranch H0 E γ Y ν p).y x : ℝ) : ℂ) *
        (((baseBranch H0 E γ Y ν p).y z : ℝ) : ℂ) *
        ((((baseBranch H0 E γ Y ν p).u j x).im + ((baseBranch H0 E γ Y ν p).u j z).im : ℝ) : ℂ)) ∧
    gen γ (fun p' => (((baseBranch H0 E γ Y ν p').β : ℝ) : ℂ) *
      (((baseBranch H0 E γ Y ν p').y x : ℝ) : ℂ) * (((baseBranch H0 E γ Y ν p').y z : ℝ) : ℂ)) p =
      (((baseBranch H0 E γ Y ν p).β : ℝ) : ℂ) * (((baseBranch H0 E γ Y ν p).y x : ℝ) : ℂ) *
        (((baseBranch H0 E γ Y ν p).y z : ℝ) : ℂ) *
        ((-1 + ((baseBranch H0 E γ Y ν p).v x).im + ((baseBranch H0 E γ Y ν p).v z).im +
          ∑ i, ((baseBranch H0 E γ Y ν p).u i x).im *
            ((baseBranch H0 E γ Y ν p).u i z).im : ℝ) : ℂ) := by
  have ⟨_, hγ, hY, _, hν, hp, _⟩ := hst
  have S := loc_smooth hγ hY hν hp
  have h1 := gen_prod_rule hγ S.2.2.2 (S.2.2.1 x)
  have h1s : ContDiffAt ℝ 2 (fun p' => (((baseBranch H0 E γ Y ν p').β : ℝ) : ℂ) *
      (((baseBranch H0 E γ Y ν p').y x : ℝ) : ℂ)) p := S.2.2.2.mul (S.2.2.1 x)
  have h2 := gen_prod_rule hγ h1s (S.2.2.1 z)
  have R := fun j => loc_resp hst j x z
  have Rz := fun j => loc_resp hst j z x
  refine ⟨h1s.mul (S.2.2.1 z), fun j => ?_, ?_⟩
  · rw [h2.1 j, h1.1 j, (R j).2.2.1, (R j).1, (Rz j).1]
    push_cast
    ring
  · have hb : ∀ j, noiseCoef γ (fun p' => (((baseBranch H0 E γ Y ν p').β : ℝ) : ℂ)) p j = 0 :=
      fun j => (R j).2.2.1
    have hn1 : ∀ j, noiseCoef γ (fun p' => (((baseBranch H0 E γ Y ν p').β : ℝ) : ℂ) *
        (((baseBranch H0 E γ Y ν p').y x : ℝ) : ℂ)) p j =
        (((baseBranch H0 E γ Y ν p).β : ℝ) : ℂ) * ((((baseBranch H0 E γ Y ν p).y x *
          ((baseBranch H0 E γ Y ν p).u j x).im : ℝ)) : ℂ) := fun j => by
      rw [h1.1 j, hb, (R j).1]
      ring
    have hyz : ∀ j, noiseCoef γ (fun p' => (((baseBranch H0 E γ Y ν p').y z : ℝ) : ℂ)) p j =
        ((((baseBranch H0 E γ Y ν p).y z * ((baseBranch H0 E γ Y ν p).u j z).im : ℝ)) : ℂ) :=
      fun j => (Rz j).1
    rw [h2.2, h1.2, (R x).2.2.2.1, (R x).2.1, (Rz x).2.1]
    simp only [hb, hn1, hyz, zero_mul, Finset.sum_const_zero, add_zero]
    have e : ∑ j, (((baseBranch H0 E γ Y ν p).β : ℝ) : ℂ) * ((((baseBranch H0 E γ Y ν p).y x *
        ((baseBranch H0 E γ Y ν p).u j x).im : ℝ)) : ℂ) * ((((baseBranch H0 E γ Y ν p).y z *
        ((baseBranch H0 E γ Y ν p).u j z).im : ℝ)) : ℂ) =
        (((baseBranch H0 E γ Y ν p).β : ℝ) : ℂ) * (((baseBranch H0 E γ Y ν p).y x : ℝ) : ℂ) *
        (((baseBranch H0 E γ Y ν p).y z : ℝ) : ℂ) * ((∑ i, ((baseBranch H0 E γ Y ν p).u i x).im *
          ((baseBranch H0 E γ Y ν p).u i z).im : ℝ) : ℂ) := by
      push_cast
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    push_cast
    ring

open Filter Topology in
/-- The noise and drift of `X_xz = βG_xzσ(G_xz)` (`σ = id` gives `Q`, `σ = conj` gives `𝒫^♮`) at a
state of `BranchState'`, from `XP = CσC` with `P = βy_xy_z`. -/
private theorem loc_Xcalc {H0 : Matrix (Site l) (Site l) ℂ} {E γ Y a C₀ 𝔟 : ℝ}
    {ν : (Site l → ℝ) × ℝ → Site l → ℂ} {U : Set ((Site l → ℝ) × ℝ)} {p : (Site l → ℝ) × ℝ}
    (hst : BranchState' H0 E γ Y a C₀ 𝔟 ν U p) (σL : ℂ →L[ℝ] ℂ) (σ : ℂ →+* ℂ)
    (hσ : ∀ w, σL w = σ w) (hreal : ∀ r : ℝ, σ r = r) (x z : Site l) :
    (((baseBranch H0 E γ Y ν p).β : ℝ) : ℂ) * (baseBranch H0 E γ Y ν p).G x z *
        σL ((baseBranch H0 E γ Y ν p).G x z) *
      ((((baseBranch H0 E γ Y ν p).β : ℝ) : ℂ) * (((baseBranch H0 E γ Y ν p).y x : ℝ) : ℂ) *
        (((baseBranch H0 E γ Y ν p).y z : ℝ) : ℂ)) =
      (baseBranch H0 E γ Y ν p).C x z * σ ((baseBranch H0 E γ Y ν p).C x z) ∧
    (∀ j, noiseCoef γ (fun p' => (((baseBranch H0 E γ Y ν p').β : ℝ) : ℂ) *
      (baseBranch H0 E γ Y ν p').G x z * σL ((baseBranch H0 E γ Y ν p').G x z)) p j =
      ((baseBranch H0 E γ Y ν p).Nxi j x z * σ ((baseBranch H0 E γ Y ν p).C x z) +
        (baseBranch H0 E γ Y ν p).C x z * σ ((baseBranch H0 E γ Y ν p).Nxi j x z)) /
      ((((baseBranch H0 E γ Y ν p).β : ℝ) : ℂ) * (((baseBranch H0 E γ Y ν p).y x : ℝ) : ℂ) *
        (((baseBranch H0 E γ Y ν p).y z : ℝ) : ℂ))) ∧
    gen γ (fun p' => (((baseBranch H0 E γ Y ν p').β : ℝ) : ℂ) *
      (baseBranch H0 E γ Y ν p').G x z * σL ((baseBranch H0 E γ Y ν p').G x z)) p =
      -((((baseBranch H0 E γ Y ν p).β : ℝ) : ℂ) * (baseBranch H0 E γ Y ν p).G x z *
        σL ((baseBranch H0 E γ Y ν p).G x z)) +
      ((((baseBranch H0 E γ Y ν p).C * (baseBranch H0 E γ Y ν p).Vc *
            (baseBranch H0 E γ Y ν p).C) x z *
          σ ((baseBranch H0 E γ Y ν p).C x z) + (baseBranch H0 E γ Y ν p).C x z *
          σ (((baseBranch H0 E γ Y ν p).C * (baseBranch H0 E γ Y ν p).Vc *
            (baseBranch H0 E γ Y ν p).C) x z)) +
        ∑ j, (baseBranch H0 E γ Y ν p).Nxi j x z * σ ((baseBranch H0 E γ Y ν p).Nxi j x z)) /
      ((((baseBranch H0 E γ Y ν p).β : ℝ) : ℂ) * (((baseBranch H0 E γ Y ν p).y x : ℝ) : ℂ) *
        (((baseBranch H0 E γ Y ν p).y z : ℝ) : ℂ)) := by
  have ⟨hRS, hγ, hY, _, hν, hp, _⟩ := hst
  have S := loc_smooth hγ hY hν hp
  have hXs : ContDiffAt ℝ 2 (fun p' => (((baseBranch H0 E γ Y ν p').β : ℝ) : ℂ) *
      (baseBranch H0 E γ Y ν p').G x z * σL ((baseBranch H0 E γ Y ν p').G x z)) p :=
    (S.2.2.2.mul (S.2.1 x z)).mul (σL.contDiff.contDiffAt.comp p (S.2.1 x z))
  have hP := loc_Pcalc hst x z
  have hid : ∀ p' ∈ U, (((baseBranch H0 E γ Y ν p').β : ℝ) : ℂ) * (baseBranch H0 E γ Y ν p').G x z *
      σL ((baseBranch H0 E γ Y ν p').G x z) * ((((baseBranch H0 E γ Y ν p').β : ℝ) : ℂ) *
        (((baseBranch H0 E γ Y ν p').y x : ℝ) : ℂ) * (((baseBranch H0 E γ Y ν p').y z : ℝ) : ℂ)) =
      (baseBranch H0 E γ Y ν p').C x z * σL ((baseBranch H0 E γ Y ν p').C x z) := fun p' hp' => by
    have hy := (loc_wardU hRS hγ hY hν hp').2.2
    have sx : ((Real.sqrt ((baseBranch H0 E γ Y ν p').y x) : ℝ) : ℂ) *
        ((Real.sqrt ((baseBranch H0 E γ Y ν p').y x) : ℝ) : ℂ) =
        (((baseBranch H0 E γ Y ν p').y x : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy x).le]
    have sz : ((Real.sqrt ((baseBranch H0 E γ Y ν p').y z) : ℝ) : ℂ) *
        ((Real.sqrt ((baseBranch H0 E γ Y ν p').y z) : ℝ) : ℂ) =
        (((baseBranch H0 E γ Y ν p').y z : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy z).le]
    simp only [RespData.C, of_apply, hσ, map_mul, hreal]
    linear_combination (((baseBranch H0 E γ Y ν p').β : ℝ) : ℂ) ^ 2 *
      (baseBranch H0 E γ Y ν p').G x z * σ ((baseBranch H0 E γ Y ν p').G x z) *
      ((((baseBranch H0 E γ Y ν p').y z : ℝ) : ℂ) * (-sx) +
        ((Real.sqrt ((baseBranch H0 E γ Y ν p').y x) : ℝ) : ℂ) *
        ((Real.sqrt ((baseBranch H0 E γ Y ν p').y x) : ℝ) : ℂ) * (-sz))
  have hU : ∀ᶠ p' in 𝓝 p, p' ∈ U := hν.1.mem_nhds hp
  have hev : (fun p' => (((baseBranch H0 E γ Y ν p').β : ℝ) : ℂ) *
      (baseBranch H0 E γ Y ν p').G x z * σL ((baseBranch H0 E γ Y ν p').G x z) *
      ((((baseBranch H0 E γ Y ν p').β : ℝ) : ℂ) * (((baseBranch H0 E γ Y ν p').y x : ℝ) : ℂ) *
        (((baseBranch H0 E γ Y ν p').y z : ℝ) : ℂ))) =ᶠ[𝓝 p]
      fun p' => (baseBranch H0 E γ Y ν p').C x z * σL ((baseBranch H0 E γ Y ν p').C x z) :=
    hU.mono hid
  have PR := gen_prod_rule hγ hXs hP.1
  have PW := loc_prod_clm hγ σL ((S.1) x z)
  have hy0 := (loc_wardU hRS hγ hY hν hp).2.2
  have hβ0 : 0 < (baseBranch H0 E γ Y ν p).β := by
    change 0 < Y ^ 2 * remVar γ p.2
    exact mul_pos (by positivity) (mul_pos hγ (Real.exp_pos _))
  have hP0 : (((baseBranch H0 E γ Y ν p).β : ℝ) : ℂ) * (((baseBranch H0 E γ Y ν p).y x : ℝ) : ℂ) *
      (((baseBranch H0 E γ Y ν p).y z : ℝ) : ℂ) ≠ 0 := by
    have := hy0 x
    have := hy0 z
    simp only [ne_eq, mul_eq_zero, Complex.ofReal_eq_zero, not_or]
    exact ⟨⟨hβ0.ne', (hy0 x).ne'⟩, (hy0 z).ne'⟩
  have hXP := hid p hp
  rw [hσ ((baseBranch H0 E γ Y ν p).C x z)] at hXP
  have hnC : ∀ j, noiseCoef γ (fun p' => (baseBranch H0 E γ Y ν p').C x z) p j = _ :=
    fun j => (loc_resp hst j x z).2.2.2.2.1
  have K := loc_alg2 σ hreal ((baseBranch H0 E γ Y ν p).C x z)
    (((baseBranch H0 E γ Y ν p).C * (baseBranch H0 E γ Y ν p).Vc * (baseBranch H0 E γ Y ν p).C) x z)
    ((((baseBranch H0 E γ Y ν p).β : ℝ) : ℂ) * (baseBranch H0 E γ Y ν p).G x z *
      σL ((baseBranch H0 E γ Y ν p).G x z))
    ((((baseBranch H0 E γ Y ν p).β : ℝ) : ℂ) * (((baseBranch H0 E γ Y ν p).y x : ℝ) : ℂ) *
      (((baseBranch H0 E γ Y ν p).y z : ℝ) : ℂ))
    (gen γ (fun p' => (((baseBranch H0 E γ Y ν p').β : ℝ) : ℂ) *
      (baseBranch H0 E γ Y ν p').G x z * σL ((baseBranch H0 E γ Y ν p').G x z)) p) hP0
    ((baseBranch H0 E γ Y ν p).v x).im ((baseBranch H0 E γ Y ν p).v z).im
    (fun i => ((baseBranch H0 E γ Y ν p).u i x).im) (fun i => ((baseBranch H0 E γ Y ν p).u i z).im)
    (fun i => (baseBranch H0 E γ Y ν p).Nxi i x z)
    (fun j => noiseCoef γ (fun p' => (((baseBranch H0 E γ Y ν p').β : ℝ) : ℂ) *
      (baseBranch H0 E γ Y ν p').G x z * σL ((baseBranch H0 E γ Y ν p').G x z)) p j) hXP
    (fun j => by
      have h := PR.1 j
      rw [loc_nz_congr γ hev j, PW.1 j, hP.2.1 j, hnC j] at h
      rw [hσ, hσ] at h
      rw [← h])
    (by
      have h := PR.2
      rw [loc_gen_congr γ hev, PW.2, hP.2.2, (loc_resp hst x x z).2.2.2.2.2] at h
      simp only [hP.2.1, hnC] at h
      conv_lhs at h => simp only [hσ]
      rw [← h])
  refine ⟨hXP, K.1, ?_⟩
  rw [K.2]

/-- `𝔪c_a = βy_a²`. -/
private theorem loc_mc (d : RespData l) (hm : 0 < d.m) (x : Site l) :
    d.m * d.mass x = d.β * d.y x ^ 2 := by
  simp only [RespData.mass, RespData.h]
  have := hm.ne'
  field_simp

/-- `‖A‖ ≤ t ≤ t'` gives `‖A‖ ≤ t'`. -/
private theorem loc_op_mono {A : Matrix (Site l) (Site l) ℂ} {t t' : ℝ} (hA : OpNormLe A t)
    (ht : 0 ≤ t) (htt : t ≤ t') : OpNormLe A t' := by
  intro x
  refine (hA x).trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  exact pow_le_pow_left₀ ht htt 2

/-- Rows of a sandwich: `∑_b|(CMC)_ab|² ≤ ∑_k|C_ak|²|M_k|²` for diagonal `M`. -/
private theorem loc_row_sand (d : RespData l) (hsym : ∀ x z, d.C z x = d.C x z)
    (hop : OpNormLe d.C 1) (η : Site l → ℂ) (a : Site l) :
    ∑ b, ‖(d.C * diagonal η * d.C) a b‖ ^ 2 ≤ ∑ k, ‖d.C a k‖ ^ 2 * ‖η k‖ ^ 2 := by
  have hCT : d.Cᵀ = d.C := by
    ext x z
    rw [transpose_apply, hsym]
  have h := hop (fun k => d.C a k * η k)
  rw [one_pow, one_mul] at h
  refine le_trans (le_of_eq ?_) (h.trans_eq ?_)
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [loc_mdm]
    simp only [mulVec, dotProduct]
    congr 2
    exact Finset.sum_congr rfl fun k _ => by rw [hsym k b]; ring
  · exact Finset.sum_congr rfl fun k _ => by rw [norm_mul, mul_pow]

/-- The drift error of (13.12) for `X = βGσ(G)`: under `XP = CσC` with `P = βy_ay_b` and the
drift `𝓛X = −X + (𝒜σC + Cσ𝒜 + ∑ⱼN(j)σN(j))/P`, `‖𝓛X + X − X²‖ ≤ 2t + 2√s + s` by the Schur test
with weights `√βy_a`. -/
private theorem loc_driftX (d : RespData l) (σ : ℂ →+* ℂ) (hreal : ∀ r : ℝ, σ r = r)
    (hnorm : ∀ w, ‖σ w‖ = ‖w‖) {s t : ℝ} (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x)
    (hc : ∀ x, 0 < d.mass x) (hsym : ∀ x z, d.C z x = d.C x z) (hop : OpNormLe d.C 1)
    (hrow : ∀ x, ∑ z, ‖d.C x z‖ ^ 2 = d.m * d.mass x) (hdet : IsUnit (1 - d.Qd).det)
    (hu : ∀ x, ∑ i, ‖d.u i x‖ ^ 2 ≤ s) (ht : 0 ≤ t) (hVc : OpNormLe d.Vc t)
    (hVsym : ∀ x z, d.Vc z x = d.Vc x z)
    (X gX : Matrix (Site l) (Site l) ℂ)
    (hXP : ∀ x z, X x z * ((d.β : ℂ) * (d.y x : ℂ) * (d.y z : ℂ)) = d.C x z * σ (d.C x z))
    (hgX : ∀ x z, gX x z = -X x z + (((d.C * d.Vc * d.C) x z * σ (d.C x z) +
      d.C x z * σ ((d.C * d.Vc * d.C) x z)) + ∑ j, d.Nxi j x z * σ (d.Nxi j x z)) /
        ((d.β : ℂ) * (d.y x : ℂ) * (d.y z : ℂ))) :
    OpNormLe (gX - (-X + X * X)) (2 * t + 2 * Real.sqrt s + s) := by
  have hs : 0 ≤ s := (Finset.sum_nonneg fun i _ => sq_nonneg _).trans (hu 0)
  have hP : ∀ x z, ((d.β : ℂ) * (d.y x : ℂ) * (d.y z : ℂ)) = ((d.β * d.y x * d.y z : ℝ) : ℂ) :=
    fun x z => by push_cast; ring
  have hPpos : ∀ x z, 0 < d.β * d.y x * d.y z := fun x z => by
    have := hy x
    have := hy z
    positivity
  have hP0 : ∀ x z, ((d.β : ℂ) * (d.y x : ℂ) * (d.y z : ℂ)) ≠ 0 := fun x z => by
    rw [hP]
    exact Complex.ofReal_ne_zero.2 (hPpos x z).ne'
  set N1 : Site l → Matrix (Site l) (Site l) ℂ := fun j => d.C * diagonal (d.u j) * d.C with hN1
  have hN : ∀ j x z, d.Nxi j x z = d.N0 j x z + N1 j x z := fun j x z => by
    simp only [RespData.Nxi, RespData.N0, Matrix.neg_apply, loc_mdm, hN1]
    rw [neg_add_eq_sub, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [loc_u_eq d hdet]
    ring
  -- `P(X²)_xz = ∑ⱼN⁰(j)σN⁰(j)`
  have hX2 : ∀ x z, (X * X) x z * ((d.β : ℂ) * (d.y x : ℂ) * (d.y z : ℂ)) =
      ∑ j, d.N0 j x z * σ (d.N0 j x z) := fun x z => by
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hX' : ∀ a b, X a b = d.C a b * σ (d.C a b) / ((d.β : ℂ) * (d.y a : ℂ) * (d.y b : ℂ)) :=
      fun a b => by rw [eq_div_iff (hP0 a b), hXP]
    simp only [hX', RespData.N0, Matrix.neg_apply, loc_mdm, RespData.Zdir, mul_ite, ite_mul,
      mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, map_neg, map_mul, hreal]
    have hmc := loc_mc d hm k
    have hsq : ((Real.sqrt (d.m * d.mass k) : ℝ) : ℂ) ^ 2 = ((d.β * d.y k ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (mul_pos hm (hc k)).le, hmc]
    have hk0 : ((Real.sqrt (d.m * d.mass k) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (mul_pos hm (hc k))).ne'
    have := hy k
    have hβ' : (d.β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hβ.ne'
    have hyx : (d.y x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hy x).ne'
    have hyz : (d.y z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hy z).ne'
    have hyk : (d.y k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hy k).ne'
    push_cast at hsq ⊢
    field_simp
    linear_combination (d.C x k * σ (d.C x k) * d.C k z * σ (d.C k z)) * hsq
  set A := d.C * d.Vc * d.C with hA
  have hCT : d.Cᵀ = d.C := by
    ext x z
    rw [transpose_apply, hsym]
  have hVT : d.Vcᵀ = d.Vc := by
    ext x z
    rw [transpose_apply, hVsym]
  have hAs : ∀ x z, A z x = A x z := fun x z => by
    have : Aᵀ = A := by rw [hA, Matrix.transpose_mul, Matrix.transpose_mul, hCT, hVT,
      Matrix.mul_assoc]
    rw [← this, transpose_apply, this]
  have hsand : ∀ (η : Site l → ℂ) x z, (d.C * diagonal η * d.C) z x =
      (d.C * diagonal η * d.C) x z := fun η x z => by
    simp only [loc_mdm]
    exact Finset.sum_congr rfl fun k _ => by rw [hsym z k, hsym k x]; ring
  have hN0s : ∀ j x z, d.N0 j z x = d.N0 j x z := fun j x z => by
    simp only [RespData.N0, Matrix.neg_apply, hsand]
  have hN1s : ∀ j x z, N1 j z x = N1 j x z := fun j x z => hsand _ x z
  -- the entries of the error
  set S : Site l → Site l → ℝ := fun x z => (2 * ‖A x z‖ * ‖d.C x z‖ +
    ∑ j, (2 * ‖d.N0 j x z‖ * ‖N1 j x z‖ + ‖N1 j x z‖ ^ 2)) / (d.β * d.y x * d.y z) with hS
  have hT : ∀ x z, ‖(gX - (-X + X * X)) x z‖ ≤ S x z := fun x z => by
    have hXX : (X * X) x z = (∑ j, d.N0 j x z * σ (d.N0 j x z)) /
        ((d.β : ℂ) * (d.y x : ℂ) * (d.y z : ℂ)) := by rw [eq_div_iff (hP0 x z), hX2]
    have e : (gX - (-X + X * X)) x z = ((A x z * σ (d.C x z) + d.C x z * σ (A x z)) +
        ∑ j, (d.N0 j x z * σ (N1 j x z) + N1 j x z * σ (d.N0 j x z) +
          N1 j x z * σ (N1 j x z))) / ((d.β : ℂ) * (d.y x : ℂ) * (d.y z : ℂ)) := by
      rw [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, hgX, hXX]
      have e2 : (∑ j, d.Nxi j x z * σ (d.Nxi j x z)) - ∑ j, d.N0 j x z * σ (d.N0 j x z) =
          ∑ j, (d.N0 j x z * σ (N1 j x z) + N1 j x z * σ (d.N0 j x z) +
            N1 j x z * σ (N1 j x z)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by rw [hN, map_add]; ring
      rw [← e2]
      field_simp
      ring
    rw [e, norm_div, hP, Complex.norm_real, Real.norm_of_nonneg (hPpos x z).le, hS]
    refine div_le_div_of_nonneg_right ?_ (hPpos x z).le
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_mul, norm_mul, hnorm, hnorm]
      ring
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      have h1 := norm_add_le (d.N0 j x z * σ (N1 j x z) + N1 j x z * σ (d.N0 j x z))
        (N1 j x z * σ (N1 j x z))
      have h2 := norm_add_le (d.N0 j x z * σ (N1 j x z)) (N1 j x z * σ (d.N0 j x z))
      rw [norm_mul, norm_mul, hnorm, hnorm] at h2
      rw [norm_mul, hnorm] at h1
      nlinarith
  have hSs : ∀ x z, S z x = S x z := fun x z => by
    simp only [hS, hAs x z, hsym x z, hN0s, hN1s]
    ring_nf
  -- the row bounds
  have hAr : ∀ x, ∑ z, ‖A x z‖ ^ 2 ≤ t ^ 2 * (d.m * d.mass x) := fun x => by
    have hPT := loc_op_T (loc_op_mul hVc hop)
    rw [mul_one] at hPT
    have h := hPT (fun k => d.C x k)
    rw [hrow x] at h
    refine le_trans (le_of_eq ?_) h
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [hA, Matrix.mul_assoc, mulVec, dotProduct, transpose_apply]
    rw [Matrix.mul_apply]
    simp only [mul_comm]
  have hN0r : ∀ x, ∑ z, ∑ j, ‖d.N0 j x z‖ ^ 2 = d.m * d.mass x := fun x => by
    rw [Finset.sum_comm, ← hrow x]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [loc_N0norm d hm hc, ← Finset.sum_div, ← Finset.mul_sum, hrow j]
    have := (hc j).ne'
    have := hm.ne'
    field_simp
  have hN1r : ∀ x, ∑ z, ∑ j, ‖N1 j x z‖ ^ 2 ≤ s * (d.m * d.mass x) := fun x => by
    rw [Finset.sum_comm]
    calc ∑ j, ∑ z, ‖N1 j x z‖ ^ 2 ≤ ∑ j, ∑ k, ‖d.C x k‖ ^ 2 * ‖d.u j k‖ ^ 2 :=
          Finset.sum_le_sum fun j _ => loc_row_sand d hsym hop (d.u j) x
      _ = ∑ k, ‖d.C x k‖ ^ 2 * ∑ j, ‖d.u j k‖ ^ 2 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
      _ ≤ ∑ k, ‖d.C x k‖ ^ 2 * s := Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (hu k) (sq_nonneg _)
      _ = s * (d.m * d.mass x) := by rw [← Finset.sum_mul, hrow x, mul_comm]
  have hcs : ∀ {ι : Type _} [Fintype ι] (f g : ι → ℝ) (F G : ℝ), 0 ≤ F → 0 ≤ G →
      (∀ i, 0 ≤ f i) → (∀ i, 0 ≤ g i) → ∑ i, f i ^ 2 ≤ F ^ 2 → ∑ i, g i ^ 2 ≤ G ^ 2 →
      ∑ i, f i * g i ≤ F * G := fun f g F G hF hG hf hg h1 h2 => by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
    have h3 : (∑ i, f i * g i) ^ 2 ≤ (F * G) ^ 2 := by
      refine h.trans ?_
      rw [mul_pow]
      exact mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h3
  have hw : ∀ x, 0 < Real.sqrt d.β * d.y x := fun x => mul_pos (Real.sqrt_pos.2 hβ) (hy x)
  have hrowS : ∀ x, ∑ z, S x z * (Real.sqrt d.β * d.y z) ≤
      (2 * t + 2 * Real.sqrt s + s) * (Real.sqrt d.β * d.y x) := fun x => by
    have hmc := loc_mc d hm x
    have hmc0 : 0 ≤ d.m * d.mass x := (mul_pos hm (hc x)).le
    have hsm : Real.sqrt (d.m * d.mass x) ^ 2 = d.m * d.mass x := Real.sq_sqrt hmc0
    have e : ∀ z, S x z * (Real.sqrt d.β * d.y z) = (2 * ‖A x z‖ * ‖d.C x z‖ +
        ∑ j, (2 * ‖d.N0 j x z‖ * ‖N1 j x z‖ + ‖N1 j x z‖ ^ 2)) / (Real.sqrt d.β * d.y x) :=
      fun z => by
        have hDw : d.β * d.y x * d.y z = (Real.sqrt d.β * d.y x) * (Real.sqrt d.β * d.y z) := by
          rw [mul_mul_mul_comm, Real.mul_self_sqrt hβ.le]
          ring
        have h1 := (hw x).ne'
        have h2 := (hw z).ne'
        have h3 := (hy x).ne'
        have h4 := (hy z).ne'
        rw [hS]
        dsimp only
        rw [hDw]
        field_simp
    simp only [e, ← Finset.sum_div]
    rw [div_le_iff₀ (hw x)]
    have h1 : ∑ z, ‖A x z‖ * ‖d.C x z‖ ≤ t * Real.sqrt (d.m * d.mass x) *
        Real.sqrt (d.m * d.mass x) := by
      refine hcs _ _ _ _ (by positivity) (Real.sqrt_nonneg _) (fun _ => norm_nonneg _)
        (fun _ => norm_nonneg _) ?_ ?_
      · rw [mul_pow, hsm]
        exact hAr x
      · rw [hsm, hrow x]
    have h2 : ∑ z, ∑ j, ‖d.N0 j x z‖ * ‖N1 j x z‖ ≤ Real.sqrt (d.m * d.mass x) *
        (Real.sqrt s * Real.sqrt (d.m * d.mass x)) := by
      simp only [← Fintype.sum_prod_type']
      refine hcs _ _ _ _ (Real.sqrt_nonneg _) (by positivity) (fun _ => norm_nonneg _)
        (fun _ => norm_nonneg _) ?_ ?_
      · rw [hsm, ← hN0r x]
        exact le_of_eq (Fintype.sum_prod_type' (fun z j => ‖d.N0 j x z‖ ^ 2))
      · rw [mul_pow, hsm, Real.sq_sqrt hs]
        exact (Fintype.sum_prod_type' (fun z j => ‖N1 j x z‖ ^ 2)).trans_le (hN1r x)
    have h3 := hN1r x
    have e2 : ∑ z, (2 * ‖A x z‖ * ‖d.C x z‖ + ∑ j, (2 * ‖d.N0 j x z‖ * ‖N1 j x z‖ +
        ‖N1 j x z‖ ^ 2)) = 2 * (∑ z, ‖A x z‖ * ‖d.C x z‖) +
        2 * (∑ z, (∑ j, ‖d.N0 j x z‖ * ‖N1 j x z‖)) + ∑ z, ∑ j, ‖N1 j x z‖ ^ 2 := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
      ring_nf
    rw [e2]
    have e3 : (2 * t + 2 * Real.sqrt s + s) * (Real.sqrt d.β * d.y x) *
        (Real.sqrt d.β * d.y x) = (2 * t + 2 * Real.sqrt s + s) * (d.m * d.mass x) := by
      rw [hmc, mul_assoc, show (Real.sqrt d.β * d.y x) * (Real.sqrt d.β * d.y x) =
        d.β * d.y x ^ 2 by rw [mul_mul_mul_comm, Real.mul_self_sqrt hβ.le]; ring]
    rw [e3]
    have : Real.sqrt (d.m * d.mass x) * Real.sqrt (d.m * d.mass x) = d.m * d.mass x := by
      rw [← sq, hsm]
    nlinarith [Real.sqrt_nonneg s]
  refine loc_schur S (fun x => Real.sqrt d.β * d.y x) _ hw hT hrowS fun z => ?_
  refine le_trans (le_of_eq ?_) (hrowS z)
  exact Finset.sum_congr rfl fun x _ => by rw [hSs]

/-- Both brackets of (13.12) for `X = βGσ(G)` with noise `dX(j) = (N(j)σC + CσN(j))/P`:
`‖∑ⱼdX(j)ᴴdX(j)‖, ‖∑ⱼdX(j)dX(j)ᴴ‖ ≤ 8C₀²ε^{2/3}`. -/
private theorem loc_brX (d : RespData l) (σ : ℂ →+* ℂ) (hnorm : ∀ w, ‖σ w‖ = ‖w‖)
    (hinv : ∀ w, σ (σ w) = w) {C₀ : ℝ} (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x)
    (hc : ∀ x, 0 < d.mass x) (hsym : ∀ x z, d.C z x = d.C x z)
    (hrow : ∀ x, ∑ z, ‖d.C x z‖ ^ 2 = d.m * d.mass x) (hS : L2cLe d.mass d.S C₀)
    (hM : ∀ q : Site l → ℂ, ∑ k, ‖(d.C *ᵥ q) k‖ ^ 4 / d.mass k ≤
      2 * d.m * (d.J 0 / d.m) ^ (1 / 3 : ℝ) * (∑ k, ‖q k‖ ^ 2) ^ 2)
    (hJ : ∀ x, ∑ z, ‖d.C x z‖ ^ 4 / d.mass z ≤ d.m ^ 2 * d.mass x ^ 2 * d.J 0)
    (hε : 0 ≤ d.J 0 / d.m) (nX : Site l → Matrix (Site l) (Site l) ℂ)
    (hnX : ∀ j x z, nX j x z = (d.Nxi j x z * σ (d.C x z) + d.C x z * σ (d.Nxi j x z)) /
      ((d.β : ℂ) * (d.y x : ℂ) * (d.y z : ℂ))) :
    OpNormLe (∑ j, (nX j)ᴴ * nX j) (8 * C₀ ^ 2 * (d.J 0 / d.m) ^ (2 / 3 : ℝ)) ∧
      OpNormLe (∑ j, nX j * (nX j)ᴴ) (8 * C₀ ^ 2 * (d.J 0 / d.m) ^ (2 / 3 : ℝ)) := by
  set ε := d.J 0 / d.m with hεd
  have he : 0 ≤ ε ^ (2 / 3 : ℝ) := Real.rpow_nonneg hε _
  have hpos : 0 ≤ 8 * C₀ ^ 2 * ε ^ (2 / 3 : ℝ) := by positivity
  have hPn : ∀ x z, ‖(d.β : ℂ) * (d.y x : ℂ) * (d.y z : ℂ)‖ = d.β * d.y x * d.y z := fun x z => by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hβ.le, Real.norm_of_nonneg (hy x).le, Real.norm_of_nonneg (hy z).le]
  have hPpos : ∀ x z, 0 < d.β * d.y x * d.y z := fun x z => by
    have := hy x
    have := hy z
    positivity
  have hNs : ∀ j x z, d.Nxi j z x = d.Nxi j x z := fun j x z => by
    simp only [RespData.Nxi, Matrix.neg_apply, loc_mdm]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by rw [hsym z k, hsym k x]; ring
  have hq : ∀ x : Site l → ℂ, ∑ j, ∑ a, ‖(nX j *ᵥ x) a‖ ^ 2 ≤
      8 * C₀ ^ 2 * ε ^ (2 / 3 : ℝ) * ∑ a, ‖x a‖ ^ 2 := fun x => by
    have hrowa : ∀ a, ∑ j, ‖(nX j *ᵥ x) a‖ ^ 2 ≤ 8 * C₀ ^ 2 * ε ^ (2 / 3 : ℝ) *
        ∑ b, ‖d.C a b‖ ^ 2 * ‖x b‖ ^ 2 / (d.β * d.y b ^ 2) := fun a => by
      set q1 : Site l → ℂ := fun b => σ (d.C a b) * x b / ((d.β : ℂ) * (d.y a : ℂ) * (d.y b : ℂ))
        with hq1
      set q2 : Site l → ℂ := fun b => σ (d.C a b * x b / ((d.β : ℂ) * (d.y a : ℂ) * (d.y b : ℂ)))
        with hq2
      have e : ∀ j, (nX j *ᵥ x) a = (∑ b, d.Nxi j a b * q1 b) + σ (∑ b, d.Nxi j a b * q2 b) :=
        fun j => by
          simp only [mulVec, dotProduct, hnX, map_sum, map_mul, hinv, hq1, hq2,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun b _ => ?_
          ring
      have hqn : ∀ b, ‖q1 b‖ ^ 2 = ‖d.C a b‖ ^ 2 * ‖x b‖ ^ 2 / (d.β * d.y a * d.y b) ^ 2 ∧
          ‖q2 b‖ ^ 2 = ‖d.C a b‖ ^ 2 * ‖x b‖ ^ 2 / (d.β * d.y a * d.y b) ^ 2 := fun b => by
        constructor
        · rw [hq1]
          dsimp only
          rw [norm_div, norm_mul, hnorm, hPn, div_pow, mul_pow]
        · rw [hq2]
          dsimp only
          rw [hnorm, norm_div, norm_mul, hPn, div_pow, mul_pow]
      have i1 := loc_int d hm hc hS hM hJ hε a q1
      have i2 := loc_int d hm hc hS hM hJ hε a q2
      have hQ : ∑ z, ‖q1 z‖ ^ 2 = ∑ b, ‖d.C a b‖ ^ 2 * ‖x b‖ ^ 2 / (d.β * d.y a * d.y b) ^ 2 :=
        Finset.sum_congr rfl fun b _ => (hqn b).1
      have hQ2 : ∑ z, ‖q2 z‖ ^ 2 = ∑ b, ‖d.C a b‖ ^ 2 * ‖x b‖ ^ 2 / (d.β * d.y a * d.y b) ^ 2 :=
        Finset.sum_congr rfl fun b _ => (hqn b).2
      rw [hQ] at i1
      rw [hQ2] at i2
      have hmc := loc_mc d hm a
      have ef : d.m * d.mass a * ∑ b, ‖d.C a b‖ ^ 2 * ‖x b‖ ^ 2 / (d.β * d.y a * d.y b) ^ 2 =
          ∑ b, ‖d.C a b‖ ^ 2 * ‖x b‖ ^ 2 / (d.β * d.y b ^ 2) := by
        rw [hmc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        have := (hy a).ne'
        have := (hy b).ne'
        have := hβ.ne'
        field_simp
      calc ∑ j, ‖(nX j *ᵥ x) a‖ ^ 2 ≤ ∑ j, (2 * ‖∑ b, d.Nxi j a b * q1 b‖ ^ 2 +
            2 * ‖∑ b, d.Nxi j a b * q2 b‖ ^ 2) := Finset.sum_le_sum fun j _ => by
              rw [e j]
              refine (loc_sq_add _ _).trans_eq ?_
              rw [hnorm]
        _ = 2 * (∑ j, ‖∑ b, d.Nxi j a b * q1 b‖ ^ 2) + 2 * ∑ j, ‖∑ b, d.Nxi j a b * q2 b‖ ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        _ ≤ 2 * (2 * C₀ ^ 2 * d.m * d.mass a * ε ^ (2 / 3 : ℝ) * ∑ b, ‖d.C a b‖ ^ 2 *
              ‖x b‖ ^ 2 / (d.β * d.y a * d.y b) ^ 2) + 2 * (2 * C₀ ^ 2 * d.m * d.mass a *
              ε ^ (2 / 3 : ℝ) * ∑ b, ‖d.C a b‖ ^ 2 * ‖x b‖ ^ 2 / (d.β * d.y a * d.y b) ^ 2) := by
            linarith
        _ = 8 * C₀ ^ 2 * ε ^ (2 / 3 : ℝ) *
              (d.m * d.mass a * ∑ b, ‖d.C a b‖ ^ 2 * ‖x b‖ ^ 2 / (d.β * d.y a * d.y b) ^ 2) := by
            ring
        _ = _ := by rw [ef]
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun a _ => hrowa a).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    have hcol : ∑ a, ‖d.C a b‖ ^ 2 = d.β * d.y b ^ 2 := by
      rw [← loc_mc d hm b, ← hrow b]
      exact Finset.sum_congr rfl fun a _ => by rw [hsym]
    have e : ∑ a, ‖d.C a b‖ ^ 2 * ‖x b‖ ^ 2 / (d.β * d.y b ^ 2) =
        (∑ a, ‖d.C a b‖ ^ 2) * ‖x b‖ ^ 2 / (d.β * d.y b ^ 2) := by
      rw [Finset.sum_mul, Finset.sum_div]
    rw [e, hcol]
    have := (hy b).ne'
    have := hβ.ne'
    field_simp
  refine ⟨loc_bracket nX _ hpos hq, loc_bracket' nX _ hpos (fun j a b => ?_) hq⟩
  rw [hnX, hnX, hNs, hsym]
  ring

/-- `𝒱 = diagonal v + B` is symmetric when `C` is. -/
private theorem loc_Vsym (d : RespData l) (hsym : ∀ x z, d.C z x = d.C x z) (x z : Site l) :
    d.Vc z x = d.Vc x z := by
  simp only [RespData.Vc, Matrix.add_apply, diagonal_apply, RespData.B, Matrix.sum_apply,
    Matrix.sub_apply, diagonal_mul, mul_diagonal]
  congr 1
  · by_cases h : z = x
    · rw [h]
    · simp only [h, Ne.symm h, ite_false]
  · exact Finset.sum_congr rfl fun j _ => by rw [hsym z x]; ring

/-- (13.12) [cl:analytic] for a real symmetric base (the base form of `cl_analytic`). -/
theorem cl_analytic' (C₀ a : ℝ) (hC₀ : 1 ≤ C₀) (ha : 0 < a) : ∃ C : ℝ, 0 < C ∧
    ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ Y 𝔟 : ℝ)
      (ν : (Site l → ℝ) × ℝ → Site l → ℂ)
      (U : Set ((Site l → ℝ) × ℝ)) (p : (Site l → ℝ) × ℝ), BranchState' H0 E γ Y a C₀ 𝔟 ν U p →
    let d := baseBranch H0 E γ Y ν p
    let ε := d.J 0 / d.m
    ∀ X : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ,
      (X = (fun p' => analyticQ (baseBranch H0 E γ Y ν p').G (baseBranch H0 E γ Y ν p').β) ∨
        X = fun p' => pNat (baseBranch H0 E γ Y ν p')) →
      OpNormLe (genM γ X p - (-X p + X p * X p)) (C * (supNorm d.v + Real.sqrt ε + ε)) ∧
      OpNormLe (∑ j, (noiseM γ X p j)ᴴ * noiseM γ X p j) (C * (ε ^ (2 / 3 : ℝ) + ε)) ∧
      OpNormLe (∑ j, noiseM γ X p j * (noiseM γ X p j)ᴴ) (C * (ε ^ (2 / 3 : ℝ) + ε)) := by
  obtain ⟨CW, hCW, hF⟩ := loc_facts C₀ a hC₀ ha
  refine ⟨4 + 5 * CW + 2 * Real.sqrt CW + 8 * C₀ ^ 2, by positivity, ?_⟩
  intro l _ H0 E γ Y 𝔟 ν U p hst d ε X hX
  obtain ⟨hm, hc, hsym, hop, -, hrow, hdet, hS, hu, hB, hM, hJ, hε⟩ := hF l H0 E γ Y 𝔟 ν U p hst
  have ⟨hRS, hγ, hY, _, hν, hp, _⟩ := hst
  have hy := (loc_wardU hRS hγ hY hν hp).2.2
  have hβ : 0 < d.β := by
    change 0 < Y ^ 2 * remVar γ p.2
    exact mul_pos (by positivity) (mul_pos hγ (Real.exp_pos _))
  set K := 4 + 5 * CW + 2 * Real.sqrt CW + 8 * C₀ ^ 2 with hK
  have hsv : 0 ≤ supNorm d.v := Real.iSup_nonneg fun x => norm_nonneg _
  have hsq : 0 ≤ CW * Real.sqrt ε := mul_nonneg hCW.le (Real.sqrt_nonneg _)
  have hVc : OpNormLe d.Vc (2 * (supNorm d.v + CW * Real.sqrt ε)) :=
    loc_op_add hsv hsq (loc_op_diag d.v) hB
  have he : 0 ≤ ε ^ (2 / 3 : ℝ) := Real.rpow_nonneg hε _
  have key : ∀ (σL : ℂ →L[ℝ] ℂ) (σ : ℂ →+* ℂ), (∀ w, σL w = σ w) → (∀ r : ℝ, σ r = r) →
      (∀ w, ‖σ w‖ = ‖w‖) → (∀ w, σ (σ w) = w) →
      X = (fun p' => of fun x z => (((baseBranch H0 E γ Y ν p').β : ℝ) : ℂ) *
        (baseBranch H0 E γ Y ν p').G x z * σL ((baseBranch H0 E γ Y ν p').G x z)) →
      OpNormLe (genM γ X p - (-X p + X p * X p)) (K * (supNorm d.v + Real.sqrt ε + ε)) ∧
      OpNormLe (∑ j, (noiseM γ X p j)ᴴ * noiseM γ X p j) (K * (ε ^ (2 / 3 : ℝ) + ε)) ∧
      OpNormLe (∑ j, noiseM γ X p j * (noiseM γ X p j)ᴴ) (K * (ε ^ (2 / 3 : ℝ) + ε)) := by
    intro σL σ hσ hreal hnorm hinv hXe
    subst hXe
    have Xc := fun x z => loc_Xcalc hst σL σ hσ hreal x z
    have hD := loc_driftX d σ hreal hnorm hm hβ hy hc hsym hop hrow hdet hu (by positivity) hVc
      (loc_Vsym d hsym) _ _ (fun x z => (Xc x z).1) (fun x z => (Xc x z).2.2)
    have hBr := loc_brX d σ hnorm hinv hm hβ hy hc hsym hrow hS hM hJ hε _
      (fun j x z => (Xc x z).2.1 j)
    have hs : 0 ≤ CW * ε := mul_nonneg hCW.le hε
    have hsqs : Real.sqrt (CW * ε) = Real.sqrt CW * Real.sqrt ε := Real.sqrt_mul hCW.le ε
    refine ⟨loc_op_mono hD (by positivity) ?_, loc_op_mono hBr.1 (by positivity) ?_,
      loc_op_mono hBr.2 (by positivity) ?_⟩
    · rw [hsqs, hK]
      have a1 := Real.sqrt_nonneg CW
      have a2 := Real.sqrt_nonneg ε
      have a3 : 0 ≤ CW * supNorm d.v := mul_nonneg hCW.le hsv
      have a4 : 0 ≤ Real.sqrt CW * supNorm d.v := mul_nonneg a1 hsv
      have a5 : 0 ≤ C₀ ^ 2 * supNorm d.v := by positivity
      have a6 : 0 ≤ CW * Real.sqrt ε := mul_nonneg hCW.le a2
      have a7 : 0 ≤ Real.sqrt CW * ε := mul_nonneg a1 hε
      have a8 : 0 ≤ C₀ ^ 2 * Real.sqrt ε := by positivity
      have a9 : 0 ≤ C₀ ^ 2 * ε := by positivity
      have a10 : 0 ≤ Real.sqrt CW * Real.sqrt ε := mul_nonneg a1 a2
      nlinarith
    · rw [hK]
      have : 0 ≤ C₀ ^ 2 * ε := by positivity
      nlinarith [mul_nonneg hCW.le he, mul_nonneg (Real.sqrt_nonneg CW) he,
        mul_nonneg hCW.le hε, mul_nonneg (Real.sqrt_nonneg CW) hε]
    · rw [hK]
      have : 0 ≤ C₀ ^ 2 * ε := by positivity
      nlinarith [mul_nonneg hCW.le he, mul_nonneg (Real.sqrt_nonneg CW) he,
        mul_nonneg hCW.le hε, mul_nonneg (Real.sqrt_nonneg CW) hε]
  rcases hX with hX | hX
  · refine key (ContinuousLinearMap.id ℝ ℂ) (RingHom.id ℂ) (fun w => rfl) (fun r => rfl)
      (fun w => rfl) (fun w => rfl) ?_
    rw [hX]
    funext p'
    ext x z
    simp only [analyticQ, of_apply, ContinuousLinearMap.id_apply]
    ring
  · refine key (Complex.conjCLE : ℂ →L[ℝ] ℂ) (starRingEnd ℂ) (fun w => rfl)
      (fun r => Complex.conj_ofReal r) (fun w => Complex.norm_conj w)
      (fun w => Complex.conj_conj w) ?_
    rw [hX]
    funext p'
    ext x z
    simp only [pNat, of_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply]
    rw [mul_assoc, Complex.mul_conj']
    push_cast
    ring

end Anderson2D.Stage
