module

public import Anderson2D.Stage.Defs

/-!
# Interpolation on weighted finite sequence spaces

Log-convexity of the counting-vector norms in the exponent, moving weights, interpolation of
operator bounds, a positive-operator bound and two-sided interpolation in the Hilbert norm.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder

noncomputable section

namespace Anderson2D.Stage

section Interp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The counting-vector norm `‖x‖_{p,c} = (Σ c^{1−p/2}|x|^p)^{1/p}` on a finite set. -/
def pcNorm (p : ℝ) (c : ι → ℝ) (x : ι → ℂ) : ℝ := (∑ a, c a ^ (1 - p / 2) * ‖x a‖ ^ p) ^ (1 / p)

/-- `‖x‖_{∞,c} = max_a |x_a|/√c_a`. -/
def infcNorm (c : ι → ℝ) (x : ι → ℂ) : ℝ := ⨆ a, ‖x a‖ / Real.sqrt (c a)

/-- The diagonal `W^θ` of a positive weight. -/
def wPow (w : ι → ℝ) (θ : ℝ) : Matrix ι ι ℂ := diagonal fun a => ((w a ^ θ : ℝ) : ℂ)

/-- `‖M‖_{2→2} ≤ t` for a rectangular matrix. -/
def HOpLe {κ : Type*} [Fintype κ] (M : Matrix ι κ ℂ) (t : ℝ) : Prop :=
  ∀ x : κ → ℂ, ∑ a, ‖(M *ᵥ x) a‖ ^ 2 ≤ t ^ 2 * ∑ b, ‖x b‖ ^ 2

/-! ### Real powers and Hölder's inequality -/

omit [Fintype ι] [DecidableEq ι] in
/-- `c^{1−p/2}u^p = c·(u/√c)^p` for `c > 0`, `u ≥ 0`. -/
private lemma term_eq {c u : ℝ} (hc : 0 < c) (hu : 0 ≤ u) (p : ℝ) :
    c ^ (1 - p / 2) * u ^ p = c * (u / Real.sqrt c) ^ p := by
  have h2 : (1 / 2 : ℝ) * p = p / 2 := by ring
  rw [Real.div_rpow hu (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul hc.le, h2,
    Real.rpow_sub hc, Real.rpow_one]
  have := Real.rpow_pos_of_pos hc (p / 2)
  field_simp

omit [DecidableEq ι] in
/-- `‖x‖_{p,c} = (Σ c t^p)^{1/p}` with `t = |x|/√c`. -/
private lemma pcNorm_eq_t (p : ℝ) {c : ι → ℝ} (hc : ∀ a, 0 < c a) (x : ι → ℂ) :
    pcNorm p c x = (∑ a, c a * (‖x a‖ / Real.sqrt (c a)) ^ p) ^ (1 / p) := by
  unfold pcNorm
  congr 1
  exact Finset.sum_congr rfl fun a _ => term_eq (hc a) (norm_nonneg _) p

omit [DecidableEq ι] in
private lemma pcNorm_nonneg (p : ℝ) {c : ι → ℝ} (hc : ∀ a, 0 < c a) (x : ι → ℂ) :
    0 ≤ pcNorm p c x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun a _ =>
    mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)) _

omit [DecidableEq ι] in
/-- Hölder's inequality in the form `Σ f^α g^{1−α} ≤ (Σ f)^α (Σ g)^{1−α}`, `0 ≤ α ≤ 1`. -/
private lemma holder_geom (f g : ι → ℝ) (hf : ∀ a, 0 ≤ f a) (hg : ∀ a, 0 ≤ g a) {α : ℝ}
    (hα : 0 ≤ α ∧ α ≤ 1) :
    ∑ a, f a ^ α * g a ^ (1 - α) ≤ (∑ a, f a) ^ α * (∑ a, g a) ^ (1 - α) := by
  rcases hα.1.eq_or_lt with h0 | h0
  · subst h0
    simp
  rcases hα.2.eq_or_lt with h1 | h1
  · subst h1
    simp
  have hpq : (1 / α).HolderConjugate (1 / (1 - α)) :=
    ⟨by simp, by positivity, one_div_pos.2 (by linarith)⟩
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hpq
    (f := fun a => f a ^ α) (g := fun a => g a ^ (1 - α))
    (fun a _ => Real.rpow_nonneg (hf a) _) (fun a _ => Real.rpow_nonneg (hg a) _)
  have ef : ∀ a, (f a ^ α) ^ (1 / α) = f a := fun a => by
    rw [← Real.rpow_mul (hf a), mul_one_div_cancel h0.ne', Real.rpow_one]
  have eg : ∀ a, (g a ^ (1 - α)) ^ (1 / (1 - α)) = g a := fun a => by
    rw [← Real.rpow_mul (hg a), mul_one_div_cancel (by linarith), Real.rpow_one]
  simp only [ef, eg, one_div_one_div] at h
  exact h

/-- `(A^α B^β)^r = (A^r)^α (B^r)^β` for `A, B ≥ 0`. -/
private lemma rpow_combine {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (α β r : ℝ) :
    (A ^ α * B ^ β) ^ r = (A ^ r) ^ α * (B ^ r) ^ β := by
  rw [Real.mul_rpow (Real.rpow_nonneg hA _) (Real.rpow_nonneg hB _), ← Real.rpow_mul hA,
    ← Real.rpow_mul hA, ← Real.rpow_mul hB, ← Real.rpow_mul hB, mul_comm α r, mul_comm β r]

/-- `(M₀P)^{1−θ}(M₁P)^θ = M₀^{1−θ}M₁^θ P` for `M₀, M₁, P ≥ 0`. -/
private lemma rpow_split {M₀ M₁ P θ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hP : 0 ≤ P) :
    (M₀ * P) ^ (1 - θ) * (M₁ * P) ^ θ = M₀ ^ (1 - θ) * M₁ ^ θ * P := by
  rw [Real.mul_rpow hM₀ hP, Real.mul_rpow hM₁ hP]
  have : P ^ (1 - θ) * P ^ θ = P := by
    rw [← Real.rpow_add' hP (by simp), sub_add_cancel, Real.rpow_one]
  calc M₀ ^ (1 - θ) * P ^ (1 - θ) * (M₁ ^ θ * P ^ θ)
      = M₀ ^ (1 - θ) * M₁ ^ θ * (P ^ (1 - θ) * P ^ θ) := by ring
    _ = _ := by rw [this]

/-- P-a (i) at `q₁ = ∞`: `‖x‖_{q,c} ≤ ‖x‖_{q₀,c}^{q₀/q}‖x‖_{∞,c}^{1−q₀/q}`. -/
theorem pcNorm_interp_inf (c : ι → ℝ) (hc : ∀ a, 0 < c a) (q₀ q : ℝ) (h₀ : 1 ≤ q₀)
    (h₀q : q₀ ≤ q) (x : ι → ℂ) :
    pcNorm q c x ≤ pcNorm q₀ c x ^ (q₀ / q) * infcNorm c x ^ (1 - q₀ / q) := by
  have hq₀ : 0 < q₀ := by linarith
  have hqp : 0 < q := by linarith
  set t : ι → ℝ := fun a => ‖x a‖ / Real.sqrt (c a) with ht_def
  have ht : ∀ a, 0 ≤ t a := fun a => div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  set T := infcNorm c x with hT_def
  have hT0 : 0 ≤ T := Real.iSup_nonneg ht
  have htT : ∀ a, t a ≤ T := fun a => le_ciSup (Set.finite_range t).bddAbove a
  rw [pcNorm_eq_t q hc, pcNorm_eq_t q₀ hc]
  have hS : ∀ r : ℝ, 0 ≤ ∑ a, c a * t a ^ r := fun r =>
    Finset.sum_nonneg fun a _ => mul_nonneg (hc a).le (Real.rpow_nonneg (ht a) _)
  have hmain : ∑ a, c a * t a ^ q ≤ (∑ a, c a * t a ^ q₀) * T ^ (q - q₀) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => ?_
    have e : t a ^ q = t a ^ q₀ * t a ^ (q - q₀) := by
      rw [← Real.rpow_add' (ht a) (by rw [add_sub_cancel]; exact hqp.ne'), add_sub_cancel]
    rw [e, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (ht a) (htT a) (by linarith))
      (mul_nonneg (hc a).le (Real.rpow_nonneg (ht a) _))
  calc (∑ a, c a * t a ^ q) ^ (1 / q)
      ≤ ((∑ a, c a * t a ^ q₀) * T ^ (q - q₀)) ^ (1 / q) :=
        Real.rpow_le_rpow (hS q) hmain (by positivity)
    _ = ((∑ a, c a * t a ^ q₀) ^ (1 / q₀)) ^ (q₀ / q) * T ^ (1 - q₀ / q) := by
        rw [Real.mul_rpow (hS _) (Real.rpow_nonneg hT0 _), ← Real.rpow_mul (hS _),
          ← Real.rpow_mul hT0]
        congr 2
        · field_simp
        · field_simp

/-- P-a (ii): moving weights, `‖W^θx‖_{q,c} ≤ ‖x‖_{q,c}^{1−θ}‖Wx‖_{q,c}^θ`. -/
theorem pcNorm_weight (c w : ι → ℝ) (hc : ∀ a, 0 < c a) (hw : ∀ a, 0 < w a) (q θ : ℝ)
    (hq : 1 ≤ q) (hθ : 0 ≤ θ ∧ θ ≤ 1) (x : ι → ℂ) :
    pcNorm q c (wPow w θ *ᵥ x) ≤ pcNorm q c x ^ (1 - θ) * pcNorm q c (wPow w 1 *ᵥ x) ^ θ := by
  have hqp : 0 < q := by linarith
  have hn : ∀ s a, ‖(wPow w s *ᵥ x) a‖ = w a ^ s * ‖x a‖ := fun s a => by
    rw [wPow, mulVec_diagonal, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos (hw a) s)]
  unfold pcNorm
  simp only [hn, Real.rpow_one]
  set F : ι → ℝ := fun a => c a ^ (1 - q / 2) * ‖x a‖ ^ q with hF
  set G : ι → ℝ := fun a => c a ^ (1 - q / 2) * (w a * ‖x a‖) ^ q with hG
  have hF0 : ∀ a, 0 ≤ F a := fun a =>
    mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hG0 : ∀ a, 0 ≤ G a := fun a => mul_nonneg (Real.rpow_nonneg (hc a).le _)
    (Real.rpow_nonneg (mul_nonneg (hw a).le (norm_nonneg _)) _)
  have hpt : ∀ a, c a ^ (1 - q / 2) * (w a ^ θ * ‖x a‖) ^ q =
      F a ^ (1 - θ) * G a ^ (1 - (1 - θ)) := fun a => by
    have hca := (hc a).le
    have hwa := (hw a).le
    have hx := norm_nonneg (x a)
    simp only [hF, hG, sub_sub_cancel]
    rw [Real.mul_rpow (Real.rpow_nonneg hca _) (Real.rpow_nonneg hx _),
      Real.mul_rpow (Real.rpow_nonneg hca _) (Real.rpow_nonneg (mul_nonneg hwa hx) _),
      Real.mul_rpow (Real.rpow_nonneg hwa _) hx, Real.mul_rpow hwa hx,
      Real.mul_rpow (Real.rpow_nonneg hwa _) (Real.rpow_nonneg hx _),
      ← Real.rpow_mul hca, ← Real.rpow_mul hca, ← Real.rpow_mul hx, ← Real.rpow_mul hx,
      ← Real.rpow_mul hwa, ← Real.rpow_mul hwa]
    have e1 : c a ^ ((1 - q / 2) * (1 - θ)) * c a ^ ((1 - q / 2) * θ) = c a ^ (1 - q / 2) := by
      rw [← Real.rpow_add (hc a)]; ring_nf
    have e2 : ‖x a‖ ^ (q * (1 - θ)) * ‖x a‖ ^ (q * θ) = ‖x a‖ ^ q := by
      rw [← Real.rpow_add' hx (by ring_nf; exact hqp.ne')]; ring_nf
    calc c a ^ (1 - q / 2) * (w a ^ (θ * q) * ‖x a‖ ^ q)
        = (c a ^ ((1 - q / 2) * (1 - θ)) * c a ^ ((1 - q / 2) * θ)) *
            (‖x a‖ ^ (q * (1 - θ)) * ‖x a‖ ^ (q * θ)) * w a ^ (q * θ) := by
          rw [e1, e2, mul_comm θ q]; ring
      _ = _ := by ring
  rw [Finset.sum_congr rfl fun a _ => hpt a]
  have hmain := holder_geom F G hF0 hG0 (α := 1 - θ) ⟨by linarith, by linarith⟩
  have hSF : 0 ≤ ∑ a, F a := Finset.sum_nonneg fun a _ => hF0 a
  have hSG : 0 ≤ ∑ a, G a := Finset.sum_nonneg fun a _ => hG0 a
  calc (∑ a, F a ^ (1 - θ) * G a ^ (1 - (1 - θ))) ^ (1 / q)
      ≤ ((∑ a, F a) ^ (1 - θ) * (∑ a, G a) ^ (1 - (1 - θ))) ^ (1 / q) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun a _ => mul_nonneg
          (Real.rpow_nonneg (hF0 a) _) (Real.rpow_nonneg (hG0 a) _)) hmain (by positivity)
    _ = _ := by rw [rpow_combine hSF hSG, sub_sub_cancel]

/-! ### Positive matrices -/

omit [DecidableEq ι] in
/-- `Σ|y|² = Re ⟨y, y⟩`. -/
private lemma sum_sq_eq_re (y : ι → ℂ) : ∑ a, ‖y a‖ ^ 2 = (star y ⬝ᵥ y).re := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

omit [DecidableEq ι] in
/-- `Re ⟨u, v⟩ ≤ Σ|u||v|`. -/
private lemma re_dot_le (u v : ι → ℂ) : (star u ⬝ᵥ v).re ≤ ∑ a, ‖u a‖ * ‖v a‖ :=
  calc (star u ⬝ᵥ v).re ≤ ‖star u ⬝ᵥ v‖ := Complex.re_le_norm _
    _ ≤ ∑ a, ‖star (u a) * v a‖ := norm_sum_le _ _
    _ = _ := by simp

omit [DecidableEq ι] in
/-- `⟨Bf, Bg⟩ = ⟨f, BᴴBg⟩`. -/
private lemma pair_eq {κ : Type*} [Fintype κ] (B : Matrix κ ι ℂ) (f g : ι → ℂ) :
    star (B *ᵥ f) ⬝ᵥ (B *ᵥ g) = star f ⬝ᵥ (Bᴴ *ᵥ (B *ᵥ g)) := by
  rw [star_mulVec, ← dotProduct_mulVec]

omit [DecidableEq ι] in
/-- Hölder's inequality for the unweighted pairing of `‖·‖_{p,c}` and `‖·‖_{q,c}`,
`1/p + 1/q = 1`. -/
private lemma pc_holder {p q : ℝ} (hpq : p.HolderConjugate q) {c : ι → ℝ} (hc : ∀ a, 0 < c a)
    (u v : ι → ℂ) : ∑ a, ‖u a‖ * ‖v a‖ ≤ pcNorm p c u * pcNorm q c v := by
  have hp := hpq.pos
  have hq := hpq.symm.pos
  have hpq' : 1 / p + 1 / q = 1 := by simpa using hpq.one_div_add_one_div
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hpq
    (f := fun a => c a ^ (1 / p - 1 / 2) * ‖u a‖) (g := fun a => c a ^ (1 / q - 1 / 2) * ‖v a‖)
    (fun a _ => mul_nonneg (Real.rpow_nonneg (hc a).le _) (norm_nonneg _))
    (fun a _ => mul_nonneg (Real.rpow_nonneg (hc a).le _) (norm_nonneg _))
  have e : ∀ a, (c a ^ (1 / p - 1 / 2) * ‖u a‖) * (c a ^ (1 / q - 1 / 2) * ‖v a‖) =
      ‖u a‖ * ‖v a‖ := fun a => by
    have : c a ^ (1 / p - 1 / 2) * c a ^ (1 / q - 1 / 2) = 1 := by
      rw [← Real.rpow_add (hc a)]
      have : 1 / p - 1 / 2 + (1 / q - 1 / 2) = 0 := by linarith
      rw [this, Real.rpow_zero]
    calc _ = (c a ^ (1 / p - 1 / 2) * c a ^ (1 / q - 1 / 2)) * (‖u a‖ * ‖v a‖) := by ring
      _ = _ := by rw [this, one_mul]
  have ep : ∀ (r : ℝ) (y : ι → ℂ) (a : ι), 0 < r →
      (c a ^ (1 / r - 1 / 2) * ‖y a‖) ^ r = c a ^ (1 - r / 2) * ‖y a‖ ^ r := fun r y a hr => by
    rw [Real.mul_rpow (Real.rpow_nonneg (hc a).le _) (norm_nonneg _), ← Real.rpow_mul (hc a).le]
    congr 2
    field_simp
  simp only [e, ep p u _ hp, ep q v _ hq] at h
  exact h

omit [DecidableEq ι] in
/-- A positive semidefinite matrix factors as `BᴴB`. -/
private lemma psd_factor {N : Matrix ι ι ℂ} (hN : N.PosSemidef) :
    ∃ B : Matrix ι ι ℂ, N = Bᴴ * B := by
  classical
  set U : Matrix ι ι ℂ := (hN.1.eigenvectorUnitary : Matrix ι ι ℂ) with hU
  set D : Matrix ι ι ℂ := diagonal fun i => ((Real.sqrt (hN.1.eigenvalues i) : ℝ) : ℂ) with hD
  refine ⟨D * star U, ?_⟩
  have hDh : Dᴴ = D := by
    rw [hD, diagonal_conjTranspose]
    congr 1
    funext i
    simp
  have hDD : D * D = diagonal (RCLike.ofReal ∘ hN.1.eigenvalues) := by
    rw [hD, diagonal_mul_diagonal]
    congr 1
    funext i
    simp only [Function.comp_apply]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hN.eigenvalues_nonneg i)]
    rfl
  rw [conjTranspose_mul, star_eq_conjTranspose, conjTranspose_conjTranspose, hDh]
  conv_lhs => rw [hN.1.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply, ← hDD, ← hU, star_eq_conjTranspose]
  simp only [Matrix.mul_assoc]

/-- P-d: for `N ⪰ 0`, `‖N‖_{4/3,c→4,c} ≤ (‖N‖·max_x N_xx/c_x)^{1/2}`. -/
theorem pcOp_pos (c : ι → ℝ) (hc : ∀ a, 0 < c a) (N : Matrix ι ι ℂ) (hN : N.PosSemidef)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hNa : HOpLe N a) (hNb : ∀ x, (N x x).re ≤ b * c x)
    (x : ι → ℂ) :
    pcNorm 4 c (N *ᵥ x) ≤ Real.sqrt (a * b) * pcNorm (4 / 3) c x := by
  obtain ⟨B, hNB⟩ := psd_factor hN
  have hs0 : ∀ y : ι → ℂ, 0 ≤ ∑ i, ‖y i‖ ^ 2 := fun y => Finset.sum_nonneg fun i _ => by positivity
  -- `‖Bf‖² ≤ a‖f‖²`
  have hB1 : ∀ f : ι → ℂ, ∑ i, ‖(B *ᵥ f) i‖ ^ 2 ≤ a * ∑ i, ‖f i‖ ^ 2 := fun f => by
    have e : ∑ i, ‖(B *ᵥ f) i‖ ^ 2 = (star f ⬝ᵥ (N *ᵥ f)).re := by
      rw [sum_sq_eq_re, pair_eq, mulVec_mulVec, ← hNB]
    have hX0 : 0 ≤ ∑ i, ‖f i‖ * ‖(N *ᵥ f) i‖ :=
      Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hX : ∑ i, ‖f i‖ * ‖(N *ᵥ f) i‖ ≤ a * ∑ i, ‖f i‖ ^ 2 := by
      refine (pow_le_pow_iff_left₀ hX0 (mul_nonneg ha (hs0 f)) two_ne_zero).1 ?_
      calc (∑ i, ‖f i‖ * ‖(N *ᵥ f) i‖) ^ 2
          ≤ (∑ i, ‖f i‖ ^ 2) * ∑ i, ‖(N *ᵥ f) i‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        _ ≤ (∑ i, ‖f i‖ ^ 2) * (a ^ 2 * ∑ i, ‖f i‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hNa f) (hs0 f)
        _ = _ := by ring
    rw [e]
    exact (re_dot_le _ _).trans hX
  -- `‖Bᴴy‖² ≤ a‖y‖²`
  have hB2 : ∀ y : ι → ℂ, ∑ i, ‖(Bᴴ *ᵥ y) i‖ ^ 2 ≤ a * ∑ i, ‖y i‖ ^ 2 := fun y => by
    set z := Bᴴ *ᵥ y with hz
    have e : ∑ i, ‖z i‖ ^ 2 = (star y ⬝ᵥ (B *ᵥ z)).re := by
      rw [sum_sq_eq_re, hz, pair_eq, conjTranspose_conjTranspose]
    have hX0 : 0 ≤ ∑ i, ‖y i‖ * ‖(B *ᵥ z) i‖ :=
      Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have h1 : ∑ i, ‖z i‖ ^ 2 ≤ ∑ i, ‖y i‖ * ‖(B *ᵥ z) i‖ := e ▸ re_dot_le _ _
    have h2 : (∑ i, ‖y i‖ * ‖(B *ᵥ z) i‖) ^ 2 ≤
        (∑ i, ‖y i‖ ^ 2) * (a * ∑ i, ‖z i‖ ^ 2) :=
      (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
        (mul_le_mul_of_nonneg_left (hB1 z) (hs0 y))
    have h3 : (∑ i, ‖z i‖ ^ 2) ^ 2 ≤ (a * ∑ i, ‖y i‖ ^ 2) * ∑ i, ‖z i‖ ^ 2 := by
      calc (∑ i, ‖z i‖ ^ 2) ^ 2 ≤ (∑ i, ‖y i‖ * ‖(B *ᵥ z) i‖) ^ 2 :=
            pow_le_pow_left₀ (hs0 z) h1 2
        _ ≤ _ := h2.trans_eq (by ring)
    rcases (hs0 z).eq_or_lt with h0 | h0
    · rw [← h0]
      exact mul_nonneg ha (hs0 y)
    · nlinarith
  -- entries of `Bᴴy`
  have hdiag : ∀ i, (N i i).re = ∑ k, ‖B k i‖ ^ 2 := fun i => by
    rw [sum_sq_eq_re (fun k => B k i), hNB]
    rfl
  have hent : ∀ (y : ι → ℂ) (i : ι), ‖(Bᴴ *ᵥ y) i‖ ≤
      Real.sqrt (c i) * Real.sqrt (b * ∑ k, ‖y k‖ ^ 2) := fun y i => by
    have h1 : ‖(Bᴴ *ᵥ y) i‖ ≤ ∑ k, ‖B k i‖ * ‖y k‖ := by
      calc ‖(Bᴴ *ᵥ y) i‖ = ‖∑ k, star (B k i) * y k‖ := by
            simp [mulVec, dotProduct, conjTranspose_apply]
        _ ≤ ∑ k, ‖star (B k i) * y k‖ := norm_sum_le _ _
        _ = _ := by simp
    have h2 : (∑ k, ‖B k i‖ * ‖y k‖) ^ 2 ≤ (c i * b) * ∑ k, ‖y k‖ ^ 2 := by
      refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (hs0 y)
      rw [← hdiag, mul_comm]
      exact hNb i
    rw [← Real.sqrt_mul (hc i).le, ← mul_assoc]
    refine h1.trans ?_
    exact Real.le_sqrt_of_sq_le h2
  have hinf : ∀ y : ι → ℂ, infcNorm c (Bᴴ *ᵥ y) ≤ Real.sqrt (b * ∑ k, ‖y k‖ ^ 2) := fun y =>
    Real.iSup_le (fun i => by
      rw [div_le_iff₀ (Real.sqrt_pos.2 (hc i)), mul_comm]
      exact hent y i) (Real.sqrt_nonneg _)
  have h2norm : ∀ y : ι → ℂ, pcNorm 2 c y = Real.sqrt (∑ k, ‖y k‖ ^ 2) := fun y => by
    unfold pcNorm
    rw [Real.sqrt_eq_rpow]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    norm_num
  -- `‖Bᴴy‖_{4,c} ≤ (ab)^{1/4}‖y‖₂`
  set r := Real.sqrt (Real.sqrt (a * b)) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hB4 : ∀ y : ι → ℂ, pcNorm 4 c (Bᴴ *ᵥ y) ≤ r * Real.sqrt (∑ k, ‖y k‖ ^ 2) := fun y => by
    have h := pcNorm_interp_inf c hc 2 4 (by norm_num) (by norm_num) (Bᴴ *ᵥ y)
    have e1 : (2 : ℝ) / 4 = 1 / 2 := by norm_num
    have e2 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [e1, e2, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, h2norm] at h
    refine h.trans ?_
    set S := ∑ k, ‖y k‖ ^ 2
    have hS := hs0 y
    calc Real.sqrt (Real.sqrt (∑ k, ‖(Bᴴ *ᵥ y) k‖ ^ 2)) * Real.sqrt (infcNorm c (Bᴴ *ᵥ y))
        ≤ Real.sqrt (Real.sqrt (a * S)) * Real.sqrt (Real.sqrt (b * S)) := by
          gcongr
          · exact hB2 y
          · exact hinf y
      _ = r * Real.sqrt S := by
          rw [← Real.sqrt_mul (Real.sqrt_nonneg _), ← Real.sqrt_mul (by positivity),
            hr, ← Real.sqrt_mul (Real.sqrt_nonneg _)]
          congr 1
          rw [show a * S * (b * S) = a * b * (S * S) by ring,
            Real.sqrt_mul (mul_nonneg ha hb), Real.sqrt_mul_self hS]
  -- dual bound `‖Bx‖₂ ≤ (ab)^{1/4}‖x‖_{4/3,c}`
  have hP := pcNorm_nonneg (4 / 3) hc x
  have hdual : Real.sqrt (∑ k, ‖(B *ᵥ x) k‖ ^ 2) ≤ pcNorm (4 / 3) c x * r := by
    set S := ∑ k, ‖(B *ᵥ x) k‖ ^ 2 with hS
    have hS0 : 0 ≤ S := hs0 _
    have h1 : S ≤ ∑ k, ‖x k‖ * ‖(Bᴴ *ᵥ (B *ᵥ x)) k‖ := by
      rw [hS, sum_sq_eq_re, pair_eq]
      exact re_dot_le _ _
    have hhc : (4 / 3 : ℝ).HolderConjugate 4 := ⟨by norm_num, by norm_num, by norm_num⟩
    have h2 := (pc_holder hhc hc x (Bᴴ *ᵥ (B *ᵥ x))).trans
      (mul_le_mul_of_nonneg_left (hB4 (B *ᵥ x)) hP)
    have h3 : Real.sqrt S * Real.sqrt S ≤ (pcNorm (4 / 3) c x * r) * Real.sqrt S := by
      rw [Real.mul_self_sqrt hS0]
      linarith
    rcases (Real.sqrt_nonneg S).eq_or_lt with h0 | h0
    · rw [← h0]
      exact mul_nonneg hP hr0
    · exact le_of_mul_le_mul_right h3 h0
  have hNx : N *ᵥ x = Bᴴ *ᵥ (B *ᵥ x) := by rw [mulVec_mulVec, ← hNB]
  have hrr : r * r = Real.sqrt (a * b) := Real.mul_self_sqrt (Real.sqrt_nonneg _)
  calc pcNorm 4 c (N *ᵥ x) ≤ r * Real.sqrt (∑ k, ‖(B *ᵥ x) k‖ ^ 2) := hNx ▸ hB4 (B *ᵥ x)
    _ ≤ r * (pcNorm (4 / 3) c x * r) := mul_le_mul_of_nonneg_left hdual hr0
    _ = _ := by rw [← hrr]; ring

/-! ### Three lines for diagonalized families -/

omit [Fintype ι] [DecidableEq ι] in
/-- Coordinates of `Mv` are bounded by `Σ_j |M_{aj}| B_j` when `|v_j| ≤ B_j`. -/
private lemma norm_mulVec_le {n : Type*} [Fintype n] (M : Matrix ι n ℂ) {v : n → ℂ}
    {B : n → ℝ} (hv : ∀ j, ‖v j‖ ≤ B j) (a : ι) : ‖(M *ᵥ v) a‖ ≤ ∑ j, ‖M a j‖ * B j :=
  calc ‖(M *ᵥ v) a‖ = ‖∑ j, M a j * v j‖ := rfl
    _ ≤ ∑ j, ‖M a j * v j‖ := norm_sum_le _ _
    _ ≤ _ := Finset.sum_le_sum fun j _ => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hv j) (norm_nonneg _)

omit [Fintype ι] [DecidableEq ι] in
private lemma differentiable_mulVec {n : Type*} [Fintype n] (M : Matrix ι n ℂ)
    {v : ℂ → n → ℂ} (hv : Differentiable ℂ v) : Differentiable ℂ fun z => M *ᵥ v z := by
  refine differentiable_pi.2 fun a => ?_
  simp only [mulVec, dotProduct]
  exact Differentiable.fun_sum fun j _ => (differentiable_pi.1 hv j).const_mul _

omit [Fintype ι] [DecidableEq ι] in
/-- `(U diag(e) V) v = U (e ⊙ Vv)`. -/
private lemma diag_mulVec {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (U : Matrix ι n ℂ) (e : n → ℂ) (V : Matrix n m ℂ) (v : m → ℂ) :
    (U * diagonal e * V) *ᵥ v = U *ᵥ fun i => e i * (V *ᵥ v) i := by
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  congr 1
  funext i
  rw [mulVec_diagonal]

omit [Fintype ι] [DecidableEq ι] in
private lemma differentiable_diag {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (U : Matrix ι n ℂ) (L : n → ℝ) (V : Matrix n m ℂ) {v : ℂ → m → ℂ}
    (hv : Differentiable ℂ v) :
    Differentiable ℂ fun z => (U * diagonal (fun i => Complex.exp (z * L i)) * V) *ᵥ v z := by
  simp only [diag_mulVec]
  refine differentiable_mulVec U (differentiable_pi.2 fun i => ?_)
  exact ((differentiable_id.mul_const _).cexp).mul
    (differentiable_pi.1 (differentiable_mulVec V hv) i)

omit [Fintype ι] [DecidableEq ι] in
private lemma norm_exp_le {z : ℂ} (hz : |z.re| ≤ 1) (l : ℝ) :
    ‖Complex.exp (z * l)‖ ≤ Real.exp |l| := by
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.2 ?_
  have : (z * (l : ℂ)).re = z.re * l := by simp
  rw [this]
  calc z.re * l ≤ |z.re * l| := le_abs_self _
    _ = |z.re| * |l| := abs_mul _ _
    _ ≤ 1 * |l| := mul_le_mul_of_nonneg_right hz (abs_nonneg _)
    _ = |l| := one_mul _

omit [Fintype ι] [DecidableEq ι] in
private lemma norm_diag_mulVec_le {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (U : Matrix ι n ℂ) (L : n → ℝ) (V : Matrix n m ℂ) {z : ℂ} (hz : |z.re| ≤ 1) {v : m → ℂ}
    {B : m → ℝ} (hv : ∀ j, ‖v j‖ ≤ B j) (a : ι) :
    ‖((U * diagonal (fun i => Complex.exp (z * L i)) * V) *ᵥ v) a‖ ≤
      ∑ i, ‖U a i‖ * (Real.exp |L i| * ∑ j, ‖V i j‖ * B j) := by
  rw [diag_mulVec]
  refine norm_mulVec_le U (fun i => ?_) a
  rw [norm_mul]
  have hB : 0 ≤ ∑ j, ‖V i j‖ * B j :=
    (norm_nonneg _).trans (norm_mulVec_le V hv i)
  exact mul_le_mul (norm_exp_le hz (L i)) (norm_mulVec_le V hv i) (norm_nonneg _)
    (Real.exp_pos _).le

/-- Hadamard's three lines for `z ↦ k ⊙ (U₁e^{zL₁}V₁) T (U₂e^{zL₂}V₂) x` in the `ℓ^r` norm,
`r ≥ 1`, on the strip `0 ≤ Re z ≤ 1`. -/
private lemma three_lines_vec {κ : Type*} [Fintype κ] [DecidableEq κ] (r : ℝ) (hr : 1 ≤ r)
    (k : ι → ℂ) (U₁ V₁ : Matrix ι ι ℂ) (L₁ : ι → ℝ) (T : Matrix ι κ ℂ) (U₂ V₂ : Matrix κ κ ℂ)
    (L₂ : κ → ℝ) (x : κ → ℂ) (Y : ℂ → ι → ℂ)
    (hY : ∀ z, Y z = (U₁ * diagonal (fun i => Complex.exp (z * L₁ i)) * V₁) *ᵥ
      (T *ᵥ ((U₂ * diagonal (fun j => Complex.exp (z * L₂ j)) * V₂) *ᵥ x)))
    {θ α β : ℝ} (hθ : 0 ≤ θ ∧ θ ≤ 1)
    (h₀ : ∀ z : ℂ, z.re = 0 → (∑ a, ‖k a * Y z a‖ ^ r) ^ (1 / r) ≤ α)
    (h₁ : ∀ z : ℂ, z.re = 1 → (∑ a, ‖k a * Y z a‖ ^ r) ^ (1 / r) ≤ β) :
    (∑ a, ‖k a * Y θ a‖ ^ r) ^ (1 / r) ≤ α ^ (1 - θ) * β ^ θ := by
  have hr0 : 0 ≤ r := by linarith
  have : Fact (1 ≤ ENNReal.ofReal r) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr⟩
  set f : ℂ → PiLp (ENNReal.ofReal r) (fun _ : ι => ℂ) :=
    fun z => WithLp.toLp _ (fun a => k a * Y z a) with hf
  have hnorm : ∀ z, ‖f z‖ = (∑ a, ‖k a * Y z a‖ ^ r) ^ (1 / r) := fun z => by
    have hp : 0 < (ENNReal.ofReal r).toReal := by
      rw [ENNReal.toReal_ofReal hr0]; linarith
    rw [PiLp.norm_eq_sum hp, ENNReal.toReal_ofReal hr0]
  have hYd : Differentiable ℂ Y := by
    have e : Y = fun z => (U₁ * diagonal (fun i => Complex.exp (z * L₁ i)) * V₁) *ᵥ
        (T *ᵥ ((U₂ * diagonal (fun j => Complex.exp (z * L₂ j)) * V₂) *ᵥ x)) := funext hY
    rw [e]
    exact differentiable_diag U₁ L₁ V₁ (differentiable_mulVec T
      (differentiable_diag U₂ L₂ V₂ (differentiable_const x)))
  have hd : Differentiable ℂ f := by
    have hg : Differentiable ℂ fun z => fun a => k a * Y z a :=
      differentiable_pi.2 fun a => (differentiable_pi.1 hYd a).const_mul (k a)
    exact (PiLp.continuousLinearEquiv (ENNReal.ofReal r) ℂ
      (fun _ : ι => ℂ)).symm.differentiable.comp hg
  -- a bound on the closed strip
  set B₂ : κ → ℝ := fun j => ∑ i, ‖U₂ j i‖ * (Real.exp |L₂ i| * ∑ l, ‖V₂ i l‖ * ‖x l‖)
  set B₃ : ι → ℝ := fun l => ∑ j, ‖T l j‖ * B₂ j
  set B₄ : ι → ℝ := fun a => ∑ i, ‖U₁ a i‖ * (Real.exp |L₁ i| * ∑ l, ‖V₁ i l‖ * B₃ l)
  have hbd : ∀ z : ℂ, |z.re| ≤ 1 → ∀ a, ‖Y z a‖ ≤ B₄ a := fun z hz a => by
    rw [hY]
    refine norm_diag_mulVec_le U₁ L₁ V₁ hz (fun l => ?_) a
    refine norm_mulVec_le T (fun j => ?_) l
    exact norm_diag_mulVec_le U₂ L₂ V₂ hz (fun l => le_rfl) j
  have hB : BddAbove ((norm ∘ f) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
    refine ⟨(∑ a, (‖k a‖ * B₄ a) ^ r) ^ (1 / r), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hz' : 0 ≤ z.re ∧ z.re ≤ 1 := hz
    have hza : |z.re| ≤ 1 := abs_le.2 ⟨by linarith, hz'.2⟩
    simp only [Function.comp_apply, hnorm]
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun a _ => Real.rpow_nonneg (norm_nonneg _) _)
      (Finset.sum_le_sum fun a _ => ?_) (by positivity)
    rw [norm_mul]
    exact Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_left (hbd z hza a) (norm_nonneg _)) hr0
  have h := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip' (f := f)
    (z := (θ : ℂ)) (a := α) (b := β) zero_lt_one
    (by simp only [Complex.HadamardThreeLines.verticalClosedStrip, Set.mem_preimage, Set.mem_Icc,
      Complex.ofReal_re]; exact hθ) hd.diffContOnCl hB
    (fun z hz => (hnorm z).symm ▸ h₀ z hz) (fun z hz => (hnorm z).symm ▸ h₁ z hz)
  simp only [Complex.ofReal_re, sub_zero, div_one] at h
  rw [← hnorm]
  exact h

/-! ### Two-sided diagonal conjugation -/

omit [DecidableEq ι] in
/-- `‖x‖_{q,c} = ‖(c^{1/q−1/2}x_a)_a‖_{ℓ^q}`. -/
private lemma pcNorm_eq_lp {q : ℝ} (hq : 0 < q) {c : ι → ℝ} (hc : ∀ a, 0 < c a) (y : ι → ℂ) :
    (∑ a, ‖((c a ^ (1 / q - 1 / 2) : ℝ) : ℂ) * y a‖ ^ q) ^ (1 / q) = pcNorm q c y := by
  unfold pcNorm
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos (hc a) _),
    Real.mul_rpow (Real.rpow_nonneg (hc a).le _) (norm_nonneg _), ← Real.rpow_mul (hc a).le]
  congr 2
  field_simp

omit [DecidableEq ι] in
/-- `pcNorm` depends only on the moduli of the coordinates. -/
private lemma pcNorm_congr {p : ℝ} {c : ι → ℝ} {y y' : ι → ℂ} (h : ∀ a, ‖y a‖ = ‖y' a‖) :
    pcNorm p c y = pcNorm p c y' := by
  unfold pcNorm
  simp only [h]

/-- The conjugated family `e^{zL}Te^{−zL}x`, `L = log w`, rewritten around a real point `s`. -/
private lemma conj_family {w : ι → ℝ} (hw : ∀ a, 0 < w a) (T : Matrix ι ι ℂ) (x : ι → ℂ)
    (z : ℂ) (s : ℝ) (a : ι) :
    ((1 * diagonal (fun i => Complex.exp (z * (Real.log (w i) : ℝ))) * 1) *ᵥ
      (T *ᵥ ((1 * diagonal (fun j => Complex.exp (z * (-Real.log (w j) : ℝ))) * 1) *ᵥ x))) a =
    Complex.exp ((z - s) * Real.log (w a)) *
      ((wPow w s * T * wPow w (-s)) *ᵥ
        fun b => Complex.exp (-((z - s) * Real.log (w b))) * x b) a := by
  have hpow : ∀ (i : ι) (t : ℝ), ((w i ^ t : ℝ) : ℂ) = Complex.exp (t * Real.log (w i)) :=
    fun i t => by
      rw [Real.rpow_def_of_pos (hw i), Complex.ofReal_exp]
      push_cast
      ring_nf
  have hd : ∀ e v : ι → ℂ, diagonal e *ᵥ v = fun i => e i * v i :=
    fun e v => funext fun i => mulVec_diagonal e v i
  simp only [Matrix.one_mul, Matrix.mul_one, hd]
  simp only [wPow, mulVec, dotProduct, diagonal_mul, mul_diagonal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hpow, hpow]
  have e1 : Complex.exp (z * (Real.log (w a) : ℝ)) =
      Complex.exp ((z - s) * Real.log (w a)) * Complex.exp (s * Real.log (w a)) := by
    rw [← Complex.exp_add]; ring_nf
  have e2 : Complex.exp (z * ((-Real.log (w b) : ℝ) : ℂ)) =
      Complex.exp ((-s : ℝ) * Real.log (w b)) *
        Complex.exp (-((z - s) * Real.log (w b))) := by
    rw [← Complex.exp_add]; push_cast; ring_nf
  rw [e1, e2]
  ring

/-- P-c: two-sided diagonal conjugation at fixed exponents `1 < p, q < ∞`:
`‖W^θTW^{−θ}‖_{p→q} ≤ M₀^{1−θ}M₁^θ`. -/
theorem pcOp_conj (c w : ι → ℝ) (hc : ∀ a, 0 < c a) (hw : ∀ a, 0 < w a) (T : Matrix ι ι ℂ)
    (p q θ M₀ M₁ : ℝ) (hp : 1 < p) (hq : 1 < q) (hθ : 0 ≤ θ ∧ θ ≤ 1) (hM₀ : 0 ≤ M₀)
    (hM₁ : 0 ≤ M₁) (hT₀ : ∀ x, pcNorm q c (T *ᵥ x) ≤ M₀ * pcNorm p c x)
    (hT₁ : ∀ x, pcNorm q c ((wPow w 1 * T * wPow w (-1)) *ᵥ x) ≤ M₁ * pcNorm p c x)
    (x : ι → ℂ) :
    pcNorm q c ((wPow w θ * T * wPow w (-θ)) *ᵥ x) ≤ M₀ ^ (1 - θ) * M₁ ^ θ * pcNorm p c x := by
  have hq0 : 0 < q := by linarith
  set L : ι → ℝ := fun i => Real.log (w i) with hL
  set k : ι → ℂ := fun a => ((c a ^ (1 / q - 1 / 2) : ℝ) : ℂ) with hk
  set Y : ℂ → ι → ℂ := fun z =>
    (1 * diagonal (fun i => Complex.exp (z * L i)) * 1) *ᵥ
      (T *ᵥ ((1 * diagonal (fun j => Complex.exp (z * (fun j => -L j) j)) * 1) *ᵥ x)) with hYdef
  have hNY : ∀ z, (∑ a, ‖k a * Y z a‖ ^ q) ^ (1 / q) = pcNorm q c (Y z) := fun z =>
    pcNorm_eq_lp hq0 hc (Y z)
  -- `Y` around the real point `s`
  have hYs : ∀ (z : ℂ) (s : ℝ), z.re = s → pcNorm q c (Y z) =
      pcNorm q c ((wPow w s * T * wPow w (-s)) *ᵥ
        fun b => Complex.exp (-((z - s) * Real.log (w b))) * x b) := fun z s hzs => by
    refine pcNorm_congr fun a => ?_
    have := conj_family hw T x z s a
    simp only [hYdef, hL]
    rw [this, norm_mul]
    have h1 : ‖Complex.exp ((z - s) * Real.log (w a))‖ = 1 := by
      rw [Complex.norm_exp]
      simp [hzs]
    rw [h1, one_mul]
  have hxs : ∀ (z : ℂ) (s : ℝ), z.re = s →
      pcNorm p c (fun b => Complex.exp (-((z - s) * Real.log (w b))) * x b) = pcNorm p c x :=
    fun z s hzs => pcNorm_congr fun b => by
      rw [norm_mul, Complex.norm_exp]
      simp [hzs]
  have hP := pcNorm_nonneg p hc x
  have h := three_lines_vec q hq.le k 1 1 L T 1 1 (fun j => -L j) x Y (fun z => rfl) hθ
    (α := M₀ * pcNorm p c x) (β := M₁ * pcNorm p c x)
    (fun z hz => by
      rw [hNY, hYs z 0 (by simpa using hz)]
      simp only [Complex.ofReal_zero, sub_zero, wPow, Real.rpow_zero, neg_zero,
        Complex.ofReal_one, diagonal_one, Matrix.one_mul, Matrix.mul_one]
      calc _ ≤ M₀ * pcNorm p c _ := hT₀ _
        _ = _ := by
          congr 1
          have := hxs z 0 (by simpa using hz)
          simpa using this)
    (fun z hz => by
      rw [hNY, hYs z 1 hz]
      calc _ ≤ M₁ * pcNorm p c _ := hT₁ _
        _ = _ := by rw [hxs z 1 hz])
  rw [hNY, hYs θ θ (by simp)] at h
  simp only [sub_self, zero_mul, neg_zero, Complex.exp_zero, one_mul] at h
  rw [← rpow_split hM₀ hM₁ hP]
  exact h

/-! ### Two-sided positive factors -/

omit [Fintype ι] [DecidableEq ι] in
private lemma map_ofReal_mul {n m : Type*} [Fintype n] (M : Matrix ι n ℝ) (N : Matrix n m ℝ) :
    (M * N).map Complex.ofReal = M.map Complex.ofReal * N.map Complex.ofReal :=
  Matrix.map_mul (f := Complex.ofRealHom)

omit [Fintype ι] [DecidableEq ι] in
private lemma map_ofReal_conjTranspose (M : Matrix ι ι ℝ) :
    (M.map Complex.ofReal)ᴴ = (star M).map Complex.ofReal := by
  ext i j
  simp [conjTranspose_apply, star_eq_conjTranspose]

/-- The complexified eigenbasis of a real symmetric matrix is unitary. -/
private lemma eigen_unitary {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    ((hA.eigenvectorUnitary : Matrix ι ι ℝ).map Complex.ofReal)ᴴ *
        (hA.eigenvectorUnitary : Matrix ι ι ℝ).map Complex.ofReal = 1 ∧
      (hA.eigenvectorUnitary : Matrix ι ι ℝ).map Complex.ofReal *
        ((hA.eigenvectorUnitary : Matrix ι ι ℝ).map Complex.ofReal)ᴴ = 1 := by
  have h1 := Matrix.mem_unitaryGroup_iff'.1 hA.eigenvectorUnitary.property
  have h2 := Matrix.mem_unitaryGroup_iff.1 hA.eigenvectorUnitary.property
  rw [map_ofReal_conjTranspose, ← map_ofReal_mul, ← map_ofReal_mul, h1, h2]
  exact ⟨Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one,
    Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one⟩

/-- The spectral form of `f(A)` for a real symmetric `A`, complexified. -/
private lemma cfc_map {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (hA.cfc f).map Complex.ofReal =
      (hA.eigenvectorUnitary : Matrix ι ι ℝ).map Complex.ofReal *
        diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ)) *
        ((hA.eigenvectorUnitary : Matrix ι ι ℝ).map Complex.ofReal)ᴴ := by
  rw [IsHermitian.cfc, Unitary.conjStarAlgAut_apply, map_ofReal_mul, map_ofReal_mul,
    diagonal_map Complex.ofReal_zero, map_ofReal_conjTranspose]
  simp [RCLike.ofReal_real_eq_id]

private lemma diag_family_mul {U : Matrix ι ι ℂ} (hU : Uᴴ * U = 1) (L : ι → ℝ) (z w : ℂ) :
    U * diagonal (fun i => Complex.exp (z * L i)) * Uᴴ *
        (U * diagonal (fun i => Complex.exp (w * L i)) * Uᴴ) =
      U * diagonal (fun i => Complex.exp ((z + w) * L i)) * Uᴴ := by
  calc U * diagonal (fun i => Complex.exp (z * L i)) * Uᴴ *
        (U * diagonal (fun i => Complex.exp (w * L i)) * Uᴴ)
      = U * diagonal (fun i => Complex.exp (z * L i)) * (Uᴴ * U) *
          diagonal (fun i => Complex.exp (w * L i)) * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * (diagonal (fun i => Complex.exp (z * L i)) *
          diagonal (fun i => Complex.exp (w * L i))) * Uᴴ := by
        rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by
        have e : (fun i => Complex.exp (z * L i) * Complex.exp (w * L i)) =
            fun i => Complex.exp ((z + w) * L i) := funext fun i => by
          rw [← Complex.exp_add]; ring_nf
        rw [diagonal_mul_diagonal, e]

/-- On `Re z = 0` the family `Ue^{zL}Uᴴ` is an isometry of `ℓ²`. -/
private lemma diag_family_isom {U : Matrix ι ι ℂ} (hU1 : Uᴴ * U = 1) (hU : U * Uᴴ = 1)
    (L : ι → ℝ) {z : ℂ}
    (hz : z.re = 0) (v : ι → ℂ) :
    ∑ a, ‖((U * diagonal (fun i => Complex.exp (z * L i)) * Uᴴ) *ᵥ v) a‖ ^ 2 =
      ∑ a, ‖v a‖ ^ 2 := by
  have hD : (diagonal fun i => Complex.exp (z * L i))ᴴ * diagonal (fun i => Complex.exp (z * L i))
      = 1 := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    simp only [Pi.star_apply]
    rw [Complex.star_def, Complex.conj_mul', Complex.norm_exp]
    simp [hz]
  have hG : (U * diagonal (fun i => Complex.exp (z * L i)) * Uᴴ)ᴴ *
      (U * diagonal (fun i => Complex.exp (z * L i)) * Uᴴ) = 1 := by
    calc (U * diagonal (fun i => Complex.exp (z * L i)) * Uᴴ)ᴴ *
          (U * diagonal (fun i => Complex.exp (z * L i)) * Uᴴ)
        = U * (diagonal fun i => Complex.exp (z * L i))ᴴ * (Uᴴ * U) *
            diagonal (fun i => Complex.exp (z * L i)) * Uᴴ := by
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = U * ((diagonal fun i => Complex.exp (z * L i))ᴴ *
            diagonal (fun i => Complex.exp (z * L i))) * Uᴴ := by
          rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hD, Matrix.mul_one, hU]
  rw [sum_sq_eq_re, sum_sq_eq_re, pair_eq, mulVec_mulVec, hG, one_mulVec]

omit [DecidableEq ι] in
private lemma l2_eq (y : ι → ℂ) :
    (∑ a, ‖(fun _ : ι => (1 : ℂ)) a * y a‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) =
      Real.sqrt (∑ a, ‖y a‖ ^ 2) := by
  simp [Real.sqrt_eq_rpow]

omit [DecidableEq ι] in
private lemma sqrt_bound {κ : Type*} [Fintype κ] {M : Matrix ι κ ℂ} {t : ℝ} (ht : 0 ≤ t)
    (hM : HOpLe M t) (v : κ → ℂ) :
    Real.sqrt (∑ a, ‖(M *ᵥ v) a‖ ^ 2) ≤ t * Real.sqrt (∑ b, ‖v b‖ ^ 2) := by
  rw [← Real.sqrt_sq ht, ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt (hM v)

/-- P-e: for positive definite `A, B`, `‖A^θXB^θ‖ ≤ ‖X‖^{1−θ}‖AXB‖^θ` (Hilbert norm). -/
theorem hOp_twoSided {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix ι ι ℝ)
    (B : Matrix κ κ ℝ) (hA : A.PosDef) (hB : B.PosDef) (X : Matrix ι κ ℂ) (θ M₀ M₁ : ℝ)
    (hθ : 0 ≤ θ ∧ θ ≤ 1) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (h₀ : HOpLe X M₀)
    (h₁ : HOpLe (A.map Complex.ofReal * X * B.map Complex.ofReal) M₁) :
    HOpLe ((cfc (fun t : ℝ => t ^ θ) A).map Complex.ofReal * X *
      (cfc (fun t : ℝ => t ^ θ) B).map Complex.ofReal) (M₀ ^ (1 - θ) * M₁ ^ θ) := by
  intro f
  obtain ⟨UA, hUA⟩ : ∃ U, U = (hA.1.eigenvectorUnitary : Matrix ι ι ℝ).map Complex.ofReal :=
    ⟨_, rfl⟩
  obtain ⟨UB, hUB⟩ : ∃ U, U = (hB.1.eigenvectorUnitary : Matrix κ κ ℝ).map Complex.ofReal :=
    ⟨_, rfl⟩
  have hA1 : UAᴴ * UA = 1 := hUA ▸ (eigen_unitary hA.1).1
  have hA2 : UA * UAᴴ = 1 := hUA ▸ (eigen_unitary hA.1).2
  have hB1 : UBᴴ * UB = 1 := hUB ▸ (eigen_unitary hB.1).1
  have hB2 : UB * UBᴴ = 1 := hUB ▸ (eigen_unitary hB.1).2
  set LA : ι → ℝ := fun i => Real.log (hA.1.eigenvalues i) with hLA
  set LB : κ → ℝ := fun i => Real.log (hB.1.eigenvalues i) with hLB
  obtain ⟨GA, hGA⟩ : ∃ G : ℂ → Matrix ι ι ℂ,
      G = fun z => UA * diagonal (fun i => Complex.exp (z * LA i)) * UAᴴ := ⟨_, rfl⟩
  obtain ⟨GB, hGB⟩ : ∃ G : ℂ → Matrix κ κ ℂ,
      G = fun z => UB * diagonal (fun i => Complex.exp (z * LB i)) * UBᴴ := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℂ → ι → ℂ, Y = fun z => GA z *ᵥ (X *ᵥ (GB z *ᵥ f)) := ⟨_, rfl⟩
  set S := ∑ b, ‖f b‖ ^ 2 with hS
  have hpowA : ∀ s : ℝ, GA s = UA * diagonal (fun i => ((hA.1.eigenvalues i ^ s : ℝ) : ℂ)) * UAᴴ :=
    fun s => by
      have e : (fun i => Complex.exp ((s : ℂ) * (LA i : ℂ))) =
          fun i => ((hA.1.eigenvalues i ^ s : ℝ) : ℂ) := funext fun i => by
        rw [Real.rpow_def_of_pos (hA.eigenvalues_pos i), Complex.ofReal_exp, hLA]
        push_cast
        ring_nf
      rw [hGA]
      simp only
      rw [e]
  have hpowB : ∀ s : ℝ, GB s = UB * diagonal (fun i => ((hB.1.eigenvalues i ^ s : ℝ) : ℂ)) * UBᴴ :=
    fun s => by
      have e : (fun i => Complex.exp ((s : ℂ) * (LB i : ℂ))) =
          fun i => ((hB.1.eigenvalues i ^ s : ℝ) : ℂ) := funext fun i => by
        rw [Real.rpow_def_of_pos (hB.eigenvalues_pos i), Complex.ofReal_exp, hLB]
        push_cast
        ring_nf
      rw [hGB]
      simp only
      rw [e]
  have hA_eq : A.map Complex.ofReal = GA 1 := by
    rw [← Complex.ofReal_one, hpowA]
    have e : A = hA.1.cfc id := hA.1.spectral_theorem
    conv_lhs => rw [e]
    rw [cfc_map, ← hUA]
    simp
  have hB_eq : B.map Complex.ofReal = GB 1 := by
    rw [← Complex.ofReal_one, hpowB]
    have e : B = hB.1.cfc id := hB.1.spectral_theorem
    conv_lhs => rw [e]
    rw [cfc_map, ← hUB]
    simp
  have isoA : ∀ z : ℂ, z.re = 0 → ∀ v : ι → ℂ,
      ∑ a, ‖(GA z *ᵥ v) a‖ ^ 2 = ∑ a, ‖v a‖ ^ 2 := fun z hz v => by
    rw [hGA]
    exact diag_family_isom hA1 hA2 LA hz v
  have isoB : ∀ z : ℂ, z.re = 0 → ∀ v : κ → ℂ,
      ∑ a, ‖(GB z *ᵥ v) a‖ ^ 2 = ∑ a, ‖v a‖ ^ 2 := fun z hz v => by
    rw [hGB]
    exact diag_family_isom hB1 hB2 LB hz v
  have hSθ : Real.sqrt (∑ a, ‖Y θ a‖ ^ 2) ≤
      (M₀ * Real.sqrt S) ^ (1 - θ) * (M₁ * Real.sqrt S) ^ θ := by
    have h := three_lines_vec 2 one_le_two (fun _ => (1 : ℂ)) UA UAᴴ LA X UB UBᴴ LB f Y
      (fun z => by rw [hY, hGA, hGB]) hθ (α := M₀ * Real.sqrt S) (β := M₁ * Real.sqrt S)
      (fun z hz => by
        rw [l2_eq, hY]
        simp only
        rw [isoA z hz]
        refine (sqrt_bound hM₀ h₀ _).trans ?_
        rw [isoB z hz])
      (fun z hz => by
        rw [l2_eq]
        have eA : GA z = GA (z - 1) * GA 1 := by
          rw [hGA]; simp only; rw [diag_family_mul hA1]; ring_nf
        have eB : GB z = GB 1 * GB (z - 1) := by
          rw [hGB]; simp only; rw [diag_family_mul hB1]; ring_nf
        have hz1 : (z - 1).re = 0 := by simp [hz]
        have eY : Y z = GA (z - 1) *ᵥ ((A.map Complex.ofReal * X * B.map Complex.ofReal) *ᵥ
            (GB (z - 1) *ᵥ f)) := by
          rw [hY, hA_eq, hB_eq]
          simp only
          rw [eA, eB]
          simp only [← mulVec_mulVec]
        rw [eY, isoA _ hz1]
        refine (sqrt_bound hM₁ h₁ _).trans ?_
        rw [isoB _ hz1])
    rwa [l2_eq] at h
  have hYθ : Y θ = ((cfc (fun t : ℝ => t ^ θ) A).map Complex.ofReal * X *
      (cfc (fun t : ℝ => t ^ θ) B).map Complex.ofReal) *ᵥ f := by
    rw [hY]
    simp only
    rw [mulVec_mulVec, mulVec_mulVec, hpowA, hpowB, hA.1.cfc_eq, hB.1.cfc_eq, cfc_map, cfc_map,
      ← hUA, ← hUB]
  rw [← hYθ]
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun b _ => by positivity
  rw [rpow_split hM₀ hM₁ (Real.sqrt_nonneg S)] at hSθ
  have hY0 : 0 ≤ ∑ a, ‖Y θ a‖ ^ 2 := Finset.sum_nonneg fun a _ => by positivity
  calc ∑ a, ‖Y θ a‖ ^ 2 = Real.sqrt (∑ a, ‖Y θ a‖ ^ 2) ^ 2 := (Real.sq_sqrt hY0).symm
    _ ≤ (M₀ ^ (1 - θ) * M₁ ^ θ * Real.sqrt S) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hSθ 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt hS0]

end Interp

end Anderson2D.Stage
